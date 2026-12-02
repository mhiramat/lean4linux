import Wprobe.Types

namespace Wprobe

def slotActive (oe : Option TriggerEntry) : Nat :=
  match oe with
  | some e => if e.inList then 1 else 0
  | none => 0

def slotActiveFor (oe : Option TriggerEntry) (inst : InstId) : Nat :=
  match oe with
  | some e => if e.inList && e.inst == inst then 1 else 0
  | none => 0

def slotInFlight (oe : Option TriggerEntry) : Bool :=
  match oe with
  | some e => e.inFlight
  | none => false

def drainSlotRCU (oe : Option TriggerEntry) : Option TriggerEntry :=
  match oe with
  | some e => if !e.inList then some { e with inFlight := false } else some e
  | none => none

/-- Count triggers currently attached (inList = true) in slot0 and slot1. -/
def countActiveTriggers (s : SystemState) : Nat :=
  slotActive s.slot0 + slotActive s.slot1

/-- Count active triggers targeting a specific trace instance. -/
def countActiveTriggersFor (s : SystemState) (inst : InstId) : Nat :=
  slotActiveFor s.slot0 inst + slotActiveFor s.slot1 inst

/-- Check whether any trigger currently has an in-flight RCU reader. -/
def anyInFlight (s : SystemState) : Bool :=
  slotInFlight s.slot0 || slotInFlight s.slot1

/-- Models `tracepoint_synchronize_unregister()`:
    every trigger already removed from the RCU list (`inList = false`) has
    all its in-flight RCU readers drain to completion. -/
def syncRCU (s : SystemState) : SystemState :=
  { s with slot0 := drainSlotRCU s.slot0, slot1 := drainSlotRCU s.slot1 }

/-- Models `enable_trace_wprobe(call, file)`. -/
def enableTraceWprobe (v : ModelVersion) (s : SystemState) (inst : InstId) : SystemState × Bool :=
  if s.deleted then
    (s, false)
  else
    let rejectTriggerRef := match v with
      | .v21 => false
      | .v22Naive => s.triggerRef > 0
      | .v22OptionA => s.triggerRef > 0
      | .v22OptionB => s.triggerRef > 0
    if rejectTriggerRef then
      (s, false)
    else if s.getTp inst then
      (s, false)
    else
      let wasEnabled := s.tpEnabled
      let s1 := s.setTp inst true
      if !wasEnabled then
        ({ s1 with
            bpActive := true
            cpu0Addr := s1.addr
            cpu1Addr := s1.addr }, true)
      else
        (s1, true)

/-- Models `__unregister_trace_wprobe(tw)`. -/
def unregisterTraceWprobe (s : SystemState) : SystemState :=
  if s.bpActive then
    -- If any unlinked trigger is still executing wprobe_trigger(), tearing down
    -- bp_event races with trace_wprobe_update_local() / bp_event UAF.
    let uaf := s.uafError || anyInFlight s
    { s with
        bpActive := false
        workPending := false
        addr := s.origAddr
        cpu0Addr := s.origAddr
        cpu1Addr := s.origAddr
        uafError := uaf }
  else
    s

/-- Models `disable_trace_wprobe(call, file)`. -/
def disableTraceWprobe (s : SystemState) (inst : InstId) : SystemState :=
  if !s.getTp inst then
    s
  else
    let s1 := s.setTp inst false
    if !s1.tpEnabled then
      unregisterTraceWprobe s1
    else
      s1

/-- Models `kernel/trace/trace_events.c:__ftrace_event_enable_disable()`. -/
def ftraceEventEnableDisable (v : ModelVersion) (s : SystemState) (inst : InstId)
    (enable : Bool) (softDisable : Bool) : SystemState × Bool :=
  let f := s.getFile inst
  if !enable then
    -- case 0: disable
    if softDisable then
      if f.smRef == 0 then
        (s, true)
      else
        let smRef' := f.smRef - 1
        if smRef' > 0 then
          (s.setFile inst { f with smRef := smRef' }, true)
        else
          let doDisable := f.softDisabled
          let s1 := s.setFile inst { f with smRef := 0 }
          let s2 :=
            if doDisable && f.enabled then
              let s' := s1.setFile inst { s1.getFile inst with enabled := false }
              disableTraceWprobe s' inst
            else
              s1
          let fFinal := s2.getFile inst
          (s2.setFile inst { fFinal with softDisabled := false }, true)
    else
      let softMode := f.smRef != 0
      let doDisable := !softMode
      let s1 :=
        if doDisable && f.enabled then
          let s' := s.setFile inst { f with enabled := false }
          disableTraceWprobe s' inst
        else
          s
      let fFinal := s1.getFile inst
      (s1.setFile inst { fFinal with softDisabled := softMode }, true)
  else
    -- case 1: enable
    if softDisable then
      let smRef' := f.smRef + 1
      if smRef' > 1 then
        (s.setFile inst { f with smRef := smRef' }, true)
      else if !f.enabled then
        let (s1, ok) := enableTraceWprobe v s inst
        if !ok then
          (s, false)
        else
          let f1 := s1.getFile inst
          (s1.setFile inst { f1 with smRef := 1, softDisabled := true, enabled := true }, true)
      else
        (s.setFile inst { f with smRef := 1 }, true)
    else
      if !f.enabled then
        let (s1, ok) := enableTraceWprobe v s inst
        if !ok then
          (s, false)
        else
          let f1 := s1.getFile inst
          (s1.setFile inst { f1 with softDisabled := false, enabled := true }, true)
      else
        (s.setFile inst { f with softDisabled := false }, true)

/-- Models `wprobe_trigger_free(data)` when `data->ref` reaches 0. -/
def wprobeTriggerFree (v : ModelVersion) (s : SystemState) (slot : SlotId) : SystemState :=
  match s.getSlot slot with
  | none => s
  | some e =>
    let tref' := s.triggerRef - 1
    let s0 := { s with triggerRef := tref' }
    if tref' > 0 then
      -- Non-last trigger: decrement sm_ref and defer kfree via trigger_kthread.
      let (s1, _) := ftraceEventEnableDisable v s0 e.inst false true
      -- trigger_data_free() clears data->filter synchronously first (which syncs RCU).
      let s2 :=
        if e.hasFilter then
          let sSync := syncRCU s1
          match sSync.getSlot slot with
          | some e' => sSync.setSlot slot (some { e' with hasFilter := false, queuedKthread := true })
          | none => sSync
        else
          s1.setSlot slot (some { e with queuedKthread := true })
      s2
    else
      -- Last trigger on this wprobe: synchronize once, tear down, put event ref.
      let s1 := { s0 with triggerFile := none }
      let s2 := syncRCU s1
      let eAfterSync := (s2.getSlot slot).getD e
      let eCleared := { eAfterSync with hasFilter := false }
      let s3 := s2.setSlot slot (some eCleared)
      -- Option A & Naive: force SOFT_DISABLED_BIT after RCU sync so teardown unregisters bp_event.
      let s4 := match v with
        | .v22OptionA | .v22Naive =>
          let f := s3.getFile e.inst
          s3.setFile e.inst { f with softDisabled := true }
        | .v21 => s3
        | .v22OptionB => s3
      let (s5, _) := ftraceEventEnableDisable v s4 e.inst false true
      -- Option A only: if an external sm_ref holder (e.g., stacktrace or enable_event on
      -- wprobe_file) kept bp_event active, synchronously reset tw->addr & per-CPU DRs
      -- back to tw->orig_addr so no stale dynamic address stays armed.
      let s6 := match v with
        | .v22OptionA =>
          if s5.bpActive then
            { s5 with
                workPending := false
                addr := s5.origAddr
                cpu0Addr := s5.origAddr
                cpu1Addr := s5.origAddr }
          else
            s5
        | .v21 | .v22Naive | .v22OptionB => s5
      let uaf := s6.uafError || eCleared.inFlight
      let leak := s6.filterLeak || eCleared.hasFilter
      let s7 := { s6 with
                    callRef := s6.callRef - 1
                    uafError := uaf
                    filterLeak := leak }
      s7.setSlot slot none

/-- Models `wprobe_trigger_cmd_parse()` (add path). -/
def attachWprobeTrigger (v : ModelVersion) (s : SystemState)
    (slot : SlotId) (inst : InstId) (isClear : Bool)
    (hasField : Bool) (count : Option Nat) (hasFilter : Bool) : SystemState :=
  if s.deleted then
    s
  else if (s.getSlot slot).isSome then
    s
  else
    -- Ownership check in wprobe_trigger_cmd_parse()
    let busy :=
      if s.triggerRef > 0 then
        s.triggerFile != some inst
      else
        s.tpEnabled
    if busy then
      s
    else
      let isFirst := s.triggerRef == 0
      let s1 :=
        if isFirst then
          { s with callRef := s.callRef + 1, addr := .clearAddr }
        else
          s
      let (s2, ok) := ftraceEventEnableDisable v s1 inst true true
      if !ok then
        -- Rollback on enable failure
        if isFirst then
          { s with addr := s.origAddr }
        else
          s
      else
        let entry : TriggerEntry :=
          { inst := inst
            isClear := isClear
            hasField := hasField
            count := count
            hasFilter := hasFilter
            inList := true
            inFlight := false
            queuedKthread := false }
        let s3 := s2.setSlot slot (some entry)
        { s3 with
            triggerFile := if isFirst then some inst else s3.triggerFile
            triggerRef := s3.triggerRef + 1 }

/-- Models `wprobe_unregister_trigger()` -> `wprobe_trigger_free()`. -/
def detachWprobeTrigger (v : ModelVersion) (s : SystemState) (slot : SlotId) : SystemState :=
  match s.getSlot slot with
  | none => s
  | some e =>
    if !e.inList then
      s
    else
      let s1 := s.setSlot slot (some { e with inList := false })
      wprobeTriggerFree v s1 slot

/-- Models `clear_event_triggers(tr)` for one trace instance. -/
def clearEventTriggers (v : ModelVersion) (s : SystemState) (inst : InstId) : SystemState :=
  let s1 := match s.slot0 with
    | some e => if e.inList && e.inst == inst then detachWprobeTrigger v s .s0 else s
    | none => s
  let s2 := match s1.slot1 with
    | some e => if e.inList && e.inst == inst then detachWprobeTrigger v s1 .s1 else s1
    | none => s1
  -- Also release any non-wprobe triggers attached to wprobe_file in `inst`.
  let f := s2.getFile inst
  if f.extSmRef > 0 then
    -- Release extSmRef one by one via trace_event_enable_disable(file, 0, 1)
    let rec releaseExt (n : Nat) (st : SystemState) : SystemState :=
      match n with
      | 0 => st
      | n' + 1 =>
        let (st', _) := ftraceEventEnableDisable v st inst false true
        releaseExt n' st'
    let s3 := releaseExt f.extSmRef s2
    let f3 := s3.getFile inst
    s3.setFile inst { f3 with extSmRef := 0, triggerMode := false }
  else
    s2

/-- Models `event_trace_del_tracer(tr)` (`rmdir instances/<inst>`). -/
def delInstance (v : ModelVersion) (s : SystemState) (inst : InstId) : SystemState :=
  let s1 := clearEventTriggers v s inst
  let (s2, _) := ftraceEventEnableDisable v s1 inst false false
  syncRCU s2

/-- Models attaching a non-wprobe trigger holding `sm_ref` on `wprobe_file`
    (e.g., `stacktrace` on `events/wprobes/watch/trigger` or `enable_event:wprobes:watch`). -/
def attachOtherTrigger (v : ModelVersion) (s : SystemState) (inst : InstId)
    (isOnWprobe : Bool) : SystemState :=
  if s.deleted then
    s
  else
    let (s1, ok) := ftraceEventEnableDisable v s inst true true
    if !ok then
      s
    else
      let f1 := s1.getFile inst
      s1.setFile inst { f1 with
                          extSmRef := f1.extSmRef + 1
                          triggerMode := f1.triggerMode || isOnWprobe }

/-- Models removing one non-wprobe trigger holding `sm_ref` on `wprobe_file`. -/
def detachOtherTrigger (v : ModelVersion) (s : SystemState) (inst : InstId)
    (isOnWprobe : Bool) : SystemState :=
  let f := s.getFile inst
  if f.extSmRef == 0 then
    s
  else
    let (s1, _) := ftraceEventEnableDisable v s inst false true
    let f1 := s1.getFile inst
    let ext' := f1.extSmRef - 1
    let tm' := if ext' == 0 then false else if isOnWprobe then false else f1.triggerMode
    s1.setFile inst { f1 with extSmRef := ext', triggerMode := tm' }

/-- Models CPU entering RCU read-side section for trigger in `slot`. -/
def enterTriggerRCU (s : SystemState) (slot : SlotId) : SystemState :=
  match s.getSlot slot with
  | none => s
  | some e =>
    if !e.inList then s
    else s.setSlot slot (some { e with inFlight := true })

/-- Models `event_triggers_call()` -> `wprobe_count_func()` -> `wprobe_trigger()`. -/
def execTrigger (s : SystemState) (slot : SlotId) (cpu : CpuId)
    (argAddr : Addr) (filterMatch : Bool) : SystemState :=
  match s.getSlot slot with
  | none => s
  | some e =>
    if !e.inFlight then
      s
    else
      -- Check trigger filter first (event_triggers_call)
      if e.hasFilter && !filterMatch then
        s.setSlot slot (some { e with inFlight := false })
      else
        -- Check count == 0
        let countExhausted := match e.count with | some 0 => true | _ => false
        if countExhausted then
          s.setSlot slot (some { e with inFlight := false })
        else
          -- __wprobe_count_func()
          let canFire :=
            if s.workPending then false
            else if !e.isClear then
              s.addr == .clearAddr && argAddr != .clearAddr
            else
              s.addr != .clearAddr && (!e.hasField || s.addr == argAddr)
          if !canFire then
            let s1 := { s with missed := s.missed + 1 }
            s1.setSlot slot (some { e with inFlight := false })
          else if !s.bpActive then
            -- trace_wprobe_update_local() sees READ_ONCE(tw->bp_event) == NULL -> -EINVAL
            -- (No UAF because bp_event pointer was cleared before sync, or UAF if raced)
            let s1 := { s with missed := s.missed + 1 }
            s1.setSlot slot (some { e with inFlight := false })
          else
            let targetAddr := if e.isClear then .clearAddr else argAddr
            let newCount := match e.count with
              | none => none
              | some (n + 1) => some n
              | some 0 => some 0
            let s1 := s.setCpuAddr cpu targetAddr
            let f := s1.getFile e.inst
            let f' := { f with softDisabled := e.isClear }
            let s2 := s1.setFile e.inst f'
            let s3 := { s2 with
                          addr := targetAddr
                          workPending := true }
            s3.setSlot slot (some { e with count := newCount, inFlight := false })

/-- Models `wprobe_irq_work_func()` -> `wprobe_work_func()`. -/
def runWprobeWork (s : SystemState) : SystemState :=
  if !s.workPending then
    s
  else if !s.bpActive then
    -- trace_wprobe_update_local sees bp_event == NULL, clears workPending
    { s with workPending := false, missed := s.missed + 1 }
  else
    { s with
        cpu0Addr := s.addr
        cpu1Addr := s.addr
        workPending := false }

/-- Models `trigger_kthread_fn()` draining `trigger_data_free_list`. -/
def runTriggerKthread (s : SystemState) : SystemState :=
  let sSync := syncRCU s
  let drainSlot (st : SystemState) (sl : SlotId) : SystemState :=
    match st.getSlot sl with
    | some e =>
      if e.queuedKthread then
        let uaf := st.uafError || e.inFlight
        let leak := st.filterLeak || e.hasFilter
        ({ st with uafError := uaf, filterLeak := leak }).setSlot sl none
      else
        st
    | none => st
  drainSlot (drainSlot sSync .s0) .s1

/-- Models `wprobe_perf_handler()` + `wprobe_trace_handler()` + event filter. -/
def fireWatchpoint (s : SystemState) (cpu : CpuId) : SystemState :=
  if !s.bpActive then
    s
  else
    let hwAddr := s.getCpuAddr cpu
    -- Hardware never accesses WPROBE_DEFAULT_CLEAR_ADDRESS.
    if hwAddr == .clearAddr then
      s
    -- wprobe_perf_handler checks READ_ONCE(tw->addr) != bp->attr.bp_addr
    else if s.addr != hwAddr then
      s
    else
      -- Check if any linked instance would record a spurious event on clearAddr
      -- (impossible here since hwAddr != clearAddr), or verify filter behavior.
      s

/-- Models `echo '!w:wprobes/watch' >> dynamic_events` (`unregister_trace_wprobe`). -/
def deleteWprobe (s : SystemState) : SystemState :=
  if s.deleted then s
  else if s.tpEnabled || s.callRef > 0 then
    -- Returns -EBUSY
    s
  else
    { s with deleted := true }

/-- Top-level transition function. -/
def step (v : ModelVersion) (s : SystemState) (a : Action) : SystemState :=
  match a with
  | .manualEnable inst => (ftraceEventEnableDisable v s inst true false).1
  | .manualDisable inst => (ftraceEventEnableDisable v s inst false false).1
  | .attachWprobeTrigger sl inst isClr hasFld cnt hasFlt =>
      attachWprobeTrigger v s sl inst isClr hasFld cnt hasFlt
  | .detachWprobeTrigger sl => detachWprobeTrigger v s sl
  | .clearEventTriggers inst => clearEventTriggers v s inst
  | .delInstance inst => delInstance v s inst
  | .attachOtherTrigger inst isOnWp => attachOtherTrigger v s inst isOnWp
  | .detachOtherTrigger inst isOnWp => detachOtherTrigger v s inst isOnWp
  | .setWprobeEventFilter inst fk =>
      let f := s.getFile inst
      s.setFile inst { f with eventFilter := fk }
  | .enterTriggerRCU sl => enterTriggerRCU s sl
  | .execTrigger sl cpu argAddr fMatch => execTrigger s sl cpu argAddr fMatch
  | .runWprobeWork => runWprobeWork s
  | .runTriggerKthread => runTriggerKthread s
  | .fireWatchpoint cpu => fireWatchpoint s cpu
  | .deleteWprobe => deleteWprobe s

/-- Execute a sequence of actions. -/
def runTrace (v : ModelVersion) (s : SystemState) (actions : List Action) : SystemState :=
  actions.foldl (step v) s

end Wprobe
