namespace Wprobe

/-- Model versions compared in proofs and BFS exploration. -/
inductive ModelVersion where
  /-- Exact v21 behavior (before Sashiko v21 fixes). -/
  | v21
  /-- Naive v22 (only applies Sashiko's two suggestions: enable_trace_wprobe check
      + set SOFT_DISABLED_BIT on last trigger removal, WITHOUT resetting tw->addr
      when an external sm_ref holder keeps bp_event active). -/
  | v22Naive
  /-- Proposed v22 (Option A):
      1) enable_trace_wprobe() rejects -EBUSY when tw->trigger_ref > 0,
      2) wprobe_trigger_free() sets SOFT_DISABLED_BIT on last trigger removal
         after tracepoint_synchronize_unregister(),
      3) if an external sm_ref holder keeps bp_event active after trigger_ref
         reaches 0, synchronously reset tw->addr & per-CPU DRs to tw->orig_addr. -/
  | v22OptionA
  /-- Alternative v22 (Option B):
      enable_trace_wprobe() checks trigger_ref, but last trigger removal keeps
      enable_event-like "stay enabled" semantics when set_wprobe has fired. -/
  | v22OptionB
  deriving Repr, DecidableEq, BEq

inductive InstId where
  | instA
  | instB
  deriving Repr, DecidableEq, BEq

inductive SlotId where
  | s0
  | s1
  deriving Repr, DecidableEq, BEq

inductive CpuId where
  | cpu0
  | cpu1
  deriving Repr, DecidableEq, BEq

inductive Addr where
  | clearAddr          -- WPROBE_DEFAULT_CLEAR_ADDRESS (rw@-1)
  | symAddr            -- static kernel symbol (rw@sym)
  | dynAddr (tag : Nat) -- dynamically captured address by set_wprobe
  deriving Repr, DecidableEq, BEq

inductive FilterKind where
  | none
  | matchAll
  | matchNone
  deriving Repr, DecidableEq, BEq

/-- Models `struct trace_event_file` for the wprobe event in one trace instance. -/
structure EventFile where
  enabled      : Bool       -- EVENT_FILE_FL_ENABLED
  softDisabled : Bool       -- EVENT_FILE_FL_SOFT_DISABLED
  smRef        : Nat        -- file->sm_ref
  extSmRef     : Nat        -- non-wprobe sm_ref holders (e.g., stacktrace / enable_event)
  triggerMode  : Bool       -- EVENT_FILE_FL_TRIGGER_MODE on wprobe_file itself
  eventFilter  : FilterKind -- EVENT_FILE_FL_FILTERED on wprobe_file
  deriving Repr, DecidableEq, BEq

def EventFile.init : EventFile :=
  { enabled := false
    softDisabled := false
    smRef := 0
    extSmRef := 0
    triggerMode := false
    eventFilter := .none }

/-- Models `struct event_trigger_data` + `struct wprobe_trigger_data`. -/
structure TriggerEntry where
  inst          : InstId
  isClear       : Bool
  hasField      : Bool
  count         : Option Nat -- none = unlimited, some n = remaining count
  hasFilter     : Bool       -- trigger filter (data->filter != NULL)
  inList        : Bool       -- still linked on source event's RCU trigger list
  inFlight      : Bool       -- an RCU reader on another CPU is in wprobe_trigger()
  queuedKthread : Bool       -- queued on trigger_data_free_list
  deriving Repr, DecidableEq, BEq

/-- Models `struct trace_wprobe` and associated per-instance / per-CPU state. -/
structure SystemState where
  origAddr     : Addr
  addr         : Addr          -- tw->addr
  bpActive     : Bool          -- tw->bp_event != NULL
  cpu0Addr     : Addr          -- CPU 0 hardware DR address (meaningful when bpActive)
  cpu1Addr     : Addr          -- CPU 1 hardware DR address (meaningful when bpActive)
  workPending  : Bool          -- tw->work_pending
  triggerRef   : Nat           -- tw->trigger_ref
  triggerFile  : Option InstId -- tw->trigger_file
  tpInstA      : Bool          -- instA file linked onto tw->tp
  tpInstB      : Bool          -- instB file linked onto tw->tp
  callRef      : Nat           -- trace_event_call dynamic event refcount
  fileA        : EventFile     -- wprobe trace_event_file in instA
  fileB        : EventFile     -- wprobe trace_event_file in instB
  slot0        : Option TriggerEntry
  slot1        : Option TriggerEntry
  deleted      : Bool          -- dynamic event deleted
  uafError     : Bool          -- latched fault: in-flight reader saw freed resource
  filterLeak   : Bool          -- latched fault: trigger freed without clearing filter
  spuriousHit  : Bool          -- latched fault: watchpoint recorded on clearAddr or filtered
  missed       : Nat
  deriving Repr, DecidableEq, BEq

def SystemState.init (orig : Addr := .clearAddr) : SystemState :=
  { origAddr := orig
    addr := orig
    bpActive := false
    cpu0Addr := orig
    cpu1Addr := orig
    workPending := false
    triggerRef := 0
    triggerFile := none
    tpInstA := false
    tpInstB := false
    callRef := 0
    fileA := EventFile.init
    fileB := EventFile.init
    slot0 := none
    slot1 := none
    deleted := false
    uafError := false
    filterLeak := false
    spuriousHit := false
    missed := 0 }

def SystemState.getFile (s : SystemState) (i : InstId) : EventFile :=
  match i with
  | .instA => s.fileA
  | .instB => s.fileB

def SystemState.setFile (s : SystemState) (i : InstId) (f : EventFile) : SystemState :=
  match i with
  | .instA => { s with fileA := f }
  | .instB => { s with fileB := f }

def SystemState.getTp (s : SystemState) (i : InstId) : Bool :=
  match i with
  | .instA => s.tpInstA
  | .instB => s.tpInstB

def SystemState.setTp (s : SystemState) (i : InstId) (b : Bool) : SystemState :=
  match i with
  | .instA => { s with tpInstA := b }
  | .instB => { s with tpInstB := b }

def SystemState.tpEnabled (s : SystemState) : Bool :=
  s.tpInstA || s.tpInstB

def SystemState.getSlot (s : SystemState) (sl : SlotId) : Option TriggerEntry :=
  match sl with
  | .s0 => s.slot0
  | .s1 => s.slot1

def SystemState.setSlot (s : SystemState) (sl : SlotId) (e : Option TriggerEntry) : SystemState :=
  match sl with
  | .s0 => { s with slot0 := e }
  | .s1 => { s with slot1 := e }

def SystemState.getCpuAddr (s : SystemState) (c : CpuId) : Addr :=
  match c with
  | .cpu0 => s.cpu0Addr
  | .cpu1 => s.cpu1Addr

def SystemState.setCpuAddr (s : SystemState) (c : CpuId) (a : Addr) : SystemState :=
  match c with
  | .cpu0 => { s with cpu0Addr := a }
  | .cpu1 => { s with cpu1Addr := a }

/-- All user-space, trigger, RCU, workqueue, and hardware breakpoint actions. -/
inductive Action where
  | manualEnable (inst : InstId)
  | manualDisable (inst : InstId)
  | attachWprobeTrigger (slot : SlotId) (inst : InstId) (isClear : Bool)
      (hasField : Bool) (count : Option Nat) (hasFilter : Bool)
  | detachWprobeTrigger (slot : SlotId)
  | clearEventTriggers (inst : InstId)
  | delInstance (inst : InstId)
  | attachOtherTrigger (inst : InstId) (isOnWprobe : Bool)
  | detachOtherTrigger (inst : InstId) (isOnWprobe : Bool)
  | setWprobeEventFilter (inst : InstId) (fk : FilterKind)
  | enterTriggerRCU (slot : SlotId)
  | execTrigger (slot : SlotId) (cpu : CpuId) (argAddr : Addr) (filterMatch : Bool)
  | runWprobeWork
  | runTriggerKthread
  | fireWatchpoint (cpu : CpuId)
  | deleteWprobe
  deriving Repr, DecidableEq, BEq

end Wprobe
