import Kprobes.Types

namespace Kprobes

-- ============================================================================
-- Helper Predicates (`include/linux/kprobes.h` & `kernel/kprobes.c`)
-- ============================================================================

def kprobeGone (p : AggrProbe) : Bool :=
  p.flagGone

def kprobeDisabled (p : AggrProbe) : Bool :=
  p.flagDisabled || p.flagGone

def kprobeOptimized (p : AggrProbe) : Bool :=
  p.flagOptimized

def listEmpty (p : AggrProbe) : Bool :=
  p.child0.isNone && p.child1.isNone

def listSingular (p : AggrProbe) : Bool :=
  p.child0.isSome != p.child1.isSome

/-- `kprobe_unused(p)` (`kernel/kprobes.c:407`). -/
def kprobeUnused (p : AggrProbe) : Bool :=
  p.allocated && kprobeDisabled p && listEmpty p

/-- `kprobe_optready(p)` (`kernel/kprobes.c:454`). -/
def kprobeOptready (p : AggrProbe) : Bool :=
  p.allocated && p.optReady

/-- `kprobe_disarmed(p)` (`kernel/kprobes.c:468`). -/
def kprobeDisarmed (p : AggrProbe) : Bool :=
  kprobeDisabled p && (p.queue == .none)

def queuedOpt (p : AggrProbe) : Bool :=
  match p.queue with
  | .optimizing _ => true
  | _ => false

def queuedUnopt (p : AggrProbe) : Bool :=
  match p.queue with
  | .unoptimizing _ => true
  | _ => false

def queuedCooling (p : AggrProbe) : Bool :=
  match p.queue with
  | .cooling _ => true
  | _ => false

def queuedFreeing (p : AggrProbe) : Bool :=
  match p.queue with
  | .freeing _ => true
  | _ => false

def childDisabledOpt (oc : Option ChildProbe) : Bool :=
  match oc with
  | none => true
  | some c => c.disabled

def childHasPostOpt (oc : Option ChildProbe) : Bool :=
  match oc with
  | none => false
  | some c => c.hasPost

/-- `aggr_kprobe_disabled(ap)` (`kernel/kprobes.c:2062`). -/
def aggrChildrenDisabled (p : AggrProbe) : Bool :=
  childDisabledOpt p.child0 && childDisabledOpt p.child1

def otherChildHasPost (p : AggrProbe) (exclude : ChildId) : Bool :=
  match exclude with
  | .c0 => childHasPostOpt p.child1
  | .c1 => childHasPostOpt p.child0

/-- Whether sibling at `addr + 1` satisfies `kprobe_disarmed()`. -/
def siblingDisarmed (sib : SiblingState) : Bool :=
  match sib with
  | .unregistered | .disabled => true
  | .enabled _ | .cooling _ => false

/-- `arch_check_optimized_kprobe(op)` (`arch/x86/kernel/kprobes/opt.c:336`). -/
def archCheckOptimized (s : OptSystemState) : Bool :=
  siblingDisarmed s.sibling

/-- `get_optimized_kprobe(sibling->addr)` (`kernel/kprobes.c:485`). -/
def getOptimizedKprobeForSibling (s : OptSystemState) : Bool :=
  s.probe.allocated && s.probe.hashed && kprobeOptready s.probe && !kprobeDisarmed s.probe

def tailOpen (p : AggrProbe) : Bool :=
  p.allocated && !p.flagGone &&
    (p.text == .orig || (p.text == .int3 && !p.flagOptimized))

def optinsnOpen (p : AggrProbe) : Bool :=
  p.allocated && !p.flagGone && p.optReady &&
    (p.text == .jmp32 || p.text == .brokenJmp || (p.text == .int3 && p.flagOptimized))

def snapshotReader (r : ReaderState) (g : GenId) : ReaderState :=
  match r with
  | .active => .draining g
  | _ => r

def completeReader (r : ReaderState) (g : GenId) : ReaderState :=
  match r with
  | .draining g' => if g' == g then .clear else r
  | _ => r

-- ============================================================================
-- Low-Level Architecture & Memory Operations
-- ============================================================================

/-- `kick_kprobe_optimizer()` (`kernel/kprobes.c:852`). -/
def kickOptimizer (s : OptSystemState) : OptSystemState :=
  match s.optThread with
  | .idle => { s with optThread := .kicked }
  | _ => s

/-- `arch_arm_kprobe(p)`: writes 1-byte `INT3` (`0xcc`) at `p->addr`.
    Overwriting byte 0 of an active 5-byte `JMP.d32` without restoring the 4 tail bytes
    corrupts the jump instruction (historical bug `081f8fba975a`). -/
def archArmKprobe (s : OptSystemState) : OptSystemState :=
  if s.probe.text == .jmp32 || s.probe.text == .brokenJmp then
    { s with
        probe := { s.probe with text := .brokenJmp }
        corruptTextFault := true }
  else
    { s with probe := { s.probe with text := .int3 } }

/-- `arch_disarm_kprobe(p)`: restores 1-byte `p->opcode` at `p->addr`. -/
def archDisarmKprobe (s : OptSystemState) : OptSystemState :=
  if s.probe.text == .jmp32 || s.probe.text == .brokenJmp then
    { s with
        probe := { s.probe with text := .brokenJmp }
        corruptTextFault := true }
  else
    { s with probe := { s.probe with text := .orig } }

/-- `arch_unoptimize_kprobe(op)` (`arch/x86/kernel/kprobes/opt.c:499`):
    2-stage text poke (`INT3` + sync + restore 4 tail bytes + sync). -/
def archUnoptimizeOne (s : OptSystemState) : OptSystemState :=
  { s with probe := { s.probe with text := .int3 } }

/-- `arch_optimize_kprobes(&gen->optimizing_list)` (`arch/x86/kernel/kprobes/opt.c:468`):
    replaces `INT3` + 4 tail bytes with 5-byte `JMP.d32` and dequeues `op->list`. -/
def archOptimizeOne (s : OptSystemState) : OptSystemState :=
  let tailFault :=
    s.tailOverwriteFault ||
    (s.probe.tailReaders != .clear) ||
    (s.sibling == .enabled true)
  let corrupt :=
    s.corruptTextFault || kprobeDisabled s.probe
  { s with
      probe := { s.probe with text := .jmp32, queue := .none }
      tailOverwriteFault := tailFault
      corruptTextFault := corrupt }

/-- `free_aggr_kprobe(&op->kp)` (`kernel/kprobes.c:443`). -/
def freeAggrKprobe (s : OptSystemState) : OptSystemState :=
  let uaf :=
    s.optinsnUafFault ||
    (s.probe.optReady && s.probe.optinsnReaders != .clear)
  let corrupt :=
    s.corruptTextFault ||
    (!s.probe.flagGone && s.probe.text != .orig)
  { s with
      probe := AggrProbe.unallocated
      optinsnUafFault := uaf
      corruptTextFault := corrupt }

-- ============================================================================
-- Core Optprobe State Transitions (`kernel/kprobes.c`)
-- ============================================================================

/-- `optimize_kprobe(p)` (`kernel/kprobes.c:938`). -/
def optimizeKprobe (s : OptSystemState) : OptSystemState :=
  if !kprobeOptready s.probe || !s.allowOptimization ||
     kprobeDisabled s.probe || s.allDisarmed then
    s
  else if s.probe.hasPost then
    s
  else if !archCheckOptimized s then
    s
  else if s.probe.flagOptimized then
    if queuedUnopt s.probe then
      { s with probe := { s.probe with queue := .none } }
    else
      s
  else if queuedCooling s.probe then
    s
  else if s.probe.queue != .none && !queuedFreeing s.probe then
    s
  else
    kickOptimizer
      { s with
          probe :=
            { s.probe with
                flagOptimized := true
                queue := .optimizing s.curGen } }

/-- `unoptimize_kprobe(p, force)` (`kernel/kprobes.c:996`). -/
def unoptimizeKprobe (v : ModelVersion) (s : OptSystemState) (force : Bool) : OptSystemState :=
  if !s.probe.allocated || kprobeDisarmed s.probe then
    s
  else
    match s.probe.queue with
    | .unoptimizing _ =>
      if force then
        let s1 := archUnoptimizeOne s
        let s2 := { s1 with probe := { s1.probe with flagOptimized := false } }
        let shouldDisarm :=
          match v with
          | .preFixes => kprobeDisabled s2.probe && !kprobeGone s2.probe
          | .currentHead | .verifiedFix =>
            (kprobeDisabled s2.probe || s2.allDisarmed) && !kprobeGone s2.probe
        let s3 := if shouldDisarm then archDisarmKprobe s2 else s2
        if kprobeUnused s3.probe then
          kickOptimizer
            { s3 with
                probe :=
                  { s3.probe with
                      hashed := false
                      queue := .freeing s3.curGen } }
        else
          kickOptimizer
            { s3 with
                probe := { s3.probe with queue := .cooling s3.curGen } }
      else
        s
    | .cooling _ =>
      if force && kprobeUnused s.probe then
        let s1 := if !kprobeGone s.probe then archDisarmKprobe s else s
        kickOptimizer
          { s1 with
              probe :=
                { s1.probe with
                    hashed := false
                    queue := .freeing s1.curGen } }
      else if v == .verifiedFix && force && s.allDisarmed && !kprobeGone s.probe then
        archDisarmKprobe s
      else
        s
    | .optimizing _ =>
      match v with
      | .preFixes =>
        -- Historical kernel: dequeues directly to `.none` without cooling `optinsn` readers.
        { s with
            probe :=
              { s.probe with
                  queue := .none
                  flagOptimized := false } }
      | .currentHead =>
        -- Patch 1 (`b860b6a8585f`): `flagOptimized` was set while on `optimizing_list`,
        -- allowing x86 `setup_detour_execution()` readers into `optinsn`, so move to
        -- `cooling_list` and kick the optimizer before release.
        kickOptimizer
          { s with
              probe :=
                { s.probe with
                    flagOptimized := false
                    queue := .cooling s.curGen } }
      | .verifiedFix =>
        -- Verified fix: `flagOptimized` was set while on `optimizing_list`, allowing x86
        -- `setup_detour_execution()` readers into `optinsn`, so cool before release.
        let s1 := { s with probe := { s.probe with flagOptimized := false } }
        let s2 :=
          if (kprobeDisabled s1.probe || s1.allDisarmed) && !kprobeGone s1.probe then
            archDisarmKprobe s1
          else
            s1
        if force && kprobeUnused s2.probe then
          kickOptimizer
            { s2 with
                probe :=
                  { s2.probe with
                      hashed := false
                      queue := .freeing s2.curGen } }
        else
          kickOptimizer
            { s2 with
                probe := { s2.probe with queue := .cooling s2.curGen } }
    | .freeing _ => s
    | .none =>
      if !s.probe.flagOptimized then
        s
      else if force then
        let s1 := archUnoptimizeOne s
        let s2 := { s1 with probe := { s1.probe with flagOptimized := false } }
        match v with
        | .preFixes =>
          -- Pre-`c8c1e4096830` bug: left `queue = .none` without queueing `cooling_list`.
          s2
        | .currentHead =>
          kickOptimizer
            { s2 with
                probe := { s2.probe with queue := .cooling s2.curGen } }
        | .verifiedFix =>
          let s3 :=
            if (kprobeDisabled s2.probe || s2.allDisarmed) && !kprobeGone s2.probe then
              archDisarmKprobe s2
            else
              s2
          kickOptimizer
            { s3 with
                probe := { s3.probe with queue := .cooling s3.curGen } }
      else
        kickOptimizer
          { s with
              probe := { s.probe with queue := .unoptimizing s.curGen } }

/-- `__arm_kprobe(p)` (`kernel/kprobes.c:1287`). -/
def armAggrKprobe (v : ModelVersion) (s : OptSystemState) : OptSystemState :=
  match v with
  | .preFixes =>
    let s1 := archArmKprobe s
    optimizeKprobe s1
  | .currentHead | .verifiedFix =>
    let s1 := if !queuedUnopt s.probe then archArmKprobe s else s
    let s2 := optimizeKprobe s1
    if queuedUnopt s2.probe then
      unoptimizeKprobe v s2 true
    else
      s2

/-- `__disarm_kprobe(p, reopt)` (`kernel/kprobes.c:1307`). -/
def disarmAggrKprobe (v : ModelVersion) (s : OptSystemState) : OptSystemState :=
  let s1 := unoptimizeKprobe v s s.allDisarmed
  if !queuedUnopt s1.probe then
    archDisarmKprobe s1
  else
    s1

-- ============================================================================
-- Generational Optimizer (`optprobe_gens[2]` & `kprobe_optimizer`)
-- ============================================================================

def probeQueuedInGen (v : ModelVersion) (p : AggrProbe) (g : GenId) : Bool :=
  match p.queue with
  | .optimizing g' | .unoptimizing g' | .freeing g' => g' == g
  | .cooling g' =>
    match v with
    | .preFixes => false
    | .currentHead | .verifiedFix => g' == g
  | .none => false

def siblingQueuedInGen (v : ModelVersion) (sib : SiblingState) (g : GenId) : Bool :=
  match sib with
  | .cooling g' =>
    match v with
    | .preFixes => false
    | .currentHead | .verifiedFix => g' == g
  | _ => false

/-- `optprobe_has_queued_probes()` (`kernel/kprobes.c:555`). -/
def hasQueuedProbes (v : ModelVersion) (s : OptSystemState) : Bool :=
  probeQueuedInGen v s.probe s.curGen || siblingQueuedInGen v s.sibling s.curGen

/-- `optprobe_can_fire()`: `active_gens_count < OPTPROBE_GEN_MAX - 1` (`< 1`). -/
def optprobeCanFire (s : OptSystemState) : Bool :=
  !s.gen0.active && !s.gen1.active

/-- `optprobe_optimizer_busy()` (`kernel/kprobes.c`): true while any probe is
    queued in `curGen` or any generation is in-flight/ready waiting for Tasks RCU. -/
def optimizerBusy (v : ModelVersion) (s : OptSystemState) : Bool :=
  hasQueuedProbes v s || s.gen0.active || s.gen1.active

/-- `do_unoptimize_kprobes()` for generation `g` (`kernel/kprobes.c:606`). -/
def doUnoptimizeGen (v : ModelVersion) (s : OptSystemState) (g : GenId) : OptSystemState :=
  if s.probe.queue == .unoptimizing g then
    let s1 := archUnoptimizeOne s
    let s2 := { s1 with probe := { s1.probe with flagOptimized := false } }
    let shouldDisarm :=
      match v with
      | .preFixes =>
        kprobeDisabled s2.probe && !kprobeGone s2.probe && s2.probe.hashed
      | .currentHead | .verifiedFix =>
        (kprobeDisabled s2.probe || s2.allDisarmed) && !kprobeGone s2.probe && s2.probe.hashed
    let s3 := if shouldDisarm then archDisarmKprobe s2 else s2
    if kprobeUnused s3.probe then
      { s3 with
          probe :=
            { s3.probe with
                hashed := false
                queue := .freeing g } }
    else
      { s3 with
          probe := { s3.probe with queue := .cooling g } }
  else
    s

/-- `optprobe_dispatch_generation()` (`kernel/kprobes.c:750`). -/
def dispatchGeneration (v : ModelVersion) (s : OptSystemState) : OptSystemState × Bool :=
  if !optprobeCanFire s || !hasQueuedProbes v s then
    (s, false)
  else
    let g := s.curGen
    let s1 := doUnoptimizeGen v s g
    let s1b :=
      match v with
      | .currentHead =>
        -- v2 Patch 1/4 (`9a7a444a721b`): promote already-unused `cooling_list`
        -- entries to `freeing_list` before `call_rcu_tasks()` for 1-GP reclaim.
        if s1.probe.queue == ProbeQueue.cooling g && kprobeUnused s1.probe then
          { s1 with
              probe :=
                { s1.probe with
                    hashed := false
                    queue := .freeing g } }
        else
          s1
      | .preFixes | .verifiedFix => s1
    let s2 := s1b.setGen g { inFlight := true, ready := false }
    let p2 := s2.probe
    let pSnap :=
      if p2.allocated then
        { p2 with
            tailReaders := snapshotReader p2.tailReaders g
            optinsnReaders := snapshotReader p2.optinsnReaders g }
      else
        p2
    ({ s2 with
        curGen := g.next
        probe := pSnap }, true)

/-- `optprobe_finalize_generation(&optprobe_gens[g])` (`kernel/kprobes.c:702`). -/
def finalizeGeneration (v : ModelVersion) (s : OptSystemState) (g : GenId) : OptSystemState :=
  -- 1. `optimizing_list`
  let s1 :=
    if !s.allDisarmed && s.allowOptimization && s.probe.queue == .optimizing g then
      archOptimizeOne s
    else
      s
  -- 2. `freeing_list` (`do_free_cleaned_kprobes`)
  let s2 :=
    if s1.probe.queue == .freeing g then
      if kprobeUnused s1.probe then
        freeAggrKprobe s1
      else
        { s1 with probe := { s1.probe with queue := .none } }
    else
      s1
  -- 3a. Sibling finishing `cooling_list` (commit `c55722233c04`)
  let s3 :=
    if s2.sibling == .cooling g then
      let sSib := { s2 with sibling := .disabled }
      match v with
      | .preFixes => sSib
      | .currentHead | .verifiedFix =>
        if getOptimizedKprobeForSibling sSib then
          optimizeKprobe sSib
        else
          sSib
    else
      s2
  -- 3b. Primary probe finishing `cooling_list`
  let s4 :=
    if s3.probe.queue == .cooling g then
      if kprobeUnused s3.probe then
        kickOptimizer
          { s3 with
              probe :=
                { s3.probe with
                    hashed := false
                    queue := .freeing s3.curGen } }
      else
        let sClr := { s3 with probe := { s3.probe with queue := .none } }
        if !kprobeDisabled sClr.probe then
          optimizeKprobe sClr
        else
          sClr
    else
      s3
  s4.setGen g { inFlight := false, ready := false }

/-- Single pass of `kprobe_optimizer()` (`kernel/kprobes.c:783`). -/
def optimizerStep (v : ModelVersion) (s : OptSystemState) : OptSystemState :=
  let s0 := { s with optThread := .idle }
  let s1 := if s0.gen0.ready then finalizeGeneration v s0 .g0 else s0
  let s2 := if s1.gen1.ready then finalizeGeneration v s1 .g1 else s1
  let (s3, _) := dispatchGeneration v s2
  if hasQueuedProbes v s3 && optprobeCanFire s3 then
    kickOptimizer s3
  else
    s3

/-- Tasks RCU callback `optprobe_generation_rcu_cb()` (`kernel/kprobes.c:693`). -/
def rcuTasksComplete (s : OptSystemState) (g : GenId) : OptSystemState :=
  let gs := s.getGen g
  if gs.inFlight && !gs.ready then
    let s1 := s.setGen g { gs with ready := true }
    let p := s1.probe
    let p' :=
      if p.allocated then
        { p with
            tailReaders := completeReader p.tailReaders g
            optinsnReaders := completeReader p.optinsnReaders g }
      else
        p
    { s1 with probe := p' }
  else
    s

-- ============================================================================
-- Registration, Enable, Disable, Unregister & Module Lifecycle
-- ============================================================================

/-- `register_kprobe()` / `register_aggr_kprobe()` for a child probe at `addr`. -/
def registerChild (v : ModelVersion) (s : OptSystemState) (cid : ChildId)
    (disabled : Bool) (hasPost : Bool) (canOpt : Bool) : OptSystemState :=
  if v == .currentHead && s.allDisarmed && optimizerBusy v s then
    -- v6 Patch 3/5: `__register_kprobe()` waits in `wait_for_kprobe_optimizer_locked()`
    -- while globally disarmed until pending optprobe Tasks RCU GPs complete.
    s
  else if (s.probe.getChild cid).isSome then
    -- Re-registration rejected by `check_kprobe_rereg()`
    s
  else if !s.probe.allocated then
    -- Fresh probe at `addr`: `__register_kprobe()` + `try_to_optimize_kprobe()`
    let armed := !s.allDisarmed && !disabled
    let child : ChildProbe := { disabled := disabled, hasPost := hasPost }
    let pBase : AggrProbe :=
      { AggrProbe.unallocated with
          allocated := true
          hashed := true
          optReady := canOpt
          flagDisabled := disabled
          flagOptimized := false
          flagGone := false
          hasPost := hasPost
          queue := .none
          text := if armed then .int3 else .orig
          -- Conservatively assume a task may already be preempted in `[addr+1, addr+5)`
          -- prior to `register_kprobe()`, requiring a Tasks RCU GP before `JMP.d32`.
          tailReaders := .active
          optinsnReaders := .clear }
    let s1 := { s with probe := pBase.setChild cid (some child) }
    if canOpt then
      optimizeKprobe s1
    else
      s1
  else if !s.probe.hashed then
    -- Previous unhashed aggregator still waiting on `freeing_list`
    s
  else
    -- `register_aggr_kprobe()` on existing hashed aggregator (`kernel/kprobes.c:1629`)
    if kprobeUnused s.probe && !queuedCooling s.probe && !kprobeOptready s.probe then
      -- `reuse_unused_kprobe()` returns `-EINVAL`
      s
    else
      let s1 :=
        if kprobeUnused s.probe then
          if queuedCooling s.probe then
            s
          else
            match v with
            | .preFixes =>
              let sEn := { s with probe := { s.probe with flagDisabled := false } }
              optimizeKprobe sEn
            | .currentHead =>
              -- v4 Patch 2/5 (`6fce66c65ac5`): `reuse_unused_kprobe(ap, p)`
              if s.allDisarmed || (disabled && hasPost) then
                let s1' := archUnoptimizeOne s
                let s2' := { s1' with probe := { s1'.probe with flagOptimized := false } }
                let s3' := if !kprobeGone s2'.probe then archDisarmKprobe s2' else s2'
                kickOptimizer
                  { s3' with probe := { s3'.probe with queue := .cooling s3'.curGen } }
              else if disabled then
                -- Leave `ap` disabled on `unoptimizing_list` so a subsequent
                -- `enable_kprobe()` (perf/tracefs attach) reuses the jump with 0 IPIs.
                s
              else
                let sEn := { s with probe := { s.probe with flagDisabled := false } }
                let sOpt := if !hasPost then optimizeKprobe sEn else sEn
                if queuedUnopt sOpt.probe then
                  let s1' := archUnoptimizeOne sOpt
                  let s2' := { s1' with probe := { s1'.probe with flagOptimized := false } }
                  kickOptimizer
                    { s2' with probe := { s2'.probe with queue := .cooling s2'.curGen } }
                else
                  sOpt
            | .verifiedFix =>
              if disabled || s.allDisarmed then
                -- Rescue onto `cooling_list` (keeping `hashed = true` and `flagDisabled = true`)
                let s1' := archUnoptimizeOne s
                let s2' := { s1' with probe := { s1'.probe with flagOptimized := false } }
                let s3' := if !kprobeGone s2'.probe then archDisarmKprobe s2' else s2'
                kickOptimizer
                  { s3' with probe := { s3'.probe with queue := .cooling s3'.curGen } }
              else
                let sEn := { s with probe := { s.probe with flagDisabled := false } }
                let sOpt := optimizeKprobe sEn
                if queuedUnopt sOpt.probe then
                  unoptimizeKprobe v sOpt true
                else
                  sOpt
        else
          s
      -- `if (kprobe_gone(ap))` (`kernel/kprobes.c:1654`: vaddr reused after module reload)
      let s2 :=
        if kprobeGone s1.probe then
          -- Clear stale gone children / state and re-prepare slots
          let c0' := if cid == .c0 then none else none
          let c1' := if cid == .c1 then none else none
          { s1 with
              probe :=
                { s1.probe with
                    optReady := canOpt
                    flagGone := false
                    flagDisabled := true
                    flagOptimized := false
                    hasPost := false
                    text := .orig
                    child0 := c0'
                    child1 := c1' } }
        else
          s1
      let s3 :=
        if hasPost && !s2.probe.hasPost then
          { s2 with probe := { s2.probe with hasPost := true } }
        else
          s2
      -- `add_new_kprobe(ap, p)` (`kernel/kprobes.c:1594`)
      let s4 :=
        if hasPost && !kprobeUnused s3.probe then
          unoptimizeKprobe v s3 true
        else
          s3
      let child : ChildProbe := { disabled := disabled, hasPost := hasPost }
      let s5 := { s4 with probe := s4.probe.setChild cid (some child) }
      -- `if (kprobe_disabled(ap) && !kprobe_disabled(p))` (`kernel/kprobes.c:1716`)
      if kprobeDisabled s5.probe && !disabled then
        let s6 := { s5 with probe := { s5.probe with flagDisabled := false } }
        if !s6.allDisarmed then
          armAggrKprobe v s6
        else
          s6
      else
        s5

/-- `__disable_kprobe(p)` (`kernel/kprobes.c:2079`). -/
def disableChild (v : ModelVersion) (s : OptSystemState) (cid : ChildId) : OptSystemState :=
  if !s.probe.allocated || !s.probe.hashed then
    s
  else
    match s.probe.getChild cid with
    | none => s
    | some c =>
      if c.disabled || s.probe.flagGone then
        s
      else
        let s1 := { s with probe := s.probe.setChild cid (some { c with disabled := true }) }
        if aggrChildrenDisabled s1.probe then
          let s2 :=
            if !s1.allDisarmed && !kprobeDisabled s1.probe then
              disarmAggrKprobe v s1
            else
              s1
          { s2 with probe := { s2.probe with flagDisabled := true } }
        else
          s1

/-- `enable_kprobe(kp)` (`kernel/kprobes.c:2891`). -/
def enableChild (v : ModelVersion) (s : OptSystemState) (cid : ChildId) : OptSystemState :=
  if v == .currentHead && s.allDisarmed && optimizerBusy v s then
    -- v6 Patch 3/5: `enable_kprobe()` waits in `wait_for_kprobe_optimizer_locked()`
    -- while globally disarmed until pending optprobe Tasks RCU GPs complete.
    s
  else if !s.probe.allocated || !s.probe.hashed || s.probe.flagGone then
    s
  else
    match s.probe.getChild cid with
    | none => s
    | some c =>
      let s1 := { s with probe := s.probe.setChild cid (some { c with disabled := false }) }
      match v with
      | .preFixes =>
        if !s1.allDisarmed && kprobeDisabled s1.probe then
          let s2 := { s1 with probe := { s1.probe with flagDisabled := false } }
          armAggrKprobe v s2
        else
          s1
      | .currentHead =>
        -- Patch 3 (`2b3d6d268c41`): clear `KPROBE_FLAG_DISABLED` even when `allDisarmed`,
        -- gating only `arm_kprobe(p)` on `!allDisarmed`.
        if kprobeDisabled s1.probe then
          let s2 := { s1 with probe := { s1.probe with flagDisabled := false } }
          if !s2.allDisarmed then
            armAggrKprobe v s2
          else
            s2
        else
          s1
      | .verifiedFix =>
        if kprobeDisabled s1.probe then
          let s2 :=
            if s1.allDisarmed && queuedUnopt s1.probe then
              unoptimizeKprobe v s1 true
            else
              s1
          let s3 := { s2 with probe := { s2.probe with flagDisabled := false } }
          if !s3.allDisarmed then
            armAggrKprobe v s3
          else
            s3
        else
          s1

/-- `unregister_kprobe(p)` (`kernel/kprobes.c:2122, 2221`). -/
def unregisterChild (v : ModelVersion) (s : OptSystemState) (cid : ChildId) : OptSystemState :=
  if !s.probe.allocated || !s.probe.hashed then
    s
  else
    match s.probe.getChild cid with
    | none => s
    | some c =>
      let s1 := disableChild v s cid
      if listSingular s1.probe && kprobeDisarmed s1.probe then
        -- Unhashed in `__unregister_kprobe_top`, then freed after regular `synchronize_rcu()`
        freeAggrKprobe s1
      else
        let clearPost :=
          if c.hasPost && !s1.probe.flagGone && !otherChildHasPost s1.probe cid then
            false
          else
            s1.probe.hasPost
        let p2 := (s1.probe.setChild cid none)
        let s2 := { s1 with probe := { p2 with hasPost := clearPost } }
        if !kprobeDisabled s2.probe && !s2.allDisarmed then
          optimizeKprobe s2
        else
          s2

-- ============================================================================
-- Overlapping Sibling Probe Operations at `addr + 1`
-- ============================================================================

def registerSibling (v : ModelVersion) (s : OptSystemState) (disabled : Bool) : OptSystemState :=
  if s.sibling != .unregistered then
    s
  else if disabled then
    { s with sibling := .disabled }
  else if s.allDisarmed then
    { s with sibling := .enabled false }
  else
    let s1 :=
      if getOptimizedKprobeForSibling s then
        unoptimizeKprobe v s true
      else
        s
    { s1 with sibling := .enabled true }

def enableSibling (v : ModelVersion) (s : OptSystemState) : OptSystemState :=
  match s.sibling with
  | .disabled =>
    if s.allDisarmed then
      { s with sibling := .enabled false }
    else
      let s1 :=
        if getOptimizedKprobeForSibling s then
          unoptimizeKprobe v s true
        else
          s
      { s1 with sibling := .enabled true }
  | .cooling _ =>
    if s.allDisarmed then
      { s with sibling := .enabled false }
    else
      let s1 :=
        if getOptimizedKprobeForSibling s then
          unoptimizeKprobe v s true
        else
          s
      { s1 with sibling := .enabled true }
  | _ => s

def disableSibling (s : OptSystemState) (wasOpt : Bool) : OptSystemState :=
  match s.sibling with
  | .enabled armedText =>
    if wasOpt && armedText then
      kickOptimizer { s with sibling := .cooling s.curGen }
    else
      let s1 := { s with sibling := .disabled }
      if !s1.allDisarmed && getOptimizedKprobeForSibling s1 then
        optimizeKprobe s1
      else
        s1
  | _ => s

def unregisterSibling (s : OptSystemState) : OptSystemState :=
  match s.sibling with
  | .disabled =>
    let s1 := { s with sibling := .unregistered }
    if !s1.allDisarmed && getOptimizedKprobeForSibling s1 then
      optimizeKprobe s1
    else
      s1
  | .enabled _ =>
    let s1 := { s with sibling := .unregistered }
    if !s1.allDisarmed && getOptimizedKprobeForSibling s1 then
      optimizeKprobe s1
    else
      s1
  | _ => s

-- ============================================================================
-- Global Toggles, CPU Execution & Module Unload
-- ============================================================================

/-- `optimize_all_kprobes()` / `unoptimize_all_kprobes()` (`kernel/kprobes.c:1185`). -/
def setAllowOptimization (v : ModelVersion) (s : OptSystemState) (allow : Bool) : OptSystemState :=
  if allow then
    if s.allowOptimization then
      s
    else
      let s1 := { s with allowOptimization := true }
      if s1.probe.allocated && s1.probe.hashed && !kprobeDisabled s1.probe then
        optimizeKprobe s1
      else
        s1
  else
    if !s.allowOptimization then
      s
    else
      let s1 := { s with allowOptimization := false }
      if s1.probe.allocated && s1.probe.hashed && !kprobeDisabled s1.probe then
        unoptimizeKprobe v s1 false
      else
        s1

/-- `flush_unoptimizing_kprobes()` (`kernel/kprobes.c`): synchronously unoptimizes
    and disarms any disabled or unused probes still queued on `cur->unoptimizing_list`
    before `disarm_all_kprobes()` releases `kprobe_mutex` in
    `wait_for_kprobe_optimizer_locked()`. -/
def flushUnoptimizingKprobes (v : ModelVersion) (s : OptSystemState) : OptSystemState :=
  if s.probe.queue == .unoptimizing s.curGen then
    kickOptimizer (doUnoptimizeGen v s s.curGen)
  else
    s

/-- Models `synchronize_rcu_tasks()` draining all preempted tasks inside
    `op->optinsn.insn` / `optimized_callback()` and tail regions (as well as
    `synchronize_rcu()` draining non-preemptible breakpoint handlers) after
    text patching has removed live jumps and breakpoints. -/
def synchronizeRcuTasks (s : OptSystemState) : OptSystemState :=
  if s.probe.allocated then
    { s with
        probe :=
          { s.probe with
              tailReaders := .clear
              optinsnReaders := .clear } }
  else
    s

/-- `arm_all_kprobes()` / `disarm_all_kprobes()` (`kernel/kprobes.c:3367`). -/
def setAllDisarmed (v : ModelVersion) (s : OptSystemState) (disarm : Bool) : OptSystemState :=
  if !disarm then
    if !s.allDisarmed || (v == .currentHead && optimizerBusy v s) then
      -- Already armed, or serialized behind `disarm_all_kprobes()` via `kprobes_enabled_mutex`.
      s
    else
      let s1 := { s with allDisarmed := false }
      let s2 :=
        if s1.probe.allocated && s1.probe.hashed && !kprobeDisabled s1.probe then
          armAggrKprobe v s1
        else
          s1
      match s2.sibling with
      | .enabled false =>
        let s3 :=
          if getOptimizedKprobeForSibling s2 then
            unoptimizeKprobe v s2 true
          else
            s2
        { s3 with sibling := .enabled true }
      | _ => s2
  else
    if s.allDisarmed then
      s
    else
      let s1 := { s with allDisarmed := true }
      let s2 :=
        if s1.probe.allocated && s1.probe.hashed && !kprobeDisabled s1.probe then
          disarmAggrKprobe v s1
        else if v == .verifiedFix && s1.probe.allocated && s1.probe.hashed &&
                queuedUnopt s1.probe then
          unoptimizeKprobe v s1 true
        else
          s1
      let s2b :=
        match v with
        | .currentHead =>
          -- v6 Patch 3/5: flush `cur->unoptimizing_list` + `synchronize_rcu()`,
          -- then asynchronously drain optprobe Tasks RCU GPs via
          -- `wait_for_kprobe_optimizer_locked()` with `kprobe_mutex` dropped.
          flushUnoptimizingKprobes v s2
        | .verifiedFix => synchronizeRcuTasks s2
        | .preFixes => s2
      match s2b.sibling with
      | .enabled true => { s2b with sibling := .enabled false }
      | _ => s2b

/-- Models whether `optimized_callback()` -> `opt_pre_handler()` can invoke a
    child handler — either via a live `JMP.d32` in text OR via a task previously
    preempted inside `op->optinsn.insn` / `optimized_callback()`
    (`optinsnReaders != .clear`) resuming once `!kprobeDisabled`.
    In v5 Patch 3/5 (`261a8bdd47ca`), `opt_pre_handler()` stays completely
    unmodified; safety is guaranteed because `disarm_all_kprobes()` calls both
    `flush_unoptimizing_kprobes()` and `synchronize_rcu_tasks()` before
    releasing `kprobe_mutex`. -/
def optPreHandlerFires (s : OptSystemState) : Bool :=
  s.probe.allocated && !kprobeDisabled s.probe &&
    (s.probe.text == .jmp32 || s.probe.optinsnReaders != .clear)

/-- Models `kprobe_int3_handler()` -> `aggr_pre_handler()` firing condition
    (`kernel/kprobes.c:1629`). -/
def aggrPreHandlerFires (s : OptSystemState) : Bool :=
  s.probe.allocated && s.probe.text == .int3 && !kprobeDisabled s.probe

/-- Models a CPU task hitting/executing the probed code region at `addr`. -/
def cpuExecProbe (s : OptSystemState) : OptSystemState :=
  if !s.probe.allocated || s.probe.flagGone then
    s
  else
    let p := s.probe
    let tail' := if tailOpen p then .active else p.tailReaders
    let opt' := if optinsnOpen p then .active else p.optinsnReaders
    { s with probe := { p with tailReaders := tail', optinsnReaders := opt' } }

/-- `kprobes_module_callback(MODULE_STATE_GOING)` -> `kill_kprobe()` (`kernel/kprobes.c:2729`).
    At `MODULE_STATE_GOING`, module exit has already drained callers of module `.text`. -/
def killModule (s : OptSystemState) : OptSystemState :=
  if !s.probe.allocated || !s.probe.hashed || s.probe.flagGone then
    s
  else if s.probe.tailReaders != .clear || s.probe.optinsnReaders != .clear ||
          s.sibling != .unregistered then
    s
  else
    let p1 :=
      { s.probe with
          flagGone := true
          hasPost := false
          text := .orig }
    let s1 := { s with probe := p1 }
    if s1.probe.queue != .none then
      if kprobeUnused s1.probe then
        if queuedUnopt s1.probe || queuedCooling s1.probe then
          kickOptimizer
            { s1 with
                probe :=
                  { s1.probe with
                      hashed := false
                      flagOptimized := false
                      queue := .freeing s1.curGen } }
        else if queuedFreeing s1.probe then
          { s1 with probe := { s1.probe with flagOptimized := false } }
        else
          { s1 with
              probe :=
                { s1.probe with
                    flagOptimized := false
                    optReady := false
                    queue := .none } }
      else
        { s1 with
            probe :=
              { s1.probe with
                  flagOptimized := false
                  optReady := false
                  queue := .none } }
    else
      { s1 with
          probe :=
            { s1.probe with
                flagOptimized := false
                optReady := false } }

/-- Top-level transition function for the Kprobes / Optprobe state machine. -/
def optStep (v : ModelVersion) (s : OptSystemState) (a : OptAction) : OptSystemState :=
  match a with
  | .registerChild cid dis post canOpt => registerChild v s cid dis post canOpt
  | .unregisterChild cid => unregisterChild v s cid
  | .enableChild cid => enableChild v s cid
  | .disableChild cid => disableChild v s cid
  | .registerSibling dis => registerSibling v s dis
  | .enableSibling => enableSibling v s
  | .disableSibling wasOpt => disableSibling s wasOpt
  | .unregisterSibling => unregisterSibling s
  | .setAllowOptimization allow => setAllowOptimization v s allow
  | .setAllDisarmed disarm => setAllDisarmed v s disarm
  | .cpuExecProbe => cpuExecProbe s
  | .optimizerStep => optimizerStep v s
  | .rcuTasksComplete g => rcuTasksComplete s g
  | .killModule => killModule s

def runOptTrace (v : ModelVersion) (s : OptSystemState) (acts : List OptAction) : OptSystemState :=
  acts.foldl (optStep v) s

end Kprobes
