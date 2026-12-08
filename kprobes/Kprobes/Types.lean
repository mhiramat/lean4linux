namespace Kprobes

/-- Kernel model variants compared in proofs and exhaustive BFS exploration. -/
inductive ModelVersion where
  /-- Historical generational optprobe before commits `c8c1e4096830` and `081f8fba975a`:
      - `force_unoptimize_kprobe()` leaves `op->list` empty instead of queueing `cooling_list`,
      - `__arm_kprobe()` unconditionally writes `INT3` even when `kprobe_queued_unopt(p)` is true. -/
  | preFixes
  /-- Exact behavior of current `linux/kernel/kprobes.c` + `arch/x86/kernel/kprobes/opt.c` (`HEAD`). -/
  | currentHead
  /-- Verified hardened model fixing two remaining corner cases in `currentHead`:
      1) `unoptimize_kprobe()` moves probes dequeued from `optimizing_list` to `cooling_list`
         (or `freeing_list` if `force && kprobe_unused`) so tasks that already detoured into
         `optinsn` via x86 `setup_detour_execution()` drain through a Tasks RCU grace period.
      2) `register_aggr_kprobe()` / `reuse_unused_kprobe()` does not leave an unused
         `unoptimizing_list` aggregator enabled/armed when the newly added child probe is
         `KPROBE_FLAG_DISABLED` or when `kprobes_all_disarmed` is set. -/
  | verifiedFix
  deriving Repr, DecidableEq, Hashable

/-- Generation slot index in `optprobe_gens[OPTPROBE_GEN_MAX]` (`OPTPROBE_GEN_MAX = 2`). -/
inductive GenId where
  | g0
  | g1
  deriving Repr, DecidableEq, Hashable

def GenId.next : GenId → GenId
  | .g0 => .g1
  | .g1 => .g0

/-- State of one `struct optprobe_generation` slot. -/
structure GenState where
  inFlight : Bool -- Dispatched via `call_rcu_tasks()` and not yet finalized
  ready    : Bool -- `optprobe_generation_rcu_cb()` has fired
  deriving Repr, DecidableEq, Hashable

def GenState.init : GenState :=
  { inFlight := false, ready := false }

def GenState.active (g : GenState) : Bool :=
  g.inFlight || g.ready

/-- Membership of `op->list` across the generational queues. -/
inductive ProbeQueue where
  | none
  | optimizing (g : GenId)
  | unoptimizing (g : GenId)
  | cooling (g : GenId)
  | freeing (g : GenId)
  deriving Repr, DecidableEq, Hashable

/-- Machine-code state at the probed instruction window `[addr, addr + 5)`. -/
inductive TextState where
  | orig      -- Original unpatched instruction bytes
  | int3      -- `0xcc` at byte 0 + original tail bytes `[1..4]`
  | jmp32     -- `0xe9` + 4-byte `rel32` jump displacement to `optinsn`
  | brokenJmp -- Corrupted jump: byte 0 overwritten with `0xcc` while `flagOptimized` & tail `rel32` remain
  deriving Repr, DecidableEq, Hashable

/-- Tracks preempted tasks executing inside a protected code region across `call_rcu_tasks()`. -/
inductive ReaderState where
  | clear               -- No task currently in the region
  | active              -- At least one task entered since the last `call_rcu_tasks()` snapshot
  | draining (g : GenId) -- Sealed prior to `call_rcu_tasks(g)`; drains when `g`'s GP completes
  deriving Repr, DecidableEq, Hashable

/-- Identifier for child `struct kprobe`s attached to the aggregator's `ap->list`. -/
inductive ChildId where
  | c0
  | c1
  deriving Repr, DecidableEq, Hashable

/-- Individual user `struct kprobe` linked onto `ap->list`. -/
structure ChildProbe where
  disabled : Bool -- `KPROBE_FLAG_DISABLED` on child
  hasPost  : Bool -- `kp->post_handler != NULL`
  deriving Repr, DecidableEq, Hashable

/-- State of an overlapping sibling kprobe at `addr + 1` (inside `p0`'s 5-byte `JMP.d32` tail). -/
inductive SiblingState where
  | unregistered               -- Not present in `kprobe_table`
  | enabled (armedText : Bool) -- Hashed & enabled in flags (`armedText = !allDisarmed`)
  | disabled                   -- Hashed & completely disarmed (`kprobe_disarmed == true`)
  | cooling (g : GenId)        -- Hashed & disabled in flags, but cooling on `g` (`!kprobe_disarmed`)
  deriving Repr, DecidableEq, Hashable

/-- State of `atomic_t optimizer_state` for `kprobe-optimizer` kthread. -/
inductive OptimizerThreadState where
  | idle
  | kicked
  | flushing
  deriving Repr, DecidableEq, Hashable

/-- Models `struct optimized_kprobe` (`ap` / `op`) at the primary address `addr`. -/
structure AggrProbe where
  allocated      : Bool
  hashed         : Bool               -- Linked in `kprobe_table`
  optReady       : Bool               -- `arch_prepared_optinsn(&op->optinsn)`
  flagDisabled   : Bool               -- `KPROBE_FLAG_DISABLED`
  flagOptimized  : Bool               -- `KPROBE_FLAG_OPTIMIZED`
  flagGone       : Bool               -- `KPROBE_FLAG_GONE`
  hasPost        : Bool               -- `ap->post_handler != NULL`
  queue          : ProbeQueue         -- `op->list` membership
  text           : TextState          -- x86 instruction bytes at `addr`
  child0         : Option ChildProbe
  child1         : Option ChildProbe
  tailReaders    : ReaderState        -- Tasks preempted in `[addr + 1, addr + 5)`
  optinsnReaders : ReaderState        -- Tasks preempted inside `op->optinsn.insn`
  deriving Repr, DecidableEq, Hashable

def AggrProbe.unallocated : AggrProbe :=
  { allocated := false
    hashed := false
    optReady := false
    flagDisabled := false
    flagOptimized := false
    flagGone := false
    hasPost := false
    queue := .none
    text := .orig
    child0 := none
    child1 := none
    tailReaders := .clear
    optinsnReaders := .clear }

def AggrProbe.getChild (p : AggrProbe) (c : ChildId) : Option ChildProbe :=
  match c with
  | .c0 => p.child0
  | .c1 => p.child1

def AggrProbe.setChild (p : AggrProbe) (c : ChildId) (v : Option ChildProbe) : AggrProbe :=
  match c with
  | .c0 => { p with child0 := v }
  | .c1 => { p with child1 := v }

/-- Global state of the Kprobes / Optprobe subsystem (`kernel/kprobes.c`). -/
structure OptSystemState where
  allowOptimization  : Bool                 -- `kprobes_allow_optimization`
  allDisarmed        : Bool                 -- `kprobes_all_disarmed`
  curGen             : GenId                -- `optprobe_cur_gen`
  gen0               : GenState             -- `optprobe_gens[0]`
  gen1               : GenState             -- `optprobe_gens[1]`
  optThread          : OptimizerThreadState -- `optimizer_state`
  probe              : AggrProbe            -- Primary `optimized_kprobe` at `addr`
  sibling            : SiblingState         -- Overlapping kprobe at `addr + 1`
  optinsnUafFault    : Bool                 -- Latched fault: `optinsn` freed while reader in-flight
  tailOverwriteFault : Bool                 -- Latched fault: `JMP.d32` overwrote live tail reader or armed sibling
  corruptTextFault   : Bool                 -- Latched fault: corrupted jump text (`brokenJmp`) or uncleaned text on free
  deriving Repr, DecidableEq, Hashable

def OptSystemState.init : OptSystemState :=
  { allowOptimization := true
    allDisarmed := false
    curGen := .g0
    gen0 := GenState.init
    gen1 := GenState.init
    optThread := .idle
    probe := AggrProbe.unallocated
    sibling := .unregistered
    optinsnUafFault := false
    tailOverwriteFault := false
    corruptTextFault := false }

def OptSystemState.getGen (s : OptSystemState) (g : GenId) : GenState :=
  match g with
  | .g0 => s.gen0
  | .g1 => s.gen1

def OptSystemState.setGen (s : OptSystemState) (g : GenId) (gs : GenState) : OptSystemState :=
  match g with
  | .g0 => { s with gen0 := gs }
  | .g1 => { s with gen1 := gs }

/-- Actions exercising the Kprobes + Optprobe generational state machine. -/
inductive OptAction where
  | registerChild (cid : ChildId) (disabled : Bool) (hasPost : Bool) (canOpt : Bool)
  | unregisterChild (cid : ChildId)
  | enableChild (cid : ChildId)
  | disableChild (cid : ChildId)
  | registerSibling (disabled : Bool)
  | enableSibling
  | disableSibling (wasOpt : Bool)
  | unregisterSibling
  | setAllowOptimization (allow : Bool)
  | setAllDisarmed (disarm : Bool)
  | cpuExecProbe
  | optimizerStep
  | rcuTasksComplete (g : GenId)
  | killModule
  deriving Repr, DecidableEq

-- ============================================================================
-- x86 Per-CPU Runtime (`arch/x86/kernel/kprobes/{core.c,opt.c}`) Types
-- ============================================================================

inductive X86ProbeId where
  | kpA
  | kpB
  deriving Repr, DecidableEq, Hashable

/-- Execution strategy chosen in `setup_singlestep()` on x86. -/
inductive X86InsnMode where
  | singlestep -- Out-of-line copy + 2nd `INT3` with `X86_EFLAGS_IF` cleared
  | boostable  -- Out-of-line copy + direct `JMP` back (`!CONFIG_PREEMPTION`)
  | emulated   -- Software-emulated control-flow / `IF`-modifier (`prepare_emulation`)
  | optDetour  -- `setup_detour_execution()` (`KPROBE_FLAG_OPTIMIZED`)
  deriving Repr, DecidableEq, Hashable

/-- `kcb->kprobe_status` values in `include/linux/kprobes.h`. -/
inductive KcbStatus where
  | hitActive -- `KPROBE_HIT_ACTIVE`
  | hitSS     -- `KPROBE_HIT_SS`
  | reenter   -- `KPROBE_REENTER`
  | hitSSDone -- `KPROBE_HIT_SSDONE`
  deriving Repr, DecidableEq, Hashable

/-- `struct prev_kprobe` saved inside `struct kprobe_ctlblk`. -/
structure PrevKprobe where
  kp         : Option X86ProbeId
  status     : KcbStatus
  oldFlags   : Bool
  savedFlags : Bool
  deriving Repr, DecidableEq, Hashable

/-- Outer active kprobe handler frame interrupted by single-level reentrancy. -/
inductive OuterFrame where
  | preHandler (pid : X86ProbeId) (mode : X86InsnMode) (hasPost : Bool) (savedRegsIF : Bool)
  | postHandler (pid : X86ProbeId) (savedRegsIF : Bool)
  | optCallback (pid : X86ProbeId) (savedRegsIF : Bool)
  deriving Repr, DecidableEq, Hashable

/-- Current execution location of an x86 CPU relative to kprobe handlers. -/
inductive X86PcLoc where
  | normalCode
  | inPreHandler (pid : X86ProbeId) (mode : X86InsnMode) (hasPost : Bool)
  | inSingleStep (pid : X86ProbeId) (hasPost : Bool) (reenterOuter : Option OuterFrame)
  | inPostHandler (pid : X86ProbeId)
  | inOptCallback (pid : X86ProbeId)
  | bugHalted
  deriving Repr, DecidableEq, Hashable

/-- Per-CPU x86 kprobe execution context (`current_kprobe` + `kprobe_ctlblk` + `pt_regs.flags`). -/
structure X86CpuState where
  pc            : X86PcLoc
  entryIF       : Bool              -- Interrupt flag of normal kernel code before kprobe entry
  regsIF        : Bool              -- Live `regs->flags & X86_EFLAGS_IF`
  currentKprobe : Option X86ProbeId -- `__this_cpu_read(current_kprobe)`
  kprobeStatus  : KcbStatus         -- `kcb->kprobe_status`
  oldFlags      : Bool              -- `kcb->kprobe_old_flags`
  savedFlags    : Bool              -- `kcb->kprobe_saved_flags`
  prev          : PrevKprobe        -- `kcb->prev_kprobe`
  nmissed       : Nat               -- `kp->nmissed` counter
  deriving Repr, DecidableEq, Hashable

def X86CpuState.init (irqEnabled : Bool := true) : X86CpuState :=
  { pc := .normalCode
    entryIF := irqEnabled
    regsIF := irqEnabled
    currentKprobe := none
    kprobeStatus := .hitActive
    oldFlags := false
    savedFlags := false
    prev := { kp := none, status := .hitActive, oldFlags := false, savedFlags := false }
    nmissed := 0 }

/-- Actions exercising the x86 Per-CPU kprobe runtime state machine. -/
inductive X86Action where
  | hitInt3 (pid : X86ProbeId) (mode : X86InsnMode) (hasPost : Bool) (preHandled : Bool)
  | advanceStep (emulNewIF : Option Bool)
  | pageFaultInSS
  | hitOptJump (pid : X86ProbeId)
  | setNormalIF (newIF : Bool)
  deriving Repr, DecidableEq

/-- 5-byte instruction window at `kp->addr` for x86 `JMP.d32` patching & recovery proofs. -/
structure Bytes5 where
  b0 : UInt8
  b1 : UInt8
  b2 : UInt8
  b3 : UInt8
  b4 : UInt8
  deriving Repr, DecidableEq

/-- `op->optinsn.copied_insn` (4 tail bytes overwritten by `JMP.d32` `rel32`). -/
structure Copied4 where
  c0 : UInt8
  c1 : UInt8
  c2 : UInt8
  c3 : UInt8
  deriving Repr, DecidableEq

end Kprobes
