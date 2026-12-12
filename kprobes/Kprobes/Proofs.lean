import Kprobes.Types
import Kprobes.Model
import Kprobes.X86

namespace Kprobes

-- ============================================================================
-- Part 1: x86 5-Byte Patching & `__recover_optprobed_insn()` Universal Proofs
-- ============================================================================

/-- Full optimize -> unoptimize (2-stage INT3 sync) -> disarm cycle restores exact original bytes. -/
theorem x86_opt_unopt_disarm_roundtrip (orig : Bytes5) (r0 r1 r2 r3 : UInt8) :
    let (armed, opc) := x86ArmWindow orig
    let (opt, copied) := x86OptimizeWindow armed r0 r1 r2 r3
    let st1 := x86UnoptimizeStage1 opt
    let st2 := x86UnoptimizeStage2 st1 copied
    x86DisarmWindow st2 opc = orig := by
  cases orig
  rfl

/-- Stage 1 of `arch_unoptimize_kprobe` immediately places `INT3` (`0xcc`) at byte 0
    before `smp_text_poke_sync_each_cpu()` modifies the 4 tail bytes. -/
theorem x86_unopt_stage1_is_int3 (orig : Bytes5) (r0 r1 r2 r3 : UInt8) :
    let (armed, _) := x86ArmWindow orig
    let (opt, _) := x86OptimizeWindow armed r0 r1 r2 r3
    (x86UnoptimizeStage1 opt).b0 = int3Opcode := by
  rfl

/-- `__recover_optprobed_insn()` recovers the exact original byte suffix at every offset `0..4`
    while `JMP.d32` is active in kernel text. -/
theorem x86_recoverOptprobedInsn_exact_while_optimized
    (orig : Bytes5) (r0 r1 r2 r3 : UInt8) (offs : Fin 5) :
    let (armed, opc) := x86ArmWindow orig
    let (opt, copied) := x86OptimizeWindow armed r0 r1 r2 r3
    x86RecoverOptprobedInsn opt opc copied offs = orig.suffix offs := by
  cases orig
  rcases offs with ⟨val, hlt⟩
  match val with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | n + 5 => omega

/-- `__recover_optprobed_insn()` also recovers the exact original byte suffix at every offset `0..4`
    during Stage 1 of `arch_unoptimize_kprobe()` (after `INT3` lands, before tail restore). -/
theorem x86_recoverOptprobedInsn_exact_during_stage1
    (orig : Bytes5) (r0 r1 r2 r3 : UInt8) (offs : Fin 5) :
    let (armed, opc) := x86ArmWindow orig
    let (opt, copied) := x86OptimizeWindow armed r0 r1 r2 r3
    let st1 := x86UnoptimizeStage1 opt
    x86RecoverOptprobedInsn st1 opc copied offs = orig.suffix offs := by
  cases orig
  rcases offs with ⟨val, hlt⟩
  match val with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | n + 5 => omega

-- ============================================================================
-- Part 2: Concrete Counterexamples & Regression Proofs (`preFixes` vs `currentHead` vs `verifiedFix`)
-- ============================================================================

/-- Historical commit `c8c1e4096830`: forced unoptimization (e.g. overlapping sibling probe armed)
    on an actively optimized probe left `op->list` empty instead of queueing `cooling_list`,
    allowing `unregister_kprobe()` to free `optinsn` while a task was preempted inside it. -/
def trace_hist_c8c1e4096830_force_unopt_uaf : List OptAction :=
  [ .registerChild .c0 false false true
  , .optimizerStep
  , .rcuTasksComplete .g0
  , .optimizerStep
  , .cpuExecProbe
  , .registerSibling false
  , .unregisterChild .c0
  ]

theorem preFixes_has_c8c1e4096830_force_unopt_uaf :
    let st := runOptTrace .preFixes OptSystemState.init trace_hist_c8c1e4096830_force_unopt_uaf
    st.optinsnUafFault = true := by
  decide

theorem currentHead_fixes_c8c1e4096830_force_unopt_uaf :
    let st := runOptTrace .currentHead OptSystemState.init trace_hist_c8c1e4096830_force_unopt_uaf
    st.optinsnUafFault = false ∧ st.probe.queue = .cooling .g1 := by
  decide

/-- Historical commit `081f8fba975a`: re-arming a disabled probe that is still queued on
    `unoptimizing_list` overwrote byte 0 of `JMP.d32` with `INT3` while dequeuing it with
    `KPROBE_FLAG_OPTIMIZED` still set. -/
def trace_hist_081f8fba975a_rearm_corrupts_jmp : List OptAction :=
  [ .registerChild .c0 false false true
  , .optimizerStep
  , .rcuTasksComplete .g0
  , .optimizerStep
  , .disableChild .c0
  , .registerChild .c1 false false true
  ]

theorem preFixes_has_081f8fba975a_corrupt_jmp :
    let st := runOptTrace .preFixes OptSystemState.init trace_hist_081f8fba975a_rearm_corrupts_jmp
    st.corruptTextFault = true ∧ st.probe.text = .brokenJmp := by
  decide

theorem currentHead_fixes_081f8fba975a_corrupt_jmp :
    let st := runOptTrace .currentHead OptSystemState.init trace_hist_081f8fba975a_rearm_corrupts_jmp
    st.corruptTextFault = false ∧ st.probe.text = .jmp32 := by
  decide

/-- Historical commit `c55722233c04`: when an overlapping sibling probe finishes `cooling_list`,
    the blocked primary probe must be retried for jump optimization. -/
def trace_hist_c55722233c04_sibling_cooling_reopt : List OptAction :=
  [ .registerSibling false
  , .registerChild .c0 false false true
  , .disableSibling true
  , .optimizerStep
  , .rcuTasksComplete .g0
  , .optimizerStep
  , .rcuTasksComplete .g1
  , .optimizerStep
  ]

theorem preFixes_leaves_sibling_blocked_probe_unoptimized :
    let st := runOptTrace .preFixes OptSystemState.init trace_hist_c55722233c04_sibling_cooling_reopt
    st.probe.text = .int3 ∧ st.probe.flagOptimized = false := by
  decide

theorem verifiedFix_reoptimizes_after_sibling_cools :
    let st := runOptTrace .verifiedFix OptSystemState.init trace_hist_c55722233c04_sibling_cooling_reopt
    st.probe.text = .jmp32 ∧ st.probe.flagOptimized = true := by
  decide

/-- New Finding 1 in `currentHead`: `optimize_kprobe()` sets `KPROBE_FLAG_OPTIMIZED` upon entering
    `optimizing_list`, so x86 `setup_detour_execution()` already detours `INT3` hits into `optinsn`.
    Dequeuing from `optimizing_list` in `unoptimize_kprobe()` via `list_del_init()` without
    `cooling_list` lets `unregister_kprobe()` free `optinsn` without a Tasks RCU grace period. -/
def trace_new_bug1_optimizing_dequeue_uaf : List OptAction :=
  [ .registerChild .c0 false false true
  , .cpuExecProbe
  , .unregisterChild .c0
  ]

theorem preFixes_has_new_bug1_optimizing_dequeue_uaf :
    let st := runOptTrace .preFixes OptSystemState.init trace_new_bug1_optimizing_dequeue_uaf
    st.optinsnUafFault = true := by
  decide

theorem currentHead_fixes_new_bug1_optimizing_dequeue_uaf :
    let st := runOptTrace .currentHead OptSystemState.init trace_new_bug1_optimizing_dequeue_uaf
    st.optinsnUafFault = false ∧ st.probe.allocated = true ∧
    st.probe.queue = .cooling .g0 := by
  decide

theorem verifiedFix_fixes_new_bug1_optimizing_dequeue_uaf :
    let st := runOptTrace .verifiedFix OptSystemState.init trace_new_bug1_optimizing_dequeue_uaf
    st.optinsnUafFault = false ∧ st.probe.allocated = true ∧
    st.probe.queue = .cooling .g0 := by
  decide

/-- New Finding 2 in `currentHead`: calling `enable_kprobe(child)` while `kprobes_all_disarmed`
    is true clears `KPROBE_FLAG_DISABLED` on the child without clearing it on the aggregator `ap`,
    so subsequent `arm_all_kprobes()` skips `ap` and leaves the enabled probe permanently unarmed. -/
def trace_new_bug2_enable_during_all_disarmed : List OptAction :=
  [ .registerChild .c0 true false true
  , .setAllDisarmed true
  , .enableChild .c0
  , .setAllDisarmed false
  ]

theorem preFixes_has_new_bug2_dead_enabled_probe :
    let st := runOptTrace .preFixes OptSystemState.init trace_new_bug2_enable_during_all_disarmed
    st.allDisarmed = false ∧ st.probe.child0 = some { disabled := false, hasPost := false } ∧
    st.probe.flagDisabled = true ∧ st.probe.text = .orig := by
  decide

theorem currentHead_fixes_new_bug2_enable_during_all_disarmed :
    let st := runOptTrace .currentHead OptSystemState.init trace_new_bug2_enable_during_all_disarmed
    st.allDisarmed = false ∧ st.probe.flagDisabled = false ∧
    st.probe.text = .int3 ∧ st.probe.queue = .optimizing .g0 := by
  decide

theorem verifiedFix_fixes_new_bug2_enable_during_all_disarmed :
    let st := runOptTrace .verifiedFix OptSystemState.init trace_new_bug2_enable_during_all_disarmed
    st.allDisarmed = false ∧ st.probe.flagDisabled = false ∧
    st.probe.text = .int3 ∧ st.probe.queue = .optimizing .g0 := by
  decide

/-- New Finding 3 in `currentHead`: rescuing an unused `unoptimizing_list` aggregator via
    `reuse_unused_kprobe()` while `kprobes_all_disarmed` is true clears `KPROBE_FLAG_DISABLED`
    on `ap`; `do_unoptimize_kprobes()` then writes `INT3` without disarming it, and subsequent
    `unregister_kprobe()` frees `ap` while leaving a dangling `INT3` in kernel text. -/
def trace_new_bug3_reuse_while_all_disarmed_dangling_int3 : List OptAction :=
  [ .registerChild .c0 false false true
  , .optimizerStep
  , .rcuTasksComplete .g0
  , .optimizerStep
  , .unregisterChild .c0
  , .setAllDisarmed true
  , .registerChild .c0 false false true
  , .optimizerStep
  , .rcuTasksComplete .g1
  , .optimizerStep
  , .unregisterChild .c0
  ]

theorem preFixes_has_new_bug3_dangling_int3 :
    let st := runOptTrace .preFixes OptSystemState.init
                trace_new_bug3_reuse_while_all_disarmed_dangling_int3
    st.corruptTextFault = true := by
  decide

set_option maxHeartbeats 400000 in
theorem currentHead_fixes_new_bug3_dangling_int3 :
    let st := runOptTrace .currentHead OptSystemState.init
                trace_new_bug3_reuse_while_all_disarmed_dangling_int3
    st.corruptTextFault = false ∧ st.probe = AggrProbe.unallocated := by
  decide

theorem verifiedFix_fixes_new_bug3_dangling_int3 :
    let st := runOptTrace .verifiedFix OptSystemState.init
                trace_new_bug3_reuse_while_all_disarmed_dangling_int3
    st.corruptTextFault = false ∧ st.probe = AggrProbe.unallocated := by
  decide

/-- v2 Patch 1/4 (`9a7a444a721b`): an optprobe unregistered while on `optimizing_list`
    is promoted from `cooling_list` to `freeing_list` on dispatch and reclaimed in
    a single Tasks RCU grace period (with 0 `optinsnUafFault`). -/
def trace_v2_optimizing_dequeue_one_gp_reclaim : List OptAction :=
  [ .registerChild .c0 false false true
  , .cpuExecProbe
  , .unregisterChild .c0
  , .optimizerStep
  , .rcuTasksComplete .g0
  , .optimizerStep
  ]

theorem currentHead_v2_reclaims_unused_cooling_in_one_gp :
    let st := runOptTrace .currentHead OptSystemState.init
                trace_v2_optimizing_dequeue_one_gp_reclaim
    st.optinsnUafFault = false ∧ st.probe = AggrProbe.unallocated := by
  decide

/-- v2 Patch 2/4 (`e70d330b4527`): registering a disabled child onto an unused
    `unoptimizing_list` aggregator (perf/tracefs attach pattern) and enabling it
    reuses `JMP.d32` directly with zero synchronous unoptimization/IPIs. -/
def trace_v2_disabled_reuse_jump_fastpath : List OptAction :=
  [ .registerChild .c0 false false true
  , .optimizerStep
  , .rcuTasksComplete .g0
  , .optimizerStep
  , .unregisterChild .c0
  , .registerChild .c0 true false true
  , .enableChild .c0
  ]

theorem currentHead_v2_disabled_reuse_preserves_jump_fastpath :
    let st := runOptTrace .currentHead OptSystemState.init
                trace_v2_disabled_reuse_jump_fastpath
    st.corruptTextFault = false ∧ st.probe.text = .jmp32 ∧
    st.probe.flagOptimized = true ∧ st.probe.queue = .none := by
  decide

/-- v4/v6 Patch 3/5 (`e4d59c9626cb`): `disarm_all_kprobes()` flushes
    `cur->unoptimizing_list` via `flush_unoptimizing_kprobes()` and drops
    `kprobe_mutex` in `wait_for_kprobe_optimizer_locked()`. Concurrent
    `enable_kprobe()` blocks until pending cooling/freeing Tasks RCU GPs
    complete, then clears `KPROBE_FLAG_DISABLED` with `text = .orig`,
    `optinsnReaders = .clear`, and neither handler able to fire. -/
def trace_v4_enable_unopt_while_all_disarmed : List OptAction :=
  [ .registerChild .c0 false false true
  , .optimizerStep
  , .rcuTasksComplete .g0
  , .optimizerStep
  , .disableChild .c0
  , .setAllDisarmed true
  , .enableChild .c0
  , .optimizerStep
  , .rcuTasksComplete .g1
  , .optimizerStep
  , .enableChild .c0
  ]

theorem currentHead_v4_enable_unopt_while_all_disarmed_safe :
    let st := runOptTrace .currentHead OptSystemState.init
                trace_v4_enable_unopt_while_all_disarmed
    st.allDisarmed = true ∧ st.probe.flagDisabled = false ∧
    st.probe.text = .orig ∧ queuedUnopt st.probe = false ∧
    st.probe.optinsnReaders = .clear ∧
    optPreHandlerFires st = false ∧ aggrPreHandlerFires st = false := by
  decide

/-- v4/v6 Patch 3/5 (`e4d59c9626cb`): the same `unoptimizing_list` flush +
    `wait_for_kprobe_optimizer_locked()` gate in `__register_kprobe()` closes
    the `register_aggr_kprobe()` race where a disabled non-unused aggregator is
    on `unoptimizing_list` and a new enabled child `c1` is registered while
    `kprobes_all_disarmed` is true. -/
def trace_v4_register_aggr_unopt_while_all_disarmed : List OptAction :=
  [ .registerChild .c0 false false true
  , .optimizerStep
  , .rcuTasksComplete .g0
  , .optimizerStep
  , .disableChild .c0
  , .setAllDisarmed true
  , .registerChild .c1 false false true
  ]

def trace_v6_register_aggr_unopt_after_async_drain : List OptAction :=
  trace_v4_register_aggr_unopt_while_all_disarmed ++
  [ .optimizerStep
  , .rcuTasksComplete .g1
  , .optimizerStep
  , .registerChild .c1 false false true
  ]

theorem preFixes_has_register_aggr_unopt_while_all_disarmed_fire :
    let st := runOptTrace .preFixes OptSystemState.init
                trace_v4_register_aggr_unopt_while_all_disarmed
    st.allDisarmed = true ∧ st.probe.text = .jmp32 ∧
    optPreHandlerFires st = true := by
  decide

theorem currentHead_v4_register_aggr_unopt_while_all_disarmed_safe :
    let st := runOptTrace .currentHead OptSystemState.init
                trace_v6_register_aggr_unopt_after_async_drain
    st.allDisarmed = true ∧ st.probe.flagDisabled = false ∧
    st.probe.text = .orig ∧ queuedUnopt st.probe = false ∧
    st.probe.optinsnReaders = .clear ∧
    optPreHandlerFires st = false ∧ aggrPreHandlerFires st = false := by
  decide

/-- v5/v6 Patch 3/5 (`e4d59c9626cb`): when a task was preempted inside
    `op->optinsn.insn` / `optimized_callback()` before `disarm_all_kprobes()`,
    `enable_kprobe()` blocks in `wait_for_kprobe_optimizer_locked()` while
    `kprobe_mutex` is dropped until the asynchronous Tasks RCU GP finishes,
    and `arm_all_kprobes()` is serialized by `kprobes_enabled_mutex`. -/
def trace_v5_cooling_preempted_reader_enable_while_all_disarmed : List OptAction :=
  [ .registerChild .c0 false false true
  , .optimizerStep
  , .rcuTasksComplete .g0
  , .optimizerStep
  , .cpuExecProbe
  , .disableChild .c0
  , .setAllDisarmed true
  , .enableChild .c0
  ]

def trace_v6_async_wait_drains_preempted_optinsn_readers : List OptAction :=
  trace_v5_cooling_preempted_reader_enable_while_all_disarmed ++
  [ .setAllDisarmed false
  , .optimizerStep
  , .rcuTasksComplete .g1
  , .optimizerStep
  , .enableChild .c0
  ]

theorem preFixes_has_cooling_preempted_reader_fires_while_all_disarmed :
    let st := runOptTrace .preFixes OptSystemState.init
                trace_v5_cooling_preempted_reader_enable_while_all_disarmed
    st.allDisarmed = true ∧ st.probe.optinsnReaders = .active := by
  decide

theorem currentHead_v6_blocks_enable_while_cooling_in_flight :
    let st := runOptTrace .currentHead OptSystemState.init
                trace_v5_cooling_preempted_reader_enable_while_all_disarmed
    st.allDisarmed = true ∧ optimizerBusy .currentHead st = true ∧
    st.probe.flagDisabled = true ∧ st.probe.text = .orig ∧
    optPreHandlerFires st = false ∧ aggrPreHandlerFires st = false := by
  decide

theorem currentHead_v5_drains_preempted_optinsn_readers_on_disarm_all :
    let st := runOptTrace .currentHead OptSystemState.init
                trace_v6_async_wait_drains_preempted_optinsn_readers
    st.allDisarmed = true ∧ optimizerBusy .currentHead st = false ∧
    st.probe.flagDisabled = false ∧ st.probe.text = .orig ∧
    queuedUnopt st.probe = false ∧ st.probe.optinsnReaders = .clear ∧
    optPreHandlerFires st = false ∧ aggrPreHandlerFires st = false := by
  decide

/-- v3/v4 Patch 2/5 (`6fce66c65ac5`): reusing an unused `unoptimizing_list`
    aggregator with a disabled probe that has `post_handler` forcibly unoptimizes
    and disarms it onto `cooling_list` instead of leaving a live jump behind. -/
def trace_v4_disabled_post_handler_reuse : List OptAction :=
  [ .registerChild .c0 false false true
  , .optimizerStep
  , .rcuTasksComplete .g0
  , .optimizerStep
  , .unregisterChild .c0
  , .registerChild .c0 true true true
  ]

theorem currentHead_v4_disabled_post_handler_reuse_disarms :
    let st := runOptTrace .currentHead OptSystemState.init
                trace_v4_disabled_post_handler_reuse
    st.corruptTextFault = false ∧ st.probe.flagDisabled = true ∧
    st.probe.text = .orig ∧ st.probe.queue = .cooling .g1 := by
  decide

-- ============================================================================
-- Part 3: Universal Inductive Safety Proof for x86 Per-CPU Runtime (`X86WellFormed`)
-- ============================================================================

def outerFrameWF (s : X86CpuState) (fr : OuterFrame) : Prop :=
  match fr with
  | .preHandler opid _ _ sif =>
    s.savedFlags = sif ∧ s.oldFlags = sif ∧
    s.prev.kp = some opid ∧ s.prev.status ≠ .reenter ∧
    s.prev.savedFlags = s.entryIF ∧ s.prev.oldFlags = s.entryIF
  | .postHandler opid sif =>
    s.savedFlags = sif ∧ s.oldFlags = sif ∧
    s.prev.kp = some opid ∧ s.prev.status = .hitSSDone ∧
    s.prev.savedFlags = s.entryIF ∧ s.prev.oldFlags = s.entryIF
  | .optCallback opid sif =>
    s.savedFlags = sif ∧ s.oldFlags = sif ∧
    s.prev.kp = some opid ∧ s.prev.status = .hitActive

/-- Inductive invariant for x86 Per-CPU kprobe execution (`current_kprobe`, `kprobe_ctlblk`, `IF`). -/
def X86WellFormed (s : X86CpuState) : Prop :=
  match s.pc with
  | .normalCode =>
    s.currentKprobe = none ∧ s.regsIF = s.entryIF
  | .inPreHandler pid _ _ =>
    s.currentKprobe = some pid ∧ s.kprobeStatus ≠ .reenter ∧
    s.savedFlags = s.entryIF ∧ s.oldFlags = s.entryIF
  | .inPostHandler pid =>
    s.currentKprobe = some pid ∧ s.kprobeStatus = .hitSSDone ∧
    s.savedFlags = s.entryIF ∧ s.oldFlags = s.entryIF
  | .inOptCallback pid =>
    s.currentKprobe = some pid ∧ s.kprobeStatus = .hitActive
  | .inSingleStep pid _ none =>
    s.currentKprobe = some pid ∧ s.kprobeStatus = .hitSS ∧
    s.regsIF = false ∧ s.savedFlags = s.entryIF ∧ s.oldFlags = s.entryIF
  | .inSingleStep pid _ (some outer) =>
    s.currentKprobe = some pid ∧ s.kprobeStatus = .reenter ∧
    s.regsIF = false ∧ outerFrameWF s outer
  | .bugHalted => False

theorem init_x86WellFormed (irq : Bool) : X86WellFormed (X86CpuState.init irq) := by
  simp [X86WellFormed, X86CpuState.init]

private theorem x86HitInt3_preserves_wf {s : X86CpuState} (h : X86WellFormed s)
    (pid : X86ProbeId) (mode : X86InsnMode) (hasPost : Bool) (preHandled : Bool) :
    X86WellFormed (x86HitInt3 s pid mode hasPost preHandled) := by
  rcases s with ⟨pc, entryIF, regsIF, cur, st, oldF, savF, prev, nm⟩
  cases pc with
  | bugHalted => exact False.elim h
  | normalCode =>
    dsimp [X86WellFormed] at h
    rcases h with ⟨_, hif⟩
    cases preHandled <;> simp [x86HitInt3, setCurrentKprobe, X86WellFormed, hif]
  | inSingleStep _ _ _ =>
    simpa [x86HitInt3] using h
  | inPreHandler opid omode opost =>
    dsimp [X86WellFormed] at h
    rcases h with ⟨hcur, hst, hsav, hold⟩
    cases st with
    | reenter => exact False.elim (hst rfl)
    | hitActive | hitSS | hitSSDone =>
      cases mode <;>
        simp [x86HitInt3, x86ReenterKprobe, savePreviousKprobe, setCurrentKprobe,
          restorePreviousKprobe, resumeFromOuterFrame, X86WellFormed, outerFrameWF,
          hcur, hsav, hold]
  | inPostHandler opid =>
    dsimp [X86WellFormed] at h
    rcases h with ⟨hcur, hst, hsav, hold⟩
    subst hst
    cases mode <;>
      simp [x86HitInt3, x86ReenterKprobe, savePreviousKprobe, setCurrentKprobe,
        restorePreviousKprobe, resumeFromOuterFrame, X86WellFormed, outerFrameWF,
        hcur, hsav, hold]
  | inOptCallback opid =>
    dsimp [X86WellFormed] at h
    rcases h with ⟨hcur, hst⟩
    subst hst
    cases mode <;>
      simp [x86HitInt3, x86ReenterKprobe, savePreviousKprobe, setCurrentKprobe,
        restorePreviousKprobe, resumeFromOuterFrame, X86WellFormed, outerFrameWF, hcur]

private theorem x86AdvanceStep_preserves_wf {s : X86CpuState} (h : X86WellFormed s)
    (emulNewIF : Option Bool) :
    X86WellFormed (x86AdvanceStep s emulNewIF) := by
  rcases s with ⟨pc, entryIF, regsIF, cur, st, oldF, savF, prev, nm⟩
  cases pc with
  | bugHalted => exact False.elim h
  | normalCode => exact h
  | inPreHandler pid mode hasPost =>
    dsimp [X86WellFormed] at h
    rcases h with ⟨hcur, _, hsav, hold⟩
    cases mode with
    | optDetour | boostable =>
      simp [x86AdvanceStep, X86WellFormed, hsav]
    | singlestep =>
      simp [x86AdvanceStep, X86WellFormed, hcur, hsav, hold]
    | emulated =>
      cases emulNewIF <;>
        (cases hasPost with
         | false => simp [x86AdvanceStep, X86WellFormed]
         | true => simp [x86AdvanceStep, X86WellFormed, hcur])
  | inSingleStep pid hasPost outerOpt =>
    cases outerOpt with
    | none =>
      dsimp [X86WellFormed] at h
      rcases h with ⟨hcur, _, hrif, hsav, hold⟩
      cases hasPost <;>
        simp [x86AdvanceStep, X86WellFormed, hcur, hrif, hsav, hold]
    | some outer =>
      dsimp [X86WellFormed] at h
      rcases h with ⟨_, _, hrif, houter⟩
      cases outer with
      | preHandler opid omode opost sif =>
        dsimp [outerFrameWF] at houter
        rcases houter with ⟨hsav, _, hpkp, hpst, hpsav, hpold⟩
        simp [x86AdvanceStep, restorePreviousKprobe, resumeFromOuterFrame,
          X86WellFormed, hrif, hsav, hpkp, hpst, hpsav, hpold]
      | postHandler opid sif =>
        dsimp [outerFrameWF] at houter
        rcases houter with ⟨hsav, _, hpkp, hpst, hpsav, hpold⟩
        simp [x86AdvanceStep, restorePreviousKprobe, resumeFromOuterFrame,
          X86WellFormed, hrif, hsav, hpkp, hpst, hpsav, hpold]
      | optCallback opid sif =>
        dsimp [outerFrameWF] at houter
        rcases houter with ⟨hsav, _, hpkp, hpst⟩
        simp [x86AdvanceStep, restorePreviousKprobe, resumeFromOuterFrame,
          X86WellFormed, hrif, hsav, hpkp, hpst]
  | inPostHandler pid =>
    dsimp [X86WellFormed] at h
    rcases h with ⟨_, _, hsav, _⟩
    simp [x86AdvanceStep, X86WellFormed, hsav]
  | inOptCallback pid =>
    simp [x86AdvanceStep, X86WellFormed]

private theorem x86PageFaultInSS_preserves_wf {s : X86CpuState} (h : X86WellFormed s) :
    X86WellFormed (x86PageFaultInSS s) := by
  rcases s with ⟨pc, entryIF, regsIF, cur, st, oldF, savF, prev, nm⟩
  cases pc with
  | bugHalted => exact False.elim h
  | normalCode | inPreHandler _ _ _ | inPostHandler _ | inOptCallback _ =>
    simpa [x86PageFaultInSS] using h
  | inSingleStep pid hasPost outerOpt =>
    cases outerOpt with
    | none =>
      dsimp [X86WellFormed] at h
      rcases h with ⟨_, _, hrif, _, hold⟩
      simp [x86PageFaultInSS, X86WellFormed, hrif, hold]
    | some outer =>
      dsimp [X86WellFormed] at h
      rcases h with ⟨_, _, hrif, houter⟩
      cases outer with
      | preHandler opid omode opost sif =>
        dsimp [outerFrameWF] at houter
        rcases houter with ⟨_, hold, hpkp, hpst, hpsav, hpold⟩
        simp [x86PageFaultInSS, restorePreviousKprobe, resumeFromOuterFrame,
          X86WellFormed, hrif, hold, hpkp, hpst, hpsav, hpold]
      | postHandler opid sif =>
        dsimp [outerFrameWF] at houter
        rcases houter with ⟨_, hold, hpkp, hpst, hpsav, hpold⟩
        simp [x86PageFaultInSS, restorePreviousKprobe, resumeFromOuterFrame,
          X86WellFormed, hrif, hold, hpkp, hpst, hpsav, hpold]
      | optCallback opid sif =>
        dsimp [outerFrameWF] at houter
        rcases houter with ⟨_, hold, hpkp, hpst⟩
        simp [x86PageFaultInSS, restorePreviousKprobe, resumeFromOuterFrame,
          X86WellFormed, hrif, hold, hpkp, hpst]

private theorem x86HitOptJump_preserves_wf {s : X86CpuState} (h : X86WellFormed s)
    (pid : X86ProbeId) :
    X86WellFormed (x86HitOptJump s pid) := by
  rcases s with ⟨pc, entryIF, regsIF, cur, st, oldF, savF, prev, nm⟩
  cases pc with
  | bugHalted => exact False.elim h
  | normalCode =>
    simp [x86HitOptJump, X86WellFormed]
  | inSingleStep _ _ _ =>
    simpa [x86HitOptJump] using h
  | inPreHandler _ _ _ | inPostHandler _ | inOptCallback _ =>
    simpa [x86HitOptJump, X86WellFormed] using h

theorem x86Step_preserves_wf {s : X86CpuState} (h : X86WellFormed s) (a : X86Action) :
    X86WellFormed (x86Step s a) := by
  cases a with
  | hitInt3 pid mode hasPost preHandled =>
    exact x86HitInt3_preserves_wf h pid mode hasPost preHandled
  | advanceStep emulNewIF =>
    exact x86AdvanceStep_preserves_wf h emulNewIF
  | pageFaultInSS =>
    exact x86PageFaultInSS_preserves_wf h
  | hitOptJump pid =>
    exact x86HitOptJump_preserves_wf h pid
  | setNormalIF newIF =>
    rcases s with ⟨pc, entryIF, regsIF, cur, st, oldF, savF, prev, nm⟩
    cases pc with
    | normalCode =>
      dsimp [X86WellFormed] at h
      simp [x86Step, X86WellFormed, h.1]
    | _ =>
      simpa [x86Step] using h

theorem runX86Trace_preserves_wf {s : X86CpuState} (h : X86WellFormed s)
    (tr : List X86Action) :
    X86WellFormed (runX86Trace s tr) := by
  induction tr generalizing s with
  | nil => exact h
  | cons a rest ih => exact ih (x86Step_preserves_wf h a)

/-- Universal x86 Theorem 1: Blacklist-compliant kprobes never trigger double-reentrancy `BUG()`. -/
theorem x86_never_bug_halts (irq : Bool) (tr : List X86Action) :
    (runX86Trace (X86CpuState.init irq) tr).pc ≠ .bugHalted := by
  have hwf := runX86Trace_preserves_wf (init_x86WellFormed irq) tr
  intro hbug
  unfold X86WellFormed at hwf
  rw [hbug] at hwf
  exact hwf

/-- Universal x86 Theorem 2: Out-of-line single-stepping always executes with `X86_EFLAGS_IF = 0`. -/
theorem x86_singlestep_always_disables_irq (irq : Bool) (tr : List X86Action)
    (pid : X86ProbeId) (hasPost : Bool) (outer : Option OuterFrame) :
    let st := runX86Trace (X86CpuState.init irq) tr
    st.pc = .inSingleStep pid hasPost outer → st.regsIF = false := by
  intro st hpc
  have hwf := runX86Trace_preserves_wf (init_x86WellFormed irq) tr
  change X86WellFormed st at hwf
  unfold X86WellFormed at hwf
  rw [hpc] at hwf
  cases outer with
  | none => exact hwf.2.2.1
  | some _ => exact hwf.2.2.1

/-- Universal x86 Theorem 3: Returning to normal kernel code always clears `current_kprobe`
    and restores the exact architectural interrupt flag `entryIF`. -/
theorem x86_normal_code_preserves_irq_and_clears_current (irq : Bool) (tr : List X86Action) :
    let st := runX86Trace (X86CpuState.init irq) tr
    st.pc = .normalCode → st.currentKprobe = none ∧ st.regsIF = st.entryIF := by
  intro st hpc
  have hwf := runX86Trace_preserves_wf (init_x86WellFormed irq) tr
  change X86WellFormed st at hwf
  unfold X86WellFormed at hwf
  rw [hpc] at hwf
  exact hwf

end Kprobes
