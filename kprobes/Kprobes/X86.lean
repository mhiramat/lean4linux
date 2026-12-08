import Kprobes.Types

namespace Kprobes

-- ============================================================================
-- Part 1: x86 Per-CPU Runtime State Machine (`arch/x86/kernel/kprobes/core.c`)
-- ============================================================================

def savePreviousKprobe (s : X86CpuState) : PrevKprobe :=
  { kp := s.currentKprobe
    status := s.kprobeStatus
    oldFlags := s.oldFlags
    savedFlags := s.savedFlags }

def restorePreviousKprobe (s : X86CpuState) : X86CpuState :=
  { s with
      currentKprobe := s.prev.kp
      kprobeStatus := s.prev.status
      oldFlags := s.prev.oldFlags
      savedFlags := s.prev.savedFlags }

def setCurrentKprobe (s : X86CpuState) (pid : X86ProbeId) (irqFlag : Bool) : X86CpuState :=
  { s with
      currentKprobe := some pid
      savedFlags := irqFlag
      oldFlags := irqFlag }

def resumeFromOuterFrame (s : X86CpuState) (fr : OuterFrame) : X86CpuState :=
  match fr with
  | .preHandler pid mode hasPost sif =>
    { s with pc := .inPreHandler pid mode hasPost, regsIF := sif }
  | .postHandler pid sif =>
    { s with pc := .inPostHandler pid, regsIF := sif }
  | .optCallback pid sif =>
    { s with pc := .inOptCallback pid, regsIF := sif }

/-- `reenter_kprobe()` + `setup_singlestep(..., reenter = 1)` (`core.c:859, 934`). -/
def x86ReenterKprobe (s : X86CpuState) (innerPid : X86ProbeId) (mode : X86InsnMode)
    (hasPost : Bool) (outer : OuterFrame) : X86CpuState :=
  match s.kprobeStatus with
  | .reenter =>
    -- Double reentrancy raises `BUG()` (`core.c:944-953`).
    { s with pc := .bugHalted }
  | .hitActive | .hitSS | .hitSSDone =>
    let sMissed := { s with nmissed := s.nmissed + 1 }
    match mode with
    | .optDetour | .boostable =>
      -- `if (!reenter) reset_current_kprobe()`: leaves `current_kprobe` & `kcb` intact!
      resumeFromOuterFrame sMissed outer
    | .emulated =>
      -- Saves & immediately restores `prev_kprobe` in `kprobe_post_process()`.
      let prev := savePreviousKprobe sMissed
      let s1 := setCurrentKprobe { sMissed with prev := prev } innerPid sMissed.regsIF
      let s2 := { s1 with kprobeStatus := .reenter }
      let s3 := restorePreviousKprobe s2
      resumeFromOuterFrame s3 outer
    | .singlestep =>
      let prev := savePreviousKprobe sMissed
      let s1 := setCurrentKprobe { sMissed with prev := prev } innerPid sMissed.regsIF
      { s1 with
          pc := .inSingleStep innerPid hasPost (some outer)
          kprobeStatus := .reenter
          regsIF := false }

/-- `kprobe_int3_handler()` on 1st `INT3` hit (`core.c:974`). -/
def x86HitInt3 (s : X86CpuState) (pid : X86ProbeId) (mode : X86InsnMode)
    (hasPost : Bool) (preHandled : Bool) : X86CpuState :=
  match s.pc with
  | .bugHalted => s
  | .normalCode =>
    -- Top-level kprobe hit (`kprobe_running() == NULL`)
    let s1 := setCurrentKprobe s pid s.regsIF
    let s2 := { s1 with kprobeStatus := .hitActive }
    if preHandled then
      -- `p->pre_handler(p, regs) != 0`: skip single-stepping and `reset_current_kprobe()`
      { s2 with currentKprobe := none, pc := .normalCode }
    else
      -- Interrupt gate clears live `IF` while executing inside `kprobe_int3_handler`
      { s2 with pc := .inPreHandler pid mode hasPost, regsIF := false }
  | .inPreHandler outerPid outerMode outerPost =>
    x86ReenterKprobe s pid mode hasPost (.preHandler outerPid outerMode outerPost s.regsIF)
  | .inPostHandler outerPid =>
    x86ReenterKprobe s pid mode hasPost (.postHandler outerPid s.regsIF)
  | .inOptCallback outerPid =>
    x86ReenterKprobe s pid mode hasPost (.optCallback outerPid s.regsIF)
  | .inSingleStep _ _ _ =>
    -- Out-of-line single-step slot is blacklisted/non-probed and runs with IRQs disabled.
    s

/-- Advances execution:
    - finishes `pre_handler` -> `setup_singlestep(..., reenter = 0)`,
    - hits 2nd `INT3` in `inSingleStep` -> `resume_singlestep` + `kprobe_post_process`,
    - finishes `post_handler` / `optimized_callback` -> returns to `normalCode`. -/
def x86AdvanceStep (s : X86CpuState) (emulNewIF : Option Bool) : X86CpuState :=
  match s.pc with
  | .normalCode | .bugHalted => s
  | .inPreHandler pid mode hasPost =>
    match mode with
    | .optDetour | .boostable =>
      -- `setup_detour_execution()` / boostable: restores interrupted `regs->flags.IF` via `IRET`
      -- and resets `current_kprobe` to `NULL`.
      { s with
          pc := .normalCode
          currentKprobe := none
          regsIF := s.savedFlags }
    | .emulated =>
      -- Software emulation (`kprobe_emulate_ifmodifiers` may intentionally update `IF`)
      let targetIF := match emulNewIF with | some b => b | none => s.savedFlags
      let s1 := { s with kprobeStatus := .hitSSDone, entryIF := targetIF }
      if hasPost then
        { s1 with
            pc := .inPostHandler pid
            savedFlags := targetIF
            oldFlags := targetIF
            regsIF := false }
      else
        { s1 with
            pc := .normalCode
            currentKprobe := none
            regsIF := targetIF }
    | .singlestep =>
      -- Clears `X86_EFLAGS_IF` (`regs->flags &= ~X86_EFLAGS_IF`) and `IRET`s to `ainsn.insn`
      { s with
          pc := .inSingleStep pid hasPost none
          kprobeStatus := .hitSS
          regsIF := false }
  | .inSingleStep pid hasPost outerOpt =>
    -- 2nd `INT3` hit (`kprobe_is_ss(kcb)`): `resume_singlestep` + `kprobe_post_process`
    let restoredIF := s.regsIF || s.savedFlags
    match outerOpt with
    | some outer =>
      -- `kcb->kprobe_status == KPROBE_REENTER`: `restore_previous_kprobe(kcb)`
      let s1 := restorePreviousKprobe { s with regsIF := restoredIF }
      resumeFromOuterFrame s1 outer
    | none =>
      let s1 := { s with kprobeStatus := .hitSSDone }
      if hasPost then
        { s1 with pc := .inPostHandler pid, regsIF := false }
      else
        { s1 with
            pc := .normalCode
            currentKprobe := none
            regsIF := restoredIF }
  | .inPostHandler _ =>
    -- `reset_current_kprobe()` and `IRET` back to normal code with `savedFlags`
    { s with
        pc := .normalCode
        currentKprobe := none
        regsIF := s.savedFlags }
  | .inOptCallback _ =>
    -- `__this_cpu_write(current_kprobe, NULL)` and `popfq` restoring interrupted `entryIF`
    { s with
        pc := .normalCode
        currentKprobe := none
        regsIF := s.entryIF }

/-- `kprobe_fault_handler()` when the single-stepped instruction in `ainsn.insn` faults (`core.c:1029`). -/
def x86PageFaultInSS (s : X86CpuState) : X86CpuState :=
  match s.pc with
  | .inSingleStep _ _ outerOpt =>
    let restoredIF := s.regsIF || s.oldFlags
    match outerOpt with
    | some outer =>
      let s1 := restorePreviousKprobe { s with regsIF := restoredIF }
      resumeFromOuterFrame s1 outer
    | none =>
      { s with
          pc := .normalCode
          currentKprobe := none
          regsIF := restoredIF }
  | _ => s

/-- Direct `JMP.d32` entry into `optprobe_template_entry` -> `optimized_callback()` (`opt.c:173`). -/
def x86HitOptJump (s : X86CpuState) (pid : X86ProbeId) : X86CpuState :=
  match s.pc with
  | .bugHalted | .inSingleStep _ _ _ => s
  | .normalCode =>
    -- `kprobe_running() == NULL`: sets `current_kprobe`, `KPROBE_HIT_ACTIVE`, calls `opt_pre_handler`
    { s with
        pc := .inOptCallback pid
        currentKprobe := some pid
        kprobeStatus := .hitActive }
  | .inPreHandler _ _ _ | .inPostHandler _ | .inOptCallback _ =>
    -- `if (kprobe_running()) kprobes_inc_nmissed_count(&op->kp);`
    { s with nmissed := s.nmissed + 1 }

/-- Top-level transition function for x86 Per-CPU kprobe execution. -/
def x86Step (s : X86CpuState) (a : X86Action) : X86CpuState :=
  match a with
  | .hitInt3 pid mode hasPost preHandled => x86HitInt3 s pid mode hasPost preHandled
  | .advanceStep emulNewIF => x86AdvanceStep s emulNewIF
  | .pageFaultInSS => x86PageFaultInSS s
  | .hitOptJump pid => x86HitOptJump s pid
  | .setNormalIF newIF =>
    match s.pc with
    | .normalCode => { s with entryIF := newIF, regsIF := newIF }
    | _ => s

def runX86Trace (s : X86CpuState) (acts : List X86Action) : X86CpuState :=
  acts.foldl x86Step s

-- ============================================================================
-- Part 2: x86 5-Byte `JMP.d32` Patching & `__recover_optprobed_insn()` (`opt.c`)
-- ============================================================================

def int3Opcode : UInt8 := 0xcc
def jmp32Opcode : UInt8 := 0xe9

def Bytes5.toList (w : Bytes5) : List UInt8 :=
  [w.b0, w.b1, w.b2, w.b3, w.b4]

def Bytes5.suffix (w : Bytes5) (offs : Fin 5) : List UInt8 :=
  w.toList.drop offs.val

/-- `arch_prepare_kprobe` + `arch_arm_kprobe`: saves `p->opcode = buf[0]` and pokes `INT3`. -/
def x86ArmWindow (orig : Bytes5) : Bytes5 × UInt8 :=
  ({ orig with b0 := int3Opcode }, orig.b0)

/-- `arch_optimize_kprobes`: backs up `[addr+1, addr+5)` into `copied_insn` and pokes `JMP.d32`. -/
def x86OptimizeWindow (armed : Bytes5) (r0 r1 r2 r3 : UInt8) : Bytes5 × Copied4 :=
  ({ b0 := jmp32Opcode, b1 := r0, b2 := r1, b3 := r2, b4 := r3 },
   { c0 := armed.b1, c1 := armed.b2, c2 := armed.b3, c3 := armed.b4 })

/-- Stage 1 of `arch_unoptimize_kprobe`: pokes `INT3` at byte 0 before `smp_text_poke_sync_each_cpu()`. -/
def x86UnoptimizeStage1 (opt : Bytes5) : Bytes5 :=
  { opt with b0 := int3Opcode }

/-- Stage 2 of `arch_unoptimize_kprobe`: restores `[addr+1, addr+5)` after Stage 1 IPI sync. -/
def x86UnoptimizeStage2 (st1 : Bytes5) (c : Copied4) : Bytes5 :=
  { st1 with b1 := c.c0, b2 := c.c1, b3 := c.c2, b4 := c.c3 }

/-- `arch_disarm_kprobe`: restores `p->opcode` at byte 0. -/
def x86DisarmWindow (armed : Bytes5) (savedOpcode : UInt8) : Bytes5 :=
  { armed with b0 := savedOpcode }

/-- `__recover_optprobed_insn()` (`arch/x86/kernel/kprobes/opt.c:37-75`) for offset `offs` in `0..4`. -/
def x86RecoverOptprobedInsn (_live : Bytes5) (savedOpcode : UInt8)
    (c : Copied4) (offs : Fin 5) : List UInt8 :=
  match offs.val with
  | 0 => [savedOpcode, c.c0, c.c1, c.c2, c.c3]
  | 1 => [c.c0, c.c1, c.c2, c.c3]
  | 2 => [c.c1, c.c2, c.c3]
  | 3 => [c.c2, c.c3]
  | _ => [c.c3]

end Kprobes
