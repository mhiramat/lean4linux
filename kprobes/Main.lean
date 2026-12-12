import Kprobes
import Std.Data.HashSet

open Kprobes

-- ============================================================================
-- Part 1: Fast Exhaustive BFS Model Checker for Kprobes / Optprobe
-- ============================================================================

def allOptActions : List OptAction :=
  [ .registerChild .c0 false false true
  , .registerChild .c0 true false true
  , .registerChild .c0 false true true
  , .registerChild .c0 true true true
  , .registerChild .c0 false false false
  , .registerChild .c1 false false true
  , .registerChild .c1 true false true
  , .registerChild .c1 false true true
  , .registerChild .c1 true true true
  , .unregisterChild .c0
  , .unregisterChild .c1
  , .enableChild .c0
  , .enableChild .c1
  , .disableChild .c0
  , .disableChild .c1
  , .registerSibling false
  , .registerSibling true
  , .enableSibling
  , .disableSibling true
  , .disableSibling false
  , .unregisterSibling
  , .setAllowOptimization true
  , .setAllowOptimization false
  , .setAllDisarmed false
  , .setAllDisarmed true
  , .cpuExecProbe
  , .optimizerStep
  , .rcuTasksComplete .g0
  , .rcuTasksComplete .g1
  , .killModule
  ]

instance : Inhabited OptSystemState where
  default := OptSystemState.init

instance : Inhabited OptAction where
  default := .optimizerStep

/-- Check named safety & structural invariants on a reachable `OptSystemState`. -/
def checkOptViolations (v : ModelVersion) (s : OptSystemState) : List String := Id.run do
  let mut errs : List String := []
  let p := s.probe
  if s.optinsnUafFault then
    errs := errs ++ ["OPTINSN_UAF: optinsn slot freed while detoured/jumped task still in-flight"]
  if s.tailOverwriteFault then
    errs := errs ++ ["TAIL_OVERWRITE: JMP.d32 overwrote live tail reader or armed sibling probe"]
  if s.corruptTextFault || p.text == .brokenJmp then
    errs := errs ++ ["CORRUPT_TEXT: JMP.d32 partially overwritten by INT3/opcode or freed armed"]
  if (s.getGen s.curGen).active then
    errs := errs ++ ["WAITING_ROOM_BUSY: optprobe_gens[curGen] is in_flight or ready"]
  if s.gen0.active && s.gen1.active then
    errs := errs ++ ["BOTH_GENS_ACTIVE: both gen0 and gen1 active simultaneously"]
  if (s.gen0.ready && !s.gen0.inFlight) || (s.gen1.ready && !s.gen1.inFlight) then
    errs := errs ++ ["READY_NOT_IN_FLIGHT: gen.ready=true while gen.in_flight=false"]
  if p.allocated then
    if queuedFreeing p && (p.hashed || !kprobeUnused p || p.flagOptimized) then
      errs := errs ++ ["FREEING_INVARIANT: probe on freeing_list is hashed, in-use, or flagOptimized"]
    if !p.hashed && !queuedFreeing p then
      errs := errs ++ ["UNHASHED_NOT_FREEING: allocated unhashed probe is not on freeing_list"]
    if p.text == .jmp32 && s.sibling == .enabled true then
      errs := errs ++ ["OVERLAP_JMP_SIBLING: JMP.d32 active simultaneously with armed sibling at addr+1"]
    if !listEmpty p && !p.flagGone then
      if p.flagDisabled != aggrChildrenDisabled p then
        errs := errs ++ [s!"AGGR_DISABLED_MISMATCH: ap.flagDisabled={p.flagDisabled} childrenAllDisabled={aggrChildrenDisabled p}"]
    if s.allDisarmed && (p.text != .orig || queuedUnopt p) then
      errs := errs ++ [s!"ALL_DISARMED_STILL_ARMED: allDisarmed=true but text={reprStr p.text} queue={reprStr p.queue}"]
    if s.allDisarmed && !optimizerBusy v s && p.optinsnReaders != .clear then
      errs := errs ++ [s!"ALL_DISARMED_OPTINSN_READER: allDisarmed=true (drained) but optinsnReaders={reprStr p.optinsnReaders}"]
    if s.allDisarmed && !optimizerBusy v s && (optPreHandlerFires s || aggrPreHandlerFires s) then
      errs := errs ++ [s!"ALL_DISARMED_HANDLER_FIRES: allDisarmed=true (drained) but handler fires (text={reprStr p.text} optinsnReaders={reprStr p.optinsnReaders})"]
    if kprobeDisabled p && !queuedUnopt p && p.text != .orig then
      errs := errs ++ [s!"DISABLED_STILL_ARMED: kprobeDisabled=true but text={reprStr p.text} queue={reprStr p.queue}"]
  errs

private def reconstructTrace {α : Type} [Inhabited α]
    (parents : Array (Option (Nat × α))) (idx : Nat) : List α :=
  let rec loop (fuel : Nat) (cur : Nat) (acc : List α) : List α :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      match parents[cur]! with
      | none => acc
      | some (pIdx, act) => loop fuel' pIdx (act :: acc)
  loop parents.size idx []

structure OptBFSResult where
  visitedCount    : Nat
  exhausted       : Bool
  firstViolations : List (String × List OptAction × OptSystemState)

def runOptBFS (v : ModelVersion) (maxStates : Nat) : OptBFSResult := Id.run do
  let init := OptSystemState.init
  let mut visited : Std.HashSet OptSystemState := Std.HashSet.emptyWithCapacity 65536
  visited := visited.insert init
  let mut queue : Array OptSystemState := #[init]
  let mut parents : Array (Option (Nat × OptAction)) := #[none]
  let mut head : Nat := 0
  let mut seenKinds : Std.HashSet String := Std.HashSet.emptyWithCapacity 16
  let mut violations : List (String × List OptAction × OptSystemState) := []

  while head < queue.size && visited.size < maxStates do
    let cur := queue[head]!
    let curIdx := head
    head := head + 1
    for act in allOptActions do
      let nxt := optStep v cur act
      if !visited.contains nxt then
        visited := visited.insert nxt
        let newIdx := queue.size
        queue := queue.push nxt
        parents := parents.push (some (curIdx, act))
        let errs := checkOptViolations v nxt
        for e in errs do
          let tag := (e.splitOn ":").headD e
          if !seenKinds.contains tag then
            seenKinds := seenKinds.insert tag
            let tr := reconstructTrace parents newIdx
            violations := violations ++ [(e, tr, nxt)]

  return {
    visitedCount := visited.size
    exhausted := head >= queue.size
    firstViolations := violations
  }

def printOptBFS (label : String) (v : ModelVersion) (maxStates : Nat) : IO Unit := do
  IO.println s!"=== Optprobe BFS Model Check: {label} (maxStates={maxStates}) ==="
  let res := runOptBFS v maxStates
  let exhStr := if res.exhausted then "EXHAUSTIVE (100% state space)" else "bounded"
  IO.println s!"  Explored {res.visitedCount} distinct reachable states [{exhStr}]."
  if res.firstViolations.isEmpty then
    IO.println "  [PASS] 0 invariant violations found across all explored states!"
  else
    IO.println s!"  [FAIL] Found {res.firstViolations.length} distinct violation class(es):"
    for (msg, tr, _st) in res.firstViolations do
      IO.println s!"    * {msg}"
      IO.println s!"      Minimal trace ({tr.length} steps):"
      for a in tr do
        IO.println s!"        -> {reprStr a}"

-- ============================================================================
-- Part 2: Fast Exhaustive BFS Model Checker for x86 Per-CPU Runtime
-- ============================================================================

def normalizeX86ForBFS (s : X86CpuState) : X86CpuState :=
  { s with nmissed := 0 }

def allX86Actions : List X86Action :=
  [ .hitInt3 .kpA .singlestep false false
  , .hitInt3 .kpA .singlestep true false
  , .hitInt3 .kpA .singlestep false true
  , .hitInt3 .kpA .boostable false false
  , .hitInt3 .kpA .emulated false false
  , .hitInt3 .kpA .emulated true false
  , .hitInt3 .kpA .optDetour false false
  , .hitInt3 .kpB .singlestep false false
  , .hitInt3 .kpB .singlestep true false
  , .hitInt3 .kpB .boostable false false
  , .hitInt3 .kpB .emulated false false
  , .hitInt3 .kpB .optDetour false false
  , .advanceStep none
  , .advanceStep (some true)
  , .advanceStep (some false)
  , .pageFaultInSS
  , .hitOptJump .kpA
  , .hitOptJump .kpB
  , .setNormalIF true
  , .setNormalIF false
  ]

instance : Inhabited X86CpuState where
  default := X86CpuState.init true

instance : Inhabited X86Action where
  default := .pageFaultInSS

def checkX86Violations (s : X86CpuState) : List String := Id.run do
  let mut errs : List String := []
  if s.pc == .bugHalted then
    errs := errs ++ ["X86_BUG_HALT: unrecoverable double KPROBE_REENTER"]
  match s.pc with
  | .inSingleStep _ _ _ =>
    if s.regsIF then
      errs := errs ++ ["X86_SS_IRQ_ENABLED: single-stepping with X86_EFLAGS_IF=1"]
    if s.currentKprobe.isNone then
      errs := errs ++ ["X86_SS_NO_CURRENT_KPROBE: current_kprobe is NULL during single-step"]
  | .normalCode =>
    if s.currentKprobe.isSome then
      errs := errs ++ ["X86_LEAKED_CURRENT_KPROBE: current_kprobe non-NULL in normalCode"]
    if s.regsIF != s.entryIF then
      errs := errs ++ [s!"X86_IF_CORRUPTED: normalCode regsIF={s.regsIF} != entryIF={s.entryIF}"]
  | .inPreHandler pid _ _ | .inPostHandler pid | .inOptCallback pid =>
    if s.currentKprobe != some pid then
      errs := errs ++ ["X86_HANDLER_CUR_MISMATCH: current_kprobe != active handler pid"]
  | .bugHalted => pure ()
  errs

def runX86BFS (maxStates : Nat) : Nat × Bool × List (String × List X86Action) := Id.run do
  let init := normalizeX86ForBFS (X86CpuState.init true)
  let mut visited : Std.HashSet X86CpuState := Std.HashSet.emptyWithCapacity 1024
  visited := visited.insert init
  let mut queue : Array X86CpuState := #[init]
  let mut parents : Array (Option (Nat × X86Action)) := #[none]
  let mut head : Nat := 0
  let mut seenKinds : Std.HashSet String := Std.HashSet.emptyWithCapacity 16
  let mut violations : List (String × List X86Action) := []

  while head < queue.size && visited.size < maxStates do
    let cur := queue[head]!
    let curIdx := head
    head := head + 1
    for act in allX86Actions do
      let nxt := normalizeX86ForBFS (x86Step cur act)
      if !visited.contains nxt then
        visited := visited.insert nxt
        let newIdx := queue.size
        queue := queue.push nxt
        parents := parents.push (some (curIdx, act))
        let errs := checkX86Violations nxt
        for e in errs do
          let tag := (e.splitOn ":").headD e
          if !seenKinds.contains tag then
            seenKinds := seenKinds.insert tag
            let tr := reconstructTrace parents newIdx
            violations := violations ++ [(e, tr)]

  return (visited.size, head >= queue.size, violations)

def printX86BFS : IO Unit := do
  IO.println "=== x86 Per-CPU Runtime (kprobe_ctlblk) BFS Model Check ==="
  let (cnt, exh, viols) := runX86BFS 10000
  let exhStr := if exh then "EXHAUSTIVE (100% state space)" else "bounded"
  IO.println s!"  Explored {cnt} distinct reachable states [{exhStr}]."
  if viols.isEmpty then
    IO.println "  [PASS] 0 invariant violations found across all explored x86 runtime states!"
  else
    IO.println s!"  [FAIL] Found {viols.length} violation(s):"
    for (msg, tr) in viols do
      IO.println s!"    * {msg} (trace len {tr.length})"

def main : IO Unit := do
  printOptBFS "preFixes (historical generational optprobe before c8c1e4096830 / 081f8fba975a)" .preFixes 200000
  IO.println ""
  printOptBFS "currentHead (current linux/kernel/kprobes.c + arch/x86/kernel/kprobes/opt.c)" .currentHead 200000
  IO.println ""
  printOptBFS "verifiedFix (cooling on optimizing_list dequeue + disabled/disarmed aggr hygiene)" .verifiedFix 200000
  IO.println ""
  printX86BFS
