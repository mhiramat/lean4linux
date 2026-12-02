import Wprobe
import Std.Data.HashSet

open Wprobe

/-- Compact structural key for BFS visited-set deduplication. -/
def stateKey (s : SystemState) : String :=
  reprStr s

/-- Finite set of representative actions for exhaustive BFS model checking. -/
def allActions : List Action :=
  [ .manualEnable .instA
  , .manualEnable .instB
  , .manualDisable .instA
  , .manualDisable .instB
  , .attachWprobeTrigger .s0 .instA false true (some 1) false
  , .attachWprobeTrigger .s0 .instA false true none true
  , .attachWprobeTrigger .s1 .instA true false none false
  , .attachWprobeTrigger .s1 .instA true true none true
  , .attachWprobeTrigger .s0 .instB false true none false
  , .detachWprobeTrigger .s0
  , .detachWprobeTrigger .s1
  , .clearEventTriggers .instA
  , .clearEventTriggers .instB
  , .delInstance .instA
  , .delInstance .instB
  , .attachOtherTrigger .instA true
  , .attachOtherTrigger .instB true
  , .detachOtherTrigger .instA true
  , .detachOtherTrigger .instB true
  , .setWprobeEventFilter .instA .matchNone
  , .setWprobeEventFilter .instA .none
  , .enterTriggerRCU .s0
  , .enterTriggerRCU .s1
  , .execTrigger .s0 .cpu0 (.dynAddr 1) true
  , .execTrigger .s0 .cpu0 (.dynAddr 1) false
  , .execTrigger .s1 .cpu1 (.dynAddr 1) true
  , .execTrigger .s1 .cpu1 (.dynAddr 1) false
  , .runWprobeWork
  , .runTriggerKthread
  , .fireWatchpoint .cpu0
  , .fireWatchpoint .cpu1
  , .deleteWprobe
  ]

instance : Inhabited SystemState where
  default := SystemState.init .clearAddr

/-- Check individual named safety properties for clear counterexample reporting. -/
def checkViolations (s : SystemState) : List String := Id.run do
  let mut errs : List String := []
  if s.uafError then
    errs := errs ++ ["UAF: in-flight RCU reader accessed freed bp_event/trigger_data"]
  if s.filterLeak then
    errs := errs ++ ["FILTER_LEAK: trigger freed with non-null filter"]
  if s.spuriousHit then
    errs := errs ++ ["SPURIOUS_HIT: watchpoint fired on clearAddr or filtered"]
  if s.triggerRef != countActiveTriggers s then
    errs := errs ++ [s!"TRIGGER_REF_MISMATCH: triggerRef={s.triggerRef} active={countActiveTriggers s}"]
  if s.fileA.smRef != countActiveTriggersFor s .instA + s.fileA.extSmRef then
    errs := errs ++ [s!"SM_REF_A_MISMATCH: smRef={s.fileA.smRef} expected={countActiveTriggersFor s .instA + s.fileA.extSmRef}"]
  if s.fileB.smRef != countActiveTriggersFor s .instB + s.fileB.extSmRef then
    errs := errs ++ [s!"SM_REF_B_MISMATCH: smRef={s.fileB.smRef} expected={countActiveTriggersFor s .instB + s.fileB.extSmRef}"]
  if s.fileA.enabled != s.tpInstA || s.fileB.enabled != s.tpInstB then
    errs := errs ++ ["ENABLED_TP_MISMATCH"]
  if s.bpActive != s.tpEnabled then
    errs := errs ++ ["BP_TP_MISMATCH"]
  if (s.triggerRef > 0) != s.triggerFile.isSome then
    errs := errs ++ ["TRIGGER_FILE_MISMATCH"]
  match s.triggerFile with
  | some .instA =>
    if !s.tpInstA || s.tpInstB then
      errs := errs ++ ["CROSS_INSTANCE_LEAK: instA owns triggers but instB also linked onto tw->tp"]
  | some .instB =>
    if !s.tpInstB || s.tpInstA then
      errs := errs ++ ["CROSS_INSTANCE_LEAK: instB owns triggers but instA also linked onto tw->tp"]
  | none => pure ()
  if s.callRef != (if s.triggerRef > 0 then 1 else 0) then
    errs := errs ++ [s!"CALL_REF_MISMATCH: callRef={s.callRef} triggerRef={s.triggerRef}"]
  if s.triggerRef == 0 then
    if s.addr != s.origAddr || s.cpu0Addr != s.origAddr || s.cpu1Addr != s.origAddr || s.workPending then
      errs := errs ++ [s!"STALE_ADDR_AFTER_TEARDOWN: triggerRef=0 addr={reprStr s.addr} cpu0={reprStr s.cpu0Addr} cpu1={reprStr s.cpu1Addr} workPending={s.workPending} bpActive={s.bpActive}"]
    if anyInFlight s then
      errs := errs ++ ["IN_FLIGHT_AFTER_ZERO_TRIGGER_REF"]
  if !s.bpActive then
    if s.workPending || s.addr != s.origAddr || s.cpu0Addr != s.origAddr || s.cpu1Addr != s.origAddr || anyInFlight s then
      errs := errs ++ ["INACTIVE_NOT_CLEAN"]
  if s.bpActive && !s.workPending then
    if s.cpu0Addr != s.addr || s.cpu1Addr != s.addr then
      errs := errs ++ [s!"HW_SW_ADDR_MISMATCH: addr={reprStr s.addr} cpu0={reprStr s.cpu0Addr} cpu1={reprStr s.cpu1Addr}"]
  errs

/-- Normalize `missed` counter in BFS state key so unbounded missed increments don't blow up state space. -/
def normalizeForBFS (s : SystemState) : SystemState :=
  { s with missed := 0 }

structure BFSResult where
  visitedCount : Nat
  firstViolations : List (String × List Action × SystemState)

def runBFS (v : ModelVersion) (orig : Addr) (maxStates : Nat) : BFSResult := Id.run do
  let init := normalizeForBFS (SystemState.init orig)
  let mut visited : Std.HashSet String := Std.HashSet.emptyWithCapacity 4096
  visited := visited.insert (stateKey init)
  let mut queue : Array (SystemState × List Action) := #[(init, [])]
  let mut head : Nat := 0
  let mut seenKinds : Std.HashSet String := Std.HashSet.emptyWithCapacity 16
  let mut violations : List (String × List Action × SystemState) := []

  while head < queue.size && visited.size < maxStates do
    let (cur, trace) := queue[head]!
    head := head + 1
    for act in allActions do
      -- Bound extSmRef to 2 so state space stays finite in BFS
      let skip : Bool := match act with
        | .attachOtherTrigger inst _ => (cur.getFile inst).extSmRef >= 2
        | _ => false
      if !skip then
        let nxt := normalizeForBFS (step v cur act)
        let k := stateKey nxt
        if !visited.contains k then
          visited := visited.insert k
          let tr' := trace ++ [act]
          let errs := checkViolations nxt
          for e in errs do
            let tag := (e.splitOn ":").headD e
            if !seenKinds.contains tag then
              seenKinds := seenKinds.insert tag
              violations := violations ++ [(e, tr', nxt)]
          queue := queue.push (nxt, tr')

  return { visitedCount := visited.size, firstViolations := violations }

def printBFS (label : String) (v : ModelVersion) (orig : Addr) (maxStates : Nat) : IO Unit := do
  IO.println s!"=== BFS Model Check: {label} (orig={reprStr orig}, maxStates={maxStates}) ==="
  let res := runBFS v orig maxStates
  IO.println s!"  Explored {res.visitedCount} distinct reachable states."
  if res.firstViolations.isEmpty then
    IO.println "  [PASS] 0 invariant violations found across all explored states!"
  else
    IO.println s!"  [FAIL] Found {res.firstViolations.length} distinct violation class(es):"
    for (msg, tr, _st) in res.firstViolations do
      IO.println s!"    * {msg}"
      IO.println s!"      Minimal trace ({tr.length} steps):"
      for a in tr do
        IO.println s!"        -> {reprStr a}"

def main : IO Unit := do
  printBFS "v21 (current LKML submission)" .v21 .clearAddr 8000
  IO.println ""
  printBFS "v22 Naive (Sashiko's 2 fixes only; no external-sm_ref orig_addr reset)" .v22Naive .clearAddr 8000
  IO.println ""
  printBFS "v22 Option B (enable_trace_wprobe check only; stay-enabled on detach)" .v22OptionB .clearAddr 8000
  IO.println ""
  printBFS "v22 Option A (force-disable + orig_addr reset + enable_trace_wprobe check)" .v22OptionA .clearAddr 15000
  IO.println ""
  printBFS "v22 Option A (static symbol origAddr = symAddr)" .v22OptionA .symAddr 15000
