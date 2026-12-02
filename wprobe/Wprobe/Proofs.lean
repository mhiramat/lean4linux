import Wprobe.Types
import Wprobe.Model

namespace Wprobe

def otherInst (i : InstId) : InstId :=
  match i with
  | .instA => .instB
  | .instB => .instA

@[simp] theorem instId_beq_AA : (InstId.instA == InstId.instA) = true := rfl
@[simp] theorem instId_beq_BB : (InstId.instB == InstId.instB) = true := rfl
@[simp] theorem instId_beq_AB : (InstId.instA == InstId.instB) = false := rfl
@[simp] theorem instId_beq_BA : (InstId.instB == InstId.instA) = false := rfl
@[simp] theorem instId_beq_self (i : InstId) : (i == i) = true := by cases i <;> rfl
@[simp] theorem instId_beq_other (i : InstId) : (i == otherInst i) = false := by cases i <;> rfl
@[simp] theorem slotActive_none : slotActive none = 0 := rfl
@[simp] theorem slotActive_some (e : TriggerEntry) : slotActive (some e) = if e.inList then 1 else 0 := rfl
@[simp] theorem slotActiveFor_none (i : InstId) : slotActiveFor none i = 0 := rfl
@[simp] theorem slotActiveFor_some (e : TriggerEntry) (i : InstId) : slotActiveFor (some e) i = if e.inList && e.inst == i then 1 else 0 := rfl
@[simp] theorem slotInFlight_none : slotInFlight none = false := rfl
@[simp] theorem slotInFlight_some (e : TriggerEntry) : slotInFlight (some e) = e.inFlight := rfl
@[simp] theorem drainSlotRCU_none : drainSlotRCU none = none := rfl
@[simp] theorem drainSlotRCU_some (e : TriggerEntry) : drainSlotRCU (some e) = if !e.inList then some { e with inFlight := false } else some e := rfl
theorem countActiveTriggers_def (s : SystemState) : countActiveTriggers s = slotActive s.slot0 + slotActive s.slot1 := rfl
theorem countActiveTriggersFor_def (s : SystemState) (i : InstId) : countActiveTriggersFor s i = slotActiveFor s.slot0 i + slotActiveFor s.slot1 i := rfl
theorem anyInFlight_def (s : SystemState) : anyInFlight s = (slotInFlight s.slot0 || slotInFlight s.slot1) := rfl

theorem optionInst_beq_iff (a b : Option InstId) : (a == b) = true ↔ a = b := by
  cases a with
  | none => cases b with | none => simp | some y => cases y <;> decide
  | some x => cases b with | none => cases x <;> decide | some y => cases x <;> cases y <;> decide

/-- Slot-level well-formedness for an individual trigger entry. -/
def slotWF (s : SystemState) (oe : Option TriggerEntry) : Prop :=
  match oe with
  | none => True
  | some e =>
    (e.inList = true →
      s.triggerFile = some e.inst ∧
      e.queuedKthread = false) ∧
    (e.queuedKthread = true → e.inList = false ∧ e.hasFilter = false) ∧
    (e.inFlight = true → (e.inList = true ∨ e.queuedKthread = true))

/-- Global inductive invariant for `.v22OptionA`. -/
structure WellFormed (s : SystemState) : Prop where
  noUaf : s.uafError = false
  noFilterLeak : s.filterLeak = false
  noSpuriousHit : s.spuriousHit = false
  triggerRefExact : s.triggerRef = countActiveTriggers s
  smRefAExact : s.fileA.smRef = countActiveTriggersFor s .instA + s.fileA.extSmRef
  smRefBExact : s.fileB.smRef = countActiveTriggersFor s .instB + s.fileB.extSmRef
  enabledMatchA : s.fileA.enabled = s.tpInstA
  enabledMatchB : s.fileB.enabled = s.tpInstB
  bpMatchTp : s.bpActive = s.tpEnabled
  extSmRefEnabledA : s.fileA.extSmRef > 0 → s.tpInstA = true
  extSmRefEnabledB : s.fileB.extSmRef > 0 → s.tpInstB = true
  triggerFileSome : s.triggerRef > 0 ↔ s.triggerFile.isSome = true
  triggerOwnerA : s.triggerFile = some .instA → s.tpInstA = true ∧ s.tpInstB = false
  triggerOwnerB : s.triggerFile = some .instB → s.tpInstB = true ∧ s.tpInstA = false
  callRefExact : s.callRef = if s.triggerRef > 0 then 1 else 0
  addrRestoredWhenNoTrigger : s.triggerRef = 0 →
    s.addr = s.origAddr ∧ s.cpu0Addr = s.origAddr ∧ s.cpu1Addr = s.origAddr ∧ s.workPending = false
  noInFlightWhenNoTrigger : s.triggerRef = 0 → anyInFlight s = false
  inactiveClean : s.bpActive = false →
    s.workPending = false ∧ s.addr = s.origAddr ∧ s.cpu0Addr = s.origAddr ∧ s.cpu1Addr = s.origAddr
  hwSyncWhenIdle : s.bpActive = true → s.workPending = false →
    s.cpu0Addr = s.addr ∧ s.cpu1Addr = s.addr
  deletedClean : s.deleted = true →
    s.bpActive = false ∧ s.triggerRef = 0 ∧ s.callRef = 0
  slot0WF : slotWF s s.slot0
  slot1WF : slotWF s s.slot1

-- ============================================================================
-- Part 1: Concrete Counterexample Theorems on v21, v22Naive, and v22OptionB
-- ============================================================================

def trace_bug1_active_teardown : List Action :=
  [ .attachWprobeTrigger .s0 .instA false true none false,
    .enterTriggerRCU .s0,
    .execTrigger .s0 .cpu0 (.dynAddr 1) true,
    .runWprobeWork,
    .detachWprobeTrigger .s0 ]

/-- Sashiko v21 Patch 08 [High] counterexample. -/
theorem v21_bug1_high_active_wprobe_not_disabled :
    let st := runTrace .v21 (SystemState.init .clearAddr) trace_bug1_active_teardown
    st.triggerRef = 0 ∧ st.bpActive = true ∧ st.addr = .dynAddr 1 ∧
    st.fileA.enabled = true ∧ (step .v21 st .deleteWprobe).deleted = false := by
  decide

theorem v22A_fixes_bug1_active_teardown :
    let st := runTrace .v22OptionA (SystemState.init .clearAddr) trace_bug1_active_teardown
    st.triggerRef = 0 ∧ st.bpActive = false ∧ st.addr = .clearAddr ∧
    st.fileA.enabled = false ∧ (step .v22OptionA st .deleteWprobe).deleted = true := by
  decide

def trace_bug2_cross_instance : List Action :=
  [ .attachWprobeTrigger .s0 .instA false true none false,
    .enterTriggerRCU .s0,
    .execTrigger .s0 .cpu0 (.dynAddr 1) true,
    .runWprobeWork,
    .manualEnable .instB,
    .detachWprobeTrigger .s0 ]

/-- Sashiko v21 Patch 08 [Medium] counterexample. -/
theorem v21_bug2_medium_cross_instance_leak :
    let st := runTrace .v21 (SystemState.init .clearAddr) trace_bug2_cross_instance
    st.triggerRef = 0 ∧ st.tpInstB = true ∧ st.bpActive = true ∧ st.addr = .dynAddr 1 := by
  decide

theorem v22A_fixes_bug2_cross_instance :
    let st := runTrace .v22OptionA (SystemState.init .clearAddr) trace_bug2_cross_instance
    st.triggerRef = 0 ∧ st.tpInstB = false ∧ st.bpActive = false ∧ st.addr = .clearAddr := by
  decide

def trace_bug3_other_smref : List Action :=
  [ .attachWprobeTrigger .s0 .instA false true none false,
    .attachOtherTrigger .instA true,
    .enterTriggerRCU .s0,
    .execTrigger .s0 .cpu0 (.dynAddr 1) true,
    .runWprobeWork,
    .detachWprobeTrigger .s0 ]

/-- Extra Bug A (found by Lean 4; persists even under v22Naive with Sashiko's 2 fixes). -/
theorem v22Naive_still_has_bug3_other_smref_stale_addr :
    let st := runTrace .v22Naive (SystemState.init .clearAddr) trace_bug3_other_smref
    st.triggerRef = 0 ∧ st.bpActive = true ∧ st.addr = .dynAddr 1 ∧ st.cpu0Addr = .dynAddr 1 := by
  decide

theorem v22A_fixes_bug3_other_smref :
    let st := runTrace .v22OptionA (SystemState.init .clearAddr) trace_bug3_other_smref
    st.triggerRef = 0 ∧ st.bpActive = true ∧ st.addr = .clearAddr ∧
    st.cpu0Addr = .clearAddr ∧ st.cpu1Addr = .clearAddr ∧ st.fileA.softDisabled = true := by
  decide

def trace_optionB_cross_instance_after_detach : List Action :=
  [ .attachWprobeTrigger .s0 .instA false true none false,
    .enterTriggerRCU .s0,
    .execTrigger .s0 .cpu0 (.dynAddr 1) true,
    .runWprobeWork,
    .detachWprobeTrigger .s0,
    .manualEnable .instB ]

/-- Option B comparison: stay-enabled on detach leaves stale dynAddr exposed to instB. -/
theorem v22B_allows_stale_dynaddr_and_cross_instance_attach :
    let st := runTrace .v22OptionB (SystemState.init .clearAddr) trace_optionB_cross_instance_after_detach
    st.triggerRef = 0 ∧ st.tpInstA = true ∧ st.tpInstB = true ∧ st.addr = .dynAddr 1 := by
  decide

theorem v22A_prevents_stale_dynaddr_on_subsequent_enable :
    let st := runTrace .v22OptionA (SystemState.init .clearAddr) trace_optionB_cross_instance_after_detach
    st.triggerRef = 0 ∧ st.tpInstA = false ∧ st.tpInstB = true ∧
    st.addr = .clearAddr ∧ st.cpu0Addr = .clearAddr ∧ st.cpu1Addr = .clearAddr := by
  decide

def trace_two_triggers_rcu_race : List Action :=
  [ .attachWprobeTrigger .s0 .instA false true (some 2) true,
    .attachWprobeTrigger .s1 .instA true false none false,
    .enterTriggerRCU .s0,
    .detachWprobeTrigger .s0,
    .detachWprobeTrigger .s1,
    .deleteWprobe,
    .runTriggerKthread ]

theorem v22A_two_triggers_rcu_race_safe :
    let st := runTrace .v22OptionA (SystemState.init .clearAddr) trace_two_triggers_rcu_race
    st.uafError = false ∧ st.filterLeak = false ∧ st.bpActive = false ∧
    st.deleted = true ∧ st.slot0 = none ∧ st.slot1 = none := by
  decide

def trace_filter_mismatch : List Action :=
  [ .attachWprobeTrigger .s0 .instA false true (some 1) true,
    .enterTriggerRCU .s0,
    .execTrigger .s0 .cpu0 (.dynAddr 1) false ]

theorem v22A_filter_mismatch_no_effect :
    let st := runTrace .v22OptionA (SystemState.init .clearAddr) trace_filter_mismatch
    st.addr = .clearAddr ∧ st.fileA.softDisabled = true ∧ st.workPending = false ∧
    st.slot0.map (fun e => e.count) = some (some 1) := by
  decide

-- ============================================================================
-- Part 2: Universal Inductive Safety Proof for v22OptionA (ZERO sorry!)
-- ============================================================================

theorem init_wellFormed (orig : Addr) : WellFormed (SystemState.init orig) := by
  constructor <;> simp [SystemState.init, EventFile.init, countActiveTriggers,
    countActiveTriggersFor, slotActive, slotActiveFor, slotInFlight,
    SystemState.tpEnabled, slotWF, anyInFlight]

private theorem countActiveTriggers_eq_sum (s : SystemState) :
    countActiveTriggers s = countActiveTriggersFor s .instA + countActiveTriggersFor s .instB := by
  have hslot (oe : Option TriggerEntry) :
      slotActive oe = slotActiveFor oe .instA + slotActiveFor oe .instB := by
    cases oe with
    | none => rfl
    | some e => cases e; rename_i inst _ _ _ _ inL _ _; cases inL <;> cases inst <;> rfl
  unfold countActiveTriggers countActiveTriggersFor
  rw [hslot s.slot0, hslot s.slot1]
  omega

private theorem triggerFile_none_iff_triggerRef_zero {s : SystemState} (h : WellFormed s) :
    s.triggerRef = 0 ↔ s.triggerFile = none := by
  constructor
  · intro h0
    cases htf : s.triggerFile with
    | none => rfl
    | some i =>
      have hpos : s.triggerRef > 0 := h.triggerFileSome.mpr (by simp [htf])
      omega
  · intro hnone
    cases Nat.eq_zero_or_pos s.triggerRef with
    | inl h0 => exact h0
    | inr hpos =>
      have hsome := h.triggerFileSome.mp hpos
      rw [hnone] at hsome; simp at hsome

private theorem countActiveTriggersFor_zero_of_other_owner {s : SystemState} (h : WellFormed s)
    (i : InstId) (hown : s.triggerFile = some i) :
    countActiveTriggersFor s (otherInst i) = 0 := by
  have hslot (oe : Option TriggerEntry) (hw : slotWF s oe) :
      slotActiveFor oe (otherInst i) = 0 := by
    cases oe with
    | none => rfl
    | some e =>
      unfold slotActiveFor
      by_cases hl : e.inList = true
      · have hEq := (hw.1 hl).1
        rw [hown] at hEq
        injection hEq with hi
        simp [hl, hi]
      · have hlF : e.inList = false := Bool.eq_false_iff.mpr hl
        simp [hlF]
  unfold countActiveTriggersFor
  rw [hslot s.slot0 h.slot0WF, hslot s.slot1 h.slot1WF]

private theorem bpInactive_implies_triggerRef_zero {s : SystemState} (h : WellFormed s)
    (hbp : s.bpActive = false) : s.triggerRef = 0 := by
  cases Nat.eq_zero_or_pos s.triggerRef with
  | inl h0 => exact h0
  | inr hpos =>
    have hsome := h.triggerFileSome.mp hpos
    cases htf : s.triggerFile with
    | none => rw [htf] at hsome; simp at hsome
    | some i =>
      cases i with
      | instA =>
        have htp := (h.triggerOwnerA htf).1
        have : s.bpActive = true := by rw [h.bpMatchTp]; simp [SystemState.tpEnabled, htp]
        rw [hbp] at this; contradiction
      | instB =>
        have htp := (h.triggerOwnerB htf).1
        have : s.bpActive = true := by rw [h.bpMatchTp]; simp [SystemState.tpEnabled, htp]
        rw [hbp] at this; contradiction

private theorem syncRCU_counts (s : SystemState) :
    countActiveTriggers (syncRCU s) = countActiveTriggers s ∧
    countActiveTriggersFor (syncRCU s) .instA = countActiveTriggersFor s .instA ∧
    countActiveTriggersFor (syncRCU s) .instB = countActiveTriggersFor s .instB := by
  have hd (oe : Option TriggerEntry) : slotActive (drainSlotRCU oe) = slotActive oe := by
    cases oe with
    | none => rfl
    | some e => cases e; rename_i _ _ _ _ _ inL _ _; cases inL <;> rfl
  have hdf (oe : Option TriggerEntry) (inst : InstId) :
      slotActiveFor (drainSlotRCU oe) inst = slotActiveFor oe inst := by
    cases oe with
    | none => rfl
    | some e => cases e; rename_i _ _ _ _ _ inL _ _; cases inL <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold countActiveTriggers syncRCU; dsimp only; rw [hd, hd]
  · unfold countActiveTriggersFor syncRCU; dsimp only; rw [hdf, hdf]
  · unfold countActiveTriggersFor syncRCU; dsimp only; rw [hdf, hdf]

private theorem syncRCU_anyInFlight_le (s : SystemState) :
    anyInFlight (syncRCU s) = true → anyInFlight s = true := by
  have hf (oe : Option TriggerEntry) :
      slotInFlight (drainSlotRCU oe) = true → slotInFlight oe = true := by
    cases oe with
    | none => intro h; exact h
    | some e => cases e; rename_i _ _ _ _ _ inL inF _; cases inL <;> cases inF <;> simp [drainSlotRCU, slotInFlight]
  unfold anyInFlight syncRCU; dsimp only
  intro h
  by_cases h0 : slotInFlight (drainSlotRCU s.slot0) = true
  · rw [hf s.slot0 h0]; rfl
  · have h0F := Bool.eq_false_iff.mpr h0
    rw [h0F, Bool.false_or] at h
    rw [hf s.slot1 h, Bool.or_true]

private theorem slotWF_transfer {s1 s2 : SystemState} {oe : Option TriggerEntry}
    (htf : s1.triggerFile = s2.triggerFile) (hw : slotWF s1 oe) : slotWF s2 oe := by
  cases oe with
  | none => trivial
  | some e => simpa [slotWF, htf] using hw

private theorem syncRCU_preserves_wf {s : SystemState} (h : WellFormed s) :
    WellFormed (syncRCU s) := by
  have ⟨hc, hcA, hcB⟩ := syncRCU_counts s
  have hslot (oe : Option TriggerEntry) (hw : slotWF s oe) :
      slotWF (syncRCU s) (drainSlotRCU oe) := by
    cases oe with
    | none => trivial
    | some e =>
      unfold drainSlotRCU
      by_cases hl : e.inList = true
      · simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact slotWF_transfer rfl hw
      · have hlF : e.inList = false := Bool.eq_false_iff.mpr hl
        simp only [hlF, Bool.not_false, ↓reduceIte, slotWF]
        refine ⟨fun hf => by simp at hf, ?_, fun hf => by simp at hf⟩
        intro hq
        have ⟨_, hnf⟩ := hw.2.1 hq
        exact ⟨trivial, hnf⟩
  exact
    { noUaf := h.noUaf, noFilterLeak := h.noFilterLeak, noSpuriousHit := h.noSpuriousHit
      triggerRefExact := by rw [hc]; exact h.triggerRefExact
      smRefAExact := by rw [hcA]; exact h.smRefAExact
      smRefBExact := by rw [hcB]; exact h.smRefBExact
      enabledMatchA := h.enabledMatchA, enabledMatchB := h.enabledMatchB
      bpMatchTp := h.bpMatchTp
      extSmRefEnabledA := h.extSmRefEnabledA, extSmRefEnabledB := h.extSmRefEnabledB
      triggerFileSome := h.triggerFileSome
      triggerOwnerA := h.triggerOwnerA, triggerOwnerB := h.triggerOwnerB
      callRefExact := h.callRefExact
      addrRestoredWhenNoTrigger := h.addrRestoredWhenNoTrigger
      noInFlightWhenNoTrigger := fun h0 => by
        cases hinf : anyInFlight (syncRCU s) with
        | false => rfl
        | true =>
          have := syncRCU_anyInFlight_le s hinf
          rw [h.noInFlightWhenNoTrigger h0] at this; contradiction
      inactiveClean := h.inactiveClean
      hwSyncWhenIdle := h.hwSyncWhenIdle
      deletedClean := h.deletedClean
      slot0WF := hslot s.slot0 h.slot0WF
      slot1WF := hslot s.slot1 h.slot1WF }

private theorem wf_setSoftDisabledA {s : SystemState} (h : WellFormed s) (sd : Bool) :
    WellFormed { s with fileA := { s.fileA with softDisabled := sd } } :=
  ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact, h.smRefAExact, h.smRefBExact,
   h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
   h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
   h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger, h.inactiveClean, h.hwSyncWhenIdle,
   h.deletedClean, slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩

private theorem wf_setSoftDisabledB {s : SystemState} (h : WellFormed s) (sd : Bool) :
    WellFormed { s with fileB := { s.fileB with softDisabled := sd } } :=
  ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact, h.smRefAExact, h.smRefBExact,
   h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
   h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
   h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger, h.inactiveClean, h.hwSyncWhenIdle,
   h.deletedClean, slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩

private theorem triggerFile_none_of_zero_active_and_tp {s : SystemState} (h : WellFormed s)
    (inst : InstId) (hTp : s.getTp inst = true) (hCnt0 : countActiveTriggersFor s inst = 0) :
    s.triggerFile = none ∧ s.triggerRef = 0 := by
  have htfNone : s.triggerFile = none := by
    cases htf : s.triggerFile with
    | none => rfl
    | some owner =>
      cases inst with
      | instA =>
        cases owner with
        | instA =>
          have hTrefPos : s.triggerRef > 0 := h.triggerFileSome.mpr (by simp [htf])
          have hB0 := countActiveTriggersFor_zero_of_other_owner h .instA htf
          have hSum := countActiveTriggers_eq_sum s
          have hEx := h.triggerRefExact
          simp [otherInst] at hB0; omega
        | instB =>
          have := (h.triggerOwnerB htf).2
          simp [SystemState.getTp] at hTp; rw [hTp] at this; contradiction
      | instB =>
        cases owner with
        | instA =>
          have := (h.triggerOwnerA htf).2
          simp [SystemState.getTp] at hTp; rw [hTp] at this; contradiction
        | instB =>
          have hTrefPos : s.triggerRef > 0 := h.triggerFileSome.mpr (by simp [htf])
          have hA0 := countActiveTriggersFor_zero_of_other_owner h .instB htf
          have hSum := countActiveTriggers_eq_sum s
          have hEx := h.triggerRefExact
          simp [otherInst] at hA0; omega
  exact ⟨htfNone, (triggerFile_none_iff_triggerRef_zero h).mpr htfNone⟩

private theorem manualEnable_preserves_wf {s : SystemState} (h : WellFormed s) (inst : InstId) :
    WellFormed (step .v22OptionA s (.manualEnable inst)) := by
  simp only [step, ftraceEventEnableDisable, enableTraceWprobe, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  cases inst with
  | instA =>
    simp only [SystemState.getFile, SystemState.setFile, SystemState.getTp, SystemState.setTp]
    by_cases hEnA : s.fileA.enabled = true
    · simp only [hEnA, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simpa [hEnA] using wf_setSoftDisabledA h false
    · have hEnAF : s.fileA.enabled = false := Bool.eq_false_iff.mpr hEnA
      have hTpAF : s.tpInstA = false := by rw [← h.enabledMatchA]; exact hEnAF
      simp only [hEnAF, Bool.not_false, ↓reduceIte]
      by_cases hDel : s.deleted = true
      · simp [hDel]; exact h
      · have hDelF : s.deleted = false := Bool.eq_false_iff.mpr hDel
        simp only [hDelF, Bool.false_eq_true, ↓reduceIte]
        by_cases hTref : s.triggerRef > 0
        · simp [hTref]; exact h
        · have hTref0 : s.triggerRef = 0 := Nat.eq_zero_of_not_pos hTref
          have hTfNone : s.triggerFile = none := (triggerFile_none_iff_triggerRef_zero h).mp hTref0
          have hAddr := h.addrRestoredWhenNoTrigger hTref0
          simp only [hTref, decide_false, Bool.false_eq_true, ↓reduceIte, hTpAF, Bool.false_eq_true]
          by_cases hTpB : s.tpInstB = true
          · have hBpT : s.bpActive = true := by rw [h.bpMatchTp]; simp [SystemState.tpEnabled, hTpB]
            simp only [SystemState.tpEnabled, hTpAF, hTpB, Bool.false_or, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte]
            exact
              ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact, h.smRefAExact, h.smRefBExact,
               rfl, by simpa [hTpB] using h.enabledMatchB, by simp [SystemState.tpEnabled, hBpT],
               fun _ => rfl, fun _ => rfl, h.triggerFileSome,
               fun htf => by rw [hTfNone] at htf; contradiction,
               fun htf => by rw [hTfNone] at htf; contradiction,
               h.callRefExact, h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger,
               fun hbp => by rw [hBpT] at hbp; simp at hbp,
               h.hwSyncWhenIdle, fun hdel => by simp [hDelF] at hdel,
               slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
          · have hTpBF : s.tpInstB = false := Bool.eq_false_iff.mpr hTpB
            simp only [SystemState.tpEnabled, hTpAF, hTpBF, Bool.or_self, Bool.not_false, ↓reduceIte]
            exact
              ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact, h.smRefAExact, h.smRefBExact,
               rfl, by simpa [hTpBF] using h.enabledMatchB, by simp [SystemState.tpEnabled],
               fun _ => rfl, by simpa [hTpBF] using h.extSmRefEnabledB, h.triggerFileSome,
               fun htf => by rw [hTfNone] at htf; contradiction,
               fun htf => by rw [hTfNone] at htf; contradiction,
               h.callRefExact,
               fun _ => ⟨hAddr.1, hAddr.1, hAddr.1, hAddr.2.2.2⟩,
               h.noInFlightWhenNoTrigger, fun hbp => by simp at hbp,
               fun _ _ => ⟨rfl, rfl⟩, fun hdel => by simp [hDelF] at hdel,
               slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
  | instB =>
    simp only [SystemState.getFile, SystemState.setFile, SystemState.getTp, SystemState.setTp]
    by_cases hEnB : s.fileB.enabled = true
    · simp only [hEnB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simpa [hEnB] using wf_setSoftDisabledB h false
    · have hEnBF : s.fileB.enabled = false := Bool.eq_false_iff.mpr hEnB
      have hTpBF : s.tpInstB = false := by rw [← h.enabledMatchB]; exact hEnBF
      simp only [hEnBF, Bool.not_false, ↓reduceIte]
      by_cases hDel : s.deleted = true
      · simp [hDel]; exact h
      · have hDelF : s.deleted = false := Bool.eq_false_iff.mpr hDel
        simp only [hDelF, Bool.false_eq_true, ↓reduceIte]
        by_cases hTref : s.triggerRef > 0
        · simp [hTref]; exact h
        · have hTref0 : s.triggerRef = 0 := Nat.eq_zero_of_not_pos hTref
          have hTfNone : s.triggerFile = none := (triggerFile_none_iff_triggerRef_zero h).mp hTref0
          have hAddr := h.addrRestoredWhenNoTrigger hTref0
          simp only [hTref, decide_false, Bool.false_eq_true, ↓reduceIte, hTpBF, Bool.false_eq_true]
          by_cases hTpA : s.tpInstA = true
          · have hBpT : s.bpActive = true := by rw [h.bpMatchTp]; simp [SystemState.tpEnabled, hTpA]
            simp only [SystemState.tpEnabled, hTpA, hTpBF, Bool.or_false, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte]
            exact
              ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact, h.smRefAExact, h.smRefBExact,
               by simpa [hTpA] using h.enabledMatchA, rfl, by simp [SystemState.tpEnabled, hBpT],
               fun _ => rfl, fun _ => rfl, h.triggerFileSome,
               fun htf => by rw [hTfNone] at htf; contradiction,
               fun htf => by rw [hTfNone] at htf; contradiction,
               h.callRefExact, h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger,
               fun hbp => by rw [hBpT] at hbp; simp at hbp,
               h.hwSyncWhenIdle, fun hdel => by simp [hDelF] at hdel,
               slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
          · have hTpAF : s.tpInstA = false := Bool.eq_false_iff.mpr hTpA
            simp only [SystemState.tpEnabled, hTpAF, hTpBF, Bool.or_self, Bool.not_false, ↓reduceIte]
            exact
              ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact, h.smRefAExact, h.smRefBExact,
               by simpa [hTpAF] using h.enabledMatchA, rfl, by simp [SystemState.tpEnabled],
               by simpa [hTpAF] using h.extSmRefEnabledA, fun _ => rfl, h.triggerFileSome,
               fun htf => by rw [hTfNone] at htf; contradiction,
               fun htf => by rw [hTfNone] at htf; contradiction,
               h.callRefExact,
               fun _ => ⟨hAddr.1, hAddr.1, hAddr.1, hAddr.2.2.2⟩,
               h.noInFlightWhenNoTrigger, fun hbp => by simp at hbp,
               fun _ _ => ⟨rfl, rfl⟩, fun hdel => by simp [hDelF] at hdel,
               slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩

private theorem manualDisable_preserves_wf {s : SystemState} (h : WellFormed s) (inst : InstId) :
    WellFormed (step .v22OptionA s (.manualDisable inst)) := by
  simp only [step, ftraceEventEnableDisable, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  cases inst with
  | instA =>
    simp only [SystemState.getFile, SystemState.setFile]
    by_cases hSm : s.fileA.smRef = 0
    · simp only [hSm, bne_self_eq_false, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      have hExtA0 : s.fileA.extSmRef = 0 := by have := h.smRefAExact; omega
      have hCntA0 : countActiveTriggersFor s .instA = 0 := by have := h.smRefAExact; omega
      by_cases hEn : s.fileA.enabled = true
      · have hTpA : s.tpInstA = true := by rw [← h.enabledMatchA]; exact hEn
        have ⟨hTfNone, hTref0⟩ := triggerFile_none_of_zero_active_and_tp h .instA hTpA hCntA0
        have hNoInf : anyInFlight s = false := h.noInFlightWhenNoTrigger hTref0
        have hBpT : s.bpActive = true := by rw [h.bpMatchTp]; simp [SystemState.tpEnabled, hTpA]
        simp only [hEn, ↓reduceIte, disableTraceWprobe, SystemState.getTp, hTpA,
          Bool.not_true, Bool.false_eq_true, SystemState.setTp]
        by_cases hTpB : s.tpInstB = true
        · simp only [SystemState.tpEnabled, hTpB, Bool.false_or, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
          exact
            ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact, by simpa [countActiveTriggersFor_def, hSm] using h.smRefAExact, h.smRefBExact,
             rfl, by simpa [hTpB] using h.enabledMatchB, by simp [SystemState.tpEnabled, hBpT],
             fun hpos => by (try dsimp only at hpos); omega, fun _ => rfl, h.triggerFileSome,
             fun htf => by rw [hTfNone] at htf; contradiction,
             fun htf => by rw [hTfNone] at htf; contradiction,
             h.callRefExact, h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger,
             h.inactiveClean, h.hwSyncWhenIdle, h.deletedClean,
             slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
        · have hTpBF : s.tpInstB = false := Bool.eq_false_iff.mpr hTpB
          simp only [SystemState.tpEnabled, hTpBF, Bool.or_self, Bool.not_false, ↓reduceIte,
            unregisterTraceWprobe, hBpT, hNoInf, Bool.or_false, ↓reduceIte]
          exact
            ⟨by simp [anyInFlight_def] at hNoInf ⊢; exact ⟨h.noUaf, hNoInf⟩, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact, by simpa [countActiveTriggersFor_def, hSm] using h.smRefAExact, h.smRefBExact,
             rfl, by simpa [hTpBF] using h.enabledMatchB, by simp [SystemState.tpEnabled],
             fun hpos => by (try dsimp only at hpos); omega, by simpa [hTpBF] using h.extSmRefEnabledB,
             h.triggerFileSome,
             fun htf => by rw [hTfNone] at htf; contradiction,
             fun htf => by rw [hTfNone] at htf; contradiction,
             h.callRefExact, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => hNoInf,
             fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hbp => by simp at hbp,
             fun hdel => by have := h.deletedClean hdel; rw [hBpT] at this; exact absurd this.1 (by simp),
             slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
      · have hEnF : s.fileA.enabled = false := Bool.eq_false_iff.mpr hEn
        simp only [hEnF, Bool.false_eq_true, ↓reduceIte]
        simpa [hEnF] using wf_setSoftDisabledA h false
    · have hSmBne : (s.fileA.smRef != 0) = true := by simp [hSm]
      simp only [hSmBne, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      simpa using wf_setSoftDisabledA h true
  | instB =>
    simp only [SystemState.getFile, SystemState.setFile]
    by_cases hSm : s.fileB.smRef = 0
    · simp only [hSm, bne_self_eq_false, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      have hExtB0 : s.fileB.extSmRef = 0 := by have := h.smRefBExact; omega
      have hCntB0 : countActiveTriggersFor s .instB = 0 := by have := h.smRefBExact; omega
      by_cases hEn : s.fileB.enabled = true
      · have hTpB : s.tpInstB = true := by rw [← h.enabledMatchB]; exact hEn
        have ⟨hTfNone, hTref0⟩ := triggerFile_none_of_zero_active_and_tp h .instB hTpB hCntB0
        have hNoInf : anyInFlight s = false := h.noInFlightWhenNoTrigger hTref0
        have hBpT : s.bpActive = true := by rw [h.bpMatchTp]; simp [SystemState.tpEnabled, hTpB]
        simp only [hEn, ↓reduceIte, disableTraceWprobe, SystemState.getTp, hTpB,
          Bool.not_true, Bool.false_eq_true, SystemState.setTp]
        by_cases hTpA : s.tpInstA = true
        · simp only [SystemState.tpEnabled, hTpA, Bool.or_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
          exact
            ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact, h.smRefAExact, by simpa [countActiveTriggersFor_def, hSm] using h.smRefBExact,
             by simpa [hTpA] using h.enabledMatchA, rfl, by simp [SystemState.tpEnabled, hBpT],
             fun _ => rfl, fun hpos => by (try dsimp only at hpos); omega, h.triggerFileSome,
             fun htf => by rw [hTfNone] at htf; contradiction,
             fun htf => by rw [hTfNone] at htf; contradiction,
             h.callRefExact, h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger,
             h.inactiveClean, h.hwSyncWhenIdle, h.deletedClean,
             slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
        · have hTpAF : s.tpInstA = false := Bool.eq_false_iff.mpr hTpA
          simp only [SystemState.tpEnabled, hTpAF, Bool.or_self, Bool.not_false, ↓reduceIte,
            unregisterTraceWprobe, hBpT, hNoInf, Bool.or_false, ↓reduceIte]
          exact
            ⟨by simp [anyInFlight_def] at hNoInf ⊢; exact ⟨h.noUaf, hNoInf⟩, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact, h.smRefAExact, by simpa [countActiveTriggersFor_def, hSm] using h.smRefBExact,
             by simpa [hTpAF] using h.enabledMatchA, rfl, by simp [SystemState.tpEnabled],
             by simpa [hTpAF] using h.extSmRefEnabledA, fun hpos => by (try dsimp only at hpos); omega,
             h.triggerFileSome,
             fun htf => by rw [hTfNone] at htf; contradiction,
             fun htf => by rw [hTfNone] at htf; contradiction,
             h.callRefExact, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => hNoInf,
             fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hbp => by simp at hbp,
             fun hdel => by have := h.deletedClean hdel; rw [hBpT] at this; exact absurd this.1 (by simp),
             slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
      · have hEnF : s.fileB.enabled = false := Bool.eq_false_iff.mpr hEn
        simp only [hEnF, Bool.false_eq_true, ↓reduceIte]
        simpa [hEnF] using wf_setSoftDisabledB h false
    · have hSmBne : (s.fileB.smRef != 0) = true := by simp [hSm]
      simp only [hSmBne, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      simpa using wf_setSoftDisabledB h true

private theorem attachOtherTrigger_preserves_wf {s : SystemState} (h : WellFormed s)
    (inst : InstId) (isOnWp : Bool) :
    WellFormed (step .v22OptionA s (.attachOtherTrigger inst isOnWp)) := by
  simp only [step, attachOtherTrigger]
  by_cases hDel : s.deleted = true
  · simp [hDel]; exact h
  · have hDelF : s.deleted = false := Bool.eq_false_iff.mpr hDel
    simp only [hDelF, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, ftraceEventEnableDisable, enableTraceWprobe]
    cases inst with
    | instA =>
      simp only [SystemState.getFile, SystemState.setFile, SystemState.getTp, SystemState.setTp]
      by_cases hSm0 : s.fileA.smRef = 0
      · simp only [hSm0, Nat.zero_add, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte]
        by_cases hEnA : s.fileA.enabled = true
        · have hTpA : s.tpInstA = true := by rw [← h.enabledMatchA]; exact hEnA
          simp only [hEnA, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact
            ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact,
             by have := h.smRefAExact; simp [countActiveTriggersFor_def] at this ⊢; (try rw [hSm0] at this); omega, h.smRefBExact,
             by simpa [hEnA] using h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, fun _ => hTpA, h.extSmRefEnabledB,
             h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
             h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger, h.inactiveClean,
             h.hwSyncWhenIdle, h.deletedClean, slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
        · have hEnAF : s.fileA.enabled = false := Bool.eq_false_iff.mpr hEnA
          have hTpAF : s.tpInstA = false := by rw [← h.enabledMatchA]; exact hEnAF
          simp only [hEnAF, Bool.not_false, ↓reduceIte, hDelF, Bool.false_eq_true]
          by_cases hTref : s.triggerRef > 0
          · simp [hTref]; exact h
          · have hTref0 : s.triggerRef = 0 := Nat.eq_zero_of_not_pos hTref
            have hTfNone : s.triggerFile = none := (triggerFile_none_iff_triggerRef_zero h).mp hTref0
            have hAddr := h.addrRestoredWhenNoTrigger hTref0
            simp only [hTref, decide_false, Bool.false_eq_true, ↓reduceIte, hTpAF, Bool.false_eq_true]
            by_cases hTpB : s.tpInstB = true
            · have hBpT : s.bpActive = true := by rw [h.bpMatchTp]; simp [SystemState.tpEnabled, hTpB]
              simp only [SystemState.tpEnabled, hTpAF, hTpB, Bool.false_or, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte]
              exact
                ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact,
                 by have := h.smRefAExact; simp [countActiveTriggersFor_def] at this ⊢; (try rw [hSm0] at this); omega, h.smRefBExact,
                 rfl, by simpa [hTpB] using h.enabledMatchB, by simp [SystemState.tpEnabled, hBpT],
                 fun _ => rfl, fun _ => rfl, h.triggerFileSome,
                 fun htf => by rw [hTfNone] at htf; contradiction,
                 fun htf => by rw [hTfNone] at htf; contradiction,
                 h.callRefExact, h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger,
                 fun hbp => by rw [hBpT] at hbp; simp at hbp,
                 h.hwSyncWhenIdle, fun hdel => by simp [hDelF] at hdel,
                 slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
            · have hTpBF : s.tpInstB = false := Bool.eq_false_iff.mpr hTpB
              simp only [SystemState.tpEnabled, hTpAF, hTpBF, Bool.or_self, Bool.not_false, ↓reduceIte]
              exact
                ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact,
                 by have := h.smRefAExact; simp [countActiveTriggersFor_def] at this ⊢; (try rw [hSm0] at this); omega, h.smRefBExact,
                 rfl, by simpa [hTpBF] using h.enabledMatchB, by simp [SystemState.tpEnabled],
                 fun _ => rfl, by simpa [hTpBF] using h.extSmRefEnabledB, h.triggerFileSome,
                 fun htf => by rw [hTfNone] at htf; contradiction,
                 fun htf => by rw [hTfNone] at htf; contradiction,
                 h.callRefExact,
                 fun _ => ⟨hAddr.1, hAddr.1, hAddr.1, hAddr.2.2.2⟩,
                 h.noInFlightWhenNoTrigger, fun hbp => by simp at hbp,
                 fun _ _ => ⟨rfl, rfl⟩, fun hdel => by simp [hDelF] at hdel,
                 slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
      · have hGt : s.fileA.smRef + 1 > 1 := by omega
        have hTpA : s.tpInstA = true := by
          by_cases hext : s.fileA.extSmRef > 0
          · exact h.extSmRefEnabledA hext
          · have hCntPos : countActiveTriggersFor s .instA > 0 := by have := h.smRefAExact; omega
            have hTrefPos : s.triggerRef > 0 := by
              have := countActiveTriggers_eq_sum s; rw [h.triggerRefExact]; omega
            have hSome := h.triggerFileSome.mp hTrefPos
            cases htf : s.triggerFile with
            | none => rw [htf] at hSome; simp at hSome
            | some owner =>
              cases owner with
              | instA => exact (h.triggerOwnerA htf).1
              | instB =>
                have hA0 := countActiveTriggersFor_zero_of_other_owner h .instB htf
                simp [otherInst] at hA0; omega
        simp only [hGt, ↓reduceIte]
        exact
          ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact,
           by have := h.smRefAExact; simp [countActiveTriggersFor_def] at this ⊢; omega, h.smRefBExact,
           h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, fun _ => hTpA, h.extSmRefEnabledB,
           h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
           h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger, h.inactiveClean,
           h.hwSyncWhenIdle, h.deletedClean, slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
    | instB =>
      simp only [SystemState.getFile, SystemState.setFile, SystemState.getTp, SystemState.setTp]
      by_cases hSm0 : s.fileB.smRef = 0
      · simp only [hSm0, Nat.zero_add, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte]
        by_cases hEnB : s.fileB.enabled = true
        · have hTpB : s.tpInstB = true := by rw [← h.enabledMatchB]; exact hEnB
          simp only [hEnB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact
            ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact,
             h.smRefAExact, by have := h.smRefBExact; simp [countActiveTriggersFor_def] at this ⊢; (try rw [hSm0] at this); omega,
             h.enabledMatchA, by simpa [hEnB] using h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, fun _ => hTpB,
             h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
             h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger, h.inactiveClean,
             h.hwSyncWhenIdle, h.deletedClean, slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
        · have hEnBF : s.fileB.enabled = false := Bool.eq_false_iff.mpr hEnB
          have hTpBF : s.tpInstB = false := by rw [← h.enabledMatchB]; exact hEnBF
          simp only [hEnBF, Bool.not_false, ↓reduceIte, hDelF, Bool.false_eq_true]
          by_cases hTref : s.triggerRef > 0
          · simp [hTref]; exact h
          · have hTref0 : s.triggerRef = 0 := Nat.eq_zero_of_not_pos hTref
            have hTfNone : s.triggerFile = none := (triggerFile_none_iff_triggerRef_zero h).mp hTref0
            have hAddr := h.addrRestoredWhenNoTrigger hTref0
            simp only [hTref, decide_false, Bool.false_eq_true, ↓reduceIte, hTpBF, Bool.false_eq_true]
            by_cases hTpA : s.tpInstA = true
            · have hBpT : s.bpActive = true := by rw [h.bpMatchTp]; simp [SystemState.tpEnabled, hTpA]
              simp only [SystemState.tpEnabled, hTpA, hTpBF, Bool.or_false, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte]
              exact
                ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact,
                 h.smRefAExact, by have := h.smRefBExact; simp [countActiveTriggersFor_def] at this ⊢; (try rw [hSm0] at this); omega,
                 by simpa [hTpA] using h.enabledMatchA, rfl, by simp [SystemState.tpEnabled, hBpT],
                 fun _ => rfl, fun _ => rfl, h.triggerFileSome,
                 fun htf => by rw [hTfNone] at htf; contradiction,
                 fun htf => by rw [hTfNone] at htf; contradiction,
                 h.callRefExact, h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger,
                 fun hbp => by rw [hBpT] at hbp; simp at hbp,
                 h.hwSyncWhenIdle, fun hdel => by simp [hDelF] at hdel,
                 slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
            · have hTpAF : s.tpInstA = false := Bool.eq_false_iff.mpr hTpA
              simp only [SystemState.tpEnabled, hTpAF, hTpBF, Bool.or_self, Bool.not_false, ↓reduceIte]
              exact
                ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact,
                 h.smRefAExact, by have := h.smRefBExact; simp [countActiveTriggersFor_def] at this ⊢; (try rw [hSm0] at this); omega,
                 by simpa [hTpAF] using h.enabledMatchA, rfl, by simp [SystemState.tpEnabled],
                 by simpa [hTpAF] using h.extSmRefEnabledA, fun _ => rfl, h.triggerFileSome,
                 fun htf => by rw [hTfNone] at htf; contradiction,
                 fun htf => by rw [hTfNone] at htf; contradiction,
                 h.callRefExact,
                 fun _ => ⟨hAddr.1, hAddr.1, hAddr.1, hAddr.2.2.2⟩,
                 h.noInFlightWhenNoTrigger, fun hbp => by simp at hbp,
                 fun _ _ => ⟨rfl, rfl⟩, fun hdel => by simp [hDelF] at hdel,
                 slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
      · have hGt : s.fileB.smRef + 1 > 1 := by omega
        have hTpB : s.tpInstB = true := by
          by_cases hext : s.fileB.extSmRef > 0
          · exact h.extSmRefEnabledB hext
          · have hCntPos : countActiveTriggersFor s .instB > 0 := by have := h.smRefBExact; omega
            have hTrefPos : s.triggerRef > 0 := by
              have := countActiveTriggers_eq_sum s; rw [h.triggerRefExact]; omega
            have hSome := h.triggerFileSome.mp hTrefPos
            cases htf : s.triggerFile with
            | none => rw [htf] at hSome; simp at hSome
            | some owner =>
              cases owner with
              | instA =>
                have hB0 := countActiveTriggersFor_zero_of_other_owner h .instA htf
                simp [otherInst] at hB0; omega
              | instB => exact (h.triggerOwnerB htf).1
        simp only [hGt, ↓reduceIte]
        exact
          ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact,
           h.smRefAExact, by have := h.smRefBExact; simp [countActiveTriggersFor_def] at this ⊢; omega,
           h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, fun _ => hTpB,
           h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
           h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger, h.inactiveClean,
           h.hwSyncWhenIdle, h.deletedClean, slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩

private theorem detachOtherTrigger_preserves_wf {s : SystemState} (h : WellFormed s)
    (inst : InstId) (isOnWp : Bool) :
    WellFormed (step .v22OptionA s (.detachOtherTrigger inst isOnWp)) := by
  simp only [step, detachOtherTrigger]
  cases inst with
  | instA =>
    simp only [SystemState.getFile, SystemState.setFile]
    by_cases hExt0 : s.fileA.extSmRef = 0
    · simp [hExt0]; exact h
    · have hExtPos : s.fileA.extSmRef > 0 := Nat.pos_of_ne_zero hExt0
      have hTpA : s.tpInstA = true := h.extSmRefEnabledA hExtPos
      have hEnA : s.fileA.enabled = true := by rw [h.enabledMatchA]; exact hTpA
      have hSmNe0 : (s.fileA.smRef == 0) = false := by have := h.smRefAExact; simp; omega
      simp only [hExt0, beq_iff_eq, ↓reduceIte, ftraceEventEnableDisable,
        SystemState.getFile, SystemState.setFile, hSmNe0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hRem : s.fileA.smRef - 1 > 0
      · simp only [hRem, ↓reduceIte]
        exact
          ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact,
           by have := h.smRefAExact; simp [countActiveTriggersFor_def] at this ⊢; (try rw [hSm0] at this); omega, h.smRefBExact,
           by simpa [hEnA] using h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, fun _ => hTpA, h.extSmRefEnabledB,
           h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
           h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger, h.inactiveClean,
           h.hwSyncWhenIdle, h.deletedClean, slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
      · have hExt1 : s.fileA.extSmRef = 1 := by have := h.smRefAExact; omega
        have hCntA0 : countActiveTriggersFor s .instA = 0 := by have := h.smRefAExact; omega
        have ⟨hTfNone, hTref0⟩ := triggerFile_none_of_zero_active_and_tp h .instA hTpA hCntA0
        have hNoInf : anyInFlight s = false := h.noInFlightWhenNoTrigger hTref0
        have hBpT : s.bpActive = true := by rw [h.bpMatchTp]; simp [SystemState.tpEnabled, hTpA]
        simp only [hRem, ↓reduceIte, hEnA, Bool.and_true]
        by_cases hSd : s.fileA.softDisabled = true
        · simp only [hSd, ↓reduceIte, disableTraceWprobe, SystemState.getTp, hTpA,
            Bool.not_true, Bool.false_eq_true, SystemState.setTp]
          by_cases hTpB : s.tpInstB = true
          · simp only [SystemState.tpEnabled, hTpB, Bool.false_or, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte]
            exact
              ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact,
               by simp only [countActiveTriggersFor_def] at hCntA0 ⊢; omega, h.smRefBExact,
               rfl, by simpa [hTpB] using h.enabledMatchB, by simp [SystemState.tpEnabled, hBpT],
               fun hpos => by (try dsimp only at hpos); omega, fun _ => rfl, h.triggerFileSome,
               fun htf => by rw [hTfNone] at htf; contradiction,
               fun htf => by rw [hTfNone] at htf; contradiction,
               h.callRefExact, h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger,
               h.inactiveClean, h.hwSyncWhenIdle, h.deletedClean,
               slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
          · have hTpBF : s.tpInstB = false := Bool.eq_false_iff.mpr hTpB
            simp only [SystemState.tpEnabled, hTpBF, Bool.or_self, Bool.not_false, ↓reduceIte,
              unregisterTraceWprobe, hBpT, hNoInf, Bool.or_false, ↓reduceIte]
            exact
              ⟨by simp [anyInFlight_def] at hNoInf ⊢; exact ⟨h.noUaf, hNoInf⟩, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact,
               by simp only [countActiveTriggersFor_def] at hCntA0 ⊢; omega, h.smRefBExact,
               rfl, by simpa [hTpBF] using h.enabledMatchB, by simp [SystemState.tpEnabled],
               fun hpos => by (try dsimp only at hpos); omega, by simpa [hTpBF] using h.extSmRefEnabledB,
               h.triggerFileSome,
               fun htf => by rw [hTfNone] at htf; contradiction,
               fun htf => by rw [hTfNone] at htf; contradiction,
               h.callRefExact, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => hNoInf,
               fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hbp => by simp at hbp,
               fun hdel => by have := h.deletedClean hdel; rw [hBpT] at this; exact absurd this.1 (by simp),
               slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
        · have hSdF : s.fileA.softDisabled = false := Bool.eq_false_iff.mpr hSd
          simp only [hSdF, Bool.false_eq_true, ↓reduceIte]
          exact
            ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact,
             by simp only [countActiveTriggersFor_def] at hCntA0 ⊢; omega, h.smRefBExact,
             by simpa [hEnA] using h.enabledMatchA, h.enabledMatchB, h.bpMatchTp,
             fun hpos => by (try dsimp only at hpos); omega, h.extSmRefEnabledB,
             h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
             h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger, h.inactiveClean,
             h.hwSyncWhenIdle, h.deletedClean, slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
  | instB =>
    simp only [SystemState.getFile, SystemState.setFile]
    by_cases hExt0 : s.fileB.extSmRef = 0
    · simp [hExt0]; exact h
    · have hExtPos : s.fileB.extSmRef > 0 := Nat.pos_of_ne_zero hExt0
      have hTpB : s.tpInstB = true := h.extSmRefEnabledB hExtPos
      have hEnB : s.fileB.enabled = true := by rw [h.enabledMatchB]; exact hTpB
      have hSmNe0 : (s.fileB.smRef == 0) = false := by have := h.smRefBExact; simp; omega
      simp only [hExt0, beq_iff_eq, ↓reduceIte, ftraceEventEnableDisable,
        SystemState.getFile, SystemState.setFile, hSmNe0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hRem : s.fileB.smRef - 1 > 0
      · simp only [hRem, ↓reduceIte]
        exact
          ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact,
           h.smRefAExact, by have := h.smRefBExact; simp [countActiveTriggersFor_def] at this ⊢; (try rw [hSm0] at this); omega,
           h.enabledMatchA, by simpa [hEnB] using h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, fun _ => hTpB,
           h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
           h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger, h.inactiveClean,
           h.hwSyncWhenIdle, h.deletedClean, slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
      · have hExt1 : s.fileB.extSmRef = 1 := by have := h.smRefBExact; omega
        have hCntB0 : countActiveTriggersFor s .instB = 0 := by have := h.smRefBExact; omega
        have ⟨hTfNone, hTref0⟩ := triggerFile_none_of_zero_active_and_tp h .instB hTpB hCntB0
        have hNoInf : anyInFlight s = false := h.noInFlightWhenNoTrigger hTref0
        have hBpT : s.bpActive = true := by rw [h.bpMatchTp]; simp [SystemState.tpEnabled, hTpB]
        simp only [hRem, ↓reduceIte, hEnB, Bool.and_true]
        by_cases hSd : s.fileB.softDisabled = true
        · simp only [hSd, ↓reduceIte, disableTraceWprobe, SystemState.getTp, hTpB,
            Bool.not_true, Bool.false_eq_true, SystemState.setTp]
          by_cases hTpA : s.tpInstA = true
          · simp only [SystemState.tpEnabled, hTpA, Bool.or_false, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte]
            exact
              ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact,
               h.smRefAExact, by simp only [countActiveTriggersFor_def] at hCntB0 ⊢; omega,
               by simpa [hTpA] using h.enabledMatchA, rfl, by simp [SystemState.tpEnabled, hBpT],
               fun _ => rfl, fun hpos => by (try dsimp only at hpos); omega, h.triggerFileSome,
               fun htf => by rw [hTfNone] at htf; contradiction,
               fun htf => by rw [hTfNone] at htf; contradiction,
               h.callRefExact, h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger,
               h.inactiveClean, h.hwSyncWhenIdle, h.deletedClean,
               slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
          · have hTpAF : s.tpInstA = false := Bool.eq_false_iff.mpr hTpA
            simp only [SystemState.tpEnabled, hTpAF, Bool.or_self, Bool.not_false, ↓reduceIte,
              unregisterTraceWprobe, hBpT, hNoInf, Bool.or_false, ↓reduceIte]
            exact
              ⟨by simp [anyInFlight_def] at hNoInf ⊢; exact ⟨h.noUaf, hNoInf⟩, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact,
               h.smRefAExact, by simp only [countActiveTriggersFor_def] at hCntB0 ⊢; omega,
               by simpa [hTpAF] using h.enabledMatchA, rfl, by simp [SystemState.tpEnabled],
               by simpa [hTpAF] using h.extSmRefEnabledA, fun hpos => by (try dsimp only at hpos); omega,
               h.triggerFileSome,
               fun htf => by rw [hTfNone] at htf; contradiction,
               fun htf => by rw [hTfNone] at htf; contradiction,
               h.callRefExact, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => hNoInf,
               fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hbp => by simp at hbp,
               fun hdel => by have := h.deletedClean hdel; rw [hBpT] at this; exact absurd this.1 (by simp),
               slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
        · have hSdF : s.fileB.softDisabled = false := Bool.eq_false_iff.mpr hSd
          simp only [hSdF, Bool.false_eq_true, ↓reduceIte]
          exact
            ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact,
             h.smRefAExact, by simp only [countActiveTriggersFor_def] at hCntB0 ⊢; omega,
             h.enabledMatchA, by simpa [hEnB] using h.enabledMatchB, h.bpMatchTp,
             h.extSmRefEnabledA, fun hpos => by (try dsimp only at hpos); omega,
             h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
             h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger, h.inactiveClean,
             h.hwSyncWhenIdle, h.deletedClean, slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩

private theorem attachWprobeTrigger_preserves_wf {s : SystemState} (h : WellFormed s)
    (slot : SlotId) (inst : InstId) (isClr hasFld : Bool) (cnt : Option Nat) (hasFlt : Bool) :
    WellFormed (step .v22OptionA s (.attachWprobeTrigger slot inst isClr hasFld cnt hasFlt)) := by
  simp only [step, attachWprobeTrigger]
  by_cases hDel : s.deleted = true
  · simp [hDel]; exact h
  · have hDelF : s.deleted = false := Bool.eq_false_iff.mpr hDel
    simp only [hDelF, Bool.false_eq_true, ↓reduceIte]
    cases hSl : s.getSlot slot with
    | some _ => simp only [Option.isSome_some, ↓reduceIte]; exact h
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      by_cases hTrefPos : s.triggerRef > 0
      · have hTrefNe0 : (s.triggerRef == 0) = false := by simp; omega
        simp only [hTrefPos, ↓reduceIte, hTrefNe0, Bool.false_eq_true]
        by_cases hSame : (s.triggerFile == some inst) = true
        · have hTfEq : s.triggerFile = some inst := (optionInst_beq_iff _ _).mp hSame
          have hBusyF : (s.triggerFile != some inst) = false := by simp [bne, hSame]
          simp only [hBusyF, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, ftraceEventEnableDisable]
          cases inst with
          | instA =>
            have hCntB0 := countActiveTriggersFor_zero_of_other_owner h .instA hTfEq
            simp [otherInst] at hCntB0
            have hSmGt1 : s.fileA.smRef + 1 > 1 := by
              have hSum := countActiveTriggers_eq_sum s; have := h.triggerRefExact; have := h.smRefAExact; omega
            simp only [SystemState.getFile, SystemState.setFile, hSmGt1, ↓reduceIte]
            cases slot with
            | s0 =>
              simp only [SystemState.getSlot] at hSl; simp only [SystemState.setSlot]
              exact
                ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
                 by unfold countActiveTriggers; simp [hSl]; have := h.triggerRefExact; unfold countActiveTriggers at this; simp [hSl] at this; omega,
                 by unfold countActiveTriggersFor; simp [hSl]; have := h.smRefAExact; unfold countActiveTriggersFor at this; simp [hSl] at this; omega,
                 by unfold countActiveTriggersFor; simp [hSl]; have := h.smRefBExact; unfold countActiveTriggersFor at this; simp [hSl] at this; exact this,
                 h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
                 by simp [hTfEq], h.triggerOwnerA, h.triggerOwnerB,
                 by (try dsimp only); simp [h.callRefExact, hTrefPos],
                 fun h0 => by simp at h0, fun h0 => by simp at h0,
                 h.inactiveClean, h.hwSyncWhenIdle, fun hdel => by simp [hDelF] at hdel,
                 by simp [slotWF, hTfEq], slotWF_transfer rfl h.slot1WF⟩
            | s1 =>
              simp only [SystemState.getSlot] at hSl; simp only [SystemState.setSlot]
              exact
                ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
                 by unfold countActiveTriggers; simp [hSl]; have := h.triggerRefExact; unfold countActiveTriggers at this; simp [hSl] at this; omega,
                 by unfold countActiveTriggersFor; simp [hSl]; have := h.smRefAExact; unfold countActiveTriggersFor at this; simp [hSl] at this; omega,
                 by unfold countActiveTriggersFor; simp [hSl]; have := h.smRefBExact; unfold countActiveTriggersFor at this; simp [hSl] at this; exact this,
                 h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
                 by simp [hTfEq], h.triggerOwnerA, h.triggerOwnerB,
                 by (try dsimp only); simp [h.callRefExact, hTrefPos],
                 fun h0 => by simp at h0, fun h0 => by simp at h0,
                 h.inactiveClean, h.hwSyncWhenIdle, fun hdel => by simp [hDelF] at hdel,
                 slotWF_transfer rfl h.slot0WF, by simp [slotWF, hTfEq]⟩
          | instB =>
            have hCntA0 := countActiveTriggersFor_zero_of_other_owner h .instB hTfEq
            simp [otherInst] at hCntA0
            have hSmGt1 : s.fileB.smRef + 1 > 1 := by
              have hSum := countActiveTriggers_eq_sum s; have := h.triggerRefExact; have := h.smRefBExact; omega
            simp only [SystemState.getFile, SystemState.setFile, hSmGt1, ↓reduceIte]
            cases slot with
            | s0 =>
              simp only [SystemState.getSlot] at hSl; simp only [SystemState.setSlot]
              exact
                ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
                 by unfold countActiveTriggers; simp [hSl]; have := h.triggerRefExact; unfold countActiveTriggers at this; simp [hSl] at this; omega,
                 by unfold countActiveTriggersFor; simp [hSl]; have := h.smRefAExact; unfold countActiveTriggersFor at this; simp [hSl] at this; exact this,
                 by unfold countActiveTriggersFor; simp [hSl]; have := h.smRefBExact; unfold countActiveTriggersFor at this; simp [hSl] at this; omega,
                 h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
                 by simp [hTfEq], h.triggerOwnerA, h.triggerOwnerB,
                 by (try dsimp only); simp [h.callRefExact, hTrefPos],
                 fun h0 => by simp at h0, fun h0 => by simp at h0,
                 h.inactiveClean, h.hwSyncWhenIdle, fun hdel => by simp [hDelF] at hdel,
                 by simp [slotWF, hTfEq], slotWF_transfer rfl h.slot1WF⟩
            | s1 =>
              simp only [SystemState.getSlot] at hSl; simp only [SystemState.setSlot]
              exact
                ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
                 by unfold countActiveTriggers; simp [hSl]; have := h.triggerRefExact; unfold countActiveTriggers at this; simp [hSl] at this; omega,
                 by unfold countActiveTriggersFor; simp [hSl]; have := h.smRefAExact; unfold countActiveTriggersFor at this; simp [hSl] at this; exact this,
                 by unfold countActiveTriggersFor; simp [hSl]; have := h.smRefBExact; unfold countActiveTriggersFor at this; simp [hSl] at this; omega,
                 h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
                 by simp [hTfEq], h.triggerOwnerA, h.triggerOwnerB,
                 by (try dsimp only); simp [h.callRefExact, hTrefPos],
                 fun h0 => by simp at h0, fun h0 => by simp at h0,
                 h.inactiveClean, h.hwSyncWhenIdle, fun hdel => by simp [hDelF] at hdel,
                 slotWF_transfer rfl h.slot0WF, by simp [slotWF, hTfEq]⟩
        · have hSameF : (s.triggerFile == some inst) = false := Bool.eq_false_iff.mpr hSame
          have hBusyT : (s.triggerFile != some inst) = true := by simp [bne, hSameF]
          simp [hBusyT]; exact h
      · have hTref0 : s.triggerRef = 0 := Nat.eq_zero_of_not_pos hTrefPos
        have hCall0 : s.callRef = 0 := by simp [h.callRefExact, hTref0]
        simp only [hTrefPos, ↓reduceIte]
        by_cases hTpEn : s.tpEnabled = true
        · simp [hTpEn]; exact h
        · have hTpEnF : s.tpEnabled = false := Bool.eq_false_iff.mpr hTpEn
          have hTpAF : s.tpInstA = false := by
            unfold SystemState.tpEnabled at hTpEnF; cases h1 : s.tpInstA <;> simp [h1] at hTpEnF ⊢
          have hTpBF : s.tpInstB = false := by
            unfold SystemState.tpEnabled at hTpEnF; cases h1 : s.tpInstB <;> simp [h1] at hTpEnF ⊢
          have hEnAF : s.fileA.enabled = false := by rw [h.enabledMatchA]; exact hTpAF
          have hEnBF : s.fileB.enabled = false := by rw [h.enabledMatchB]; exact hTpBF
          have hExtA0 : s.fileA.extSmRef = 0 := by
            cases Nat.eq_zero_or_pos s.fileA.extSmRef with
            | inl h0 => exact h0
            | inr hp => have := h.extSmRefEnabledA hp; rw [hTpAF] at this; contradiction
          have hExtB0 : s.fileB.extSmRef = 0 := by
            cases Nat.eq_zero_or_pos s.fileB.extSmRef with
            | inl h0 => exact h0
            | inr hp => have := h.extSmRefEnabledB hp; rw [hTpBF] at this; contradiction
          have hCnt0 : countActiveTriggers s = 0 := by rw [← h.triggerRefExact]; exact hTref0
          have hCntA0 : countActiveTriggersFor s .instA = 0 := by have := countActiveTriggers_eq_sum s; omega
          have hCntB0 : countActiveTriggersFor s .instB = 0 := by have := countActiveTriggers_eq_sum s; omega
          have hSmA0 : s.fileA.smRef = 0 := by rw [h.smRefAExact, hCntA0, hExtA0]
          have hSmB0 : s.fileB.smRef = 0 := by rw [h.smRefBExact, hCntB0, hExtB0]
          have hSlot0NotIn : ∀ e, s.slot0 = some e → e.inList = false := by
            intro e he; unfold countActiveTriggers at hCnt0; simp [he] at hCnt0
            cases hl : e.inList with | false => rfl | true => simp [hl] at hCnt0
          have hSlot1NotIn : ∀ e, s.slot1 = some e → e.inList = false := by
            intro e he; unfold countActiveTriggers at hCnt0; simp [he] at hCnt0
            cases hl : e.inList with | false => rfl | true => simp [hl] at hCnt0
          simp only [hTpEnF, Bool.false_eq_true, ↓reduceIte, hTref0, beq_self_eq_true, gt_iff_lt, Nat.lt_irrefl, decide_false,
            ftraceEventEnableDisable, enableTraceWprobe, hDelF, Bool.not_true, Bool.not_false]
          cases inst with
          | instA =>
            simp only [SystemState.getFile, SystemState.setFile, SystemState.getTp, SystemState.setTp,
              hSmA0, Nat.zero_add, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte, hEnAF, Bool.not_false,
              hTpAF, Bool.false_eq_true, SystemState.tpEnabled, hTpBF, Bool.or_self, Bool.not_true]
            cases slot with
            | s0 =>
              simp only [SystemState.getSlot] at hSl; simp only [SystemState.setSlot]
              exact
                ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
                 by unfold countActiveTriggers; cases h1 : s.slot1 with | none => rfl | some e1 => simp [hSlot1NotIn e1 h1],
                 by unfold countActiveTriggersFor; cases h1 : s.slot1 with | none => simp [hExtA0] | some e1 => simp [hSlot1NotIn e1 h1, hExtA0],
                 by unfold countActiveTriggersFor; cases h1 : s.slot1 with | none => simp [hSmB0, hExtB0] | some e1 => simp [hSlot1NotIn e1 h1, hSmB0, hExtB0],
                 rfl, by simp [hEnBF, hTpBF], by simp [SystemState.tpEnabled],
                 fun _ => rfl, fun hpos => by (try dsimp only at hpos); omega,
                 by simp, fun _ => ⟨rfl, rfl⟩, fun htf => by simp at htf,
                 by (try dsimp only); simp [hCall0],
                 fun h0 => by simp at h0, fun h0 => by simp at h0,
                 fun hbp => by simp at hbp, fun _ _ => ⟨rfl, rfl⟩, fun hdel => by simp [hDelF] at hdel,
                 by simp [slotWF],
                 by have hs1 := h.slot1WF; unfold slotWF at hs1 ⊢
                    cases h1 : s.slot1 with
                    | none => trivial
                    | some e1 =>
                      simp [h1] at hs1 ⊢
                      have hni := hSlot1NotIn e1 h1
                      exact ⟨fun hl => by rw [hni] at hl; contradiction, hs1.2.1, hs1.2.2⟩⟩
            | s1 =>
              simp only [SystemState.getSlot] at hSl; simp only [SystemState.setSlot]
              exact
                ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
                 by unfold countActiveTriggers; cases h0 : s.slot0 with | none => rfl | some e0 => simp [hSlot0NotIn e0 h0],
                 by unfold countActiveTriggersFor; cases h0 : s.slot0 with | none => simp [hExtA0] | some e0 => simp [hSlot0NotIn e0 h0, hExtA0],
                 by unfold countActiveTriggersFor; cases h0 : s.slot0 with | none => simp [hSmB0, hExtB0] | some e0 => simp [hSlot0NotIn e0 h0, hSmB0, hExtB0],
                 rfl, by simp [hEnBF, hTpBF], by simp [SystemState.tpEnabled],
                 fun _ => rfl, fun hpos => by (try dsimp only at hpos); omega,
                 by simp, fun _ => ⟨rfl, rfl⟩, fun htf => by simp at htf,
                 by (try dsimp only); simp [hCall0],
                 fun h0 => by simp at h0, fun h0 => by simp at h0,
                 fun hbp => by simp at hbp, fun _ _ => ⟨rfl, rfl⟩, fun hdel => by simp [hDelF] at hdel,
                 by have hs0 := h.slot0WF; unfold slotWF at hs0 ⊢
                    cases h0 : s.slot0 with
                    | none => trivial
                    | some e0 =>
                      simp [h0] at hs0 ⊢
                      have hni := hSlot0NotIn e0 h0
                      exact ⟨fun hl => by rw [hni] at hl; contradiction, hs0.2.1, hs0.2.2⟩,
                 by simp [slotWF]⟩
          | instB =>
            simp only [SystemState.getFile, SystemState.setFile, SystemState.getTp, SystemState.setTp,
              hSmB0, Nat.zero_add, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte, hEnBF, Bool.not_false,
              hTpBF, Bool.false_eq_true, SystemState.tpEnabled, hTpAF, Bool.or_self, Bool.not_true]
            cases slot with
            | s0 =>
              simp only [SystemState.getSlot] at hSl; simp only [SystemState.setSlot]
              exact
                ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
                 by unfold countActiveTriggers; cases h1 : s.slot1 with | none => rfl | some e1 => simp [hSlot1NotIn e1 h1],
                 by unfold countActiveTriggersFor; cases h1 : s.slot1 with | none => simp [hSmA0, hExtA0] | some e1 => simp [hSlot1NotIn e1 h1, hSmA0, hExtA0],
                 by unfold countActiveTriggersFor; cases h1 : s.slot1 with | none => simp [hExtB0] | some e1 => simp [hSlot1NotIn e1 h1, hExtB0],
                 by simp [hEnAF, hTpAF], rfl, by simp [SystemState.tpEnabled],
                 fun hpos => by (try dsimp only at hpos); omega, fun _ => rfl,
                 by simp, fun htf => by simp at htf, fun _ => ⟨rfl, rfl⟩,
                 by (try dsimp only); simp [hCall0],
                 fun h0 => by simp at h0, fun h0 => by simp at h0,
                 fun hbp => by simp at hbp, fun _ _ => ⟨rfl, rfl⟩, fun hdel => by simp [hDelF] at hdel,
                 by simp [slotWF],
                 by have hs1 := h.slot1WF; unfold slotWF at hs1 ⊢
                    cases h1 : s.slot1 with
                    | none => trivial
                    | some e1 =>
                      simp [h1] at hs1 ⊢
                      have hni := hSlot1NotIn e1 h1
                      exact ⟨fun hl => by rw [hni] at hl; contradiction, hs1.2.1, hs1.2.2⟩⟩
            | s1 =>
              simp only [SystemState.getSlot] at hSl; simp only [SystemState.setSlot]
              exact
                ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
                 by unfold countActiveTriggers; cases h0 : s.slot0 with | none => rfl | some e0 => simp [hSlot0NotIn e0 h0],
                 by unfold countActiveTriggersFor; cases h0 : s.slot0 with | none => simp [hSmA0, hExtA0] | some e0 => simp [hSlot0NotIn e0 h0, hSmA0, hExtA0],
                 by unfold countActiveTriggersFor; cases h0 : s.slot0 with | none => simp [hExtB0] | some e0 => simp [hSlot0NotIn e0 h0, hExtB0],
                 by simp [hEnAF, hTpAF], rfl, by simp [SystemState.tpEnabled],
                 fun hpos => by (try dsimp only at hpos); omega, fun _ => rfl,
                 by simp, fun htf => by simp at htf, fun _ => ⟨rfl, rfl⟩,
                 by (try dsimp only); simp [hCall0],
                 fun h0 => by simp at h0, fun h0 => by simp at h0,
                 fun hbp => by simp at hbp, fun _ _ => ⟨rfl, rfl⟩, fun hdel => by simp [hDelF] at hdel,
                 by have hs0 := h.slot0WF; unfold slotWF at hs0 ⊢
                    cases h0 : s.slot0 with
                    | none => trivial
                    | some e0 =>
                      simp [h0] at hs0 ⊢
                      have hni := hSlot0NotIn e0 h0
                      exact ⟨fun hl => by rw [hni] at hl; contradiction, hs0.2.1, hs0.2.2⟩,
                 by simp [slotWF]⟩

/-- Helper for `detachWprobeTrigger` when `triggerRef - 1 > 0` (non-last trigger). -/
private theorem detachWprobeTrigger_nonLast {s : SystemState} (h : WellFormed s)
    (slot : SlotId) (e : TriggerEntry)
    (hSl : s.getSlot slot = some e) (hIn : e.inList = true) (hRemPos : s.triggerRef - 1 > 0) :
    WellFormed (wprobeTriggerFree .v22OptionA (s.setSlot slot (some { e with inList := false })) slot) := by
  have hSlotWF : slotWF s (some e) := by
    cases slot with
    | s0 => simp [SystemState.getSlot] at hSl; rw [← hSl]; exact h.slot0WF
    | s1 => simp [SystemState.getSlot] at hSl; rw [← hSl]; exact h.slot1WF
  have ⟨hTfEq, _⟩ := hSlotWF.1 hIn
  have hTrefPos : s.triggerRef > 0 := h.triggerFileSome.mpr (by simp [hTfEq])
  have hCall1 : s.callRef = 1 := by simp [h.callRefExact, hTrefPos]
  unfold wprobeTriggerFree
  have hGetSet : (s.setSlot slot (some { e with inList := false })).getSlot slot = some { e with inList := false } := by
    cases slot <;> rfl
  rw [hGetSet]; dsimp only
  have hTrefSet : (s.setSlot slot (some { e with inList := false })).triggerRef = s.triggerRef := by
    cases slot <;> rfl
  rw [hTrefSet]
  simp only [hRemPos, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, ftraceEventEnableDisable]
  cases hi : e.inst with
  | instA =>
    rw [hi] at hTfEq
    have hCntB0 := countActiveTriggersFor_zero_of_other_owner h .instA hTfEq
    simp [otherInst] at hCntB0
    have hSmGe2 : s.fileA.smRef ≥ 2 := by
      have := countActiveTriggers_eq_sum s; have := h.triggerRefExact; have := h.smRefAExact; omega
    have hSmNe0' : s.fileA.smRef ≠ 0 := by omega
    have hSmNe0 : (s.fileA.smRef == 0) = false := by simp; omega
    have hSmRem : s.fileA.smRef - 1 > 0 := by omega
    have hFileASet : (s.setSlot slot (some { e with inList := false })).fileA = s.fileA := by
      cases slot <;> rfl
    simp only [SystemState.getFile, SystemState.setFile, hFileASet, hSmNe0, Bool.false_eq_true, ↓reduceIte, hSmRem]
    have hMk (flt : Bool) (infl : Bool) (hfl : flt = false) :
        WellFormed (({ s with triggerRef := s.triggerRef - 1, fileA := { s.fileA with smRef := s.fileA.smRef - 1 } }).setSlot slot (some { e with hasFilter := flt, inList := false, inFlight := infl, queuedKthread := true })) := by
      cases slot with
      | s0 =>
        simp only [SystemState.getSlot] at hSl; simp only [SystemState.setSlot]
        exact
          ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
           by unfold countActiveTriggers; simp [hSl, hIn]; have := h.triggerRefExact; unfold countActiveTriggers at this; simp [hSl, hIn] at this; omega,
           by unfold countActiveTriggersFor; simp [hSl, hIn, hi]; have := h.smRefAExact; unfold countActiveTriggersFor at this; simp [hSl, hIn, hi] at this; omega,
           by unfold countActiveTriggersFor; simp [hSl, hi]; have := h.smRefBExact; unfold countActiveTriggersFor at this; simp [hSl, hi] at this; exact this,
           h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
           by simp [hRemPos, hTfEq], h.triggerOwnerA, h.triggerOwnerB,
           by (try dsimp only); simp [hCall1, hRemPos],
           fun h0 => by dsimp only at h0; omega, fun h0 => by dsimp only at h0; omega,
           h.inactiveClean, h.hwSyncWhenIdle, fun hdel => by have := h.deletedClean hdel; omega,
           by simp [slotWF, hfl], slotWF_transfer rfl h.slot1WF⟩
      | s1 =>
        simp only [SystemState.getSlot] at hSl; simp only [SystemState.setSlot]
        exact
          ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
           by unfold countActiveTriggers; simp [hSl, hIn]; have := h.triggerRefExact; unfold countActiveTriggers at this; simp [hSl, hIn] at this; omega,
           by unfold countActiveTriggersFor; simp [hSl, hIn, hi]; have := h.smRefAExact; unfold countActiveTriggersFor at this; simp [hSl, hIn, hi] at this; omega,
           by unfold countActiveTriggersFor; simp [hSl, hi]; have := h.smRefBExact; unfold countActiveTriggersFor at this; simp [hSl, hi] at this; exact this,
           h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
           by simp [hRemPos, hTfEq], h.triggerOwnerA, h.triggerOwnerB,
           by (try dsimp only); simp [hCall1, hRemPos],
           fun h0 => by dsimp only at h0; omega, fun h0 => by dsimp only at h0; omega,
           h.inactiveClean, h.hwSyncWhenIdle, fun hdel => by have := h.deletedClean hdel; omega,
           slotWF_transfer rfl h.slot0WF, by simp [slotWF, hfl]⟩
    by_cases hFlt : e.hasFilter = true
    · simp only [hFlt, ↓reduceIte]
      have hBase := syncRCU_preserves_wf (hMk false false rfl)
      cases slot <;> simpa [SystemState.setSlot, SystemState.getSlot, syncRCU, drainSlotRCU_some, hi, hSmNe0', hSmRem] using hBase
    · have hFltF : e.hasFilter = false := Bool.eq_false_iff.mpr hFlt
      simp only [hFltF, Bool.false_eq_true, ↓reduceIte]
      have hBase := hMk e.hasFilter e.inFlight hFltF
      cases slot <;> simpa [SystemState.setSlot, hFltF, hi, hSmNe0', hSmRem] using hBase
  | instB =>
    rw [hi] at hTfEq
    have hCntA0 := countActiveTriggersFor_zero_of_other_owner h .instB hTfEq
    simp [otherInst] at hCntA0
    have hSmGe2 : s.fileB.smRef ≥ 2 := by
      have := countActiveTriggers_eq_sum s; have := h.triggerRefExact; have := h.smRefBExact; omega
    have hSmNe0' : s.fileB.smRef ≠ 0 := by omega
    have hSmNe0 : (s.fileB.smRef == 0) = false := by simp; omega
    have hSmRem : s.fileB.smRef - 1 > 0 := by omega
    have hFileBSet : (s.setSlot slot (some { e with inList := false })).fileB = s.fileB := by
      cases slot <;> rfl
    simp only [SystemState.getFile, SystemState.setFile, hFileBSet, hSmNe0, Bool.false_eq_true, ↓reduceIte, hSmRem]
    have hMk (flt : Bool) (infl : Bool) (hfl : flt = false) :
        WellFormed (({ s with triggerRef := s.triggerRef - 1, fileB := { s.fileB with smRef := s.fileB.smRef - 1 } }).setSlot slot (some { e with hasFilter := flt, inList := false, inFlight := infl, queuedKthread := true })) := by
      cases slot with
      | s0 =>
        simp only [SystemState.getSlot] at hSl; simp only [SystemState.setSlot]
        exact
          ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
           by unfold countActiveTriggers; simp [hSl, hIn]; have := h.triggerRefExact; unfold countActiveTriggers at this; simp [hSl, hIn] at this; omega,
           by unfold countActiveTriggersFor; simp [hSl, hi]; have := h.smRefAExact; unfold countActiveTriggersFor at this; simp [hSl, hi] at this; exact this,
           by unfold countActiveTriggersFor; simp [hSl, hIn, hi]; have := h.smRefBExact; unfold countActiveTriggersFor at this; simp [hSl, hIn, hi] at this; omega,
           h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
           by simp [hRemPos, hTfEq], h.triggerOwnerA, h.triggerOwnerB,
           by (try dsimp only); simp [hCall1, hRemPos],
           fun h0 => by dsimp only at h0; omega, fun h0 => by dsimp only at h0; omega,
           h.inactiveClean, h.hwSyncWhenIdle, fun hdel => by have := h.deletedClean hdel; omega,
           by simp [slotWF, hfl], slotWF_transfer rfl h.slot1WF⟩
      | s1 =>
        simp only [SystemState.getSlot] at hSl; simp only [SystemState.setSlot]
        exact
          ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
           by unfold countActiveTriggers; simp [hSl, hIn]; have := h.triggerRefExact; unfold countActiveTriggers at this; simp [hSl, hIn] at this; omega,
           by unfold countActiveTriggersFor; simp [hSl, hi]; have := h.smRefAExact; unfold countActiveTriggersFor at this; simp [hSl, hi] at this; exact this,
           by unfold countActiveTriggersFor; simp [hSl, hIn, hi]; have := h.smRefBExact; unfold countActiveTriggersFor at this; simp [hSl, hIn, hi] at this; omega,
           h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
           by simp [hRemPos, hTfEq], h.triggerOwnerA, h.triggerOwnerB,
           by (try dsimp only); simp [hCall1, hRemPos],
           fun h0 => by dsimp only at h0; omega, fun h0 => by dsimp only at h0; omega,
           h.inactiveClean, h.hwSyncWhenIdle, fun hdel => by have := h.deletedClean hdel; omega,
           slotWF_transfer rfl h.slot0WF, by simp [slotWF, hfl]⟩
    by_cases hFlt : e.hasFilter = true
    · simp only [hFlt, ↓reduceIte]
      have hBase := syncRCU_preserves_wf (hMk false false rfl)
      cases slot <;> simpa [SystemState.setSlot, SystemState.getSlot, syncRCU, drainSlotRCU_some, hi, hSmNe0', hSmRem] using hBase
    · have hFltF : e.hasFilter = false := Bool.eq_false_iff.mpr hFlt
      simp only [hFltF, Bool.false_eq_true, ↓reduceIte]
      have hBase := hMk e.hasFilter e.inFlight hFltF
      cases slot <;> simpa [SystemState.setSlot, hFltF, hi, hSmNe0', hSmRem] using hBase

/-- Helper for `detachWprobeTrigger` when `triggerRef = 1` (last trigger, owned by instA). -/
private theorem detachWprobeTrigger_last_instA {s : SystemState} (h : WellFormed s)
    (slot : SlotId) (e : TriggerEntry)
    (hSl : s.getSlot slot = some e) (hIn : e.inList = true)
    (hi : e.inst = .instA) (hTref1 : s.triggerRef = 1) :
    WellFormed (wprobeTriggerFree .v22OptionA (s.setSlot slot (some { e with inList := false })) slot) := by
  have hSlotWF : slotWF s (some e) := by
    cases slot with
    | s0 => simp [SystemState.getSlot] at hSl; rw [← hSl]; exact h.slot0WF
    | s1 => simp [SystemState.getSlot] at hSl; rw [← hSl]; exact h.slot1WF
  have ⟨hTfEq, _⟩ := hSlotWF.1 hIn
  rw [hi] at hTfEq
  have hCall1 : s.callRef = 1 := by simp [h.callRefExact, hTref1]
  have ⟨hTpA, hTpB⟩ := h.triggerOwnerA hTfEq
  have hEnA : s.fileA.enabled = true := by rw [h.enabledMatchA]; exact hTpA
  have hEnB : s.fileB.enabled = false := by rw [h.enabledMatchB]; exact hTpB
  have hBpT : s.bpActive = true := by rw [h.bpMatchTp]; simp [SystemState.tpEnabled, hTpA]
  have hExtB0 : s.fileB.extSmRef = 0 := by
    cases Nat.eq_zero_or_pos s.fileB.extSmRef with
    | inl h0 => exact h0
    | inr hp => have := h.extSmRefEnabledB hp; rw [hTpB] at this; contradiction
  have hCnt1 : countActiveTriggers s = 1 := by rw [← h.triggerRefExact]; exact hTref1
  have hCntB0 := countActiveTriggersFor_zero_of_other_owner h .instA hTfEq
  simp [otherInst] at hCntB0
  have hCntA1 : countActiveTriggersFor s .instA = 1 := by have := countActiveTriggers_eq_sum s; omega
  have hSmA : s.fileA.smRef = 1 + s.fileA.extSmRef := by rw [h.smRefAExact, hCntA1]
  have hSmB0 : s.fileB.smRef = 0 := by rw [h.smRefBExact, hCntB0, hExtB0]
  have hSmANe0 : (s.fileA.smRef == 0) = false := by simp [hSmA]
  unfold wprobeTriggerFree
  have hGetSet : (s.setSlot slot (some { e with inList := false })).getSlot slot = some { e with inList := false } := by
    cases slot <;> rfl
  rw [hGetSet]; dsimp only
  cases slot with
  | s0 =>
    simp only [SystemState.getSlot] at hSl
    have hOtherNotIn1 : ∀ e1, s.slot1 = some e1 → e1.inList = false := by
      intro e1 he1; unfold countActiveTriggers at hCnt1; simp [he1, hSl, hIn] at hCnt1
      cases hl1 : e1.inList with | false => rfl | true => simp [hl1] at hCnt1
    have hOtherDrained : drainSlotRCU s.slot1 = match s.slot1 with | some e1 => some { e1 with inFlight := false } | none => none := by
      cases h1 : s.slot1 with | none => rfl | some e1 => simp [drainSlotRCU, hOtherNotIn1 e1 h1]
    simp only [SystemState.setSlot, hTref1, Nat.sub_self, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte,
      syncRCU, drainSlotRCU_some, Bool.not_false, SystemState.getSlot, Option.getD_some, hi,
      SystemState.getFile, SystemState.setFile, ftraceEventEnableDisable, hSmANe0, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      hCall1, hOtherDrained]
    have hSlot1WF' : ∀ (st : SystemState),
        st.slot1 = (match s.slot1 with | some e1 => some { e1 with inFlight := false } | none => none) →
        slotWF st st.slot1 := by
      intro st hs1; rw [hs1]; unfold slotWF
      have hs := h.slot1WF; unfold slotWF at hs
      cases h1 : s.slot1 with
      | none => trivial
      | some e1 =>
        simp [h1] at hs ⊢
        exact ⟨fun hl => by rw [hOtherNotIn1 e1 h1] at hl; contradiction, hs.2.1⟩
    have hCntZero : ∀ (st : SystemState), st.slot0 = none →
        st.slot1 = (match s.slot1 with | some e1 => some { e1 with inFlight := false } | none => none) →
        countActiveTriggers st = 0 ∧ countActiveTriggersFor st .instA = 0 ∧
        countActiveTriggersFor st .instB = 0 ∧ anyInFlight st = false := by
      intro st hs0 hs1
      exact ⟨by unfold countActiveTriggers; rw [hs0, hs1]; cases h1 : s.slot1 with | none => rfl | some e1 => simp [hOtherNotIn1 e1 h1],
             by unfold countActiveTriggersFor; rw [hs0, hs1]; cases h1 : s.slot1 with | none => rfl | some e1 => simp [hOtherNotIn1 e1 h1],
             by unfold countActiveTriggersFor; rw [hs0, hs1]; cases h1 : s.slot1 with | none => rfl | some e1 => simp [hOtherNotIn1 e1 h1],
             by unfold anyInFlight; rw [hs0, hs1]; cases h1 : s.slot1 <;> simp⟩
    by_cases hExtAPos : s.fileA.extSmRef > 0
    · have hSmRem : s.fileA.smRef - 1 > 0 := by omega
      simp only [hSmRem, ↓reduceIte, hBpT, Bool.or_false]
      exact
        ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
         by unfold countActiveTriggers; cases h1 : s.slot1 with | none => rfl | some e1 => simp [hOtherNotIn1 e1 h1],
         by unfold countActiveTriggersFor; cases h1 : s.slot1 with | none => simp [hSmA] | some e1 => simp [hOtherNotIn1 e1 h1, hSmA],
         by unfold countActiveTriggersFor; cases h1 : s.slot1 with | none => simp [hSmB0, hExtB0] | some e1 => simp [hOtherNotIn1 e1 h1, hSmB0, hExtB0],
         by simp [hEnA, hTpA], by simp [hEnB, hTpB], by simp [SystemState.tpEnabled, hTpA],
         fun _ => hTpA, fun hpos => by (try dsimp only at hpos); omega,
         by simp, fun htf => by simp at htf, fun htf => by simp at htf, by simp,
         fun _ => ⟨rfl, rfl, rfl, rfl⟩,
         fun _ => by unfold anyInFlight; cases s.slot1 <;> simp,
         fun hbp => by simp at hbp,
         fun _ _ => ⟨rfl, rfl⟩, fun hdel => by have := h.deletedClean hdel; omega,
         trivial, hSlot1WF' _ rfl⟩
    · have hExtA0 : s.fileA.extSmRef = 0 := Nat.eq_zero_of_not_pos hExtAPos
      have hSmRemF : ¬ (s.fileA.smRef - 1 > 0) := by omega
      simp only [hSmRemF, ↓reduceIte, hEnA, Bool.and_true, disableTraceWprobe,
        SystemState.getTp, hTpA, Bool.not_true, Bool.false_eq_true, SystemState.setTp,
        SystemState.tpEnabled, hTpB, Bool.or_self, Bool.not_false, unregisterTraceWprobe, hBpT]
      have hInfB : anyInFlight { s with triggerRef := 0, triggerFile := none, tpInstA := false, fileA := { s.fileA with enabled := false, softDisabled := true, smRef := 0 }, slot0 := some { e with hasFilter := false, inList := false, inFlight := false }, slot1 := match s.slot1 with | some e1 => some { e1 with inFlight := false } | none => none } = false := by
        unfold anyInFlight; cases s.slot1 <;> simp
      simp only [hInfB, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact
        ⟨by simp [anyInFlight_def, h.noUaf]; cases s.slot1 <;> simp, h.noFilterLeak, h.noSpuriousHit,
         by unfold countActiveTriggers; cases h1 : s.slot1 with | none => rfl | some e1 => simp [hOtherNotIn1 e1 h1],
         by unfold countActiveTriggersFor; cases h1 : s.slot1 with | none => simp [hExtA0] | some e1 => simp [hOtherNotIn1 e1 h1, hExtA0],
         by unfold countActiveTriggersFor; cases h1 : s.slot1 with | none => simp [hSmB0, hExtB0] | some e1 => simp [hOtherNotIn1 e1 h1, hSmB0, hExtB0],
         rfl, by simp [hEnB, hTpB], by simp [SystemState.tpEnabled, hTpB],
         fun hpos => by (try dsimp only at hpos); omega, fun hpos => by (try dsimp only at hpos); omega,
         by simp, fun htf => by simp at htf, fun htf => by simp at htf, by simp,
         fun _ => ⟨rfl, rfl, rfl, rfl⟩,
         fun _ => by unfold anyInFlight; cases s.slot1 <;> simp,
         fun _ => ⟨rfl, rfl, rfl, rfl⟩,
         fun hbp => by simp at hbp, fun hdel => by have := h.deletedClean hdel; omega,
         trivial, hSlot1WF' _ rfl⟩
  | s1 =>
    simp only [SystemState.getSlot] at hSl
    have hOtherNotIn0 : ∀ e0, s.slot0 = some e0 → e0.inList = false := by
      intro e0 he0; unfold countActiveTriggers at hCnt1; simp [he0, hSl, hIn] at hCnt1
      cases hl0 : e0.inList with | false => rfl | true => simp [hl0] at hCnt1
    have hOtherDrained : drainSlotRCU s.slot0 = match s.slot0 with | some e0 => some { e0 with inFlight := false } | none => none := by
      cases h0 : s.slot0 with | none => rfl | some e0 => simp [drainSlotRCU, hOtherNotIn0 e0 h0]
    simp only [SystemState.setSlot, hTref1, Nat.sub_self, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte,
      syncRCU, drainSlotRCU_some, Bool.not_false, SystemState.getSlot, Option.getD_some, hi,
      SystemState.getFile, SystemState.setFile, ftraceEventEnableDisable, hSmANe0, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      hCall1, hOtherDrained]
    have hSlot0WF' : ∀ (st : SystemState),
        st.slot0 = (match s.slot0 with | some e0 => some { e0 with inFlight := false } | none => none) →
        slotWF st st.slot0 := by
      intro st hs0; rw [hs0]; unfold slotWF
      have hs := h.slot0WF; unfold slotWF at hs
      cases h0 : s.slot0 with
      | none => trivial
      | some e0 =>
        simp [h0] at hs ⊢
        exact ⟨fun hl => by rw [hOtherNotIn0 e0 h0] at hl; contradiction, hs.2.1⟩
    have hCntZero : ∀ (st : SystemState), st.slot1 = none →
        st.slot0 = (match s.slot0 with | some e0 => some { e0 with inFlight := false } | none => none) →
        countActiveTriggers st = 0 ∧ countActiveTriggersFor st .instA = 0 ∧
        countActiveTriggersFor st .instB = 0 ∧ anyInFlight st = false := by
      intro st hs1 hs0
      exact ⟨by unfold countActiveTriggers; rw [hs0, hs1]; cases h0 : s.slot0 with | none => rfl | some e0 => simp [hOtherNotIn0 e0 h0],
             by unfold countActiveTriggersFor; rw [hs0, hs1]; cases h0 : s.slot0 with | none => rfl | some e0 => simp [hOtherNotIn0 e0 h0],
             by unfold countActiveTriggersFor; rw [hs0, hs1]; cases h0 : s.slot0 with | none => rfl | some e0 => simp [hOtherNotIn0 e0 h0],
             by unfold anyInFlight; rw [hs0, hs1]; cases h0 : s.slot0 <;> simp⟩
    by_cases hExtAPos : s.fileA.extSmRef > 0
    · have hSmRem : s.fileA.smRef - 1 > 0 := by omega
      simp only [hSmRem, ↓reduceIte, hBpT, Bool.or_false]
      exact
        ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
         by unfold countActiveTriggers; cases h0 : s.slot0 with | none => rfl | some e0 => simp [hOtherNotIn0 e0 h0],
         by unfold countActiveTriggersFor; cases h0 : s.slot0 with | none => simp [hSmA] | some e0 => simp [hOtherNotIn0 e0 h0, hSmA],
         by unfold countActiveTriggersFor; cases h0 : s.slot0 with | none => simp [hSmB0, hExtB0] | some e0 => simp [hOtherNotIn0 e0 h0, hSmB0, hExtB0],
         by simp [hEnA, hTpA], by simp [hEnB, hTpB], by simp [SystemState.tpEnabled, hTpA],
         fun _ => hTpA, fun hpos => by (try dsimp only at hpos); omega,
         by simp, fun htf => by simp at htf, fun htf => by simp at htf, by simp,
         fun _ => ⟨rfl, rfl, rfl, rfl⟩,
         fun _ => by unfold anyInFlight; cases s.slot0 <;> simp,
         fun hbp => by simp at hbp,
         fun _ _ => ⟨rfl, rfl⟩, fun hdel => by have := h.deletedClean hdel; omega,
         hSlot0WF' _ rfl, trivial⟩
    · have hExtA0 : s.fileA.extSmRef = 0 := Nat.eq_zero_of_not_pos hExtAPos
      have hSmRemF : ¬ (s.fileA.smRef - 1 > 0) := by omega
      simp only [hSmRemF, ↓reduceIte, hEnA, Bool.and_true, disableTraceWprobe,
        SystemState.getTp, hTpA, Bool.not_true, Bool.false_eq_true, SystemState.setTp,
        SystemState.tpEnabled, hTpB, Bool.or_self, Bool.not_false, unregisterTraceWprobe, hBpT]
      have hInfB : anyInFlight { s with triggerRef := 0, triggerFile := none, tpInstA := false, fileA := { s.fileA with enabled := false, softDisabled := true, smRef := 0 }, slot0 := match s.slot0 with | some e0 => some { e0 with inFlight := false } | none => none, slot1 := some { e with hasFilter := false, inList := false, inFlight := false } } = false := by
        unfold anyInFlight; cases s.slot0 <;> simp
      simp only [hInfB, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact
        ⟨by simp [anyInFlight_def, h.noUaf]; cases s.slot0 <;> simp, h.noFilterLeak, h.noSpuriousHit,
         by unfold countActiveTriggers; cases h0 : s.slot0 with | none => rfl | some e0 => simp [hOtherNotIn0 e0 h0],
         by unfold countActiveTriggersFor; cases h0 : s.slot0 with | none => simp [hExtA0] | some e0 => simp [hOtherNotIn0 e0 h0, hExtA0],
         by unfold countActiveTriggersFor; cases h0 : s.slot0 with | none => simp [hSmB0, hExtB0] | some e0 => simp [hOtherNotIn0 e0 h0, hSmB0, hExtB0],
         rfl, by simp [hEnB, hTpB], by simp [SystemState.tpEnabled, hTpB],
         fun hpos => by (try dsimp only at hpos); omega, fun hpos => by (try dsimp only at hpos); omega,
         by simp, fun htf => by simp at htf, fun htf => by simp at htf, by simp,
         fun _ => ⟨rfl, rfl, rfl, rfl⟩,
         fun _ => by unfold anyInFlight; cases s.slot0 <;> simp,
         fun _ => ⟨rfl, rfl, rfl, rfl⟩,
         fun hbp => by simp at hbp, fun hdel => by have := h.deletedClean hdel; omega,
         hSlot0WF' _ rfl, trivial⟩

/-- Helper for `detachWprobeTrigger` when `triggerRef = 1` (last trigger, owned by instB). -/
private theorem detachWprobeTrigger_last_instB {s : SystemState} (h : WellFormed s)
    (slot : SlotId) (e : TriggerEntry)
    (hSl : s.getSlot slot = some e) (hIn : e.inList = true)
    (hi : e.inst = .instB) (hTref1 : s.triggerRef = 1) :
    WellFormed (wprobeTriggerFree .v22OptionA (s.setSlot slot (some { e with inList := false })) slot) := by
  have hSlotWF : slotWF s (some e) := by
    cases slot with
    | s0 => simp [SystemState.getSlot] at hSl; rw [← hSl]; exact h.slot0WF
    | s1 => simp [SystemState.getSlot] at hSl; rw [← hSl]; exact h.slot1WF
  have ⟨hTfEq, _⟩ := hSlotWF.1 hIn
  rw [hi] at hTfEq
  have hCall1 : s.callRef = 1 := by simp [h.callRefExact, hTref1]
  have ⟨hTpB, hTpA⟩ := h.triggerOwnerB hTfEq
  have hEnB : s.fileB.enabled = true := by rw [h.enabledMatchB]; exact hTpB
  have hEnA : s.fileA.enabled = false := by rw [h.enabledMatchA]; exact hTpA
  have hBpT : s.bpActive = true := by rw [h.bpMatchTp]; simp [SystemState.tpEnabled, hTpB]
  have hExtA0 : s.fileA.extSmRef = 0 := by
    cases Nat.eq_zero_or_pos s.fileA.extSmRef with
    | inl h0 => exact h0
    | inr hp => have := h.extSmRefEnabledA hp; rw [hTpA] at this; contradiction
  have hCnt1 : countActiveTriggers s = 1 := by rw [← h.triggerRefExact]; exact hTref1
  have hCntA0 := countActiveTriggersFor_zero_of_other_owner h .instB hTfEq
  simp [otherInst] at hCntA0
  have hCntB1 : countActiveTriggersFor s .instB = 1 := by have := countActiveTriggers_eq_sum s; omega
  have hSmB : s.fileB.smRef = 1 + s.fileB.extSmRef := by rw [h.smRefBExact, hCntB1]
  have hSmA0 : s.fileA.smRef = 0 := by rw [h.smRefAExact, hCntA0, hExtA0]
  have hSmBNe0 : (s.fileB.smRef == 0) = false := by simp [hSmB]
  unfold wprobeTriggerFree
  have hGetSet : (s.setSlot slot (some { e with inList := false })).getSlot slot = some { e with inList := false } := by
    cases slot <;> rfl
  rw [hGetSet]; dsimp only
  cases slot with
  | s0 =>
    simp only [SystemState.getSlot] at hSl
    have hOtherNotIn1 : ∀ e1, s.slot1 = some e1 → e1.inList = false := by
      intro e1 he1; unfold countActiveTriggers at hCnt1; simp [he1, hSl, hIn] at hCnt1
      cases hl1 : e1.inList with | false => rfl | true => simp [hl1] at hCnt1
    have hOtherDrained : drainSlotRCU s.slot1 = match s.slot1 with | some e1 => some { e1 with inFlight := false } | none => none := by
      cases h1 : s.slot1 with | none => rfl | some e1 => simp [drainSlotRCU, hOtherNotIn1 e1 h1]
    simp only [SystemState.setSlot, hTref1, Nat.sub_self, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte,
      syncRCU, drainSlotRCU_some, Bool.not_false, SystemState.getSlot, Option.getD_some, hi,
      SystemState.getFile, SystemState.setFile, ftraceEventEnableDisable, hSmBNe0, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      hCall1, hOtherDrained]
    have hSlot1WF' : ∀ (st : SystemState),
        st.slot1 = (match s.slot1 with | some e1 => some { e1 with inFlight := false } | none => none) →
        slotWF st st.slot1 := by
      intro st hs1; rw [hs1]; unfold slotWF
      have hs := h.slot1WF; unfold slotWF at hs
      cases h1 : s.slot1 with
      | none => trivial
      | some e1 =>
        simp [h1] at hs ⊢
        exact ⟨fun hl => by rw [hOtherNotIn1 e1 h1] at hl; contradiction, hs.2.1⟩
    have hCntZero : ∀ (st : SystemState), st.slot0 = none →
        st.slot1 = (match s.slot1 with | some e1 => some { e1 with inFlight := false } | none => none) →
        countActiveTriggers st = 0 ∧ countActiveTriggersFor st .instA = 0 ∧
        countActiveTriggersFor st .instB = 0 ∧ anyInFlight st = false := by
      intro st hs0 hs1
      exact ⟨by unfold countActiveTriggers; rw [hs0, hs1]; cases h1 : s.slot1 with | none => rfl | some e1 => simp [hOtherNotIn1 e1 h1],
             by unfold countActiveTriggersFor; rw [hs0, hs1]; cases h1 : s.slot1 with | none => rfl | some e1 => simp [hOtherNotIn1 e1 h1],
             by unfold countActiveTriggersFor; rw [hs0, hs1]; cases h1 : s.slot1 with | none => rfl | some e1 => simp [hOtherNotIn1 e1 h1],
             by unfold anyInFlight; rw [hs0, hs1]; cases h1 : s.slot1 <;> simp⟩
    by_cases hExtBPos : s.fileB.extSmRef > 0
    · have hSmRem : s.fileB.smRef - 1 > 0 := by omega
      simp only [hSmRem, ↓reduceIte, hBpT, Bool.or_false]
      exact
        ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
         by unfold countActiveTriggers; cases h1 : s.slot1 with | none => rfl | some e1 => simp [hOtherNotIn1 e1 h1],
         by unfold countActiveTriggersFor; cases h1 : s.slot1 with | none => simp [hSmA0, hExtA0] | some e1 => simp [hOtherNotIn1 e1 h1, hSmA0, hExtA0],
         by unfold countActiveTriggersFor; cases h1 : s.slot1 with | none => simp [hSmB] | some e1 => simp [hOtherNotIn1 e1 h1, hSmB],
         by simp [hEnA, hTpA], by simp [hEnB, hTpB], by simp [SystemState.tpEnabled, hTpB],
         fun hpos => by (try dsimp only at hpos); omega, fun _ => hTpB,
         by simp, fun htf => by simp at htf, fun htf => by simp at htf, by simp,
         fun _ => ⟨rfl, rfl, rfl, rfl⟩,
         fun _ => by unfold anyInFlight; cases s.slot1 <;> simp,
         fun hbp => by simp at hbp,
         fun _ _ => ⟨rfl, rfl⟩, fun hdel => by have := h.deletedClean hdel; omega,
         trivial, hSlot1WF' _ rfl⟩
    · have hExtB0 : s.fileB.extSmRef = 0 := Nat.eq_zero_of_not_pos hExtBPos
      have hSmRemF : ¬ (s.fileB.smRef - 1 > 0) := by omega
      simp only [hSmRemF, ↓reduceIte, hEnB, Bool.and_true, disableTraceWprobe,
        SystemState.getTp, hTpB, Bool.not_true, Bool.false_eq_true, SystemState.setTp,
        SystemState.tpEnabled, hTpA, Bool.or_self, Bool.not_false, unregisterTraceWprobe, hBpT]
      have hInfB : anyInFlight { s with triggerRef := 0, triggerFile := none, tpInstB := false, fileB := { s.fileB with enabled := false, softDisabled := true, smRef := 0 }, slot0 := some { e with hasFilter := false, inList := false, inFlight := false }, slot1 := match s.slot1 with | some e1 => some { e1 with inFlight := false } | none => none } = false := by
        unfold anyInFlight; cases s.slot1 <;> simp
      simp only [hInfB, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact
        ⟨by simp [anyInFlight_def, h.noUaf]; cases s.slot1 <;> simp, h.noFilterLeak, h.noSpuriousHit,
         by unfold countActiveTriggers; cases h1 : s.slot1 with | none => rfl | some e1 => simp [hOtherNotIn1 e1 h1],
         by unfold countActiveTriggersFor; cases h1 : s.slot1 with | none => simp [hSmA0, hExtA0] | some e1 => simp [hOtherNotIn1 e1 h1, hSmA0, hExtA0],
         by unfold countActiveTriggersFor; cases h1 : s.slot1 with | none => simp [hExtB0] | some e1 => simp [hOtherNotIn1 e1 h1, hExtB0],
         by simp [hEnA, hTpA], rfl, by simp [SystemState.tpEnabled, hTpA],
         fun hpos => by (try dsimp only at hpos); omega, fun hpos => by (try dsimp only at hpos); omega,
         by simp, fun htf => by simp at htf, fun htf => by simp at htf, by simp,
         fun _ => ⟨rfl, rfl, rfl, rfl⟩,
         fun _ => by unfold anyInFlight; cases s.slot1 <;> simp,
         fun _ => ⟨rfl, rfl, rfl, rfl⟩,
         fun hbp => by simp at hbp, fun hdel => by have := h.deletedClean hdel; omega,
         trivial, hSlot1WF' _ rfl⟩
  | s1 =>
    simp only [SystemState.getSlot] at hSl
    have hOtherNotIn0 : ∀ e0, s.slot0 = some e0 → e0.inList = false := by
      intro e0 he0; unfold countActiveTriggers at hCnt1; simp [he0, hSl, hIn] at hCnt1
      cases hl0 : e0.inList with | false => rfl | true => simp [hl0] at hCnt1
    have hOtherDrained : drainSlotRCU s.slot0 = match s.slot0 with | some e0 => some { e0 with inFlight := false } | none => none := by
      cases h0 : s.slot0 with | none => rfl | some e0 => simp [drainSlotRCU, hOtherNotIn0 e0 h0]
    simp only [SystemState.setSlot, hTref1, Nat.sub_self, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte,
      syncRCU, drainSlotRCU_some, Bool.not_false, SystemState.getSlot, Option.getD_some, hi,
      SystemState.getFile, SystemState.setFile, ftraceEventEnableDisable, hSmBNe0, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      hCall1, hOtherDrained]
    have hSlot0WF' : ∀ (st : SystemState),
        st.slot0 = (match s.slot0 with | some e0 => some { e0 with inFlight := false } | none => none) →
        slotWF st st.slot0 := by
      intro st hs0; rw [hs0]; unfold slotWF
      have hs := h.slot0WF; unfold slotWF at hs
      cases h0 : s.slot0 with
      | none => trivial
      | some e0 =>
        simp [h0] at hs ⊢
        exact ⟨fun hl => by rw [hOtherNotIn0 e0 h0] at hl; contradiction, hs.2.1⟩
    have hCntZero : ∀ (st : SystemState), st.slot1 = none →
        st.slot0 = (match s.slot0 with | some e0 => some { e0 with inFlight := false } | none => none) →
        countActiveTriggers st = 0 ∧ countActiveTriggersFor st .instA = 0 ∧
        countActiveTriggersFor st .instB = 0 ∧ anyInFlight st = false := by
      intro st hs1 hs0
      exact ⟨by unfold countActiveTriggers; rw [hs0, hs1]; cases h0 : s.slot0 with | none => rfl | some e0 => simp [hOtherNotIn0 e0 h0],
             by unfold countActiveTriggersFor; rw [hs0, hs1]; cases h0 : s.slot0 with | none => rfl | some e0 => simp [hOtherNotIn0 e0 h0],
             by unfold countActiveTriggersFor; rw [hs0, hs1]; cases h0 : s.slot0 with | none => rfl | some e0 => simp [hOtherNotIn0 e0 h0],
             by unfold anyInFlight; rw [hs0, hs1]; cases h0 : s.slot0 <;> simp⟩
    by_cases hExtBPos : s.fileB.extSmRef > 0
    · have hSmRem : s.fileB.smRef - 1 > 0 := by omega
      simp only [hSmRem, ↓reduceIte, hBpT, Bool.or_false]
      exact
        ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
         by unfold countActiveTriggers; cases h0 : s.slot0 with | none => rfl | some e0 => simp [hOtherNotIn0 e0 h0],
         by unfold countActiveTriggersFor; cases h0 : s.slot0 with | none => simp [hSmA0, hExtA0] | some e0 => simp [hOtherNotIn0 e0 h0, hSmA0, hExtA0],
         by unfold countActiveTriggersFor; cases h0 : s.slot0 with | none => simp [hSmB] | some e0 => simp [hOtherNotIn0 e0 h0, hSmB],
         by simp [hEnA, hTpA], by simp [hEnB, hTpB], by simp [SystemState.tpEnabled, hTpB],
         fun hpos => by (try dsimp only at hpos); omega, fun _ => hTpB,
         by simp, fun htf => by simp at htf, fun htf => by simp at htf, by simp,
         fun _ => ⟨rfl, rfl, rfl, rfl⟩,
         fun _ => by unfold anyInFlight; cases s.slot0 <;> simp,
         fun hbp => by simp at hbp,
         fun _ _ => ⟨rfl, rfl⟩, fun hdel => by have := h.deletedClean hdel; omega,
         hSlot0WF' _ rfl, trivial⟩
    · have hExtB0 : s.fileB.extSmRef = 0 := Nat.eq_zero_of_not_pos hExtBPos
      have hSmRemF : ¬ (s.fileB.smRef - 1 > 0) := by omega
      simp only [hSmRemF, ↓reduceIte, hEnB, Bool.and_true, disableTraceWprobe,
        SystemState.getTp, hTpB, Bool.not_true, Bool.false_eq_true, SystemState.setTp,
        SystemState.tpEnabled, hTpA, Bool.or_self, Bool.not_false, unregisterTraceWprobe, hBpT]
      have hInfB : anyInFlight { s with triggerRef := 0, triggerFile := none, tpInstB := false, fileB := { s.fileB with enabled := false, softDisabled := true, smRef := 0 }, slot0 := match s.slot0 with | some e0 => some { e0 with inFlight := false } | none => none, slot1 := some { e with hasFilter := false, inList := false, inFlight := false } } = false := by
        unfold anyInFlight; cases s.slot0 <;> simp
      simp only [hInfB, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact
        ⟨by simp [anyInFlight_def, h.noUaf]; cases s.slot0 <;> simp, h.noFilterLeak, h.noSpuriousHit,
         by unfold countActiveTriggers; cases h0 : s.slot0 with | none => rfl | some e0 => simp [hOtherNotIn0 e0 h0],
         by unfold countActiveTriggersFor; cases h0 : s.slot0 with | none => simp [hSmA0, hExtA0] | some e0 => simp [hOtherNotIn0 e0 h0, hSmA0, hExtA0],
         by unfold countActiveTriggersFor; cases h0 : s.slot0 with | none => simp [hExtB0] | some e0 => simp [hOtherNotIn0 e0 h0, hExtB0],
         by simp [hEnA, hTpA], rfl, by simp [SystemState.tpEnabled, hTpA],
         fun hpos => by (try dsimp only at hpos); omega, fun hpos => by (try dsimp only at hpos); omega,
         by simp, fun htf => by simp at htf, fun htf => by simp at htf, by simp,
         fun _ => ⟨rfl, rfl, rfl, rfl⟩,
         fun _ => by unfold anyInFlight; cases s.slot0 <;> simp,
         fun _ => ⟨rfl, rfl, rfl, rfl⟩,
         fun hbp => by simp at hbp, fun hdel => by have := h.deletedClean hdel; omega,
         hSlot0WF' _ rfl, trivial⟩

private theorem detachWprobeTrigger_preserves_wf {s : SystemState} (h : WellFormed s) (slot : SlotId) :
    WellFormed (detachWprobeTrigger .v22OptionA s slot) := by
  unfold detachWprobeTrigger
  cases hSl : s.getSlot slot with
  | none => exact h
  | some e =>
    by_cases hIn : e.inList = true
    · simp only [hIn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hSlotWF : slotWF s (some e) := by
        cases slot with
        | s0 => simp [SystemState.getSlot] at hSl; rw [← hSl]; exact h.slot0WF
        | s1 => simp [SystemState.getSlot] at hSl; rw [← hSl]; exact h.slot1WF
      have ⟨hTfEq, _⟩ := hSlotWF.1 hIn
      have hTrefPos : s.triggerRef > 0 := h.triggerFileSome.mpr (by simp [hTfEq])
      by_cases hRemPos : s.triggerRef - 1 > 0
      · exact detachWprobeTrigger_nonLast h slot e hSl hIn hRemPos
      · have hTref1 : s.triggerRef = 1 := by omega
        by_cases hi : e.inst = .instA
        · exact detachWprobeTrigger_last_instA h slot e hSl hIn hi hTref1
        · have hiB : e.inst = .instB := by cases h1 : e.inst <;> simp [h1] at hi ⊢
          exact detachWprobeTrigger_last_instB h slot e hSl hIn hiB hTref1
    · have hInF : e.inList = false := Bool.eq_false_iff.mpr hIn
      simp [hInF]; exact h

private theorem clearEventTriggers_preserves_wf {s : SystemState} (h : WellFormed s) (inst : InstId) :
    WellFormed (clearEventTriggers .v22OptionA s inst) := by
  unfold clearEventTriggers
  have h1 : WellFormed (match s.slot0 with
      | some e => if e.inList && e.inst == inst then detachWprobeTrigger .v22OptionA s .s0 else s
      | none => s) := by
    cases s.slot0 with
    | none => exact h
    | some e =>
      by_cases hc : (e.inList && e.inst == inst) = true
      · simp [hc]; exact detachWprobeTrigger_preserves_wf h .s0
      · simp [hc]; exact h
  let s1 := match s.slot0 with
      | some e => if e.inList && e.inst == inst then detachWprobeTrigger .v22OptionA s .s0 else s
      | none => s
  have h2 : WellFormed (match s1.slot1 with
      | some e => if e.inList && e.inst == inst then detachWprobeTrigger .v22OptionA s1 .s1 else s1
      | none => s1) := by
    cases s1.slot1 with
    | none => exact h1
    | some e =>
      by_cases hc : (e.inList && e.inst == inst) = true
      · simp [hc]; exact detachWprobeTrigger_preserves_wf h1 .s1
      · simp [hc]; exact h1
  let s2 := match s1.slot1 with
      | some e => if e.inList && e.inst == inst then detachWprobeTrigger .v22OptionA s1 .s1 else s1
      | none => s1
  have hStepComm : ∀ (x : SystemState) (ex : Nat) (tmx : Bool),
      (ftraceEventEnableDisable .v22OptionA
        (x.setFile inst { x.getFile inst with extSmRef := ex, triggerMode := tmx })
        inst false true).1 =
      let y := (ftraceEventEnableDisable .v22OptionA x inst false true).1
      y.setFile inst { y.getFile inst with extSmRef := ex, triggerMode := tmx } := by
    intro x ex tmx
    cases x with
    | mk origAddr addr bpActive cpu0Addr cpu1Addr workPending triggerRef triggerFile tpInstA tpInstB callRef fileA fileB slot0 slot1 deleted uafError filterLeak spuriousHit missed =>
      cases fileA; cases fileB; cases inst with
      | instA =>
        simp only [ftraceEventEnableDisable, SystemState.getFile, SystemState.setFile,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte, disableTraceWprobe,
          SystemState.getTp, SystemState.setTp, SystemState.tpEnabled, unregisterTraceWprobe]
        rename_i enA sdA smA _ _ _ _ _ _ _ _ _
        by_cases h0 : smA = 0
        · simp [h0]
        · by_cases h1 : smA - 1 > 0
          · simp [h0, h1]
          · cases sdA <;> cases enA <;> cases tpInstA <;> cases tpInstB <;> cases bpActive <;>
            simp [h0, h1, anyInFlight_def]
      | instB =>
        simp only [ftraceEventEnableDisable, SystemState.getFile, SystemState.setFile,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte, disableTraceWprobe,
          SystemState.getTp, SystemState.setTp, SystemState.tpEnabled, unregisterTraceWprobe]
        rename_i _ _ _ _ _ _ enB sdB smB _ _ _
        by_cases h0 : smB = 0
        · simp [h0]
        · by_cases h1 : smB - 1 > 0
          · simp [h0, h1]
          · cases sdB <;> cases enB <;> cases tpInstA <;> cases tpInstB <;> cases bpActive <;>
            simp [h0, h1, anyInFlight_def]
  have hComm : ∀ (m : Nat) (a : SystemState) (e1 e2 : Nat) (tm1 tm2 : Bool),
      let a1 := a.setFile inst { a.getFile inst with extSmRef := e1, triggerMode := tm1 }
      let a2 := a.setFile inst { a.getFile inst with extSmRef := e2, triggerMode := tm2 }
      let r1 := clearEventTriggers.releaseExt .v22OptionA inst m a1
      let r2 := clearEventTriggers.releaseExt .v22OptionA inst m a2
      r1.setFile inst { r1.getFile inst with extSmRef := 0, triggerMode := false } =
      r2.setFile inst { r2.getFile inst with extSmRef := 0, triggerMode := false } := by
    intro m
    induction m with
    | zero =>
      intro a e1 e2 tm1 tm2
      cases inst <;> simp [clearEventTriggers.releaseExt, SystemState.getFile, SystemState.setFile]
    | succ m' ihm =>
      intro a e1 e2 tm1 tm2
      simp only [clearEventTriggers.releaseExt]
      rw [hStepComm a e1 tm1, hStepComm a e2 tm2]
      exact ihm (ftraceEventEnableDisable .v22OptionA a inst false true).1 e1 e2 tm1 tm2
  suffices hrel : ∀ (n : Nat) (st : SystemState),
      WellFormed st → (st.getFile inst).extSmRef = n →
      WellFormed (let st' := clearEventTriggers.releaseExt .v22OptionA inst n st
                  let f3 := st'.getFile inst
                  st'.setFile inst { f3 with extSmRef := 0, triggerMode := false }) by
    change WellFormed (if (s2.getFile inst).extSmRef > 0 then
        let st' := clearEventTriggers.releaseExt .v22OptionA inst (s2.getFile inst).extSmRef s2
        let f3 := st'.getFile inst
        st'.setFile inst { f3 with extSmRef := 0, triggerMode := false }
      else s2)
    by_cases hpos : (s2.getFile inst).extSmRef > 0
    · simp only [hpos, ↓reduceIte]; exact hrel (s2.getFile inst).extSmRef s2 h2 rfl
    · simp only [hpos, ↓reduceIte]; exact h2
  intro n
  induction n with
  | zero =>
    intro st hst hext0
    simp only [clearEventTriggers.releaseExt]
    cases inst with
    | instA =>
      simp only [SystemState.getFile, SystemState.setFile] at hext0 ⊢
      exact
        ⟨hst.noUaf, hst.noFilterLeak, hst.noSpuriousHit, hst.triggerRefExact,
         by simpa [countActiveTriggersFor_def, hext0] using hst.smRefAExact, hst.smRefBExact,
         hst.enabledMatchA, hst.enabledMatchB, hst.bpMatchTp,
         fun hpos => by simp at hpos, hst.extSmRefEnabledB,
         hst.triggerFileSome, hst.triggerOwnerA, hst.triggerOwnerB, hst.callRefExact,
         hst.addrRestoredWhenNoTrigger, hst.noInFlightWhenNoTrigger, hst.inactiveClean,
         hst.hwSyncWhenIdle, hst.deletedClean, slotWF_transfer rfl hst.slot0WF, slotWF_transfer rfl hst.slot1WF⟩
    | instB =>
      simp only [SystemState.getFile, SystemState.setFile] at hext0 ⊢
      exact
        ⟨hst.noUaf, hst.noFilterLeak, hst.noSpuriousHit, hst.triggerRefExact,
         hst.smRefAExact, by simpa [countActiveTriggersFor_def, hext0] using hst.smRefBExact,
         hst.enabledMatchA, hst.enabledMatchB, hst.bpMatchTp,
         hst.extSmRefEnabledA, fun hpos => by simp at hpos,
         hst.triggerFileSome, hst.triggerOwnerA, hst.triggerOwnerB, hst.callRefExact,
         hst.addrRestoredWhenNoTrigger, hst.noInFlightWhenNoTrigger, hst.inactiveClean,
         hst.hwSyncWhenIdle, hst.deletedClean, slotWF_transfer rfl hst.slot0WF, slotWF_transfer rfl hst.slot1WF⟩
  | succ n' ih =>
    intro st hst hext
    simp only [clearEventTriggers.releaseExt]
    have hd := detachOtherTrigger_preserves_wf hst inst false
    simp only [step, detachOtherTrigger] at hd
    have hne : ((st.getFile inst).extSmRef == 0) = false := by simp [hext]
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hd
    let st1 := (ftraceEventEnableDisable .v22OptionA st inst false true).1
    have hExt1 : (st1.getFile inst).extSmRef = n' + 1 := by
      have h1eq : st = st.setFile inst { st.getFile inst with extSmRef := n' + 1, triggerMode := (st.getFile inst).triggerMode } := by
        cases inst with
        | instA =>
          cases st; rename_i fA _ _ _ _ _ _ _ _; cases fA
          simp [SystemState.getFile, SystemState.setFile] at hext ⊢; exact hext
        | instB =>
          cases st; rename_i fB _ _ _ _ _ _ _; cases fB
          simp [SystemState.getFile, SystemState.setFile] at hext ⊢; exact hext
      have hsc := hStepComm st (n' + 1) (st.getFile inst).triggerMode
      rw [← h1eq] at hsc
      have := congrArg (fun x => (x.getFile inst).extSmRef) hsc
      cases inst <;> simpa [st1, SystemState.getFile, SystemState.setFile] using this
    let st1' := st1.setFile inst { st1.getFile inst with extSmRef := (st1.getFile inst).extSmRef - 1, triggerMode := if (st1.getFile inst).extSmRef - 1 == 0 then false else (st1.getFile inst).triggerMode }
    have hExt1' : (st1'.getFile inst).extSmRef = n' := by
      cases inst <;> (simp only [SystemState.getFile] at hExt1; simp [st1', SystemState.getFile, SystemState.setFile, hExt1])
    have hFinal := ih st1' hd hExt1'
    have h1idGen : ∀ (x : SystemState), x = x.setFile inst { x.getFile inst with extSmRef := (x.getFile inst).extSmRef, triggerMode := (x.getFile inst).triggerMode } := by
      intro x; cases x with | mk _ _ _ _ _ _ _ _ _ _ _ fA fB _ _ _ _ _ _ _ => cases fA; cases fB; cases inst <;> simp [SystemState.getFile, SystemState.setFile]
    have h1id := h1idGen st1
    have hSame := hComm n' st1 (st1.getFile inst).extSmRef ((st1.getFile inst).extSmRef - 1)
      (st1.getFile inst).triggerMode
      (if (st1.getFile inst).extSmRef - 1 == 0 then false else (st1.getFile inst).triggerMode)
    dsimp only at hSame
    rw [← h1id] at hSame
    rw [hSame]
    exact hFinal

private theorem enterTriggerRCU_preserves_wf {s : SystemState} (h : WellFormed s) (slot : SlotId) :
    WellFormed (enterTriggerRCU s slot) := by
  unfold enterTriggerRCU
  cases hSl : s.getSlot slot with
  | none => exact h
  | some e =>
    by_cases hIn : e.inList = true
    · simp only [hIn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hSlotWF : slotWF s (some e) := by
        cases slot with
        | s0 => simp [SystemState.getSlot] at hSl; rw [← hSl]; exact h.slot0WF
        | s1 => simp [SystemState.getSlot] at hSl; rw [← hSl]; exact h.slot1WF
      have ⟨hTfEq, _⟩ := hSlotWF.1 hIn
      have hTrefPos : s.triggerRef > 0 := h.triggerFileSome.mpr (by simp [hTfEq])
      cases slot with
      | s0 =>
        simp only [SystemState.getSlot] at hSl; simp only [SystemState.setSlot]
        exact
          ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
           by unfold countActiveTriggers; simp [hSl, hIn]; have := h.triggerRefExact; unfold countActiveTriggers at this; simp [hSl, hIn] at this; exact this,
           by unfold countActiveTriggersFor; simp [hSl, hIn]; have := h.smRefAExact; unfold countActiveTriggersFor at this; simp [hSl, hIn] at this; exact this,
           by unfold countActiveTriggersFor; simp [hSl, hIn]; have := h.smRefBExact; unfold countActiveTriggersFor at this; simp [hSl, hIn] at this; exact this,
           h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
           h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
           h.addrRestoredWhenNoTrigger, fun h0 => by dsimp only at h0; omega,
           h.inactiveClean, h.hwSyncWhenIdle, h.deletedClean,
           by simp [slotWF, hIn, hSlotWF.1 hIn, hSlotWF.2.1], slotWF_transfer rfl h.slot1WF⟩
      | s1 =>
        simp only [SystemState.getSlot] at hSl; simp only [SystemState.setSlot]
        exact
          ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
           by unfold countActiveTriggers; simp [hSl, hIn]; have := h.triggerRefExact; unfold countActiveTriggers at this; simp [hSl, hIn] at this; exact this,
           by unfold countActiveTriggersFor; simp [hSl, hIn]; have := h.smRefAExact; unfold countActiveTriggersFor at this; simp [hSl, hIn] at this; exact this,
           by unfold countActiveTriggersFor; simp [hSl, hIn]; have := h.smRefBExact; unfold countActiveTriggersFor at this; simp [hSl, hIn] at this; exact this,
           h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
           h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
           h.addrRestoredWhenNoTrigger, fun h0 => by dsimp only at h0; omega,
           h.inactiveClean, h.hwSyncWhenIdle, h.deletedClean,
           slotWF_transfer rfl h.slot0WF, by simp [slotWF, hIn, hSlotWF.1 hIn, hSlotWF.2.1]⟩
    · have hInF : e.inList = false := Bool.eq_false_iff.mpr hIn
      simp [hInF]; exact h

private theorem execTrigger_preserves_wf {s : SystemState} (h : WellFormed s)
    (slot : SlotId) (cpu : CpuId) (argAddr : Addr) (fMatch : Bool) :
    WellFormed (execTrigger s slot cpu argAddr fMatch) := by
  unfold execTrigger
  cases hSl : s.getSlot slot with
  | none => exact h
  | some e =>
    by_cases hInf : e.inFlight = true
    · simp only [hInf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hAnyInf : anyInFlight s = true := by
        cases slot with
        | s0 => simp [SystemState.getSlot] at hSl; unfold anyInFlight; simp [hSl, hInf]
        | s1 => simp [SystemState.getSlot] at hSl; unfold anyInFlight; simp [hSl, hInf]
      have hTrefPos : s.triggerRef > 0 := by
        cases Nat.eq_zero_or_pos s.triggerRef with
        | inl h0 => rw [h.noInFlightWhenNoTrigger h0] at hAnyInf; contradiction
        | inr hp => exact hp
      have hBpT : s.bpActive = true := by
        cases hbp : s.bpActive with
        | true => rfl
        | false => have := bpInactive_implies_triggerRef_zero h hbp; omega
      have hClearInFlightOnly : ∀ (m : Nat),
          WellFormed ({ s with missed := m }.setSlot slot (some { e with inFlight := false })) := by
        intro m
        cases slot with
        | s0 =>
          simp only [SystemState.getSlot] at hSl; simp only [SystemState.setSlot]
          exact
            ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
             by unfold countActiveTriggers; simp [hSl]; have := h.triggerRefExact; unfold countActiveTriggers at this; simp [hSl] at this; exact this,
             by unfold countActiveTriggersFor; simp [hSl]; have := h.smRefAExact; unfold countActiveTriggersFor at this; simp [hSl] at this; exact this,
             by unfold countActiveTriggersFor; simp [hSl]; have := h.smRefBExact; unfold countActiveTriggersFor at this; simp [hSl] at this; exact this,
             h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
             h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
             h.addrRestoredWhenNoTrigger, fun h0 => by dsimp only at h0; omega,
             h.inactiveClean, h.hwSyncWhenIdle, h.deletedClean,
             by have hs0 := h.slot0WF; simp [slotWF, hSl] at hs0 ⊢; exact ⟨hs0.1, hs0.2.1⟩,
             slotWF_transfer rfl h.slot1WF⟩
        | s1 =>
          simp only [SystemState.getSlot] at hSl; simp only [SystemState.setSlot]
          exact
            ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
             by unfold countActiveTriggers; simp [hSl]; have := h.triggerRefExact; unfold countActiveTriggers at this; simp [hSl] at this; exact this,
             by unfold countActiveTriggersFor; simp [hSl]; have := h.smRefAExact; unfold countActiveTriggersFor at this; simp [hSl] at this; exact this,
             by unfold countActiveTriggersFor; simp [hSl]; have := h.smRefBExact; unfold countActiveTriggersFor at this; simp [hSl] at this; exact this,
             h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
             h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
             h.addrRestoredWhenNoTrigger, fun h0 => by dsimp only at h0; omega,
             h.inactiveClean, h.hwSyncWhenIdle, h.deletedClean,
             slotWF_transfer rfl h.slot0WF,
             by have hs1 := h.slot1WF; simp [slotWF, hSl] at hs1 ⊢; exact ⟨hs1.1, hs1.2.1⟩⟩
      have hFire : ∀ (targetAddr : Addr) (newCount : Option Nat),
          let s1 := s.setCpuAddr cpu targetAddr
          let f := s1.getFile e.inst
          let s2 := s1.setFile e.inst { f with softDisabled := e.isClear }
          let s3 := { s2 with addr := targetAddr, workPending := true }
          WellFormed (s3.setSlot slot (some { e with count := newCount, inFlight := false })) := by
        intro targetAddr newCount
        cases slot <;> cases cpu <;> cases hi : e.inst
        all_goals
          simp only [SystemState.getSlot] at hSl
          simp only [SystemState.setCpuAddr, SystemState.getFile, SystemState.setFile, SystemState.setSlot]
          refine
            ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit,
             by unfold countActiveTriggers; simp [hSl]; have := h.triggerRefExact; unfold countActiveTriggers at this; simp [hSl] at this; exact this,
             by unfold countActiveTriggersFor; simp [hSl, hi]; have := h.smRefAExact; unfold countActiveTriggersFor at this; simp [hSl, hi] at this; exact this,
             by unfold countActiveTriggersFor; simp [hSl, hi]; have := h.smRefBExact; unfold countActiveTriggersFor at this; simp [hSl, hi] at this; exact this,
             h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
             h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
             fun h0 => by dsimp only at h0; omega, fun h0 => by dsimp only at h0; omega,
             fun hbp => by dsimp only at hbp; rw [hBpT] at hbp; simp at hbp,
             fun _ hwp => by simp at hwp, fun hdel => by have := h.deletedClean hdel; omega, ?_, ?_⟩
          · first
            | exact slotWF_transfer rfl h.slot0WF
            | (have hs0 := h.slot0WF; simp [slotWF, hSl, hi] at hs0 ⊢; exact ⟨hs0.1, hs0.2.1⟩)
          · first
            | exact slotWF_transfer rfl h.slot1WF
            | (have hs1 := h.slot1WF; simp [slotWF, hSl, hi] at hs1 ⊢; exact ⟨hs1.1, hs1.2.1⟩)
      by_cases hFltSkip : (e.hasFilter && !fMatch) = true
      · rw [if_pos hFltSkip]; exact hClearInFlightOnly s.missed
      · rw [if_neg hFltSkip]
        split
        · exact hClearInFlightOnly s.missed
        · by_cases hCan : (if s.workPending then false else if !e.isClear then s.addr == .clearAddr && argAddr != .clearAddr else s.addr != .clearAddr && (!e.hasField || s.addr == argAddr)) = true
          · simp only [hCan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hBpT]
            exact hFire _ _
          · have hCanF : (if s.workPending then false else if !e.isClear then s.addr == .clearAddr && argAddr != .clearAddr else s.addr != .clearAddr && (!e.hasField || s.addr == argAddr)) = false := Bool.eq_false_iff.mpr hCan
            simp only [hCanF, Bool.not_false, ↓reduceIte]
            exact hClearInFlightOnly (s.missed + 1)
    · have hInfF : e.inFlight = false := Bool.eq_false_iff.mpr hInf
      simp [hInfF]; exact h

private theorem runWprobeWork_preserves_wf {s : SystemState} (h : WellFormed s) :
    WellFormed (runWprobeWork s) := by
  unfold runWprobeWork
  by_cases hWp : s.workPending = true
  · simp only [hWp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hBp : s.bpActive = true
    · simp only [hBp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hTrefPos : s.triggerRef > 0 := by
        cases Nat.eq_zero_or_pos s.triggerRef with
        | inl h0 => have := (h.addrRestoredWhenNoTrigger h0).2.2.2; rw [hWp] at this; contradiction
        | inr hp => exact hp
      exact
        ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact, h.smRefAExact, h.smRefBExact,
         h.enabledMatchA, h.enabledMatchB, by dsimp only; rw [← hBp]; exact h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
         h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
         fun h0 => by dsimp only at h0; omega, h.noInFlightWhenNoTrigger,
         fun hbp => by dsimp only at hbp; contradiction,
         fun _ _ => ⟨rfl, rfl⟩, fun hdel => by have := h.deletedClean hdel; rw [hBp] at this; exact absurd this.1 (by simp),
         slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
    · have hBpF : s.bpActive = false := Bool.eq_false_iff.mpr hBp
      have := (h.inactiveClean hBpF).1; rw [hWp] at this; contradiction
  · have hWpF : s.workPending = false := Bool.eq_false_iff.mpr hWp
    simp [hWpF]; exact h

private theorem runTriggerKthread_preserves_wf {s : SystemState} (h : WellFormed s) :
    WellFormed (runTriggerKthread s) := by
  unfold runTriggerKthread
  have hSync := syncRCU_preserves_wf h
  let s1 := syncRCU s
  have hDrained0 : ∀ e, s1.slot0 = some e → e.inList = false → e.inFlight = false := by
    intro e he hni; simp only [s1, syncRCU] at he
    cases h0 : s.slot0 with
    | none => simp [h0] at he
    | some e0 =>
      simp [h0] at he
      by_cases hl0 : e0.inList = true
      · simp [hl0] at he; subst he; simp [hl0] at hni
      · have hl0F := Bool.eq_false_iff.mpr hl0; simp [hl0F] at he; subst he; rfl
  have hDrained1 : ∀ e, s1.slot1 = some e → e.inList = false → e.inFlight = false := by
    intro e he hni; simp only [s1, syncRCU] at he
    cases h1 : s.slot1 with
    | none => simp [h1] at he
    | some e1 =>
      simp [h1] at he
      by_cases hl1 : e1.inList = true
      · simp [hl1] at he; subst he; simp [hl1] at hni
      · have hl1F := Bool.eq_false_iff.mpr hl1; simp [hl1F] at he; subst he; rfl
  have hDrain0 : WellFormed (match s1.slot0 with
      | some e => if e.queuedKthread then
          ({ s1 with uafError := s1.uafError || e.inFlight, filterLeak := s1.filterLeak || e.hasFilter }).setSlot .s0 none
        else s1
      | none => s1) := by
    cases h0 : s1.slot0 with
    | none => exact hSync
    | some e =>
      by_cases hq : e.queuedKthread = true
      · have hs0 := hSync.slot0WF; rw [h0] at hs0
        have ⟨hni, hnf⟩ := hs0.2.1 hq
        have hinf : e.inFlight = false := hDrained0 e h0 hni
        simp only [hq, ↓reduceIte, hinf, hnf, Bool.or_false, SystemState.setSlot]
        exact
          ⟨hSync.noUaf, hSync.noFilterLeak, hSync.noSpuriousHit,
           by have := hSync.triggerRefExact; simp only [countActiveTriggers_def, slotActive_none] at this ⊢; simp only [s1] at h0; rw [h0] at this; simpa [hni] using this,
           by have := hSync.smRefAExact; simp only [countActiveTriggersFor_def, slotActiveFor_none] at this ⊢; simp only [s1] at h0; rw [h0] at this; simpa [hni] using this,
           by have := hSync.smRefBExact; simp only [countActiveTriggersFor_def, slotActiveFor_none] at this ⊢; simp only [s1] at h0; rw [h0] at this; simpa [hni] using this,
           hSync.enabledMatchA, hSync.enabledMatchB, hSync.bpMatchTp, hSync.extSmRefEnabledA, hSync.extSmRefEnabledB,
           hSync.triggerFileSome, hSync.triggerOwnerA, hSync.triggerOwnerB, hSync.callRefExact,
           hSync.addrRestoredWhenNoTrigger,
           fun h0' => by have := hSync.noInFlightWhenNoTrigger h0'; simp only [anyInFlight_def, slotInFlight_none, Bool.false_or] at this ⊢; simp only [s1] at h0; rw [h0] at this; simpa [hinf] using this,
           hSync.inactiveClean, hSync.hwSyncWhenIdle, hSync.deletedClean,
           trivial, slotWF_transfer rfl hSync.slot1WF⟩
      · have hqF := Bool.eq_false_iff.mpr hq; simp [hqF]; exact hSync
  let s2 := match s1.slot0 with
      | some e => if e.queuedKthread then
          ({ s1 with uafError := s1.uafError || e.inFlight, filterLeak := s1.filterLeak || e.hasFilter }).setSlot .s0 none
        else s1
      | none => s1
  have hS2Slot1 : s2.slot1 = s1.slot1 := by
    simp only [s2]; cases s1.slot0 with
    | none => rfl
    | some e => by_cases hq : e.queuedKthread = true <;> simp [hq, SystemState.setSlot]
  show WellFormed (match s2.slot1 with
      | some e => if e.queuedKthread then
          ({ s2 with uafError := s2.uafError || e.inFlight, filterLeak := s2.filterLeak || e.hasFilter }).setSlot .s1 none
        else s2
      | none => s2)
  cases h1 : s2.slot1 with
  | none => exact hDrain0
  | some e =>
    by_cases hq : e.queuedKthread = true
    · have hs1 := hDrain0.slot1WF; rw [h1] at hs1
      have ⟨hni, hnf⟩ := hs1.2.1 hq
      have h1' : s1.slot1 = some e := by rw [← hS2Slot1]; exact h1
      have hinf : e.inFlight = false := hDrained1 e h1' hni
      simp only [hq, ↓reduceIte, hinf, hnf, Bool.or_false, SystemState.setSlot]
      exact
        ⟨hDrain0.noUaf, hDrain0.noFilterLeak, hDrain0.noSpuriousHit,
         by have := hDrain0.triggerRefExact; simp only [countActiveTriggers_def, slotActive_none] at this ⊢; simp only [s2] at h1; rw [h1] at this; simpa [hni] using this,
         by have := hDrain0.smRefAExact; simp only [countActiveTriggersFor_def, slotActiveFor_none] at this ⊢; simp only [s2] at h1; rw [h1] at this; simpa [hni] using this,
         by have := hDrain0.smRefBExact; simp only [countActiveTriggersFor_def, slotActiveFor_none] at this ⊢; simp only [s2] at h1; rw [h1] at this; simpa [hni] using this,
         hDrain0.enabledMatchA, hDrain0.enabledMatchB, hDrain0.bpMatchTp, hDrain0.extSmRefEnabledA, hDrain0.extSmRefEnabledB,
         hDrain0.triggerFileSome, hDrain0.triggerOwnerA, hDrain0.triggerOwnerB, hDrain0.callRefExact,
         hDrain0.addrRestoredWhenNoTrigger,
         fun h0' => by have := hDrain0.noInFlightWhenNoTrigger h0'; simp only [anyInFlight_def, slotInFlight_none, Bool.or_false] at this ⊢; simp only [s2] at h1; rw [h1] at this; simpa [hinf] using this,
         hDrain0.inactiveClean, hDrain0.hwSyncWhenIdle, hDrain0.deletedClean,
         slotWF_transfer rfl hDrain0.slot0WF, trivial⟩
    · have hqF := Bool.eq_false_iff.mpr hq; simp [hqF]; exact hDrain0

private theorem deleteWprobe_preserves_wf {s : SystemState} (h : WellFormed s) :
    WellFormed (deleteWprobe s) := by
  unfold deleteWprobe
  by_cases hDel : s.deleted = true
  · simp [hDel]; exact h
  · have hDelF : s.deleted = false := Bool.eq_false_iff.mpr hDel
    simp only [hDelF, Bool.false_eq_true, ↓reduceIte]
    by_cases hBusy : (s.tpEnabled || decide (s.callRef > 0)) = true
    · simp [hBusy]; exact h
    · have hBusyF : (s.tpEnabled || decide (s.callRef > 0)) = false := Bool.eq_false_iff.mpr hBusy
      have hTpF : s.tpEnabled = false := by
        cases h1 : s.tpEnabled with | false => rfl | true => simp [h1] at hBusyF
      have hCall0 : s.callRef = 0 := by
        cases Nat.eq_zero_or_pos s.callRef with
        | inl h0 => exact h0
        | inr hp => simp [hp] at hBusyF
      have hBpF : s.bpActive = false := by rw [h.bpMatchTp]; exact hTpF
      have hTref0 : s.triggerRef = 0 := bpInactive_implies_triggerRef_zero h hBpF
      simp only [hBusyF, Bool.false_eq_true, ↓reduceIte]
      exact
        ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact, h.smRefAExact, h.smRefBExact,
         h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
         h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
         h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger, h.inactiveClean, h.hwSyncWhenIdle,
         fun _ => ⟨hBpF, hTref0, hCall0⟩, slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩

/-- Main Universal Safety Theorem:
    Every action in `.v22OptionA` preserves `WellFormed` for ALL states,
    ALL addresses, ALL trigger counts, and ALL filter configurations. -/
theorem v22A_step_preserves_wellFormed (s : SystemState) (a : Action) (h : WellFormed s) :
    WellFormed (step .v22OptionA s a) := by
  cases a with
  | manualEnable inst => exact manualEnable_preserves_wf h inst
  | manualDisable inst => exact manualDisable_preserves_wf h inst
  | attachWprobeTrigger sl inst isClr hasFld cnt hasFlt =>
      exact attachWprobeTrigger_preserves_wf h sl inst isClr hasFld cnt hasFlt
  | detachWprobeTrigger sl => exact detachWprobeTrigger_preserves_wf h sl
  | clearEventTriggers inst => exact clearEventTriggers_preserves_wf h inst
  | delInstance inst =>
      simp only [step, delInstance]
      have h1 := clearEventTriggers_preserves_wf h inst
      have h2 := manualDisable_preserves_wf h1 inst
      simp only [step] at h2
      exact syncRCU_preserves_wf h2
  | attachOtherTrigger inst isOnWp => exact attachOtherTrigger_preserves_wf h inst isOnWp
  | detachOtherTrigger inst isOnWp => exact detachOtherTrigger_preserves_wf h inst isOnWp
  | setWprobeEventFilter inst fk =>
      simp only [step]
      cases inst with
      | instA =>
        exact ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact, h.smRefAExact, h.smRefBExact,
               h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
               h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
               h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger, h.inactiveClean, h.hwSyncWhenIdle,
               h.deletedClean, slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
      | instB =>
        exact ⟨h.noUaf, h.noFilterLeak, h.noSpuriousHit, h.triggerRefExact, h.smRefAExact, h.smRefBExact,
               h.enabledMatchA, h.enabledMatchB, h.bpMatchTp, h.extSmRefEnabledA, h.extSmRefEnabledB,
               h.triggerFileSome, h.triggerOwnerA, h.triggerOwnerB, h.callRefExact,
               h.addrRestoredWhenNoTrigger, h.noInFlightWhenNoTrigger, h.inactiveClean, h.hwSyncWhenIdle,
               h.deletedClean, slotWF_transfer rfl h.slot0WF, slotWF_transfer rfl h.slot1WF⟩
  | enterTriggerRCU sl => exact enterTriggerRCU_preserves_wf h sl
  | execTrigger sl cpu argAddr fMatch => exact execTrigger_preserves_wf h sl cpu argAddr fMatch
  | runWprobeWork => exact runWprobeWork_preserves_wf h
  | runTriggerKthread => exact runTriggerKthread_preserves_wf h
  | fireWatchpoint cpu =>
      simp only [step, fireWatchpoint]
      split
      · exact h
      · split
        · exact h
        · split <;> exact h
  | deleteWprobe => exact deleteWprobe_preserves_wf h

/-- Universal Multi-Step Safety Theorem:
    Starting from ANY initial wprobe (`rw@-1` or `rw@sym`), EVERY finite sequence
    of operations in `.v22OptionA` satisfies ALL safety invariants! -/
theorem v22A_trace_preserves_wellFormed (orig : Addr) (actions : List Action) :
    WellFormed (runTrace .v22OptionA (SystemState.init orig) actions) := by
  unfold runTrace
  have hgen : ∀ (s : SystemState) (acts : List Action),
      WellFormed s → WellFormed (acts.foldl (step .v22OptionA) s) := by
    intro s acts
    induction acts generalizing s with
    | nil => intro hs; exact hs
    | cons a rest ih =>
      intro hs
      exact ih (step .v22OptionA s a) (v22A_step_preserves_wellFormed s a hs)
  exact hgen (SystemState.init orig) actions (init_wellFormed orig)

private theorem origAddr_preserved_step (s : SystemState) (a : Action) :
    (step .v22OptionA s a).origAddr = s.origAddr := by
  have hSetFile : ∀ (y : SystemState) (i : InstId) (f : EventFile), (y.setFile i f).origAddr = y.origAddr := by
    intro y i f; cases i <;> rfl
  have hSetSlot : ∀ (y : SystemState) (sl : SlotId) (e : Option TriggerEntry), (y.setSlot sl e).origAddr = y.origAddr := by
    intro y sl e; cases sl <;> rfl
  have hSetTp : ∀ (y : SystemState) (i : InstId) (b : Bool), (y.setTp i b).origAddr = y.origAddr := by
    intro y i b; cases i <;> rfl
  have hSetCpu : ∀ (y : SystemState) (c : CpuId) (addr : Addr), (y.setCpuAddr c addr).origAddr = y.origAddr := by
    intro y c addr; cases c <;> rfl
  have hDis : ∀ (y : SystemState) (i : InstId), (disableTraceWprobe y i).origAddr = y.origAddr := by
    intro y i; unfold disableTraceWprobe unregisterTraceWprobe
    by_cases h1 : (!y.getTp i) = true
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : (!(y.setTp i false).tpEnabled) = true
      · rw [if_pos h2]
        by_cases h3 : (y.setTp i false).bpActive = true
        · rw [if_pos h3]; exact hSetTp y i false
        · rw [if_neg h3]; exact hSetTp y i false
      · rw [if_neg h2]; exact hSetTp y i false
  have hEn : ∀ (y : SystemState) (i : InstId), (enableTraceWprobe .v22OptionA y i).1.origAddr = y.origAddr := by
    intro y i; unfold enableTraceWprobe
    by_cases h1 : y.deleted = true
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : (decide (y.triggerRef > 0)) = true
      · rw [if_pos h2]
      · rw [if_neg h2]
        by_cases h3 : y.getTp i = true
        · rw [if_pos h3]
        · rw [if_neg h3]
          by_cases h4 : (!y.tpEnabled) = true
          · rw [if_pos h4]; exact hSetTp y i true
          · rw [if_neg h4]; exact hSetTp y i true
  have hEd : ∀ (x : SystemState) (inst : InstId) (en sd : Bool),
      (ftraceEventEnableDisable .v22OptionA x inst en sd).1.origAddr = x.origAddr := by
    intro x inst en sd
    unfold ftraceEventEnableDisable
    cases en with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      cases sd with
      | true =>
        simp only [↓reduceIte]
        by_cases h0 : ((x.getFile inst).smRef == 0) = true
        · rw [if_pos h0]
        · rw [if_neg h0]
          by_cases h1 : (x.getFile inst).smRef - 1 > 0
          · rw [if_pos h1]; exact hSetFile x inst _
          · rw [if_neg h1]; rw [hSetFile]
            by_cases h2 : ((x.getFile inst).softDisabled && (x.getFile inst).enabled) = true
            · rw [if_pos h2]; rw [hDis, hSetFile, hSetFile]
            · rw [if_neg h2]; rw [hSetFile]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hSetFile]
        by_cases h2 : (!((x.getFile inst).smRef != 0) && (x.getFile inst).enabled) = true
        · rw [if_pos h2]; rw [hDis, hSetFile]
        · rw [if_neg h2]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases sd with
      | true =>
        simp only [↓reduceIte]
        by_cases h1 : (x.getFile inst).smRef + 1 > 1
        · rw [if_pos h1]; exact hSetFile x inst _
        · rw [if_neg h1]
          by_cases h2 : (!(x.getFile inst).enabled) = true
          · rw [if_pos h2]
            by_cases h3 : (!(enableTraceWprobe .v22OptionA x inst).2) = true
            · rw [if_pos h3]
            · rw [if_neg h3]; rw [hSetFile, hEn]
          · rw [if_neg h2]; exact hSetFile x inst _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!(x.getFile inst).enabled) = true
        · rw [if_pos h2]
          by_cases h3 : (!(enableTraceWprobe .v22OptionA x inst).2) = true
          · rw [if_pos h3]
          · rw [if_neg h3]; rw [hSetFile, hEn]
        · rw [if_neg h2]; exact hSetFile x inst _
  have hDet : ∀ (x : SystemState) (sl : SlotId),
      (detachWprobeTrigger .v22OptionA x sl).origAddr = x.origAddr := by
    intro x sl
    unfold detachWprobeTrigger wprobeTriggerFree
    cases hSl : x.getSlot sl with
    | none => rfl
    | some e =>
      dsimp only
      by_cases hIn : (!e.inList) = true
      · rw [if_pos hIn]
      · rw [if_neg hIn]
        have hgs : (x.setSlot sl (some { e with inList := false })).getSlot sl = some { e with inList := false } := by
          cases sl <;> rfl
        rw [hgs]; dsimp only
        by_cases hrem : (x.setSlot sl (some { e with inList := false })).triggerRef - 1 > 0
        · rw [if_pos hrem]
          have h1 := hEd { x.setSlot sl (some { e with inList := false }) with triggerRef := (x.setSlot sl (some { e with inList := false })).triggerRef - 1 } e.inst false true
          by_cases hf : e.hasFilter = true
          · rw [if_pos hf]
            cases h2 : (syncRCU (ftraceEventEnableDisable .v22OptionA { x.setSlot sl (some { e with inList := false }) with triggerRef := (x.setSlot sl (some { e with inList := false })).triggerRef - 1 } e.inst false true).1).getSlot sl with
            | none => simpa [syncRCU, hSetSlot] using h1
            | some e' => rw [hSetSlot]; simpa [syncRCU, hSetSlot] using h1
          · rw [if_neg hf]; rw [hSetSlot]; simpa [hSetSlot] using h1
        · rw [if_neg hrem]; rw [hSetSlot]; dsimp only
          split <;> simp only [hEd, syncRCU, hSetFile, hSetSlot]
  have hClr : ∀ (x : SystemState) (inst : InstId),
      (clearEventTriggers .v22OptionA x inst).origAddr = x.origAddr := by
    intro x inst
    unfold clearEventTriggers
    have hRel : ∀ (n : Nat) (y : SystemState),
        (clearEventTriggers.releaseExt .v22OptionA inst n y).origAddr = y.origAddr := by
      intro n; induction n with
      | zero => intro y; rfl
      | succ n' ih => intro y; simp [clearEventTriggers.releaseExt, ih, hEd]
    let x1 := match x.slot0 with | some e => if e.inList && e.inst == inst then detachWprobeTrigger .v22OptionA x .s0 else x | none => x
    have hx1 : x1.origAddr = x.origAddr := by
      simp only [x1]; cases x.slot0 with | none => rfl | some e => by_cases hc : (e.inList && e.inst == inst) = true <;> simp [hc, hDet]
    let x2 := match x1.slot1 with | some e => if e.inList && e.inst == inst then detachWprobeTrigger .v22OptionA x1 .s1 else x1 | none => x1
    have hx2 : x2.origAddr = x1.origAddr := by
      simp only [x2]; cases x1.slot1 with | none => rfl | some e => by_cases hc : (e.inList && e.inst == inst) = true <;> simp [hc, hDet]
    change (if (x2.getFile inst).extSmRef > 0 then
        let s3 := clearEventTriggers.releaseExt .v22OptionA inst (x2.getFile inst).extSmRef x2
        s3.setFile inst { s3.getFile inst with extSmRef := 0, triggerMode := false }
      else x2).origAddr = x.origAddr
    by_cases hp : (x2.getFile inst).extSmRef > 0
    · rw [if_pos hp]; rw [hSetFile, hRel, hx2, hx1]
    · rw [if_neg hp]; rw [hx2, hx1]
  cases a with
  | manualEnable inst => exact hEd s inst true false
  | manualDisable inst => exact hEd s inst false false
  | attachWprobeTrigger sl inst isClr hasFld cnt hasFlt =>
      simp only [step, attachWprobeTrigger]
      by_cases h1 : s.deleted = true
      · rw [if_pos h1]
      · rw [if_neg h1]
        by_cases h2 : (s.getSlot sl).isSome = true
        · rw [if_pos h2]
        · rw [if_neg h2]
          by_cases h3 : (if s.triggerRef > 0 then s.triggerFile != some inst else s.tpEnabled) = true
          · rw [if_pos h3]
          · rw [if_neg h3]
            by_cases h4 : (!(ftraceEventEnableDisable .v22OptionA (if (s.triggerRef == 0) = true then { s with callRef := s.callRef + 1, addr := .clearAddr } else s) inst true true).2) = true
            · rw [if_pos h4]
              by_cases h5 : (s.triggerRef == 0) = true <;> simp [h5]
            · rw [if_neg h4]; dsimp only; rw [hSetSlot, hEd]
              by_cases h5 : (s.triggerRef == 0) = true <;> simp [h5]
  | detachWprobeTrigger sl => exact hDet s sl
  | clearEventTriggers inst => exact hClr s inst
  | delInstance inst => simp only [step, delInstance, syncRCU]; rw [hEd, hClr]
  | attachOtherTrigger inst isOnWp =>
      simp only [step, attachOtherTrigger]
      by_cases h1 : s.deleted = true
      · rw [if_pos h1]
      · rw [if_neg h1]
        by_cases h2 : (!(ftraceEventEnableDisable .v22OptionA s inst true true).2) = true
        · rw [if_pos h2]
        · rw [if_neg h2]; rw [hSetFile, hEd]
  | detachOtherTrigger inst isOnWp =>
      simp only [step, detachOtherTrigger]
      by_cases h1 : ((s.getFile inst).extSmRef == 0) = true
      · rw [if_pos h1]
      · rw [if_neg h1]; rw [hSetFile, hEd]
  | setWprobeEventFilter inst fk => exact hSetFile s inst _
  | enterTriggerRCU sl =>
      simp only [step, enterTriggerRCU]
      cases s.getSlot sl with
      | none => rfl
      | some e => by_cases h1 : (!e.inList) = true <;> simp [h1, hSetSlot]
  | execTrigger sl cpu argAddr fMatch =>
      simp only [step, execTrigger]
      cases s.getSlot sl with
      | none => rfl
      | some e =>
        dsimp only
        by_cases h1 : (!e.inFlight) = true
        · rw [if_pos h1]
        · rw [if_neg h1]
          by_cases h2 : (e.hasFilter && !fMatch) = true
          · rw [if_pos h2]; exact hSetSlot s sl _
          · rw [if_neg h2]
            split
            · exact hSetSlot s sl _
            · by_cases h3 : (!(if s.workPending then false else if !e.isClear then s.addr == .clearAddr && argAddr != .clearAddr else s.addr != .clearAddr && (!e.hasField || s.addr == argAddr))) = true
              · rw [if_pos h3]; exact hSetSlot _ sl _
              · rw [if_neg h3]
                by_cases h4 : (!s.bpActive) = true
                · rw [if_pos h4]; exact hSetSlot _ sl _
                · rw [if_neg h4]; cases sl <;> (simp only [SystemState.setSlot, hSetFile, hSetCpu]; rfl)
  | runWprobeWork =>
      simp only [step, runWprobeWork]
      by_cases h1 : (!s.workPending) = true
      · rw [if_pos h1]
      · rw [if_neg h1]
        by_cases h2 : (!s.bpActive) = true <;> simp [h2]
  | runTriggerKthread =>
      simp only [step, runTriggerKthread, syncRCU, SystemState.getSlot]
      cases drainSlotRCU s.slot0 with
      | none =>
        cases drainSlotRCU s.slot1 with
        | none => rfl
        | some e1 => by_cases hq1 : e1.queuedKthread = true <;> simp [hq1, SystemState.setSlot]
      | some e0 =>
        by_cases hq0 : e0.queuedKthread = true
        · simp only [hq0, ↓reduceIte, SystemState.setSlot]
          cases drainSlotRCU s.slot1 with
          | none => rfl
          | some e1 => by_cases hq1 : e1.queuedKthread = true <;> simp [hq1, SystemState.setSlot]
        · simp only [hq0, ↓reduceIte]
          cases drainSlotRCU s.slot1 with
          | none => rfl
          | some e1 => by_cases hq1 : e1.queuedKthread = true <;> simp [hq1, SystemState.setSlot]
  | fireWatchpoint cpu =>
      simp only [step, fireWatchpoint]
      by_cases h1 : (!s.bpActive) = true
      · rw [if_pos h1]
      · rw [if_neg h1]
        by_cases h2 : (s.getCpuAddr cpu == .clearAddr) = true
        · rw [if_pos h2]
        · rw [if_neg h2]
          by_cases h3 : (s.addr != s.getCpuAddr cpu) = true <;> simp [h3]
  | deleteWprobe =>
      simp only [step, deleteWprobe]
      by_cases h1 : s.deleted = true
      · rw [if_pos h1]
      · rw [if_neg h1]
        by_cases h2 : (s.tpEnabled || decide (s.callRef > 0)) = true <;> simp [h2]

/-- Corollary: `.v22OptionA` never suffers UAF, filter leaks, cross-instance leaks,
    or stale armed watchpoint addresses after trigger teardown. -/
theorem v22A_safety_corollaries (orig : Addr) (actions : List Action) :
    let st := runTrace .v22OptionA (SystemState.init orig) actions
    st.uafError = false ∧
    st.filterLeak = false ∧
    st.spuriousHit = false ∧
    (st.triggerRef = 0 → st.addr = orig ∧ st.cpu0Addr = orig ∧ st.cpu1Addr = orig) ∧
    (st.triggerFile = some .instA → st.tpInstB = false) ∧
    (st.triggerFile = some .instB → st.tpInstA = false) := by
  have hw := v22A_trace_preserves_wellFormed orig actions
  have horig : (runTrace .v22OptionA (SystemState.init orig) actions).origAddr = orig := by
    unfold runTrace
    have hconst : ∀ (s : SystemState) (acts : List Action),
        (acts.foldl (step .v22OptionA) s).origAddr = s.origAddr := by
      intro s acts
      induction acts generalizing s with
      | nil => rfl
      | cons a rest ih => rw [List.foldl_cons, ih, origAddr_preserved_step]
    exact hconst (SystemState.init orig) actions
  refine ⟨hw.noUaf, hw.noFilterLeak, hw.noSpuriousHit, ?_, ?_, ?_⟩
  · intro h0
    have ha := hw.addrRestoredWhenNoTrigger h0
    rw [horig] at ha
    exact ⟨ha.1, ha.2.1, ha.2.2.1⟩
  · intro hA; exact (hw.triggerOwnerA hA).2
  · intro hB; exact (hw.triggerOwnerB hB).2

end Wprobe
