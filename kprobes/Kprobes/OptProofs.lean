import Kprobes.Types
import Kprobes.Model

namespace Kprobes

-- ============================================================================
-- `@[simp]` Unfolding & Frame Projection Lemmas
-- ============================================================================

@[simp] theorem kprobeGone_def (p : AggrProbe) : kprobeGone p = p.flagGone := rfl
@[simp] theorem kprobeDisabled_def (p : AggrProbe) :
    kprobeDisabled p = (p.flagDisabled || p.flagGone) := rfl
@[simp] theorem kprobeOptimized_def (p : AggrProbe) : kprobeOptimized p = p.flagOptimized := rfl
@[simp] theorem listEmpty_def (p : AggrProbe) :
    listEmpty p = (p.child0.isNone && p.child1.isNone) := rfl
@[simp] theorem listSingular_def (p : AggrProbe) :
    listSingular p = (p.child0.isSome != p.child1.isSome) := rfl
@[simp] theorem kprobeUnused_def (p : AggrProbe) :
    kprobeUnused p = (p.allocated && (p.flagDisabled || p.flagGone) &&
                      (p.child0.isNone && p.child1.isNone)) := rfl
@[simp] theorem kprobeOptready_def (p : AggrProbe) :
    kprobeOptready p = (p.allocated && p.optReady) := rfl
@[simp] theorem kprobeDisarmed_def (p : AggrProbe) :
    kprobeDisarmed p = ((p.flagDisabled || p.flagGone) && (p.queue == .none)) := rfl
@[simp] theorem queuedOpt_def (p : AggrProbe) :
    queuedOpt p = match p.queue with | .optimizing _ => true | _ => false := rfl
@[simp] theorem queuedUnopt_def (p : AggrProbe) :
    queuedUnopt p = match p.queue with | .unoptimizing _ => true | _ => false := rfl
@[simp] theorem queuedCooling_def (p : AggrProbe) :
    queuedCooling p = match p.queue with | .cooling _ => true | _ => false := rfl
@[simp] theorem queuedFreeing_def (p : AggrProbe) :
    queuedFreeing p = match p.queue with | .freeing _ => true | _ => false := rfl
@[simp] theorem aggrChildrenDisabled_def (p : AggrProbe) :
    aggrChildrenDisabled p = (childDisabledOpt p.child0 && childDisabledOpt p.child1) := rfl

def getGenPair (g0 g1 : GenState) (g : GenId) : GenState :=
  match g with
  | .g0 => g0
  | .g1 => g1

@[simp] theorem getGen_eq_pair (s : OptSystemState) (g : GenId) :
    s.getGen g = getGenPair s.gen0 s.gen1 g := by
  cases g <;> rfl

-- ============================================================================
-- Universal Inductive Invariant for Generational Optprobes (`.verifiedFix`)
-- ============================================================================

def genValidProp (curGen : GenId) (g0 g1 : GenState) (g : GenId) : Prop :=
  g = curGen ∨ (getGenPair g0 g1 g).inFlight = true

def readerDrainedByGen (g0 g1 : GenState) (g : GenId) (r : ReaderState) : Prop :=
  ((getGenPair g0 g1 g).inFlight = true → (getGenPair g0 g1 g).ready = false →
    (r = .clear ∨ r = .draining g)) ∧
  ((getGenPair g0 g1 g).ready = true → r = .clear)

def readerValidProp (g0 g1 : GenState) (r : ReaderState) : Prop :=
  ∀ g, r = .draining g → (getGenPair g0 g1 g).inFlight = true ∧ (getGenPair g0 g1 g).ready = false

def sibValidProp (allDisarmed : Bool) (curGen : GenId) (g0 g1 : GenState)
    (sib : SiblingState) : Prop :=
  match sib with
  | .unregistered | .disabled => True
  | .enabled b => b = !allDisarmed
  | .cooling g => genValidProp curGen g0 g1 g

def queueActiveWF (allowOpt allDisarmed : Bool) (curGen : GenId) (g0 g1 : GenState)
    (sib : SiblingState) (p : AggrProbe) : Prop :=
  match p.queue with
  | .none =>
    if p.flagOptimized then
      p.text = .jmp32 ∧ p.optReady = true ∧ p.flagDisabled = false ∧
      allDisarmed = false ∧ allowOpt = true ∧
      p.hasPost = false ∧ siblingDisarmed sib = true
    else
      p.optinsnReaders = .clear ∧
      p.text = (if p.flagDisabled || allDisarmed then .orig else .int3)
  | .optimizing g =>
    genValidProp curGen g0 g1 g ∧ p.flagOptimized = true ∧ p.optReady = true ∧
    p.text = .int3 ∧ p.flagDisabled = false ∧
    allDisarmed = false ∧ allowOpt = true ∧
    p.hasPost = false ∧ siblingDisarmed sib = true ∧
    readerDrainedByGen g0 g1 g p.tailReaders
  | .unoptimizing g =>
    g = curGen ∧ p.flagOptimized = true ∧ p.optReady = true ∧
    p.text = .jmp32 ∧ allDisarmed = false ∧ sib ≠ .enabled true
  | .cooling g =>
    genValidProp curGen g0 g1 g ∧ p.flagOptimized = false ∧ p.optReady = true ∧
    p.text = (if p.flagDisabled || allDisarmed then .orig else .int3) ∧
    readerDrainedByGen g0 g1 g p.optinsnReaders
  | .freeing g =>
    genValidProp curGen g0 g1 g ∧
    (p.child0.isNone && p.child1.isNone) = true ∧ p.flagDisabled = true ∧
    p.flagOptimized = false ∧ p.text = .orig ∧
    readerDrainedByGen g0 g1 g p.optinsnReaders

def ProbeWF (allowOpt allDisarmed : Bool) (curGen : GenId) (g0 g1 : GenState)
    (sib : SiblingState) (p : AggrProbe) : Prop :=
  if !p.allocated then
    p = AggrProbe.unallocated
  else
    p.hashed = !queuedFreeing p ∧
    readerValidProp g0 g1 p.tailReaders ∧
    readerValidProp g0 g1 p.optinsnReaders ∧
    if p.flagGone then
      p.flagOptimized = false ∧ p.text = .orig ∧ p.hasPost = false ∧
      p.tailReaders = .clear ∧ p.optinsnReaders = .clear ∧
      ((p.queue = .none ∧ p.optReady = false) ∨
       (∃ g, p.queue = .freeing g ∧ (p.child0.isNone && p.child1.isNone) = true ∧
             genValidProp curGen g0 g1 g))
    else
      p.hasPost = (childHasPostOpt p.child0 || childHasPostOpt p.child1) ∧
      (if (p.child0.isNone && p.child1.isNone) then (p.flagDisabled = true ∧ p.queue ≠ .none)
       else p.flagDisabled = aggrChildrenDisabled p) ∧
      queueActiveWF allowOpt allDisarmed curGen g0 g1 sib p

structure OptWellFormed (s : OptSystemState) : Prop where
  noOptinsnUaf    : s.optinsnUafFault = false
  noTailOverwrite : s.tailOverwriteFault = false
  noCorruptText   : s.corruptTextFault = false
  gen0Ready       : s.gen0.ready = true → s.gen0.inFlight = true
  gen1Ready       : s.gen1.ready = true → s.gen1.inFlight = true
  waitingRoomIdle : (getGenPair s.gen0 s.gen1 s.curGen).inFlight = false
  sibWF           : sibValidProp s.allDisarmed s.curGen s.gen0 s.gen1 s.sibling
  probeWF         : ProbeWF s.allowOptimization s.allDisarmed s.curGen s.gen0 s.gen1
                      s.sibling s.probe

theorem init_optWellFormed : OptWellFormed OptSystemState.init := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, trivial, rfl⟩ <;>
    intro h <;> simp [OptSystemState.init, GenState.init] at h

-- ============================================================================
-- Structural Helper Lemmas
-- ============================================================================

theorem genReady_implies_inFlight {s : OptSystemState} (h : OptWellFormed s) (g : GenId) :
    (getGenPair s.gen0 s.gen1 g).ready = true → (getGenPair s.gen0 s.gen1 g).inFlight = true := by
  cases g with
  | g0 => exact h.gen0Ready
  | g1 => exact h.gen1Ready

theorem waitingRoom_not_ready {s : OptSystemState} (h : OptWellFormed s) :
    (getGenPair s.gen0 s.gen1 s.curGen).ready = false := by
  cases hr : (getGenPair s.gen0 s.gen1 s.curGen).ready with
  | false => rfl
  | true =>
    have hinf := genReady_implies_inFlight h s.curGen hr
    rw [h.waitingRoomIdle] at hinf
    contradiction

theorem waitingRoom_not_active {s : OptSystemState} (h : OptWellFormed s) :
    (getGenPair s.gen0 s.gen1 s.curGen).active = false := by
  simp [GenState.active, h.waitingRoomIdle, waitingRoom_not_ready h]

theorem not_both_gens_active {s : OptSystemState} (h : OptWellFormed s) :
    (s.gen0.active && s.gen1.active) = false := by
  have hw := waitingRoom_not_active h
  cases hcg : s.curGen <;> rw [hcg] at hw <;> dsimp [getGenPair] at hw <;> simp [hw]

theorem genValidProp_curGen (cg : GenId) (g0 g1 : GenState) :
    genValidProp cg g0 g1 cg :=
  Or.inl rfl

theorem readerDrainedByGen_curGen {s : OptSystemState} (h : OptWellFormed s) (r : ReaderState) :
    readerDrainedByGen s.gen0 s.gen1 s.curGen r := by
  refine ⟨fun hinf _ => ?_, fun hrdy => ?_⟩
  · rw [h.waitingRoomIdle] at hinf; contradiction
  · rw [waitingRoom_not_ready h] at hrdy; contradiction

theorem readerValidProp_clear (g0 g1 : GenState) : readerValidProp g0 g1 .clear := by
  intro g h; contradiction

theorem readerValidProp_active (g0 g1 : GenState) : readerValidProp g0 g1 .active := by
  intro g h; contradiction

theorem wf_update_probe {s : OptSystemState} (h : OptWellFormed s) (p' : AggrProbe)
    (hp : ProbeWF s.allowOptimization s.allDisarmed s.curGen s.gen0 s.gen1 s.sibling p') :
    OptWellFormed { s with probe := p' } :=
  ⟨h.noOptinsnUaf, h.noTailOverwrite, h.noCorruptText,
   h.gen0Ready, h.gen1Ready, h.waitingRoomIdle, h.sibWF, hp⟩

theorem kickOptimizer_preserves_wf {s : OptSystemState} (h : OptWellFormed s) :
    OptWellFormed (kickOptimizer s) := by
  unfold kickOptimizer
  cases s.optThread with
  | idle =>
    exact ⟨h.noOptinsnUaf, h.noTailOverwrite, h.noCorruptText,
           h.gen0Ready, h.gen1Ready, h.waitingRoomIdle, h.sibWF, h.probeWF⟩
  | kicked | flushing => exact h

@[simp] theorem kickOptimizer_allowOptimization (s : OptSystemState) :
    (kickOptimizer s).allowOptimization = s.allowOptimization := by
  unfold kickOptimizer; cases s.optThread <;> rfl

@[simp] theorem kickOptimizer_allDisarmed (s : OptSystemState) :
    (kickOptimizer s).allDisarmed = s.allDisarmed := by
  unfold kickOptimizer; cases s.optThread <;> rfl

@[simp] theorem kickOptimizer_curGen (s : OptSystemState) :
    (kickOptimizer s).curGen = s.curGen := by
  unfold kickOptimizer; cases s.optThread <;> rfl

@[simp] theorem kickOptimizer_gen0 (s : OptSystemState) :
    (kickOptimizer s).gen0 = s.gen0 := by
  unfold kickOptimizer; cases s.optThread <;> rfl

@[simp] theorem kickOptimizer_gen1 (s : OptSystemState) :
    (kickOptimizer s).gen1 = s.gen1 := by
  unfold kickOptimizer; cases s.optThread <;> rfl

@[simp] theorem kickOptimizer_sibling (s : OptSystemState) :
    (kickOptimizer s).sibling = s.sibling := by
  unfold kickOptimizer; cases s.optThread <;> rfl

@[simp] theorem kickOptimizer_probe (s : OptSystemState) :
    (kickOptimizer s).probe = s.probe := by
  unfold kickOptimizer; cases s.optThread <;> rfl

@[simp] theorem kickOptimizer_optinsnUafFault (s : OptSystemState) :
    (kickOptimizer s).optinsnUafFault = s.optinsnUafFault := by
  unfold kickOptimizer; cases s.optThread <;> rfl

@[simp] theorem kickOptimizer_tailOverwriteFault (s : OptSystemState) :
    (kickOptimizer s).tailOverwriteFault = s.tailOverwriteFault := by
  unfold kickOptimizer; cases s.optThread <;> rfl

@[simp] theorem kickOptimizer_corruptTextFault (s : OptSystemState) :
    (kickOptimizer s).corruptTextFault = s.corruptTextFault := by
  unfold kickOptimizer; cases s.optThread <;> rfl

@[simp] theorem archDisarmKprobe_optinsnUafFault (s : OptSystemState) :
    (archDisarmKprobe s).optinsnUafFault = s.optinsnUafFault := by
  unfold archDisarmKprobe; split <;> rfl

@[simp] theorem archDisarmKprobe_tailOverwriteFault (s : OptSystemState) :
    (archDisarmKprobe s).tailOverwriteFault = s.tailOverwriteFault := by
  unfold archDisarmKprobe; split <;> rfl

@[simp] theorem archDisarmKprobe_allocated (s : OptSystemState) :
    (archDisarmKprobe s).probe.allocated = s.probe.allocated := by
  unfold archDisarmKprobe; split <;> rfl

@[simp] theorem archDisarmKprobe_hashed (s : OptSystemState) :
    (archDisarmKprobe s).probe.hashed = s.probe.hashed := by
  unfold archDisarmKprobe; split <;> rfl

@[simp] theorem archDisarmKprobe_flagGone (s : OptSystemState) :
    (archDisarmKprobe s).probe.flagGone = s.probe.flagGone := by
  unfold archDisarmKprobe; split <;> rfl

@[simp] theorem archDisarmKprobe_child0 (s : OptSystemState) :
    (archDisarmKprobe s).probe.child0 = s.probe.child0 := by
  unfold archDisarmKprobe; split <;> rfl

@[simp] theorem archDisarmKprobe_child1 (s : OptSystemState) :
    (archDisarmKprobe s).probe.child1 = s.probe.child1 := by
  unfold archDisarmKprobe; split <;> rfl

@[simp] theorem optimizeKprobe_allowOptimization (s : OptSystemState) :
    (optimizeKprobe s).allowOptimization = s.allowOptimization := by
  unfold optimizeKprobe; repeat (first | rfl | simp only [kickOptimizer_allowOptimization] | split)

@[simp] theorem optimizeKprobe_allDisarmed (s : OptSystemState) :
    (optimizeKprobe s).allDisarmed = s.allDisarmed := by
  unfold optimizeKprobe; repeat (first | rfl | simp only [kickOptimizer_allDisarmed] | split)

@[simp] theorem optimizeKprobe_curGen (s : OptSystemState) :
    (optimizeKprobe s).curGen = s.curGen := by
  unfold optimizeKprobe; repeat (first | rfl | simp only [kickOptimizer_curGen] | split)

@[simp] theorem optimizeKprobe_gen0 (s : OptSystemState) :
    (optimizeKprobe s).gen0 = s.gen0 := by
  unfold optimizeKprobe; repeat (first | rfl | simp only [kickOptimizer_gen0] | split)

@[simp] theorem optimizeKprobe_gen1 (s : OptSystemState) :
    (optimizeKprobe s).gen1 = s.gen1 := by
  unfold optimizeKprobe; repeat (first | rfl | simp only [kickOptimizer_gen1] | split)

@[simp] theorem optimizeKprobe_sibling (s : OptSystemState) :
    (optimizeKprobe s).sibling = s.sibling := by
  unfold optimizeKprobe; repeat (first | rfl | simp only [kickOptimizer_sibling] | split)

@[simp] theorem optimizeKprobe_allocated (s : OptSystemState) :
    (optimizeKprobe s).probe.allocated = s.probe.allocated := by
  unfold optimizeKprobe; repeat (first | rfl | simp only [kickOptimizer_probe] | split)

@[simp] theorem optimizeKprobe_hashed (s : OptSystemState) :
    (optimizeKprobe s).probe.hashed = s.probe.hashed := by
  unfold optimizeKprobe; repeat (first | rfl | simp only [kickOptimizer_probe] | split)

@[simp] theorem optimizeKprobe_flagDisabled (s : OptSystemState) :
    (optimizeKprobe s).probe.flagDisabled = s.probe.flagDisabled := by
  unfold optimizeKprobe; repeat (first | rfl | simp only [kickOptimizer_probe] | split)

@[simp] theorem optimizeKprobe_flagGone (s : OptSystemState) :
    (optimizeKprobe s).probe.flagGone = s.probe.flagGone := by
  unfold optimizeKprobe; repeat (first | rfl | simp only [kickOptimizer_probe] | split)

@[simp] theorem optimizeKprobe_hasPost (s : OptSystemState) :
    (optimizeKprobe s).probe.hasPost = s.probe.hasPost := by
  unfold optimizeKprobe; repeat (first | rfl | simp only [kickOptimizer_probe] | split)

@[simp] theorem optimizeKprobe_child0 (s : OptSystemState) :
    (optimizeKprobe s).probe.child0 = s.probe.child0 := by
  unfold optimizeKprobe; repeat (first | rfl | simp only [kickOptimizer_probe] | split)

@[simp] theorem optimizeKprobe_child1 (s : OptSystemState) :
    (optimizeKprobe s).probe.child1 = s.probe.child1 := by
  unfold optimizeKprobe; repeat (first | rfl | simp only [kickOptimizer_probe] | split)

private theorem unoptimizeKprobe_prop (v : ModelVersion) (s : OptSystemState) (force : Bool)
    (P : OptSystemState → Prop)
    (hid : P s)
    (hkick : ∀ x, P x → P (kickOptimizer x))
    (hdis : ∀ x, P x → P (archDisarmKprobe x))
    (hun : ∀ x, P x → P (archUnoptimizeOne x))
    (hupd : ∀ (x : OptSystemState) (h fo : Bool) (q : ProbeQueue),
      P x → P { x with probe := { x.probe with hashed := h, flagOptimized := fo, queue := q } }) :
    P (unoptimizeKprobe v s force) := by
  unfold unoptimizeKprobe
  split
  · exact hid
  · cases s.probe.queue with
    | unoptimizing _ =>
      dsimp only
      split
      · have hs1 := hun s hid
        have hs2 : P { archUnoptimizeOne s with
            probe := { (archUnoptimizeOne s).probe with flagOptimized := false } } :=
          hupd _ _ false _ hs1
        cases v with
        | preFixes =>
          dsimp only
          by_cases hc : (kprobeDisabled { (archUnoptimizeOne s).probe with flagOptimized := false } &&
                         !kprobeGone { (archUnoptimizeOne s).probe with flagOptimized := false }) = true
          · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
            simp only [hc, ↓reduceIte]
            have hs3 := hdis _ hs2
            split
            · exact hkick _ (hupd _ false _ (.freeing _) hs3)
            · exact hkick _ (hupd _ _ _ (.cooling _) hs3)
          · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
            simp only [hc, Bool.false_eq_true, ↓reduceIte]
            split
            · exact hkick _ (hupd _ false false (.freeing _) hs1)
            · exact hkick _ (hupd _ _ false (.cooling _) hs1)
        | currentHead | verifiedFix =>
          dsimp only
          by_cases hc : ((kprobeDisabled { (archUnoptimizeOne s).probe with flagOptimized := false } ||
                          (archUnoptimizeOne s).allDisarmed) &&
                         !kprobeGone { (archUnoptimizeOne s).probe with flagOptimized := false }) = true
          · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
            simp only [hc, ↓reduceIte]
            have hs3 := hdis _ hs2
            split
            · exact hkick _ (hupd _ false _ (.freeing _) hs3)
            · exact hkick _ (hupd _ _ _ (.cooling _) hs3)
          · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
            simp only [hc, Bool.false_eq_true, ↓reduceIte]
            split
            · exact hkick _ (hupd _ false false (.freeing _) hs1)
            · exact hkick _ (hupd _ _ false (.cooling _) hs1)
      · exact hid
    | cooling _ =>
      dsimp only
      split
      · by_cases hg : (!kprobeGone s.probe) = true
        · simp only [kprobeGone_def] at hg ⊢
          simp only [hg, ↓reduceIte]
          exact hkick _ (hupd _ false _ (.freeing _) (hdis s hid))
        · simp only [kprobeGone_def] at hg ⊢
          simp only [hg, Bool.false_eq_true, ↓reduceIte]
          exact hkick _ (hupd _ false _ (.freeing _) hid)
      · split
        · exact hdis s hid
        · exact hid
    | optimizing _ =>
      dsimp only
      cases v with
      | preFixes =>
        exact hupd s s.probe.hashed false .none hid
      | currentHead =>
        exact hkick _ (hupd s s.probe.hashed false (.cooling _) hid)
      | verifiedFix =>
        have hs1 := hupd s s.probe.hashed false s.probe.queue hid
        by_cases hc : ((kprobeDisabled { s.probe with flagOptimized := false } || s.allDisarmed) &&
                       !kprobeGone { s.probe with flagOptimized := false }) = true
        · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
          simp only [hc, ↓reduceIte]
          have hs2 := hdis _ hs1
          split
          · exact hkick _ (hupd _ false _ (.freeing _) hs2)
          · exact hkick _ (hupd _ _ _ (.cooling _) hs2)
        · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
          simp only [hc, Bool.false_eq_true, ↓reduceIte]
          split
          · exact hkick _ (hupd _ false false (.freeing _) hid)
          · exact hkick _ (hupd _ _ false (.cooling _) hid)
    | freeing _ => exact hid
    | none =>
      dsimp only
      split
      · exact hid
      · split
        · have hs1 := hun s hid
          have hs2 : P { archUnoptimizeOne s with
              probe := { (archUnoptimizeOne s).probe with flagOptimized := false } } :=
            hupd _ _ false _ hs1
          cases v with
          | preFixes => exact hs2
          | currentHead =>
            exact hkick _ (hupd _ _ false (.cooling _) hs1)
          | verifiedFix =>
            by_cases hc : ((kprobeDisabled { (archUnoptimizeOne s).probe with flagOptimized := false } ||
                            (archUnoptimizeOne s).allDisarmed) &&
                           !kprobeGone { (archUnoptimizeOne s).probe with flagOptimized := false }) = true
            · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
              simp only [hc, ↓reduceIte]
              exact hkick _ (hupd _ _ _ (.cooling _) (hdis _ hs2))
            · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
              simp only [hc, Bool.false_eq_true, ↓reduceIte]
              exact hkick _ (hupd _ _ false (.cooling _) hs1)
        · exact hkick _ (hupd s s.probe.hashed s.probe.flagOptimized (.unoptimizing s.curGen) hid)

@[simp] theorem unoptimizeKprobe_allowOptimization (v : ModelVersion) (s : OptSystemState)
    (force : Bool) :
    (unoptimizeKprobe v s force).allowOptimization = s.allowOptimization := by
  apply unoptimizeKprobe_prop v s force (fun x => x.allowOptimization = s.allowOptimization) rfl
  · intro x hx; simp [hx]
  · intro x hx; unfold archDisarmKprobe; split <;> exact hx
  · intro x hx; exact hx
  · intro x _ _ _ hx; exact hx

@[simp] theorem unoptimizeKprobe_allDisarmed (v : ModelVersion) (s : OptSystemState)
    (force : Bool) :
    (unoptimizeKprobe v s force).allDisarmed = s.allDisarmed := by
  apply unoptimizeKprobe_prop v s force (fun x => x.allDisarmed = s.allDisarmed) rfl
  · intro x hx; simp [hx]
  · intro x hx; unfold archDisarmKprobe; split <;> exact hx
  · intro x hx; exact hx
  · intro x _ _ _ hx; exact hx

@[simp] theorem unoptimizeKprobe_curGen (v : ModelVersion) (s : OptSystemState)
    (force : Bool) :
    (unoptimizeKprobe v s force).curGen = s.curGen := by
  apply unoptimizeKprobe_prop v s force (fun x => x.curGen = s.curGen) rfl
  · intro x hx; simp [hx]
  · intro x hx; unfold archDisarmKprobe; split <;> exact hx
  · intro x hx; exact hx
  · intro x _ _ _ hx; exact hx

@[simp] theorem unoptimizeKprobe_gen0 (v : ModelVersion) (s : OptSystemState)
    (force : Bool) :
    (unoptimizeKprobe v s force).gen0 = s.gen0 := by
  apply unoptimizeKprobe_prop v s force (fun x => x.gen0 = s.gen0) rfl
  · intro x hx; simp [hx]
  · intro x hx; unfold archDisarmKprobe; split <;> exact hx
  · intro x hx; exact hx
  · intro x _ _ _ hx; exact hx

@[simp] theorem unoptimizeKprobe_gen1 (v : ModelVersion) (s : OptSystemState)
    (force : Bool) :
    (unoptimizeKprobe v s force).gen1 = s.gen1 := by
  apply unoptimizeKprobe_prop v s force (fun x => x.gen1 = s.gen1) rfl
  · intro x hx; simp [hx]
  · intro x hx; unfold archDisarmKprobe; split <;> exact hx
  · intro x hx; exact hx
  · intro x _ _ _ hx; exact hx

@[simp] theorem unoptimizeKprobe_sibling (v : ModelVersion) (s : OptSystemState)
    (force : Bool) :
    (unoptimizeKprobe v s force).sibling = s.sibling := by
  apply unoptimizeKprobe_prop v s force (fun x => x.sibling = s.sibling) rfl
  · intro x hx; simp [hx]
  · intro x hx; unfold archDisarmKprobe; split <;> exact hx
  · intro x hx; exact hx
  · intro x _ _ _ hx; exact hx

@[simp] theorem unoptimizeKprobe_allocated (v : ModelVersion) (s : OptSystemState)
    (force : Bool) :
    (unoptimizeKprobe v s force).probe.allocated = s.probe.allocated := by
  apply unoptimizeKprobe_prop v s force (fun x => x.probe.allocated = s.probe.allocated) rfl
  · intro x hx; simp [hx]
  · intro x hx; unfold archDisarmKprobe; split <;> exact hx
  · intro x hx; exact hx
  · intro x _ _ _ hx; exact hx

@[simp] theorem unoptimizeKprobe_optReady (v : ModelVersion) (s : OptSystemState)
    (force : Bool) :
    (unoptimizeKprobe v s force).probe.optReady = s.probe.optReady := by
  apply unoptimizeKprobe_prop v s force (fun x => x.probe.optReady = s.probe.optReady) rfl
  · intro x hx; simp [hx]
  · intro x hx; unfold archDisarmKprobe; split <;> exact hx
  · intro x hx; exact hx
  · intro x _ _ _ hx; exact hx

@[simp] theorem unoptimizeKprobe_flagDisabled (v : ModelVersion) (s : OptSystemState)
    (force : Bool) :
    (unoptimizeKprobe v s force).probe.flagDisabled = s.probe.flagDisabled := by
  apply unoptimizeKprobe_prop v s force (fun x => x.probe.flagDisabled = s.probe.flagDisabled) rfl
  · intro x hx; simp [hx]
  · intro x hx; unfold archDisarmKprobe; split <;> exact hx
  · intro x hx; exact hx
  · intro x _ _ _ hx; exact hx

@[simp] theorem unoptimizeKprobe_flagGone (v : ModelVersion) (s : OptSystemState)
    (force : Bool) :
    (unoptimizeKprobe v s force).probe.flagGone = s.probe.flagGone := by
  apply unoptimizeKprobe_prop v s force (fun x => x.probe.flagGone = s.probe.flagGone) rfl
  · intro x hx; simp [hx]
  · intro x hx; unfold archDisarmKprobe; split <;> exact hx
  · intro x hx; exact hx
  · intro x _ _ _ hx; exact hx

@[simp] theorem unoptimizeKprobe_hasPost (v : ModelVersion) (s : OptSystemState)
    (force : Bool) :
    (unoptimizeKprobe v s force).probe.hasPost = s.probe.hasPost := by
  apply unoptimizeKprobe_prop v s force (fun x => x.probe.hasPost = s.probe.hasPost) rfl
  · intro x hx; simp [hx]
  · intro x hx; unfold archDisarmKprobe; split <;> exact hx
  · intro x hx; exact hx
  · intro x _ _ _ hx; exact hx

@[simp] theorem unoptimizeKprobe_child0 (v : ModelVersion) (s : OptSystemState)
    (force : Bool) :
    (unoptimizeKprobe v s force).probe.child0 = s.probe.child0 := by
  apply unoptimizeKprobe_prop v s force (fun x => x.probe.child0 = s.probe.child0) rfl
  · intro x hx; simp [hx]
  · intro x hx; unfold archDisarmKprobe; split <;> exact hx
  · intro x hx; exact hx
  · intro x _ _ _ hx; exact hx

@[simp] theorem unoptimizeKprobe_child1 (v : ModelVersion) (s : OptSystemState)
    (force : Bool) :
    (unoptimizeKprobe v s force).probe.child1 = s.probe.child1 := by
  apply unoptimizeKprobe_prop v s force (fun x => x.probe.child1 = s.probe.child1) rfl
  · intro x hx; simp [hx]
  · intro x hx; unfold archDisarmKprobe; split <;> exact hx
  · intro x hx; exact hx
  · intro x _ _ _ hx; exact hx

@[simp] theorem armAggrKprobe_sibling (v : ModelVersion) (s : OptSystemState) :
    (armAggrKprobe v s).sibling = s.sibling := by
  unfold armAggrKprobe archArmKprobe
  cases v <;> dsimp only <;>
    repeat (first | rfl | simp only [optimizeKprobe_sibling, unoptimizeKprobe_sibling] | split)

@[simp] theorem armAggrKprobe_allDisarmed (v : ModelVersion) (s : OptSystemState) :
    (armAggrKprobe v s).allDisarmed = s.allDisarmed := by
  unfold armAggrKprobe archArmKprobe
  cases v <;> dsimp only <;>
    repeat (first | rfl | simp only [optimizeKprobe_allDisarmed, unoptimizeKprobe_allDisarmed] | split)

@[simp] theorem disarmAggrKprobe_sibling (v : ModelVersion) (s : OptSystemState) :
    (disarmAggrKprobe v s).sibling = s.sibling := by
  unfold disarmAggrKprobe archDisarmKprobe
  repeat (first | rfl | simp only [unoptimizeKprobe_sibling] | split)

@[simp] theorem disarmAggrKprobe_allDisarmed (v : ModelVersion) (s : OptSystemState) :
    (disarmAggrKprobe v s).allDisarmed = s.allDisarmed := by
  unfold disarmAggrKprobe archDisarmKprobe
  repeat (first | rfl | simp only [unoptimizeKprobe_allDisarmed] | split)

theorem siblingDisarmed_not_enabled_true {sib : SiblingState}
    (hs : siblingDisarmed sib = true) : sib ≠ .enabled true := by
  intro heq; rw [heq] at hs; simp [siblingDisarmed] at hs

theorem probe_not_brokenJmp {s : OptSystemState} (h : OptWellFormed s) :
    s.probe.text ≠ .brokenJmp := by
  have hp := h.probeWF
  unfold ProbeWF at hp
  by_cases hall : s.probe.allocated = true
  · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
    rcases hp with ⟨_, _, _, hrest⟩
    by_cases hng : s.probe.flagGone = true
    · simp only [hng, ↓reduceIte] at hrest
      rw [hrest.2.1]; decide
    · have hngF : s.probe.flagGone = false := Bool.eq_false_iff.mpr hng
      simp only [hngF, Bool.false_eq_true, ↓reduceIte] at hrest
      rcases hrest with ⟨_, _, hq⟩
      unfold queueActiveWF at hq
      cases hqq : s.probe.queue <;> rw [hqq] at hq
      · by_cases ho : s.probe.flagOptimized = true
        · simp only [ho, ↓reduceIte] at hq; rw [hq.1]; decide
        · have hoF := Bool.eq_false_iff.mpr ho
          simp only [hoF, Bool.false_eq_true, ↓reduceIte] at hq
          rw [hq.2]; cases (s.probe.flagDisabled || s.allDisarmed) <;> decide
      · rw [hq.2.2.2.1]; decide
      · rw [hq.2.2.2.1]; decide
      · rw [hq.2.2.2.1]; cases (s.probe.flagDisabled || s.allDisarmed) <;> decide
      · rw [hq.2.2.2.2.1]; decide
  · have hallF := Bool.eq_false_iff.mpr hall
    simp only [hallF, Bool.not_false, ↓reduceIte] at hp
    rw [hp]; decide

-- ============================================================================
-- Core Building-Block Preservation Lemmas (`optimizeKprobe`, `unoptimizeKprobe`)
-- ============================================================================

theorem optimizeKprobe_preserves_wf {s : OptSystemState} (h : OptWellFormed s) :
    OptWellFormed (optimizeKprobe s) := by
  unfold optimizeKprobe
  by_cases h1 : (!kprobeOptready s.probe || !s.allowOptimization ||
                 kprobeDisabled s.probe || s.allDisarmed) = true
  · simp only [h1, ↓reduceIte]; exact h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hcond : kprobeOptready s.probe = true ∧ s.allowOptimization = true ∧
                 kprobeDisabled s.probe = false ∧ s.allDisarmed = false := by
      revert h1
      cases kprobeOptready s.probe <;> cases s.allowOptimization <;>
        cases kprobeDisabled s.probe <;> cases s.allDisarmed <;> simp
    rcases hcond with ⟨hoptr, hallow, hkdis, halldis⟩
    have hall : s.probe.allocated = true := by simp at hoptr; exact hoptr.1
    have hoptReady : s.probe.optReady = true := by simp at hoptr; exact hoptr.2
    have hfdis : s.probe.flagDisabled = false := by simp at hkdis; exact hkdis.1
    have hng : s.probe.flagGone = false := by simp at hkdis; exact hkdis.2
    by_cases hpost : s.probe.hasPost = true
    · simp only [hpost, ↓reduceIte]; exact h
    · have hpostF := Bool.eq_false_iff.mpr hpost
      by_cases harch : (!archCheckOptimized s) = true
      · simp only [hpostF, Bool.false_eq_true, ↓reduceIte, harch]; exact h
      · have harchT : siblingDisarmed s.sibling = true := by
          unfold archCheckOptimized at harch
          revert harch; cases siblingDisarmed s.sibling <;> simp
        have harchF : (!archCheckOptimized s) = false := by simp [archCheckOptimized, harchT]
        simp only [hpost, ↓reduceIte, harchF, Bool.false_eq_true]
        have hp := h.probeWF
        unfold ProbeWF at hp
        simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng] at hp
        rcases hp with ⟨hhash, hrt, hro, hpostEq, hchildDis, hq⟩
        unfold queueActiveWF at hq
        have hne : (s.probe.child0.isNone && s.probe.child1.isNone) = false := by
          cases hle : (s.probe.child0.isNone && s.probe.child1.isNone) with
          | false => rfl
          | true => simp [hle, hfdis] at hchildDis
        by_cases hfopt : s.probe.flagOptimized = true
        · simp only [hfopt, ↓reduceIte]
          by_cases hqu : queuedUnopt s.probe = true
          · simp only [hqu, ↓reduceIte]
            apply wf_update_probe h
            cases hqq : s.probe.queue <;> simp [hqq] at hqu
            rw [hqq] at hq
            have hhashT : s.probe.hashed = true := by simp [hqq] at hhash; exact hhash
            unfold ProbeWF
            simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng]
            refine ⟨by simp [hhashT], hrt, hro, by simpa [← hpostF] using hpostEq, ?_, ?_⟩
            · simp [hne] at hchildDis ⊢; exact hchildDis
            · simp [queueActiveWF, hq.2.2.2.1, hoptReady, hfdis, halldis, hallow, harchT]
          · have hquF := Bool.eq_false_iff.mpr hqu
            simp only [hquF, Bool.false_eq_true, ↓reduceIte]; exact h
        · have hfoptF := Bool.eq_false_iff.mpr hfopt
          simp only [hfoptF, Bool.false_eq_true, ↓reduceIte]
          by_cases hqc : queuedCooling s.probe = true
          · simp only [hqc, ↓reduceIte]; exact h
          · have hqcF := Bool.eq_false_iff.mpr hqc
            simp only [hqcF, Bool.false_eq_true, ↓reduceIte]
            cases hqq : s.probe.queue with
            | optimizing g =>
              rw [hqq] at hq; simp [hfoptF] at hq
            | unoptimizing g =>
              rw [hqq] at hq; simp [hfoptF] at hq
            | cooling g =>
              simp [hqq] at hqcF
            | freeing g =>
              rw [hqq] at hq; simp [hfdis] at hq
            | none =>
              have hcondF : (ProbeQueue.none != ProbeQueue.none && !queuedFreeing s.probe) = false := by
                simp
              simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
              apply kickOptimizer_preserves_wf
              apply wf_update_probe h
              rw [hqq] at hq
              have hhashT : s.probe.hashed = true := by simp [hqq] at hhash; exact hhash
              simp only [hfoptF, Bool.false_eq_true, ↓reduceIte, hfdis, halldis, Bool.or_self] at hq
              unfold ProbeWF
              simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng]
              refine ⟨by simp [hhashT], hrt, hro, by simpa [← hpostF] using hpostEq, ?_, ?_⟩
              · simp [hne] at hchildDis ⊢; exact hchildDis
              · simp [queueActiveWF, genValidProp_curGen, hoptReady, hq.2, hfdis, halldis,
                  hallow, harchT, readerDrainedByGen_curGen h]

theorem unoptimizeKprobe_preserves_wf {s : OptSystemState} (h : OptWellFormed s) (force : Bool) :
    OptWellFormed (unoptimizeKprobe .verifiedFix s force) := by
  unfold unoptimizeKprobe
  by_cases hguard : (!s.probe.allocated || kprobeDisarmed s.probe) = true
  · simp only [hguard, ↓reduceIte]; exact h
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hall : s.probe.allocated = true := by
      revert hguard; cases s.probe.allocated <;> simp
    have hndis : kprobeDisarmed s.probe = false := by
      revert hguard; simp [hall]
    have hp := h.probeWF
    unfold ProbeWF at hp
    simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
    rcases hp with ⟨hhash, hrt, hro, hrest⟩
    by_cases hgone : s.probe.flagGone = true
    · simp only [hgone, ↓reduceIte] at hrest
      rcases hrest with ⟨_, _, _, _, _, hqg⟩
      rcases hqg with ⟨hqn, _⟩ | ⟨g, hqf, _, _⟩
      · exfalso; simp [hgone, hqn] at hndis
      · rw [hqf]; dsimp only; exact h
    · have hng : s.probe.flagGone = false := Bool.eq_false_iff.mpr hgone
      simp only [hng, Bool.false_eq_true, ↓reduceIte] at hrest
      rcases hrest with ⟨hpostEq, hchildDis, hq⟩
      unfold queueActiveWF at hq
      cases hqq : s.probe.queue with
      | freeing g =>
        exact h
      | unoptimizing g =>
        rw [hqq] at hq
        have hhashT : s.probe.hashed = true := by simp [hqq] at hhash; exact hhash
        cases force with
        | false => dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact h
        | true =>
          dsimp only
          simp only [↓reduceIte, archUnoptimizeOne]
          by_cases hdis : (s.probe.flagDisabled || s.allDisarmed) = true
          · have hfdisFromDis : s.probe.flagDisabled = true := by
              dsimp only at hq; rw [hq.2.2.2.2.1, Bool.or_false] at hdis; exact hdis
            have hdisCond : ((kprobeDisabled { s.probe with text := .int3, flagOptimized := false } ||
                              s.allDisarmed) &&
                             !kprobeGone { s.probe with text := .int3, flagOptimized := false }) = true := by
              simp [hfdisFromDis, hng]
            simp only [hdisCond, ↓reduceIte, archDisarmKprobe]
            have htxt : (TextState.int3 == .jmp32 || TextState.int3 == .brokenJmp) = false := rfl
            simp only [htxt, Bool.false_eq_true, ↓reduceIte]
            by_cases hun : (s.probe.flagDisabled && (s.probe.child0.isNone && s.probe.child1.isNone)) = true
            · have hfdis : s.probe.flagDisabled = true := hfdisFromDis
              have hle : (s.probe.child0.isNone && s.probe.child1.isNone) = true := by
                revert hun; cases s.probe.child0 <;> cases s.probe.child1 <;> simp [hfdis]
              have hkunused : kprobeUnused { s.probe with flagOptimized := false, text := .orig } = true := by
                simp [hall, hng, hfdis, hle]
              simp only [hkunused, ↓reduceIte]
              apply kickOptimizer_preserves_wf
              apply wf_update_probe h
              unfold ProbeWF
              simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng]
              refine ⟨by simp, hrt, hro, hpostEq, ?_, ?_⟩
              · simp [hle, hfdis]
              · simp [queueActiveWF, genValidProp_curGen, hle, hfdis, readerDrainedByGen_curGen h]
            · have hunF := Bool.eq_false_iff.mpr hun
              have hkunusedF : kprobeUnused { s.probe with flagOptimized := false, text := .orig } = false := by
                simpa [hall, hng] using hunF
              simp only [hkunusedF, Bool.false_eq_true, ↓reduceIte]
              have hleF : (s.probe.child0.isNone && s.probe.child1.isNone) = false := by
                cases hle : (s.probe.child0.isNone && s.probe.child1.isNone) with
                | false => rfl
                | true =>
                  rw [hle] at hchildDis; simp at hchildDis
                  rw [hchildDis.1, hle] at hunF; simp at hunF
              apply kickOptimizer_preserves_wf
              apply wf_update_probe h
              unfold ProbeWF
              simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng]
              refine ⟨by simp [hhashT], hrt, hro, hpostEq, ?_, ?_⟩
              · simp [hleF] at hchildDis ⊢; exact hchildDis
              · simp [queueActiveWF, genValidProp_curGen, hq.2.2.1, hfdisFromDis, readerDrainedByGen_curGen h]
          · have hdisF := Bool.eq_false_iff.mpr hdis
            have hfdisF : s.probe.flagDisabled = false := by
              revert hdisF; cases s.probe.flagDisabled <;> simp
            have halldisF : s.allDisarmed = false := by
              revert hdisF; simp [hfdisF]
            have hdisCond : ((kprobeDisabled { s.probe with text := .int3, flagOptimized := false } ||
                              s.allDisarmed) &&
                             !kprobeGone { s.probe with text := .int3, flagOptimized := false }) = false := by
              simp [hfdisF, hng, halldisF]
            have hleF : (s.probe.child0.isNone && s.probe.child1.isNone) = false := by
              cases hle : (s.probe.child0.isNone && s.probe.child1.isNone) with
              | false => rfl
              | true => rw [hle] at hchildDis; simp [hfdisF] at hchildDis
            simp only [hdisCond, Bool.false_eq_true, ↓reduceIte]
            have hkunusedF : kprobeUnused { s.probe with text := .int3, flagOptimized := false } = false := by
              simp [hfdisF, hng]
            simp only [hkunusedF, Bool.false_eq_true, ↓reduceIte]
            apply kickOptimizer_preserves_wf
            apply wf_update_probe h
            unfold ProbeWF
            simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng]
            refine ⟨by simp [hhashT], hrt, hro, hpostEq, ?_, ?_⟩
            · simp [hleF] at hchildDis ⊢; exact hchildDis
            · simp [queueActiveWF, genValidProp_curGen, hq.2.2.1, hdisF,
                readerDrainedByGen_curGen h]
      | cooling g =>
        rw [hqq] at hq
        dsimp only at hq ⊢
        have hhashT : s.probe.hashed = true := by simp [hqq] at hhash; exact hhash
        have hnotJmp : (s.probe.text == .jmp32 || s.probe.text == .brokenJmp) = false := by
          rw [hq.2.2.2.1]; cases (s.probe.flagDisabled || s.allDisarmed) <;> rfl
        by_cases hc1 : (force && kprobeUnused s.probe) = true
        · simp only [hc1, ↓reduceIte]
          have hgF : (!kprobeGone s.probe) = true := by simp [hng]
          simp only [hgF, ↓reduceIte, archDisarmKprobe, hnotJmp, Bool.false_eq_true]
          have hun : kprobeUnused s.probe = true := by revert hc1; cases force <;> simp
          have hfdis : s.probe.flagDisabled = true := by
            simp [hall, hng] at hun; exact hun.1
          have hle : (s.probe.child0.isNone && s.probe.child1.isNone) = true := by
            simp [hall, hng, hfdis] at hun
            simp [hun.1, hun.2]
          apply kickOptimizer_preserves_wf
          apply wf_update_probe h
          unfold ProbeWF
          simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng]
          refine ⟨by simp, hrt, hro, hpostEq, ?_, ?_⟩
          · simp [hle, hfdis]
          · simp [queueActiveWF, genValidProp_curGen, hle, hfdis, hq.2.1, readerDrainedByGen_curGen h]
        · have hc1F := Bool.eq_false_iff.mpr hc1
          simp only [hc1F, Bool.false_eq_true, ↓reduceIte]
          by_cases hc2 : (ModelVersion.verifiedFix == .verifiedFix && force &&
                          s.allDisarmed && !kprobeGone s.probe) = true
          · simp only [hc2, ↓reduceIte, archDisarmKprobe, hnotJmp, Bool.false_eq_true]
            have halldisT : s.allDisarmed = true := by
              revert hc2; cases force <;> cases s.allDisarmed <;> simp
            apply wf_update_probe h
            unfold ProbeWF
            simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng]
            refine ⟨by simp [hqq, hhashT], hrt, hro, hpostEq, ?_, ?_⟩
            · exact hchildDis
            · simp [queueActiveWF, hqq, hq.1, hq.2.1, hq.2.2.1, halldisT, hq.2.2.2.2]
          · have hc2F := Bool.eq_false_iff.mpr hc2
            simp only [hc2F, Bool.false_eq_true, ↓reduceIte]; exact h
      | optimizing g =>
        rw [hqq] at hq
        dsimp only at hq ⊢
        have hhashT : s.probe.hashed = true := by simp [hqq] at hhash; exact hhash
        rcases hq with ⟨_, _, hoptr, htxt, hfdis, halldis, _, _, _, _⟩
        have hleF : (s.probe.child0.isNone && s.probe.child1.isNone) = false := by
          cases hle : (s.probe.child0.isNone && s.probe.child1.isNone) with
          | false => rfl
          | true => rw [hle] at hchildDis; simp [hfdis] at hchildDis
        split
        · rename_i hc; exfalso; simp [hfdis, hng, halldis] at hc
        · split
          · rename_i hc; exfalso; simp [hfdis, hng] at hc
          · apply kickOptimizer_preserves_wf
            apply wf_update_probe h
            unfold ProbeWF
            simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng]
            refine ⟨by simp [hhashT], hrt, hro, hpostEq, ?_, ?_⟩
            · simp [hleF] at hchildDis ⊢; exact hchildDis
            · simp [queueActiveWF, genValidProp_curGen, hoptr, htxt, hfdis, halldis,
                readerDrainedByGen_curGen h]
      | none =>
        rw [hqq] at hq
        dsimp only at hq ⊢
        have hhashT : s.probe.hashed = true := by simp [hqq] at hhash; exact hhash
        by_cases hfopt : s.probe.flagOptimized = true
        · simp only [hfopt, ↓reduceIte] at hq
          rcases hq with ⟨htxt, hoptr, hfdis, halldis, _, _, hsibDis⟩
          have hleF : (s.probe.child0.isNone && s.probe.child1.isNone) = false := by
            cases hle : (s.probe.child0.isNone && s.probe.child1.isNone) with
            | false => rfl
            | true => rw [hle] at hchildDis; simp [hfdis] at hchildDis
          have hnfopt : (!s.probe.flagOptimized) = false := by simp [hfopt]
          simp only [hnfopt, Bool.false_eq_true, ↓reduceIte]
          cases force with
          | true =>
            simp only [↓reduceIte, archUnoptimizeOne]
            have hdisCond : ((kprobeDisabled { s.probe with text := .int3, flagOptimized := false } ||
                              s.allDisarmed) &&
                             !kprobeGone { s.probe with text := .int3, flagOptimized := false }) = false := by
              simp [hfdis, hng, halldis]
            simp only [hdisCond, Bool.false_eq_true, ↓reduceIte]
            apply kickOptimizer_preserves_wf
            apply wf_update_probe h
            unfold ProbeWF
            simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng]
            refine ⟨by simp [hhashT], hrt, hro, hpostEq, ?_, ?_⟩
            · simp [hleF] at hchildDis ⊢; exact hchildDis
            · simp [queueActiveWF, genValidProp_curGen, hoptr, hfdis, halldis,
                readerDrainedByGen_curGen h]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            apply kickOptimizer_preserves_wf
            apply wf_update_probe h
            unfold ProbeWF
            simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng]
            refine ⟨by simp [hhashT], hrt, hro, hpostEq, ?_, ?_⟩
            · simp [hleF] at hchildDis ⊢; exact hchildDis
            · simp [queueActiveWF, hfopt, hoptr, htxt, halldis,
                siblingDisarmed_not_enabled_true hsibDis]
        · have hfoptF := Bool.eq_false_iff.mpr hfopt
          have hnfopt : (!s.probe.flagOptimized) = true := by simp [hfoptF]
          simp only [hnfopt, ↓reduceIte]; exact h

-- ============================================================================
-- Direct Action Preservation Lemmas (`cpuExecProbe`, `rcuTasksComplete`, `killModule`, `setAllowOptimization`)
-- ============================================================================

theorem cpuExecProbe_preserves_wf {s : OptSystemState} (h : OptWellFormed s) :
    OptWellFormed (cpuExecProbe s) := by
  unfold cpuExecProbe
  by_cases hg : (!s.probe.allocated || s.probe.flagGone) = true
  · simp only [hg, ↓reduceIte]; exact h
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    have hall : s.probe.allocated = true := by revert hg; cases s.probe.allocated <;> simp
    have hng : s.probe.flagGone = false := by revert hg; simp [hall]
    apply wf_update_probe h
    have hp := h.probeWF
    unfold ProbeWF at hp ⊢
    simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng] at hp ⊢
    rcases hp with ⟨hhash, hrt, hro, hpostEq, hchildDis, hq⟩
    have hrt' : readerValidProp s.gen0 s.gen1
                  (if tailOpen s.probe then .active else s.probe.tailReaders) := by
      split
      · exact readerValidProp_active _ _
      · exact hrt
    have hro' : readerValidProp s.gen0 s.gen1
                  (if optinsnOpen s.probe then .active else s.probe.optinsnReaders) := by
      split
      · exact readerValidProp_active _ _
      · exact hro
    refine ⟨by simpa using hhash, hrt', hro', hpostEq, by simpa using hchildDis, ?_⟩
    unfold queueActiveWF at hq ⊢
    cases hqq : s.probe.queue <;> rw [hqq] at hq <;> dsimp only
    · by_cases hfopt : s.probe.flagOptimized = true
      · simp only [hfopt, ↓reduceIte] at hq ⊢; exact hq
      · have hfoptF := Bool.eq_false_iff.mpr hfopt
        simp only [hfoptF, Bool.false_eq_true, ↓reduceIte] at hq ⊢
        have hopenF : optinsnOpen s.probe = false := by
          unfold optinsnOpen
          rw [hq.2, hfoptF]
          cases (s.probe.flagDisabled || s.allDisarmed) <;> simp
        simp [hopenF, hq]
    · rcases hq with ⟨hgv, hfopt, hoptr, htxt, hfdis, halld, hallow, hnp, hsib, hdr⟩
      have htopenF : tailOpen s.probe = false := by
        unfold tailOpen; simp [htxt, hfopt]
      simp [htopenF, hgv, hfopt, hoptr, htxt, hfdis, halld, hallow, hnp, hsib, hdr]
    · exact hq
    · rcases hq with ⟨hgv, hfoptF, hoptr, htxt, hdr⟩
      have hopenF : optinsnOpen s.probe = false := by
        unfold optinsnOpen
        rw [htxt, hfoptF]
        cases (s.probe.flagDisabled || s.allDisarmed) <;> simp
      simp [hopenF, hgv, hfoptF, hoptr, htxt, hdr]
    · rcases hq with ⟨hgv, hle, hfdis, hfoptF, htxt, hdr⟩
      have hopenF : optinsnOpen s.probe = false := by
        unfold optinsnOpen; simp [htxt, hfoptF]
      simp [hopenF, hgv, hle, hfdis, hfoptF, htxt, hdr]

theorem rcuTasksComplete_preserves_wf {s : OptSystemState} (h : OptWellFormed s) (g : GenId) :
    OptWellFormed (rcuTasksComplete s g) := by
  unfold rcuTasksComplete
  by_cases hc : ((s.getGen g).inFlight && !(s.getGen g).ready) = true
  · simp only [hc, ↓reduceIte]
    have hinf : (getGenPair s.gen0 s.gen1 g).inFlight = true := by
      rw [getGen_eq_pair] at hc; revert hc; cases (getGenPair s.gen0 s.gen1 g).inFlight <;> simp
    have hnrdy : (getGenPair s.gen0 s.gen1 g).ready = false := by
      rw [getGen_eq_pair] at hc; revert hc; simp [hinf]
    have hneqCur : s.curGen ≠ g := by
      intro heq; rw [← heq, h.waitingRoomIdle] at hinf; contradiction
    let s1 := s.setGen g { s.getGen g with ready := true }
    have hpairSame : getGenPair s1.gen0 s1.gen1 g = { getGenPair s.gen0 s.gen1 g with ready := true } := by
      cases g <;> rfl
    have hpairNe (g' : GenId) (hne : g' ≠ g) :
        getGenPair s1.gen0 s1.gen1 g' = getGenPair s.gen0 s.gen1 g' := by
      cases g <;> cases g' <;> (try contradiction) <;> rfl
    have hg0 : s1.gen0.ready = true → s1.gen0.inFlight = true := by
      cases g with
      | g0 => intro _; simpa [s1, OptSystemState.setGen, getGenPair] using hinf
      | g1 => exact h.gen0Ready
    have hg1 : s1.gen1.ready = true → s1.gen1.inFlight = true := by
      cases g with
      | g0 => exact h.gen1Ready
      | g1 => intro _; simpa [s1, OptSystemState.setGen, getGenPair] using hinf
    have hs1Cur : s1.curGen = s.curGen := by cases g <;> rfl
    have hs1Probe : s1.probe = s.probe := by cases g <;> rfl
    have hs1Dis : s1.allDisarmed = s.allDisarmed := by cases g <;> rfl
    have hs1Allow : s1.allowOptimization = s.allowOptimization := by cases g <;> rfl
    have hs1Sib : s1.sibling = s.sibling := by cases g <;> rfl
    have hwait : (getGenPair s1.gen0 s1.gen1 s1.curGen).inFlight = false := by
      rw [hs1Cur, hpairNe _ hneqCur]; exact h.waitingRoomIdle
    have hgenVal (g' : GenId) :
        genValidProp s.curGen s1.gen0 s1.gen1 g' ↔ genValidProp s.curGen s.gen0 s.gen1 g' := by
      unfold genValidProp
      by_cases he : g' = g
      · subst he; simp [hpairSame, hinf]
      · rw [hpairNe _ he]
    have hsib : sibValidProp s1.allDisarmed s1.curGen s1.gen0 s1.gen1 s1.sibling := by
      have hs0 := h.sibWF
      rw [hs1Dis, hs1Cur, hs1Sib]
      unfold sibValidProp at hs0 ⊢
      cases hs : s.sibling <;> rw [hs] at hs0
      · trivial
      · exact hs0
      · trivial
      · dsimp only at hs0 ⊢; exact (hgenVal _).mpr hs0
    refine ⟨by cases g <;> exact h.noOptinsnUaf,
            by cases g <;> exact h.noTailOverwrite,
            by cases g <;> exact h.noCorruptText,
            hg0, hg1, hwait, hsib, ?_⟩
    dsimp only
    rw [hs1Probe, hs1Allow, hs1Dis, hs1Cur, hs1Sib]
    have hp := h.probeWF
    by_cases hall : s.probe.allocated = true
    · simp only [hall, ↓reduceIte]
      unfold ProbeWF at hp ⊢
      simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      rcases hp with ⟨hhash, hrt, hro, hrest⟩
      have hrdValid (r : ReaderState) (hrv : readerValidProp s.gen0 s.gen1 r) :
          readerValidProp s1.gen0 s1.gen1 (completeReader r g) := by
        intro g' hdr
        cases r with
        | clear | active => simp [completeReader] at hdr
        | draining gd =>
          unfold completeReader at hdr
          by_cases hgd : gd = g
          · simp [hgd] at hdr
          · simp [hgd] at hdr
            subst hdr
            rw [hpairNe _ hgd]
            exact hrv gd rfl
      have hdrainUpd (g' : GenId) (r : ReaderState) (hdr : readerDrainedByGen s.gen0 s.gen1 g' r) :
          readerDrainedByGen s1.gen0 s1.gen1 g' (completeReader r g) := by
        by_cases heq : g' = g
        · subst heq
          have hchoice := hdr.1 hinf hnrdy
          have hclr : completeReader r g' = .clear := by
            rcases hchoice with rfl | rfl <;> simp [completeReader]
          rw [hclr]
          exact ⟨fun _ _ => Or.inl rfl, fun _ => rfl⟩
        · have hrSame (hinf' : (getGenPair s.gen0 s.gen1 g').inFlight = true) :
              completeReader r g = r := by
            exfalso
            have hnb := not_both_gens_active h
            cases g <;> cases g' <;> (try contradiction)
            · dsimp [getGenPair] at hinf hinf'; simp [GenState.active, hinf, hinf'] at hnb
            · dsimp [getGenPair] at hinf hinf'; simp [GenState.active, hinf, hinf'] at hnb
          unfold readerDrainedByGen
          rw [hpairNe _ heq]
          refine ⟨fun hi hr => ?_, fun hr => ?_⟩
          · rw [hrSame hi]; exact hdr.1 hi hr
          · have hi := genReady_implies_inFlight h g' hr
            rw [hrSame hi]; exact hdr.2 hr
      refine ⟨by simpa using hhash, hrdValid _ hrt, hrdValid _ hro, ?_⟩
      by_cases hgone : s.probe.flagGone = true
      · simp only [hgone, ↓reduceIte] at hrest ⊢
        rcases hrest with ⟨hfo, htx, hhp, htr, hor, hqg⟩
        refine ⟨hfo, htx, hhp, by simp [htr, completeReader], by simp [hor, completeReader], ?_⟩
        rcases hqg with h1 | ⟨gf, hqf, hle, hgv⟩
        · exact Or.inl h1
        · exact Or.inr ⟨gf, hqf, hle, (hgenVal gf).mpr hgv⟩
      · have hng := Bool.eq_false_iff.mpr hgone
        simp only [hng, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
        rcases hrest with ⟨hpostEq, hchildDis, hq⟩
        refine ⟨hpostEq, hchildDis, ?_⟩
        unfold queueActiveWF at hq ⊢
        cases hqq : s.probe.queue <;> rw [hqq] at hq <;> dsimp only at hq ⊢
        · by_cases hfo : s.probe.flagOptimized = true
          · simp only [hfo, ↓reduceIte] at hq ⊢; exact hq
          · have hfoF := Bool.eq_false_iff.mpr hfo
            simp only [hfoF, Bool.false_eq_true, ↓reduceIte] at hq ⊢
            exact ⟨by simp [hq.1, completeReader], hq.2⟩
        · rcases hq with ⟨hgv, hfo, hop, htx, hfd, had, hal, hnp, hsb, hdr⟩
          exact ⟨(hgenVal _).mpr hgv,
                 hfo, hop, htx, hfd, had, hal, hnp, hsb, hdrainUpd _ _ hdr⟩
        · exact hq
        · rcases hq with ⟨hgv, hfo, hop, htx, hdr⟩
          exact ⟨(hgenVal _).mpr hgv, hfo, hop, htx, hdrainUpd _ _ hdr⟩
        · rcases hq with ⟨hgv, hle, hfd, hfo, htx, hdr⟩
          exact ⟨(hgenVal _).mpr hgv, hle, hfd, hfo, htx, hdrainUpd _ _ hdr⟩
    · have hallF := Bool.eq_false_iff.mpr hall
      simp only [hallF, Bool.false_eq_true, ↓reduceIte]
      unfold ProbeWF at hp ⊢
      simp only [hallF, Bool.not_false, ↓reduceIte] at hp ⊢
      exact hp
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact h

theorem killModule_preserves_wf {s : OptSystemState} (h : OptWellFormed s) :
    OptWellFormed (killModule s) := by
  unfold killModule
  by_cases hg1 : (!s.probe.allocated || !s.probe.hashed || s.probe.flagGone) = true
  · simp only [hg1, ↓reduceIte]; exact h
  · simp only [hg1, Bool.false_eq_true, ↓reduceIte]
    have hall : s.probe.allocated = true := by revert hg1; cases s.probe.allocated <;> simp
    have hhashT : s.probe.hashed = true := by revert hg1; cases s.probe.hashed <;> simp [hall]
    have hng : s.probe.flagGone = false := by revert hg1; simp [hall, hhashT]
    by_cases hg2 : (s.probe.tailReaders != .clear || s.probe.optinsnReaders != .clear ||
                    s.sibling != .unregistered) = true
    · simp only [hg2, ↓reduceIte]; exact h
    · simp only [hg2, Bool.false_eq_true, ↓reduceIte]
      have htrClr : s.probe.tailReaders = .clear := by
        revert hg2; cases s.probe.tailReaders <;> simp
      have horClr : s.probe.optinsnReaders = .clear := by
        revert hg2; cases s.probe.optinsnReaders <;> simp [htrClr]
      have hp := h.probeWF
      unfold ProbeWF at hp
      simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng] at hp
      rcases hp with ⟨hhashEq, _, _, _⟩
      have hnf : queuedFreeing s.probe = false := by
        rw [hhashT] at hhashEq; revert hhashEq; cases queuedFreeing s.probe <;> simp
      cases hqq : s.probe.queue with
      | freeing g => simp [hqq] at hnf
      | none =>
        have hneF : (ProbeQueue.none != ProbeQueue.none) = false := rfl
        simp only [hneF, Bool.false_eq_true, ↓reduceIte]
        apply wf_update_probe h
        unfold ProbeWF
        simp [hall, hhashT, htrClr, horClr, readerValidProp_clear]
      | optimizing g =>
        have hneT : (ProbeQueue.optimizing g != ProbeQueue.none) = true := rfl
        simp only [hneT, ↓reduceIte]
        by_cases hle : (s.probe.child0.isNone && s.probe.child1.isNone) = true
        · simp only [kprobeUnused_def, hall, Bool.or_true, hle, Bool.and_self, ↓reduceIte,
            queuedUnopt_def, queuedCooling_def, Bool.or_self, Bool.false_eq_true, queuedFreeing_def]
          apply wf_update_probe h
          unfold ProbeWF
          simp [hhashT, htrClr, horClr, readerValidProp_clear]
        · have hleF := Bool.eq_false_iff.mpr hle
          simp only [kprobeUnused_def, hall, Bool.or_true, hleF, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          apply wf_update_probe h
          unfold ProbeWF
          simp [hhashT, htrClr, horClr, readerValidProp_clear]
      | unoptimizing g =>
        have hneT : (ProbeQueue.unoptimizing g != ProbeQueue.none) = true := rfl
        simp only [hneT, ↓reduceIte]
        by_cases hle : (s.probe.child0.isNone && s.probe.child1.isNone) = true
        · simp only [kprobeUnused_def, hall, Bool.or_true, hle, Bool.and_self, ↓reduceIte,
            queuedUnopt_def, Bool.true_or]
          apply kickOptimizer_preserves_wf
          apply wf_update_probe h
          unfold ProbeWF
          simp [hle, htrClr, horClr, readerValidProp_clear, genValidProp_curGen]
        · have hleF := Bool.eq_false_iff.mpr hle
          simp only [kprobeUnused_def, hall, Bool.or_true, hleF, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          apply wf_update_probe h
          unfold ProbeWF
          simp [hhashT, htrClr, horClr, readerValidProp_clear]
      | cooling g =>
        have hneT : (ProbeQueue.cooling g != ProbeQueue.none) = true := rfl
        simp only [hneT, ↓reduceIte]
        by_cases hle : (s.probe.child0.isNone && s.probe.child1.isNone) = true
        · simp only [kprobeUnused_def, hall, Bool.or_true, hle, Bool.and_self, ↓reduceIte,
            queuedUnopt_def, queuedCooling_def, Bool.or_true]
          apply kickOptimizer_preserves_wf
          apply wf_update_probe h
          unfold ProbeWF
          simp [hle, htrClr, horClr, readerValidProp_clear, genValidProp_curGen]
        · have hleF := Bool.eq_false_iff.mpr hle
          simp only [kprobeUnused_def, hall, Bool.or_true, hleF, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          apply wf_update_probe h
          unfold ProbeWF
          simp [hhashT, htrClr, horClr, readerValidProp_clear]

private theorem wf_clear_allowOpt {s : OptSystemState} (h : OptWellFormed s)
    (hnotOpt : s.probe.allocated = true → s.probe.flagGone = false →
      (s.probe.queue = .none → s.probe.flagOptimized = false) ∧
      (∀ g, s.probe.queue ≠ .optimizing g)) :
    OptWellFormed { s with allowOptimization := false } := by
  refine ⟨h.noOptinsnUaf, h.noTailOverwrite, h.noCorruptText,
          h.gen0Ready, h.gen1Ready, h.waitingRoomIdle, h.sibWF, ?_⟩
  have hp := h.probeWF
  unfold ProbeWF at hp ⊢
  dsimp only
  by_cases hall : s.probe.allocated = true
  · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    rcases hp with ⟨hh, hrt, hro, hrest⟩
    refine ⟨hh, hrt, hro, ?_⟩
    by_cases hg : s.probe.flagGone = true
    · simp only [hg, ↓reduceIte] at hrest ⊢; exact hrest
    · have hgF := Bool.eq_false_iff.mpr hg
      simp only [hgF, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      rcases hrest with ⟨hpe, hcd, hq⟩
      refine ⟨hpe, hcd, ?_⟩
      have ⟨hn0, hn1⟩ := hnotOpt hall hgF
      unfold queueActiveWF at hq ⊢
      cases hqq : s.probe.queue <;> rw [hqq] at hq
      · have hfoF := hn0 hqq
        simpa [hfoF] using hq
      · exact False.elim (hn1 _ hqq)
      · exact hq
      · exact hq
      · exact hq
  · have hallF := Bool.eq_false_iff.mpr hall
    simp only [hallF, Bool.not_false, ↓reduceIte] at hp ⊢; exact hp

theorem setAllowOptimization_preserves_wf {s : OptSystemState} (h : OptWellFormed s)
    (allow : Bool) :
    OptWellFormed (setAllowOptimization .verifiedFix s allow) := by
  unfold setAllowOptimization
  cases allow with
  | true =>
    simp only [↓reduceIte]
    by_cases ha : s.allowOptimization = true
    · simp only [ha, ↓reduceIte]; exact h
    · have haF := Bool.eq_false_iff.mpr ha
      simp only [haF, Bool.false_eq_true, ↓reduceIte]
      have hs1 : OptWellFormed { s with allowOptimization := true } := by
        refine ⟨h.noOptinsnUaf, h.noTailOverwrite, h.noCorruptText,
                h.gen0Ready, h.gen1Ready, h.waitingRoomIdle, h.sibWF, ?_⟩
        have hp := h.probeWF
        unfold ProbeWF at hp ⊢
        dsimp only
        by_cases hall : s.probe.allocated = true
        · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp ⊢
          rcases hp with ⟨hh, hrt, hro, hrest⟩
          refine ⟨hh, hrt, hro, ?_⟩
          by_cases hg : s.probe.flagGone = true
          · simp only [hg, ↓reduceIte] at hrest ⊢; exact hrest
          · have hgF := Bool.eq_false_iff.mpr hg
            simp only [hgF, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
            rcases hrest with ⟨hpe, hcd, hq⟩
            refine ⟨hpe, hcd, ?_⟩
            unfold queueActiveWF at hq ⊢
            cases hqq : s.probe.queue <;> rw [hqq] at hq
            · by_cases hfo : s.probe.flagOptimized = true
              · simp [hfo, haF] at hq
              · have hfoF := Bool.eq_false_iff.mpr hfo
                simpa [hfoF] using hq
            · simp [haF] at hq
            · exact hq
            · exact hq
            · exact hq
        · have hallF := Bool.eq_false_iff.mpr hall
          simp only [hallF, Bool.not_false, ↓reduceIte] at hp ⊢; exact hp
      split
      · exact optimizeKprobe_preserves_wf hs1
      · exact hs1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases ha : (!s.allowOptimization) = true
    · simp only [ha, ↓reduceIte]; exact h
    · have haT : s.allowOptimization = true := by revert ha; cases s.allowOptimization <;> simp
      simp only [haT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hact : (s.probe.allocated && s.probe.hashed && !kprobeDisabled s.probe) = true
      · simp only [hact, ↓reduceIte]
        have hall : s.probe.allocated = true := by revert hact; cases s.probe.allocated <;> simp
        have hhashT : s.probe.hashed = true := by
          revert hact; cases s.probe.hashed <;> simp [hall]
        have hkdisF : kprobeDisabled s.probe = false := by
          revert hact; simp [hall, hhashT]
        have hfdisF : s.probe.flagDisabled = false := by simp at hkdisF; exact hkdisF.1
        have hngF : s.probe.flagGone = false := by simp at hkdisF; exact hkdisF.2
        have heq : unoptimizeKprobe .verifiedFix { s with allowOptimization := false } false =
                   { unoptimizeKprobe .verifiedFix s false with allowOptimization := false } := by
          unfold unoptimizeKprobe
          cases s with | mk ao ad cg g0 g1 ot p sib f1 f2 f3 =>
          dsimp only
          split
          · rfl
          · cases p.queue with
            | unoptimizing _ | cooling _ | freeing _ => rfl
            | optimizing _ =>
              dsimp only
              by_cases hsd : ((kprobeDisabled p || ad) && !kprobeGone p) = true
              · simp only [kprobeDisabled_def, kprobeGone_def] at hsd ⊢
                simp only [hsd, ↓reduceIte, Bool.false_and, Bool.false_eq_true]
                unfold archDisarmKprobe kickOptimizer
                dsimp only
                by_cases htxt : (p.text == .jmp32 || p.text == .brokenJmp) = true
                · simp only [htxt, ↓reduceIte]; cases ot <;> rfl
                · simp only [htxt, Bool.false_eq_true, ↓reduceIte]; cases ot <;> rfl
              · simp only [kprobeDisabled_def, kprobeGone_def] at hsd ⊢
                simp only [hsd, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
                unfold kickOptimizer; cases ot <;> rfl
            | none =>
              dsimp only
              split
              · rfl
              · simp only [Bool.false_eq_true, ↓reduceIte]
                unfold kickOptimizer; cases ot <;> rfl
        rw [heq]
        apply wf_clear_allowOpt (unoptimizeKprobe_preserves_wf h false)
        have hpostUnopt :
            ((unoptimizeKprobe .verifiedFix s false).probe.queue = .none →
              (unoptimizeKprobe .verifiedFix s false).probe.flagOptimized = false) ∧
            (∀ g, (unoptimizeKprobe .verifiedFix s false).probe.queue ≠ .optimizing g) := by
          unfold unoptimizeKprobe
          split
          · rename_i hg; exfalso; simp [hall, hfdisF, hngF] at hg
          · cases hqq : s.probe.queue
            · dsimp only
              split
              · rename_i hnf; simp at hnf; simp [hqq, hnf]
              · simp
            · dsimp only
              generalize (if (kprobeDisabled { s.probe with flagOptimized := false } || s.allDisarmed) &&
                             !kprobeGone { s.probe with flagOptimized := false }
                          then archDisarmKprobe { s with probe := { s.probe with flagOptimized := false } }
                          else { s with probe := { s.probe with flagOptimized := false } }) = s2
              simp
            · dsimp only; simp [hqq]
            · dsimp only; simp [hqq]
            · dsimp only; simp [hqq]
        intro _ _
        exact hpostUnopt
      · have hactF := Bool.eq_false_iff.mpr hact
        simp only [hactF, Bool.false_eq_true, ↓reduceIte]
        apply wf_clear_allowOpt h
        intro hall hgF
        have hp := h.probeWF
        unfold ProbeWF at hp
        simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgF] at hp
        rcases hp with ⟨hh, _, _, _, _, hq⟩
        unfold queueActiveWF at hq
        refine ⟨fun hqn => ?_, fun g hqo => ?_⟩
        · rw [hqn] at hq
          have hhT : s.probe.hashed = true := by simp [hqn] at hh; exact hh
          by_cases hfo : s.probe.flagOptimized = true
          · simp [hfo] at hq
            simp [hall, hhT, hgF, hq.2.2.1] at hactF
          · exact Bool.eq_false_iff.mpr hfo
        · rw [hqo] at hq
          have hhT : s.probe.hashed = true := by simp [hqo] at hh; exact hh
          simp [hall, hhT, hgF, hq.2.2.2.2.1] at hactF

-- ============================================================================
-- Child Enable / Disable / Unregister & Sibling Preservation Lemmas
-- ============================================================================

theorem armAggrKprobe_post_wf {s1 : OptSystemState} (hs1 : OptWellFormed s1) :
    OptWellFormed (let s2 := optimizeKprobe s1
                   if queuedUnopt s2.probe then unoptimizeKprobe .verifiedFix s2 true else s2) := by
  dsimp only
  have hs2 := optimizeKprobe_preserves_wf hs1
  split
  · exact unoptimizeKprobe_preserves_wf hs2 true
  · exact hs2

theorem unoptimizeKprobe_force_not_active_opt {s : OptSystemState} (h : OptWellFormed s) :
    let su := unoptimizeKprobe .verifiedFix s true
    (su.probe.allocated = true → su.probe.flagGone = false →
      su.probe.flagOptimized = false ∧
      (∀ g, su.probe.queue ≠ .optimizing g) ∧
      (∀ g, su.probe.queue ≠ .unoptimizing g)) := by
  dsimp only
  intro hall hng
  rw [unoptimizeKprobe_allocated] at hall
  rw [unoptimizeKprobe_flagGone] at hng
  unfold unoptimizeKprobe
  by_cases hguard : (!s.probe.allocated || kprobeDisarmed s.probe) = true
  · simp only [hguard, ↓reduceIte]
    have hdis : kprobeDisarmed s.probe = true := by
      revert hguard; simp [hall]
    have hqn : s.probe.queue = .none := by
      simp at hdis; exact hdis.2
    have hfdis : s.probe.flagDisabled = true := by
      simp [hng] at hdis; exact hdis.1
    have hp := h.probeWF
    unfold ProbeWF at hp
    simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng] at hp
    rcases hp with ⟨_, _, _, _, _, hq⟩
    unfold queueActiveWF at hq
    rw [hqn] at hq
    by_cases hfo : s.probe.flagOptimized = true
    · simp [hfo, hfdis] at hq
    · have hfoF := Bool.eq_false_iff.mpr hfo
      simp [hfoF, hqn]
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hdisFlag (x : OptSystemState) :
        (archDisarmKprobe x).probe.flagOptimized = x.probe.flagOptimized := by
      unfold archDisarmKprobe; split <;> rfl
    have hdisQ (x : OptSystemState) :
        (archDisarmKprobe x).probe.queue = x.probe.queue := by
      unfold archDisarmKprobe; split <;> rfl
    cases hqq : s.probe.queue
    · dsimp only
      by_cases hfo : s.probe.flagOptimized = true
      · have hnfo : (!s.probe.flagOptimized) = false := by simp [hfo]
        simp only [hnfo, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, by simp, by simp⟩
        simp only [kickOptimizer_probe]
        split <;> simp [hdisFlag, archUnoptimizeOne]
      · have hfoF := Bool.eq_false_iff.mpr hfo
        simp [hfoF, hqq]
    · dsimp only
      by_cases hc : ((kprobeDisabled { s.probe with flagOptimized := false } || s.allDisarmed) &&
                     !kprobeGone { s.probe with flagOptimized := false }) = true
      · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
        simp only [hc, ↓reduceIte]
        split <;> simp [hdisFlag]
      · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        split <;> simp
    · by_cases hc : ((kprobeDisabled { (archUnoptimizeOne s).probe with flagOptimized := false } ||
                      (archUnoptimizeOne s).allDisarmed) &&
                     !kprobeGone { (archUnoptimizeOne s).probe with flagOptimized := false }) = true
      · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
        simp only [hc, ↓reduceIte]
        split <;> simp [hdisFlag, archUnoptimizeOne]
      · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        split <;> simp [archUnoptimizeOne]
    · dsimp only
      have hp := h.probeWF
      unfold ProbeWF at hp
      simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng] at hp
      rcases hp with ⟨_, _, _, _, _, hq⟩
      unfold queueActiveWF at hq; rw [hqq] at hq
      have hfoF : s.probe.flagOptimized = false := hq.2.1
      split
      · by_cases hg : (!kprobeGone s.probe) = true
        · simp only [kprobeGone_def] at hg ⊢
          simp [hg, hdisFlag, hfoF]
        · simp only [kprobeGone_def] at hg ⊢
          simp [hg, hfoF]
      · split
        · simp [hdisFlag, hdisQ, hfoF, hqq]
        · simp [hfoF, hqq]
    · dsimp only
      have hp := h.probeWF
      unfold ProbeWF at hp
      simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng] at hp
      rcases hp with ⟨_, _, _, _, _, hq⟩
      unfold queueActiveWF at hq; rw [hqq] at hq
      simp [hqq, hq.2.2.2.1]

private theorem wf_set_sibling_enabled_true {s : OptSystemState} (h : OptWellFormed s)
    (had : s.allDisarmed = false)
    (hnoOpt : s.probe.allocated = true → s.probe.flagGone = false →
      s.probe.flagOptimized = false ∧
      (∀ g, s.probe.queue ≠ .optimizing g) ∧
      (∀ g, s.probe.queue ≠ .unoptimizing g)) :
    OptWellFormed { s with sibling := .enabled true } := by
  refine ⟨h.noOptinsnUaf, h.noTailOverwrite, h.noCorruptText,
          h.gen0Ready, h.gen1Ready, h.waitingRoomIdle, ?_, ?_⟩
  · simp [sibValidProp, had]
  · have hp := h.probeWF
    unfold ProbeWF at hp ⊢
    dsimp only
    by_cases hall : s.probe.allocated = true
    · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      rcases hp with ⟨hh, hrt, hro, hrest⟩
      refine ⟨hh, hrt, hro, ?_⟩
      by_cases hg : s.probe.flagGone = true
      · simp only [hg, ↓reduceIte] at hrest ⊢; exact hrest
      · have hgF := Bool.eq_false_iff.mpr hg
        simp only [hgF, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
        rcases hrest with ⟨hpe, hcd, hq⟩
        have ⟨hfoF, hno1, hno2⟩ := hnoOpt hall hgF
        refine ⟨hpe, hcd, ?_⟩
        unfold queueActiveWF at hq ⊢
        cases hqq : s.probe.queue <;> rw [hqq] at hq
        · simpa [hfoF] using hq
        · exact False.elim (hno1 _ hqq)
        · exact False.elim (hno2 _ hqq)
        · exact hq
        · exact hq
    · have hallF := Bool.eq_false_iff.mpr hall
      simp only [hallF, Bool.not_false, ↓reduceIte] at hp ⊢; exact hp

private theorem wf_set_sibling_disarmed {s : OptSystemState} (h : OptWellFormed s)
    (sib' : SiblingState) (hsibDis : siblingDisarmed sib' = true)
    (hsibValid : sibValidProp s.allDisarmed s.curGen s.gen0 s.gen1 sib') :
    OptWellFormed { s with sibling := sib' } := by
  refine ⟨h.noOptinsnUaf, h.noTailOverwrite, h.noCorruptText,
          h.gen0Ready, h.gen1Ready, h.waitingRoomIdle, hsibValid, ?_⟩
  have hp := h.probeWF
  unfold ProbeWF at hp ⊢
  dsimp only
  by_cases hall : s.probe.allocated = true
  · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    rcases hp with ⟨hh, hrt, hro, hrest⟩
    refine ⟨hh, hrt, hro, ?_⟩
    by_cases hg : s.probe.flagGone = true
    · simp only [hg, ↓reduceIte] at hrest ⊢; exact hrest
    · have hgF := Bool.eq_false_iff.mpr hg
      simp only [hgF, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      rcases hrest with ⟨hpe, hcd, hq⟩
      refine ⟨hpe, hcd, ?_⟩
      unfold queueActiveWF at hq ⊢
      cases hqq : s.probe.queue <;> rw [hqq] at hq
      · by_cases hfo : s.probe.flagOptimized = true
        · simp only [hfo, ↓reduceIte] at hq ⊢
          exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hsibDis⟩
        · have hfoF := Bool.eq_false_iff.mpr hfo
          simpa [hfoF] using hq
      · exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1,
               hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1, hsibDis, hq.2.2.2.2.2.2.2.2.2⟩
      · exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1,
               siblingDisarmed_not_enabled_true hsibDis⟩
      · exact hq
      · exact hq
  · have hallF := Bool.eq_false_iff.mpr hall
    simp only [hallF, Bool.not_false, ↓reduceIte] at hp ⊢; exact hp

private theorem no_active_opt_when_not_getOptForSibling {s : OptSystemState}
    (h : OptWellFormed s) (hgetF : getOptimizedKprobeForSibling s = false) :
    s.probe.allocated = true → s.probe.flagGone = false →
      s.probe.flagOptimized = false ∧
      (∀ g, s.probe.queue ≠ .optimizing g) ∧
      (∀ g, s.probe.queue ≠ .unoptimizing g) := by
  intro hall hng
  have hp := h.probeWF
  unfold ProbeWF at hp
  simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng] at hp
  rcases hp with ⟨hh, _, _, _, _, hq⟩
  unfold queueActiveWF at hq
  unfold getOptimizedKprobeForSibling at hgetF
  cases hqq : s.probe.queue <;> rw [hqq] at hq
  · have hhT : s.probe.hashed = true := by simp [hqq] at hh; exact hh
    by_cases hfo : s.probe.flagOptimized = true
    · simp only [hfo, ↓reduceIte] at hq
      simp [hall, hhT, hq.2.1, hq.2.2.1, hng] at hgetF
    · exact ⟨Bool.eq_false_iff.mpr hfo, by simp, by simp⟩
  · have hhT : s.probe.hashed = true := by simp [hqq] at hh; exact hh
    simp [hall, hhT, hq.2.2.1, hq.2.2.2.2.1, hng, hqq] at hgetF
  · have hhT : s.probe.hashed = true := by simp [hqq] at hh; exact hh
    simp [hall, hhT, hq.2.2.1, hqq] at hgetF
  · exact ⟨hq.2.1, by simp, by simp⟩
  · exact ⟨hq.2.2.2.1, by simp, by simp⟩

private theorem wf_set_sibling_enabled_false {s : OptSystemState} (h : OptWellFormed s)
    (had : s.allDisarmed = true) :
    OptWellFormed { s with sibling := .enabled false } := by
  refine ⟨h.noOptinsnUaf, h.noTailOverwrite, h.noCorruptText,
          h.gen0Ready, h.gen1Ready, h.waitingRoomIdle, by simp [sibValidProp, had], ?_⟩
  have hp := h.probeWF
  unfold ProbeWF at hp ⊢
  dsimp only
  by_cases hall : s.probe.allocated = true
  · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    rcases hp with ⟨hh, hrt, hro, hrest⟩
    refine ⟨hh, hrt, hro, ?_⟩
    by_cases hg : s.probe.flagGone = true
    · simp only [hg, ↓reduceIte] at hrest ⊢; exact hrest
    · have hgF := Bool.eq_false_iff.mpr hg
      simp only [hgF, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      rcases hrest with ⟨hpe, hcd, hq⟩
      refine ⟨hpe, hcd, ?_⟩
      unfold queueActiveWF at hq ⊢
      cases hqq : s.probe.queue <;> rw [hqq] at hq
      · by_cases hfo : s.probe.flagOptimized = true
        · simp [hfo, had] at hq
        · have hfoF := Bool.eq_false_iff.mpr hfo
          simp only [hfoF, Bool.false_eq_true, ↓reduceIte] at hq ⊢
          exact hq
      · simp [had] at hq
      · simp [had] at hq
      · exact hq
      · exact hq
  · have hallF := Bool.eq_false_iff.mpr hall
    simp only [hallF, Bool.not_false, ↓reduceIte] at hp ⊢; exact hp

theorem registerSibling_preserves_wf {s : OptSystemState} (h : OptWellFormed s)
    (disabled : Bool) :
    OptWellFormed (registerSibling .verifiedFix s disabled) := by
  unfold registerSibling
  split
  · exact h
  · cases disabled with
    | true =>
      simp only [↓reduceIte]
      exact wf_set_sibling_disarmed h .disabled rfl trivial
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hres (ad : Bool) (had : s.allDisarmed = ad) :
          OptWellFormed (if ad then { s with sibling := .enabled false }
                         else let s1 := if getOptimizedKprobeForSibling s
                                        then unoptimizeKprobe .verifiedFix s true else s
                              { s1 with sibling := .enabled true }) := by
        cases ad with
        | true =>
          exact wf_set_sibling_enabled_false h had
        | false =>
          dsimp only
          by_cases hget : getOptimizedKprobeForSibling s = true
          · simp only [hget, ↓reduceIte]
            have hu := unoptimizeKprobe_preserves_wf h true
            have hadU : (unoptimizeKprobe .verifiedFix s true).allDisarmed = false := by
              simp [had]
            exact wf_set_sibling_enabled_true hu hadU (unoptimizeKprobe_force_not_active_opt h)
          · have hgetF := Bool.eq_false_iff.mpr hget
            simp only [hgetF, Bool.false_eq_true, ↓reduceIte]
            exact wf_set_sibling_enabled_true h had (no_active_opt_when_not_getOptForSibling h hgetF)
      exact hres s.allDisarmed rfl

theorem enableSibling_preserves_wf {s : OptSystemState} (h : OptWellFormed s) :
    OptWellFormed (enableSibling .verifiedFix s) := by
  unfold enableSibling
  cases hsib : s.sibling with
  | unregistered | enabled _ => exact h
  | disabled | cooling _ =>
    dsimp only
    have hres (ad : Bool) (had : s.allDisarmed = ad) :
        OptWellFormed (if ad then { s with sibling := .enabled false }
                       else let s1 := if getOptimizedKprobeForSibling s
                                      then unoptimizeKprobe .verifiedFix s true else s
                            { s1 with sibling := .enabled true }) := by
      cases ad with
      | true =>
        exact wf_set_sibling_enabled_false h had
      | false =>
        dsimp only
        by_cases hget : getOptimizedKprobeForSibling s = true
        · simp only [hget, ↓reduceIte]
          have hu := unoptimizeKprobe_preserves_wf h true
          have hadU : (unoptimizeKprobe .verifiedFix s true).allDisarmed = false := by
            simp [had]
          exact wf_set_sibling_enabled_true hu hadU (unoptimizeKprobe_force_not_active_opt h)
        · have hgetF := Bool.eq_false_iff.mpr hget
          simp only [hgetF, Bool.false_eq_true, ↓reduceIte]
          exact wf_set_sibling_enabled_true h had (no_active_opt_when_not_getOptForSibling h hgetF)
    exact hres s.allDisarmed rfl

theorem disableSibling_preserves_wf {s : OptSystemState} (h : OptWellFormed s)
    (wasOpt : Bool) :
    OptWellFormed (disableSibling s wasOpt) := by
  unfold disableSibling
  cases hsib : s.sibling with
  | unregistered | disabled | cooling _ => exact h
  | enabled armedText =>
    dsimp only
    by_cases hcond : (wasOpt && armedText) = true
    · simp only [hcond, ↓reduceIte]
      have hat : armedText = true := by revert hcond; cases wasOpt <;> cases armedText <;> simp
      subst hat
      apply kickOptimizer_preserves_wf
      refine ⟨h.noOptinsnUaf, h.noTailOverwrite, h.noCorruptText,
              h.gen0Ready, h.gen1Ready, h.waitingRoomIdle,
              by simp [sibValidProp, genValidProp_curGen], ?_⟩
      have hp := h.probeWF
      unfold ProbeWF at hp ⊢
      dsimp only
      by_cases hall : s.probe.allocated = true
      · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        rcases hp with ⟨hh, hrt, hro, hrest⟩
        refine ⟨hh, hrt, hro, ?_⟩
        by_cases hg : s.probe.flagGone = true
        · simp only [hg, ↓reduceIte] at hrest ⊢; exact hrest
        · have hgF := Bool.eq_false_iff.mpr hg
          simp only [hgF, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
          rcases hrest with ⟨hpe, hcd, hq⟩
          refine ⟨hpe, hcd, ?_⟩
          unfold queueActiveWF at hq ⊢
          cases hqq : s.probe.queue <;> rw [hqq] at hq
          · by_cases hfo : s.probe.flagOptimized = true
            · simp [hfo, hsib, siblingDisarmed] at hq
            · have hfoF := Bool.eq_false_iff.mpr hfo; simpa [hfoF] using hq
          · simp [hsib, siblingDisarmed] at hq
          · exfalso; exact hq.2.2.2.2.2 hsib
          · exact hq
          · exact hq
      · have hallF := Bool.eq_false_iff.mpr hall
        simp only [hallF, Bool.not_false, ↓reduceIte] at hp ⊢; exact hp
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hs1 := wf_set_sibling_disarmed h .disabled rfl trivial
      split
      · exact optimizeKprobe_preserves_wf hs1
      · exact hs1

theorem unregisterSibling_preserves_wf {s : OptSystemState} (h : OptWellFormed s) :
    OptWellFormed (unregisterSibling s) := by
  unfold unregisterSibling
  cases hsib : s.sibling with
  | unregistered | cooling _ => exact h
  | disabled | enabled _ =>
    dsimp only
    have hs1 := wf_set_sibling_disarmed h .unregistered rfl trivial
    split
    · exact optimizeKprobe_preserves_wf hs1
    · exact hs1

-- ============================================================================
-- Child Disable / Enable / Unregister & `setAllDisarmed` Preservation Lemmas
-- ============================================================================

private theorem wf_replace_probe {s x : OptSystemState} (h : OptWellFormed s)
    (hf1 : x.optinsnUafFault = false) (hf2 : x.tailOverwriteFault = false)
    (hf3 : x.corruptTextFault = false)
    (hao : x.allowOptimization = s.allowOptimization)
    (had : x.allDisarmed = s.allDisarmed)
    (hcg : x.curGen = s.curGen) (hg0 : x.gen0 = s.gen0) (hg1 : x.gen1 = s.gen1)
    (hsib : x.sibling = s.sibling)
    (hp : ProbeWF s.allowOptimization s.allDisarmed s.curGen s.gen0 s.gen1 s.sibling x.probe) :
    OptWellFormed x :=
  ⟨hf1, hf2, hf3,
   by rw [hg0]; exact h.gen0Ready,
   by rw [hg1]; exact h.gen1Ready,
   by rw [hcg, hg0, hg1]; exact h.waitingRoomIdle,
   by rw [had, hcg, hg0, hg1, hsib]; exact h.sibWF,
   by rw [hao, had, hcg, hg0, hg1, hsib]; exact hp⟩

private theorem armAggrKprobe_from_pre_wf (x : OptSystemState)
    (hf1 : x.optinsnUafFault = false)
    (hf2 : x.tailOverwriteFault = false)
    (hf3 : x.corruptTextFault = false)
    (hg0 : x.gen0.ready = true → x.gen0.inFlight = true)
    (hg1 : x.gen1.ready = true → x.gen1.inFlight = true)
    (hw  : (getGenPair x.gen0 x.gen1 x.curGen).inFlight = false)
    (hsib : sibValidProp x.allDisarmed x.curGen x.gen0 x.gen1 x.sibling)
    (hadF : x.allDisarmed = false)
    (hall : x.probe.allocated = true)
    (hhash : x.probe.hashed = true)
    (hng  : x.probe.flagGone = false)
    (hfdis : x.probe.flagDisabled = false)
    (hle  : (x.probe.child0.isNone && x.probe.child1.isNone) = false)
    (hacd : aggrChildrenDisabled x.probe = false)
    (hpost : x.probe.hasPost = (childHasPostOpt x.probe.child0 || childHasPostOpt x.probe.child1))
    (hrt  : readerValidProp x.gen0 x.gen1 x.probe.tailReaders)
    (hro  : readerValidProp x.gen0 x.gen1 x.probe.optinsnReaders)
    (hqPre :
      (x.probe.queue = .none ∧ x.probe.flagOptimized = false ∧ x.probe.optinsnReaders = .clear ∧
        (x.probe.text = .orig ∨ x.probe.text = .int3)) ∨
      (∃ g, x.probe.queue = .cooling g ∧ genValidProp x.curGen x.gen0 x.gen1 g ∧
        x.probe.flagOptimized = false ∧ x.probe.optReady = true ∧
        (x.probe.text = .orig ∨ x.probe.text = .int3) ∧
        readerDrainedByGen x.gen0 x.gen1 g x.probe.optinsnReaders) ∨
      (∃ g, x.probe.queue = .unoptimizing g ∧ g = x.curGen ∧
        x.probe.flagOptimized = true ∧ x.probe.optReady = true ∧
        x.probe.text = .jmp32 ∧ x.sibling ≠ .enabled true)) :
    OptWellFormed (armAggrKprobe .verifiedFix x) := by
  unfold armAggrKprobe
  dsimp only
  apply armAggrKprobe_post_wf
  rw [aggrChildrenDisabled_def] at hacd
  rcases hqPre with ⟨hqn, hfo, hor, htxt⟩ | ⟨g, hqc, hgv, hfo, hoptr, htxt, hrd⟩ |
                    ⟨g, hqu, hgeq, hfo, hoptr, htxt, hsne⟩
  · have hnu : (!queuedUnopt x.probe) = true := by simp [hqn]
    have hnb : (x.probe.text == .jmp32 || x.probe.text == .brokenJmp) = false := by
      rcases htxt with htxt | htxt <;> simp [htxt]
    simp only [hnu, ↓reduceIte, archArmKprobe, hnb, Bool.false_eq_true]
    refine ⟨hf1, hf2, hf3, hg0, hg1, hw, hsib, ?_⟩
    unfold ProbeWF
    simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng]
    refine ⟨by simp [hhash, hqn], hrt, hro, hpost, ?_, ?_⟩
    · simp [hle, hfdis, hacd]
    · simp [queueActiveWF, hqn, hfo, hor, hfdis, hadF]
  · have hnu : (!queuedUnopt x.probe) = true := by simp [hqc]
    have hnb : (x.probe.text == .jmp32 || x.probe.text == .brokenJmp) = false := by
      rcases htxt with htxt | htxt <;> simp [htxt]
    simp only [hnu, ↓reduceIte, archArmKprobe, hnb, Bool.false_eq_true]
    refine ⟨hf1, hf2, hf3, hg0, hg1, hw, hsib, ?_⟩
    unfold ProbeWF
    simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng]
    refine ⟨by simp [hhash, hqc], hrt, hro, hpost, ?_, ?_⟩
    · simp [hle, hfdis, hacd]
    · simp [queueActiveWF, hqc, hgv, hfo, hoptr, hfdis, hadF, hrd]
  · have hnu : (!queuedUnopt x.probe) = false := by simp [hqu]
    simp only [hnu, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hf1, hf2, hf3, hg0, hg1, hw, hsib, ?_⟩
    unfold ProbeWF
    simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hng]
    refine ⟨by simp [hhash, hqu], hrt, hro, hpost, ?_, ?_⟩
    · simp [hle, hfdis, hacd]
    · simp [queueActiveWF, hqu, hgeq, hfo, hoptr, htxt, hadF, hsne]

theorem disableChild_preserves_wf {s : OptSystemState} (h : OptWellFormed s) (cid : ChildId) :
    OptWellFormed (disableChild .verifiedFix s cid) := by
  unfold disableChild
  by_cases hguard : (!s.probe.allocated || !s.probe.hashed) = true
  · simp only [hguard, ↓reduceIte]; exact h
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hall : s.probe.allocated = true := by revert hguard; cases s.probe.allocated <;> simp
    have hhashT : s.probe.hashed = true := by
      revert hguard; cases s.probe.hashed <;> simp [hall]
    cases hget : s.probe.getChild cid with
    | none => exact h
    | some c =>
      dsimp only
      by_cases hcguard : (c.disabled || s.probe.flagGone) = true
      · simp only [hcguard, ↓reduceIte]; exact h
      · simp only [hcguard, Bool.false_eq_true, ↓reduceIte]
        have hcdisF : c.disabled = false := by revert hcguard; cases c.disabled <;> simp
        have hngF : s.probe.flagGone = false := by
          revert hcguard; cases s.probe.flagGone <;> simp [hcdisF]
        have hleF : (s.probe.child0.isNone && s.probe.child1.isNone) = false := by
          cases cid <;> simp [AggrProbe.getChild] at hget <;> simp [hget]
        have hacdF : aggrChildrenDisabled s.probe = false := by
          cases cid <;> simp [AggrProbe.getChild] at hget <;>
            simp [hget, childDisabledOpt, hcdisF]
        have hp := h.probeWF
        unfold ProbeWF at hp
        simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hngF] at hp
        rcases hp with ⟨hhashEq, hrt, hro, hpostEq, hchildDis, hq⟩
        have hfdisF : s.probe.flagDisabled = false := by
          rw [aggrChildrenDisabled_def] at hacdF
          simp [hleF, hacdF] at hchildDis; exact hchildDis
        let p1 := s.probe.setChild cid (some { c with disabled := true })
        have hp1_le : (p1.child0.isNone && p1.child1.isNone) = false := by
          cases cid <;> simp [p1, AggrProbe.setChild]
        have hp1_post : (childHasPostOpt p1.child0 || childHasPostOpt p1.child1) =
                        (childHasPostOpt s.probe.child0 || childHasPostOpt s.probe.child1) := by
          cases cid <;> simp [AggrProbe.getChild] at hget <;>
            simp [p1, AggrProbe.setChild, hget, childHasPostOpt]
        have hp1_alloc : p1.allocated = true := by cases cid <;> simp [p1, AggrProbe.setChild, hall]
        have hp1_hash : p1.hashed = true := by cases cid <;> simp [p1, AggrProbe.setChild, hhashT]
        have hp1_ng : p1.flagGone = false := by cases cid <;> simp [p1, AggrProbe.setChild, hngF]
        have hp1_fdis : p1.flagDisabled = false := by cases cid <;> simp [p1, AggrProbe.setChild, hfdisF]
        have hp1_fopt : p1.flagOptimized = s.probe.flagOptimized := by
          cases cid <;> simp [p1, AggrProbe.setChild]
        have hp1_optr : p1.optReady = s.probe.optReady := by
          cases cid <;> simp [p1, AggrProbe.setChild]
        have hp1_hasPost : p1.hasPost = s.probe.hasPost := by
          cases cid <;> simp [p1, AggrProbe.setChild]
        have hp1_q : p1.queue = s.probe.queue := by cases cid <;> simp [p1, AggrProbe.setChild]
        have hp1_txt : p1.text = s.probe.text := by cases cid <;> simp [p1, AggrProbe.setChild]
        have hp1_tr : p1.tailReaders = s.probe.tailReaders := by
          cases cid <;> simp [p1, AggrProbe.setChild]
        have hp1_or : p1.optinsnReaders = s.probe.optinsnReaders := by
          cases cid <;> simp [p1, AggrProbe.setChild]
        have hq_p1 : queueActiveWF s.allowOptimization s.allDisarmed s.curGen s.gen0 s.gen1 s.sibling p1 := by
          unfold queueActiveWF at hq ⊢
          rw [hp1_q, hp1_fopt, hp1_txt, hp1_optr, hp1_fdis, hp1_hasPost, hp1_tr, hp1_or]
          cases hqq0 : s.probe.queue <;> rw [hqq0] at hq
          · simpa [hfdisF] using hq
          · simpa [hfdisF] using hq
          · exact hq
          · simpa [hfdisF] using hq
          · exfalso; simp [hhashT, hqq0] at hhashEq
        have hkick_f1 : ∀ y : OptSystemState, (kickOptimizer y).optinsnUafFault = y.optinsnUafFault := by
          intro y; unfold kickOptimizer; cases y.optThread <;> rfl
        have hkick_f2 : ∀ y : OptSystemState, (kickOptimizer y).tailOverwriteFault = y.tailOverwriteFault := by
          intro y; unfold kickOptimizer; cases y.optThread <;> rfl
        have hkick_f3 : ∀ y : OptSystemState, (kickOptimizer y).corruptTextFault = y.corruptTextFault := by
          intro y; unfold kickOptimizer; cases y.optThread <;> rfl
        change OptWellFormed (
          let s1 := { s with probe := p1 }
          if aggrChildrenDisabled s1.probe then
            let s2 := if !s1.allDisarmed && !kprobeDisabled s1.probe
                      then disarmAggrKprobe .verifiedFix s1 else s1
            { s2 with probe := { s2.probe with flagDisabled := true } }
          else s1)
        dsimp only
        by_cases hacd1 : aggrChildrenDisabled p1 = true
        · simp only [hacd1, ↓reduceIte]
          have hacd1_exp : (childDisabledOpt p1.child0 && childDisabledOpt p1.child1) = true := hacd1
          by_cases had : s.allDisarmed = true
          · have hcondF : (!s.allDisarmed && !kprobeDisabled p1) = false := by simp [had]
            simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
            refine wf_replace_probe h (by simp [h.noOptinsnUaf]) (by simp [h.noTailOverwrite])
              (by simp [h.noCorruptText]) rfl rfl rfl rfl rfl rfl ?_
            unfold ProbeWF
            dsimp only
            simp only [hp1_alloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp1_ng]
            refine ⟨by simpa [hp1_hash, hp1_q, hhashT] using hhashEq,
                    by simpa [hp1_tr] using hrt,
                    by simpa [hp1_or] using hro,
                    by rw [hp1_hasPost, hp1_post]; exact hpostEq,
                    by simp [hp1_le, hacd1_exp], ?_⟩
            unfold queueActiveWF at hq_p1 ⊢
            dsimp only
            cases hqq : p1.queue <;> rw [hqq] at hq_p1
            · by_cases hfo : p1.flagOptimized = true
              · simp [hfo, had] at hq_p1
              · have hfoF := Bool.eq_false_iff.mpr hfo
                simp only [hfoF, Bool.false_eq_true, ↓reduceIte] at hq_p1 ⊢
                simpa [had] using hq_p1
            · simp [had] at hq_p1
            · simp [had] at hq_p1
            · simpa [had] using hq_p1
            · exfalso; rw [hp1_q] at hqq; simp [hhashT, hqq] at hhashEq
          · have hadF := Bool.eq_false_iff.mpr had
            have hcondT : (!s.allDisarmed && !kprobeDisabled p1) = true := by
              simp [hadF, hp1_fdis, hp1_ng]
            simp only [hcondT, ↓reduceIte]
            unfold disarmAggrKprobe
            simp only [hadF]
            unfold unoptimizeKprobe
            have hugF : (!p1.allocated || kprobeDisarmed p1) = false := by
              simp [hp1_alloc, hp1_fdis, hp1_ng]
            simp only [hugF, Bool.false_eq_true, ↓reduceIte]
            unfold queueActiveWF at hq_p1
            cases hqq : p1.queue <;> rw [hqq] at hq_p1
            · dsimp only
              by_cases hfo : p1.flagOptimized = true
              · have hnfo : (!p1.flagOptimized) = false := by simp [hfo]
                simp only [hnfo, Bool.false_eq_true, ↓reduceIte, kickOptimizer_probe,
                  queuedUnopt_def, Bool.not_true]
                simp only [hfo, ↓reduceIte] at hq_p1
                refine wf_replace_probe h
                  (by simp [h.noOptinsnUaf]) (by simp [h.noTailOverwrite])
                  (by simp [h.noCorruptText]) (by simp) (by simp [hadF]) (by simp)
                  (by simp) (by simp) (by simp) ?_
                unfold ProbeWF
                dsimp only
                simp only [hp1_alloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp1_ng]
                refine ⟨by simp [hp1_hash], by simpa [hp1_tr] using hrt, by simpa [hp1_or] using hro,
                        by rw [hp1_hasPost, hp1_post]; exact hpostEq,
                        by simp [hp1_le, hacd1_exp], ?_⟩
                simp [queueActiveWF, hfo, hq_p1.2.1, hq_p1.1, hadF,
                      siblingDisarmed_not_enabled_true hq_p1.2.2.2.2.2.2]
              · have hfoF := Bool.eq_false_iff.mpr hfo
                have hnfo : (!p1.flagOptimized) = true := by simp [hfoF]
                simp only [hnfo, ↓reduceIte, queuedUnopt_def, hqq, Bool.not_false]
                simp only [hfoF, Bool.false_eq_true, ↓reduceIte, hp1_fdis, hadF, Bool.or_self] at hq_p1
                have hnb : (p1.text == .jmp32 || p1.text == .brokenJmp) = false := by simp [hq_p1.2]
                simp only [archDisarmKprobe, hnb, Bool.false_eq_true, ↓reduceIte]
                refine wf_replace_probe h (by simp [h.noOptinsnUaf]) (by simp [h.noTailOverwrite])
                  (by simp [h.noCorruptText]) rfl (by simp [hadF]) rfl rfl rfl rfl ?_
                unfold ProbeWF
                dsimp only
                simp only [hp1_alloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp1_ng]
                refine ⟨by simp [hp1_hash, hqq], by simpa [hp1_tr] using hrt, by simpa [hp1_or] using hro,
                        by rw [hp1_hasPost, hp1_post]; exact hpostEq,
                        by simp [hp1_le, hacd1_exp], ?_⟩
                simp [queueActiveWF, hqq, hfoF, hq_p1.1]
            · dsimp only
              simp only [kprobeDisabled_def, kprobeGone_def, hp1_fdis, hp1_ng, Bool.or_self,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              have hnb : (p1.text == .jmp32 || p1.text == .brokenJmp) = false := by simp [hq_p1.2.2.2.1]
              simp only [queuedUnopt_def, kickOptimizer_probe, Bool.not_false, ↓reduceIte,
                archDisarmKprobe, hnb, Bool.false_eq_true]
              refine wf_replace_probe h
                (by simp [h.noOptinsnUaf]) (by simp [h.noTailOverwrite])
                (by simp [h.noCorruptText]) (by simp) (by simp [hadF]) (by simp)
                (by simp) (by simp) (by simp) ?_
              unfold ProbeWF
              dsimp only
              simp only [hp1_alloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine ⟨by simp [hp1_hash], by simpa [hp1_tr] using hrt, by simpa [hp1_or] using hro,
                      by rw [hp1_hasPost, hp1_post]; exact hpostEq,
                      by simp [hp1_le, hacd1_exp], ?_⟩
              simp [queueActiveWF, genValidProp_curGen, hq_p1.2.2.1, hp1_or, readerDrainedByGen_curGen h]
            · dsimp only
              simp only [queuedUnopt_def, hqq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine wf_replace_probe h (by simp [h.noOptinsnUaf]) (by simp [h.noTailOverwrite])
                (by simp [h.noCorruptText]) rfl (by simp [hadF]) rfl rfl rfl rfl ?_
              unfold ProbeWF
              dsimp only
              simp only [hp1_alloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp1_ng]
              refine ⟨by simp [hp1_hash], by simpa [hp1_tr] using hrt, by simpa [hp1_or] using hro,
                      by rw [hp1_hasPost, hp1_post]; exact hpostEq,
                      by simp [hp1_le, hacd1_exp], ?_⟩
              simpa [queueActiveWF, hqq] using hq_p1
            · dsimp only
              simp only [hp1_fdis, hadF, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hq_p1
              have hnb : (p1.text == .jmp32 || p1.text == .brokenJmp) = false := by simp [hq_p1.2.2.2.1]
              simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                queuedUnopt_def, hqq, Bool.not_false, archDisarmKprobe, hnb]
              refine wf_replace_probe h (by simp [h.noOptinsnUaf]) (by simp [h.noTailOverwrite])
                (by simp [h.noCorruptText]) rfl (by simp [hadF]) rfl rfl rfl rfl ?_
              unfold ProbeWF
              dsimp only
              simp only [hp1_alloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp1_ng]
              refine ⟨by simp [hp1_hash], by simpa [hp1_tr] using hrt, by simpa [hp1_or] using hro,
                      by rw [hp1_hasPost, hp1_post]; exact hpostEq,
                      by simp [hp1_le, hacd1_exp], ?_⟩
              simp [queueActiveWF, hq_p1.1, hq_p1.2.1, hq_p1.2.2.1, hq_p1.2.2.2.2]
            · exfalso; rw [hp1_q] at hqq; simp [hhashT, hqq] at hhashEq
        · have hacd1F := Bool.eq_false_iff.mpr hacd1
          have hacd1F_exp : (childDisabledOpt p1.child0 && childDisabledOpt p1.child1) = false := hacd1F
          simp only [hacd1F, Bool.false_eq_true, ↓reduceIte]
          refine wf_replace_probe h (by simp [h.noOptinsnUaf]) (by simp [h.noTailOverwrite])
            (by simp [h.noCorruptText]) rfl rfl rfl rfl rfl rfl ?_
          unfold ProbeWF
          dsimp only
          simp only [hp1_alloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp1_ng]
          refine ⟨by simpa [hp1_hash, hp1_q, hhashT] using hhashEq,
                  by simpa [hp1_tr] using hrt,
                  by simpa [hp1_or] using hro,
                  by rw [hp1_hasPost, hp1_post]; exact hpostEq,
                  by simp [hp1_le, hp1_fdis, hacd1F_exp], hq_p1⟩

theorem enableChild_preserves_wf {s : OptSystemState} (h : OptWellFormed s) (cid : ChildId) :
    OptWellFormed (enableChild .verifiedFix s cid) := by
  unfold enableChild
  by_cases hguard : (!s.probe.allocated || !s.probe.hashed || s.probe.flagGone) = true
  · simp only [hguard, ↓reduceIte]; exact h
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hall : s.probe.allocated = true := by revert hguard; cases s.probe.allocated <;> simp
    have hhashT : s.probe.hashed = true := by
      revert hguard; cases s.probe.hashed <;> simp [hall]
    have hngF : s.probe.flagGone = false := by
      revert hguard; cases s.probe.flagGone <;> simp [hall, hhashT]
    cases hget : s.probe.getChild cid with
    | none => exact h
    | some c =>
      dsimp only
      have hp := h.probeWF
      unfold ProbeWF at hp
      simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hngF] at hp
      rcases hp with ⟨hhashEq, hrt, hro, hpostEq, _, hq⟩
      let p1 := s.probe.setChild cid (some { c with disabled := false })
      have hp1_le : (p1.child0.isNone && p1.child1.isNone) = false := by
        cases cid <;> simp [p1, AggrProbe.setChild]
      have hp1_acd : aggrChildrenDisabled p1 = false := by
        cases cid <;> simp [p1, AggrProbe.setChild, childDisabledOpt]
      have hp1_post : (childHasPostOpt p1.child0 || childHasPostOpt p1.child1) =
                      (childHasPostOpt s.probe.child0 || childHasPostOpt s.probe.child1) := by
        cases cid <;> simp [AggrProbe.getChild] at hget <;>
          simp [p1, AggrProbe.setChild, hget, childHasPostOpt]
      have hp1_alloc : p1.allocated = true := by cases cid <;> simp [p1, AggrProbe.setChild, hall]
      have hp1_hash : p1.hashed = true := by cases cid <;> simp [p1, AggrProbe.setChild, hhashT]
      have hp1_ng : p1.flagGone = false := by cases cid <;> simp [p1, AggrProbe.setChild, hngF]
      have hp1_fdis : p1.flagDisabled = s.probe.flagDisabled := by
        cases cid <;> simp [p1, AggrProbe.setChild]
      have hp1_fopt : p1.flagOptimized = s.probe.flagOptimized := by
        cases cid <;> simp [p1, AggrProbe.setChild]
      have hp1_optr : p1.optReady = s.probe.optReady := by
        cases cid <;> simp [p1, AggrProbe.setChild]
      have hp1_hasPost : p1.hasPost = s.probe.hasPost := by
        cases cid <;> simp [p1, AggrProbe.setChild]
      have hp1_q : p1.queue = s.probe.queue := by cases cid <;> simp [p1, AggrProbe.setChild]
      have hp1_txt : p1.text = s.probe.text := by cases cid <;> simp [p1, AggrProbe.setChild]
      have hp1_tr : p1.tailReaders = s.probe.tailReaders := by
        cases cid <;> simp [p1, AggrProbe.setChild]
      have hp1_or : p1.optinsnReaders = s.probe.optinsnReaders := by
        cases cid <;> simp [p1, AggrProbe.setChild]
      change OptWellFormed (
        let s1 := { s with probe := p1 }
        if kprobeDisabled s1.probe then
          let s2 := if s1.allDisarmed && queuedUnopt s1.probe
                    then unoptimizeKprobe .verifiedFix s1 true else s1
          let s3 := { s2 with probe := { s2.probe with flagDisabled := false } }
          if !s3.allDisarmed then armAggrKprobe .verifiedFix s3 else s3
        else s1)
      dsimp only
      by_cases hkdis : kprobeDisabled p1 = true
      · simp only [hkdis, ↓reduceIte]
        have hfdisT : s.probe.flagDisabled = true := by
          simp [hp1_fdis, hp1_ng] at hkdis; exact hkdis
        have hp1_acd_exp : (childDisabledOpt p1.child0 && childDisabledOpt p1.child1) = false := hp1_acd
        by_cases had : s.allDisarmed = true
        · have hquF : queuedUnopt p1 = false := by
            rw [queuedUnopt_def, hp1_q]
            unfold queueActiveWF at hq
            cases hqq : s.probe.queue <;> simp [hqq, had] at hq ⊢
          have hcond2 : (s.allDisarmed && queuedUnopt p1) = false := by rw [hquF]; simp
          have hcond3 : (!s.allDisarmed) = false := by simp [had]
          simp only [hcond2, Bool.false_eq_true, ↓reduceIte, hcond3]
          refine wf_replace_probe h (by simp [h.noOptinsnUaf]) (by simp [h.noTailOverwrite])
            (by simp [h.noCorruptText]) rfl rfl rfl rfl rfl rfl ?_
          unfold ProbeWF
          dsimp only
          simp only [hp1_alloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp1_ng]
          refine ⟨by simpa [hp1_hash, hp1_q, hhashT] using hhashEq,
                  by simpa [hp1_tr] using hrt,
                  by simpa [hp1_or] using hro,
                  by rw [hp1_hasPost, hp1_post]; exact hpostEq,
                  by simp [hp1_le, hp1_acd_exp], ?_⟩
          unfold queueActiveWF at hq ⊢
          dsimp only
          rw [hp1_q, hp1_fopt, hp1_txt, hp1_optr, hp1_hasPost, hp1_tr, hp1_or]
          cases hqq : s.probe.queue <;> rw [hqq] at hq
          · by_cases hfo : s.probe.flagOptimized = true
            · simp [hfo, had] at hq
            · have hfoF := Bool.eq_false_iff.mpr hfo
              simp only [hfoF, Bool.false_eq_true, ↓reduceIte] at hq ⊢
              simpa [had] using hq
          · simp [had] at hq
          · simp [had] at hq
          · simpa [had] using hq
          · exfalso; simp [hhashT, hqq] at hhashEq
        · have hadF := Bool.eq_false_iff.mpr had
          have hcond2 : (s.allDisarmed && queuedUnopt p1) = false := by simp [hadF]
          have hcond3 : (!s.allDisarmed) = true := by simp [hadF]
          simp only [hcond2, Bool.false_eq_true, ↓reduceIte, hcond3]
          apply armAggrKprobe_from_pre_wf
            { s with probe := { p1 with flagDisabled := false } }
            h.noOptinsnUaf h.noTailOverwrite h.noCorruptText
            h.gen0Ready h.gen1Ready h.waitingRoomIdle h.sibWF hadF
            hp1_alloc hp1_hash hp1_ng rfl hp1_le hp1_acd
            (by dsimp only; rw [hp1_hasPost, hp1_post]; exact hpostEq)
            (by simpa [hp1_tr] using hrt)
            (by simpa [hp1_or] using hro)
          dsimp only
          rw [hp1_q, hp1_fopt, hp1_txt, hp1_optr, hp1_or]
          unfold queueActiveWF at hq
          cases hqq : s.probe.queue <;> rw [hqq] at hq
          · by_cases hfo : s.probe.flagOptimized = true
            · simp [hfo, hfdisT] at hq
            · have hfoF := Bool.eq_false_iff.mpr hfo
              simp only [hfoF, Bool.false_eq_true, ↓reduceIte, hfdisT, Bool.true_or] at hq
              exact Or.inl ⟨rfl, hfoF, hq.1, Or.inl hq.2⟩
          · simp [hfdisT] at hq
          · exact Or.inr (Or.inr ⟨_, rfl, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.2⟩)
          · simp only [hfdisT, Bool.true_or, ↓reduceIte] at hq
            exact Or.inr (Or.inl ⟨_, rfl, hq.1, hq.2.1, hq.2.2.1, Or.inl hq.2.2.2.1, hq.2.2.2.2⟩)
          · exfalso; simp [hhashT, hqq] at hhashEq
      · have hkdisF := Bool.eq_false_iff.mpr hkdis
        simp only [hkdisF, Bool.false_eq_true, ↓reduceIte]
        have hfdisF : s.probe.flagDisabled = false := by
          simp [hp1_fdis, hp1_ng] at hkdisF; exact hkdisF
        have hp1_acd_exp : (childDisabledOpt p1.child0 && childDisabledOpt p1.child1) = false := hp1_acd
        refine wf_replace_probe h (by simp [h.noOptinsnUaf]) (by simp [h.noTailOverwrite])
          (by simp [h.noCorruptText]) rfl rfl rfl rfl rfl rfl ?_
        unfold ProbeWF
        dsimp only
        simp only [hp1_alloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp1_ng]
        refine ⟨by simpa [hp1_hash, hp1_q, hhashT] using hhashEq,
                by simpa [hp1_tr] using hrt,
                by simpa [hp1_or] using hro,
                by rw [hp1_hasPost, hp1_post]; exact hpostEq,
                by simp [hp1_le, hp1_fdis, hfdisF, hp1_acd_exp], ?_⟩
        unfold queueActiveWF at hq ⊢
        rw [hp1_q, hp1_fopt, hp1_txt, hp1_optr, hp1_fdis, hp1_hasPost, hp1_tr, hp1_or]
        cases hqq : s.probe.queue <;> rw [hqq] at hq
        · exact hq
        · exact hq
        · exact hq
        · exact hq
        · exfalso; simp [hhashT, hqq] at hhashEq

private theorem disableChild_children_facts (s : OptSystemState) (cid : ChildId) (c : ChildProbe)
    (hall : s.probe.allocated = true) (hhash : s.probe.hashed = true)
    (hget : s.probe.getChild cid = some c) :
    let s1 := disableChild .verifiedFix s cid
    s1.probe.allocated = true ∧
    s1.probe.hashed = true ∧
    s1.probe.flagGone = s.probe.flagGone ∧
    s1.probe.getChild cid =
      (if s.probe.flagGone then some c else some { c with disabled := true }) := by
  dsimp only
  unfold disableChild
  have hguardF : (!s.probe.allocated || !s.probe.hashed) = false := by simp [hall, hhash]
  simp only [hguardF, Bool.false_eq_true, ↓reduceIte, hget]
  by_cases hcguard : (c.disabled || s.probe.flagGone) = true
  · simp only [hcguard, ↓reduceIte]
    by_cases hg : s.probe.flagGone = true
    · simp [hg, hall, hhash, hget]
    · have hgF := Bool.eq_false_iff.mpr hg
      have hcdT : c.disabled = true := by simp [hgF] at hcguard; exact hcguard
      have hceq : { c with disabled := true } = c := by cases c; simp_all
      simp [hgF, hall, hhash, hget, hceq]
  · simp only [hcguard, Bool.false_eq_true, ↓reduceIte]
    have hgF : s.probe.flagGone = false := by
      revert hcguard; cases c.disabled <;> cases s.probe.flagGone <;> simp
    simp only [hgF, Bool.false_eq_true, ↓reduceIte]
    let s1' : OptSystemState :=
      { s with probe := s.probe.setChild cid (some { c with disabled := true }) }
    have hs1'_facts :
        s1'.probe.allocated = true ∧
        s1'.probe.hashed = true ∧
        s1'.probe.flagGone = false ∧
        s1'.probe.getChild cid = some { c with disabled := true } := by
      cases cid <;> simp [s1', AggrProbe.setChild, AggrProbe.getChild, hall, hhash, hgF]
    have hdis_facts (x : OptSystemState)
        (hx_all : x.probe.allocated = true) (hx_hash : x.probe.hashed = true)
        (hx_ng : x.probe.flagGone = false)
        (hx_get : x.probe.getChild cid = some { c with disabled := true }) :
        (disarmAggrKprobe .verifiedFix x).probe.allocated = true ∧
        (disarmAggrKprobe .verifiedFix x).probe.hashed = true ∧
        (disarmAggrKprobe .verifiedFix x).probe.flagGone = false ∧
        (disarmAggrKprobe .verifiedFix x).probe.getChild cid = some { c with disabled := true } := by
      have hle_false : (x.probe.child0.isNone && x.probe.child1.isNone) = false := by
        cases cid <;> simp [AggrProbe.getChild] at hx_get <;> simp [hx_get]
      have hu_hash : (unoptimizeKprobe .verifiedFix x x.allDisarmed).probe.hashed = true := by
        unfold unoptimizeKprobe
        split
        · exact hx_hash
        · cases x.probe.queue with
          | freeing _ => exact hx_hash
          | cooling _ =>
            dsimp only
            simp only [kprobeUnused_def, hle_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            split <;> simp [hx_hash]
          | optimizing _ =>
            dsimp only
            by_cases hc : ((kprobeDisabled { x.probe with flagOptimized := false } || x.allDisarmed) &&
                           !kprobeGone { x.probe with flagOptimized := false }) = true
            · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
              simp [hc, hle_false, hx_hash]
            · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
              simp [hc, hle_false, hx_hash]
          | unoptimizing _ =>
            dsimp only
            split
            · by_cases hc : ((kprobeDisabled { (archUnoptimizeOne x).probe with flagOptimized := false } ||
                              (archUnoptimizeOne x).allDisarmed) &&
                             !kprobeGone { (archUnoptimizeOne x).probe with flagOptimized := false }) = true
              · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
                simp only [hc, ↓reduceIte]
                simp [archUnoptimizeOne, hle_false, hx_hash]
              · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
                simp only [hc, Bool.false_eq_true, ↓reduceIte]
                simp [archUnoptimizeOne, hle_false, hx_hash]
            · exact hx_hash
          | none =>
            dsimp only
            split
            · exact hx_hash
            · split
              · by_cases hc : ((kprobeDisabled { (archUnoptimizeOne x).probe with flagOptimized := false } ||
                                (archUnoptimizeOne x).allDisarmed) &&
                               !kprobeGone { (archUnoptimizeOne x).probe with flagOptimized := false }) = true
                · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
                  simp only [hc, ↓reduceIte]
                  simp [archUnoptimizeOne, hx_hash]
                · simp only [kprobeDisabled_def, kprobeGone_def] at hc ⊢
                  simp only [hc, Bool.false_eq_true, ↓reduceIte]
                  simp [archUnoptimizeOne, hx_hash]
              · simp [hx_hash]
      unfold disarmAggrKprobe
      dsimp only
      split
      · refine ⟨by simp [hx_all], by simp [hu_hash], by simp [hx_ng], ?_⟩
        cases cid <;> simp [AggrProbe.getChild] at hx_get ⊢ <;> simp [hx_get]
      · refine ⟨by simp [hx_all], hu_hash, by simp [hx_ng], ?_⟩
        cases cid <;> simp [AggrProbe.getChild] at hx_get ⊢ <;> simp [hx_get]
    change (if aggrChildrenDisabled s1'.probe then
              let s2 := if !s1'.allDisarmed && !kprobeDisabled s1'.probe
                        then disarmAggrKprobe .verifiedFix s1' else s1'
              { s2 with probe := { s2.probe with flagDisabled := true } }
            else s1').probe.allocated = true ∧
           (if aggrChildrenDisabled s1'.probe then
              let s2 := if !s1'.allDisarmed && !kprobeDisabled s1'.probe
                        then disarmAggrKprobe .verifiedFix s1' else s1'
              { s2 with probe := { s2.probe with flagDisabled := true } }
            else s1').probe.hashed = true ∧
           (if aggrChildrenDisabled s1'.probe then
              let s2 := if !s1'.allDisarmed && !kprobeDisabled s1'.probe
                        then disarmAggrKprobe .verifiedFix s1' else s1'
              { s2 with probe := { s2.probe with flagDisabled := true } }
            else s1').probe.flagGone = false ∧
           (if aggrChildrenDisabled s1'.probe then
              let s2 := if !s1'.allDisarmed && !kprobeDisabled s1'.probe
                        then disarmAggrKprobe .verifiedFix s1' else s1'
              { s2 with probe := { s2.probe with flagDisabled := true } }
            else s1').probe.getChild cid = some { c with disabled := true }
    by_cases hacd : aggrChildrenDisabled s1'.probe = true
    · simp only [hacd, ↓reduceIte]
      by_cases hcond : (!s1'.allDisarmed && !kprobeDisabled s1'.probe) = true
      · simp only [hcond, ↓reduceIte]
        have hdf := hdis_facts s1' hs1'_facts.1 hs1'_facts.2.1 hs1'_facts.2.2.1 hs1'_facts.2.2.2
        refine ⟨hdf.1, hdf.2.1, hdf.2.2.1, ?_⟩
        cases cid <;> simp [AggrProbe.getChild] at hdf ⊢ <;> exact hdf.2.2.2
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hs1'_facts.1, hs1'_facts.2.1, hs1'_facts.2.2.1, ?_⟩
        cases cid <;> simp [AggrProbe.getChild] at hs1'_facts ⊢ <;> exact hs1'_facts.2.2.2
    · simp only [hacd, Bool.false_eq_true, ↓reduceIte]
      exact hs1'_facts

theorem unregisterChild_preserves_wf {s : OptSystemState} (h : OptWellFormed s) (cid : ChildId) :
    OptWellFormed (unregisterChild .verifiedFix s cid) := by
  unfold unregisterChild
  by_cases hguard : (!s.probe.allocated || !s.probe.hashed) = true
  · simp only [hguard, ↓reduceIte]; exact h
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hall : s.probe.allocated = true := by revert hguard; cases s.probe.allocated <;> simp
    have hhashT : s.probe.hashed = true := by
      revert hguard; cases s.probe.hashed <;> simp [hall]
    cases hget : s.probe.getChild cid with
    | none => exact h
    | some c =>
      dsimp only
      have hs1 := disableChild_preserves_wf h cid
      have hfacts := disableChild_children_facts s cid c hall hhashT hget
      generalize hd : disableChild .verifiedFix s cid = s1 at hs1 hfacts ⊢
      rcases hfacts with ⟨hs1_all, hs1_hash, hs1_goneEq, hs1_get⟩
      by_cases hfree : (listSingular s1.probe && kprobeDisarmed s1.probe) = true
      · simp only [hfree, ↓reduceIte]
        have hkdis : kprobeDisarmed s1.probe = true := by
          revert hfree; cases listSingular s1.probe <;> simp
        have hqn : s1.probe.queue = .none := by simp at hkdis; exact hkdis.2
        have hdisOr : (s1.probe.flagDisabled || s1.probe.flagGone) = true := by
          simpa [kprobeDisarmed_def, hqn] using hkdis
        have hp1 := hs1.probeWF
        unfold ProbeWF at hp1
        simp only [hs1_all, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp1
        rcases hp1 with ⟨_, _, _, hrest⟩
        have hfreeSafe : s1.probe.optinsnReaders = .clear ∧
            (!s1.probe.flagGone && (s1.probe.text != .orig)) = false := by
          by_cases hg1 : s1.probe.flagGone = true
          · simp only [hg1, ↓reduceIte] at hrest
            exact ⟨hrest.2.2.2.2.1, by simp [hg1]⟩
          · have hg1F := Bool.eq_false_iff.mpr hg1
            simp only [hg1F, Bool.false_eq_true, ↓reduceIte] at hrest
            have hfdis1 : s1.probe.flagDisabled = true := by simp [hg1F] at hdisOr; exact hdisOr
            rcases hrest with ⟨_, _, hq1⟩
            unfold queueActiveWF at hq1; rw [hqn] at hq1
            by_cases hfo1 : s1.probe.flagOptimized = true
            · simp [hfo1, hfdis1] at hq1
            · have hfo1F := Bool.eq_false_iff.mpr hfo1
              simp only [hfo1F, Bool.false_eq_true, ↓reduceIte, hfdis1, Bool.true_or] at hq1
              exact ⟨hq1.1, by simp [hq1.2]⟩
        unfold freeAggrKprobe
        refine ⟨by simp [hs1.noOptinsnUaf, hfreeSafe.1],
                hs1.noTailOverwrite,
                by simp [hs1.noCorruptText, hfreeSafe.2],
                hs1.gen0Ready, hs1.gen1Ready, hs1.waitingRoomIdle, hs1.sibWF, rfl⟩
      · simp only [hfree, Bool.false_eq_true, ↓reduceIte]
        have hp1 := hs1.probeWF
        unfold ProbeWF at hp1
        simp only [hs1_all, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp1
        rcases hp1 with ⟨hhashEq1, hrt1, hro1, hrest1⟩
        let clearPost :=
          if c.hasPost && !s1.probe.flagGone && !otherChildHasPost s1.probe cid then false
          else s1.probe.hasPost
        let p2 := { (s1.probe.setChild cid none) with hasPost := clearPost }
        have hs2 : OptWellFormed { s1 with probe := p2 } := by
          apply wf_update_probe hs1
          unfold ProbeWF
          have hp2_all : p2.allocated = true := by cases cid <;> simp [p2, AggrProbe.setChild, hs1_all]
          have hp2_hash : p2.hashed = true := by cases cid <;> simp [p2, AggrProbe.setChild, hs1_hash]
          have hp2_q : p2.queue = s1.probe.queue := by cases cid <;> simp [p2, AggrProbe.setChild]
          have hp2_tr : p2.tailReaders = s1.probe.tailReaders := by
            cases cid <;> simp [p2, AggrProbe.setChild]
          have hp2_or : p2.optinsnReaders = s1.probe.optinsnReaders := by
            cases cid <;> simp [p2, AggrProbe.setChild]
          have hp2_gone : p2.flagGone = s1.probe.flagGone := by
            cases cid <;> simp [p2, AggrProbe.setChild]
          simp only [hp2_all, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by simpa [hp2_hash, hp2_q, hs1_hash] using hhashEq1,
                  by simpa [hp2_tr] using hrt1,
                  by simpa [hp2_or] using hro1, ?_⟩
          by_cases hg1 : s1.probe.flagGone = true
          · rw [hp2_gone]; simp only [hg1, ↓reduceIte] at hrest1 ⊢
            have hp2_fo : p2.flagOptimized = s1.probe.flagOptimized := by
              cases cid <;> simp [p2, AggrProbe.setChild]
            have hp2_txt : p2.text = s1.probe.text := by
              cases cid <;> simp [p2, AggrProbe.setChild]
            have hp2_optr : p2.optReady = s1.probe.optReady := by
              cases cid <;> simp [p2, AggrProbe.setChild]
            have hcp : clearPost = false := by simp [clearPost, hg1, hrest1.2.2.1]
            rcases hrest1.2.2.2.2.2 with ⟨hqn1, hoptr1⟩ | ⟨g, hqf1, _⟩
            · exact ⟨by simp [hp2_fo, hrest1.1], by simp [hp2_txt, hrest1.2.1],
                     by simp [p2, hcp], by simp [hp2_tr, hrest1.2.2.2.1],
                     by simp [hp2_or, hrest1.2.2.2.2.1],
                     Or.inl ⟨by simp [hp2_q, hqn1], by simp [hp2_optr, hoptr1]⟩⟩
            · exfalso; simp [hs1_hash, hqf1] at hhashEq1
          · have hg1F := Bool.eq_false_iff.mpr hg1
            rw [hp2_gone]; simp only [hg1F, Bool.false_eq_true, ↓reduceIte] at hrest1 ⊢
            rcases hrest1 with ⟨hpost1, hcd1, hq1⟩
            have hs1_get' : s1.probe.getChild cid = some { c with disabled := true } := by
              rw [← hs1_goneEq, hg1F] at hs1_get; simpa using hs1_get
            have hs1_leF : (s1.probe.child0.isNone && s1.probe.child1.isNone) = false := by
              cases cid <;> simp [AggrProbe.getChild] at hs1_get' <;> simp [hs1_get']
            simp only [hs1_leF, Bool.false_eq_true, ↓reduceIte] at hcd1
            have hpost2 : p2.hasPost = (childHasPostOpt p2.child0 || childHasPostOpt p2.child1) := by
              show clearPost = _
              dsimp only [clearPost]
              simp only [hg1F, Bool.not_false, Bool.and_true]
              rw [hpost1]
              cases cid with
              | c0 =>
                simp [AggrProbe.getChild] at hs1_get'
                simp only [p2, AggrProbe.setChild, otherChildHasPost, hs1_get', childHasPostOpt,
                  Bool.false_or]
                cases c.hasPost <;> cases s1.probe.child1 <;> simp
              | c1 =>
                simp [AggrProbe.getChild] at hs1_get'
                simp only [p2, AggrProbe.setChild, otherChildHasPost, hs1_get', childHasPostOpt,
                  Bool.or_false]
                cases c.hasPost <;> cases s1.probe.child0 <;> simp
            have hcd2 :
                if (p2.child0.isNone && p2.child1.isNone) then (p2.flagDisabled = true ∧ p2.queue ≠ .none)
                else p2.flagDisabled = aggrChildrenDisabled p2 := by
              have hp2_fdis : p2.flagDisabled = s1.probe.flagDisabled := by
                cases cid <;> simp [p2, AggrProbe.setChild]
              by_cases hp2_le : (p2.child0.isNone && p2.child1.isNone) = true
              · simp only [hp2_le, ↓reduceIte, hp2_fdis, hp2_q]
                have hsing1 : listSingular s1.probe = true := by
                  cases cid <;> simp [AggrProbe.getChild] at hs1_get' <;>
                    simp [p2, AggrProbe.setChild] at hp2_le <;>
                    simp [listSingular_def, hs1_get', hp2_le]
                have hfdis1 : s1.probe.flagDisabled = true := by
                  rw [hcd1]
                  cases cid <;> simp [AggrProbe.getChild] at hs1_get' <;>
                    simp [p2, AggrProbe.setChild] at hp2_le <;>
                    cases hc1 : s1.probe.child1 <;> cases hc0 : s1.probe.child0 <;>
                    simp_all [childDisabledOpt]
                have hqne1 : s1.probe.queue ≠ .none := by
                  intro hqn1
                  rw [hsing1] at hfree
                  simp [hfdis1, hqn1] at hfree
                exact ⟨hfdis1, hqne1⟩
              · simp only [hp2_le, Bool.false_eq_true, ↓reduceIte, hp2_fdis, hcd1]
                cases cid <;> simp [AggrProbe.getChild] at hs1_get' <;>
                  simp [p2, AggrProbe.setChild, hs1_get', childDisabledOpt]
            have hq2 : queueActiveWF s1.allowOptimization s1.allDisarmed s1.curGen s1.gen0 s1.gen1
                         s1.sibling p2 := by
              have hp2_fo : p2.flagOptimized = s1.probe.flagOptimized := by
                cases cid <;> simp [p2, AggrProbe.setChild]
              have hp2_txt : p2.text = s1.probe.text := by
                cases cid <;> simp [p2, AggrProbe.setChild]
              have hp2_optr : p2.optReady = s1.probe.optReady := by
                cases cid <;> simp [p2, AggrProbe.setChild]
              have hp2_fdis : p2.flagDisabled = s1.probe.flagDisabled := by
                cases cid <;> simp [p2, AggrProbe.setChild]
              have hcp_false : s1.probe.hasPost = false → p2.hasPost = false := by
                intro hpf; show clearPost = false
                dsimp only [clearPost]
                split
                · rfl
                · exact hpf
              unfold queueActiveWF at hq1 ⊢
              rw [hp2_q, hp2_fo, hp2_txt, hp2_optr, hp2_fdis, hp2_tr, hp2_or]
              cases hqq1 : s1.probe.queue <;> rw [hqq1] at hq1
              · by_cases hfo1 : s1.probe.flagOptimized = true
                · simp only [hfo1, ↓reduceIte] at hq1 ⊢
                  exact ⟨hq1.1, hq1.2.1, hq1.2.2.1, hq1.2.2.2.1, hq1.2.2.2.2.1,
                         hcp_false hq1.2.2.2.2.2.1, hq1.2.2.2.2.2.2⟩
                · have hfo1F := Bool.eq_false_iff.mpr hfo1
                  simpa [hfo1F] using hq1
              · exact ⟨hq1.1, hq1.2.1, hq1.2.2.1, hq1.2.2.2.1, hq1.2.2.2.2.1,
                       hq1.2.2.2.2.2.1, hq1.2.2.2.2.2.2.1,
                       hcp_false hq1.2.2.2.2.2.2.2.1, hq1.2.2.2.2.2.2.2.2.1,
                       hq1.2.2.2.2.2.2.2.2.2⟩
              · exact hq1
              · exact hq1
              · exfalso; simp [hs1_hash, hqq1] at hhashEq1
            exact ⟨hpost2, hcd2, hq2⟩
        change OptWellFormed (
          let s2 := { s1 with probe := p2 }
          if !kprobeDisabled s2.probe && !s2.allDisarmed then optimizeKprobe s2 else s2)
        dsimp only
        split
        · exact optimizeKprobe_preserves_wf hs2
        · exact hs2

private structure PostDisarm (s : OptSystemState) (sib' : SiblingState) (x : OptSystemState) : Prop where
  f1 : x.optinsnUafFault = false
  f2 : x.tailOverwriteFault = false
  f3 : x.corruptTextFault = false
  ao : x.allowOptimization = s.allowOptimization
  ad : x.allDisarmed = true
  cg : x.curGen = s.curGen
  g0 : x.gen0 = s.gen0
  g1 : x.gen1 = s.gen1
  sb : x.sibling = s.sibling
  pw : ProbeWF s.allowOptimization true s.curGen s.gen0 s.gen1 sib' x.probe

theorem synchronizeRcuTasks_preserves_wf {s : OptSystemState} (h : OptWellFormed s) :
    OptWellFormed (synchronizeRcuTasks s) := by
  unfold synchronizeRcuTasks
  by_cases hall : s.probe.allocated = true
  · simp only [hall, ↓reduceIte]
    apply wf_update_probe h
    have hp := h.probeWF
    unfold ProbeWF at hp ⊢
    dsimp only
    simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    rcases hp with ⟨hh, _, _, hrest⟩
    refine ⟨hh, readerValidProp_clear _ _, readerValidProp_clear _ _, ?_⟩
    by_cases hg : s.probe.flagGone = true
    · simp only [hg, ↓reduceIte] at hrest ⊢
      rcases hrest with ⟨hfo, htxt, hpost, _, _, hqg⟩
      exact ⟨hfo, htxt, hpost, trivial, trivial, hqg⟩
    · have hgF := Bool.eq_false_iff.mpr hg
      simp only [hgF, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      rcases hrest with ⟨hpe, hcd, hq⟩
      refine ⟨hpe, hcd, ?_⟩
      unfold queueActiveWF at hq ⊢
      dsimp only
      cases hqq : s.probe.queue <;> rw [hqq] at hq
      · by_cases hfo : s.probe.flagOptimized = true
        · simpa [hfo] using hq
        · have hfoF := Bool.eq_false_iff.mpr hfo
          simp only [hfoF, Bool.false_eq_true, ↓reduceIte] at hq ⊢
          exact ⟨trivial, hq.2⟩
      · rcases hq with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨fun _ _ => Or.inl rfl, fun _ => rfl⟩⟩
      · exact hq
      · rcases hq with ⟨h1, h2, h3, h4, _⟩
        exact ⟨h1, h2, h3, h4, ⟨fun _ _ => Or.inl rfl, fun _ => rfl⟩⟩
      · rcases hq with ⟨h1, h2, h3, h4, h5, _⟩
        exact ⟨h1, h2, h3, h4, h5, ⟨fun _ _ => Or.inl rfl, fun _ => rfl⟩⟩
  · have hallF := Bool.eq_false_iff.mpr hall
    simp only [hallF, Bool.false_eq_true, ↓reduceIte]; exact h

theorem setAllDisarmed_preserves_wf {s : OptSystemState} (h : OptWellFormed s) (disarm : Bool) :
    OptWellFormed (setAllDisarmed .verifiedFix s disarm) := by
  unfold setAllDisarmed
  cases disarm with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    by_cases had : (!s.allDisarmed) = true
    · simp only [had, ↓reduceIte]; exact h
    · have hadT : s.allDisarmed = true := by revert had; cases s.allDisarmed <;> simp
      have hnAd : (!s.allDisarmed) = false := by simp [hadT]
      simp only [hnAd, Bool.false_eq_true, ↓reduceIte]
      by_cases hsibEn : (∃ armedText, s.sibling = .enabled armedText)
      · rcases hsibEn with ⟨armedText, hsib⟩
        have hatF : armedText = false := by
          have hs := h.sibWF; simp [sibValidProp, hsib, hadT] at hs; exact hs
        subst hatF
        by_cases hact : (s.probe.allocated && s.probe.hashed && !kprobeDisabled s.probe) = true
        · simp only [hact, ↓reduceIte]
          have hall : s.probe.allocated = true := by revert hact; cases s.probe.allocated <;> simp
          have hhashT : s.probe.hashed = true := by
            revert hact; cases s.probe.hashed <;> simp [hall]
          have hkdisF : kprobeDisabled s.probe = false := by
            revert hact; simp [hall, hhashT]
          have hfdisF : s.probe.flagDisabled = false := by simp at hkdisF; exact hkdisF.1
          have hngF : s.probe.flagGone = false := by simp at hkdisF; exact hkdisF.2
          have hp := h.probeWF
          unfold ProbeWF at hp
          simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hngF] at hp
          rcases hp with ⟨hhashEq, hrt, hro, hpostEq, hcd, hq⟩
          unfold queueActiveWF at hq
          let sArmed : OptSystemState :=
            { s with allDisarmed := false, probe := { s.probe with text := .int3 } }
          have harmEq : armAggrKprobe .verifiedFix { s with allDisarmed := false } = sArmed := by
            have hquF : (match s.probe.queue with | .unoptimizing _ => true | _ => false) = false := by
              cases hqq : s.probe.queue <;> simp [hqq, hadT] at hq ⊢
            have htxtOrig : s.probe.text = .orig := by
              cases hqq : s.probe.queue <;> rw [hqq] at hq
              · by_cases hfo : s.probe.flagOptimized = true
                · simp [hfo, hadT] at hq
                · have hfoF := Bool.eq_false_iff.mpr hfo
                  simp [hfoF, hadT] at hq; exact hq.2
              · simp [hadT] at hq
              · simp [hadT] at hq
              · simp [hadT] at hq; exact hq.2.2.2.1
              · exact hq.2.2.2.2.1
            unfold armAggrKprobe archArmKprobe optimizeKprobe
            dsimp only [sArmed]
            have hnu : (!queuedUnopt s.probe) = true := by simp [hquF]
            have hnb : (s.probe.text == .jmp32 || s.probe.text == .brokenJmp) = false := by
              simp [htxtOrig]
            simp only [hnu, ↓reduceIte, hnb, Bool.false_eq_true]
            split
            · simp [hquF]
            · split
              · simp [hquF]
              · simp [archCheckOptimized, hsib, siblingDisarmed, hquF]
          rw [harmEq]
          have hsArmed_sib : sArmed.sibling = .enabled false := by simp [sArmed, hsib]
          simp only [hsArmed_sib]
          have hs2_disabled : OptWellFormed { sArmed with sibling := .disabled } := by
            refine ⟨h.noOptinsnUaf, h.noTailOverwrite, h.noCorruptText,
                    h.gen0Ready, h.gen1Ready, h.waitingRoomIdle, trivial, ?_⟩
            unfold ProbeWF
            dsimp only [sArmed]
            simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hngF]
            refine ⟨hhashEq, hrt, hro, hpostEq, hcd, ?_⟩
            unfold queueActiveWF
            dsimp only
            cases hqq : s.probe.queue <;> rw [hqq] at hq
            · by_cases hfo : s.probe.flagOptimized = true
              · simp [hfo, hadT] at hq
              · have hfoF := Bool.eq_false_iff.mpr hfo
                simp only [hfoF, Bool.false_eq_true, ↓reduceIte, hfdisF, Bool.or_self] at hq ⊢
                exact ⟨hq.1, trivial⟩
            · simp [hadT] at hq
            · simp [hadT] at hq
            · simp [hfdisF, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.2]
            · exfalso; simp [hhashT, hqq] at hhashEq
          have hnoOpt2 : s.probe.flagOptimized = false ∧
              (∀ g, s.probe.queue ≠ .optimizing g) ∧ (∀ g, s.probe.queue ≠ .unoptimizing g) := by
            cases hqq : s.probe.queue <;> rw [hqq] at hq
            · by_cases hfo : s.probe.flagOptimized = true
              · simp [hfo, hadT] at hq
              · exact ⟨Bool.eq_false_iff.mpr hfo, by simp, by simp⟩
            · simp [hadT] at hq
            · simp [hadT] at hq
            · exact ⟨hq.2.1, by simp, by simp⟩
            · exact ⟨hq.2.2.2.1, by simp, by simp⟩
          have hunoptId : unoptimizeKprobe .verifiedFix sArmed true = sArmed := by
            unfold unoptimizeKprobe
            dsimp only [sArmed]
            split
            · rfl
            · cases hqq : s.probe.queue <;> rw [hqq] at hq
              · simp [hnoOpt2.1]
              · simp [hadT] at hq
              · simp [hadT] at hq
              · simp [hfdisF, hngF]
          have hres : ({ (if getOptimizedKprobeForSibling sArmed
                          then unoptimizeKprobe .verifiedFix sArmed true
                          else sArmed) with sibling := .enabled true } : OptSystemState) =
                      { { sArmed with sibling := .disabled } with sibling := .enabled true } := by
            split <;> simp [hunoptId, sArmed]
          rw [hres]
          exact wf_set_sibling_enabled_true hs2_disabled rfl (fun _ _ => hnoOpt2)
        · simp only [hact, Bool.false_eq_true, ↓reduceIte]
          rw [hsib]
          dsimp only
          have hs2_disabled : OptWellFormed { s with allDisarmed := false, sibling := .disabled } := by
            refine ⟨h.noOptinsnUaf, h.noTailOverwrite, h.noCorruptText,
                    h.gen0Ready, h.gen1Ready, h.waitingRoomIdle, trivial, ?_⟩
            have hp := h.probeWF
            unfold ProbeWF at hp ⊢
            dsimp only
            by_cases hall : s.probe.allocated = true
            · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp ⊢
              rcases hp with ⟨hh, hrt, hro, hrest⟩
              refine ⟨hh, hrt, hro, ?_⟩
              by_cases hg : s.probe.flagGone = true
              · simp only [hg, ↓reduceIte] at hrest ⊢; exact hrest
              · have hgF := Bool.eq_false_iff.mpr hg
                simp only [hgF, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
                rcases hrest with ⟨hpe, hcd, hq⟩
                refine ⟨hpe, hcd, ?_⟩
                unfold queueActiveWF at hq ⊢
                cases hqq : s.probe.queue <;> rw [hqq] at hq
                · have hhT : s.probe.hashed = true := by simp [hqq] at hh; exact hh
                  have hfdisT : s.probe.flagDisabled = true := by
                    revert hact; simp [hall, hhT, hgF]
                  by_cases hfo : s.probe.flagOptimized = true
                  · simp [hfo, hadT] at hq
                  · have hfoF := Bool.eq_false_iff.mpr hfo
                    simpa [hfoF, hfdisT] using hq
                · simp [hadT] at hq
                · simp [hadT] at hq
                · have hhT : s.probe.hashed = true := by simp [hqq] at hh; exact hh
                  have hfdisT : s.probe.flagDisabled = true := by
                    revert hact; simp [hall, hhT, hgF]
                  simpa [hfdisT] using hq
                · exact hq
            · have hallF := Bool.eq_false_iff.mpr hall
              simp only [hallF, Bool.not_false, ↓reduceIte] at hp ⊢; exact hp
          -- Notice when `hact` is false (`!allocated || !hashed || kprobeDisabled`),
          -- if `getOptimizedKprobeForSibling` is true, then `allocated = true, hashed = true, !kprobeDisarmed`,
          -- so `flagGone = false` (gone + hashed => queue = .none => kprobeDisarmed) and `flagDisabled = true` on `cooling`!
          have heqU : ∀ b : Bool,
              { (if b then unoptimizeKprobe .verifiedFix { s with allDisarmed := false, sibling := .enabled false } true
                 else { s with allDisarmed := false, sibling := .enabled false }) with sibling := .enabled true } =
              { (if b then unoptimizeKprobe .verifiedFix { s with allDisarmed := false, sibling := .disabled } true
                 else { s with allDisarmed := false, sibling := .disabled }) with sibling := .enabled true } := by
            intro b
            cases b with
            | false => rfl
            | true =>
              have huSib : ∀ (x : OptSystemState) (sib' : SiblingState),
                  { unoptimizeKprobe .verifiedFix { x with sibling := sib' } true with sibling := .enabled true } =
                  { unoptimizeKprobe .verifiedFix x true with sibling := .enabled true } := by
                intro x sib'
                cases x with | mk ao ad cg g0 g1 ot p sb f1 f2 f3 =>
                unfold unoptimizeKprobe
                dsimp only
                split
                · rfl
                · have hdS : ∀ (y : OptSystemState),
                      { archDisarmKprobe { y with sibling := sib' } with sibling := .enabled true } =
                      { archDisarmKprobe y with sibling := .enabled true } := by
                    intro y; unfold archDisarmKprobe; dsimp only; split <;> rfl
                  cases p.queue
                  · dsimp only
                    split
                    · rfl
                    · simp only [↓reduceIte]
                      by_cases hc : ((kprobeDisabled { (archUnoptimizeOne (OptSystemState.mk ao ad cg g0 g1 ot p sb f1 f2 f3)).probe with flagOptimized := false } || ad) &&
                                     !kprobeGone { (archUnoptimizeOne (OptSystemState.mk ao ad cg g0 g1 ot p sb f1 f2 f3)).probe with flagOptimized := false }) = true
                      · simp only [kprobeDisabled_def, kprobeGone_def, archUnoptimizeOne] at hc ⊢
                        simp only [hc, ↓reduceIte]
                        unfold archDisarmKprobe kickOptimizer; dsimp only
                        by_cases htxt : (TextState.int3 == .jmp32 || TextState.int3 == .brokenJmp) = true <;>
                          simp only [htxt, Bool.false_eq_true, ↓reduceIte] <;> cases ot <;> rfl
                      · simp only [kprobeDisabled_def, kprobeGone_def, archUnoptimizeOne] at hc ⊢
                        simp only [hc, Bool.false_eq_true, ↓reduceIte]
                        unfold kickOptimizer; cases ot <;> rfl
                  · dsimp only
                    by_cases hc : ((p.flagDisabled || p.flagGone || ad) && !p.flagGone) = true
                    · simp only [kprobeDisabled_def, kprobeGone_def, hc, ↓reduceIte]
                      unfold archDisarmKprobe; dsimp only
                      by_cases htxt : (p.text == .jmp32 || p.text == .brokenJmp) = true <;>
                        simp only [htxt, Bool.false_eq_true, ↓reduceIte] <;>
                        split <;> (unfold kickOptimizer; cases ot <;> rfl)
                    · simp only [kprobeDisabled_def, kprobeGone_def, hc, Bool.false_eq_true, ↓reduceIte]
                      split <;> (unfold kickOptimizer; cases ot <;> rfl)
                  · simp only [↓reduceIte, archUnoptimizeOne, kprobeDisabled_def, kprobeGone_def]
                    by_cases hc : ((p.flagDisabled || p.flagGone || ad) && !p.flagGone) = true
                    · simp only [hc, ↓reduceIte, archDisarmKprobe]
                      have hnb : (TextState.int3 == .jmp32 || TextState.int3 == .brokenJmp) = false := rfl
                      simp only [hnb, Bool.false_eq_true, ↓reduceIte]
                      split <;> (unfold kickOptimizer; cases ot <;> rfl)
                    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
                      split <;> (unfold kickOptimizer; cases ot <;> rfl)
                  · dsimp only
                    split
                    · unfold archDisarmKprobe; dsimp only
                      by_cases hg : (!p.flagGone) = true
                      · simp only [kprobeGone_def, hg, ↓reduceIte]
                        by_cases htxt : (p.text == .jmp32 || p.text == .brokenJmp) = true <;>
                          simp only [htxt, Bool.false_eq_true, ↓reduceIte] <;>
                          (unfold kickOptimizer; cases ot <;> rfl)
                      · simp only [kprobeGone_def, hg, Bool.false_eq_true, ↓reduceIte]
                        unfold kickOptimizer; cases ot <;> rfl
                    · simp only [BEq.rfl, Bool.true_and]
                      split
                      · unfold archDisarmKprobe; dsimp only; split <;> rfl
                      · rfl
                  · rfl
              simpa using (huSib { s with allDisarmed := false, sibling := .enabled false } .disabled).symm
          have hgetEq : getOptimizedKprobeForSibling { s with allDisarmed := false, sibling := .enabled false } =
                        getOptimizedKprobeForSibling { s with allDisarmed := false, sibling := .disabled } := rfl
          rw [hgetEq, heqU]
          by_cases hget2 : getOptimizedKprobeForSibling { s with allDisarmed := false, sibling := .disabled } = true
          · simp only [hget2, ↓reduceIte]
            have hu2 := unoptimizeKprobe_preserves_wf hs2_disabled true
            have hadU2 : (unoptimizeKprobe .verifiedFix { s with allDisarmed := false, sibling := .disabled } true).allDisarmed = false := by
              simp
            exact wf_set_sibling_enabled_true hu2 hadU2 (unoptimizeKprobe_force_not_active_opt hs2_disabled)
          · have hget2F := Bool.eq_false_iff.mpr hget2
            simp only [hget2F, Bool.false_eq_true, ↓reduceIte]
            exact wf_set_sibling_enabled_true hs2_disabled rfl (no_active_opt_when_not_getOptForSibling hs2_disabled hget2F)
      · have hsibNew : sibValidProp false s.curGen s.gen0 s.gen1 s.sibling := by
          have hs := h.sibWF
          cases hsib : s.sibling with
          | unregistered | disabled => trivial
          | cooling g => simpa [sibValidProp, hsib] using hs
          | enabled b => exact False.elim (hsibEn ⟨b, hsib⟩)
        have hs2 : OptWellFormed (
            let s1 := { s with allDisarmed := false }
            if s1.probe.allocated && s1.probe.hashed && !kprobeDisabled s1.probe then
              armAggrKprobe .verifiedFix s1
            else s1) := by
          dsimp only
          by_cases hact : (s.probe.allocated && s.probe.hashed && !kprobeDisabled s.probe) = true
          · simp only [hact, ↓reduceIte]
            have hall : s.probe.allocated = true := by revert hact; cases s.probe.allocated <;> simp
            have hhashT : s.probe.hashed = true := by
              revert hact; cases s.probe.hashed <;> simp [hall]
            have hkdisF : kprobeDisabled s.probe = false := by
              revert hact; simp [hall, hhashT]
            have hfdisF : s.probe.flagDisabled = false := by simp at hkdisF; exact hkdisF.1
            have hngF : s.probe.flagGone = false := by simp at hkdisF; exact hkdisF.2
            have hp := h.probeWF
            unfold ProbeWF at hp
            simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hngF] at hp
            rcases hp with ⟨_, hrt, hro, hpostEq, hcd, hq⟩
            have hleF : (s.probe.child0.isNone && s.probe.child1.isNone) = false := by
              cases hle : (s.probe.child0.isNone && s.probe.child1.isNone) with
              | false => rfl
              | true => simp [hle, hfdisF] at hcd
            have hacdF : aggrChildrenDisabled s.probe = false := by
              simp only [hleF, Bool.false_eq_true, ↓reduceIte, hfdisF] at hcd; exact hcd.symm
            apply armAggrKprobe_from_pre_wf { s with allDisarmed := false }
              h.noOptinsnUaf h.noTailOverwrite h.noCorruptText
              h.gen0Ready h.gen1Ready h.waitingRoomIdle hsibNew rfl
              hall hhashT hngF hfdisF hleF hacdF hpostEq hrt hro
            dsimp only
            unfold queueActiveWF at hq
            cases hqq : s.probe.queue <;> rw [hqq] at hq
            · by_cases hfo : s.probe.flagOptimized = true
              · simp [hfo, hadT] at hq
              · have hfoF := Bool.eq_false_iff.mpr hfo
                simp only [hfoF, Bool.false_eq_true, ↓reduceIte, hadT, Bool.or_true] at hq
                exact Or.inl ⟨rfl, hfoF, hq.1, Or.inl hq.2⟩
            · simp [hadT] at hq
            · simp [hadT] at hq
            · simp only [hadT, Bool.or_true, ↓reduceIte] at hq
              exact Or.inr (Or.inl ⟨_, rfl, hq.1, hq.2.1, hq.2.2.1, Or.inl hq.2.2.2.1, hq.2.2.2.2⟩)
            · exfalso; have hh := h.probeWF; unfold ProbeWF at hh
              simp [hall, hhashT, hqq] at hh
          · simp only [hact, Bool.false_eq_true, ↓reduceIte]
            refine ⟨h.noOptinsnUaf, h.noTailOverwrite, h.noCorruptText,
                    h.gen0Ready, h.gen1Ready, h.waitingRoomIdle, hsibNew, ?_⟩
            have hp := h.probeWF
            unfold ProbeWF at hp ⊢
            dsimp only
            by_cases hall : s.probe.allocated = true
            · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp ⊢
              rcases hp with ⟨hh, hrt, hro, hrest⟩
              refine ⟨hh, hrt, hro, ?_⟩
              by_cases hg : s.probe.flagGone = true
              · simp only [hg, ↓reduceIte] at hrest ⊢; exact hrest
              · have hgF := Bool.eq_false_iff.mpr hg
                simp only [hgF, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
                rcases hrest with ⟨hpe, hcd, hq⟩
                refine ⟨hpe, hcd, ?_⟩
                unfold queueActiveWF at hq ⊢
                cases hqq : s.probe.queue <;> rw [hqq] at hq
                · have hhT : s.probe.hashed = true := by simp [hqq] at hh; exact hh
                  have hfdisT : s.probe.flagDisabled = true := by
                    revert hact; simp [hall, hhT, hgF]
                  by_cases hfo : s.probe.flagOptimized = true
                  · simp [hfo, hadT] at hq
                  · have hfoF := Bool.eq_false_iff.mpr hfo
                    simpa [hfoF, hfdisT] using hq
                · simp [hadT] at hq
                · simp [hadT] at hq
                · have hhT : s.probe.hashed = true := by simp [hqq] at hh; exact hh
                  have hfdisT : s.probe.flagDisabled = true := by
                    revert hact; simp [hall, hhT, hgF]
                  simpa [hfdisT] using hq
                · exact hq
            · have hallF := Bool.eq_false_iff.mpr hall
              simp only [hallF, Bool.not_false, ↓reduceIte] at hp ⊢; exact hp
        have hs2_sib : (let s1 := { s with allDisarmed := false }
                        if s1.probe.allocated && s1.probe.hashed && !kprobeDisabled s1.probe then
                          armAggrKprobe .verifiedFix s1
                        else s1).sibling = s.sibling := by
          dsimp only; split <;> simp
        dsimp only at hs2 hs2_sib ⊢
        generalize (if s.probe.allocated && s.probe.hashed && !kprobeDisabled s.probe then
                      armAggrKprobe .verifiedFix { s with allDisarmed := false }
                    else { s with allDisarmed := false }) = s2 at hs2 hs2_sib ⊢
        rw [hs2_sib]
        cases hsib : s.sibling with
        | unregistered | disabled | cooling _ => exact hs2
        | enabled b => exact False.elim (hsibEn ⟨b, hsib⟩)
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases had : s.allDisarmed = true
    · simp only [had, ↓reduceIte]; exact h
    · have hadF := Bool.eq_false_iff.mpr had
      simp only [hadF, Bool.false_eq_true, ↓reduceIte]
      have hsibValid1 : sibValidProp true s.curGen s.gen0 s.gen1
          (match s.sibling with | .enabled true => .enabled false | x => x) := by
        have hs := h.sibWF
        cases hsib : s.sibling with
        | unregistered | disabled => trivial
        | cooling g => simpa [sibValidProp, hsib] using hs
        | enabled b =>
          have hbT : b = true := by simp [sibValidProp, hsib, hadF] at hs; exact hs
          subst hbT; simp [sibValidProp]
      let sib' : SiblingState := match s.sibling with | .enabled true => .enabled false | x => x
      have hfin : ∀ (x : OptSystemState),
          PostDisarm s sib' x →
          OptWellFormed (match (synchronizeRcuTasks x).sibling with
                         | .enabled true => { synchronizeRcuTasks x with sibling := .enabled false }
                         | _ => synchronizeRcuTasks x) := by
        rintro x hx
        have hxsib_sync : (synchronizeRcuTasks x).sibling = x.sibling := by
          unfold synchronizeRcuTasks; split <;> rfl
        have hcomm :
            (match (synchronizeRcuTasks x).sibling with
             | .enabled true => { synchronizeRcuTasks x with sibling := .enabled false }
             | _ => synchronizeRcuTasks x) =
            synchronizeRcuTasks (match x.sibling with
                                 | .enabled true => { x with sibling := .enabled false }
                                 | _ => x) := by
          rw [hxsib_sync]
          cases x with | mk ao ad cg g0 g1 ot pr sib f1 f2 f3 =>
          cases sib with
          | enabled b =>
            cases b <;> (cases hpa : pr.allocated <;> simp [synchronizeRcuTasks, hpa])
          | unregistered | disabled | cooling _ => rfl
        rw [hcomm]
        apply synchronizeRcuTasks_preserves_wf
        rcases hx with ⟨hf1, hf2, hf3, hxao, hxad, hxcg, hxg0, hxg1, hxsib, hpx⟩
        rw [hxsib]
        cases hsib : s.sibling with
        | enabled b =>
          have hbT : b = true := by
            have hs := h.sibWF; simp [sibValidProp, hsib, hadF] at hs; exact hs
          subst hbT
          dsimp only
          refine ⟨hf1, hf2, hf3,
                  by rw [hxg0]; exact h.gen0Ready,
                  by rw [hxg1]; exact h.gen1Ready,
                  by rw [hxcg, hxg0, hxg1]; exact h.waitingRoomIdle,
                  by rw [hxad, hxcg, hxg0, hxg1]; simp [sibValidProp],
                  by rw [hxao, hxad, hxcg, hxg0, hxg1]; simpa [sib', hsib] using hpx⟩
        | unregistered | disabled | cooling _ =>
          dsimp only
          refine ⟨hf1, hf2, hf3,
                  by rw [hxg0]; exact h.gen0Ready,
                  by rw [hxg1]; exact h.gen1Ready,
                  by rw [hxcg, hxg0, hxg1]; exact h.waitingRoomIdle,
                  by rw [hxad, hxcg, hxg0, hxg1, hxsib, hsib]; simpa [hsib] using hsibValid1,
                  by rw [hxao, hxad, hxcg, hxg0, hxg1, hxsib]; simpa [sib', hsib] using hpx⟩
      apply hfin
      by_cases hb1 : (s.probe.allocated && s.probe.hashed && !kprobeDisabled s.probe) = true
      · simp only [hb1, ↓reduceIte]
        have hall : s.probe.allocated = true := by revert hb1; cases s.probe.allocated <;> simp
        have hhashT : s.probe.hashed = true := by
          revert hb1; cases s.probe.hashed <;> simp [hall]
        have hkdisF : kprobeDisabled s.probe = false := by
          revert hb1; simp [hall, hhashT]
        have hfdisF : s.probe.flagDisabled = false := by simp at hkdisF; exact hkdisF.1
        have hngF : s.probe.flagGone = false := by simp at hkdisF; exact hkdisF.2
        have hp := h.probeWF
        unfold ProbeWF at hp
        simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hngF] at hp
        rcases hp with ⟨hhashEq, hrt, hro, hpostEq, hcd, hq⟩
        have hleF : (s.probe.child0.isNone && s.probe.child1.isNone) = false := by
          cases hle : (s.probe.child0.isNone && s.probe.child1.isNone) with
          | false => rfl
          | true => simp [hle, hfdisF] at hcd
        have hcdEq : s.probe.flagDisabled = (childDisabledOpt s.probe.child0 && childDisabledOpt s.probe.child1) := by
          simpa [hleF] using hcd
        unfold disarmAggrKprobe unoptimizeKprobe
        dsimp only
        have hugF : (!s.probe.allocated || kprobeDisarmed s.probe) = false := by
          simp [hall, hfdisF, hngF]
        simp only [hugF, Bool.false_eq_true, ↓reduceIte]
        unfold queueActiveWF at hq
        cases hqq : s.probe.queue <;> rw [hqq] at hq
        · dsimp only
          by_cases hfo : s.probe.flagOptimized = true
          · have hnfo : (!s.probe.flagOptimized) = false := by simp [hfo]
            simp only [hfo, ↓reduceIte] at hq
            have hnb1 : (TextState.int3 == .jmp32 || TextState.int3 == .brokenJmp) = false := rfl
            have hnb2 : (TextState.orig == .jmp32 || TextState.orig == .brokenJmp) = false := rfl
            simp only [hnfo, Bool.false_eq_true, ↓reduceIte, archUnoptimizeOne,
              kprobeDisabled_def, kprobeGone_def, Bool.or_true, hngF, Bool.not_false, Bool.and_self,
              archDisarmKprobe, hnb1, kickOptimizer_probe, queuedUnopt_def, hnb2]
            refine ⟨by simp [h.noOptinsnUaf], by simp [h.noTailOverwrite], by simp [h.noCorruptText],
                    by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
            unfold ProbeWF
            dsimp only
            simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ⟨by simp [hhashT], hrt, hro, hpostEq, by simp [hleF, hcdEq],
                   by simp [queueActiveWF, genValidProp_curGen, hq.2.1, readerDrainedByGen_curGen h]⟩
          · have hfoF := Bool.eq_false_iff.mpr hfo
            have hnfo : (!s.probe.flagOptimized) = true := by simp [hfoF]
            simp only [hfoF, Bool.false_eq_true, ↓reduceIte, hfdisF, hadF, Bool.or_self] at hq
            have hnb : (s.probe.text == .jmp32 || s.probe.text == .brokenJmp) = false := by simp [hq.2]
            simp only [hnfo, ↓reduceIte, queuedUnopt_def, hqq, Bool.not_false, archDisarmKprobe,
              hnb, Bool.false_eq_true]
            refine ⟨h.noOptinsnUaf, h.noTailOverwrite, h.noCorruptText,
                    rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
            unfold ProbeWF
            dsimp only
            simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hngF]
            exact ⟨by simp [hhashT], hrt, hro, hpostEq, by simp [hleF, hcdEq],
                   by simp [queueActiveWF, hfoF, hq.1]⟩
        · dsimp only
          have hnb1 : (s.probe.text == .jmp32 || s.probe.text == .brokenJmp) = false := by
            simp [hq.2.2.2.1]
          have hnb2 : (TextState.orig == .jmp32 || TextState.orig == .brokenJmp) = false := rfl
          simp only [kprobeDisabled_def, kprobeGone_def, Bool.or_true, hngF, Bool.not_false,
            Bool.and_self, ↓reduceIte, archDisarmKprobe, hnb1, Bool.false_eq_true,
            kprobeUnused_def, hleF, Bool.and_false, kickOptimizer_probe, queuedUnopt_def,
            Bool.not_false, hnb2]
          refine ⟨by simp [h.noOptinsnUaf], by simp [h.noTailOverwrite], by simp [h.noCorruptText],
                  by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
          unfold ProbeWF
          dsimp only
          simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by simp [hhashT], hrt, hro, hpostEq, by simp [hleF, hcdEq],
                 by simp [queueActiveWF, genValidProp_curGen, hq.2.2.1, readerDrainedByGen_curGen h]⟩
        · dsimp only
          have hnb1 : (TextState.int3 == .jmp32 || TextState.int3 == .brokenJmp) = false := rfl
          have hnb2 : (TextState.orig == .jmp32 || TextState.orig == .brokenJmp) = false := rfl
          simp only [↓reduceIte, archUnoptimizeOne, kprobeDisabled_def, kprobeGone_def,
            Bool.or_true, hngF, Bool.not_false, Bool.and_self, archDisarmKprobe,
            hnb1, Bool.false_eq_true, kprobeUnused_def, hleF, Bool.and_false,
            kickOptimizer_probe, queuedUnopt_def, hnb2]
          refine ⟨by simp [h.noOptinsnUaf], by simp [h.noTailOverwrite], by simp [h.noCorruptText],
                  by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
          unfold ProbeWF
          dsimp only
          simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by simp [hhashT], hrt, hro, hpostEq, by simp [hleF, hcdEq],
                 by simp [queueActiveWF, genValidProp_curGen, hq.2.2.1, readerDrainedByGen_curGen h]⟩
        · dsimp only
          simp only [hfdisF, hadF, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hq
          have hnb1 : (s.probe.text == .jmp32 || s.probe.text == .brokenJmp) = false := by
            simp [hq.2.2.2.1]
          have hnb2 : (TextState.orig == .jmp32 || TextState.orig == .brokenJmp) = false := rfl
          simp only [kprobeUnused_def, hleF, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            BEq.rfl, kprobeGone_def, hngF, Bool.not_false, Bool.and_self, archDisarmKprobe,
            hnb1, queuedUnopt_def, hqq, hnb2]
          refine ⟨h.noOptinsnUaf, h.noTailOverwrite, h.noCorruptText,
                  rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          unfold ProbeWF
          dsimp only
          simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by simp [hhashT], hrt, hro, hpostEq, by simp [hleF, hcdEq],
                 by simp [queueActiveWF, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.2]⟩
        · exfalso; simp [hhashT, hqq] at hhashEq
      · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
        by_cases hb2 : (ModelVersion.verifiedFix == .verifiedFix &&
                        s.probe.allocated && s.probe.hashed && queuedUnopt s.probe) = true
        · simp only [hb2, ↓reduceIte]
          have hall : s.probe.allocated = true := by
            revert hb2; cases s.probe.allocated <;> simp
          have hhashT : s.probe.hashed = true := by
            revert hb2; cases s.probe.hashed <;> simp [hall]
          have hquT : queuedUnopt s.probe = true := by
            revert hb2; simp [hall, hhashT]
          cases hqq : s.probe.queue <;> simp [hqq] at hquT
          have hp := h.probeWF
          unfold ProbeWF at hp
          simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
          rcases hp with ⟨_, hrt, hro, hrest⟩
          have hngF : s.probe.flagGone = false := by
            cases hg : s.probe.flagGone with
            | false => rfl
            | true =>
              simp only [hg, ↓reduceIte] at hrest
              rcases hrest.2.2.2.2.2 with ⟨hqn, _⟩ | ⟨_, hqf, _⟩
              · simp [hqq] at hqn
              · simp [hqq] at hqf
          have hfdisT : s.probe.flagDisabled = true := by
            revert hb1; simp [hall, hhashT, hngF]
          simp only [hngF, Bool.false_eq_true, ↓reduceIte] at hrest
          rcases hrest with ⟨hpostEq, hcd, hq⟩
          unfold queueActiveWF at hq; rw [hqq] at hq
          unfold unoptimizeKprobe
          dsimp only
          have hugF : (!s.probe.allocated || kprobeDisarmed s.probe) = false := by
            simp [hall, hqq]
          have hnb1 : (TextState.int3 == .jmp32 || TextState.int3 == .brokenJmp) = false := rfl
          simp only [hugF, Bool.false_eq_true, ↓reduceIte, hqq, archUnoptimizeOne,
            kprobeDisabled_def, kprobeGone_def, Bool.or_true, hngF, Bool.not_false,
            Bool.and_self, archDisarmKprobe, hnb1]
          by_cases hle : (s.probe.child0.isNone && s.probe.child1.isNone) = true
          · simp only [kprobeUnused_def, hall, hfdisT, Bool.true_or, hle, Bool.and_self, ↓reduceIte]
            refine ⟨by simp [h.noOptinsnUaf], by simp [h.noTailOverwrite], by simp [h.noCorruptText],
                    by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
            simp only [kickOptimizer_probe]
            unfold ProbeWF
            dsimp only
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ⟨rfl, hrt, hro, hpostEq, by simp [hle],
                   by simp [queueActiveWF, genValidProp_curGen, hle, readerDrainedByGen_curGen h]⟩
          · have hleF := Bool.eq_false_iff.mpr hle
            simp only [kprobeUnused_def, hleF, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by simp [h.noOptinsnUaf], by simp [h.noTailOverwrite], by simp [h.noCorruptText],
                    by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
            simp only [kickOptimizer_probe]
            unfold ProbeWF
            dsimp only
            simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ⟨by simp [hhashT], hrt, hro, hpostEq, by simpa [hleF] using hcd,
                   by simp [queueActiveWF, genValidProp_curGen, hq.2.2.1, readerDrainedByGen_curGen h]⟩
        · simp only [hb2, Bool.false_eq_true, ↓reduceIte]
          refine ⟨h.noOptinsnUaf, h.noTailOverwrite, h.noCorruptText,
                  rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          have hp := h.probeWF
          unfold ProbeWF at hp ⊢
          dsimp only
          by_cases hall : s.probe.allocated = true
          · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp ⊢
            rcases hp with ⟨hh, hrt, hro, hrest⟩
            refine ⟨hh, hrt, hro, ?_⟩
            by_cases hg : s.probe.flagGone = true
            · simp only [hg, ↓reduceIte] at hrest ⊢; exact hrest
            · have hgF := Bool.eq_false_iff.mpr hg
              simp only [hgF, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
              rcases hrest with ⟨hpe, hcd, hq⟩
              refine ⟨hpe, hcd, ?_⟩
              unfold queueActiveWF at hq ⊢
              cases hqq : s.probe.queue <;> rw [hqq] at hq
              · have hhT : s.probe.hashed = true := by simp [hqq] at hh; exact hh
                have hfdisT : s.probe.flagDisabled = true := by
                  revert hb1; simp [hall, hhT, hgF]
                by_cases hfo : s.probe.flagOptimized = true
                · simp [hfo, hfdisT] at hq
                · have hfoF := Bool.eq_false_iff.mpr hfo
                  simpa [hfoF, hfdisT] using hq
              · have hhT : s.probe.hashed = true := by simp [hqq] at hh; exact hh
                have hfdisT : s.probe.flagDisabled = true := by
                  revert hb1; simp [hall, hhT, hgF]
                simp [hfdisT] at hq
              · have hhT : s.probe.hashed = true := by simp [hqq] at hh; exact hh
                simp [hall, hhT, hqq] at hb2
              · have hhT : s.probe.hashed = true := by simp [hqq] at hh; exact hh
                have hfdisT : s.probe.flagDisabled = true := by
                  revert hb1; simp [hall, hhT, hgF]
                simpa [hfdisT] using hq
              · exact hq
          · have hallF := Bool.eq_false_iff.mpr hall
            simp only [hallF, Bool.not_false, ↓reduceIte] at hp ⊢; exact hp

-- ============================================================================
-- `registerChild` Preservation Lemma
-- ============================================================================

private theorem if_true {α : Sort _} {b : Bool} (h : b = true) {t e : α} :
    (if b then t else e) = t := by
  rw [h]; rfl

private theorem if_false {α : Sort _} {b : Bool} (h : ¬(b = true)) {t e : α} :
    (if b then t else e) = e := by
  cases hb : b with
  | false => rfl
  | true => exact False.elim (h hb)

private theorem wf_ite_true {b : Bool} (hb : b = true) {t e : OptSystemState}
    (ht : OptWellFormed t) : OptWellFormed (if b then t else e) := by
  rw [hb]; exact ht

private theorem wf_ite_false {b : Bool} (hb : ¬(b = true)) {t e : OptSystemState}
    (he : OptWellFormed e) : OptWellFormed (if b then t else e) := by
  rw [if_false hb]; exact he

private theorem peel_let_wf {α : Type} {v : α} {f : α → OptSystemState}
    (h : OptWellFormed (f v)) : OptWellFormed (let x := v; f x) := h

private def setHasPost (s : OptSystemState) (v : Bool) : OptSystemState :=
  { s with probe := { s.probe with hasPost := v } }

private theorem archUnoptimizeOne_setHasPost (s : OptSystemState) (v : Bool) :
    archUnoptimizeOne (setHasPost s v) = setHasPost (archUnoptimizeOne s) v := by
  cases s; cases ‹AggrProbe›; rfl

private theorem archDisarmKprobe_setHasPost (s : OptSystemState) (v : Bool) :
    archDisarmKprobe (setHasPost s v) = setHasPost (archDisarmKprobe s) v := by
  cases s; cases ‹AggrProbe›; unfold archDisarmKprobe setHasPost; dsimp only; split <;> rfl

private theorem kickOptimizer_setHasPost (s : OptSystemState) (v : Bool) :
    kickOptimizer (setHasPost s v) = setHasPost (kickOptimizer s) v := by
  cases s; unfold kickOptimizer setHasPost; dsimp only; split <;> rfl

private theorem clearOpt_setHasPost (s : OptSystemState) (v : Bool) :
    { setHasPost s v with probe := { (setHasPost s v).probe with flagOptimized := false } } =
    setHasPost { s with probe := { s.probe with flagOptimized := false } } v := by
  cases s; cases ‹AggrProbe›; rfl

private theorem setFreeing_setHasPost (s : OptSystemState) (v : Bool) :
    { setHasPost s v with
        probe := { (setHasPost s v).probe with hashed := false, queue := .freeing (setHasPost s v).curGen } } =
    setHasPost { s with probe := { s.probe with hashed := false, queue := .freeing s.curGen } } v := by
  cases s; cases ‹AggrProbe›; rfl

private theorem setCooling_setHasPost (s : OptSystemState) (v : Bool) :
    { setHasPost s v with
        probe := { (setHasPost s v).probe with queue := .cooling (setHasPost s v).curGen } } =
    setHasPost { s with probe := { s.probe with queue := .cooling s.curGen } } v := by
  cases s; cases ‹AggrProbe›; rfl

private theorem unoptimizeKprobe_hasPost_comm (s : OptSystemState) (hpVal : Bool) :
    unoptimizeKprobe .verifiedFix { s with probe := { s.probe with hasPost := hpVal } } true =
    { unoptimizeKprobe .verifiedFix s true with
        probe := { (unoptimizeKprobe .verifiedFix s true).probe with hasPost := hpVal } } := by
  change unoptimizeKprobe .verifiedFix (setHasPost s hpVal) true =
         setHasPost (unoptimizeKprobe .verifiedFix s true) hpVal
  unfold unoptimizeKprobe
  have hguard : (!(setHasPost s hpVal).probe.allocated || kprobeDisarmed (setHasPost s hpVal).probe) =
                (!s.probe.allocated || kprobeDisarmed s.probe) := rfl
  rw [hguard]
  by_cases hg : (!s.probe.allocated || kprobeDisarmed s.probe) = true
  · rw [if_true hg, if_true hg]
  · rw [if_false hg, if_false hg]
    have hq : (setHasPost s hpVal).probe.queue = s.probe.queue := rfl
    rw [hq]
    cases s.probe.queue with
    | none =>
      dsimp only
      have hfo : (!(setHasPost s hpVal).probe.flagOptimized) = (!s.probe.flagOptimized) := rfl
      rw [hfo]
      by_cases hnf : (!s.probe.flagOptimized) = true
      · rw [if_true hnf, if_true hnf]
      · rw [if_false hnf, if_false hnf, if_true rfl, if_true rfl]
        have hsd : ((kprobeDisabled { (archUnoptimizeOne (setHasPost s hpVal)).probe with flagOptimized := false } ||
                     (archUnoptimizeOne (setHasPost s hpVal)).allDisarmed) &&
                    !kprobeGone { (archUnoptimizeOne (setHasPost s hpVal)).probe with flagOptimized := false }) =
                   ((kprobeDisabled { (archUnoptimizeOne s).probe with flagOptimized := false } ||
                     (archUnoptimizeOne s).allDisarmed) &&
                    !kprobeGone { (archUnoptimizeOne s).probe with flagOptimized := false }) := rfl
        by_cases hd : ((kprobeDisabled { (archUnoptimizeOne s).probe with flagOptimized := false } ||
                        (archUnoptimizeOne s).allDisarmed) &&
                       !kprobeGone { (archUnoptimizeOne s).probe with flagOptimized := false }) = true
        · have hdL : ((kprobeDisabled { (archUnoptimizeOne (setHasPost s hpVal)).probe with flagOptimized := false } ||
                       (archUnoptimizeOne (setHasPost s hpVal)).allDisarmed) &&
                      !kprobeGone { (archUnoptimizeOne (setHasPost s hpVal)).probe with flagOptimized := false }) = true :=
            hsd.trans hd
          simp only [hdL, hd, ↓reduceIte]
          rw [archUnoptimizeOne_setHasPost, clearOpt_setHasPost, archDisarmKprobe_setHasPost,
              setCooling_setHasPost, kickOptimizer_setHasPost]
        · have hdF := Bool.eq_false_iff.mpr hd
          have hdLF : ((kprobeDisabled { (archUnoptimizeOne (setHasPost s hpVal)).probe with flagOptimized := false } ||
                        (archUnoptimizeOne (setHasPost s hpVal)).allDisarmed) &&
                       !kprobeGone { (archUnoptimizeOne (setHasPost s hpVal)).probe with flagOptimized := false }) = false :=
            hsd.trans hdF
          simp only [hdLF, hdF, Bool.false_eq_true, ↓reduceIte]
          rw [← kickOptimizer_setHasPost]; congr 1
    | optimizing _ =>
      dsimp only
      have hsd : ((kprobeDisabled { (setHasPost s hpVal).probe with flagOptimized := false } ||
                   (setHasPost s hpVal).allDisarmed) &&
                  !kprobeGone { (setHasPost s hpVal).probe with flagOptimized := false }) =
                 ((kprobeDisabled { s.probe with flagOptimized := false } || s.allDisarmed) &&
                  !kprobeGone { s.probe with flagOptimized := false }) := rfl
      by_cases hd : ((kprobeDisabled { s.probe with flagOptimized := false } || s.allDisarmed) &&
                     !kprobeGone { s.probe with flagOptimized := false }) = true
      · have hdL := hsd.trans hd
        simp only [hdL, hd, ↓reduceIte]
        have hun : (true && kprobeUnused (archDisarmKprobe { setHasPost s hpVal with
                      probe := { (setHasPost s hpVal).probe with flagOptimized := false } }).probe) =
                   (true && kprobeUnused (archDisarmKprobe { s with
                      probe := { s.probe with flagOptimized := false } }).probe) := by
          rw [clearOpt_setHasPost, archDisarmKprobe_setHasPost]; rfl
        by_cases hu : (true && kprobeUnused (archDisarmKprobe { s with
                         probe := { s.probe with flagOptimized := false } }).probe) = true
        · have huL := hun.trans hu
          simp only [huL, hu, ↓reduceIte]
          rw [clearOpt_setHasPost, archDisarmKprobe_setHasPost,
              setFreeing_setHasPost, kickOptimizer_setHasPost]
        · have huF := Bool.eq_false_iff.mpr hu
          have huLF := hun.trans huF
          simp only [huLF, huF, Bool.false_eq_true, ↓reduceIte]
          rw [clearOpt_setHasPost, archDisarmKprobe_setHasPost,
              setCooling_setHasPost, kickOptimizer_setHasPost]
      · have hdF := Bool.eq_false_iff.mpr hd
        have hdLF := hsd.trans hdF
        simp only [hdLF, hdF, Bool.false_eq_true, ↓reduceIte]
        have hun : (true && kprobeUnused { (setHasPost s hpVal).probe with flagOptimized := false }) =
                   (true && kprobeUnused { s.probe with flagOptimized := false }) := rfl
        by_cases hu : (true && kprobeUnused { s.probe with flagOptimized := false }) = true
        · have huL := hun.trans hu
          simp only [huL, hu, ↓reduceIte]
          rw [← kickOptimizer_setHasPost]; congr 1
        · have huF := Bool.eq_false_iff.mpr hu
          have huLF := hun.trans huF
          simp only [huLF, huF, Bool.false_eq_true, ↓reduceIte]
          rw [← kickOptimizer_setHasPost]; congr 1
    | unoptimizing _ =>
      dsimp only
      rw [if_true rfl, if_true rfl]
      have hsd : ((kprobeDisabled { (archUnoptimizeOne (setHasPost s hpVal)).probe with flagOptimized := false } ||
                   (archUnoptimizeOne (setHasPost s hpVal)).allDisarmed) &&
                  !kprobeGone { (archUnoptimizeOne (setHasPost s hpVal)).probe with flagOptimized := false }) =
                 ((kprobeDisabled { (archUnoptimizeOne s).probe with flagOptimized := false } ||
                   (archUnoptimizeOne s).allDisarmed) &&
                  !kprobeGone { (archUnoptimizeOne s).probe with flagOptimized := false }) := rfl
      by_cases hd : ((kprobeDisabled { (archUnoptimizeOne s).probe with flagOptimized := false } ||
                      (archUnoptimizeOne s).allDisarmed) &&
                     !kprobeGone { (archUnoptimizeOne s).probe with flagOptimized := false }) = true
      · have hdL := hsd.trans hd
        simp only [hdL, hd, ↓reduceIte]
        have hun : kprobeUnused (archDisarmKprobe { archUnoptimizeOne (setHasPost s hpVal) with
                     probe := { (archUnoptimizeOne (setHasPost s hpVal)).probe with flagOptimized := false } }).probe =
                   kprobeUnused (archDisarmKprobe { archUnoptimizeOne s with
                     probe := { (archUnoptimizeOne s).probe with flagOptimized := false } }).probe := by
          rw [archUnoptimizeOne_setHasPost, clearOpt_setHasPost, archDisarmKprobe_setHasPost]; rfl
        by_cases hu : kprobeUnused (archDisarmKprobe { archUnoptimizeOne s with
                        probe := { (archUnoptimizeOne s).probe with flagOptimized := false } }).probe = true
        · have huL := hun.trans hu
          simp only [huL, hu, ↓reduceIte]
          rw [archUnoptimizeOne_setHasPost, clearOpt_setHasPost, archDisarmKprobe_setHasPost,
              setFreeing_setHasPost, kickOptimizer_setHasPost]
        · have huF := Bool.eq_false_iff.mpr hu
          have huLF := hun.trans huF
          simp only [huLF, huF, Bool.false_eq_true, ↓reduceIte]
          rw [archUnoptimizeOne_setHasPost, clearOpt_setHasPost, archDisarmKprobe_setHasPost,
              setCooling_setHasPost, kickOptimizer_setHasPost]
      · have hdF := Bool.eq_false_iff.mpr hd
        have hdLF := hsd.trans hdF
        simp only [hdLF, hdF, Bool.false_eq_true, ↓reduceIte]
        have hun : kprobeUnused { (archUnoptimizeOne (setHasPost s hpVal)).probe with flagOptimized := false } =
                   kprobeUnused { (archUnoptimizeOne s).probe with flagOptimized := false } := rfl
        by_cases hu : kprobeUnused { (archUnoptimizeOne s).probe with flagOptimized := false } = true
        · have huL := hun.trans hu
          simp only [huL, hu, ↓reduceIte]
          rw [← kickOptimizer_setHasPost]; congr 1
        · have huF := Bool.eq_false_iff.mpr hu
          have huLF := hun.trans huF
          simp only [huLF, huF, Bool.false_eq_true, ↓reduceIte]
          rw [← kickOptimizer_setHasPost]; congr 1
    | cooling _ =>
      dsimp only
      have hun : (true && kprobeUnused (setHasPost s hpVal).probe) =
                 (true && kprobeUnused s.probe) := rfl
      rw [hun]
      by_cases hu : (true && kprobeUnused s.probe) = true
      · rw [if_true hu, if_true hu]
        have hng : (!kprobeGone (setHasPost s hpVal).probe) = (!kprobeGone s.probe) := rfl
        rw [hng]
        by_cases hg1 : (!kprobeGone s.probe) = true
        · rw [if_true hg1, if_true hg1, archDisarmKprobe_setHasPost,
              setFreeing_setHasPost, kickOptimizer_setHasPost]
        · rw [if_false hg1, if_false hg1, setFreeing_setHasPost, kickOptimizer_setHasPost]
      · rw [if_false hu, if_false hu]
        have hc2 : ((ModelVersion.verifiedFix == .verifiedFix && true &&
                     (setHasPost s hpVal).allDisarmed) && !kprobeGone (setHasPost s hpVal).probe) =
                   ((ModelVersion.verifiedFix == .verifiedFix && true &&
                     s.allDisarmed) && !kprobeGone s.probe) := rfl
        rw [hc2]
        by_cases hd2 : ((ModelVersion.verifiedFix == .verifiedFix && true &&
                         s.allDisarmed) && !kprobeGone s.probe) = true
        · rw [if_true hd2, if_true hd2, archDisarmKprobe_setHasPost]
        · rw [if_false hd2, if_false hd2]
    | freeing _ =>
      rfl

private theorem registerChild_attach_and_arm_wf {s4 : OptSystemState}
    (cid : ChildId) (disabled hasPost : Bool)
    (hf1 : s4.optinsnUafFault = false)
    (hf2 : s4.tailOverwriteFault = false)
    (hf3 : s4.corruptTextFault = false)
    (hg0 : s4.gen0.ready = true → s4.gen0.inFlight = true)
    (hg1 : s4.gen1.ready = true → s4.gen1.inFlight = true)
    (hw  : (getGenPair s4.gen0 s4.gen1 s4.curGen).inFlight = false)
    (hsib : sibValidProp s4.allDisarmed s4.curGen s4.gen0 s4.gen1 s4.sibling)
    (hall : s4.probe.allocated = true)
    (hhash : s4.probe.hashed = true)
    (hng  : s4.probe.flagGone = false)
    (hnotFree : ∀ g, s4.probe.queue ≠ .freeing g)
    (hslot : s4.probe.getChild cid = none)
    (hrt  : readerValidProp s4.gen0 s4.gen1 s4.probe.tailReaders)
    (hro  : readerValidProp s4.gen0 s4.gen1 s4.probe.optinsnReaders)
    (hpost : s4.probe.hasPost = (hasPost || otherChildHasPost s4.probe cid))
    (hfdis_rel : disabled = true →
      if (s4.probe.child0.isNone && s4.probe.child1.isNone) then
        s4.probe.flagDisabled = true
      else
        s4.probe.flagDisabled = aggrChildrenDisabled s4.probe)
    (hq4 : queueActiveWF s4.allowOptimization s4.allDisarmed s4.curGen s4.gen0 s4.gen1
             s4.sibling s4.probe) :
    OptWellFormed (
      let child : ChildProbe := { disabled := disabled, hasPost := hasPost }
      let s5 := { s4 with probe := s4.probe.setChild cid (some child) }
      if kprobeDisabled s5.probe && !disabled then
        let s6 := { s5 with probe := { s5.probe with flagDisabled := false } }
        if !s6.allDisarmed then armAggrKprobe .verifiedFix s6 else s6
      else s5) := by
  apply peel_let_wf
  apply peel_let_wf
  let child : ChildProbe := { disabled := disabled, hasPost := hasPost }
  let p5 := s4.probe.setChild cid (some child)
  have hp5_all : p5.allocated = true := by cases cid <;> simp [p5, AggrProbe.setChild, hall]
  have hp5_hash : p5.hashed = true := by cases cid <;> simp [p5, AggrProbe.setChild, hhash]
  have hp5_ng : p5.flagGone = false := by cases cid <;> simp [p5, AggrProbe.setChild, hng]
  have hp5_fdis : p5.flagDisabled = s4.probe.flagDisabled := by
    cases cid <;> simp [p5, AggrProbe.setChild]
  have hp5_fopt : p5.flagOptimized = s4.probe.flagOptimized := by
    cases cid <;> simp [p5, AggrProbe.setChild]
  have hp5_optr : p5.optReady = s4.probe.optReady := by
    cases cid <;> simp [p5, AggrProbe.setChild]
  have hp5_hasPost : p5.hasPost = s4.probe.hasPost := by
    cases cid <;> simp [p5, AggrProbe.setChild]
  have hp5_q : p5.queue = s4.probe.queue := by cases cid <;> simp [p5, AggrProbe.setChild]
  have hp5_txt : p5.text = s4.probe.text := by cases cid <;> simp [p5, AggrProbe.setChild]
  have hp5_tr : p5.tailReaders = s4.probe.tailReaders := by
    cases cid <;> simp [p5, AggrProbe.setChild]
  have hp5_or : p5.optinsnReaders = s4.probe.optinsnReaders := by
    cases cid <;> simp [p5, AggrProbe.setChild]
  have hp5_le : (p5.child0.isNone && p5.child1.isNone) = false := by
    cases cid <;> simp [p5, AggrProbe.setChild]
  have hp5_postEq : p5.hasPost = (childHasPostOpt p5.child0 || childHasPostOpt p5.child1) := by
    rw [hp5_hasPost, hpost]
    cases cid with
    | c0 => simp [p5, AggrProbe.setChild, otherChildHasPost, childHasPostOpt, child]
    | c1 =>
      simp [p5, AggrProbe.setChild, otherChildHasPost, childHasPostOpt, child]
      exact Bool.or_comm _ _
  have hp5_hashEq : (p5.hashed = !queuedFreeing p5) := by
    rw [hp5_hash, queuedFreeing_def, hp5_q]
    cases hqq : s4.probe.queue
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hnotFree _ hqq)
  cases disabled with
  | true =>
    have hfdis_rel' := hfdis_rel rfl
    apply wf_ite_false (by simp)
    have hp5_acd : p5.flagDisabled = (childDisabledOpt p5.child0 && childDisabledOpt p5.child1) := by
      rw [hp5_fdis]
      by_cases hle4 : (s4.probe.child0.isNone && s4.probe.child1.isNone) = true
      · simp only [hle4, ↓reduceIte] at hfdis_rel'
        rw [hfdis_rel']
        cases cid <;> simp [p5, AggrProbe.setChild, child] at hle4 ⊢ <;>
          cases hc0 : s4.probe.child0 <;> cases hc1 : s4.probe.child1 <;>
          simp_all [childDisabledOpt]
      · simp only [hle4, Bool.false_eq_true, ↓reduceIte, aggrChildrenDisabled_def] at hfdis_rel'
        rw [hfdis_rel']
        cases cid <;> simp [AggrProbe.getChild] at hslot <;>
          simp [p5, AggrProbe.setChild, hslot, childDisabledOpt, child]
    refine ⟨hf1, hf2, hf3, hg0, hg1, hw, hsib, ?_⟩
    change ProbeWF s4.allowOptimization s4.allDisarmed s4.curGen s4.gen0 s4.gen1 s4.sibling p5
    unfold ProbeWF
    simp only [hp5_all, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp5_ng]
    refine ⟨hp5_hashEq, by simpa [hp5_tr] using hrt, by simpa [hp5_or] using hro,
            hp5_postEq, by simp [hp5_le, hp5_acd], ?_⟩
    unfold queueActiveWF at hq4 ⊢
    rw [hp5_q, hp5_fopt, hp5_txt, hp5_optr, hp5_fdis, hp5_hasPost, hp5_tr, hp5_or]
    cases hqq : s4.probe.queue <;> rw [hqq] at hq4
    · exact hq4
    · exact hq4
    · exact hq4
    · exact hq4
    · exact False.elim (hnotFree _ hqq)
  | false =>
    have hp5_acdF : aggrChildrenDisabled p5 = false := by
      cases cid <;> simp [p5, AggrProbe.setChild, childDisabledOpt, child]
    have hp5_acdF_exp : (childDisabledOpt p5.child0 && childDisabledOpt p5.child1) = false := hp5_acdF
    by_cases hfdis4 : s4.probe.flagDisabled = true
    · rw [if_true (by dsimp only; change (kprobeDisabled p5 && !false) = true; simp [hp5_fdis, hfdis4])]
      apply peel_let_wf
      by_cases had : s4.allDisarmed = true
      · rw [if_false (by simp [had])]
        refine ⟨hf1, hf2, hf3, hg0, hg1, hw, hsib, ?_⟩
        change ProbeWF s4.allowOptimization s4.allDisarmed s4.curGen s4.gen0 s4.gen1 s4.sibling
                 { p5 with flagDisabled := false }
        unfold ProbeWF
        dsimp only
        simp only [hp5_all, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp5_ng]
        refine ⟨by simpa [queuedFreeing_def] using hp5_hashEq,
                by simpa [hp5_tr] using hrt,
                by simpa [hp5_or] using hro,
                hp5_postEq,
                by simp [hp5_le, hp5_acdF_exp], ?_⟩
        unfold queueActiveWF at hq4 ⊢
        dsimp only
        rw [hp5_q, hp5_fopt, hp5_txt, hp5_optr, hp5_hasPost, hp5_tr, hp5_or]
        cases hqq : s4.probe.queue <;> rw [hqq] at hq4
        · by_cases hfo : s4.probe.flagOptimized = true
          · simp [hfo, had] at hq4
          · have hfoF := Bool.eq_false_iff.mpr hfo
            simp only [hfoF, Bool.false_eq_true, ↓reduceIte] at hq4 ⊢
            simpa [had] using hq4
        · simp [had] at hq4
        · simp [had] at hq4
        · simpa [had] using hq4
        · exact False.elim (hnotFree _ hqq)
      · have hadF := Bool.eq_false_iff.mpr had
        rw [if_true (by simp [hadF])]
        have hs6_eq :
            ({ { s4 with probe := s4.probe.setChild cid (some { disabled := false, hasPost := hasPost }) } with
                 probe := { ({ s4 with probe := s4.probe.setChild cid (some { disabled := false, hasPost := hasPost }) }).probe with
                              flagDisabled := false } } : OptSystemState) =
            { s4 with probe := { p5 with flagDisabled := false } } := by
          cases s4; rfl
        rw [hs6_eq]
        apply armAggrKprobe_from_pre_wf
          { s4 with probe := { p5 with flagDisabled := false } }
          hf1 hf2 hf3 hg0 hg1 hw hsib hadF
          hp5_all hp5_hash hp5_ng rfl hp5_le hp5_acdF hp5_postEq
          (by simpa [hp5_tr] using hrt)
          (by simpa [hp5_or] using hro)
        dsimp only
        rw [hp5_q, hp5_fopt, hp5_txt, hp5_optr, hp5_or]
        unfold queueActiveWF at hq4
        cases hqq : s4.probe.queue <;> rw [hqq] at hq4
        · by_cases hfo : s4.probe.flagOptimized = true
          · simp [hfo, hfdis4] at hq4
          · have hfoF := Bool.eq_false_iff.mpr hfo
            simp only [hfoF, Bool.false_eq_true, ↓reduceIte, hfdis4, Bool.true_or] at hq4
            exact Or.inl ⟨rfl, hfoF, hq4.1, Or.inl hq4.2⟩
        · simp [hfdis4] at hq4
        · exact Or.inr (Or.inr ⟨_, rfl, hq4.1, hq4.2.1, hq4.2.2.1, hq4.2.2.2.1, hq4.2.2.2.2.2⟩)
        · simp only [hfdis4, Bool.true_or, ↓reduceIte] at hq4
          exact Or.inr (Or.inl ⟨_, rfl, hq4.1, hq4.2.1, hq4.2.2.1, Or.inl hq4.2.2.2.1, hq4.2.2.2.2⟩)
        · exact False.elim (hnotFree _ hqq)
    · have hfdis4F := Bool.eq_false_iff.mpr hfdis4
      rw [if_false (by dsimp only; change ¬((kprobeDisabled p5 && !false) = true); simp [hp5_fdis, hfdis4F, hp5_ng])]
      refine ⟨hf1, hf2, hf3, hg0, hg1, hw, hsib, ?_⟩
      change ProbeWF s4.allowOptimization s4.allDisarmed s4.curGen s4.gen0 s4.gen1 s4.sibling p5
      unfold ProbeWF
      simp only [hp5_all, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp5_ng]
      refine ⟨hp5_hashEq, by simpa [hp5_tr] using hrt, by simpa [hp5_or] using hro,
              hp5_postEq, by simp [hp5_le, hp5_fdis, hfdis4F, hp5_acdF_exp], ?_⟩
      unfold queueActiveWF at hq4 ⊢
      rw [hp5_q, hp5_fopt, hp5_txt, hp5_optr, hp5_fdis, hp5_hasPost, hp5_tr, hp5_or]
      cases hqq : s4.probe.queue <;> rw [hqq] at hq4
      · exact hq4
      · exact hq4
      · exact hq4
      · exact hq4
      · exact False.elim (hnotFree _ hqq)

private theorem registerChild_tail_wf {s1 : OptSystemState} (hs1 : OptWellFormed s1)
    (cid : ChildId) (disabled hasPost canOpt : Bool)
    (hall1 : s1.probe.allocated = true)
    (hhash1 : s1.probe.hashed = true)
    (hslot1 : s1.probe.getChild cid = none)
    (hcoolIfUnused : kprobeUnused s1.probe = true → s1.probe.flagGone = false →
                     ∃ g, s1.probe.queue = .cooling g) :
    OptWellFormed (
      let s2 :=
        if kprobeGone s1.probe then
          let c0' := if cid == .c0 then none else none
          let c1' := if cid == .c1 then none else none
          { s1 with probe := { s1.probe with
              optReady := canOpt, flagGone := false, flagDisabled := true,
              flagOptimized := false, hasPost := false, text := .orig,
              child0 := c0', child1 := c1' } }
        else s1
      let s3 := if hasPost && !s2.probe.hasPost then
                  { s2 with probe := { s2.probe with hasPost := true } }
                else s2
      let s4 := if hasPost && !kprobeUnused s3.probe then
                  unoptimizeKprobe .verifiedFix s3 true
                else s3
      let child : ChildProbe := { disabled := disabled, hasPost := hasPost }
      let s5 := { s4 with probe := s4.probe.setChild cid (some child) }
      if kprobeDisabled s5.probe && !disabled then
        let s6 := { s5 with probe := { s5.probe with flagDisabled := false } }
        if !s6.allDisarmed then armAggrKprobe .verifiedFix s6 else s6
      else s5) := by
  have hp1 := hs1.probeWF
  unfold ProbeWF at hp1
  simp only [hall1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp1
  rcases hp1 with ⟨hhashEq1, hrt1, hro1, hrest1⟩
  have hnotFree1 : ∀ g, s1.probe.queue ≠ .freeing g := by
    intro g hqf; simp [hhash1, hqf] at hhashEq1
  have hc0_none : (if cid == .c0 then (none : Option ChildProbe) else none) = none := by
    cases cid <;> rfl
  have hc1_none : (if cid == .c1 then (none : Option ChildProbe) else none) = none := by
    cases cid <;> rfl
  by_cases hg1 : s1.probe.flagGone = true
  · rw [if_true (by simp [hg1] : kprobeGone s1.probe = true)]
    apply peel_let_wf
    simp only [hg1, ↓reduceIte] at hrest1
    rcases hrest1.2.2.2.2.2 with ⟨hqn1, _⟩ | ⟨g, hqf1, _⟩
    · rw [hc0_none, hc1_none]
      have hs3_eq :
        (if hasPost && !({ s1 with probe := { s1.probe with
            optReady := canOpt, flagGone := false, flagDisabled := true,
            flagOptimized := false, hasPost := false, text := .orig,
            child0 := none, child1 := none } }).probe.hasPost then
          { s1 with probe := { s1.probe with
              optReady := canOpt, flagGone := false, flagDisabled := true,
              flagOptimized := false, hasPost := true, text := .orig,
              child0 := none, child1 := none } }
         else
          { s1 with probe := { s1.probe with
              optReady := canOpt, flagGone := false, flagDisabled := true,
              flagOptimized := false, hasPost := false, text := .orig,
              child0 := none, child1 := none } }) =
        { s1 with probe := { s1.probe with
            optReady := canOpt, flagGone := false, flagDisabled := true,
            flagOptimized := false, hasPost := hasPost, text := .orig,
            child0 := none, child1 := none } } := by
        cases hasPost <;> rfl
      rw [hs3_eq]
      apply peel_let_wf
      rw [if_false (by simp [hall1] : ¬((hasPost && !kprobeUnused { s1.probe with
          optReady := canOpt, flagGone := false, flagDisabled := true,
          flagOptimized := false, hasPost := hasPost, text := .orig,
          child0 := none, child1 := none }) = true))]
      apply peel_let_wf
      apply registerChild_attach_and_arm_wf cid disabled hasPost
      · exact hs1.noOptinsnUaf
      · exact hs1.noTailOverwrite
      · exact hs1.noCorruptText
      · exact hs1.gen0Ready
      · exact hs1.gen1Ready
      · exact hs1.waitingRoomIdle
      · exact hs1.sibWF
      · exact hall1
      · exact hhash1
      · rfl
      · dsimp only; rw [hqn1]; simp
      · cases cid <;> rfl
      · exact hrt1
      · exact hro1
      · cases cid <;> simp [otherChildHasPost, childHasPostOpt]
      · intro _; simp
      · dsimp only; simp [queueActiveWF, hqn1, hrest1.2.2.2.2.1]
    · exact False.elim (hnotFree1 g hqf1)
  · have hg1F := Bool.eq_false_iff.mpr hg1
    rw [if_false (by simp [hg1F] : ¬(kprobeGone s1.probe = true))]
    apply peel_let_wf
    simp only [hg1F, Bool.false_eq_true, ↓reduceIte] at hrest1
    rcases hrest1 with ⟨hpostEq1, hcd1, hq1⟩
    by_cases hun1 : kprobeUnused s1.probe = true
    · rcases hcoolIfUnused hun1 hg1F with ⟨gCool, hqCool⟩
      have hle1 : (s1.probe.child0.isNone && s1.probe.child1.isNone) = true := by
        have hun1' := hun1
        simp only [kprobeUnused_def, Bool.and_eq_true] at hun1'
        simp [hun1'.2.1, hun1'.2.2]
      have hc0_1 : s1.probe.child0 = none := by
        cases hc0 : s1.probe.child0 <;> simp [hc0] at hle1; rfl
      have hc1_1 : s1.probe.child1 = none := by
        cases hc1 : s1.probe.child1 <;> simp [hc0_1, hc1] at hle1; rfl
      have hpostF1 : s1.probe.hasPost = false := by
        simp [hc0_1, hc1_1, childHasPostOpt] at hpostEq1; exact hpostEq1
      have hfdisT1 : s1.probe.flagDisabled = true := by
        simp [hle1] at hcd1; exact hcd1.1
      apply peel_let_wf
      let s3 := if hasPost && !s1.probe.hasPost then
                  { s1 with probe := { s1.probe with hasPost := true } }
                else s1
      have hs3_unused : kprobeUnused s3.probe = true := by
        dsimp only [s3]; split <;> simpa [kprobeUnused_def] using hun1
      have hcond4F : ¬((hasPost && !kprobeUnused s3.probe) = true) := by
        rw [hs3_unused]; simp
      rw [if_false hcond4F]
      apply peel_let_wf
      have hs3_hp : s3.probe.hasPost = hasPost := by
        dsimp only [s3]; rw [hpostF1]; cases hasPost <;> simp [hpostF1]
      have hs3_other : otherChildHasPost s3.probe cid = false := by
        dsimp only [s3]; cases hasPost <;> rw [hpostF1] <;> cases cid <;>
          simp [otherChildHasPost, hc0_1, hc1_1, childHasPostOpt]
      apply registerChild_attach_and_arm_wf cid disabled hasPost
      · split <;> exact hs1.noOptinsnUaf
      · split <;> exact hs1.noTailOverwrite
      · split <;> exact hs1.noCorruptText
      · split <;> exact hs1.gen0Ready
      · split <;> exact hs1.gen1Ready
      · split <;> exact hs1.waitingRoomIdle
      · split <;> exact hs1.sibWF
      · split <;> exact hall1
      · split <;> exact hhash1
      · split <;> exact hg1F
      · split <;> exact hnotFree1
      · split <;> exact hslot1
      · split <;> exact hrt1
      · split <;> exact hro1
      · change s3.probe.hasPost = (hasPost || otherChildHasPost s3.probe cid)
        rw [hs3_hp, hs3_other]; simp
      · intro _; split <;> simp [hfdisT1]
      · by_cases hc3 : (hasPost && !s1.probe.hasPost) = true <;>
          simp only [hc3, Bool.false_eq_true, ↓reduceIte] <;>
          simpa [queueActiveWF, hqCool] using hq1
    · have hun1F := Bool.eq_false_iff.mpr hun1
      have hle1F : (s1.probe.child0.isNone && s1.probe.child1.isNone) = false := by
        cases hle : (s1.probe.child0.isNone && s1.probe.child1.isNone) with
        | false => rfl
        | true =>
          simp only [hle, ↓reduceIte] at hcd1
          simp [kprobeUnused_def, hall1, hcd1.1, hle] at hun1F
      cases hasPost with
      | false =>
        rw [if_false (by simp : ¬((false && !s1.probe.hasPost) = true))]
        apply peel_let_wf
        rw [if_false (by simp : ¬((false && !kprobeUnused s1.probe) = true))]
        apply peel_let_wf
        have hpost1_rel : s1.probe.hasPost = (false || otherChildHasPost s1.probe cid) := by
          rw [hpostEq1]
          cases cid <;> simp [AggrProbe.getChild] at hslot1 <;>
            simp [otherChildHasPost, hslot1, childHasPostOpt]
        apply registerChild_attach_and_arm_wf cid disabled false
        · exact hs1.noOptinsnUaf
        · exact hs1.noTailOverwrite
        · exact hs1.noCorruptText
        · exact hs1.gen0Ready
        · exact hs1.gen1Ready
        · exact hs1.waitingRoomIdle
        · exact hs1.sibWF
        · exact hall1
        · exact hhash1
        · exact hg1F
        · exact hnotFree1
        · exact hslot1
        · exact hrt1
        · exact hro1
        · exact hpost1_rel
        · intro _; simpa [hle1F] using hcd1
        · exact hq1
      | true =>
        have hs3_eq :
          (if true && !s1.probe.hasPost then
            { s1 with probe := { s1.probe with hasPost := true } }
           else s1) = { s1 with probe := { s1.probe with hasPost := true } } := by
          cases hhp : s1.probe.hasPost
          · rfl
          · rw [if_false (by simp)]
            cases s1 with | mk ao ad cg g0 g1 ot p sb f1 f2 f3 =>
            cases p; dsimp only at hhp; subst hhp; rfl
        rw [hs3_eq]
        apply peel_let_wf
        rw [if_true (by simp [kprobeUnused_def, hle1F] :
          (true && !kprobeUnused { s1.probe with hasPost := true }) = true)]
        rw [unoptimizeKprobe_hasPost_comm s1 true]
        apply peel_let_wf
        have hsu : OptWellFormed (unoptimizeKprobe .verifiedFix s1 true) :=
          unoptimizeKprobe_preserves_wf hs1 true
        have hsu_all : (unoptimizeKprobe .verifiedFix s1 true).probe.allocated = true := by
          simp [hall1]
        have hsu_ng : (unoptimizeKprobe .verifiedFix s1 true).probe.flagGone = false := by
          simp [hg1F]
        have hsu_noOpt := unoptimizeKprobe_force_not_active_opt hs1 hsu_all hsu_ng
        have hsu_leF : ((unoptimizeKprobe .verifiedFix s1 true).probe.child0.isNone &&
                        (unoptimizeKprobe .verifiedFix s1 true).probe.child1.isNone) = false := by
          simp [hle1F]
        have hsu_slot : (unoptimizeKprobe .verifiedFix s1 true).probe.getChild cid = none := by
          cases cid <;> simp [AggrProbe.getChild] at hslot1 ⊢ <;> exact hslot1
        generalize unoptimizeKprobe .verifiedFix s1 true = su at hsu hsu_all hsu_ng hsu_noOpt hsu_leF hsu_slot ⊢
        have hsu_notFree : ∀ g, su.probe.queue ≠ .freeing g := by
          intro g hqf
          have hpsu := hsu.probeWF
          unfold ProbeWF at hpsu
          simp only [hsu_all, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsu_ng] at hpsu
          rcases hpsu with ⟨_, _, _, _, _, hqsu⟩
          unfold queueActiveWF at hqsu; rw [hqf] at hqsu
          rw [hqsu.2.1] at hsu_leF; contradiction
        have hpsu := hsu.probeWF
        unfold ProbeWF at hpsu
        simp only [hsu_all, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsu_ng] at hpsu
        rcases hpsu with ⟨hsu_hashEq, hsu_rt, hsu_ro, _, hsu_cd, hsu_q⟩
        have hsu_hash : su.probe.hashed = true := by
          rw [hsu_hashEq, queuedFreeing_def]
          cases hqq : su.probe.queue
          · rfl
          · rfl
          · rfl
          · rfl
          · exact False.elim (hsu_notFree _ hqq)
        apply registerChild_attach_and_arm_wf cid disabled true
        · exact hsu.noOptinsnUaf
        · exact hsu.noTailOverwrite
        · exact hsu.noCorruptText
        · exact hsu.gen0Ready
        · exact hsu.gen1Ready
        · exact hsu.waitingRoomIdle
        · exact hsu.sibWF
        · exact hsu_all
        · exact hsu_hash
        · exact hsu_ng
        · dsimp only; exact hsu_notFree
        · cases cid <;> simp [AggrProbe.getChild] at hsu_slot ⊢ <;> exact hsu_slot
        · exact hsu_rt
        · exact hsu_ro
        · simp
        · intro _; dsimp only; simpa [hsu_leF, aggrChildrenDisabled_def] using hsu_cd
        · unfold queueActiveWF at hsu_q ⊢
          dsimp only
          cases hqq : su.probe.queue <;> rw [hqq] at hsu_q
          · simp only [hsu_noOpt.1, Bool.false_eq_true, ↓reduceIte] at hsu_q ⊢
            exact hsu_q
          · exact False.elim (hsu_noOpt.2.1 _ hqq)
          · exact False.elim (hsu_noOpt.2.2 _ hqq)
          · exact hsu_q
          · exact False.elim (hsu_notFree _ hqq)

private theorem unoptimize_reused_unopt_eq (s : OptSystemState) (gU : GenId)
    (hall : s.probe.allocated = true)
    (hngF : s.probe.flagGone = false)
    (hadF : s.allDisarmed = false)
    (hqqU : s.probe.queue = .unoptimizing gU) :
    unoptimizeKprobe .verifiedFix
      { s with probe := { s.probe with flagDisabled := false } } true =
    kickOptimizer
      { s with probe := { s.probe with flagDisabled := false, flagOptimized := false,
                                       text := .int3, queue := .cooling s.curGen } } := by
  unfold unoptimizeKprobe
  dsimp only
  rw [if_false (by simp [hall, hngF])]
  rw [hqqU]
  dsimp only
  rw [if_true rfl]
  dsimp only [archUnoptimizeOne]
  simp only [kprobeDisabled_def, kprobeGone_def, kprobeUnused_def, hngF, hadF,
    Bool.or_self, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem text_armed_eq (ad dis : Bool) :
    (if (!ad && !dis) = true then TextState.int3 else TextState.orig) =
    (if (dis || ad) = true then TextState.orig else TextState.int3) := by
  cases ad <;> cases dis <;> rfl

private theorem registerChild_reused_tail_wf {s1 : OptSystemState}
    (cid : ChildId) (hasPost canOpt : Bool)
    (hf1 : s1.optinsnUafFault = false)
    (hf2 : s1.tailOverwriteFault = false)
    (hf3 : s1.corruptTextFault = false)
    (hg0 : s1.gen0.ready = true → s1.gen0.inFlight = true)
    (hg1 : s1.gen1.ready = true → s1.gen1.inFlight = true)
    (hw  : (getGenPair s1.gen0 s1.gen1 s1.curGen).inFlight = false)
    (hsib : sibValidProp s1.allDisarmed s1.curGen s1.gen0 s1.gen1 s1.sibling)
    (hall : s1.probe.allocated = true)
    (hhash : s1.probe.hashed = true)
    (hng  : s1.probe.flagGone = false)
    (hfdis : s1.probe.flagDisabled = false)
    (hpost : s1.probe.hasPost = false)
    (hc0  : s1.probe.child0 = none)
    (hc1  : s1.probe.child1 = none)
    (hrt  : readerValidProp s1.gen0 s1.gen1 s1.probe.tailReaders)
    (hro  : readerValidProp s1.gen0 s1.gen1 s1.probe.optinsnReaders)
    (hcases :
      (s1.probe.queue = .none ∧ s1.probe.flagOptimized = true ∧
       s1.probe.text = .jmp32 ∧ s1.probe.optReady = true ∧
       s1.allDisarmed = false ∧ s1.allowOptimization = true ∧
       siblingDisarmed s1.sibling = true) ∨
      (s1.probe.queue = .cooling s1.curGen ∧ s1.probe.flagOptimized = false ∧
       s1.probe.text = .int3 ∧ s1.probe.optReady = true ∧
       s1.allDisarmed = false ∧
       readerDrainedByGen s1.gen0 s1.gen1 s1.curGen s1.probe.optinsnReaders)) :
    OptWellFormed (
      let s2 :=
        if kprobeGone s1.probe then
          let c0' := if cid == .c0 then none else none
          let c1' := if cid == .c1 then none else none
          { s1 with probe := { s1.probe with
              optReady := canOpt, flagGone := false, flagDisabled := true,
              flagOptimized := false, hasPost := false, text := .orig,
              child0 := c0', child1 := c1' } }
        else s1
      let s3 := if hasPost && !s2.probe.hasPost then
                  { s2 with probe := { s2.probe with hasPost := true } }
                else s2
      let s4 := if hasPost && !kprobeUnused s3.probe then
                  unoptimizeKprobe .verifiedFix s3 true
                else s3
      let child : ChildProbe := { disabled := false, hasPost := hasPost }
      let s5 := { s4 with probe := s4.probe.setChild cid (some child) }
      if kprobeDisabled s5.probe && !false then
        let s6 := { s5 with probe := { s5.probe with flagDisabled := false } }
        if !s6.allDisarmed then armAggrKprobe .verifiedFix s6 else s6
      else s5) := by
  have hngB : ¬(kprobeGone s1.probe = true) := by simp [hng]
  rw [if_false hngB]
  apply peel_let_wf
  cases hasPost with
  | false =>
    rw [if_false (by simp : ¬((false && !s1.probe.hasPost) = true))]
    apply peel_let_wf
    rw [if_false (by simp : ¬((false && !kprobeUnused s1.probe) = true))]
    apply peel_let_wf
    apply registerChild_attach_and_arm_wf cid false false
    · exact hf1
    · exact hf2
    · exact hf3
    · exact hg0
    · exact hg1
    · exact hw
    · exact hsib
    · exact hall
    · exact hhash
    · exact hng
    · rcases hcases with ⟨hqn, _⟩ | ⟨hqc, _⟩
      · simp [hqn]
      · simp [hqc]
    · cases cid <;> simp [AggrProbe.getChild, hc0, hc1]
    · exact hrt
    · exact hro
    · cases cid <;> simp [otherChildHasPost, hc0, hc1, childHasPostOpt, hpost]
    · intro hd; contradiction
    · rcases hcases with ⟨hqn, hfo, htxt, hoptr, had, hao, harch⟩ | ⟨hqc, hfo, htxt, hoptr, had, hrdO⟩
      · simp [queueActiveWF, hqn, hfo, htxt, hoptr, hfdis, had, hao, hpost, harch]
      · simp [queueActiveWF, hqc, genValidProp_curGen, hfo, hoptr, htxt, hfdis, had, hrdO]
  | true =>
    have hc3 : (true && !s1.probe.hasPost) = true := by simp [hpost]
    rw [if_true hc3]
    apply peel_let_wf
    have hc4 : (true && !kprobeUnused { s1.probe with hasPost := true }) = true := by
      simp [kprobeUnused_def, hfdis, hng]
    rw [if_true hc4]
    apply peel_let_wf
    rcases hcases with ⟨hqn, hfo, htxt, hoptr, had, hao, harch⟩ | ⟨hqc, hfo, htxt, hoptr, had, hrdO⟩
    · have hunopt_eq :
          unoptimizeKprobe .verifiedFix { s1 with probe := { s1.probe with hasPost := true } } true =
          kickOptimizer { s1 with probe := { s1.probe with flagOptimized := false, text := .int3,
                                                            queue := .cooling s1.curGen, hasPost := true } } := by
        unfold unoptimizeKprobe
        dsimp only
        rw [if_false (by simp [hall, hfdis, hng])]
        rw [hqn]; dsimp only
        rw [if_false (by simp [hfo]), if_true rfl]
        dsimp only [archUnoptimizeOne]
        simp only [kprobeDisabled_def, kprobeGone_def, hfdis, hng, had,
          Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hunopt_eq]
      apply registerChild_attach_and_arm_wf cid false true
      · simp [hf1]
      · simp [hf2]
      · simp [hf3]
      · simp; exact hg0
      · simp; exact hg1
      · simp; exact hw
      · simp; exact hsib
      · simp [hall]
      · simp [hhash]
      · simp [hng]
      · simp
      · cases cid <;> simp [AggrProbe.getChild, hc0, hc1]
      · simp; exact hrt
      · simp; exact hro
      · simp
      · intro hd; contradiction
      · simp only [kickOptimizer_allowOptimization, kickOptimizer_allDisarmed,
          kickOptimizer_curGen, kickOptimizer_gen0, kickOptimizer_gen1,
          kickOptimizer_sibling, kickOptimizer_probe]
        have hrd : readerDrainedByGen s1.gen0 s1.gen1 s1.curGen s1.probe.optinsnReaders := by
          refine ⟨fun hinf _ => ?_, fun hrdy => ?_⟩
          · rw [hw] at hinf; contradiction
          · have hinf : (getGenPair s1.gen0 s1.gen1 s1.curGen).inFlight = true := by
              cases hcg : s1.curGen <;> rw [hcg] at hrdy <;> dsimp only [getGenPair] at hrdy ⊢
              · exact hg0 hrdy
              · exact hg1 hrdy
            rw [hw] at hinf; contradiction
        simp [queueActiveWF, genValidProp_curGen, hoptr, hfdis, had, hrd]
    · have hunopt_eq2 :
          unoptimizeKprobe .verifiedFix { s1 with probe := { s1.probe with hasPost := true } } true =
          { s1 with probe := { s1.probe with hasPost := true } } := by
        unfold unoptimizeKprobe
        dsimp only
        rw [if_false (by simp [hall, hfdis, hng])]
        rw [hqc]; dsimp only
        simp only [kprobeUnused_def, kprobeGone_def, hfdis, hng, had,
          Bool.or_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hunopt_eq2]
      apply registerChild_attach_and_arm_wf cid false true
      · exact hf1
      · exact hf2
      · exact hf3
      · exact hg0
      · exact hg1
      · exact hw
      · exact hsib
      · exact hall
      · exact hhash
      · exact hng
      · simp [hqc]
      · cases cid <;> simp [AggrProbe.getChild, hc0, hc1]
      · exact hrt
      · exact hro
      · simp
      · intro hd; contradiction
      · dsimp only
        simp [queueActiveWF, hqc, genValidProp_curGen, hfo, hoptr, htxt, hfdis, had, hrdO]

theorem registerChild_preserves_wf {s : OptSystemState} (h : OptWellFormed s)
    (cid : ChildId) (disabled hasPost canOpt : Bool) :
    OptWellFormed (registerChild .verifiedFix s cid disabled hasPost canOpt) := by
  unfold registerChild
  by_cases hsome : (s.probe.getChild cid).isSome = true
  · apply wf_ite_true hsome; exact h
  · apply wf_ite_false hsome
    have hslot : s.probe.getChild cid = none := by
      revert hsome; cases s.probe.getChild cid <;> simp
    by_cases hnall : (!s.probe.allocated) = true
    · apply wf_ite_true hnall
      let armed := !s.allDisarmed && !disabled
      let child : ChildProbe := { disabled := disabled, hasPost := hasPost }
      let pBase : AggrProbe :=
        { AggrProbe.unallocated with
            allocated := true, hashed := true, optReady := canOpt,
            flagDisabled := disabled, flagOptimized := false, flagGone := false,
            hasPost := hasPost, queue := .none,
            text := if armed then .int3 else .orig,
            tailReaders := .active, optinsnReaders := .clear }
      have hs1 : OptWellFormed { s with probe := pBase.setChild cid (some child) } := by
        apply wf_update_probe h
        unfold ProbeWF
        dsimp only [pBase, child]
        dsimp only [armed]
        cases cid <;> (
          simp only [AggrProbe.setChild, AggrProbe.unallocated,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte, queuedFreeing_def, Bool.not_false,
            childHasPostOpt, Bool.or_false, Bool.false_or, Option.isNone,
            Bool.and_false, aggrChildrenDisabled_def, childDisabledOpt, Bool.and_true,
            Bool.true_and, queueActiveWF]
          refine ⟨trivial, readerValidProp_active _ _, readerValidProp_clear _ _,
                  trivial, trivial, trivial, ?_⟩
          exact text_armed_eq s.allDisarmed disabled)
      change OptWellFormed (
        let s1 := { s with probe := pBase.setChild cid (some child) }
        if canOpt then optimizeKprobe s1 else s1)
      dsimp only
      split
      · exact optimizeKprobe_preserves_wf hs1
      · exact hs1
    · apply wf_ite_false hnall
      have hall : s.probe.allocated = true := by revert hnall; cases s.probe.allocated <;> simp
      by_cases hnhash : (!s.probe.hashed) = true
      · apply wf_ite_true hnhash; exact h
      · apply wf_ite_false hnhash
        have hhashT : s.probe.hashed = true := by revert hnhash; cases s.probe.hashed <;> simp
        by_cases hrej : (kprobeUnused s.probe && !queuedCooling s.probe && !kprobeOptready s.probe) = true
        · apply wf_ite_true hrej; exact h
        · apply wf_ite_false hrej
          by_cases hun : kprobeUnused s.probe = true
          · rw [if_true hun]
            by_cases hqc : queuedCooling s.probe = true
            · rw [if_true hqc]
              apply peel_let_wf
              apply registerChild_tail_wf h cid disabled hasPost canOpt hall hhashT hslot
              intro _ _
              cases hqq : s.probe.queue <;> simp [hqq] at hqc
              exact ⟨_, rfl⟩
            · rw [if_false hqc]
              have hp := h.probeWF
              unfold ProbeWF at hp
              simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
              rcases hp with ⟨hhashEq, hrt, hro, hrest⟩
              have hngF : s.probe.flagGone = false := by
                cases hg : s.probe.flagGone with
                | false => rfl
                | true =>
                  simp only [hg, ↓reduceIte] at hrest
                  rcases hrest.2.2.2.2.2 with ⟨hqn, hoptrF⟩ | ⟨g, hqf, _⟩
                  · rw [hun] at hrej
                    simp [hqn, hall, hoptrF] at hrej
                  · simp [hhashT, hqf] at hhashEq
              simp only [hngF, Bool.false_eq_true, ↓reduceIte] at hrest
              rcases hrest with ⟨hpostEq, hcd, hq⟩
              have hle : (s.probe.child0.isNone && s.probe.child1.isNone) = true := by
                have hun' := hun
                simp only [kprobeUnused_def, Bool.and_eq_true] at hun'
                simp [hun'.2.1, hun'.2.2]
              have hc0 : s.probe.child0 = none := by
                cases hx : s.probe.child0 <;> simp [hx] at hle; rfl
              have hc1 : s.probe.child1 = none := by
                cases hx : s.probe.child1 <;> simp [hc0, hx] at hle; rfl
              have hfdisT : s.probe.flagDisabled = true := by simp [hle] at hcd; exact hcd.1
              have hqne : s.probe.queue ≠ .none := by simp [hle] at hcd; exact hcd.2
              have hqu : ∃ g, s.probe.queue = .unoptimizing g := by
                unfold queueActiveWF at hq
                cases hqq : s.probe.queue <;> rw [hqq] at hq
                · exact False.elim (hqne hqq)
                · simp [hfdisT] at hq
                · exact ⟨_, rfl⟩
                · simp [hqq] at hqc
                · simp [hhashT, hqq] at hhashEq
              rcases hqu with ⟨gU, hqqU⟩
              unfold queueActiveWF at hq; rw [hqqU] at hq
              dsimp -zeta only
              by_cases hdisOr : (disabled || s.allDisarmed) = true
              · rw [if_true hdisOr]
                apply peel_let_wf
                have hs1_wf : OptWellFormed (
                    let s1' := archUnoptimizeOne s
                    let s2' := { s1' with probe := { s1'.probe with flagOptimized := false } }
                    let s3' := if !kprobeGone s2'.probe then archDisarmKprobe s2' else s2'
                    kickOptimizer { s3' with probe := { s3'.probe with queue := .cooling s3'.curGen } }) := by
                  dsimp only
                  have hnb : (TextState.int3 == .jmp32 || TextState.int3 == .brokenJmp) = false := rfl
                  simp only [archUnoptimizeOne, kprobeGone_def, hngF, Bool.not_false, ↓reduceIte,
                    archDisarmKprobe, hnb, Bool.false_eq_true]
                  apply kickOptimizer_preserves_wf
                  apply wf_update_probe h
                  unfold ProbeWF
                  simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨by simp [hhashT], hrt, hro, hpostEq, by simp [hle, hfdisT],
                         by simp [queueActiveWF, genValidProp_curGen, hq.2.2.1, hfdisT,
                                  readerDrainedByGen_curGen h]⟩
                apply registerChild_tail_wf hs1_wf cid disabled hasPost canOpt
                · simp [archUnoptimizeOne, hngF, archDisarmKprobe, hall]
                · simp [archUnoptimizeOne, hngF, archDisarmKprobe, hhashT]
                · cases cid <;> simp [AggrProbe.getChild, archUnoptimizeOne, hngF, archDisarmKprobe, hc0, hc1]
                · intro _ _
                  exact ⟨s.curGen, by simp [archUnoptimizeOne, hngF, archDisarmKprobe]⟩
              · rw [if_false hdisOr]
                have hdisF : disabled = false := by revert hdisOr; cases disabled <;> simp
                have hadF : s.allDisarmed = false := hq.2.2.2.2.1
                subst hdisF
                have hpostF : s.probe.hasPost = false := by
                  simp [hc0, hc1, childHasPostOpt] at hpostEq; exact hpostEq
                have hopt_cases :
                    (optimizeKprobe { s with probe := { s.probe with flagDisabled := false } } =
                      { s with probe := { s.probe with flagDisabled := false, queue := .none } } ∧
                      s.allowOptimization = true ∧ siblingDisarmed s.sibling = true) ∨
                    (optimizeKprobe { s with probe := { s.probe with flagDisabled := false } } =
                      { s with probe := { s.probe with flagDisabled := false } }) := by
                  unfold optimizeKprobe
                  dsimp only
                  by_cases hao : s.allowOptimization = true
                  · rw [if_false (by simp [hall, hq.2.2.1, hngF, hadF, hao])]
                    rw [if_false (by simp [hpostF])]
                    by_cases harch : siblingDisarmed s.sibling = true
                    · rw [if_false (by simp [archCheckOptimized, harch])]
                      rw [if_true hq.2.1]
                      rw [if_true (by simp [hqqU])]
                      exact Or.inl ⟨by cases s; cases ‹AggrProbe›; rfl, hao, harch⟩
                    · rw [if_true (by simp [archCheckOptimized, harch])]
                      exact Or.inr rfl
                  · rw [if_true (by simp [hao])]
                    exact Or.inr rfl
                have hs1_cases :
                    let sEn := { s with probe := { s.probe with flagDisabled := false } }
                    let sOpt := optimizeKprobe sEn
                    let s1 := if queuedUnopt sOpt.probe then unoptimizeKprobe .verifiedFix sOpt true else sOpt
                    (s1 = { s with probe := { s.probe with flagDisabled := false, queue := .none } } ∧
                      s.allowOptimization = true ∧ siblingDisarmed s.sibling = true) ∨
                    (∃ ot', s1 =
                      { s with
                          optThread := ot'
                          probe := { s.probe with flagDisabled := false, flagOptimized := false,
                                                  text := .int3, queue := .cooling s.curGen } }) := by
                  dsimp only
                  rcases hopt_cases with ⟨hoptEq, hao, harch⟩ | hoptEq
                  · rw [hoptEq]
                    rw [if_false (by simp)]
                    exact Or.inl ⟨rfl, hao, harch⟩
                  · rw [hoptEq]
                    rw [if_true (by simp [hqqU])]
                    rw [unoptimize_reused_unopt_eq s gU hall hngF hadF hqqU]
                    exact Or.inr ⟨(kickOptimizer s).optThread, by cases s; unfold kickOptimizer; dsimp only; split <;> rfl⟩
                rcases hs1_cases with ⟨hs1_eq, haoT, harchT⟩ | ⟨ot', hs1_eq⟩
                · rw [hs1_eq]
                  apply registerChild_reused_tail_wf cid hasPost canOpt
                  · exact h.noOptinsnUaf
                  · exact h.noTailOverwrite
                  · exact h.noCorruptText
                  · exact h.gen0Ready
                  · exact h.gen1Ready
                  · exact h.waitingRoomIdle
                  · exact h.sibWF
                  · exact hall
                  · exact hhashT
                  · exact hngF
                  · rfl
                  · exact hpostF
                  · exact hc0
                  · exact hc1
                  · exact hrt
                  · exact hro
                  · exact Or.inl ⟨rfl, hq.2.1, hq.2.2.2.1, hq.2.2.1, hadF, haoT, harchT⟩
                · rw [hs1_eq]
                  apply registerChild_reused_tail_wf cid hasPost canOpt
                  · exact h.noOptinsnUaf
                  · exact h.noTailOverwrite
                  · exact h.noCorruptText
                  · exact h.gen0Ready
                  · exact h.gen1Ready
                  · exact h.waitingRoomIdle
                  · exact h.sibWF
                  · exact hall
                  · exact hhashT
                  · exact hngF
                  · rfl
                  · exact hpostF
                  · exact hc0
                  · exact hc1
                  · exact hrt
                  · exact hro
                  · exact Or.inr ⟨rfl, rfl, rfl, hq.2.2.1, hadF, readerDrainedByGen_curGen h s.probe.optinsnReaders⟩
          · rw [if_false hun]
            apply peel_let_wf
            apply registerChild_tail_wf h cid disabled hasPost canOpt hall hhashT hslot
            intro hunT; exact False.elim (hun hunT)

-- ============================================================================
-- Generational Optimizer (`finalizeGeneration`, `dispatchGeneration`, `optimizerStep`)
-- ============================================================================

@[simp] theorem optimizeKprobe_tailReaders (s : OptSystemState) :
    (optimizeKprobe s).probe.tailReaders = s.probe.tailReaders := by
  unfold optimizeKprobe; repeat (first | rfl | simp only [kickOptimizer_probe] | split)

@[simp] theorem optimizeKprobe_optinsnReaders (s : OptSystemState) :
    (optimizeKprobe s).probe.optinsnReaders = s.probe.optinsnReaders := by
  unfold optimizeKprobe; repeat (first | rfl | simp only [kickOptimizer_probe] | split)

private theorem optimizeKprobe_queue_cases (s : OptSystemState) :
    (optimizeKprobe s).probe.queue = s.probe.queue ∨
    (optimizeKprobe s).probe.queue = .none ∨
    (optimizeKprobe s).probe.queue = .optimizing s.curGen := by
  unfold optimizeKprobe
  repeat (first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | simp only [kickOptimizer_probe, or_true]
    | split)

private theorem curGen_ne_ready_gen {s : OptSystemState} (h : OptWellFormed s) (g : GenId)
    (hrdy : (getGenPair s.gen0 s.gen1 g).ready = true) : s.curGen ≠ g := by
  intro heq
  have hinf := genReady_implies_inFlight h g hrdy
  rw [← heq, h.waitingRoomIdle] at hinf
  contradiction

private theorem genId_eq_curGen_of_ne {cg g g' : GenId} (hcg : cg ≠ g) (hg' : g' ≠ g) :
    g' = cg := by
  cases cg <;> cases g <;> cases g' <;> simp_all

private theorem reader_not_draining_when_gen_ready {s : OptSystemState} (h : OptWellFormed s)
    (g : GenId) (hrdy : (getGenPair s.gen0 s.gen1 g).ready = true)
    {r : ReaderState} (hr : readerValidProp s.gen0 s.gen1 r) :
    ∀ g', r ≠ .draining g' := by
  intro g' heq
  have ⟨hinf', hrdy'⟩ := hr g' heq
  by_cases hgg : g' = g
  · rw [hgg, hrdy] at hrdy'; contradiction
  · have hgcg := genId_eq_curGen_of_ne (curGen_ne_ready_gen h g hrdy) hgg
    rw [hgcg, h.waitingRoomIdle] at hinf'; contradiction

private def fgStep1 (s : OptSystemState) (g : GenId) : OptSystemState :=
  if !s.allDisarmed && s.allowOptimization && s.probe.queue == .optimizing g
  then archOptimizeOne s else s

private def fgStep2 (s1 : OptSystemState) (g : GenId) : OptSystemState :=
  if s1.probe.queue == .freeing g then
    if kprobeUnused s1.probe then freeAggrKprobe s1
    else { s1 with probe := { s1.probe with queue := .none } }
  else s1

private def fgStep3a (s2 : OptSystemState) (g : GenId) : OptSystemState :=
  if s2.sibling == .cooling g then
    let sSib := { s2 with sibling := .disabled }
    if getOptimizedKprobeForSibling sSib then optimizeKprobe sSib else sSib
  else s2

private def fgStep3b (s3 : OptSystemState) (g : GenId) : OptSystemState :=
  if s3.probe.queue == .cooling g then
    if kprobeUnused s3.probe then
      kickOptimizer { s3 with probe := { s3.probe with
        hashed := false, queue := .freeing s3.curGen } }
    else
      let sClr := { s3 with probe := { s3.probe with queue := .none } }
      if !kprobeDisabled sClr.probe then optimizeKprobe sClr else sClr
  else s3

private theorem finalize_step1_wf {s : OptSystemState} (h : OptWellFormed s) (g : GenId)
    (hrdy : (getGenPair s.gen0 s.gen1 g).ready = true) :
    OptWellFormed (fgStep1 s g) ∧
    (fgStep1 s g).curGen = s.curGen ∧ (fgStep1 s g).gen0 = s.gen0 ∧ (fgStep1 s g).gen1 = s.gen1 ∧
    (∀ g', (fgStep1 s g).probe.tailReaders ≠ .draining g') ∧
    (∀ g', (fgStep1 s g).probe.optinsnReaders ≠ .draining g') ∧
    (fgStep1 s g).probe.queue ≠ .optimizing g := by
  unfold fgStep1
  have hndT : ∀ g', s.probe.tailReaders ≠ .draining g' := by
    have hp := h.probeWF; unfold ProbeWF at hp
    by_cases hall : s.probe.allocated = true
    · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      exact reader_not_draining_when_gen_ready h g hrdy hp.2.1
    · simp only [hall, Bool.not_false, ↓reduceIte] at hp
      rw [hp]; intro g'; simp [AggrProbe.unallocated]
  have hndO : ∀ g', s.probe.optinsnReaders ≠ .draining g' := by
    have hp := h.probeWF; unfold ProbeWF at hp
    by_cases hall : s.probe.allocated = true
    · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      exact reader_not_draining_when_gen_ready h g hrdy hp.2.2.1
    · simp only [hall, Bool.not_false, ↓reduceIte] at hp
      rw [hp]; intro g'; simp [AggrProbe.unallocated]
  by_cases hqo : s.probe.queue = .optimizing g
  · have hp := h.probeWF; unfold ProbeWF at hp
    have hall : s.probe.allocated = true := by
      cases ha : s.probe.allocated with
      | true => rfl
      | false => simp [ha] at hp; rw [hp] at hqo; simp [AggrProbe.unallocated] at hqo
    simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
    rcases hp with ⟨hhashEq, hrt, hro, hrest⟩
    have hngF : s.probe.flagGone = false := by
      cases hg : s.probe.flagGone with
      | false => rfl
      | true =>
        simp only [hg, ↓reduceIte] at hrest
        rcases hrest.2.2.2.2.2 with ⟨hqn, _⟩ | ⟨_, hqf, _⟩
        · simp [hqo] at hqn
        · simp [hqo] at hqf
    simp only [hngF, Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with ⟨hpostEq, hcd, hq⟩
    unfold queueActiveWF at hq; rw [hqo] at hq
    rcases hq with ⟨_, hfoT, hoptrT, _, hfdisF, hadF, haoT, hpostF, hsibDis, hrdT⟩
    have htrClr : s.probe.tailReaders = .clear := hrdT.2 hrdy
    have hsne : (s.sibling == .enabled true) = false := by
      cases hs : (s.sibling == .enabled true) with
      | false => rfl
      | true =>
        have hsEq : s.sibling = .enabled true := by simpa using hs
        exact False.elim (siblingDisarmed_not_enabled_true hsibDis hsEq)
    have hcondT : (!s.allDisarmed && s.allowOptimization && (s.probe.queue == .optimizing g)) = true := by
      simp [hadF, haoT, hqo]
    simp only [hcondT, ↓reduceIte, archOptimizeOne]
    have hhashT : s.probe.hashed = true := by simp [hqo] at hhashEq; exact hhashEq
    refine ⟨?_, by trivial, by trivial, by trivial, hndT, hndO, by simp⟩
    refine ⟨h.noOptinsnUaf,
            by simp [h.noTailOverwrite, htrClr, hsne],
            by simp [h.noCorruptText, hfdisF, hngF],
            h.gen0Ready, h.gen1Ready, h.waitingRoomIdle, h.sibWF, ?_⟩
    unfold ProbeWF
    dsimp only
    simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hngF]
    have hleF : (s.probe.child0.isNone && s.probe.child1.isNone) = false := by
      cases hle : (s.probe.child0.isNone && s.probe.child1.isNone) with
      | false => rfl
      | true => simp [hle, hfdisF] at hcd
    exact ⟨by simp [hhashT], hrt, hro, hpostEq, by simpa [hleF] using hcd,
           by simp [queueActiveWF, hfoT, hoptrT, hfdisF, hadF, haoT, hpostF, hsibDis]⟩
  · have hcondF : (!s.allDisarmed && s.allowOptimization && (s.probe.queue == .optimizing g)) = false := by
      have hneB : (s.probe.queue == .optimizing g) = false := by
        cases hEq : (s.probe.queue == .optimizing g) with
        | false => rfl
        | true => exact False.elim (hqo (by simpa using hEq))
      simp [hneB]
    simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
    exact ⟨h, by trivial, by trivial, by trivial, hndT, hndO, hqo⟩

private theorem finalize_step2_wf {s1 : OptSystemState} (hs1 : OptWellFormed s1) (g : GenId)
    (hrdy : (getGenPair s1.gen0 s1.gen1 g).ready = true)
    (hndT : ∀ g', s1.probe.tailReaders ≠ .draining g')
    (hndO : ∀ g', s1.probe.optinsnReaders ≠ .draining g')
    (hnoOpt : s1.probe.queue ≠ .optimizing g) :
    OptWellFormed (fgStep2 s1 g) ∧
    (fgStep2 s1 g).curGen = s1.curGen ∧ (fgStep2 s1 g).gen0 = s1.gen0 ∧ (fgStep2 s1 g).gen1 = s1.gen1 ∧
    (∀ g', (fgStep2 s1 g).probe.tailReaders ≠ .draining g') ∧
    (∀ g', (fgStep2 s1 g).probe.optinsnReaders ≠ .draining g') ∧
    (fgStep2 s1 g).probe.queue ≠ .optimizing g ∧
    (fgStep2 s1 g).probe.queue ≠ .freeing g := by
  unfold fgStep2
  by_cases hqf : s1.probe.queue = .freeing g
  · have hqfB : (s1.probe.queue == .freeing g) = true := by simp [hqf]
    simp only [hqfB, ↓reduceIte]
    have hp := hs1.probeWF; unfold ProbeWF at hp
    have hall : s1.probe.allocated = true := by
      cases ha : s1.probe.allocated with
      | true => rfl
      | false => simp [ha] at hp; rw [hp] at hqf; simp [AggrProbe.unallocated] at hqf
    simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
    rcases hp with ⟨_, _, _, hrest⟩
    have hfreeFacts : kprobeUnused s1.probe = true ∧ s1.probe.optinsnReaders = .clear ∧
        (!s1.probe.flagGone && (s1.probe.text != .orig)) = false := by
      by_cases hg : s1.probe.flagGone = true
      · simp only [hg, ↓reduceIte] at hrest
        rcases hrest.2.2.2.2.2 with ⟨hqn, _⟩ | ⟨_, _, hle, _⟩
        · simp [hqf] at hqn
        · exact ⟨by simp [kprobeUnused_def, hall, hg, hle], hrest.2.2.2.2.1, by simp [hg]⟩
      · have hgF := Bool.eq_false_iff.mpr hg
        simp only [hgF, Bool.false_eq_true, ↓reduceIte] at hrest
        rcases hrest with ⟨_, _, hq⟩
        unfold queueActiveWF at hq; rw [hqf] at hq
        exact ⟨by simp [kprobeUnused_def, hall, hq.2.2.1, hq.2.1],
               hq.2.2.2.2.2.2 hrdy, by simp [hq.2.2.2.2.1]⟩
    simp only [hfreeFacts.1, ↓reduceIte, freeAggrKprobe]
    refine ⟨?_, by trivial, by trivial, by trivial,
            by intro g'; simp [AggrProbe.unallocated],
            by intro g'; simp [AggrProbe.unallocated],
            by simp [AggrProbe.unallocated],
            by simp [AggrProbe.unallocated]⟩
    exact ⟨by simp [hs1.noOptinsnUaf, hfreeFacts.2.1],
           hs1.noTailOverwrite,
           by simp [hs1.noCorruptText, hfreeFacts.2.2],
           hs1.gen0Ready, hs1.gen1Ready, hs1.waitingRoomIdle, hs1.sibWF, rfl⟩
  · have hqfB : (s1.probe.queue == .freeing g) = false := by
      cases hEq : (s1.probe.queue == .freeing g) with
      | false => rfl
      | true => exact False.elim (hqf (by simpa using hEq))
    simp only [hqfB, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hs1, by trivial, by trivial, by trivial, hndT, hndO, hnoOpt, hqf⟩

private theorem finalize_step3a_wf {s2 : OptSystemState} (hs2 : OptWellFormed s2) (g : GenId)
    (hcgNe : s2.curGen ≠ g)
    (hndT : ∀ g', s2.probe.tailReaders ≠ .draining g')
    (hndO : ∀ g', s2.probe.optinsnReaders ≠ .draining g')
    (hnoOpt : s2.probe.queue ≠ .optimizing g)
    (hnoFree : s2.probe.queue ≠ .freeing g) :
    OptWellFormed (fgStep3a s2 g) ∧
    (fgStep3a s2 g).curGen = s2.curGen ∧ (fgStep3a s2 g).gen0 = s2.gen0 ∧ (fgStep3a s2 g).gen1 = s2.gen1 ∧
    (∀ g', (fgStep3a s2 g).probe.tailReaders ≠ .draining g') ∧
    (∀ g', (fgStep3a s2 g).probe.optinsnReaders ≠ .draining g') ∧
    (fgStep3a s2 g).sibling ≠ .cooling g ∧
    (fgStep3a s2 g).probe.queue ≠ .optimizing g ∧
    (fgStep3a s2 g).probe.queue ≠ .freeing g := by
  unfold fgStep3a
  simp only []
  by_cases hsibC : s2.sibling = .cooling g
  · have hsibB : (s2.sibling == .cooling g) = true := by simp [hsibC]
    simp only [hsibB, ↓reduceIte]
    have hsSib : OptWellFormed { s2 with sibling := .disabled } :=
      wf_set_sibling_disarmed hs2 .disabled rfl trivial
    by_cases hget : getOptimizedKprobeForSibling { s2 with sibling := .disabled } = true
    · simp only [hget, ↓reduceIte]
      have hqCases := optimizeKprobe_queue_cases { s2 with sibling := .disabled }
      refine ⟨optimizeKprobe_preserves_wf hsSib,
              by simp, by simp, by simp,
              by simpa using hndT, by simpa using hndO,
              by simp, ?_, ?_⟩
      · rcases hqCases with hq1 | hq2 | hq3
        · rw [hq1]; exact hnoOpt
        · rw [hq2]; simp
        · rw [hq3]; intro heq; simp at heq; exact hcgNe heq
      · rcases hqCases with hq1 | hq2 | hq3
        · rw [hq1]; exact hnoFree
        · rw [hq2]; simp
        · rw [hq3]; simp
    · simp only [hget, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hsSib, by trivial, by trivial, by trivial, hndT, hndO, by simp, hnoOpt, hnoFree⟩
  · have hsibB : (s2.sibling == .cooling g) = false := by
      cases hEq : (s2.sibling == .cooling g) with
      | false => rfl
      | true => exact False.elim (hsibC (by simpa using hEq))
    simp only [hsibB, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hs2, by trivial, by trivial, by trivial, hndT, hndO, hsibC, hnoOpt, hnoFree⟩

private theorem finalize_step3b_wf {s3 : OptSystemState} (hs3 : OptWellFormed s3) (g : GenId)
    (hrdy : (getGenPair s3.gen0 s3.gen1 g).ready = true)
    (hcgNe : s3.curGen ≠ g)
    (hndT : ∀ g', s3.probe.tailReaders ≠ .draining g')
    (hndO : ∀ g', s3.probe.optinsnReaders ≠ .draining g')
    (hsibNe : s3.sibling ≠ .cooling g)
    (hnoOpt : s3.probe.queue ≠ .optimizing g)
    (hnoFree : s3.probe.queue ≠ .freeing g) :
    OptWellFormed (fgStep3b s3 g) ∧
    (fgStep3b s3 g).curGen = s3.curGen ∧ (fgStep3b s3 g).gen0 = s3.gen0 ∧ (fgStep3b s3 g).gen1 = s3.gen1 ∧
    (∀ g', (fgStep3b s3 g).probe.tailReaders ≠ .draining g') ∧
    (∀ g', (fgStep3b s3 g).probe.optinsnReaders ≠ .draining g') ∧
    (fgStep3b s3 g).sibling ≠ .cooling g ∧
    (fgStep3b s3 g).probe.queue ≠ .optimizing g ∧
    (fgStep3b s3 g).probe.queue ≠ .freeing g ∧
    (fgStep3b s3 g).probe.queue ≠ .cooling g := by
  unfold fgStep3b
  simp only []
  by_cases hqc : s3.probe.queue = .cooling g
  · have hqcB : (s3.probe.queue == .cooling g) = true := by simp [hqc]
    simp only [hqcB, ↓reduceIte]
    have hp := hs3.probeWF; unfold ProbeWF at hp
    have hall : s3.probe.allocated = true := by
      cases ha : s3.probe.allocated with
      | true => rfl
      | false => simp [ha] at hp; rw [hp] at hqc; simp [AggrProbe.unallocated] at hqc
    simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
    rcases hp with ⟨hhashEq, hrt, hro, hrest⟩
    have hngF : s3.probe.flagGone = false := by
      cases hg : s3.probe.flagGone with
      | false => rfl
      | true =>
        simp only [hg, ↓reduceIte] at hrest
        rcases hrest.2.2.2.2.2 with ⟨hqn, _⟩ | ⟨_, hqf, _⟩
        · simp [hqc] at hqn
        · simp [hqc] at hqf
    simp only [hngF, Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with ⟨hpostEq, hcd, hq⟩
    unfold queueActiveWF at hq; rw [hqc] at hq
    rcases hq with ⟨_, hfoF, _, htxtEq, hrdO⟩
    have horClr : s3.probe.optinsnReaders = .clear := hrdO.2 hrdy
    have hhashT : s3.probe.hashed = true := by simp [hqc] at hhashEq; exact hhashEq
    by_cases hun : kprobeUnused s3.probe = true
    · simp only [hun, ↓reduceIte]
      have hle : (s3.probe.child0.isNone && s3.probe.child1.isNone) = true := by
        have hun' := hun
        simp only [kprobeUnused_def, Bool.and_eq_true] at hun'
        simp [hun'.2.1, hun'.2.2]
      have hfdisT : s3.probe.flagDisabled = true := by simp [hle] at hcd; exact hcd.1
      have htxtOrig : s3.probe.text = .orig := by simp [hfdisT] at htxtEq; exact htxtEq
      have hsFree : OptWellFormed (kickOptimizer { s3 with probe := { s3.probe with
          hashed := false, queue := .freeing s3.curGen } }) := by
        apply kickOptimizer_preserves_wf
        apply wf_update_probe hs3
        unfold ProbeWF
        simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hngF]
        exact ⟨rfl, hrt, hro, hpostEq, by simp [hle, hfdisT],
               by simp [queueActiveWF, genValidProp_curGen, hle, hfdisT, hfoF, htxtOrig,
                        readerDrainedByGen_curGen hs3]⟩
      exact ⟨hsFree, by simp, by simp, by simp, by simpa using hndT, by simpa using hndO,
             by simpa using hsibNe, by simp,
             by simp; intro heq; exact hcgNe heq, by simp⟩
    · simp only [hun, Bool.false_eq_true, ↓reduceIte]
      have hleF : (s3.probe.child0.isNone && s3.probe.child1.isNone) = false := by
        cases hle : (s3.probe.child0.isNone && s3.probe.child1.isNone) with
        | false => rfl
        | true =>
          simp only [hle, ↓reduceIte] at hcd
          simp [kprobeUnused_def, hall, hcd.1, hle] at hun
      have hsClr : OptWellFormed { s3 with probe := { s3.probe with queue := .none } } := by
        apply wf_update_probe hs3
        unfold ProbeWF
        simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hngF]
        exact ⟨by simp [hhashT], hrt, hro, hpostEq, by simpa [hleF] using hcd,
               by simp [queueActiveWF, hfoF, horClr, htxtEq]⟩
      by_cases hnkdis : (!kprobeDisabled ({ s3 with probe := { s3.probe with queue := .none } }).probe) = true
      · rw [if_true hnkdis]
        have hqCases := optimizeKprobe_queue_cases { s3 with probe := { s3.probe with queue := .none } }
        refine ⟨optimizeKprobe_preserves_wf hsClr,
                by simp, by simp, by simp,
                by simpa using hndT, by simpa using hndO,
                by simpa using hsibNe, ?_, ?_, ?_⟩
        · rcases hqCases with hq1 | hq2 | hq3
          · rw [hq1]; simp
          · rw [hq2]; simp
          · rw [hq3]; intro heq; simp at heq; exact hcgNe heq
        · rcases hqCases with hq1 | hq2 | hq3
          · rw [hq1]; simp
          · rw [hq2]; simp
          · rw [hq3]; simp
        · rcases hqCases with hq1 | hq2 | hq3
          · rw [hq1]; simp
          · rw [hq2]; simp
          · rw [hq3]; simp
      · rw [if_false hnkdis]
        exact ⟨hsClr, by trivial, by trivial, by trivial, hndT, hndO, hsibNe,
               by simp, by simp, by simp⟩
  · have hqcB : (s3.probe.queue == .cooling g) = false := by
      cases hEq : (s3.probe.queue == .cooling g) with
      | false => rfl
      | true => exact False.elim (hqc (by simpa using hEq))
    simp only [hqcB, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hs3, by trivial, by trivial, by trivial, hndT, hndO, hsibNe, hnoOpt, hnoFree, hqc⟩

private theorem finalize_reset_gen_wf {s4 : OptSystemState} (hs4 : OptWellFormed s4) (g : GenId)
    (hcgNe4 : s4.curGen ≠ g)
    (hndT4 : ∀ g', s4.probe.tailReaders ≠ .draining g')
    (hndO4 : ∀ g', s4.probe.optinsnReaders ≠ .draining g')
    (hsib4 : s4.sibling ≠ .cooling g)
    (hnoO4 : s4.probe.queue ≠ .optimizing g)
    (hnoF4 : s4.probe.queue ≠ .freeing g)
    (hnoC4 : s4.probe.queue ≠ .cooling g) :
    OptWellFormed (s4.setGen g { inFlight := false, ready := false }) := by
  have hsr_f :
      (s4.setGen g { inFlight := false, ready := false }).optinsnUafFault = false ∧
      (s4.setGen g { inFlight := false, ready := false }).tailOverwriteFault = false ∧
      (s4.setGen g { inFlight := false, ready := false }).corruptTextFault = false ∧
      (s4.setGen g { inFlight := false, ready := false }).allowOptimization = s4.allowOptimization ∧
      (s4.setGen g { inFlight := false, ready := false }).allDisarmed = s4.allDisarmed ∧
      (s4.setGen g { inFlight := false, ready := false }).curGen = s4.curGen ∧
      (s4.setGen g { inFlight := false, ready := false }).sibling = s4.sibling ∧
      (s4.setGen g { inFlight := false, ready := false }).probe = s4.probe := by
    cases g <;> exact ⟨hs4.noOptinsnUaf, hs4.noTailOverwrite, hs4.noCorruptText,
                       rfl, rfl, rfl, rfl, rfl⟩
  have hgv_preserved : ∀ g', g' ≠ g →
      genValidProp (s4.setGen g { inFlight := false, ready := false }).curGen
                   (s4.setGen g { inFlight := false, ready := false }).gen0
                   (s4.setGen g { inFlight := false, ready := false }).gen1 g' := by
    intro g' hne'
    rw [hsr_f.2.2.2.2.2.1]
    exact Or.inl (genId_eq_curGen_of_ne hcgNe4 hne')
  have hrd_preserved : ∀ g', g' ≠ g → ∀ r,
      readerDrainedByGen s4.gen0 s4.gen1 g' r →
      readerDrainedByGen (s4.setGen g { inFlight := false, ready := false }).gen0
                         (s4.setGen g { inFlight := false, ready := false }).gen1 g' r := by
    intro g' hne' r hrd
    cases g <;> cases g' <;> simp_all [OptSystemState.setGen, getGenPair, readerDrainedByGen]
  refine ⟨hsr_f.1, hsr_f.2.1, hsr_f.2.2.1,
          by cases g <;> simp [OptSystemState.setGen] <;> exact hs4.gen0Ready,
          by cases g <;> simp [OptSystemState.setGen] <;> exact hs4.gen1Ready,
          ?_, ?_, ?_⟩
  · have hw4 := hs4.waitingRoomIdle
    cases g <;> cases hcg : s4.curGen <;>
      simp_all [OptSystemState.setGen, getGenPair]
  · rw [hsr_f.2.2.2.2.1, hsr_f.2.2.2.2.2.2.1]
    have hsibW := hs4.sibWF
    cases hs : s4.sibling with
    | unregistered | disabled => trivial
    | enabled b => simpa [sibValidProp, hs] using hsibW
    | cooling g' =>
      have hne' : g' ≠ g := by intro heq; subst heq; exact hsib4 hs
      exact hgv_preserved g' hne'
  · rw [hsr_f.2.2.2.1, hsr_f.2.2.2.2.1, hsr_f.2.2.2.2.2.2.1, hsr_f.2.2.2.2.2.2.2]
    have hp4 := hs4.probeWF
    unfold ProbeWF at hp4 ⊢
    by_cases hall : s4.probe.allocated = true
    · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp4 ⊢
      rcases hp4 with ⟨hh, _, _, hrest⟩
      refine ⟨hh,
              fun g' heq => False.elim (hndT4 g' heq),
              fun g' heq => False.elim (hndO4 g' heq), ?_⟩
      by_cases hg4 : s4.probe.flagGone = true
      · simp only [hg4, ↓reduceIte] at hrest ⊢
        refine ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1, ?_⟩
        rcases hrest.2.2.2.2.2 with h1 | ⟨g', hqf', hle', _⟩
        · exact Or.inl h1
        · have hne' : g' ≠ g := by intro heq; subst heq; exact hnoF4 hqf'
          exact Or.inr ⟨g', hqf', hle', hgv_preserved g' hne'⟩
      · have hg4F := Bool.eq_false_iff.mpr hg4
        simp only [hg4F, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
        rcases hrest with ⟨hpe, hcd, hq⟩
        refine ⟨hpe, hcd, ?_⟩
        unfold queueActiveWF at hq ⊢
        cases hqq : s4.probe.queue <;> rw [hqq] at hq
        · rw [hsr_f.2.2.2.2.2.1]; exact hq
        · rename_i g'
          have hne' : g' ≠ g := by intro heq; subst heq; exact hnoO4 hqq
          exact ⟨hgv_preserved g' hne', hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1,
                 hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1,
                 hq.2.2.2.2.2.2.2.2.1, hrd_preserved g' hne' _ hq.2.2.2.2.2.2.2.2.2⟩
        · rw [hsr_f.2.2.2.2.2.1]; exact hq
        · rename_i g'
          have hne' : g' ≠ g := by intro heq; subst heq; exact hnoC4 hqq
          exact ⟨hgv_preserved g' hne', hq.2.1, hq.2.2.1, hq.2.2.2.1,
                 hrd_preserved g' hne' _ hq.2.2.2.2⟩
        · rename_i g'
          have hne' : g' ≠ g := by intro heq; subst heq; exact hnoF4 hqq
          exact ⟨hgv_preserved g' hne', hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1,
                 hrd_preserved g' hne' _ hq.2.2.2.2.2⟩
    · simp only [hall, Bool.not_false, ↓reduceIte] at hp4 ⊢; exact hp4

private theorem finalizeGeneration_eq (s : OptSystemState) (g : GenId) :
    finalizeGeneration .verifiedFix s g =
    (fgStep3b (fgStep3a (fgStep2 (fgStep1 s g) g) g) g).setGen g { inFlight := false, ready := false } :=
  rfl

theorem finalizeGeneration_preserves_wf {s : OptSystemState} (h : OptWellFormed s) (g : GenId)
    (hrdy : (getGenPair s.gen0 s.gen1 g).ready = true) :
    OptWellFormed (finalizeGeneration .verifiedFix s g) := by
  rw [finalizeGeneration_eq]
  have hcgNe := curGen_ne_ready_gen h g hrdy
  have ⟨hs1, hcg1, hg01, hg11, hndT1, hndO1, hnoO1⟩ := finalize_step1_wf h g hrdy
  have hrdy1 : (getGenPair (fgStep1 s g).gen0 (fgStep1 s g).gen1 g).ready = true := by
    rw [hg01, hg11]; exact hrdy
  have ⟨hs2, hcg2, hg02, hg12, hndT2, hndO2, hnoO2, hnoF2⟩ :=
    finalize_step2_wf hs1 g hrdy1 hndT1 hndO1 hnoO1
  have hcgNe2 : (fgStep2 (fgStep1 s g) g).curGen ≠ g := by rw [hcg2, hcg1]; exact hcgNe
  have ⟨hs3, hcg3, hg03, hg13, hndT3, hndO3, hsib3, hnoO3, hnoF3⟩ :=
    finalize_step3a_wf hs2 g hcgNe2 hndT2 hndO2 hnoO2 hnoF2
  have hrdy3 : (getGenPair (fgStep3a (fgStep2 (fgStep1 s g) g) g).gen0
                           (fgStep3a (fgStep2 (fgStep1 s g) g) g).gen1 g).ready = true := by
    rw [hg03, hg02, hg01, hg13, hg12, hg11]; exact hrdy
  have hcgNe3 : (fgStep3a (fgStep2 (fgStep1 s g) g) g).curGen ≠ g := by rw [hcg3]; exact hcgNe2
  have ⟨hs4, hcg4, _, _, hndT4, hndO4, hsib4, hnoO4, hnoF4, hnoC4⟩ :=
    finalize_step3b_wf hs3 g hrdy3 hcgNe3 hndT3 hndO3 hsib3 hnoO3 hnoF3
  have hcgNe4 : (fgStep3b (fgStep3a (fgStep2 (fgStep1 s g) g) g) g).curGen ≠ g := by
    rw [hcg4]; exact hcgNe3
  exact finalize_reset_gen_wf hs4 g hcgNe4 hndT4 hndO4 hsib4 hnoO4 hnoF4 hnoC4

private theorem doUnoptimizeGen_preserves_wf {s : OptSystemState} (h : OptWellFormed s) :
    let s1 := doUnoptimizeGen .verifiedFix s s.curGen
    OptWellFormed s1 ∧
    s1.curGen = s.curGen ∧ s1.gen0 = s.gen0 ∧ s1.gen1 = s.gen1 ∧
    s1.sibling = s.sibling ∧
    (∀ g', s1.probe.queue ≠ .unoptimizing g') := by
  simp only []
  unfold doUnoptimizeGen
  by_cases hqu : s.probe.queue = .unoptimizing s.curGen
  · have hquB : (s.probe.queue == .unoptimizing s.curGen) = true := by simp [hqu]
    simp only [hquB, ↓reduceIte]
    have hp := h.probeWF; unfold ProbeWF at hp
    have hall : s.probe.allocated = true := by
      cases ha : s.probe.allocated with
      | true => rfl
      | false => simp [ha] at hp; rw [hp] at hqu; simp [AggrProbe.unallocated] at hqu
    simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
    rcases hp with ⟨hhashEq, hrt, hro, hrest⟩
    have hngF : s.probe.flagGone = false := by
      cases hg : s.probe.flagGone with
      | false => rfl
      | true =>
        simp only [hg, ↓reduceIte] at hrest
        rcases hrest.2.2.2.2.2 with ⟨hqn, _⟩ | ⟨_, hqf, _⟩
        · simp [hqu] at hqn
        · simp [hqu] at hqf
    simp only [hngF, Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with ⟨hpostEq, hcd, hq⟩
    unfold queueActiveWF at hq; rw [hqu] at hq
    have hhashT : s.probe.hashed = true := by simp [hqu] at hhashEq; exact hhashEq
    have hadF : s.allDisarmed = false := hq.2.2.2.2.1
    dsimp only [archUnoptimizeOne]
    by_cases hfdis : s.probe.flagDisabled = true
    · have hsd : ((kprobeDisabled { s.probe with flagOptimized := false, text := .int3 } || s.allDisarmed) &&
                  !kprobeGone { s.probe with flagOptimized := false, text := .int3 } &&
                  s.probe.hashed) = true := by
        simp [hfdis, hngF, hhashT]
      simp only [hsd, ↓reduceIte, archDisarmKprobe]
      have hnb : (TextState.int3 == .jmp32 || TextState.int3 == .brokenJmp) = false := rfl
      simp only [hnb, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : (s.probe.child0.isNone && s.probe.child1.isNone) = true
      · have hun : kprobeUnused { s.probe with flagOptimized := false, text := .orig } = true := by
          simp [hall, hfdis, hle]
        simp only [hun, ↓reduceIte]
        refine ⟨?_, by trivial, by trivial, by trivial, by trivial, by simp⟩
        apply wf_update_probe h
        unfold ProbeWF
        simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hngF]
        exact ⟨rfl, hrt, hro, hpostEq, by simp [hle, hfdis],
               by simp [queueActiveWF, genValidProp_curGen, hle, hfdis, readerDrainedByGen_curGen h]⟩
      · have hleF := Bool.eq_false_iff.mpr hle
        have hun : kprobeUnused { s.probe with flagOptimized := false, text := .orig } = false := by
          simp [hleF]
        simp only [hun, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, by trivial, by trivial, by trivial, by trivial, by simp⟩
        apply wf_update_probe h
        unfold ProbeWF
        simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hngF]
        exact ⟨by simp [hhashT], hrt, hro, hpostEq, by simpa [hleF] using hcd,
               by simp [queueActiveWF, genValidProp_curGen, hq.2.2.1, hfdis,
                        readerDrainedByGen_curGen h]⟩
    · have hfdisF := Bool.eq_false_iff.mpr hfdis
      have hsd : ((kprobeDisabled { s.probe with flagOptimized := false, text := .int3 } || s.allDisarmed) &&
                  !kprobeGone { s.probe with flagOptimized := false, text := .int3 } &&
                  s.probe.hashed) = false := by
        simp [hfdisF, hngF, hadF]
      simp only [hsd, Bool.false_eq_true, ↓reduceIte]
      have hun : kprobeUnused { s.probe with flagOptimized := false, text := .int3 } = false := by
        simp [hfdisF, hngF]
      simp only [hun, Bool.false_eq_true, ↓reduceIte]
      have hleF : (s.probe.child0.isNone && s.probe.child1.isNone) = false := by
        cases hle : (s.probe.child0.isNone && s.probe.child1.isNone) with
        | false => rfl
        | true => simp [hle, hfdisF] at hcd
      refine ⟨?_, by trivial, by trivial, by trivial, by trivial, by simp⟩
      apply wf_update_probe h
      unfold ProbeWF
      simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hngF]
      exact ⟨by simp [hhashT], hrt, hro, hpostEq, by simpa [hleF] using hcd,
             by simp [queueActiveWF, genValidProp_curGen, hq.2.2.1, hfdisF, hadF,
                      readerDrainedByGen_curGen h]⟩
  · have hquB : (s.probe.queue == .unoptimizing s.curGen) = false := by
      cases hEq : (s.probe.queue == .unoptimizing s.curGen) with
      | false => rfl
      | true => exact False.elim (hqu (by simpa using hEq))
    simp only [hquB, Bool.false_eq_true, ↓reduceIte]
    refine ⟨h, by trivial, by trivial, by trivial, by trivial, ?_⟩
    intro g' hqu'
    have hp := h.probeWF; unfold ProbeWF at hp
    by_cases hall : s.probe.allocated = true
    · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      rcases hp with ⟨_, _, _, hrest⟩
      by_cases hg : s.probe.flagGone = true
      · simp only [hg, ↓reduceIte] at hrest
        rcases hrest.2.2.2.2.2 with ⟨hqn, _⟩ | ⟨_, hqf, _⟩
        · simp [hqu'] at hqn
        · simp [hqu'] at hqf
      · have hgF := Bool.eq_false_iff.mpr hg
        simp only [hgF, Bool.false_eq_true, ↓reduceIte] at hrest
        rcases hrest with ⟨_, _, hq⟩
        unfold queueActiveWF at hq; rw [hqu'] at hq
        rw [hq.1] at hqu'; exact hqu hqu'
    · simp only [hall, Bool.not_false, ↓reduceIte] at hp
      rw [hp] at hqu'; simp [AggrProbe.unallocated] at hqu'

private theorem dispatch_snap_wf {s1 : OptSystemState} (hs1 : OptWellFormed s1)
    (hs1_g0 : s1.gen0 = { inFlight := false, ready := false })
    (hs1_g1 : s1.gen1 = { inFlight := false, ready := false })
    (hnoUnopt1 : ∀ g', s1.probe.queue ≠ .unoptimizing g') :
    let g := s1.curGen
    let s2 := s1.setGen g { inFlight := true, ready := false }
    let p2 := s2.probe
    let pSnap :=
      if p2.allocated then
        { p2 with
            tailReaders := snapshotReader p2.tailReaders g
            optinsnReaders := snapshotReader p2.optinsnReaders g }
      else p2
    OptWellFormed { s2 with curGen := g.next, probe := pSnap } := by
  simp only []
  have hgv_only_cg : ∀ g', genValidProp s1.curGen s1.gen0 s1.gen1 g' → g' = s1.curGen := by
    intro g' hgv
    rcases hgv with hEq | hInf
    · exact hEq
    · cases g' <;> simp [hs1_g0, hs1_g1, getGenPair] at hInf
  have hr_no_drain : ∀ r, readerValidProp s1.gen0 s1.gen1 r → (r = .clear ∨ r = .active) := by
    intro r hrv
    cases r with
    | clear => exact Or.inl rfl
    | active => exact Or.inr rfl
    | draining g' =>
      have ⟨hinf', _⟩ := hrv g' rfl
      cases g' <;> simp [hs1_g0, hs1_g1, getGenPair] at hinf'
  generalize hs2_def : s1.setGen s1.curGen { inFlight := true, ready := false } = s2
  have hs2_gv : genValidProp s1.curGen.next s2.gen0 s2.gen1 s1.curGen := by
    apply Or.inr
    rw [← hs2_def]
    cases s1.curGen <;> simp [OptSystemState.setGen, getGenPair]
  have hs2_snap_valid : ∀ r, (r = .clear ∨ r = .active) →
      readerValidProp s2.gen0 s2.gen1 (snapshotReader r s1.curGen) ∧
      readerDrainedByGen s2.gen0 s2.gen1 s1.curGen (snapshotReader r s1.curGen) := by
    intro r hrca
    rcases hrca with rfl | rfl
    · refine ⟨readerValidProp_clear _ _, ?_⟩
      exact ⟨fun _ _ => Or.inl rfl, fun _ => rfl⟩
    · simp only [snapshotReader]
      refine ⟨?_, ?_⟩
      · intro g' heq
        have hgg : g' = s1.curGen := by injection heq with h; exact h.symm
        rw [hgg, ← hs2_def]
        cases hcg : s1.curGen <;> simp [hcg, OptSystemState.setGen, getGenPair, hs1_g0, hs1_g1]
      · refine ⟨fun _ _ => Or.inr rfl, fun hrdy => ?_⟩
        rw [← hs2_def] at hrdy
        cases hcg : s1.curGen <;> rw [hcg] at hrdy <;>
          simp [OptSystemState.setGen, getGenPair, hs1_g0, hs1_g1] at hrdy
  refine ⟨by rw [← hs2_def]; cases s1.curGen <;> exact hs1.noOptinsnUaf,
          by rw [← hs2_def]; cases s1.curGen <;> exact hs1.noTailOverwrite,
          by rw [← hs2_def]; cases s1.curGen <;> exact hs1.noCorruptText,
          by rw [← hs2_def]; cases s1.curGen <;> simp [OptSystemState.setGen, hs1_g0, hs1_g1],
          by rw [← hs2_def]; cases s1.curGen <;> simp [OptSystemState.setGen, hs1_g0, hs1_g1],
          by rw [← hs2_def]; cases s1.curGen <;> simp [GenId.next, OptSystemState.setGen, getGenPair, hs1_g0, hs1_g1],
          ?_, ?_⟩
  · have hsibW := hs1.sibWF
    have hs2_sib : s2.sibling = s1.sibling := by rw [← hs2_def]; cases s1.curGen <;> rfl
    have hs2_ad : s2.allDisarmed = s1.allDisarmed := by rw [← hs2_def]; cases s1.curGen <;> rfl
    rw [hs2_ad, hs2_sib]
    cases hs : s1.sibling with
    | unregistered | disabled => trivial
    | enabled b => simpa [sibValidProp, hs] using hsibW
    | cooling g' =>
      simp only [sibValidProp, hs] at hsibW
      have hEq := hgv_only_cg g' hsibW
      rw [hEq]; exact hs2_gv
  · have hp1 := hs1.probeWF
    have hs2_ao : s2.allowOptimization = s1.allowOptimization := by rw [← hs2_def]; cases s1.curGen <;> rfl
    have hs2_ad : s2.allDisarmed = s1.allDisarmed := by rw [← hs2_def]; cases s1.curGen <;> rfl
    have hs2_sib : s2.sibling = s1.sibling := by rw [← hs2_def]; cases s1.curGen <;> rfl
    have hs2_p : s2.probe = s1.probe := by rw [← hs2_def]; cases s1.curGen <;> rfl
    rw [hs2_ao, hs2_ad, hs2_sib, hs2_p]
    unfold ProbeWF at hp1 ⊢
    by_cases hall : s1.probe.allocated = true
    · simp only [hall, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hp1 ⊢
      rcases hp1 with ⟨hh, hrt, hro, hrest⟩
      have ⟨hrt2, hrdT2⟩ := hs2_snap_valid _ (hr_no_drain _ hrt)
      have ⟨hro2, hrdO2⟩ := hs2_snap_valid _ (hr_no_drain _ hro)
      refine ⟨hh, hrt2, hro2, ?_⟩
      by_cases hg1 : s1.probe.flagGone = true
      · simp only [hg1, ↓reduceIte] at hrest ⊢
        refine ⟨hrest.1, hrest.2.1, hrest.2.2.1,
                by rw [hrest.2.2.2.1]; rfl,
                by rw [hrest.2.2.2.2.1]; rfl, ?_⟩
        rcases hrest.2.2.2.2.2 with h1 | ⟨g', hqf', hle', hgv'⟩
        · exact Or.inl h1
        · rw [hgv_only_cg g' hgv'] at hqf'
          exact Or.inr ⟨s1.curGen, hqf', hle', hs2_gv⟩
      · have hg1F := Bool.eq_false_iff.mpr hg1
        simp only [hg1F, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
        rcases hrest with ⟨hpe, hcd, hq⟩
        refine ⟨hpe, hcd, ?_⟩
        unfold queueActiveWF at hq ⊢
        dsimp only
        cases hqq : s1.probe.queue <;> rw [hqq] at hq
        · by_cases hfo : s1.probe.flagOptimized = true
          · simpa [hfo] using hq
          · have hfoF := Bool.eq_false_iff.mpr hfo
            simp only [hfoF, Bool.false_eq_true, ↓reduceIte] at hq ⊢
            exact ⟨by rw [hq.1]; rfl, hq.2⟩
        · rename_i g'
          have hEq := hgv_only_cg g' hq.1
          rw [hEq]
          exact ⟨hs2_gv, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1,
                 hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1,
                 hq.2.2.2.2.2.2.2.2.1, hrdT2⟩
        · exact False.elim (hnoUnopt1 _ hqq)
        · rename_i g'
          have hEq := hgv_only_cg g' hq.1
          rw [hEq]
          exact ⟨hs2_gv, hq.2.1, hq.2.2.1, hq.2.2.2.1, hrdO2⟩
        · rename_i g'
          have hEq := hgv_only_cg g' hq.1
          rw [hEq]
          exact ⟨hs2_gv, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hrdO2⟩
    · have hallF := Bool.eq_false_iff.mpr hall
      simp only [hallF, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hp1 ⊢
      exact hp1

theorem dispatchGeneration_preserves_wf {s : OptSystemState} (h : OptWellFormed s) :
    OptWellFormed (dispatchGeneration .verifiedFix s).1 := by
  unfold dispatchGeneration
  by_cases hguard : (!optprobeCanFire s || !hasQueuedProbes .verifiedFix s) = true
  · simp only [hguard, ↓reduceIte]; exact h
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hfire : optprobeCanFire s = true := by
      revert hguard; cases optprobeCanFire s <;> simp
    have hg0F : s.gen0 = { inFlight := false, ready := false } := by
      unfold optprobeCanFire GenState.active at hfire
      revert hfire
      cases s.gen0 with | mk i r =>
      cases i <;> cases r <;> simp
    have hg1F : s.gen1 = { inFlight := false, ready := false } := by
      unfold optprobeCanFire GenState.active at hfire
      rw [hg0F] at hfire
      revert hfire
      cases s.gen1 with | mk i r =>
      cases i <;> cases r <;> simp
    have hdu := doUnoptimizeGen_preserves_wf h
    simp only [] at hdu
    rcases hdu with ⟨hs1, hcg1, hg01, hg11, _, hnoUnopt1⟩
    generalize doUnoptimizeGen .verifiedFix s s.curGen = s1 at hs1 hcg1 hg01 hg11 hnoUnopt1 ⊢
    rw [← hcg1]
    exact dispatch_snap_wf hs1 (by rw [hg01, hg0F]) (by rw [hg11, hg1F]) hnoUnopt1

theorem optimizerStep_preserves_wf {s : OptSystemState} (h : OptWellFormed s) :
    OptWellFormed (optimizerStep .verifiedFix s) := by
  let s0 := { s with optThread := .idle }
  have hs0 : OptWellFormed s0 :=
    ⟨h.noOptinsnUaf, h.noTailOverwrite, h.noCorruptText,
     h.gen0Ready, h.gen1Ready, h.waitingRoomIdle, h.sibWF, h.probeWF⟩
  let s1 := if s0.gen0.ready then finalizeGeneration .verifiedFix s0 .g0 else s0
  have hs1 : OptWellFormed s1 := by
    dsimp only [s1]
    split
    · rename_i hr0; exact finalizeGeneration_preserves_wf hs0 .g0 hr0
    · exact hs0
  let s2 := if s1.gen1.ready then finalizeGeneration .verifiedFix s1 .g1 else s1
  have hs2 : OptWellFormed s2 := by
    dsimp only [s2]
    split
    · rename_i hr1; exact finalizeGeneration_preserves_wf hs1 .g1 hr1
    · exact hs1
  let s3 := (dispatchGeneration .verifiedFix s2).1
  have hs3 : OptWellFormed s3 := dispatchGeneration_preserves_wf hs2
  change OptWellFormed (if hasQueuedProbes .verifiedFix s3 && optprobeCanFire s3 then
                          kickOptimizer s3 else s3)
  split
  · exact kickOptimizer_preserves_wf hs3
  · exact hs3

-- ============================================================================
-- Top-Level Universal Inductive Theorems & Safety Corollaries (`.verifiedFix`)
-- ============================================================================

/-- Every single transition action in `OptAction` preserves `OptWellFormed` on `.verifiedFix`. -/
theorem optStep_preserves_wf {s : OptSystemState} (h : OptWellFormed s) (a : OptAction) :
    OptWellFormed (optStep .verifiedFix s a) := by
  cases a with
  | registerChild cid dis post canOpt =>
    exact registerChild_preserves_wf h cid dis post canOpt
  | unregisterChild cid =>
    exact unregisterChild_preserves_wf h cid
  | enableChild cid =>
    exact enableChild_preserves_wf h cid
  | disableChild cid =>
    exact disableChild_preserves_wf h cid
  | registerSibling dis =>
    exact registerSibling_preserves_wf h dis
  | enableSibling =>
    exact enableSibling_preserves_wf h
  | disableSibling wasOpt =>
    exact disableSibling_preserves_wf h wasOpt
  | unregisterSibling =>
    exact unregisterSibling_preserves_wf h
  | setAllowOptimization allow =>
    exact setAllowOptimization_preserves_wf h allow
  | setAllDisarmed disarm =>
    exact setAllDisarmed_preserves_wf h disarm
  | cpuExecProbe =>
    exact cpuExecProbe_preserves_wf h
  | optimizerStep =>
    exact optimizerStep_preserves_wf h
  | rcuTasksComplete g =>
    exact rcuTasksComplete_preserves_wf h g
  | killModule =>
    exact killModule_preserves_wf h

/-- Arbitrary finite traces of `OptAction` preserve `OptWellFormed` on `.verifiedFix`. -/
theorem runOptTrace_preserves_wf {s : OptSystemState} (h : OptWellFormed s)
    (acts : List OptAction) :
    OptWellFormed (runOptTrace .verifiedFix s acts) := by
  induction acts generalizing s with
  | nil => exact h
  | cons a rest ih => exact ih (optStep_preserves_wf h a)

/-- Universal safety theorem 1: `.verifiedFix` NEVER frees an `optinsn` trampoline slot while
    any preempted task is still executing inside `optinsn` (including via x86
    `setup_detour_execution()` while queued on `optimizing_list`). -/
theorem verifiedFix_never_optinsn_uaf (acts : List OptAction) :
    (runOptTrace .verifiedFix OptSystemState.init acts).optinsnUafFault = false :=
  (runOptTrace_preserves_wf init_optWellFormed acts).noOptinsnUaf

/-- Universal safety theorem 2: `.verifiedFix` NEVER overwrites `[addr + 1, addr + 5)` with a
    5-byte `JMP.d32` while a task is preempted in the 4-byte tail or while an overlapping
    sibling kprobe at `addr + 1` is armed. -/
theorem verifiedFix_never_tail_overwrite (acts : List OptAction) :
    (runOptTrace .verifiedFix OptSystemState.init acts).tailOverwriteFault = false :=
  (runOptTrace_preserves_wf init_optWellFormed acts).noTailOverwrite

/-- Universal safety theorem 3: `.verifiedFix` NEVER corrupts kernel text (neither writing
    1-byte `INT3`/opcode over an active 5-byte `JMP.d32`, nor leaving a dangling `INT3` in
    kernel text when an aggregator kprobe is freed). -/
theorem verifiedFix_never_corrupt_text (acts : List OptAction) :
    let st := runOptTrace .verifiedFix OptSystemState.init acts
    st.corruptTextFault = false ∧ st.probe.text ≠ .brokenJmp := by
  dsimp only
  have hwf := runOptTrace_preserves_wf init_optWellFormed acts
  exact ⟨hwf.noCorruptText, probe_not_brokenJmp hwf⟩

/-- Universal safety theorem 4 (Generational Waiting-Room Invariant): In `.verifiedFix`,
    `optprobe_gens[optprobe_cur_gen]` is ALWAYS idle (neither in-flight with Tasks RCU nor
    waiting for finalization), ensuring newly enqueued probes never mutate an in-flight list. -/
theorem verifiedFix_waiting_room_always_idle (acts : List OptAction) :
    let st := runOptTrace .verifiedFix OptSystemState.init acts
    (st.getGen st.curGen).active = false := by
  dsimp only
  have hwf := runOptTrace_preserves_wf init_optWellFormed acts
  rw [getGen_eq_pair]
  exact waitingRoom_not_active hwf

/-- Universal safety theorem 5 (Sibling Mutual Exclusion): Whenever `JMP.d32` is live in kernel
    text at `addr`, no overlapping sibling kprobe at `addr + 1` has `INT3` armed in text. -/
theorem verifiedFix_no_overlap_jmp_with_armed_sibling (acts : List OptAction) :
    let st := runOptTrace .verifiedFix OptSystemState.init acts
    st.probe.text = .jmp32 → st.sibling ≠ .enabled true := by
  dsimp only
  intro hjmp
  have hwf := runOptTrace_preserves_wf init_optWellFormed acts
  have hp := hwf.probeWF
  unfold ProbeWF at hp
  by_cases hall : (runOptTrace .verifiedFix OptSystemState.init acts).probe.allocated = true
  · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
    rcases hp with ⟨_, _, _, hrest⟩
    by_cases hg : (runOptTrace .verifiedFix OptSystemState.init acts).probe.flagGone = true
    · simp only [hg, ↓reduceIte] at hrest
      rw [hrest.2.1] at hjmp; contradiction
    · have hgF := Bool.eq_false_iff.mpr hg
      simp only [hgF, Bool.false_eq_true, ↓reduceIte] at hrest
      rcases hrest with ⟨_, _, hq⟩
      unfold queueActiveWF at hq
      cases hqq : (runOptTrace .verifiedFix OptSystemState.init acts).probe.queue <;> rw [hqq] at hq
      · by_cases hfo : (runOptTrace .verifiedFix OptSystemState.init acts).probe.flagOptimized = true
        · simp only [hfo, ↓reduceIte] at hq
          exact siblingDisarmed_not_enabled_true hq.2.2.2.2.2.2
        · have hfoF := Bool.eq_false_iff.mpr hfo
          simp only [hfoF, Bool.false_eq_true, ↓reduceIte] at hq
          rw [hq.2] at hjmp
          split at hjmp <;> contradiction
      · rw [hq.2.2.2.1] at hjmp; contradiction
      · exact hq.2.2.2.2.2
      · rw [hq.2.2.2.1] at hjmp
        split at hjmp <;> contradiction
      · rw [hq.2.2.2.2.1] at hjmp; contradiction
  · simp only [hall, Bool.not_false, ↓reduceIte] at hp
    rw [hp] at hjmp; simp [AggrProbe.unallocated] at hjmp

/-- Secondary inductive invariant paired with `OptWellFormed`:
    because `disarm_all_kprobes()` runs `synchronize_rcu_tasks()` before releasing
    `kprobe_mutex`, no task remains preempted inside `op->optinsn.insn` /
    `optimized_callback()` while `kprobes_all_disarmed` is true. -/
def AllDisarmedDrained (s : OptSystemState) : Prop :=
  s.allDisarmed = true → s.probe.optinsnReaders = .clear

theorem init_allDisarmedDrained : AllDisarmedDrained OptSystemState.init := by
  intro h; simp [OptSystemState.init] at h

private theorem wf_allDisarmed_text_orig_and_not_unopt {s : OptSystemState} (h : OptWellFormed s)
    (hdis : s.allDisarmed = true) :
    s.probe.text = .orig ∧ queuedUnopt s.probe = false := by
  have hp := h.probeWF
  unfold ProbeWF at hp
  by_cases hall : s.probe.allocated = true
  · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
    rcases hp with ⟨_, _, _, hrest⟩
    by_cases hg : s.probe.flagGone = true
    · simp only [hg, ↓reduceIte] at hrest
      rcases hrest with ⟨_, htxt, _, _, _, hqg⟩
      refine ⟨htxt, ?_⟩
      rcases hqg with ⟨hqn, _⟩ | ⟨g, hqf, _, _⟩
      · simp [hqn]
      · simp [hqf]
    · have hgF := Bool.eq_false_iff.mpr hg
      simp only [hgF, Bool.false_eq_true, ↓reduceIte] at hrest
      rcases hrest with ⟨_, _, hq⟩
      unfold queueActiveWF at hq
      cases hqq : s.probe.queue <;> rw [hqq] at hq
      · by_cases hfo : s.probe.flagOptimized = true
        · simp only [hfo, ↓reduceIte] at hq
          rw [hdis] at hq; exact False.elim (Bool.noConfusion hq.2.2.2.1)
        · have hfoF := Bool.eq_false_iff.mpr hfo
          simp only [hfoF, Bool.false_eq_true, ↓reduceIte, hdis, Bool.or_true] at hq
          exact ⟨hq.2, by simp [hqq]⟩
      · rw [hdis] at hq; exact False.elim (Bool.noConfusion hq.2.2.2.2.2.1)
      · rw [hdis] at hq; exact False.elim (Bool.noConfusion hq.2.2.2.2.1)
      · simp only [hdis, Bool.or_true] at hq
        exact ⟨hq.2.2.2.1, by simp [hqq]⟩
      · exact ⟨hq.2.2.2.2.1, by simp [hqq]⟩
  · have hallF := Bool.eq_false_iff.mpr hall
    simp only [hallF, Bool.not_false, ↓reduceIte] at hp
    simp [hp, AggrProbe.unallocated]

@[simp] private theorem unoptimizeKprobe_optinsnReaders_local (v : ModelVersion) (s : OptSystemState)
    (force : Bool) :
    (unoptimizeKprobe v s force).probe.optinsnReaders = s.probe.optinsnReaders := by
  apply unoptimizeKprobe_prop v s force
    (fun x => x.probe.optinsnReaders = s.probe.optinsnReaders) rfl
  · intro x hx; simp [hx]
  · intro x hx; unfold archDisarmKprobe; split <;> exact hx
  · intro x hx; exact hx
  · intro x _ _ _ hx; exact hx

private theorem armAggrKprobe_optinsnReaders (v : ModelVersion) (s : OptSystemState) :
    (armAggrKprobe v s).probe.optinsnReaders = s.probe.optinsnReaders := by
  unfold armAggrKprobe archArmKprobe
  cases v <;> dsimp only <;>
    repeat (first | rfl | simp only [optimizeKprobe_optinsnReaders, unoptimizeKprobe_optinsnReaders_local] | split)

private theorem disarmAggrKprobe_optinsnReaders (v : ModelVersion) (s : OptSystemState) :
    (disarmAggrKprobe v s).probe.optinsnReaders = s.probe.optinsnReaders := by
  unfold disarmAggrKprobe archDisarmKprobe
  repeat (first | rfl | simp only [unoptimizeKprobe_optinsnReaders_local] | split)

private theorem doUnoptimizeGen_drained (v : ModelVersion) (s : OptSystemState) (g : GenId)
    (hd : AllDisarmedDrained s) :
    AllDisarmedDrained (doUnoptimizeGen v s g) := by
  unfold doUnoptimizeGen
  split
  · have h_all : ∀ x, AllDisarmedDrained x → AllDisarmedDrained (archDisarmKprobe x) := by
      intro x hx; unfold archDisarmKprobe; split <;> exact hx
    have h_s2 : AllDisarmedDrained
        { archUnoptimizeOne s with probe := { (archUnoptimizeOne s).probe with flagOptimized := false } } :=
      hd
    have h_fin : ∀ x, AllDisarmedDrained x →
        AllDisarmedDrained (if kprobeUnused x.probe then
            { x with probe := { x.probe with hashed := false, queue := .freeing g } }
          else { x with probe := { x.probe with queue := .cooling g } }) := by
      intro x hx; split <;> exact hx
    apply h_fin
    dsimp only
    cases v <;> (dsimp only; split)
    · exact h_all _ h_s2
    · exact h_s2
    · exact h_all _ h_s2
    · exact h_s2
    · exact h_all _ h_s2
    · exact h_s2
  · exact hd

private theorem finalizeGeneration_drained (v : ModelVersion) (s : OptSystemState) (g : GenId)
    (hd : AllDisarmedDrained s) :
    AllDisarmedDrained (finalizeGeneration v s g) := by
  have h1 : AllDisarmedDrained (
      if !s.allDisarmed && s.allowOptimization && s.probe.queue == .optimizing g then
        archOptimizeOne s
      else s) := by
    split
    · intro had; unfold archOptimizeOne at had; exact hd had
    · exact hd
  have h2 : ∀ x, AllDisarmedDrained x →
      AllDisarmedDrained (
        if x.probe.queue == .freeing g then
          if kprobeUnused x.probe then freeAggrKprobe x
          else { x with probe := { x.probe with queue := .none } }
        else x) := by
    intro x hx
    split
    · split
      · intro _; rfl
      · intro had; exact hx had
    · exact hx
  have h3 : ∀ x, AllDisarmedDrained x →
      AllDisarmedDrained (
        if x.sibling == .cooling g then
          let sSib := { x with sibling := .disabled }
          match v with
          | .preFixes => sSib
          | .currentHead | .verifiedFix =>
            if getOptimizedKprobeForSibling sSib then optimizeKprobe sSib else sSib
        else x) := by
    intro x hx
    split
    · cases v with
      | preFixes => intro had; exact hx had
      | currentHead | verifiedFix =>
        dsimp only; split
        · intro had; simp only [optimizeKprobe_allDisarmed] at had
          rw [optimizeKprobe_optinsnReaders]; exact hx had
        · intro had; exact hx had
    · exact hx
  have h4 : ∀ x, AllDisarmedDrained x →
      AllDisarmedDrained (
        if x.probe.queue == .cooling g then
          if kprobeUnused x.probe then
            kickOptimizer { x with probe := { x.probe with hashed := false, queue := .freeing x.curGen } }
          else
            let sClr := { x with probe := { x.probe with queue := .none } }
            if !kprobeDisabled sClr.probe then optimizeKprobe sClr else sClr
        else x) := by
    intro x hx
    split
    · split
      · intro had; simp only [kickOptimizer_allDisarmed] at had
        simp only [kickOptimizer_probe]; exact hx had
      · dsimp only; split
        · intro had; simp only [optimizeKprobe_allDisarmed] at had
          rw [optimizeKprobe_optinsnReaders]; exact hx had
        · intro had; exact hx had
    · exact hx
  have hset : ∀ x, AllDisarmedDrained x →
      AllDisarmedDrained (x.setGen g { inFlight := false, ready := false }) := by
    intro x hx had
    cases g <;> exact hx had
  exact hset _ (h4 _ (h3 _ (h2 _ h1)))

private theorem dispatchGeneration_drained (v : ModelVersion) (s : OptSystemState)
    (hd : AllDisarmedDrained s) :
    AllDisarmedDrained (dispatchGeneration v s).1 := by
  unfold dispatchGeneration
  split
  · exact hd
  · have hs1 := doUnoptimizeGen_drained v s s.curGen hd
    have hsnap : ∀ x (g : GenId), AllDisarmedDrained x →
        AllDisarmedDrained (
          let s2 := x.setGen g { inFlight := true, ready := false }
          let p2 := s2.probe
          let pSnap := if p2.allocated then
              { p2 with tailReaders := snapshotReader p2.tailReaders g,
                        optinsnReaders := snapshotReader p2.optinsnReaders g }
            else p2
          { s2 with curGen := g.next, probe := pSnap }) := by
      intro x g hx had
      have had0 : x.allDisarmed = true := by
        cases g <;> exact had
      have hr := hx had0
      cases g <;> dsimp only [OptSystemState.setGen]
      · split
        · simp [snapshotReader, hr]
        · exact hr
      · split
        · simp [snapshotReader, hr]
        · exact hr
    apply hsnap _ s.curGen
    cases v with
    | preFixes | verifiedFix => exact hs1
    | currentHead =>
      dsimp only; split <;> exact hs1

private theorem optimizeKprobe_drained {s : OptSystemState} (hd : AllDisarmedDrained s) :
    AllDisarmedDrained (optimizeKprobe s) := by
  intro had; simp only [optimizeKprobe_allDisarmed] at had
  rw [optimizeKprobe_optinsnReaders]; exact hd had

private theorem unoptimizeKprobe_drained {v : ModelVersion} {s : OptSystemState} {force : Bool}
    (hd : AllDisarmedDrained s) :
    AllDisarmedDrained (unoptimizeKprobe v s force) := by
  intro had; simp only [unoptimizeKprobe_allDisarmed] at had
  rw [unoptimizeKprobe_optinsnReaders_local]; exact hd had

private theorem armAggrKprobe_drained {v : ModelVersion} {s : OptSystemState}
    (hd : AllDisarmedDrained s) :
    AllDisarmedDrained (armAggrKprobe v s) := by
  intro had; simp only [armAggrKprobe_allDisarmed] at had
  rw [armAggrKprobe_optinsnReaders]; exact hd had

private theorem disarmAggrKprobe_drained {v : ModelVersion} {s : OptSystemState}
    (hd : AllDisarmedDrained s) :
    AllDisarmedDrained (disarmAggrKprobe v s) := by
  intro had; simp only [disarmAggrKprobe_allDisarmed] at had
  rw [disarmAggrKprobe_optinsnReaders]; exact hd had

private theorem kickOptimizer_drained {s : OptSystemState} (hd : AllDisarmedDrained s) :
    AllDisarmedDrained (kickOptimizer s) := by
  intro had; simp only [kickOptimizer_allDisarmed] at had
  simp only [kickOptimizer_probe]; exact hd had

private theorem disableChild_drained {s : OptSystemState} (hd : AllDisarmedDrained s)
    (cid : ChildId) :
    AllDisarmedDrained (disableChild .verifiedFix s cid) := by
  unfold disableChild
  split
  · exact hd
  · cases s.probe.getChild cid with
    | none => exact hd
    | some c =>
      dsimp only; split
      · exact hd
      · have h1 : AllDisarmedDrained { s with probe := s.probe.setChild cid (some { c with disabled := true }) } := by
          intro had; cases cid <;> exact hd had
        split
        · have h2 : AllDisarmedDrained (
              let s1 := { s with probe := s.probe.setChild cid (some { c with disabled := true }) }
              if !s1.allDisarmed && !kprobeDisabled s1.probe then
                disarmAggrKprobe .verifiedFix s1
              else s1) := by
            dsimp only; split
            · exact disarmAggrKprobe_drained h1
            · exact h1
          exact h2
        · exact h1

private theorem registerChild_drained {s : OptSystemState} (hd : AllDisarmedDrained s)
    (cid : ChildId) (dis post canOpt : Bool) :
    AllDisarmedDrained (registerChild .verifiedFix s cid dis post canOpt) := by
  unfold registerChild
  by_cases hre : (s.probe.getChild cid).isSome = true
  · rw [if_pos hre]; exact hd
  · rw [if_neg hre]
    by_cases hna : (!s.probe.allocated) = true
    · rw [if_pos hna]
      have hbase : AllDisarmedDrained { s with probe := { AggrProbe.unallocated with
          allocated := true, hashed := true, optReady := canOpt, flagDisabled := dis,
          flagOptimized := false, flagGone := false, hasPost := post, queue := .none,
          text := if !s.allDisarmed && !dis then .int3 else .orig,
          tailReaders := .active, optinsnReaders := .clear }.setChild cid (some { disabled := dis, hasPost := post }) } := by
        intro _; cases cid <;> rfl
      cases canOpt
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hbase
      · simp only [↓reduceIte]; exact optimizeKprobe_drained hbase
    · rw [if_neg hna]
      by_cases hnh : (!s.probe.hashed) = true
      · rw [if_pos hnh]; exact hd
      · rw [if_neg hnh]
        by_cases hinv : (kprobeUnused s.probe && !queuedCooling s.probe && !kprobeOptready s.probe) = true
        · rw [if_pos hinv]; exact hd
        · rw [if_neg hinv]
          have hrPres : ∀ x, AllDisarmedDrained x →
              AllDisarmedDrained (
                let s2 := if kprobeGone x.probe then
                  { x with probe := { x.probe with
                      optReady := canOpt
                      flagGone := false
                      flagDisabled := true
                      flagOptimized := false
                      hasPost := false
                      text := .orig
                      child0 := if cid == .c0 then none else none
                      child1 := if cid == .c1 then none else none } }
                else x
                let s3 := if post && !s2.probe.hasPost then
                  { s2 with probe := { s2.probe with hasPost := true } } else s2
                let s4 := if post && !kprobeUnused s3.probe then
                  unoptimizeKprobe .verifiedFix s3 true else s3
                let s5 := { s4 with probe := s4.probe.setChild cid (some { disabled := dis, hasPost := post }) }
                if kprobeDisabled s5.probe && !dis then
                  let s6 := { s5 with probe := { s5.probe with flagDisabled := false } }
                  if !s6.allDisarmed then armAggrKprobe .verifiedFix s6 else s6
                else s5) := by
            intro x hx
            have h2 : AllDisarmedDrained (if kprobeGone x.probe then
                  { x with probe := { x.probe with
                      optReady := canOpt
                      flagGone := false
                      flagDisabled := true
                      flagOptimized := false
                      hasPost := false
                      text := .orig
                      child0 := if cid == .c0 then none else none
                      child1 := if cid == .c1 then none else none } }
                else x) := by split <;> exact hx
            have h3 : ∀ y, AllDisarmedDrained y →
                AllDisarmedDrained (if post && !y.probe.hasPost then
                  { y with probe := { y.probe with hasPost := true } } else y) := by
              intro y hy; split <;> exact hy
            have h4 : ∀ y, AllDisarmedDrained y →
                AllDisarmedDrained (if post && !kprobeUnused y.probe then
                  unoptimizeKprobe .verifiedFix y true else y) := by
              intro y hy; split
              · exact unoptimizeKprobe_drained hy
              · exact hy
            have h5 : ∀ y, AllDisarmedDrained y →
                AllDisarmedDrained { y with probe := y.probe.setChild cid (some { disabled := dis, hasPost := post }) } := by
              intro y hy had; cases cid <;> exact hy had
            have h6 : ∀ y, AllDisarmedDrained y →
                AllDisarmedDrained (
                  if kprobeDisabled y.probe && !dis then
                    let s6 := { y with probe := { y.probe with flagDisabled := false } }
                    if !s6.allDisarmed then armAggrKprobe .verifiedFix s6 else s6
                  else y) := by
              intro y hy; split
              · dsimp only; split
                · exact armAggrKprobe_drained hy
                · exact hy
              · exact hy
            exact h6 _ (h5 _ (h4 _ (h3 _ h2)))
          apply hrPres
          by_cases hun : kprobeUnused s.probe = true
          · rw [if_pos hun]
            by_cases hcool : queuedCooling s.probe = true
            · rw [if_pos hcool]; exact hd
            · rw [if_neg hcool]
              dsimp only
              by_cases hda : (dis || s.allDisarmed) = true
              · rw [if_pos hda]
                apply kickOptimizer_drained
                have h3 : AllDisarmedDrained (
                    let s1' := archUnoptimizeOne s
                    let s2' := { s1' with probe := { s1'.probe with flagOptimized := false } }
                    if !kprobeGone s2'.probe then archDisarmKprobe s2' else s2') := by
                  dsimp only; split
                  · unfold archDisarmKprobe; split <;> exact hd
                  · exact hd
                exact h3
              · rw [if_neg hda]
                have hOpt : AllDisarmedDrained (optimizeKprobe { s with probe := { s.probe with flagDisabled := false } }) :=
                  optimizeKprobe_drained hd
                by_cases hqu : queuedUnopt (optimizeKprobe { s with probe := { s.probe with flagDisabled := false } }).probe = true
                · rw [if_pos hqu]; exact unoptimizeKprobe_drained hOpt
                · rw [if_neg hqu]; exact hOpt
          · rw [if_neg hun]; exact hd

theorem optStep_preserves_allDisarmedDrained {s : OptSystemState} (h : OptWellFormed s)
    (hd : AllDisarmedDrained s) (a : OptAction) :
    AllDisarmedDrained (optStep .verifiedFix s a) := by
  cases a with
  | registerChild cid dis post canOpt =>
    dsimp only [optStep]; exact registerChild_drained hd cid dis post canOpt
  | unregisterChild cid =>
    dsimp only [optStep]; unfold unregisterChild
    have hdisChild := disableChild_drained hd cid
    by_cases hguard : (!s.probe.allocated || !s.probe.hashed) = true
    · simp only [hguard, ↓reduceIte]; exact hd
    · simp only [hguard, ↓reduceIte]
      cases s.probe.getChild cid with
      | none => exact hd
      | some c =>
        dsimp only
        by_cases hfree : (listSingular (disableChild .verifiedFix s cid).probe &&
                          kprobeDisarmed (disableChild .verifiedFix s cid).probe) = true
        · simp only [hfree, ↓reduceIte]; intro _; rfl
        · simp only [hfree, ↓reduceIte]
          have hs2 : AllDisarmedDrained { disableChild .verifiedFix s cid with
              probe := { (disableChild .verifiedFix s cid).probe.setChild cid none with
                hasPost := if c.hasPost && !(disableChild .verifiedFix s cid).probe.flagGone &&
                              !otherChildHasPost (disableChild .verifiedFix s cid).probe cid then
                             false else (disableChild .verifiedFix s cid).probe.hasPost } } := by
            intro had; cases cid <;> exact hdisChild had
          by_cases hopt : (!kprobeDisabled ({ disableChild .verifiedFix s cid with
              probe := { (disableChild .verifiedFix s cid).probe.setChild cid none with
                hasPost := if c.hasPost && !(disableChild .verifiedFix s cid).probe.flagGone &&
                              !otherChildHasPost (disableChild .verifiedFix s cid).probe cid then
                             false else (disableChild .verifiedFix s cid).probe.hasPost } }).probe &&
              !(disableChild .verifiedFix s cid).allDisarmed) = true
          · simp only [hopt, ↓reduceIte]; exact optimizeKprobe_drained hs2
          · simp only [hopt, ↓reduceIte]; exact hs2
  | enableChild cid =>
    dsimp only [optStep]; unfold enableChild
    have hneq : (ModelVersion.verifiedFix == ModelVersion.currentHead) = false := rfl
    simp only [hneq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hguard : (!s.probe.allocated || !s.probe.hashed || s.probe.flagGone) = true
    · rw [if_pos hguard]; exact hd
    · rw [if_neg hguard]
      cases s.probe.getChild cid with
      | none => exact hd
      | some c =>
        dsimp only
        have h1 : AllDisarmedDrained { s with probe := s.probe.setChild cid (some { c with disabled := false }) } := by
          intro had; cases cid <;> exact hd had
        by_cases hkd : kprobeDisabled ({ s with probe := s.probe.setChild cid (some { c with disabled := false }) }).probe = true
        · rw [if_pos hkd]
          have h2 : AllDisarmedDrained (
              let s1 := { s with probe := s.probe.setChild cid (some { c with disabled := false }) }
              if s1.allDisarmed && queuedUnopt s1.probe then
                unoptimizeKprobe .verifiedFix s1 true
              else s1) := by
            dsimp only
            by_cases hu : (s.allDisarmed && queuedUnopt ({ s with probe := s.probe.setChild cid (some { c with disabled := false }) }).probe) = true
            · rw [if_pos hu]; exact unoptimizeKprobe_drained h1
            · rw [if_neg hu]; exact h1
          by_cases ha : (!(if s.allDisarmed && queuedUnopt ({ s with probe := s.probe.setChild cid (some { c with disabled := false }) }).probe then
                unoptimizeKprobe .verifiedFix { s with probe := s.probe.setChild cid (some { c with disabled := false }) } true
              else { s with probe := s.probe.setChild cid (some { c with disabled := false }) }).allDisarmed) = true
          · rw [if_pos ha]; exact armAggrKprobe_drained h2
          · rw [if_neg ha]; exact h2
        · rw [if_neg hkd]; exact h1
  | disableChild cid =>
    dsimp only [optStep]; exact disableChild_drained hd cid
  | registerSibling dis =>
    dsimp only [optStep]; unfold registerSibling
    split
    · exact hd
    · split
      · exact hd
      · split
        · exact hd
        · have h1 : AllDisarmedDrained (if getOptimizedKprobeForSibling s then unoptimizeKprobe .verifiedFix s true else s) := by
            split
            · exact unoptimizeKprobe_drained hd
            · exact hd
          exact h1
  | enableSibling =>
    dsimp only [optStep]; unfold enableSibling
    cases s.sibling with
    | unregistered | enabled _ => exact hd
    | disabled | cooling _ =>
      dsimp only; split
      · exact hd
      · have h1 : AllDisarmedDrained (if getOptimizedKprobeForSibling s then unoptimizeKprobe .verifiedFix s true else s) := by
          split
          · exact unoptimizeKprobe_drained hd
          · exact hd
        exact h1
  | disableSibling wasOpt =>
    dsimp only [optStep]; unfold disableSibling
    cases s.sibling with
    | unregistered | disabled | cooling _ => exact hd
    | enabled b =>
      dsimp only; split
      · exact kickOptimizer_drained hd
      · split
        · exact optimizeKprobe_drained hd
        · exact hd
  | unregisterSibling =>
    dsimp only [optStep]; unfold unregisterSibling
    cases s.sibling with
    | unregistered | cooling _ => exact hd
    | disabled | enabled _ =>
      dsimp only; split
      · exact optimizeKprobe_drained hd
      · exact hd
  | setAllowOptimization allow =>
    dsimp only [optStep]; unfold setAllowOptimization
    cases allow with
    | true =>
      simp only [↓reduceIte]
      cases ha : s.allowOptimization
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hact : (s.probe.allocated && s.probe.hashed && !kprobeDisabled s.probe)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hd
        · simp only [↓reduceIte]; exact optimizeKprobe_drained (s := { s with allowOptimization := true }) hd
      · simp only [↓reduceIte]; exact hd
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases ha : s.allowOptimization
      · simp only [Bool.not_false, ↓reduceIte]; exact hd
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hact : (s.probe.allocated && s.probe.hashed && !kprobeDisabled s.probe)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hd
        · simp only [↓reduceIte]; exact unoptimizeKprobe_drained (s := { s with allowOptimization := false }) hd
  | setAllDisarmed disarm =>
    dsimp only [optStep]; unfold setAllDisarmed
    cases disarm with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      split
      · exact hd
      · intro had
        have hs2ad : (if s.probe.allocated && s.probe.hashed && !kprobeDisabled s.probe then
            armAggrKprobe .verifiedFix { s with allDisarmed := false }
          else { s with allDisarmed := false }).allDisarmed = false := by
          split <;> simp
        generalize (if s.probe.allocated && s.probe.hashed && !kprobeDisabled s.probe then
            armAggrKprobe .verifiedFix { s with allDisarmed := false }
          else { s with allDisarmed := false }) = s2 at hs2ad had
        cases hsib : s2.sibling with
        | enabled b =>
          rw [hsib] at had
          cases b
          · dsimp only at had
            split at had
            · simp only [unoptimizeKprobe_allDisarmed] at had; rw [hs2ad] at had; contradiction
            · rw [hs2ad] at had; contradiction
          · rw [hs2ad] at had; contradiction
        | unregistered | disabled | cooling _ =>
          rw [hsib] at had; rw [hs2ad] at had; contradiction
    | true =>
      have hwf' := setAllDisarmed_preserves_wf h true
      by_cases had : s.allDisarmed = true
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, had]; exact hd
      · have hadF := Bool.eq_false_iff.mpr had
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hadF]
        intro _
        have hsync : ∀ x, OptWellFormed (match (synchronizeRcuTasks x).sibling with
                            | .enabled true => { synchronizeRcuTasks x with sibling := .enabled false }
                            | _ => synchronizeRcuTasks x) →
                          (match (synchronizeRcuTasks x).sibling with
                            | .enabled true => { synchronizeRcuTasks x with sibling := .enabled false }
                            | _ => synchronizeRcuTasks x).probe.optinsnReaders = .clear := by
          intro x hwx
          have hpeq : (match (synchronizeRcuTasks x).sibling with
              | .enabled true => { synchronizeRcuTasks x with sibling := .enabled false }
              | _ => synchronizeRcuTasks x).probe = (synchronizeRcuTasks x).probe := by
            cases (synchronizeRcuTasks x).sibling with
            | enabled b => cases b <;> rfl
            | unregistered | disabled | cooling _ => rfl
          by_cases ha : x.probe.allocated = true
          · rw [hpeq]; unfold synchronizeRcuTasks; simp [ha]
          · have haF := Bool.eq_false_iff.mpr ha
            have hp := hwx.probeWF
            unfold ProbeWF at hp
            have ha' : (match (synchronizeRcuTasks x).sibling with
                | .enabled true => { synchronizeRcuTasks x with sibling := .enabled false }
                | _ => synchronizeRcuTasks x).probe.allocated = false := by
              rw [hpeq]; unfold synchronizeRcuTasks; simp [haF]
            simp only [ha', Bool.not_false, ↓reduceIte] at hp
            rw [hp]; rfl
        apply hsync
        unfold setAllDisarmed at hwf'
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hadF] at hwf'
        exact hwf'
  | cpuExecProbe =>
    dsimp only [optStep]; unfold cpuExecProbe
    split
    · exact hd
    · intro had
      have ⟨htxt, _⟩ := wf_allDisarmed_text_orig_and_not_unopt h had
      have hopen : optinsnOpen s.probe = false := by
        simp [optinsnOpen, htxt]
      simp [hopen, hd had]
  | optimizerStep =>
    dsimp only [optStep]
    let s0 := { s with optThread := .idle }
    have h0 : AllDisarmedDrained s0 := hd
    let s1 := if s0.gen0.ready then finalizeGeneration .verifiedFix s0 .g0 else s0
    have h1 : AllDisarmedDrained s1 := by
      dsimp only [s1]; split
      · exact finalizeGeneration_drained .verifiedFix _ .g0 h0
      · exact h0
    let s2 := if s1.gen1.ready then finalizeGeneration .verifiedFix s1 .g1 else s1
    have h2 : AllDisarmedDrained s2 := by
      dsimp only [s2]; split
      · exact finalizeGeneration_drained .verifiedFix _ .g1 h1
      · exact h1
    let s3 := (dispatchGeneration .verifiedFix s2).1
    have h3 : AllDisarmedDrained s3 := dispatchGeneration_drained .verifiedFix s2 h2
    change AllDisarmedDrained (if hasQueuedProbes .verifiedFix s3 && optprobeCanFire s3 then
                                 kickOptimizer s3 else s3)
    split
    · exact kickOptimizer_drained h3
    · exact h3
  | rcuTasksComplete g =>
    dsimp only [optStep]; unfold rcuTasksComplete
    dsimp only
    cases hcond : ((s.getGen g).inFlight && !(s.getGen g).ready)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hd
    · simp only [↓reduceIte]
      intro had
      have had0 : s.allDisarmed = true := by
        cases g <;> exact had
      have hr := hd had0
      clear had
      cases g <;> dsimp only [OptSystemState.setGen]
      · by_cases hpa : s.probe.allocated = true <;> simp [completeReader, hr, hpa]
      · by_cases hpa : s.probe.allocated = true <;> simp [completeReader, hr, hpa]
  | killModule =>
    dsimp only [optStep]; unfold killModule
    cases h1 : (!s.probe.allocated || !s.probe.hashed || s.probe.flagGone)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h2 : (s.probe.tailReaders != .clear || s.probe.optinsnReaders != .clear ||
                  s.sibling != .unregistered)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · split
          · split
            · exact kickOptimizer_drained hd
            · split <;> exact hd
          · exact hd
        · exact hd
      · simp only [↓reduceIte]; exact hd
    · simp only [↓reduceIte]; exact hd

theorem runOptTrace_preserves_wf_and_drained {s : OptSystemState} (h : OptWellFormed s)
    (hd : AllDisarmedDrained s) (acts : List OptAction) :
    OptWellFormed (runOptTrace .verifiedFix s acts) ∧
    AllDisarmedDrained (runOptTrace .verifiedFix s acts) := by
  induction acts generalizing s with
  | nil => exact ⟨h, hd⟩
  | cons a rest ih =>
    exact ih (optStep_preserves_wf h a) (optStep_preserves_allDisarmedDrained h hd a)

/-- Universal safety theorem 6 (Global Disarm Invariant): Whenever `kprobes_all_disarmed`
    is true (after `disarm_all_kprobes()` runs `flush_unoptimizing_kprobes()` and
    `synchronize_rcu_tasks()`), no non-trampoline optprobe remains on `unoptimizing_list`,
    kernel text is strictly `.orig`, no preempted task remains inside `op->optinsn.insn` /
    `optimized_callback()` (`optinsnReaders = .clear`), and neither `opt_pre_handler()`
    nor `aggr_pre_handler()` can ever fire. -/
theorem verifiedFix_allDisarmed_never_armed_or_fires (acts : List OptAction) :
    let st := runOptTrace .verifiedFix OptSystemState.init acts
    st.allDisarmed = true →
    st.probe.text = .orig ∧ queuedUnopt st.probe = false ∧
    st.probe.optinsnReaders = .clear ∧
    optPreHandlerFires st = false ∧ aggrPreHandlerFires st = false := by
  dsimp only
  intro hdis
  have ⟨hwf, hdr⟩ := runOptTrace_preserves_wf_and_drained init_optWellFormed init_allDisarmedDrained acts
  have ⟨htxt, hun⟩ := wf_allDisarmed_text_orig_and_not_unopt hwf hdis
  have hclr := hdr hdis
  refine ⟨htxt, hun, hclr, ?_, ?_⟩
  · simp [optPreHandlerFires, htxt, hclr]
  · simp [aggrPreHandlerFires, htxt]

end Kprobes
