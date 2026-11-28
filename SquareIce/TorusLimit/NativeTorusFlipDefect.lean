import SquareIce.Components.NativeBoundedComponentLocality
import SquareIce.TorusLimit.FiniteComponentFlipDLR
import SquareIce.TorusLimit.FlatStarRemoteIndependence

set_option maxHeartbeats 800000

/-!
# Native torus-flip escape defect

A native flip need not map a finite zero-winding torus lift into the range of
that torus's periodic lift.  On the states where it does, involutivity and
injectivity of the lift give an exact involution.  Consequently every
native-invariant cylinder statistic has the same surviving-range count after
flipping; the only error is its contribution on the escaping states.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeTorusFlipDefect

open InfiniteVolume EnvironmentCompact TorusLimit FlatStar
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.TorusLimit.NativeFlatFamilyLimitFlip
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentLocality
open SquareIce.ComponentBandBridge.CompatibleO1.RestrictedGoodSeedsDLR
open SquareIce.ComponentBandBridge.CompatibleO1.E3Integrity

noncomputable section

/-- The output of `T` on a lifted finite state is again in the range of the
same finite lift.  No native-flip invariance is contained in this predicate. -/
def LiftSurvives {α : Type*} (T : Environment → Environment)
    (L : α → Environment) (ω : α) : Prop :=
  ∃ η : α, T (L ω) = L η

/-- A chosen representative of the surviving flipped lift. -/
noncomputable def survivingFlipPartner {α : Type*} {T : Environment → Environment}
    {L : α → Environment} (ω : {ω : α // LiftSurvives T L ω}) : α :=
  Classical.choose ω.2

lemma survivingFlipPartner_spec {α : Type*} {T : Environment → Environment}
    {L : α → Environment} (ω : {ω : α // LiftSurvives T L ω}) :
    T (L ω.1) = L (survivingFlipPartner ω) :=
  Classical.choose_spec ω.2

lemma survivingFlipPartner_unique {α : Type*} {T : Environment → Environment}
    {L : α → Environment} (hL : Function.Injective L)
    (ω : {ω : α // LiftSurvives T L ω}) {η : α}
    (hη : T (L ω.1) = L η) : survivingFlipPartner ω = η :=
  hL ((survivingFlipPartner_spec ω).symm.trans hη)

lemma survivingFlipPartner_flip {α : Type*} {T : Environment → Environment}
    {L : α → Environment} (hT : Function.Involutive T)
    (ω : {ω : α // LiftSurvives T L ω}) :
    T (L (survivingFlipPartner ω)) = L ω.1 := by
  rw [← survivingFlipPartner_spec ω, hT]

lemma survivingFlipPartner_survives {α : Type*} {T : Environment → Environment}
    {L : α → Environment} (hT : Function.Involutive T)
    (ω : {ω : α // LiftSurvives T L ω}) :
    LiftSurvives T L (survivingFlipPartner ω) :=
  ⟨ω.1, survivingFlipPartner_flip hT ω⟩

/-- The native flip is an involution on the surviving periodic range, with
any native-invariant carrier retained exactly. -/
noncomputable def survivingFlipEquiv {α : Type*} {T : Environment → Environment}
    {L : α → Environment} (hT : Function.Involutive T)
    (hL : Function.Injective L) {B : Environment → Prop}
    (hB : ∀ x, B (T x) ↔ B x) :
    {ω : α // LiftSurvives T L ω ∧ B (L ω)} ≃
      {ω : α // LiftSurvives T L ω ∧ B (L ω)} := by
  let toFun : {ω : α // LiftSurvives T L ω ∧ B (L ω)} →
      {ω : α // LiftSurvives T L ω ∧ B (L ω)} := fun ω =>
    let u : {u : α // LiftSurvives T L u} := ⟨ω.1, ω.2.1⟩
    ⟨survivingFlipPartner u, survivingFlipPartner_survives hT u, by
      have h := (hB (L ω.1)).mpr ω.2.2
      rwa [survivingFlipPartner_spec u] at h⟩
  have hleft (ω : {ω : α // LiftSurvives T L ω ∧ B (L ω)}) :
      toFun (toFun ω) = ω := by
    apply Subtype.ext
    let u : {u : α // LiftSurvives T L u} := ⟨ω.1, ω.2.1⟩
    let v : {v : α // LiftSurvives T L v} :=
      ⟨survivingFlipPartner u, survivingFlipPartner_survives hT u⟩
    change survivingFlipPartner v = ω.1
    exact survivingFlipPartner_unique hL v (survivingFlipPartner_flip hT u)
  exact ⟨toFun, toFun, hleft, hleft⟩

/-- Exact surviving-range count for every set and every carrier fixed by the
native transformation.  The equality is for arbitrary finite state spaces;
no probability normalization or positivity denominator is needed. -/
theorem sum_surviving_flip_eq {α : Type*} [Fintype α] [DecidableEq α]
    {T : Environment → Environment} {L : α → Environment}
    (hT : Function.Involutive T) (hL : Function.Injective L)
    {B : Environment → Prop} (hB : ∀ x, B (T x) ↔ B x) (C : Set Environment) :
    (∑ ω : α, if LiftSurvives T L ω ∧ B (L ω) ∧ T (L ω) ∈ C then (1 : ℝ) else 0) =
      ∑ ω : α, if LiftSurvives T L ω ∧ B (L ω) ∧ L ω ∈ C then (1 : ℝ) else 0 := by
  let P : α → Prop := fun ω => LiftSurvives T L ω ∧ B (L ω)
  let QN : α → Prop := fun ω => T (L ω) ∈ C
  let QO : α → Prop := fun ω => L ω ∈ C
  let e := survivingFlipEquiv hT hL hB
  have hmem (ω : {ω : α // P ω}) : QO (e ω).1 ↔ QN ω.1 := by
    let u : {u : α // LiftSurvives T L u} := ⟨ω.1, ω.2.1⟩
    change L (survivingFlipPartner u) ∈ C ↔ T (L ω.1) ∈ C
    rw [survivingFlipPartner_spec u]
  let ef : {ω : {ω : α // P ω} // QN ω.1} ≃
      {ω : {ω : α // P ω} // QO ω.1} :=
    Equiv.subtypeEquiv e (fun ω => (hmem ω).symm)
  let eall : {ω : α // P ω ∧ QN ω} ≃ {ω : α // P ω ∧ QO ω} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter P QN).symm.trans
      (ef.trans (Equiv.subtypeSubtypeEquivSubtypeInter P QO))
  simp only [← and_assoc]
  change (∑ ω : α, if P ω ∧ QN ω then (1 : ℝ) else 0) =
    ∑ ω : α, if P ω ∧ QO ω then (1 : ℝ) else 0
  rw [sum_ite_one_eq_card_subtype, sum_ite_one_eq_card_subtype]
  exact congrArg (fun k : ℕ => (k : ℝ)) (Fintype.card_congr eall)

/-- Split a carrier statistic into its surviving and escaping contributions. -/
theorem sum_carrier_eq_surviving_add_escaping {α : Type*} [Fintype α] [DecidableEq α]
    {T : Environment → Environment} {L : α → Environment}
    {B : Environment → Prop} (Q : α → Prop) :
    (∑ ω : α, if B (L ω) ∧ Q ω then (1 : ℝ) else 0) =
      (∑ ω : α, if LiftSurvives T L ω ∧ B (L ω) ∧ Q ω then (1 : ℝ) else 0) +
      ∑ ω : α, if ¬LiftSurvives T L ω ∧ B (L ω) ∧ Q ω then (1 : ℝ) else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _hω
  by_cases hs : LiftSurvives T L ω <;> by_cases hb : B (L ω) <;>
    by_cases hq : Q ω <;> simp [hs, hb, hq]

/-- **Exact finite-volume relative bias.**  Flipping changes the full count
only by the difference of its two contributions on states whose flipped lift
escapes the finite periodic range. -/
theorem sum_flip_sub_original_eq_escaping_sub_escaping {α : Type*}
    [Fintype α] [DecidableEq α] {T : Environment → Environment} {L : α → Environment}
    (hT : Function.Involutive T) (hL : Function.Injective L)
    {B : Environment → Prop} (hB : ∀ x, B (T x) ↔ B x) (C : Set Environment) :
    (∑ ω : α, if B (L ω) ∧ T (L ω) ∈ C then (1 : ℝ) else 0) -
      (∑ ω : α, if B (L ω) ∧ L ω ∈ C then (1 : ℝ) else 0) =
    (∑ ω : α, if ¬LiftSurvives T L ω ∧ B (L ω) ∧ T (L ω) ∈ C then
      (1 : ℝ) else 0) -
    (∑ ω : α, if ¬LiftSurvives T L ω ∧ B (L ω) ∧ L ω ∈ C then
      (1 : ℝ) else 0) := by
  rw [sum_carrier_eq_surviving_add_escaping (T := T) (Q := fun ω => T (L ω) ∈ C),
    sum_carrier_eq_surviving_add_escaping (T := T) (Q := fun ω => L ω ∈ C),
    sum_surviving_flip_eq hT hL hB C]
  ring

/-- The absolute count bias is at most the total escaping count.  Both bad
contributions range between zero and that same total, so no extra factor two
is necessary. -/
theorem abs_sum_flip_sub_original_le_escaping {α : Type*}
    [Fintype α] [DecidableEq α] {T : Environment → Environment} {L : α → Environment}
    (hT : Function.Involutive T) (hL : Function.Injective L)
    {B : Environment → Prop} (hB : ∀ x, B (T x) ↔ B x) (C : Set Environment) :
    |(∑ ω : α, if B (L ω) ∧ T (L ω) ∈ C then (1 : ℝ) else 0) -
      (∑ ω : α, if B (L ω) ∧ L ω ∈ C then (1 : ℝ) else 0)| ≤
    ∑ ω : α, if ¬LiftSurvives T L ω then (1 : ℝ) else 0 := by
  let E : ℝ := ∑ ω : α, if ¬LiftSurvives T L ω then (1 : ℝ) else 0
  let N : ℝ := ∑ ω : α, if ¬LiftSurvives T L ω ∧ B (L ω) ∧ T (L ω) ∈ C then
    (1 : ℝ) else 0
  let O : ℝ := ∑ ω : α, if ¬LiftSurvives T L ω ∧ B (L ω) ∧ L ω ∈ C then
    (1 : ℝ) else 0
  have hE : 0 ≤ E := by
    dsimp only [E]
    exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  have hN0 : 0 ≤ N := by
    dsimp only [N]
    exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  have hO0 : 0 ≤ O := by
    dsimp only [O]
    exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  have hNE : N ≤ E := by
    dsimp only [N, E]
    apply Finset.sum_le_sum
    intro ω _hω
    by_cases hs : LiftSurvives T L ω <;> by_cases hb : B (L ω) <;>
      by_cases hc : T (L ω) ∈ C <;> simp [hs, hb, hc]
  have hOE : O ≤ E := by
    dsimp only [O, E]
    apply Finset.sum_le_sum
    intro ω _hω
    by_cases hs : LiftSurvives T L ω <;> by_cases hb : B (L ω) <;>
      by_cases hc : L ω ∈ C <;> simp [hs, hb, hc]
  rw [sum_flip_sub_original_eq_escaping_sub_escaping hT hL hB C]
  change |N - O| ≤ E
  rw [abs_le]
  constructor <;> linarith

/-- Real measure of a measurable event under the normalized zero-winding
lift, written as its literal finite average. -/
theorem measureReal_zeroWinding_eq_average {n : ℕ} [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] {A : Set Environment}
    (hA : MeasurableSet A) :
    (zeroWindingFiniteVolumeMeasure n).real A =
      (∑ ω : ZeroWindingEnvironment n,
        if periodicLift ω.1 ∈ A then (1 : ℝ) else 0) /
        (Fintype.card (ZeroWindingEnvironment n) : ℝ) := by
  let f : Environment → ℝ := A.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hA
  calc
    (zeroWindingFiniteVolumeMeasure n).real A =
        ∫ x, f x ∂zeroWindingFiniteVolumeMeasure n := by
      exact (integral_indicator_one hA).symm
    _ = (∑ ω : ZeroWindingEnvironment n, f (periodicLift ω.1)) /
        (Fintype.card (ZeroWindingEnvironment n) : ℝ) :=
      integral_zeroWindingFiniteVolumeMeasure_eq_average n f hf
    _ = _ := by
      congr 1

/-- **Uniform torus escape bound.**  For an involutive measurable native
transformation and an invariant measurable carrier, the real-measure bias on
an arbitrary measurable cylinder is bounded by the probability that the
flipped lift leaves the periodic range. -/
theorem abs_measureReal_flip_sub_original_le_escape {n : ℕ} [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] {T : Environment → Environment}
    (hT : Function.Involutive T) (hTmeas : Measurable T)
    {B : Set Environment} (hB : ∀ x, x ∈ B ↔ T x ∈ B)
    (hBmeas : MeasurableSet B) {C : Set Environment} (hC : MeasurableSet C) :
    |(zeroWindingFiniteVolumeMeasure n).real (B ∩ T ⁻¹' C) -
      (zeroWindingFiniteVolumeMeasure n).real (B ∩ C)| ≤
    (zeroWindingFiniteVolumeMeasure n).real (T ⁻¹' Set.range
      (fun ω : ZeroWindingEnvironment n => periodicLift ω.1))ᶜ := by
  let L : ZeroWindingEnvironment n → Environment := fun ω => periodicLift ω.1
  have hL : Function.Injective L := by
    intro ω η heq
    apply Subtype.ext
    exact periodicLift_injective n heq
  have hpre : MeasurableSet (T ⁻¹' C) := hC.preimage hTmeas
  have hR : MeasurableSet (Set.range L) := (Set.finite_range L).measurableSet
  have hE : MeasurableSet (T ⁻¹' Set.range L)ᶜ := (hR.preimage hTmeas).compl
  have hsum := abs_sum_flip_sub_original_le_escaping
    (α := ZeroWindingEnvironment n) (T := T) (L := L)
    hT hL (B := fun x => x ∈ B) (fun x => (hB x).symm) C
  rw [measureReal_zeroWinding_eq_average (hBmeas.inter hpre),
    measureReal_zeroWinding_eq_average (hBmeas.inter hC),
    measureReal_zeroWinding_eq_average hE]
  have hesc (ω : ZeroWindingEnvironment n) :
      periodicLift ω.1 ∈ (T ⁻¹' Set.range L)ᶜ ↔ ¬LiftSurvives T L ω := by
    change (T (L ω) ∉ Set.range L) ↔ ¬∃ η, T (L ω) = L η
    constructor
    · intro hn hs
      obtain ⟨η, hη⟩ := hs
      exact hn ⟨η, hη.symm⟩
    · intro hn hr
      obtain ⟨η, hη⟩ := hr
      exact hn ⟨η, hη.symm⟩
  simp only [Set.mem_inter_iff, Set.mem_preimage, hesc]
  have hcard : 0 < (Fintype.card (ZeroWindingEnvironment n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ZeroWindingEnvironment n))
  have hnorm := div_le_div_of_nonneg_right hsum hcard.le
  simpa only [← sub_div, abs_div, abs_of_pos hcard, L] using hnorm

/-- The actual escaping-output event for one native flip and one finite
zero-winding torus. -/
def nativeTorusEscapeSet (n : ℕ) [NeZero n] (seed : Lattice) (hseed : OddFace seed) :
    Set Environment :=
  (boundedComponentFlip seed hseed ⁻¹' Set.range
    (fun ω : ZeroWindingEnvironment n => periodicLift ω.1))ᶜ

/-- The complete marked carrier is fixed by every native flip. -/
theorem goodSeeds_finite_and_nativeFlip_iff (s : Finset OddFaceIndex)
    (i : OddFaceIndex) (ω : Environment) :
    (GoodSeeds s (boundedComponentFlip i.1 i.2 ω) ∧
        FiniteComponentAt i.1 (boundedComponentFlip i.1 i.2 ω)) ↔
      (GoodSeeds s ω ∧ FiniteComponentAt i.1 ω) := by
  rw [goodSeeds_iff_of_selectedField_eq
    (selectedField_boundedComponentFlip i.1 i.2 ω) s,
    finiteComponentAt_boundedComponentFlip_iff]

/-- Null frontier of the original, unflipped marked finite-height cylinder.
The proof uses the same actual full-plane radius input as the accepted
flipped-locality theorem; no finite-volume flip hypothesis is introduced. -/
theorem commonLimit_frontier_goodSeeds_finite_original_null
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hradius : ActualRadiusCircuitInterface
      (commonLimitCertificate H U).balancedPlaneLimit.model A)
    (s : Finset OddFaceIndex) (i : OddFaceIndex) {C : Set Environment}
    (hCfin : C ∈ finiteHeightCylinders) :
    (H.law : Measure Environment) (frontier {ω : Environment | GoodSeeds s ω ∧
      FiniteComponentAt i.1 ω ∧ ω ∈ C}) = 0 := by
  let D : Set Environment := {ω | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω ∧ ω ∈ C}
  let E : Set Environment := {ω | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω ∧ ω ∈ Cᶜ}
  let G : Set Environment := {ω | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω}
  have hGood : IsOpen {ω : Environment | GoodSeeds s ω} :=
    isOpen_of_heightLocallyPersistent (heightLocallyPersistent_goodSeeds s)
  have hFin : IsOpen {ω : Environment | FiniteComponentAt i.1 ω} :=
    isOpen_of_heightLocallyPersistent (heightLocallyPersistent_finiteComponentAt i.1)
  have hD : IsOpen D :=
    hGood.inter (hFin.inter (isClopen_of_mem_finiteHeightCylinders hCfin).isOpen)
  have hE : IsOpen E := hGood.inter (hFin.inter
    (isClopen_of_mem_finiteHeightCylinders (compl_mem_finiteHeightCylinders hCfin)).isOpen)
  have hDE : Disjoint D E := by
    apply Set.disjoint_left.mpr
    intro ω hωD hωE
    exact hωE.2.2 hωD.2.2
  have hcover : G ⊆ D ∪ E := by
    intro ω hω
    by_cases hmem : ω ∈ C
    · exact Or.inl ⟨hω.1, hω.2, hmem⟩
    · exact Or.inr ⟨hω.1, hω.2, hmem⟩
  have hsub : frontier D ⊆ Gᶜ :=
    frontier_subset_compl_of_open_partition hD hE hDE hcover
  change (H.law : Measure Environment) (frontier D) = 0
  apply measure_mono_null hsub
  have hlaw : (commonLimitCertificate H U).balancedPlaneLimit.law = H.law := rfl
  have hfin : ∀ j : OddFaceIndex, ∀ᵐ ω ∂(H.law : Measure Environment),
      FiniteComponentAt j.1 ω := by
    intro j
    simpa only [E1.BalancedPlaneLimit.model_pi, hlaw] using
      actualOddFiniteField (commonLimitCertificate H U).balancedPlaneLimit.model A hradius j
  have hgood : ∀ᵐ ω ∂(H.law : Measure Environment), GoodSeeds s ω := by
    have h := ae_goodSeeds (commonLimitCertificate H U).balancedPlaneLimit.model
      (actualOddFiniteField (commonLimitCertificate H U).balancedPlaneLimit.model A hradius) s
    simpa only [E1.BalancedPlaneLimit.model_pi, hlaw] using h
  rw [show Gᶜ = {ω | ¬(GoodSeeds s ω ∧ FiniteComponentAt i.1 ω)} by rfl]
  rw [← ae_iff]
  exact hgood.and (hfin i)

/-- Exact real-measure convergence for the original marked cylinder. -/
theorem commonLimit_tendsto_measureReal_goodSeeds_finite_original
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hradius : ActualRadiusCircuitInterface
      (commonLimitCertificate H U).balancedPlaneLimit.model A)
    (s : Finset OddFaceIndex) (i : OddFaceIndex) {C : Set Environment}
    (hCfin : C ∈ finiteHeightCylinders) :
    Tendsto (fun k => (zeroWindingProbability k : Measure Environment).real
      {ω : Environment | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω ∧ ω ∈ C}) atTop
      (𝓝 ((H.law : Measure Environment).real
        {ω : Environment | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω ∧ ω ∈ C})) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (zeroWindingProbability_tendsto H U)
    (commonLimit_frontier_goodSeeds_finite_original_null H U A hradius s i hCfin)
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (H.law : Measure Environment)
    {ω : Environment | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω ∧ ω ∈ C})).comp h
  simpa only [Measure.real_def, Function.comp_def] using hreal

/-- **Common-limit equimeasure under vanishing torus escape.**  The escape
requirement is the only added statistical hypothesis.  When it holds, every
finite odd-marked carrier and every generating finite height cylinder has
exactly equal original and native-flipped limiting mass. -/
theorem commonLimit_goodSeeds_finite_nativeFlip_measureReal_eq_of_escape
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hradius : ActualRadiusCircuitInterface
      (commonLimitCertificate H U).balancedPlaneLimit.model A)
    (s : Finset OddFaceIndex) (i : OddFaceIndex) {C : Set Environment}
    (hCfin : C ∈ finiteHeightCylinders)
    (hEscape : Tendsto (fun k => (zeroWindingProbability k : Measure Environment).real
      (nativeTorusEscapeSet (2 * (k + 1)) i.1 i.2)) atTop (𝓝 0)) :
    (H.law : Measure Environment).real {ω : Environment | GoodSeeds s ω ∧
        FiniteComponentAt i.1 ω ∧ boundedComponentFlip i.1 i.2 ω ∈ C} =
      (H.law : Measure Environment).real {ω : Environment | GoodSeeds s ω ∧
        FiniteComponentAt i.1 ω ∧ ω ∈ C} := by
  let T : Environment → Environment := boundedComponentFlip i.1 i.2
  let B : Set Environment := {ω | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω}
  let F : Set Environment := {ω | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω ∧ T ω ∈ C}
  let O : Set Environment := {ω | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω ∧ ω ∈ C}
  have hT : Function.Involutive T := boundedComponentFlip_boundedComponentFlip i.1 i.2
  have hTmeas : Measurable T := measurable_boundedComponentFlip i.1 i.2
  have hB : ∀ x, x ∈ B ↔ T x ∈ B := by
    intro x
    change (GoodSeeds s x ∧ FiniteComponentAt i.1 x) ↔
      (GoodSeeds s (T x) ∧ FiniteComponentAt i.1 (T x))
    exact (goodSeeds_finite_and_nativeFlip_iff s i x).symm
  have hBmeas : MeasurableSet B :=
    (measurableSet_goodSeeds s).inter (measurableSet_finiteComponentAt i.1)
  have hCm := (isClopen_of_mem_finiteHeightCylinders hCfin).1.measurableSet
  have hF0 := commonLimit_tendsto_goodSeeds_finite_nativeFlip_measure
    H U A hradius s i hCfin
  have hF : Tendsto (fun k => (zeroWindingProbability k : Measure Environment).real F)
      atTop (𝓝 ((H.law : Measure Environment).real F)) := by
    have hreal := (ENNReal.tendsto_toReal (measure_ne_top
      (H.law : Measure Environment) F)).comp hF0
    simpa only [Measure.real_def, Function.comp_def, F, T] using hreal
  have hO : Tendsto (fun k => (zeroWindingProbability k : Measure Environment).real O)
      atTop (𝓝 ((H.law : Measure Environment).real O)) := by
    exact commonLimit_tendsto_measureReal_goodSeeds_finite_original H U A hradius s i hCfin
  have hbound (k : ℕ) :
      |(zeroWindingProbability k : Measure Environment).real F -
        (zeroWindingProbability k : Measure Environment).real O| ≤
      (zeroWindingProbability k : Measure Environment).real
        (nativeTorusEscapeSet (2 * (k + 1)) i.1 i.2) := by
    have hFset : B ∩ T ⁻¹' C = F := by
      ext x
      simp only [B, F, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      tauto
    have hOset : B ∩ C = O := by
      ext x
      simp only [B, O, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    have hb := abs_measureReal_flip_sub_original_le_escape
      (n := 2 * (k + 1)) (T := T) hT hTmeas hB hBmeas hCm
    rw [hFset, hOset] at hb
    simpa only [nativeTorusEscapeSet, T, zeroWindingProbability,
      ProbabilityMeasure.coe_mk] using hb
  have hzero : Tendsto (fun k =>
      |(zeroWindingProbability k : Measure Environment).real F -
        (zeroWindingProbability k : Measure Environment).real O|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) hbound hEscape
  have habs : Tendsto (fun k =>
      |(zeroWindingProbability k : Measure Environment).real F -
        (zeroWindingProbability k : Measure Environment).real O|) atTop
      (𝓝 (|(H.law : Measure Environment).real F - (H.law : Measure Environment).real O|)) :=
    (hF.sub hO).abs
  have heq := tendsto_nhds_unique habs hzero
  exact sub_eq_zero.mp (abs_eq_zero.mp heq)

end

end SquareIce.TorusLimit.NativeTorusFlipDefect
