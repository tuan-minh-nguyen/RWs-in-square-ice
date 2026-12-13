import SquareIce.TorusLimit.WiredSourceRadiusBridge
import SquareIce.Components.Bands.ComponentNormalizedSaturatedBand

/-!
# Protective-event control of one-copy normalized shell increments

The good event in this file is geometric: every actual component active at
one of two faces has the same literal component potential at both faces.  It
implies equality of the two activity fibres, not merely equality after taking
expectations.  On its complement, Cauchy--Schwarz against the failure
indicator converts a genuine fourth-moment bound into the second-moment
estimate used by the large-radius shell argument.

No agreement-circuit probability, radius tail, conditional sign law, or Gibbs
identification is asserted here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail

open SquareIce Components InfiniteVolume
open ComponentBandBridge ComponentNormalized

noncomputable section

/-- The difference of the one-copy normalized band between `x` and the
origin, with no unnormalised marked multiplicity left in either value. -/
noncomputable def normalizedIncrement {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) (ω : Environment) : ℝ :=
  AEActualBandData.normalizedValue B x ω - AEActualBandData.normalizedValue B 0 ω

lemma measurable_normalizedIncrement {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) :
    Measurable (normalizedIncrement B x) :=
  (AEActualBandData.measurable_normalizedValue B x).sub (AEActualBandData.measurable_normalizedValue B 0)

/-- The native geometric protective condition.  For every selected seed whose
actual component is active at either endpoint, its zero-on-infinite potential
takes the same value at the two endpoints. -/
def ShellConstantAt {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) (ω : Environment) : Prop :=
  ∀ i, B.IsActiveAt i x ω ∨ B.IsActiveAt i 0 ω →
    componentPotentialOrZero (normalizedHeight ω) (B.seed i) x =
      componentPotentialOrZero (normalizedHeight ω) (B.seed i) 0

/-- The protective event is measurable for a countable selected-seed family.
In particular this applies to the canonical odd-face dyadic bands. -/
theorem measurableSet_shellConstantAt {D : StationaryModel}
    {ι : Type*} [Countable ι] (B : AEActualBandData D ι) (x : Lattice) :
    MeasurableSet {ω | ShellConstantAt B x ω} := by
  unfold ShellConstantAt
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hA : MeasurableSet {ω | B.IsActiveAt i x ω} := B.measurableSet_isActiveAt i x
  have h0 : MeasurableSet {ω | B.IsActiveAt i 0 ω} := B.measurableSet_isActiveAt i 0
  have heq : MeasurableSet {ω |
      componentPotentialOrZero (normalizedHeight ω) (B.seed i) x =
        componentPotentialOrZero (normalizedHeight ω) (B.seed i) 0} :=
    measurableSet_eq_fun (measurable_componentPotentialOrZero (B.seed i) x)
      (measurable_componentPotentialOrZero (B.seed i) 0)
  have hone : {ω | B.IsActiveAt i x ω ∨ B.IsActiveAt i 0 ω →
      componentPotentialOrZero (normalizedHeight ω) (B.seed i) x =
        componentPotentialOrZero (normalizedHeight ω) (B.seed i) 0} =
      ({ω | B.IsActiveAt i x ω} ∪ {ω | B.IsActiveAt i 0 ω})ᶜ ∪
        {ω | componentPotentialOrZero (normalizedHeight ω) (B.seed i) x =
          componentPotentialOrZero (normalizedHeight ω) (B.seed i) 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_union, mem_compl_iff, not_or]
    tauto
  rw [hone]
  exact (hA.union h0).compl.union heq

/-- On the geometric protective event the activity at the two endpoints is
exactly the same, including finiteness, nonzero potential and both radius
inequalities. -/
theorem isActiveAt_iff_of_shellConstantAt {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {x : Lattice} {ω : Environment}
    (hω : ShellConstantAt B x ω) (i : ι) :
    B.IsActiveAt i x ω ↔ B.IsActiveAt i 0 ω := by
  constructor <;> intro h
  · obtain ⟨hC, hp, hl, hu⟩ := h
    have heq := hω i (Or.inl ⟨hC, hp, hl, hu⟩)
    rw [componentPotentialOrZero_of_finite hC,
      componentPotentialOrZero_of_finite hC] at heq
    rw [heq] at hp
    exact ⟨hC, hp, hl, hu⟩
  · obtain ⟨hC, hp, hl, hu⟩ := h
    have heq := hω i (Or.inr ⟨hC, hp, hl, hu⟩)
    rw [componentPotentialOrZero_of_finite hC,
      componentPotentialOrZero_of_finite hC] at heq
    rw [← heq] at hp
    exact ⟨hC, hp, hl, hu⟩

/-- The complete one-copy shell increment vanishes pointwise on the native
protective event. -/
theorem normalizedIncrement_eq_zero_of_shellConstantAt
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {x : Lattice} {ω : Environment} (hω : ShellConstantAt B x ω) :
    normalizedIncrement B x ω = 0 := by
  have hcomponents : B.components x ω = B.components 0 ω := by
    ext i
    rw [B.mem_components, B.mem_components]
    exact isActiveAt_iff_of_shellConstantAt B hω i
  unfold normalizedIncrement AEActualBandData.normalizedValue
  rw [hcomponents]
  have hsum : (∑ i ∈ B.components 0 ω,
      normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω) =
      ∑ i ∈ B.components 0 ω, normalizedSummand ⟨B.seed i, B.oddSeed i⟩ 0 ω := by
    apply Finset.sum_congr rfl
    intro i hi
    have ha : B.IsActiveAt i 0 ω := B.mem_components.mp hi
    have heq := hω i (Or.inr ha)
    unfold normalizedSummand AEActualBandData.saturatedSummand
    rw [heq]
  rw [hsum, sub_self]

/-- The actual normalized band has every finite `Lp` moment because the
existing geometric same-scale bound holds at every environment. -/
theorem memLp_normalizedValue {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) (p : ℝ≥0∞) :
    MemLp (fun ω => AEActualBandData.normalizedValue B x ω) p D.π := by
  apply MemLp.of_bound (AEActualBandData.measurable_normalizedValue B x).aestronglyMeasurable
    B.sameScaleValueBound
  exact ae_of_all _ (fun ω => AEActualBandData.norm_normalizedValue_le_sameScaleValueBound B x ω)

/-- Every one-copy normalized shell increment is in `L⁴`; no sign-independence
or finite-range premise is needed for this qualitative fact. -/
theorem memLp_normalizedIncrement_four {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) :
    MemLp (normalizedIncrement B x) 4 D.π := by
  exact (memLp_normalizedValue B x 4).sub (memLp_normalizedValue B 0 4)

/-- **Failure-indicator Hölder estimate.**  A function vanishing on `G` has
second moment bounded by the square root of its fourth moment times the square
root of the real failure mass. -/
theorem integral_sq_le_sqrt_integral_four_mul_sqrt_measureReal_compl
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Δ : Ω → ℝ} (hΔ : MemLp Δ 4 μ) {G : Set Ω} (hG : MeasurableSet G)
    (hzero : ∀ ω ∈ G, Δ ω = 0) :
    (∫ ω, Δ ω ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, Δ ω ^ 4 ∂μ) * Real.sqrt (μ.real Gᶜ) := by
  let g : Ω → ℝ := Gᶜ.indicator (fun _ => 1)
  have hg : MemLp g 2 μ :=
    MemLp.indicator (MeasurableSet.compl hG) (memLp_const 1)
  let _ : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    have h : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
      exact ENNReal.mul_inv (by norm_num) (by norm_num)
    rw [h, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
  have hΔsq : MemLp (fun ω => Δ ω ^ 2) 2 μ := by
    have h := hΔ.mul' hΔ (r := 2)
    simpa only [Pi.mul_apply, pow_two] using h
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (f := fun ω => Δ ω ^ 2) (g := g)
    (ae_of_all _ (fun ω => sq_nonneg (Δ ω)))
    (ae_of_all _ (fun ω => by
      by_cases hω : ω ∈ G <;> simp [g, hω]))
    (by simpa only [ENNReal.ofReal_ofNat] using hΔsq)
    (by simpa only [ENNReal.ofReal_ofNat] using hg)
  have hleft : (∫ ω, Δ ω ^ 2 ∂μ) = ∫ ω, Δ ω ^ 2 * g ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with ω
    by_cases hω : ω ∈ G
    · simp [g, hω, hzero ω hω]
    · simp [g, hω]
  have hg_sq : (fun ω => g ω ^ (2 : ℝ)) = g := by
    funext ω
    by_cases hω : ω ∈ G <;> simp [g, hω]
  have hg_int : (∫ ω, g ω ^ (2 : ℝ) ∂μ) = μ.real Gᶜ := by
    rw [hg_sq]
    exact integral_indicator_one (MeasurableSet.compl hG)
  have hΔ_int : (∫ ω, (Δ ω ^ 2) ^ (2 : ℝ) ∂μ) = ∫ ω, Δ ω ^ 4 ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with ω
    rw [Real.rpow_two]
    ring
  rw [← hleft, hΔ_int, hg_int] at hcs
  simpa only [Real.sqrt_eq_rpow, one_div] using hcs

/-- The second moment of the literal normalized shell increment has the
protective-failure estimate. -/
theorem integral_normalizedIncrement_sq_le
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x : Lattice) {G : Set Environment} (hG : MeasurableSet G)
    (hprotect : G ⊆ {ω | ShellConstantAt B x ω}) :
    (∫ ω, normalizedIncrement B x ω ^ 2 ∂D.π) ≤
      Real.sqrt (∫ ω, normalizedIncrement B x ω ^ 4 ∂D.π) *
        Real.sqrt (D.π.real Gᶜ) := by
  exact integral_sq_le_sqrt_integral_four_mul_sqrt_measureReal_compl
    (memLp_normalizedIncrement_four B x) hG
    (fun ω hω => normalizedIncrement_eq_zero_of_shellConstantAt B (hprotect hω))

/-- Quantitative form with a supplied fourth-moment cap and failure-mass cap. -/
theorem integral_normalizedIncrement_sq_le_of_bounds
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x : Lattice) {G : Set Environment} (hG : MeasurableSet G)
    (hprotect : G ⊆ {ω | ShellConstantAt B x ω})
    {M q : ℝ} (hM : (∫ ω, normalizedIncrement B x ω ^ 4 ∂D.π) ≤ M)
    (hq : D.π.real Gᶜ ≤ q) :
    (∫ ω, normalizedIncrement B x ω ^ 2 ∂D.π) ≤ Real.sqrt M * Real.sqrt q := by
  apply (integral_normalizedIncrement_sq_le B x hG hprotect).trans
  apply mul_le_mul (Real.sqrt_le_sqrt hM) (Real.sqrt_le_sqrt hq)
  · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _


/-- The one-copy normalisation only decreases each active marked summand, so
its absolute value has the same per-seed capped-radius dominant as the source
band. -/
theorem abs_normalizedValue_le_sourceSameScaleValueBound
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x : Lattice) (ω : Environment) :
    |AEActualBandData.normalizedValue B x ω| ≤ B.sourceSameScaleValueBound x ω := by
  classical
  rw [AEActualBandData.normalizedValue_eq_sum_seedBoxCandidates]
  unfold AEActualBandData.sourceSameScaleValueBound
  calc
    |∑ i ∈ B.seedBoxCandidates x,
        if B.IsActiveAt i x ω then
          normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω else 0| ≤
      ∑ i ∈ B.seedBoxCandidates x,
        |if B.IsActiveAt i x ω then
          normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ B.seedBoxCandidates x,
        cappedComponentRadius (B.seed i) (2 * B.scale) ω := by
      apply Finset.sum_le_sum
      intro i _hi
      by_cases hactive : B.IsActiveAt i x ω
      · simp only [hactive, if_true]
        obtain ⟨hC, _hp, _hl, hr⟩ := hactive
        have hs : |(oddSpin (normalizedHeight ω) (B.seed i) : ℝ)| = 1 := by
          rcases oddSpin_eq_or (normalizedHeight ω) (B.seed i) with hs | hs <;>
            simp [hs]
        calc
          |normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω| ≤
              |AEActualBandData.saturatedSummand
                ⟨B.seed i, B.oddSeed i⟩ x ω| :=
            AEActualBandData.abs_normalizedSummand_le_abs_saturatedSummand
              ⟨B.seed i, B.oddSeed i⟩ hC x
          _ = |(componentPotential (normalizedHeight ω) (B.seed i) hC x : ℝ)| := by
            unfold AEActualBandData.saturatedSummand
            rw [abs_mul, hs, one_mul, componentPotentialOrZero_of_finite hC]
          _ ≤ dualRadius (normalizedHeight ω) (B.seed i) hC :=
            abs_componentPotential_le_dualRadius _ _ _ _
          _ = cappedComponentRadius (B.seed i) (2 * B.scale) ω := by
            symm
            exact cappedComponentRadius_eq_dualRadius_of_le hC hr
      · simp only [hactive, if_false, abs_zero]
        exact cappedComponentRadius_nonneg _ _ _

/-- Integrability of every positive natural power of the one-copy band value. -/
theorem integrable_abs_normalizedValue_pow {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) (n : ℕ) :
    Integrable (fun ω => |AEActualBandData.normalizedValue B x ω| ^ (n + 1)) D.π := by
  apply Integrable.of_bound
    ((AEActualBandData.measurable_normalizedValue B x).abs.pow_const
      (n + 1)).aestronglyMeasurable (B.sameScaleValueBound ^ (n + 1))
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B x ω) _

/-- **Per-seed capped-radius bridge for the one-copy field.**  The finite
candidate set and Jensen exponent are retained exactly; no independence is
used. -/
theorem integral_abs_normalizedValue_pow_le_card_mul_sum
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x : Lattice) (n : ℕ) (hscale : 0 ≤ B.scale) :
    (∫ ω, |AEActualBandData.normalizedValue B x ω| ^ (n + 1) ∂D.π) ≤
      ((B.seedBoxCandidates x).card : ℝ) ^ n *
        ∑ i ∈ B.seedBoxCandidates x,
          ∫ ω, (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1) ∂D.π := by
  have hcap (i : ι) : Integrable
      (fun ω => (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1)) D.π :=
    ComponentBandBridge.AEActualBandData.integrable_cappedRadius_pow (D := D)
      (B.seed i) (B.oddSeed i) (2 * B.scale)
      (by linarith) n
  have hright : Integrable (fun ω =>
      ((B.seedBoxCandidates x).card : ℝ) ^ n *
        ∑ i ∈ B.seedBoxCandidates x,
          (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1)) D.π :=
    (integrable_finsetSum _ (fun i _hi => hcap i)).const_mul _
  calc
    (∫ ω, |AEActualBandData.normalizedValue B x ω| ^ (n + 1) ∂D.π) ≤
        ∫ ω, ((B.seedBoxCandidates x).card : ℝ) ^ n *
          ∑ i ∈ B.seedBoxCandidates x,
            (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1) ∂D.π := by
      apply integral_mono (integrable_abs_normalizedValue_pow B x n) hright
      intro ω
      exact (pow_le_pow_left₀ (abs_nonneg _)
        (abs_normalizedValue_le_sourceSameScaleValueBound B x ω) _).trans
          (B.sourceSameScaleValueBound_pow_le x ω n)
    _ = ((B.seedBoxCandidates x).card : ℝ) ^ n *
          ∑ i ∈ B.seedBoxCandidates x,
            ∫ ω, (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1) ∂D.π := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _hi => hcap i)]

/-- Uniform supplied per-candidate moments give the corresponding one-copy
band moment, with the candidate cardinality raised to the moment order. -/
theorem integral_abs_normalizedValue_pow_le_box_pow_mul
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x : Lattice) (n : ℕ) (hscale : 0 ≤ B.scale) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i ∈ B.seedBoxCandidates x,
      (∫ ω, (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1) ∂D.π) ≤ M) :
    (∫ ω, |AEActualBandData.normalizedValue B x ω| ^ (n + 1) ∂D.π) ≤
      (((2 * ⌈2 * B.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ) ^ (n + 1) * M := by
  calc
    _ ≤ ((B.seedBoxCandidates x).card : ℝ) ^ n *
        ∑ i ∈ B.seedBoxCandidates x,
          ∫ ω, (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1) ∂D.π :=
      integral_abs_normalizedValue_pow_le_card_mul_sum B x n hscale
    _ ≤ ((B.seedBoxCandidates x).card : ℝ) ^ n *
        ∑ _i ∈ B.seedBoxCandidates x, M := by
      gcongr with i hi
      exact hM i hi
    _ = ((B.seedBoxCandidates x).card : ℝ) ^ (n + 1) * M := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [pow_succ]
      ring
    _ ≤ (((2 * ⌈2 * B.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ) ^ (n + 1) * M := by
      apply mul_le_mul_of_nonneg_right _ hM0
      apply pow_le_pow_left₀ (by positivity) _ _
      exact_mod_cast B.card_seedBoxCandidates_le_box x

/-- The actual normalized shell increment inherits the two-face Jensen bound
from supplied capped-radius moments at every candidate of both faces. -/
theorem integral_abs_normalizedIncrement_pow_le_box_pow_mul
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x : Lattice) (n : ℕ) (hscale : 0 ≤ B.scale) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (y : Lattice) (i : ι), i ∈ B.seedBoxCandidates y →
      (∫ ω, (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1) ∂D.π) ≤ M) :
    (∫ ω, |normalizedIncrement B x ω| ^ (n + 1) ∂D.π) ≤
      (2 : ℝ) ^ (n + 1) *
        (((2 * ⌈2 * B.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ) ^ (n + 1) * M := by
  let N : ℝ := (((2 * ⌈2 * B.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ)
  have hleft : Integrable (fun ω => |normalizedIncrement B x ω| ^ (n + 1)) D.π := by
    apply Integrable.of_bound
      ((measurable_normalizedIncrement B x).abs.pow_const (n + 1)).aestronglyMeasurable
      ((2 * B.sameScaleValueBound) ^ (n + 1))
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ _
    calc
      |normalizedIncrement B x ω| ≤
          |AEActualBandData.normalizedValue B x ω| +
            |AEActualBandData.normalizedValue B 0 ω| := abs_sub _ _
      _ ≤ B.sameScaleValueBound + B.sameScaleValueBound := add_le_add
        (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B x ω)
        (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B 0 ω)
      _ = 2 * B.sameScaleValueBound := by ring
  have hz := integrable_abs_normalizedValue_pow B x n
  have h0 := integrable_abs_normalizedValue_pow B (0 : Lattice) n
  have hright : Integrable (fun ω =>
      (2 : ℝ) ^ n * (|AEActualBandData.normalizedValue B x ω| ^ (n + 1) +
        |AEActualBandData.normalizedValue B 0 ω| ^ (n + 1))) D.π :=
    (hz.add h0).const_mul _
  have hsingle (y : Lattice) :
      (∫ ω, |AEActualBandData.normalizedValue B y ω| ^ (n + 1) ∂D.π) ≤
        N ^ (n + 1) * M :=
    integral_abs_normalizedValue_pow_le_box_pow_mul B y n hscale hM0
      (fun i hi => hM y i hi)
  calc
    (∫ ω, |normalizedIncrement B x ω| ^ (n + 1) ∂D.π) ≤
        ∫ ω, (2 : ℝ) ^ n * (|AEActualBandData.normalizedValue B x ω| ^ (n + 1) +
          |AEActualBandData.normalizedValue B 0 ω| ^ (n + 1)) ∂D.π := by
      apply integral_mono hleft hright
      intro ω
      calc
        |normalizedIncrement B x ω| ^ (n + 1) ≤
            (|AEActualBandData.normalizedValue B x ω| +
              |AEActualBandData.normalizedValue B 0 ω|) ^ (n + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) _
        _ ≤ (2 : ℝ) ^ ((n + 1) - 1) *
            (|AEActualBandData.normalizedValue B x ω| ^ (n + 1) +
              |AEActualBandData.normalizedValue B 0 ω| ^ (n + 1)) :=
          add_pow_le (abs_nonneg _) (abs_nonneg _) _
        _ = (2 : ℝ) ^ n *
            (|AEActualBandData.normalizedValue B x ω| ^ (n + 1) +
              |AEActualBandData.normalizedValue B 0 ω| ^ (n + 1)) := by simp
    _ = (2 : ℝ) ^ n *
        ((∫ ω, |AEActualBandData.normalizedValue B x ω| ^ (n + 1) ∂D.π) +
          ∫ ω, |AEActualBandData.normalizedValue B 0 ω| ^ (n + 1) ∂D.π) := by
      rw [integral_const_mul, integral_add hz h0]
    _ ≤ (2 : ℝ) ^ n * (N ^ (n + 1) * M + N ^ (n + 1) * M) := by
      gcongr
      · exact hsingle x
      · exact hsingle 0
    _ = (2 : ℝ) ^ (n + 1) * N ^ (n + 1) * M := by
      rw [pow_succ]
      ring
    _ = (2 : ℝ) ^ (n + 1) *
        (((2 * ⌈2 * B.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ) ^ (n + 1) * M := rfl

/-- The literal changing normalized dyadic shell increment. -/
noncomputable def dyadicIncrement (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x : Lattice) (ω : Environment) : ℝ :=
  normalizedIncrement (AEActualBandData.dyadicBand D hfinite j) x ω

/-- The fourth moment of the literal changing dyadic increment, controlled by
actual capped-radius fourth moments.  The displayed factor contains the exact
candidate-box term and the two-face Jensen factor `16`. -/
theorem integral_dyadicIncrement_four_le_box_pow_mul
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (x : Lattice) (j : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (y : Lattice) (i : OddFaceIndex),
      i ∈ (AEActualBandData.dyadicBand D hfinite j).seedBoxCandidates y →
        (∫ ω, (cappedComponentRadius i.1
          (2 * (AEActualBandData.dyadicBand D hfinite j).scale) ω) ^ 4 ∂D.π) ≤ M) :
    (∫ ω, dyadicIncrement D hfinite j x ω ^ 4 ∂D.π) ≤
      (2 : ℝ) ^ 4 *
        (((2 * ⌈2 * (AEActualBandData.dyadicBand D hfinite j).scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ) ^ 4 * M := by
  let B := AEActualBandData.dyadicBand D hfinite j
  change (∫ ω, normalizedIncrement B x ω ^ 4 ∂D.π) ≤
    (2 : ℝ) ^ 4 *
      (((2 * ⌈2 * B.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ) ^ 4 * M
  have hscale : 0 ≤ B.scale := by
    change 0 ≤ dyadicScale j
    unfold dyadicScale
    positivity
  have hh := integral_abs_normalizedIncrement_pow_le_box_pow_mul B x 3 hscale hM0
    (fun y i hi => by
      have hs : B.seed i = i.1 :=
        AEActualBandData.saturated_isSeedSaturated D (dyadicScale j) hfinite i
      rw [hs]
      simpa only [show 3 + 1 = 4 by decide] using hM y i hi)
  have heq : (fun ω => |normalizedIncrement B x ω| ^ (3 + 1)) =
      (fun ω => normalizedIncrement B x ω ^ 4) := by
    funext ω
    rw [show 3 + 1 = 4 by decide, show 4 = 2 * 2 by norm_num,
      pow_mul, pow_mul, sq_abs]
  rw [heq] at hh
  exact hh

private lemma sqrt_nat_pow {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    Real.sqrt (r ^ j) = (Real.sqrt r) ^ j := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]
  congr 1
  ring

/-- **Dyadic normalized-increment tail.**  A uniform genuine fourth-moment cap
and geometric protective-failure mass give summability of all second moments.
The first finitely many shells require no separate exception. -/
theorem summable_integral_dyadicIncrement_sq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (x : Lattice) (G : ℕ → Set Environment)
    (hG : ∀ j, MeasurableSet (G j))
    (hprotect : ∀ j, G j ⊆
      {ω | ShellConstantAt (AEActualBandData.dyadicBand D hfinite j) x ω})
    {M C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hfour : ∀ j, (∫ ω, dyadicIncrement D hfinite j x ω ^ 4 ∂D.π) ≤ M)
    (hfail : ∀ j, D.π.real (G j)ᶜ ≤ C * r ^ j) :
    Summable (fun j => ∫ ω, dyadicIncrement D hfinite j x ω ^ 2 ∂D.π) := by
  have hr_sqrt : Real.sqrt r < 1 := by
    have h := Real.sqrt_lt_sqrt hr0 hr1
    simpa using h
  have hsum : Summable (fun j =>
      (Real.sqrt M * Real.sqrt C) * (Real.sqrt r) ^ j) :=
    (summable_geometric_of_lt_one (Real.sqrt_nonneg r) hr_sqrt).mul_left _
  apply Summable.of_nonneg_of_le (g := fun j =>
      ∫ ω, dyadicIncrement D hfinite j x ω ^ 2 ∂D.π)
    (fun j => integral_nonneg (fun ω => sq_nonneg _)) _ hsum
  intro j
  calc
    (∫ ω, dyadicIncrement D hfinite j x ω ^ 2 ∂D.π) ≤
        Real.sqrt M * Real.sqrt (C * r ^ j) := by
      apply integral_normalizedIncrement_sq_le_of_bounds
        (AEActualBandData.dyadicBand D hfinite j) x (hG j) (hprotect j)
      · exact hfour j
      · exact hfail j
    _ = (Real.sqrt M * Real.sqrt C) * (Real.sqrt r) ^ j := by
      rw [Real.sqrt_mul hC, sqrt_nat_pow hr0]
      ring

/-- The power-law form of the protective tail.  The rate `(1/2)^β` is less
than one precisely because `β > 0`; the second-moment series loses its square
root in the displayed majorant, as in the `qhtail` calculation. -/
theorem summable_integral_dyadicIncrement_sq_of_power_failure
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (x : Lattice) (G : ℕ → Set Environment)
    (hG : ∀ j, MeasurableSet (G j))
    (hprotect : ∀ j, G j ⊆
      {ω | ShellConstantAt (AEActualBandData.dyadicBand D hfinite j) x ω})
    {M C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (hfour : ∀ j, (∫ ω, dyadicIncrement D hfinite j x ω ^ 4 ∂D.π) ≤ M)
    (hfail : ∀ j, D.π.real (G j)ᶜ ≤ C * ((2⁻¹ : ℝ) ^ β) ^ j) :
    Summable (fun j => ∫ ω, dyadicIncrement D hfinite j x ω ^ 2 ∂D.π) := by
  have hr0 : 0 ≤ (2⁻¹ : ℝ) ^ β := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2⁻¹ : ℝ) ^ β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  exact summable_integral_dyadicIncrement_sq D hfinite x G hG hprotect
    hC hr0 hr1 hfour hfail


/-- The two-endpoint form of the one-copy normalized increment. -/
noncomputable def normalizedIncrementBetween {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x y : Lattice) (ω : Environment) : ℝ :=
  AEActualBandData.normalizedValue B x ω - AEActualBandData.normalizedValue B y ω

/-- The two-endpoint geometric protective condition: every actual component
active at either endpoint has equal literal potentials there. -/
def ShellConstantBetween {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x y : Lattice) (ω : Environment) : Prop :=
  ∀ i, B.IsActiveAt i x ω ∨ B.IsActiveAt i y ω →
    componentPotentialOrZero (normalizedHeight ω) (B.seed i) x =
      componentPotentialOrZero (normalizedHeight ω) (B.seed i) y

/-- Measurability of the two-endpoint protective event on a countable seed
family. -/
theorem measurableSet_shellConstantBetween {D : StationaryModel}
    {ι : Type*} [Countable ι] (B : AEActualBandData D ι) (x y : Lattice) :
    MeasurableSet {ω | ShellConstantBetween B x y ω} := by
  unfold ShellConstantBetween
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hA : MeasurableSet {ω | B.IsActiveAt i x ω} := B.measurableSet_isActiveAt i x
  have hy : MeasurableSet {ω | B.IsActiveAt i y ω} := B.measurableSet_isActiveAt i y
  have heq : MeasurableSet {ω |
      componentPotentialOrZero (normalizedHeight ω) (B.seed i) x =
        componentPotentialOrZero (normalizedHeight ω) (B.seed i) y} :=
    measurableSet_eq_fun (measurable_componentPotentialOrZero (B.seed i) x)
      (measurable_componentPotentialOrZero (B.seed i) y)
  have hone : {ω | B.IsActiveAt i x ω ∨ B.IsActiveAt i y ω →
      componentPotentialOrZero (normalizedHeight ω) (B.seed i) x =
        componentPotentialOrZero (normalizedHeight ω) (B.seed i) y} =
      ({ω | B.IsActiveAt i x ω} ∪ {ω | B.IsActiveAt i y ω})ᶜ ∪
        {ω | componentPotentialOrZero (normalizedHeight ω) (B.seed i) x =
          componentPotentialOrZero (normalizedHeight ω) (B.seed i) y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_union, mem_compl_iff, not_or]
    tauto
  rw [hone]
  exact (hA.union hy).compl.union heq

/-- The two activity fibres agree on a two-endpoint protective event. -/
theorem isActiveAt_iff_of_shellConstantBetween {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {x y : Lattice} {ω : Environment}
    (hω : ShellConstantBetween B x y ω) (i : ι) :
    B.IsActiveAt i x ω ↔ B.IsActiveAt i y ω := by
  constructor <;> intro h
  · obtain ⟨hC, hp, hl, hu⟩ := h
    have heq := hω i (Or.inl ⟨hC, hp, hl, hu⟩)
    rw [componentPotentialOrZero_of_finite hC,
      componentPotentialOrZero_of_finite hC] at heq
    rw [heq] at hp
    exact ⟨hC, hp, hl, hu⟩
  · obtain ⟨hC, hp, hl, hu⟩ := h
    have heq := hω i (Or.inr ⟨hC, hp, hl, hu⟩)
    rw [componentPotentialOrZero_of_finite hC,
      componentPotentialOrZero_of_finite hC] at heq
    rw [← heq] at hp
    exact ⟨hC, hp, hl, hu⟩

/-- Exact pointwise vanishing of the two-endpoint normalized shell increment. -/
theorem normalizedIncrementBetween_eq_zero_of_shellConstantBetween
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {x y : Lattice} {ω : Environment} (hω : ShellConstantBetween B x y ω) :
    normalizedIncrementBetween B x y ω = 0 := by
  have hcomponents : B.components x ω = B.components y ω := by
    ext i
    rw [B.mem_components, B.mem_components]
    exact isActiveAt_iff_of_shellConstantBetween B hω i
  unfold normalizedIncrementBetween AEActualBandData.normalizedValue
  rw [hcomponents]
  have hsum : (∑ i ∈ B.components y ω,
      normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω) =
      ∑ i ∈ B.components y ω, normalizedSummand ⟨B.seed i, B.oddSeed i⟩ y ω := by
    apply Finset.sum_congr rfl
    intro i hi
    have ha : B.IsActiveAt i y ω := B.mem_components.mp hi
    have heq := hω i (Or.inr ha)
    unfold normalizedSummand AEActualBandData.saturatedSummand
    rw [heq]
  rw [hsum, sub_self]

/-- The increment evaluated by the literal checkerboard-phase face field at
`x` and at the origin.  Both anchor shifts are retained. -/
noncomputable def normalizedPhaseIncrement {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (x : Lattice) (ω : Environment) : ℝ :=
  normalizedPhaseValue B σ x ω - normalizedPhaseValue B σ 0 ω

/-- Pullback of the two-endpoint protective event through the selected phase
anchor. -/
def PhaseShellConstantAt {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (x : Lattice) (ω : Environment) : Prop :=
  ShellConstantBetween B (x - phaseAnchor σ)
    (0 - phaseAnchor σ)
    (SquareIce.translate (phaseAnchor σ) ω)

lemma measurable_normalizedPhaseIncrement {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (x : Lattice) : Measurable (normalizedPhaseIncrement B σ x) :=
  (measurable_normalizedPhaseValue B σ x).sub (measurable_normalizedPhaseValue B σ 0)

/-- The phase increment vanishes on its anchor-pulled-back native protective
event; no phase has been discarded. -/
theorem normalizedPhaseIncrement_eq_zero_of_phaseShellConstantAt
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    {σ : InfiniteVolume.PhaseAugmented.Phase} {x : Lattice} {ω : Environment}
    (hω : PhaseShellConstantAt B σ x ω) :
    normalizedPhaseIncrement B σ x ω = 0 := by
  exact normalizedIncrementBetween_eq_zero_of_shellConstantBetween B hω

/-- Every phase value has every finite moment under the same physical law. -/
theorem memLp_normalizedPhaseValue {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (x : Lattice) (p : ℝ≥0∞) :
    MemLp (fun ω => normalizedPhaseValue B σ x ω) p D.π := by
  apply MemLp.of_bound (measurable_normalizedPhaseValue B σ x).aestronglyMeasurable
    B.sameScaleValueBound
  exact ae_of_all _ (fun ω => norm_normalizedPhaseValue_le B σ x ω)

/-- The literal checkerboard-phase increment is square- and fourth-integrable. -/
theorem memLp_normalizedPhaseIncrement_four {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (x : Lattice) : MemLp (normalizedPhaseIncrement B σ x) 4 D.π :=
  (memLp_normalizedPhaseValue B σ x 4).sub (memLp_normalizedPhaseValue B σ 0 4)

/-- Protective-failure second-moment estimate for the actual two-phase field. -/
theorem integral_normalizedPhaseIncrement_sq_le_of_bounds
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (σ : InfiniteVolume.PhaseAugmented.Phase)
    (x : Lattice) {G : Set Environment} (hG : MeasurableSet G)
    (hprotect : G ⊆ {ω | PhaseShellConstantAt B σ x ω})
    {M q : ℝ} (hM : (∫ ω, normalizedPhaseIncrement B σ x ω ^ 4 ∂D.π) ≤ M)
    (hq : D.π.real Gᶜ ≤ q) :
    (∫ ω, normalizedPhaseIncrement B σ x ω ^ 2 ∂D.π) ≤
      Real.sqrt M * Real.sqrt q := by
  have hbase := integral_sq_le_sqrt_integral_four_mul_sqrt_measureReal_compl
    (memLp_normalizedPhaseIncrement_four B σ x) hG
    (fun ω hω => normalizedPhaseIncrement_eq_zero_of_phaseShellConstantAt B (hprotect hω))
  apply hbase.trans
  exact mul_le_mul (Real.sqrt_le_sqrt hM) (Real.sqrt_le_sqrt hq)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- **Two-phase dyadic large-radius tail.**  The uniform fourth-moment and
power-law protective-failure hypotheses are evaluated on the exact phase
increments; the conclusion is summability of their second moments. -/
theorem summable_integral_dyadicPhaseIncrement_sq_of_power_failure
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (σ : InfiniteVolume.PhaseAugmented.Phase)
    (x : Lattice) (G : ℕ → Set Environment)
    (hG : ∀ j, MeasurableSet (G j))
    (hprotect : ∀ j, G j ⊆
      {ω | PhaseShellConstantAt (AEActualBandData.dyadicBand D hfinite j) σ x ω})
    {M C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (hfour : ∀ j, (∫ ω,
      normalizedPhaseIncrement (AEActualBandData.dyadicBand D hfinite j) σ x ω ^ 4 ∂D.π) ≤ M)
    (hfail : ∀ j, D.π.real (G j)ᶜ ≤ C * ((2⁻¹ : ℝ) ^ β) ^ j) :
    Summable (fun j => ∫ ω,
      normalizedPhaseIncrement (AEActualBandData.dyadicBand D hfinite j) σ x ω ^ 2 ∂D.π) := by
  let r : ℝ := (2⁻¹ : ℝ) ^ β
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hr_sqrt : Real.sqrt r < 1 := by
    have h := Real.sqrt_lt_sqrt hr0 hr1
    simpa using h
  have hsum : Summable (fun j =>
      (Real.sqrt M * Real.sqrt C) * (Real.sqrt r) ^ j) :=
    (summable_geometric_of_lt_one (Real.sqrt_nonneg r) hr_sqrt).mul_left _
  apply Summable.of_nonneg_of_le (g := fun j => ∫ ω,
      normalizedPhaseIncrement (AEActualBandData.dyadicBand D hfinite j) σ x ω ^ 2 ∂D.π)
    (fun j => integral_nonneg (fun ω => sq_nonneg _)) _ hsum
  intro j
  calc
    (∫ ω, normalizedPhaseIncrement (AEActualBandData.dyadicBand D hfinite j)
        σ x ω ^ 2 ∂D.π) ≤ Real.sqrt M * Real.sqrt (C * r ^ j) := by
      exact integral_normalizedPhaseIncrement_sq_le_of_bounds
        (AEActualBandData.dyadicBand D hfinite j) σ x (hG j) (hprotect j)
        (hfour j) (hfail j)
    _ = (Real.sqrt M * Real.sqrt C) * (Real.sqrt r) ^ j := by
      rw [Real.sqrt_mul hC, sqrt_nat_pow hr0]
      ring


/-- Joint measurability of the phase increment on the actual product carrier.
The finite phase split retains the zero and odd anchors explicitly. -/
theorem measurable_normalizedPhaseIncrement_augmented {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (x : Lattice) :
    Measurable (fun a : InfiniteVolume.PhaseAugmented.Ω =>
      normalizedPhaseIncrement B a.2 x a.1) := by
  open InfiniteVolume.PhaseAugmented in
    have hv (y : Lattice) : Measurable (fun a : Ω => normalizedPhaseValue B a.2 y a.1) := by
      let f : Ω → ℝ := fun a => if a.2 = 0 then
        AEActualBandData.normalizedValue B y a.1 else
        AEActualBandData.normalizedValue B (y - phaseOneAnchor)
          (SquareIce.translate phaseOneAnchor a.1)
      have hs : MeasurableSet {a : Ω | a.2 = 0} :=
        measurableSet_eq_fun measurable_snd measurable_const
      have h0 : Measurable (fun a : Ω => AEActualBandData.normalizedValue B y a.1) :=
        (AEActualBandData.measurable_normalizedValue B y).comp measurable_fst
      have h1 : Measurable (fun a : Ω => AEActualBandData.normalizedValue B
          (y - phaseOneAnchor) (SquareIce.translate phaseOneAnchor a.1)) :=
        (AEActualBandData.measurable_normalizedValue B (y - phaseOneAnchor)).comp
          ((SquareIce.InfiniteVolume.measurable_translate phaseOneAnchor).comp measurable_fst)
      have hf : Measurable f := Measurable.ite hs h0 h1
      have heq : (fun a : Ω => normalizedPhaseValue B a.2 y a.1) = f := by
        funext a
        rcases phase_anchor_eq_zero_or_one a.2 with h | h
        · simp [f, h, normalizedPhaseValue_zero]
        · simp [f, h, normalizedPhaseValue_one]
      rw [heq]
      exact hf
    exact (hv x).sub (hv 0)

/-- The phase increment on the fair-checkerboard product belongs to `L⁴`. -/
theorem memLp_normalizedPhaseIncrement_augmented_four {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (x : Lattice) :
    MemLp (fun a : InfiniteVolume.PhaseAugmented.Ω =>
      normalizedPhaseIncrement B a.2 x a.1) 4 (InfiniteVolume.PhaseAugmented.law D) := by
  apply MemLp.of_bound
    (measurable_normalizedPhaseIncrement_augmented B x).aestronglyMeasurable
    (2 * B.sameScaleValueBound)
  filter_upwards [] with a
  calc
    ‖normalizedPhaseIncrement B a.2 x a.1‖ ≤
        ‖normalizedPhaseValue B a.2 x a.1‖ + ‖normalizedPhaseValue B a.2 0 a.1‖ :=
      norm_sub_le _ _
    _ ≤ B.sameScaleValueBound + B.sameScaleValueBound := add_le_add
      (norm_normalizedPhaseValue_le B a.2 x a.1)
      (norm_normalizedPhaseValue_le B a.2 0 a.1)
    _ = 2 * B.sameScaleValueBound := by ring

/-- Protective-failure estimate on the actual fair-checkerboard augmented law. -/
theorem integral_augmentedPhaseIncrement_sq_le_of_bounds
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (x : Lattice) {G : Set InfiniteVolume.PhaseAugmented.Ω}
    (hG : MeasurableSet G)
    (hprotect : G ⊆ {a | PhaseShellConstantAt B a.2 x a.1})
    {M q : ℝ}
    (hM : (∫ a, normalizedPhaseIncrement B a.2 x a.1 ^ 4
      ∂InfiniteVolume.PhaseAugmented.law D) ≤ M)
    (hq : (InfiniteVolume.PhaseAugmented.law D).real Gᶜ ≤ q) :
    (∫ a, normalizedPhaseIncrement B a.2 x a.1 ^ 2
      ∂InfiniteVolume.PhaseAugmented.law D) ≤ Real.sqrt M * Real.sqrt q := by
  have hbase := integral_sq_le_sqrt_integral_four_mul_sqrt_measureReal_compl
    (memLp_normalizedPhaseIncrement_augmented_four B x) hG
    (fun a ha => normalizedPhaseIncrement_eq_zero_of_phaseShellConstantAt B (hprotect ha))
  apply hbase.trans
  exact mul_le_mul (Real.sqrt_le_sqrt hM) (Real.sqrt_le_sqrt hq)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- **Augmented-law large-radius tail.**  The exact normalized phase increment
on `Environment × Phase` has summable second moments under a uniform fourth
moment cap and geometric protective-failure mass on `law D`. -/
theorem summable_integral_augmentedDyadicPhaseIncrement_sq_of_power_failure
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (x : Lattice) (G : ℕ → Set InfiniteVolume.PhaseAugmented.Ω)
    (hG : ∀ j, MeasurableSet (G j))
    (hprotect : ∀ j, G j ⊆ {a |
      PhaseShellConstantAt (AEActualBandData.dyadicBand D hfinite j) a.2 x a.1})
    {M C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (hfour : ∀ j, (∫ a,
      normalizedPhaseIncrement (AEActualBandData.dyadicBand D hfinite j) a.2 x a.1 ^ 4
        ∂InfiniteVolume.PhaseAugmented.law D) ≤ M)
    (hfail : ∀ j, (InfiniteVolume.PhaseAugmented.law D).real (G j)ᶜ ≤
      C * ((2⁻¹ : ℝ) ^ β) ^ j) :
    Summable (fun j => ∫ a,
      normalizedPhaseIncrement (AEActualBandData.dyadicBand D hfinite j) a.2 x a.1 ^ 2
        ∂InfiniteVolume.PhaseAugmented.law D) := by
  let r : ℝ := (2⁻¹ : ℝ) ^ β
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hr_sqrt : Real.sqrt r < 1 := by
    have h := Real.sqrt_lt_sqrt hr0 hr1
    simpa using h
  have hsum : Summable (fun j =>
      (Real.sqrt M * Real.sqrt C) * (Real.sqrt r) ^ j) :=
    (summable_geometric_of_lt_one (Real.sqrt_nonneg r) hr_sqrt).mul_left _
  apply Summable.of_nonneg_of_le (g := fun j => ∫ a,
      normalizedPhaseIncrement (AEActualBandData.dyadicBand D hfinite j) a.2 x a.1 ^ 2
        ∂InfiniteVolume.PhaseAugmented.law D)
    (fun j => integral_nonneg (fun a => sq_nonneg _)) _ hsum
  intro j
  calc
    (∫ a, normalizedPhaseIncrement (AEActualBandData.dyadicBand D hfinite j)
      a.2 x a.1 ^ 2 ∂InfiniteVolume.PhaseAugmented.law D) ≤
        Real.sqrt M * Real.sqrt (C * r ^ j) := by
      exact integral_augmentedPhaseIncrement_sq_le_of_bounds
        (AEActualBandData.dyadicBand D hfinite j) x (hG j) (hprotect j)
        (hfour j) (hfail j)
    _ = (Real.sqrt M * Real.sqrt C) * (Real.sqrt r) ^ j := by
      rw [Real.sqrt_mul hC, sqrt_nat_pow hr0]
      ring

end
end SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
