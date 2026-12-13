import SquareIce.Components.Radius.ComponentNormalizedOmittedRadius
import SquareIce.TorusLimit.BalancedPlaneE1
import SquareIce.Components.Signs.CoherentComponentSigns
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import SquareIce.Components.Geometry.ExternalBoundaryNesting
import SquareIce.Components.Heights.ActualFullPlaneComponentStatistics
import SquareIce.Analysis.HeightSpectrum.CumulativeNormalizedGeneration

/-!
# Unsigned physical-component covariance on one compatible square-ice law

The conditional sign covariance of two arbitrary one-copy dyadic bands is
computed by an unsigned kernel. A summand survives precisely when its two
marks belong to the same physical complementary component; thus same-scale
covariance between different faces is retained rather than incorrectly set
to zero. Distinct dyadic scales have no such summand and the new formula
specializes to the previously proved cross-band orthogonality.

The cited E3 input is used only to transport the finite physical-component
Rademacher expectation to the original square-ice law. The final theorem
combines that identity, E4 exterior nesting and E5 source-energy moments on
one `E1.BalancedPlaneLimit`. All three remain explicit hypotheses. No
nonperiodic spectral measure, corrected-mass identification, `qadd`,
`qhtail`, `qhcomp`, Gibbs-law identification or QIP is asserted.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized
open ComponentConditionalOrthogonality
open SquareIce.TorusLimit E1
open SquareIce.Analysis.CumulativeNormalizedGeneration

noncomputable section

/-- Sign-free conditional covariance kernel. The only retained products are
those indexed by one physical component, including products between different
faces and duplicate odd-face marks of that component. -/
noncomputable def unsignedCrossKernel (t u : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x y : Lattice) : ℝ :=
  ∑ i : s, ∑ j : s,
    if componentIndex hgood i = componentIndex hgood j then
      (if RadiusActiveAt t i.1 x ω then
        unsignedNormalizedSummand i.1 x ω else 0) *
      (if RadiusActiveAt u j.1 y ω then
        unsignedNormalizedSummand j.1 y ω else 0)
    else 0

/-- Exact finite physical-component covariance, for arbitrary bands and
faces. This is the Rademacher Kronecker-delta formula before geometry
integration. -/
theorem expect_conditionalNormalizedBand_mul_eq_unsignedCrossKernel
    (t u : ℝ) (s : Finset OddFaceIndex) {ω : Environment}
    (hgood : GoodSeeds s ω) (x y : Lattice) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      conditionalNormalizedBand t s hgood x ε *
        conditionalNormalizedBand u s hgood y ε) =
      unsignedCrossKernel t u s hgood x y := by
  classical
  unfold conditionalNormalizedBand unsignedCrossKernel
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases hi : RadiusActiveAt t i.1 x ω
  · by_cases hj : RadiusActiveAt u j.1 y ω
    · simp only [hi, hj, if_true]
      calc
        (𝔼 ε : physicalComponents s hgood → Bool,
            unsignedNormalizedSummand i.1 x ω *
                ComponentSigns.spin (ε (componentIndex hgood i)) *
              (unsignedNormalizedSummand j.1 y ω *
                ComponentSigns.spin (ε (componentIndex hgood j)))) =
            unsignedNormalizedSummand i.1 x ω *
              unsignedNormalizedSummand j.1 y ω *
              (𝔼 ε : physicalComponents s hgood → Bool,
                ComponentSigns.spin (ε (componentIndex hgood i)) *
                  ComponentSigns.spin (ε (componentIndex hgood j))) := by
          rw [Finset.mul_expect]
          apply Finset.expect_congr rfl
          intro ε _hε
          ring
        _ = _ := by
          rw [ComponentSigns.expect_spin_pair]
          by_cases hij : componentIndex hgood i = componentIndex hgood j <;>
            simp [hij]
    · simp [hi, hj]
  · simp [hi]

/-- The diagonal unsigned kernel is a genuine conditional second moment and
is therefore nonnegative, including every mixed-mark contribution from one
physical component. -/
theorem unsignedCrossKernel_self_nonneg (t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x : Lattice) :
    0 ≤ unsignedCrossKernel t t s hgood x x := by
  rw [← expect_conditionalNormalizedBand_mul_eq_unsignedCrossKernel]
  apply Finset.expect_nonneg
  intro ε _hε
  exact mul_self_nonneg _

/-- Distinct dyadic scales have no same-component term in the unsigned
kernel. This is a deterministic calculation, independent of E3. -/
theorem unsignedCrossKernel_dyadic_eq_zero_of_ne {m n : ℕ} (hmn : m ≠ n)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x y : Lattice) :
    unsignedCrossKernel (dyadicScale m) (dyadicScale n) s hgood x y = 0 := by
  classical
  unfold unsignedCrossKernel
  apply Finset.sum_eq_zero
  intro i _hi
  apply Finset.sum_eq_zero
  intro j _hj
  by_cases hi : RadiusActiveAt (dyadicScale m) i.1 x ω
  · by_cases hj : RadiusActiveAt (dyadicScale n) j.1 y ω
    · have hne : componentIndex hgood i ≠ componentIndex hgood j := by
        intro hc
        exact physicalComponent_ne_of_dyadic_active hgood hmn i j x y hi hj
          (congrArg Subtype.val hc)
      simp [hne]
    · simp [hi, hj]
  · simp [hi]

/-- The native unsigned covariance kernel on a common finite cylinder for two
literal one-copy dyadic bands. Off the good cylinder its value is zero. -/
noncomputable def originalUnsignedCrossKernel (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (x y : Lattice) (ω : Environment) : ℝ :=
  let s := commonDyadicCylinder D hfinite m n x y
  if h : GoodSeeds s ω then
    unsignedCrossKernel (dyadicScale m) (dyadicScale n) s h x y
  else 0

/-- On the common good event, the native same-band unsigned kernel is
nonnegative; off that event its fallback is also nonnegative. -/
theorem ae_originalUnsignedCrossKernel_self_nonneg (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) (x : Lattice) :
    ∀ᵐ ω ∂D.π, 0 ≤ originalUnsignedCrossKernel D hfinite n n x x ω := by
  filter_upwards [ae_goodSeeds D hfinite
    (commonDyadicCylinder D hfinite n n x x)] with ω hgood
  unfold originalUnsignedCrossKernel
  dsimp only
  rw [dif_pos hgood]
  exact unsignedCrossKernel_self_nonneg (dyadicScale n) _ hgood x

/-- **E3 transport of the complete unsigned covariance formula.** Unlike the
old off-diagonal theorem, this also identifies same-scale and same-band
second moments, retaining all physical-component cross-face products. -/
theorem integral_originalCrossMoment_eq_unsignedCrossKernel
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (x y : Lattice) :
    (∫ ω, AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite m) x ω *
        AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) y ω ∂D.π) =
      ∫ ω, originalUnsignedCrossKernel D hfinite m n x y ω ∂D.π := by
  classical
  let Bm := AEActualBandData.dyadicBand D hfinite m
  let Bn := AEActualBandData.dyadicBand D hfinite n
  let s := commonDyadicCylinder D hfinite m n x y
  let K := ((s.card : ℝ) * (2 * |dyadicScale m|)) *
    ((s.card : ℝ) * (2 * |dyadicScale n|))
  let F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ := fun {ω} h =>
    fun ε => conditionalNormalizedBand (dyadicScale m) s h x ε *
      conditionalNormalizedBand (dyadicScale n) s h y ε
  have hbound : ∀ {ω : Environment} (h : GoodSeeds s ω) ε, |F h ε| ≤ K := by
    intro ω h ε
    dsimp only [F, K]
    rw [abs_mul]
    exact mul_le_mul
      (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le
        (dyadicScale m) s h x ε)
      (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le
        (dyadicScale n) s h y ε)
      (abs_nonneg _) (by positivity)
  have hleft (ω : Environment) (hgood : GoodSeeds s ω) :
      (if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0) =
        AEActualBandData.normalizedValue Bm x ω *
          AEActualBandData.normalizedValue Bn y ω := by
    rw [dif_pos hgood]
    dsimp only [F, Bm, Bn, s]
    rw [conditionalNormalizedBand_actual_eq_normalizedValue_left
      D hfinite m n x y hgood,
      conditionalNormalizedBand_actual_eq_normalizedValue_right
      D hfinite m n x y hgood]
  have hleft_ae : (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) =ᵐ[D.π]
      fun ω => AEActualBandData.normalizedValue Bm x ω *
        AEActualBandData.normalizedValue Bn y ω := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hgood
    exact hleft ω hgood
  have hprod : Integrable (fun ω => AEActualBandData.normalizedValue Bm x ω *
      AEActualBandData.normalizedValue Bn y ω) D.π := by
    apply Integrable.of_bound
      ((AEActualBandData.measurable_normalizedValue Bm x).mul
        (AEActualBandData.measurable_normalizedValue Bn y)).aestronglyMeasurable
      (Bm.sameScaleValueBound * Bn.sameScaleValueBound)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs]
    change |AEActualBandData.normalizedValue Bm x ω *
      AEActualBandData.normalizedValue Bn y ω| ≤ _
    rw [abs_mul]
    exact mul_le_mul
      (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound Bm x ω)
      (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound Bn y ω)
      (abs_nonneg _) Bm.sameScaleValueBound_nonneg
  have hint : Integrable (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) D.π := hprod.congr hleft_ae.symm
  have hfair := S.fair_sign_observable s F K hbound Set.univ
    MeasurableSet.univ (by simpa only [Measure.restrict_univ] using hint)
  rw [Measure.restrict_univ] at hfair
  have hright (ω : Environment) :
      (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F h ε) else 0) = originalUnsignedCrossKernel D hfinite m n x y ω := by
    by_cases hgood : GoodSeeds s ω
    · rw [dif_pos hgood]
      dsimp only [F]
      unfold originalUnsignedCrossKernel
      dsimp only
      rw [dif_pos hgood]
      exact expect_conditionalNormalizedBand_mul_eq_unsignedCrossKernel
        (dyadicScale m) (dyadicScale n) s hgood x y
    · rw [dif_neg hgood]
      unfold originalUnsignedCrossKernel
      dsimp only
      rw [dif_neg hgood]
  calc
    (∫ ω, AEActualBandData.normalizedValue Bm x ω *
        AEActualBandData.normalizedValue Bn y ω ∂D.π) =
        ∫ ω, (if h : GoodSeeds s ω then
          F h (actualComponentSigns h) else 0) ∂D.π :=
      (integral_congr_ae hleft_ae).symm
    _ = ∫ ω, (if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F h ε) else 0) ∂D.π := hfair
    _ = ∫ ω, originalUnsignedCrossKernel D hfinite m n x y ω ∂D.π :=
      integral_congr_ae (ae_of_all _ hright)

/-- Same-band second moment in the form consumed by an unsigned-mass or
corrected-mass comparison.  It is an exact finite-kernel identity, not yet a
spectral or original-height `qhcomp` estimate. -/
theorem integral_originalSecondMoment_eq_unsignedCrossKernel
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x : Lattice) :
    (∫ ω, (AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π) =
      ∫ ω, originalUnsignedCrossKernel D hfinite n n x x ω ∂D.π := by
  simpa only [pow_two] using
    integral_originalCrossMoment_eq_unsignedCrossKernel S hfinite n n x x

/-- Consistency with cross-band orthogonality, now obtained by evaluating the
complete unsigned kernel rather than by repeating the E3 argument. -/
theorem integral_originalCrossMoment_of_ne_of_unsignedKernel
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (x y : Lattice) :
    (∫ ω, AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite m) x ω *
        AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) y ω ∂D.π) = 0 := by
  rw [integral_originalCrossMoment_eq_unsignedCrossKernel S hfinite m n x y]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_goodSeeds D hfinite
    (commonDyadicCylinder D hfinite m n x y)] with ω hgood
  unfold originalUnsignedCrossKernel
  dsimp only
  rw [dif_pos hgood]
  exact unsignedCrossKernel_dyadic_eq_zero_of_ne hmn _ hgood x y

/-- With only one active mark at each face, the unsigned kernel is the exact
product of the two unsigned one-copy summands. -/
theorem unsignedCrossKernel_eq_single (t u : ℝ) {s : Finset OddFaceIndex}
    {ω : Environment} (hgood : GoodSeeds s ω) (x y : Lattice)
    {i : OddFaceIndex} (hi : i ∈ s)
    (hxi : RadiusActiveAt t i x ω) (hyi : RadiusActiveAt u i y ω)
    (hxunique : ∀ j ∈ s, j ≠ i → ¬ RadiusActiveAt t j x ω)
    (hyunique : ∀ j ∈ s, j ≠ i → ¬ RadiusActiveAt u j y ω) :
    unsignedCrossKernel t u s hgood x y =
      unsignedNormalizedSummand i x ω * unsignedNormalizedSummand i y ω := by
  classical
  rw [← expect_conditionalNormalizedBand_mul_eq_unsignedCrossKernel]
  calc
    (𝔼 ε : physicalComponents s hgood → Bool,
        conditionalNormalizedBand t s hgood x ε *
          conditionalNormalizedBand u s hgood y ε) =
        𝔼 _ε : physicalComponents s hgood → Bool,
          unsignedNormalizedSummand i x ω * unsignedNormalizedSummand i y ω := by
      apply Finset.expect_congr rfl
      intro ε _hε
      rw [conditionalNormalizedBand_eq_single t hgood x ε hi hxi hxunique,
        conditionalNormalizedBand_eq_single u hgood y ε hi hyi hyunique]
      have hs : ComponentSigns.spin
          (ε (componentIndex hgood ⟨i, hi⟩)) ^ 2 = 1 :=
        ComponentSigns.spin_sq _
      calc
        (unsignedNormalizedSummand i x ω *
            ComponentSigns.spin (ε (componentIndex hgood ⟨i, hi⟩))) *
          (unsignedNormalizedSummand i y ω *
            ComponentSigns.spin (ε (componentIndex hgood ⟨i, hi⟩))) =
            unsignedNormalizedSummand i x ω * unsignedNormalizedSummand i y ω *
              ComponentSigns.spin (ε (componentIndex hgood ⟨i, hi⟩)) ^ 2 := by ring
        _ = _ := by rw [hs, mul_one]
    _ = _ := Fintype.expect_const _

/-- One simultaneous compatible-model package.  The crossing law and both
actual geometric interfaces are arguments on the same E1 model; E3 and E4 are
not discharged.  Its conclusions are the complete unsigned covariance
identity, one common AE event for cumulative original-height generation and
E4 nesting/alternation, and a uniform E5 first source-energy moment. -/
theorem balancedPlane_simultaneous_unsignedCovariance
    (P : BalancedPlaneLimit)
    (A : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model A)
    (hcross : ActualSameScaleCrossingInterface P.model A)
    (S : E3PhysicalComponentSignInput P.model) {scale : ℝ}
    (X : AEActualBandData.ActualExternalBoundaries
      (B := actualSaturatedBandData P.model A hradius scale))
    (hX : AEActualBandData.DKKLMFullPlaneInterface X)
    (m n : ℕ) (x y : Lattice) :
    ((∫ ω, AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand P.model
            (actualOddFiniteField P.model A hradius) m) x ω *
        AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand P.model
            (actualOddFiniteField P.model A hradius) n) y ω ∂P.model.π) =
      ∫ ω, originalUnsignedCrossKernel P.model
        (actualOddFiniteField P.model A hradius) m n x y ω ∂P.model.π) ∧
    (∀ᵐ ω ∂P.model.π,
      (∀ {u v : Lattice} (p : ComponentFacePath u v),
        Tendsto (fun N => cumulativeNormalizedPathSum N ω p) atTop
          (𝓝 (((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ)))) ∧
      ∃ hf : (actualSaturatedBandData P.model A hradius scale).AllFiniteAt ω,
        ∃ N : Components.DKKLMInput (X.geometry hf),
          Components.PlanarSupportInput (X.geometry hf) ∧
            ∀ z : Lattice, X.SameScaleAlternationAt hf N z) ∧
    (∃ Cp : ℝ, 0 < Cp ∧ ∀ (z : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) z j ∂P.model.π) ≤ Cp) := by
  refine ⟨integral_originalCrossMoment_eq_unsignedCrossKernel S
    (actualOddFiniteField P.model A hradius) m n x y, ?_, ?_⟩
  · filter_upwards [ae_tendsto_cumulativeNormalizedPathSum_height P.model
      (actualOddFiniteField P.model A hradius),
      AEActualBandData.ae_sameScale_boundarySign_succ X hX] with ω hgen hnest
    obtain ⟨hf, N, hN⟩ := hnest
    exact ⟨hgen, hf, N, X.geometry_planarSupport hf, hN⟩
  · obtain ⟨Cp, hCp, hbound⟩ :=
      exists_uniform_sourceDyadicEnergy_momentBound P.model A hcross 1
    exact ⟨Cp, hCp, fun z j => by simpa only [pow_one] using hbound z j⟩

end

end SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance
