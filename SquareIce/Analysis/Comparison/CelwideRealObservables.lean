import SquareIce.Analysis.Comparison.CelwideScalarTrial

/-! # Real representatives of the massive scalar comparison fields -/

open scoped ENNReal
open MeasureTheory Filter

namespace SquareIce.Analysis.O3CelwideScalarRealInput

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2StationaryComparison
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.Analysis.O3CelwideScalarTrial SquareIce.MassiveHeat

noncomputable section

/-- An augmented complex `Lp` observable which is almost everywhere the
complexification of its real representative. The formulation with vanishing
imaginary part is closed under the elementary operations below and needs no
choice of a pointwise representative. -/
def AeReal (D : StationaryModel) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Lp ℂ p (law D)) : Prop :=
  ∀ᵐ ω ∂law D, (u ω).im = 0

/-- The zero observable is real. -/
theorem aeReal_zero (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    AeReal D (0 : Lp ℂ p (law D)) := by
  filter_upwards [Lp.coeFn_zero ℂ p (law D)] with ω hω
  rw [hω]
  simp

/-- Realness is preserved by addition. -/
theorem AeReal.add {D : StationaryModel} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u v : Lp ℂ p (law D)} (hu : AeReal D u) (hv : AeReal D v) :
    AeReal D (u + v) := by
  filter_upwards [Lp.coeFn_add u v, hu, hv] with ω hadd huω hvω
  rw [hadd]
  simp [huω, hvω]

/-- Realness is preserved by negation. -/
theorem AeReal.neg {D : StationaryModel} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Lp ℂ p (law D)} (hu : AeReal D u) : AeReal D (-u) := by
  filter_upwards [Lp.coeFn_neg u, hu] with ω hneg huω
  rw [hneg]
  simp [huω]

/-- Realness is preserved by subtraction. -/
theorem AeReal.sub {D : StationaryModel} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u v : Lp ℂ p (law D)} (hu : AeReal D u) (hv : AeReal D v) :
    AeReal D (u - v) := by
  filter_upwards [Lp.coeFn_sub u v, hu, hv] with ω hsub huω hvω
  rw [hsub]
  simp [huω, hvω]

/-- Multiplication by a real scalar embedded in `ℂ` preserves realness. -/
theorem AeReal.smul_real {D : StationaryModel} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Lp ℂ p (law D)} (hu : AeReal D u) (r : ℝ) :
    AeReal D ((r : ℂ) • u) := by
  filter_upwards [Lp.coeFn_smul (r : ℂ) u, hu] with ω hsmul huω
  rw [hsmul]
  simp [Pi.smul_apply, smul_eq_mul, Complex.mul_im, huω]

/-- The actual checkerboard-augmented translation preserves realness. -/
theorem AeReal.translate {D : StationaryModel} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Lp ℂ p (law D)} (hu : AeReal D u) (z : Lattice) :
    AeReal D (translateLp D p z u) := by
  filter_upwards [coeFn_translateLp D p z u,
    ae_comp (measurePreserving_augTranslate D z) hu] with ω htrans huω
  rw [htrans]
  exact huω

/-- Finite sums of real observables are real. -/
theorem aeReal_sum {D : StationaryModel} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} (s : Finset ι) (u : ι → Lp ℂ p (law D))
    (hu : ∀ i ∈ s, AeReal D (u i)) : AeReal D (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact aeReal_zero D p
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      apply AeReal.add
      · exact hu a (Finset.mem_insert_self a s)
      · apply ih
        intro i hi
        exact hu i (Finset.mem_insert_of_mem hi)

/-- The real massive Green convolution preserves realness. The proof uses
`Complex.ofReal_tsum`, which also handles the non-summable pointwise case by
the convention `tsum = 0`; no extra a.e. summability premise is introduced. -/
theorem AeReal.walkResolvent {D : StationaryModel} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) {u : Lp ℂ p (law D)} (hu : AeReal D u) :
    AeReal D (walkResolvent D p μ u) := by
  have htrans : ∀ z : Lattice, ∀ᵐ ω ∂law D, (u (augTranslate z ω)).im = 0 :=
    fun z => ae_comp (measurePreserving_augTranslate D z) hu
  filter_upwards [coeFn_convolutionOperator D p (summable_complexWalkKernel hμ) u,
    ae_all_iff.mpr htrans] with ω hconv hω
  rw [StreamResolvent.walkResolvent, hconv]
  have heq : (∑' z : Lattice, complexWalkKernel μ z * u (augTranslate z ω)) =
      ((∑' z : Lattice, massiveWalkKernel μ z * (u (augTranslate z ω)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro z
    apply Complex.ext
    · simp [complexWalkKernel]
    · simp [complexWalkKernel, hω z]
  rw [heq]
  simp

/-- The first massive stream forcing has real coefficients. -/
theorem AeReal.phaseForcingOne {D : StationaryModel} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Lp ℂ p (law D)} (hu : AeReal D u) :
    AeReal D (phaseForcingOne D p u) := by
  change AeReal D (translateLp D p (-step 1) u - translateLp D p (-step 0) u +
    translateLp D p (-(step 0 + step 1)) u - u)
  exact (((hu.translate (-step 1)).sub (hu.translate (-step 0))).add
    (hu.translate (-(step 0 + step 1)))).sub hu

/-- The second massive stream forcing has real coefficients. -/
theorem AeReal.phaseForcingTwo {D : StationaryModel} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Lp ℂ p (law D)} (hu : AeReal D u) :
    AeReal D (phaseForcingTwo D p u) := by
  change AeReal D (translateLp D p (-step 1) u - translateLp D p (-step 0) u -
    translateLp D p (-(step 0 + step 1)) u + u)
  exact (((hu.translate (-step 1)).sub (hu.translate (-step 0))).sub
    (hu.translate (-(step 0 + step 1)))).add hu

/-- The manuscript's primal comparison potential is a real observable for
real stream data and real vector coefficients. -/
theorem aeReal_comparisonV {D : StationaryModel} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) {ψ : Lp ℂ p (law D)} (hψ : AeReal D ψ)
    (q : Fin 2 → ℝ) :
    AeReal D (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)) := by
  unfold comparisonV
  apply AeReal.neg
  apply AeReal.walkResolvent hμ
  exact (hψ.phaseForcingOne.smul_real (q 0)).add
    (hψ.phaseForcingTwo.smul_real (q 1))

/-- The manuscript's dual comparison potential is a real observable for real
stream data and real vector coefficients. -/
theorem aeReal_comparisonW {D : StationaryModel} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) {ψ : Lp ℂ p (law D)} (hψ : AeReal D ψ)
    (v : Fin 2 → ℝ) :
    AeReal D (comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ)) := by
  unfold comparisonW
  apply AeReal.walkResolvent hμ
  apply AeReal.add
  · exact ((hψ.translate (step 0)).sub (hψ.translate (-step 0))).smul_real (v 0)
  · exact ((hψ.translate (step 1)).sub (hψ.translate (-step 1))).smul_real (v 1)

/-- A real observable has its real part as an exact complex representative;
this is an equality a.e., not a norm inequality or a discarded imaginary term. -/
theorem AeReal.coeFn_ofReal_re {D : StationaryModel} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Lp ℂ p (law D)} (hu : AeReal D u) :
    (u : Ω → ℂ) =ᵐ[law D] fun ω => ((u ω).re : ℂ) := by
  filter_upwards [hu] with ω hω
  apply Complex.ext
  · simp
  · simp [hω]

/-- At every lattice translate, `spatialReal` complexifies back to the exact
`spatialLp` resolvent observable. -/
theorem coeFn_spatialLp_ofReal_spatialReal {D : StationaryModel}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : Lp ℂ p (law D)} (hu : AeReal D u)
    (z : Lattice) :
    (spatialLp D u z : Ω → ℂ) =ᵐ[law D]
      fun ω => (spatialReal D u z ω : ℂ) := by
  have hreal : AeReal D (spatialLp D u z) := by
    rw [spatialLp_eq_translateLp]
    exact hu.translate z
  filter_upwards [hreal.coeFn_ofReal_re, (memLp_spatial D u z).coeFn_toLp] with ω h₁ h₂
  change (spatialLp D u z : Ω → ℂ) ω = spatial D u z ω at h₂
  rw [h₁, h₂]
  rfl

/-- The real primal spatial corrector is an exact representative of the
complex massive comparison potential. -/
theorem coeFn_comparisonVSpatial_ofReal {D : StationaryModel}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    {ψ : Lp ℂ p (law D)} (hψ : AeReal D ψ) (q : Fin 2 → ℝ) (z : Lattice) :
    (spatialLp D (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)) z : Ω → ℂ) =ᵐ[law D]
      fun ω => (comparisonVSpatial D p μ ψ q z ω : ℂ) := by
  exact coeFn_spatialLp_ofReal_spatialReal (aeReal_comparisonV hμ hψ q) z

/-- The real dual spatial corrector is an exact representative of the complex
massive comparison potential. -/
theorem coeFn_comparisonWSpatial_ofReal {D : StationaryModel}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    {ψ : Lp ℂ p (law D)} (hψ : AeReal D ψ) (v : Fin 2 → ℝ) (z : Lattice) :
    (spatialLp D (comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ)) z : Ω → ℂ) =ᵐ[law D]
      fun ω => (comparisonWSpatial D p μ ψ v z ω : ℂ) := by
  exact coeFn_spatialLp_ofReal_spatialReal (aeReal_comparisonW hμ hψ v) z

/-- The real massive/Dirichlet operator on the pointwise real part of an
augmented observable. All four actual augmented translations are retained. -/
def realMassiveRep (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : ℝ) (v : Lp ℂ p (law D)) (ω : Ω) : ℝ :=
  μ * (v ω).re + 4 * (v ω).re - (v (augTranslate (step 0) ω)).re -
    (v (augTranslate (-step 0) ω)).re - (v (augTranslate (step 1) ω)).re -
    (v (augTranslate (-step 1) ω)).re

/-- The real part of the literal complex massive operator is exactly the real
massive operator above. No realness of the input is needed for this algebraic
identity. -/
theorem ae_phaseMassiveOperator_re (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (μ : ℝ) (v : Lp ℂ p (law D)) :
    (fun ω => ((phaseMassiveOperator D p μ v) ω).re) =ᵐ[law D]
      realMassiveRep D p μ v := by
  filter_upwards [coeFn_translateLp D p (step 0) v,
    coeFn_translateLp D p (-step 0) v, coeFn_translateLp D p (step 1) v,
    coeFn_translateLp D p (-step 1) v,
    Lp.coeFn_add ((μ : ℂ) • v) (phaseDirichlet D p v),
    Lp.coeFn_smul (μ : ℂ) v,
    Lp.coeFn_sub (((4 : ℂ) • v - translateLp D p (step 0) v -
      translateLp D p (-step 0) v - translateLp D p (step 1) v))
      (translateLp D p (-step 1) v),
    Lp.coeFn_sub (((4 : ℂ) • v - translateLp D p (step 0) v -
      translateLp D p (-step 0) v)) (translateLp D p (step 1) v),
    Lp.coeFn_sub ((4 : ℂ) • v - translateLp D p (step 0) v)
      (translateLp D p (-step 0) v),
    Lp.coeFn_sub ((4 : ℂ) • v) (translateLp D p (step 0) v),
    Lp.coeFn_smul (4 : ℂ) v]
    with ω ht0 htn0 ht1 htn1 hadd hμ hs4 hs3 hs2 hs1 hs4v
  simp only [phaseMassiveOperator, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, realMassiveRep] at ⊢
  rw [hadd]
  simp only [Pi.add_apply, phaseDirichlet, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [hμ, hs4]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [hs3]
  simp only [Pi.sub_apply]
  rw [hs2]
  simp only [Pi.sub_apply]
  rw [hs1]
  simp only [Pi.sub_apply]
  rw [hs4v]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [ht0, htn0, ht1, htn1]
  norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re]
  ring

/-- The massive Green resolvent satisfies the literal real equation, with its
actual real representative on the right and all four translated terms. -/
theorem ae_realMassiveRep_walkResolvent (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (u : Lp ℂ p (law D)) :
    realMassiveRep D p μ (walkResolvent D p μ u) =ᵐ[law D]
      fun ω => (u ω).re := by
  have hrep := ae_phaseMassiveOperator_re D p μ (walkResolvent D p μ u)
  rw [phaseMassiveOperator_walkResolvent_apply D p hμ u] at hrep
  exact hrep.symm

/-- After complexification, the real massive equation for a real source holds
against the original complex source itself; no independent right-hand side is
inserted. -/
theorem ae_realMassiveRep_walkResolvent_ofReal (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) {u : Lp ℂ p (law D)}
    (hu : AeReal D u) :
    (fun ω => (realMassiveRep D p μ (walkResolvent D p μ u) ω : ℂ)) =ᵐ[law D]
      (u : Ω → ℂ) := by
  filter_upwards [ae_realMassiveRep_walkResolvent D p hμ u,
    hu.coeFn_ofReal_re] with ω heq huω
  rw [heq]
  exact huω.symm

end
end SquareIce.Analysis.O3CelwideScalarRealInput
