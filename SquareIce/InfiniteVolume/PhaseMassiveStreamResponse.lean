import SquareIce.InfiniteVolume.PhaseFaceGradient
import SquareIce.Analysis.MassiveResponse.MassiveResponseComparison
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Massive stream response on the checkerboard-phase space

We use the stationary action and the face gradient of Sections 3–4 of the
manuscript. The stream term is the difference of the two diagonal pairings.
-/

open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Filter
open scoped ENNReal InnerProduct ComplexConjugate Topology

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.Analysis

noncomputable section

variable (D : StationaryModel)

private theorem phaseMul_adjoint (ψ : Lp ℂ ∞ (law D))
    (hψ : ∀ᵐ a ∂law D, starRingEnd ℂ (ψ a) = ψ a) :
    (phaseMul D ψ)† = phaseMul D ψ := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [(phaseMul D ψ).adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_phaseMul D ψ u, coeFn_phaseMul D ψ v, hψ] with a hu hv ha
  simp only [RCLike.inner_apply, hu, hv, map_mul, ha]
  ring

/-- The stream operator formed with the diagonal differences on the augmented law. -/
def phaseStreamOperator (ψ : Lp ℂ ∞ (law D)) : phaseH D →L[ℂ] phaseH D :=
  (diagonalMinus D)†.comp ((phaseMul D ψ).comp (diagonalPlus D)) -
    (diagonalPlus D)†.comp ((phaseMul D ψ).comp (diagonalMinus D))

theorem inner_phaseStreamOperator (ψ : Lp ℂ ∞ (law D)) (g u : phaseH D) :
    ⟪g, phaseStreamOperator D ψ u⟫_ℂ =
      ⟪diagonalMinus D g, phaseMul D ψ (diagonalPlus D u)⟫_ℂ -
        ⟪diagonalPlus D g, phaseMul D ψ (diagonalMinus D u)⟫_ℂ := by
  simp only [phaseStreamOperator, sub_apply, inner_sub_right, ContinuousLinearMap.comp_apply,
    (diagonalMinus D).adjoint_inner_right, (diagonalPlus D).adjoint_inner_right]

theorem phaseStreamOperator_skewAdjoint (ψ : Lp ℂ ∞ (law D))
    (hψ : ∀ᵐ a ∂law D, starRingEnd ℂ (ψ a) = ψ a) :
    (phaseStreamOperator D ψ)† = -phaseStreamOperator D ψ := by
  simp only [phaseStreamOperator, map_sub, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, phaseMul_adjoint D ψ hψ,
    ContinuousLinearMap.comp_assoc]
  abel

private theorem phaseTranslate_comp_mul_comp_translate (ψ : Lp ℂ ∞ (law D)) (x y : Lattice) :
    (phaseTranslate D x).comp ((phaseMul D ψ).comp (phaseTranslate D y)) =
      (phaseMul D (translateLp D ∞ x ψ)).comp (phaseTranslate D (x + y)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  simp only [ContinuousLinearMap.comp_apply]
  have hx := measurePreserving_augTranslate D x
  filter_upwards [coeFn_phaseTranslate D x (phaseMul D ψ (phaseTranslate D y u)),
    ae_comp hx (coeFn_phaseMul D ψ (phaseTranslate D y u)),
    ae_comp hx (coeFn_phaseTranslate D y u),
    coeFn_phaseMul D (translateLp D ∞ x ψ) (phaseTranslate D (x + y) u),
    coeFn_translateLp D ∞ x ψ, coeFn_phaseTranslate D (x + y) u] with a h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆, ← augTranslate_add, add_comm y x]

private theorem phaseMul_sub (ψ χ : Lp ℂ ∞ (law D)) :
    phaseMul D (ψ - χ) = phaseMul D ψ - phaseMul D χ := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  rw [sub_apply]
  filter_upwards [coeFn_phaseMul D (ψ - χ) u, Lp.coeFn_sub ψ χ,
    Lp.coeFn_sub (phaseMul D ψ u) (phaseMul D χ u), coeFn_phaseMul D ψ u,
    coeFn_phaseMul D χ u] with a h₁ h₂ h₃ h₄ h₅
  simp only [Pi.sub_apply, h₁, h₂, h₃, h₄, h₅, sub_mul]

/-- Differences of the stationary height at two faces. -/
def phaseStreamIncrement (ψ : Lp ℂ ∞ (law D)) (x y : Lattice) : Lp ℂ ∞ (law D) :=
  translateLp D ∞ x ψ - translateLp D ∞ y ψ

/-- The stream operator uses only four nearest-neighbour height increments. -/
theorem phaseStreamOperator_eq_increments (ψ : Lp ℂ ∞ (law D)) :
    phaseStreamOperator D ψ =
      (phaseMul D (phaseStreamIncrement D ψ (-step 1) 0)).comp (phaseTranslate D (step 0)) +
      (phaseMul D (phaseStreamIncrement D ψ 0 (-step 0))).comp (phaseTranslate D (step 1)) +
      (phaseMul D (phaseStreamIncrement D ψ (-(step 0 + step 1)) (-step 1))).comp
        (phaseTranslate D (-step 1)) +
      (phaseMul D (phaseStreamIncrement D ψ (-step 0) (-(step 0 + step 1)))).comp
        (phaseTranslate D (-step 0)) := by
  have hp : diagonalPlus D = phaseTranslate D (step 0 + step 1) - phaseTranslate D 0 := by
    rw [phaseTranslate_zero_operator, diagonalPlus]
  simp only [phaseStreamOperator, hp, diagonalMinus, phaseStreamIncrement, phaseMul_sub,
    map_sub, adjoint_phaseTranslate, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    phaseTranslate_comp_mul_comp_translate, neg_zero, add_zero, zero_add, translateLp_zero]
  rw [show -step 1 + (step 0 + step 1) = step 0 by abel,
    show -step 0 + (step 0 + step 1) = step 1 by abel,
    show -(step 0 + step 1) + step 1 = -step 0 by abel,
    show -(step 0 + step 1) + step 0 = -step 1 by abel]
  abel

/-- The datum forcing associated with a stationary real stream. -/
def phaseStreamForcing (ψ : phaseH D) (ξ : Axis → ℝ) : phaseH D :=
  ((ξ 0 + ξ 1 : ℝ) : ℂ) • ((diagonalMinus D)†) ψ +
    ((ξ 0 - ξ 1 : ℝ) : ℂ) • ((diagonalPlus D)†) ψ

private def streamPair (B : phaseH D →L[ℂ] phaseH D) (hB : B† = -B) :
    DissipativeSkewPair (phaseH D) where
  S := -((phaseFaceMap D)†.comp (phaseFaceMap D))
  A := -B
  selfAdjoint_S := by
    change (-((phaseFaceMap D)†.comp (phaseFaceMap D)))† = _
    simp [ContinuousLinearMap.adjoint_comp]
  nonpositive_S u := by
    rw [neg_apply, inner_neg_left, map_neg, ContinuousLinearMap.comp_apply,
      (phaseFaceMap D).adjoint_inner_left, inner_self_eq_norm_sq]
    exact neg_nonpos.mpr (sq_nonneg _)
  skewAdjoint_A := by simp [hB]

private theorem streamPair_H (B : phaseH D →L[ℂ] phaseH D) (hB : B† = -B) (m : ℝ) :
    (streamPair D B hB).H m = phaseFaceMassiveOperator D m := by
  simp [streamPair, DissipativeSkewPair.H, phaseFaceMassiveOperator]

private theorem streamPair_minus (B : phaseH D →L[ℂ] phaseH D) (hB : B† = -B) (m : ℝ) :
    (streamPair D B hB).minus m = phaseFaceMassiveOperator D m + B := by
  rw [DissipativeSkewPair.minus, streamPair_H]
  change phaseFaceMassiveOperator D m - -B = _
  exact sub_neg_eq_add _ _

/-- The solution of `(mI + D*D + B)u = -F` on the augmented law. -/
def phaseMassiveStreamCorrector (B : phaseH D →L[ℂ] phaseH D) (hB : B† = -B)
    {m : ℝ} (hm : 0 < m) (F : phaseH D) : phaseH D :=
  -((streamPair D B hB).minusEquiv hm).symm F

theorem phaseMassiveStreamCorrector_equation (B : phaseH D →L[ℂ] phaseH D) (hB : B† = -B)
    {m : ℝ} (hm : 0 < m) (F : phaseH D) :
    (phaseFaceMassiveOperator D m + B) (phaseMassiveStreamCorrector D B hB hm F) = -F := by
  rw [← streamPair_minus D B hB]
  change (streamPair D B hB).minusEquiv hm
    (-(((streamPair D B hB).minusEquiv hm).symm F)) = -F
  rw [map_neg, ContinuousLinearEquiv.apply_symm_apply]

theorem phaseMassiveStreamCorrector_spec (B : phaseH D →L[ℂ] phaseH D) (hB : B† = -B)
    {m : ℝ} (hm : 0 < m) (F : phaseH D) :
    ∃! u : phaseH D, (phaseFaceMassiveOperator D m + B) u = -F := by
  let e := (streamPair D B hB).minusEquiv hm
  have he : ∀ u, e u = (phaseFaceMassiveOperator D m + B) u := by
    intro u
    change (streamPair D B hB).minus m u = _
    rw [streamPair_minus]
  refine ⟨phaseMassiveStreamCorrector D B hB hm F,
    phaseMassiveStreamCorrector_equation D B hB hm F, fun u hu => e.injective ?_⟩
  rw [he, he, hu, phaseMassiveStreamCorrector_equation]

/-- The symmetric massive inverse on the augmented law. -/
def phaseMassiveInverse {m : ℝ} (hm : 0 < m) : phaseH D →L[ℂ] phaseH D :=
  ((streamPair D 0 (by simp)).hEquiv hm).symm.toContinuousLinearMap

theorem phaseFaceMassiveOperator_inverse {m : ℝ} (hm : 0 < m) (f : phaseH D) :
    phaseFaceMassiveOperator D m (phaseMassiveInverse D hm f) = f := by
  rw [← streamPair_H D 0 (by simp)]
  exact ((streamPair D 0 (by simp)).hEquiv hm).apply_symm_apply f

section InverseSquareRoot

open scoped ComplexOrder

local instance : NonUnitalContinuousFunctionalCalculus ℝ
    (phaseH D →L[ℂ] phaseH D) IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus

private theorem phaseMassiveInverse_nonneg {m : ℝ} (hm : 0 < m) :
    0 ≤ phaseMassiveInverse D hm := by
  let P := streamPair D 0 (by simp)
  have hpos : (P.H m).IsPositive := by
    rw [ContinuousLinearMap.isPositive_def']
    exact ⟨P.H_selfAdjoint m, P.hEnergy_nonneg hm.le⟩
  have hlin : ((P.hEquiv hm).toLinearEquiv : phaseH D →ₗ[ℂ] phaseH D).IsPositive := hpos
  exact (ContinuousLinearMap.nonneg_iff_isPositive _).2 hlin.toLinearMap_symm

/-- The positive square root of the symmetric massive inverse. -/
def phaseMassiveInverseSqrt {m : ℝ} (hm : 0 < m) : phaseH D →L[ℂ] phaseH D :=
  CFC.sqrt (phaseMassiveInverse D hm)

theorem phaseMassiveInverseSqrt_norm_sq {m : ℝ} (hm : 0 < m) (F : phaseH D) :
    ‖phaseMassiveInverseSqrt D hm F‖ ^ 2 = re ⟪F, phaseMassiveInverse D hm F⟫_ℂ := by
  let A := phaseMassiveInverseSqrt D hm
  have hself : A† = A := (CFC.sqrt_nonneg (phaseMassiveInverse D hm)).isSelfAdjoint.star_eq
  have hsq : A.comp A = phaseMassiveInverse D hm :=
    CFC.sqrt_mul_sqrt_self _ (phaseMassiveInverse_nonneg D hm)
  rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right, hself, hsq]

end InverseSquareRoot

private theorem streamPair_hInverse_apply (B : phaseH D →L[ℂ] phaseH D) (hB : B† = -B)
    {m : ℝ} (hm : 0 < m) (f : phaseH D) :
    ((streamPair D B hB).hEquiv hm).symm f = phaseMassiveInverse D hm f := by
  apply ((streamPair D B hB).hEquiv hm).injective
  change (streamPair D B hB).H m (((streamPair D B hB).hEquiv hm).symm f) =
    (streamPair D B hB).H m (phaseMassiveInverse D hm f)
  rw [streamPair_H, phaseFaceMassiveOperator_inverse, ← streamPair_H D B hB]
  exact ((streamPair D B hB).hEquiv hm).apply_symm_apply f

/-- The energy of the massive stream corrector. -/
def phaseMassiveStreamResponse (B : phaseH D →L[ℂ] phaseH D) (hB : B† = -B)
    {m : ℝ} (hm : 0 < m) (F : phaseH D) : ℝ :=
  let u := phaseMassiveStreamCorrector D B hB hm F
  m * ‖u‖ ^ 2 + ‖phaseFaceMap D u‖ ^ 2

theorem re_inner_phaseFaceMassiveOperator (m : ℝ) (u : phaseH D) :
    re ⟪phaseFaceMassiveOperator D m u, u⟫_ℂ =
      m * ‖u‖ ^ 2 + ‖phaseFaceMap D u‖ ^ 2 := by
  rw [← streamPair_H D 0 (by simp), DissipativeSkewPair.re_inner_H_apply]
  change m * ‖u‖ ^ 2 - re ⟪(-((phaseFaceMap D)†.comp (phaseFaceMap D))) u, u⟫_ℂ = _
  rw [neg_apply, inner_neg_left, map_neg, ContinuousLinearMap.comp_apply,
    (phaseFaceMap D).adjoint_inner_left, inner_self_eq_norm_sq, sub_neg_eq_add]

private theorem phaseMassiveStreamResponse_eq_resolvent
    (B : phaseH D →L[ℂ] phaseH D) (hB : B† = -B)
    {m : ℝ} (hm : 0 < m) (F : phaseH D) :
    phaseMassiveStreamResponse D B hB hm F = (streamPair D B hB).resolventQuadratic hm F := by
  rw [DissipativeSkewPair.resolventQuadratic_eq_hEnergy]
  unfold phaseMassiveStreamResponse phaseMassiveStreamCorrector DissipativeSkewPair.hEnergy
  rw [streamPair_H, re_inner_phaseFaceMassiveOperator]
  simp

/-- The response bound and the attained variational formula in Proposition 4.2. -/
theorem phaseMassiveStreamResponse_bounds_variational
    (B : phaseH D →L[ℂ] phaseH D) (hB : B† = -B)
    {m : ℝ} (hm : 0 < m) (F : phaseH D) :
    let Δ := phaseMassiveStreamResponse D B hB hm F
    0 ≤ Δ ∧ Δ ≤ ‖phaseMassiveInverseSqrt D hm F‖ ^ 2 ∧
    IsGreatest (Set.range fun f : phaseH D =>
      2 * re ⟪F, f⟫_ℂ - re ⟪f, phaseFaceMassiveOperator D m f⟫_ℂ -
        re ⟪B f, phaseMassiveInverse D hm (B f)⟫_ℂ) Δ := by
  dsimp only
  let P := streamPair D B hB
  have hobj (f : phaseH D) : P.schurObjective hm F f =
      2 * re ⟪F, f⟫_ℂ - re ⟪f, phaseFaceMassiveOperator D m f⟫_ℂ -
        re ⟪B f, phaseMassiveInverse D hm (B f)⟫_ℂ := by
    unfold DissipativeSkewPair.schurObjective DissipativeSkewPair.schurEnergy
      DissipativeSkewPair.hEnergy DissipativeSkewPair.hMinusEnergy
    dsimp only [P]
    rw [streamPair_H, streamPair_hInverse_apply, show (streamPair D B hB).A f = -B f by rfl]
    simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg]
    rw [inner_re_symm f (phaseFaceMassiveOperator D m f)]
    ring
  rw [phaseMassiveStreamResponse_eq_resolvent]
  have hv := P.resolventQuadratic_isGreatest hm F
  refine ⟨P.resolventQuadratic_nonneg hm F, ?_, ?_⟩
  · rw [phaseMassiveInverseSqrt_norm_sq]
    have h := P.resolventQuadratic_le_hMinusEnergy hm F
    unfold DissipativeSkewPair.hMinusEnergy at h
    dsimp only [P] at h
    rwa [streamPair_hInverse_apply] at h
  · rw [funext hobj] at hv
    exact hv

/-- The fixed-mass corrector error is controlled by the forcing difference
and by the operator difference acting on the limiting corrector. -/
theorem phaseMassiveStreamCorrector_sub_energy_le
    (B B' : phaseH D →L[ℂ] phaseH D) (hB : B† = -B) (hB' : B'† = -B')
    {m : ℝ} (hm : 0 < m) (F F' : phaseH D) :
    let u := phaseMassiveStreamCorrector D B hB hm F
    let w := phaseMassiveStreamCorrector D B' hB' hm F' - u
    m * ‖w‖ ^ 2 + ‖phaseFaceMap D w‖ ^ 2 ≤ m⁻¹ * ‖F - F' + (B - B') u‖ ^ 2 := by
  dsimp only
  let P := streamPair D B' hB'
  let u := phaseMassiveStreamCorrector D B hB hm F
  let u' := phaseMassiveStreamCorrector D B' hB' hm F'
  let w := u' - u
  let r := F - F' + (B - B') u
  have he : P.minus m w = r := by
    rw [streamPair_minus]
    have hu := phaseMassiveStreamCorrector_equation D B hB hm F
    have hu' := phaseMassiveStreamCorrector_equation D B' hB' hm F'
    change (phaseFaceMassiveOperator D m + B) u = -F at hu
    change (phaseFaceMassiveOperator D m + B') u' = -F' at hu'
    simp only [add_apply] at hu hu'
    simp only [w, r, map_sub, add_apply, sub_apply]
    have hu₀ := congrArg Neg.neg hu
    have hu₀' := congrArg Neg.neg hu'
    simp only [neg_neg] at hu₀ hu₀'
    rw [← hu₀, ← hu₀']
    abel
  have henergy : m * ‖w‖ ^ 2 + ‖phaseFaceMap D w‖ ^ 2 = re ⟪r, w⟫_ℂ := by
    have hs : re ⟪P.minus m w, w⟫_ℂ = re ⟪P.H m w, w⟫_ℂ := by
      change re ⟪P.H m w - P.A w, w⟫_ℂ = _
      simp only [inner_sub_left, map_sub, P.re_inner_A_self, sub_zero]
    rw [← he, hs]
    change _ = re ⟪(streamPair D B' hB').H m w, w⟫_ℂ
    rw [streamPair_H, re_inner_phaseFaceMassiveOperator]
  have hinner : re ⟪r, w⟫_ℂ ≤ ‖r‖ * ‖w‖ := re_inner_le_norm _ _
  have hnorm : ‖w‖ ≤ m⁻¹ * ‖r‖ := by
    by_cases hw : ‖w‖ = 0
    · rw [hw]
      positivity
    have hwpos := (norm_nonneg w).lt_of_ne' hw
    have hle : (m * ‖w‖) * ‖w‖ ≤ ‖r‖ * ‖w‖ := by
      nlinarith only [henergy, hinner, sq_nonneg ‖phaseFaceMap D w‖]
    rw [← div_eq_inv_mul, le_div_iff₀ hm, mul_comm]
    exact le_of_mul_le_mul_right hle hwpos
  change m * ‖w‖ ^ 2 + ‖phaseFaceMap D w‖ ^ 2 ≤ m⁻¹ * ‖r‖ ^ 2
  calc
    _ = re ⟪r, w⟫_ℂ := henergy
    _ ≤ ‖r‖ * ‖w‖ := hinner
    _ ≤ ‖r‖ * (m⁻¹ * ‖r‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg r)
    _ = _ := by ring

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
