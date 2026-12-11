import SquareIce.InfiniteVolume.PhaseMassiveStreamResponse
import Mathlib.MeasureTheory.Function.Holder

/-!
# Stream estimates on the checkerboard-phase law

We define the stream term for fourth-integrable inputs by Hölder's inequality.
The two diagonal pairings bound the massive dual norm by the gradient of the
second input. Using stationarity to move the translations in the four local
terms, we obtain the bound by the height increments and the second input.
-/

open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open scoped ENNReal InnerProduct InnerProductSpace ComplexConjugate

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

noncomputable section

variable (D : StationaryModel)

local instance phaseFourExponent : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance phaseFourProduct : ENNReal.HolderTriple 4 4 2 := by
  have h : NNReal.HolderTriple 4 4 2 := by
    rw [NNReal.holderTriple_iff]
    norm_num
  exact h.coe_ennreal (by norm_num)

private def shiftFour (x : Lattice) (u : Lp ℂ 4 (law D)) : Lp ℂ 4 (law D) :=
  translateLp D 4 x u

private def productFour (u v : Lp ℂ 4 (law D)) : phaseH D :=
  (ContinuousLinearMap.mul ℂ ℂ).holder 2 u v

private theorem coeFn_productFour (u v : Lp ℂ 4 (law D)) :
    productFour D u v =ᵐ[law D] fun a => u a * v a :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder u v

private theorem norm_productFour_le (u v : Lp ℂ 4 (law D)) :
    ‖productFour D u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hc : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
    intro y
    exact (norm_mul x y).le
  calc
    _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖u‖ * ‖v‖ :=
      (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le u v
    _ ≤ 1 * ‖u‖ * ‖v‖ := by gcongr
    _ = _ := by rw [one_mul]

private theorem shift_productFour (x : Lattice) (u v : Lp ℂ 4 (law D)) :
    phaseTranslate D x (productFour D u v) = productFour D (shiftFour D x u) (shiftFour D x v) := by
  apply Lp.ext
  filter_upwards [coeFn_phaseTranslate D x (productFour D u v),
    ae_comp (measurePreserving_augTranslate D x) (coeFn_productFour D u v),
    coeFn_productFour D (shiftFour D x u) (shiftFour D x v),
    coeFn_translateLp D 4 x u, coeFn_translateLp D 4 x v] with a ha hb hc hd he
  change shiftFour D x u a = _ at hd
  change shiftFour D x v a = _ at he
  rw [ha, hb, hc, hd, he]

private theorem productFour_sub_left (u v w : Lp ℂ 4 (law D)) :
    productFour D (u - v) w = productFour D u w - productFour D v w := by
  apply Lp.ext
  filter_upwards [coeFn_productFour D (u-v) w, Lp.coeFn_sub u v,
    Lp.coeFn_sub (productFour D u w) (productFour D v w), coeFn_productFour D u w,
    coeFn_productFour D v w] with a h₁ h₂ h₃ h₄ h₅
  simp only [h₁, h₂, h₃, h₄, h₅, Pi.sub_apply, sub_mul]

private theorem productFour_sub_right (u v w : Lp ℂ 4 (law D)) :
    productFour D u (v-w) = productFour D u v - productFour D u w := by
  apply Lp.ext
  filter_upwards [coeFn_productFour D u (v-w), Lp.coeFn_sub v w,
    Lp.coeFn_sub (productFour D u v) (productFour D u w), coeFn_productFour D u v,
    coeFn_productFour D u w] with a h₁ h₂ h₃ h₄ h₅
  simp only [h₁, h₂, h₃, h₄, h₅, Pi.sub_apply, mul_sub]

private theorem shiftFour_add (x y : Lattice) (u : Lp ℂ 4 (law D)) :
    shiftFour D x (shiftFour D y u) = shiftFour D (x+y) u := by
  unfold shiftFour
  rw [← translateLp_add, add_comm y x]

@[simp] private theorem shiftFour_zero (u : Lp ℂ 4 (law D)) : shiftFour D 0 u = u :=
  translateLp_zero D 4 u

private theorem shiftFour_sub (x : Lattice) (u v : Lp ℂ 4 (law D)) :
    shiftFour D x (u-v) = shiftFour D x u - shiftFour D x v :=
  map_sub (translateLp D 4 x) u v

private theorem inner_shift_productFour (x : Lattice) (g : phaseH D) (a u : Lp ℂ 4 (law D)) :
    ⟪g, productFour D a (shiftFour D x u)⟫_ℂ =
      ⟪phaseTranslate D (-x) g, productFour D (shiftFour D (-x) a) u⟫_ℂ := by
  have h := shift_productFour D x (shiftFour D (-x) a) u
  rw [shiftFour_add, add_neg_cancel, shiftFour_zero] at h
  rw [← h, ← (phaseTranslate D x).adjoint_inner_left, adjoint_phaseTranslate]

private def diagonalPlusFour (u : Lp ℂ 4 (law D)) : Lp ℂ 4 (law D) :=
  shiftFour D (step 0 + step 1) u - u

private def diagonalMinusFour (u : Lp ℂ 4 (law D)) : Lp ℂ 4 (law D) :=
  shiftFour D (step 1) u - shiftFour D (step 0) u

/-- The stationary stream term for arbitrary fourth-integrable data. -/
def phaseStreamFour (ψ u : Lp ℂ 4 (law D)) : phaseH D :=
  ((diagonalMinus D)†) (productFour D ψ (diagonalPlusFour D u)) -
    ((diagonalPlus D)†) (productFour D ψ (diagonalMinusFour D u))

private theorem norm_phaseMassiveInverseSqrt_le_of_weak
    {m : ℝ} (hm : 0 < m) (F : phaseH D) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ g, re ⟪g, F⟫_ℂ ≤ K * ‖phaseFaceMap D g‖) :
    ‖phaseMassiveInverseSqrt D hm F‖ ≤ K := by
  let g := phaseMassiveInverse D hm F
  have hg : phaseFaceMassiveOperator D m g = F := phaseFaceMassiveOperator_inverse D hm F
  have hq : ‖phaseMassiveInverseSqrt D hm F‖^2 = re ⟪g, F⟫_ℂ := by
    rw [phaseMassiveInverseSqrt_norm_sq, inner_re_symm]
  have he : re ⟪g, F⟫_ℂ = m*‖g‖^2 + ‖phaseFaceMap D g‖^2 := by
    rw [← hg, inner_re_symm, re_inner_phaseFaceMassiveOperator]
  have hgrad : ‖phaseFaceMap D g‖ ≤ ‖phaseMassiveInverseSqrt D hm F‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hq, he]
    exact le_add_of_nonneg_left (by positivity)
  have hle : ‖phaseMassiveInverseSqrt D hm F‖^2 ≤ K * ‖phaseMassiveInverseSqrt D hm F‖ := by
    rw [hq]
    exact (hbound g).trans (mul_le_mul_of_nonneg_left hgrad hK)
  by_cases h : ‖phaseMassiveInverseSqrt D hm F‖ = 0
  · rwa [h]
  · apply le_of_mul_le_mul_right _ ((norm_nonneg _).lt_of_ne' h)
    rwa [← pow_two]

private theorem phaseFaceComponent_norm_le (g : phaseH D) (i : Fin 4) :
    ‖phaseComponent D i g‖ ≤ ‖phaseFaceMap D g‖ := by
  simpa only [phaseFaceMap_apply] using PiLp.norm_apply_le (phaseFaceMap D g) i

private theorem norm_phaseDifference_le_of_component
    (g : phaseH D) (i : Fin 4) (x : Lattice) (c : ℂ)
    (hi : phaseComponent D i g = c • phaseDifference D x g)
    (hc : ‖c‖ = SquareIce.Stream.faceScale) :
    ‖phaseDifference D x g‖ ≤ 2 * ‖phaseFaceMap D g‖ := by
  have h := phaseFaceComponent_norm_le D g i
  rw [hi, norm_smul, hc] at h
  have hn : 0 ≤ SquareIce.Stream.faceScale := by
    unfold SquareIce.Stream.faceScale
    positivity
  have hh : 1 ≤ 2 * SquareIce.Stream.faceScale := by
    apply (sq_le_sq₀ zero_le_one (by positivity)).mp
    have hsq : SquareIce.Stream.faceScale^2 = (2 : ℝ)⁻¹ := by
      simpa only [pow_two] using SquareIce.Stream.faceScale_sq
    rw [mul_pow, hsq]
    norm_num
  calc
    _ = 1 * ‖phaseDifference D x g‖ := by rw [one_mul]
    _ ≤ (2 * SquareIce.Stream.faceScale) * ‖phaseDifference D x g‖ :=
      mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    _ = 2 * (SquareIce.Stream.faceScale * ‖phaseDifference D x g‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

private theorem norm_phaseDifference_step_zero_le (g : phaseH D) :
    ‖phaseDifference D (step 0) g‖ ≤ 2 * ‖phaseFaceMap D g‖ := by
  apply norm_phaseDifference_le_of_component D g 0 _ (SquareIce.Stream.faceScale : ℂ) rfl
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  unfold SquareIce.Stream.faceScale
  positivity

private theorem norm_phaseDifference_step_one_le (g : phaseH D) :
    ‖phaseDifference D (step 1) g‖ ≤ 2 * ‖phaseFaceMap D g‖ := by
  apply norm_phaseDifference_le_of_component D g 3 _ (-(SquareIce.Stream.faceScale : ℂ)) rfl
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  unfold SquareIce.Stream.faceScale
  positivity

private theorem norm_phaseTranslate_apply (x : Lattice) (g : phaseH D) :
    ‖phaseTranslate D x g‖ = ‖g‖ := (translateLp D 2 x).norm_map g

private theorem norm_diagonalPlus_le (g : phaseH D) :
    ‖diagonalPlus D g‖ ≤ 4 * ‖phaseFaceMap D g‖ := by
  have h : diagonalPlus D g = phaseTranslate D (step 0) (phaseDifference D (step 1) g) +
      phaseDifference D (step 0) g := by
    simp only [diagonalPlus, phaseDifference, sub_apply, ContinuousLinearMap.id_apply, map_sub]
    rw [← ContinuousLinearMap.comp_apply, phaseTranslate_comp]
    abel
  rw [h]
  calc
    _ ≤ ‖phaseTranslate D (step 0) (phaseDifference D (step 1) g)‖ +
        ‖phaseDifference D (step 0) g‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_phaseTranslate_apply]
      linarith only [norm_phaseDifference_step_zero_le D g, norm_phaseDifference_step_one_le D g]

private theorem norm_diagonalMinus_le (g : phaseH D) :
    ‖diagonalMinus D g‖ ≤ 4 * ‖phaseFaceMap D g‖ := by
  have h : diagonalMinus D g = phaseDifference D (step 1) g - phaseDifference D (step 0) g := by
    simp only [diagonalMinus, phaseDifference, sub_apply, ContinuousLinearMap.id_apply]
    abel
  rw [h]
  exact (norm_sub_le _ _).trans (by
    linarith only [norm_phaseDifference_step_zero_le D g, norm_phaseDifference_step_one_le D g])

/-- Hölder's inequality in the two diagonal pairings on the checkerboard-phase law. -/
private theorem phaseStreamFour_first_diagonal
    {m : ℝ} (hm : 0 < m) (ψ u : Lp ℂ 4 (law D)) :
    ‖phaseMassiveInverseSqrt D hm (phaseStreamFour D ψ u)‖ ≤
      4 * ‖ψ‖ * (‖diagonalPlusFour D u‖ + ‖diagonalMinusFour D u‖) := by
  apply norm_phaseMassiveInverseSqrt_le_of_weak D hm _
    (K := 4*‖ψ‖*(‖diagonalPlusFour D u‖ + ‖diagonalMinusFour D u‖)) (by positivity)
  intro g
  simp only [phaseStreamFour, inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
  calc
    _ ≤ ‖⟪diagonalMinus D g, productFour D ψ (diagonalPlusFour D u)⟫_ℂ -
          ⟪diagonalPlus D g, productFour D ψ (diagonalMinusFour D u)⟫_ℂ‖ := re_le_norm _
    _ ≤ ‖⟪diagonalMinus D g, productFour D ψ (diagonalPlusFour D u)⟫_ℂ‖ +
          ‖⟪diagonalPlus D g, productFour D ψ (diagonalMinusFour D u)⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ (4*‖phaseFaceMap D g‖)*(‖ψ‖*‖diagonalPlusFour D u‖) +
          (4*‖phaseFaceMap D g‖)*(‖ψ‖*‖diagonalMinusFour D u‖) := by
      apply add_le_add
      · exact (norm_inner_le_norm _ _).trans
          (mul_le_mul (norm_diagonalMinus_le D g) (norm_productFour_le D _ _) (norm_nonneg _) (by positivity))
      · exact (norm_inner_le_norm _ _).trans
          (mul_le_mul (norm_diagonalPlus_le D g) (norm_productFour_le D _ _) (norm_nonneg _) (by positivity))
    _ = _ := by ring

private theorem phaseStreamFour_eq_shifted (ψ u : Lp ℂ 4 (law D)) :
    phaseStreamFour D ψ u =
      productFour D (shiftFour D (-step 1) ψ - ψ) (shiftFour D (step 0) u) +
      productFour D (ψ - shiftFour D (-step 0) ψ) (shiftFour D (step 1) u) +
      productFour D (shiftFour D (-(step 0 + step 1)) ψ - shiftFour D (-step 1) ψ)
        (shiftFour D (-step 1) u) +
      productFour D (shiftFour D (-step 0) ψ - shiftFour D (-(step 0 + step 1)) ψ)
        (shiftFour D (-step 0) u) := by
  have hp : diagonalPlus D = phaseTranslate D (step 0 + step 1) - phaseTranslate D 0 := by
    rw [phaseTranslate_zero_operator, diagonalPlus]
  simp only [phaseStreamFour, hp, diagonalMinus, diagonalPlusFour, diagonalMinusFour,
    adjoint_phaseTranslate, map_sub, sub_apply,
    productFour_sub_left, productFour_sub_right, shift_productFour, shiftFour_add,
    shiftFour_zero, neg_zero, zero_add]
  rw [show -step 1 + (step 0 + step 1) = step 0 by abel,
    show -step 0 + (step 0 + step 1) = step 1 by abel,
    show -(step 0 + step 1) + step 1 = -step 0 by abel,
    show -(step 0 + step 1) + step 0 = -step 1 by abel]
  abel

private theorem inner_phaseStreamFour_increments (ψ u : Lp ℂ 4 (law D)) (g : phaseH D) :
    ⟪g, phaseStreamFour D ψ u⟫_ℂ =
      ⟪phaseTranslate D (-step 0) g - phaseTranslate D (-step 1) g,
        productFour D (shiftFour D (-(step 0 + step 1)) ψ - ψ) u⟫_ℂ +
      ⟪phaseTranslate D (step 1) g - phaseTranslate D (-step 0) g,
        productFour D (shiftFour D (-step 0) ψ - ψ) u⟫_ℂ +
      ⟪phaseTranslate D (-step 1) g - phaseTranslate D (step 0) g,
        productFour D (shiftFour D (-step 1) ψ - ψ) u⟫_ℂ := by
  rw [phaseStreamFour_eq_shifted]
  simp only [inner_add_right, inner_shift_productFour, shiftFour_sub, shiftFour_add,
    neg_neg]
  simp only [show -step 0 + -step 1 = -(step 0 + step 1) by abel,
    show -step 1 + -step 0 = -(step 0 + step 1) by abel,
    show step 1 + -(step 0 + step 1) = -step 0 by abel,
    show step 0 + -(step 0 + step 1) = -step 1 by abel,
    add_neg_cancel, shiftFour_zero, productFour_sub_left, inner_sub_left, inner_sub_right]
  abel

private theorem norm_phaseTranslate_sub_le_of_diagonal (g : phaseH D) :
    ‖phaseTranslate D (-step 0) g - phaseTranslate D (-step 1) g‖ ≤ 4*‖phaseFaceMap D g‖ ∧
    ‖phaseTranslate D (step 1) g - phaseTranslate D (-step 0) g‖ ≤ 4*‖phaseFaceMap D g‖ ∧
    ‖phaseTranslate D (-step 1) g - phaseTranslate D (step 0) g‖ ≤ 4*‖phaseFaceMap D g‖ := by
  have h (x y : Lattice) : phaseTranslate D x (phaseTranslate D y g) =
      phaseTranslate D (x+y) g := by
    rw [← ContinuousLinearMap.comp_apply, phaseTranslate_comp]
  have h₁ : phaseTranslate D (-(step 0 + step 1)) (diagonalMinus D g) =
      phaseTranslate D (-step 0) g - phaseTranslate D (-step 1) g := by
    simp only [diagonalMinus, sub_apply, map_sub, h]
    rw [show -(step 0 + step 1) + step 1 = -step 0 by abel,
      show -(step 0 + step 1) + step 0 = -step 1 by abel]
  have h₂ : phaseTranslate D (-step 0) (diagonalPlus D g) =
      phaseTranslate D (step 1) g - phaseTranslate D (-step 0) g := by
    simp only [diagonalPlus, sub_apply, ContinuousLinearMap.id_apply, map_sub, h]
    rw [show -step 0 + (step 0 + step 1) = step 1 by abel]
  have h₃ : phaseTranslate D (-step 1) (diagonalPlus D g) =
      phaseTranslate D (step 0) g - phaseTranslate D (-step 1) g := by
    simp only [diagonalPlus, sub_apply, ContinuousLinearMap.id_apply, map_sub, h]
    rw [show -step 1 + (step 0 + step 1) = step 0 by abel]
  refine ⟨?_, ?_, ?_⟩
  · rw [← h₁, norm_phaseTranslate_apply]
    exact norm_diagonalMinus_le D g
  · rw [← h₂, norm_phaseTranslate_apply]
    exact norm_diagonalPlus_le D g
  · rw [norm_sub_rev, ← h₃, norm_phaseTranslate_apply]
    exact norm_diagonalPlus_le D g

private theorem norm_shiftFour_diagonal_increment_le (ψ : Lp ℂ 4 (law D)) :
    ‖shiftFour D (-(step 0 + step 1)) ψ - ψ‖ ≤
      ‖shiftFour D (-step 0) ψ - ψ‖ + ‖shiftFour D (-step 1) ψ - ψ‖ := by
  have h : shiftFour D (-(step 0 + step 1)) ψ - ψ =
      shiftFour D (-step 1) (shiftFour D (-step 0) ψ - ψ) + (shiftFour D (-step 1) ψ - ψ) := by
    rw [shiftFour_sub, shiftFour_add, show -step 1 + -step 0 = -(step 0 + step 1) by abel]
    abel
  rw [h]
  exact (norm_add_le _ _).trans_eq (congrArg (fun r => r + ‖shiftFour D (-step 1) ψ - ψ‖)
    ((translateLp D 4 (-step 1)).norm_map _))

/-- The second stream estimate on the checkerboard-phase law for fourth-integrable data. -/
theorem phaseStreamFour_second
    {m : ℝ} (hm : 0 < m) (ψ u : Lp ℂ 4 (law D)) :
    ‖phaseMassiveInverseSqrt D hm (phaseStreamFour D ψ u)‖ ≤
      8 * (‖translateLp D 4 (-step 0) ψ - ψ‖ + ‖translateLp D 4 (-step 1) ψ - ψ‖) * ‖u‖ := by
  apply norm_phaseMassiveInverseSqrt_le_of_weak D hm _
    (K := 8*(‖shiftFour D (-step 0) ψ-ψ‖ + ‖shiftFour D (-step 1) ψ-ψ‖)*‖u‖) (by positivity)
  intro g
  let g₁ := phaseTranslate D (-step 0) g - phaseTranslate D (-step 1) g
  let g₂ := phaseTranslate D (step 1) g - phaseTranslate D (-step 0) g
  let g₃ := phaseTranslate D (-step 1) g - phaseTranslate D (step 0) g
  let a₁ := shiftFour D (-(step 0 + step 1)) ψ - ψ
  let a₂ := shiftFour D (-step 0) ψ - ψ
  let a₃ := shiftFour D (-step 1) ψ - ψ
  let G := 4*‖phaseFaceMap D g‖
  have ⟨h₁, h₂, h₃⟩ := norm_phaseTranslate_sub_le_of_diagonal D g
  have hb (v : phaseH D) (a : Lp ℂ 4 (law D)) (hv : ‖v‖ ≤ G) :
      ‖⟪v, productFour D a u⟫_ℂ‖ ≤ G*(‖a‖*‖u‖) :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul hv (norm_productFour_le D _ _) (norm_nonneg _) (by dsimp only [G]; positivity))
  rw [inner_phaseStreamFour_increments]
  change re (⟪g₁, productFour D a₁ u⟫_ℂ + ⟪g₂, productFour D a₂ u⟫_ℂ +
    ⟪g₃, productFour D a₃ u⟫_ℂ) ≤ 8*(‖a₂‖+‖a₃‖)*‖u‖*‖phaseFaceMap D g‖
  calc
    _ ≤ ‖⟪g₁, productFour D a₁ u⟫_ℂ + ⟪g₂, productFour D a₂ u⟫_ℂ +
          ⟪g₃, productFour D a₃ u⟫_ℂ‖ := re_le_norm _
    _ ≤ ‖⟪g₁, productFour D a₁ u⟫_ℂ‖ + ‖⟪g₂, productFour D a₂ u⟫_ℂ‖ +
          ‖⟪g₃, productFour D a₃ u⟫_ℂ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ G*(‖a₁‖*‖u‖) + G*(‖a₂‖*‖u‖) + G*(‖a₃‖*‖u‖) :=
      add_le_add (add_le_add (hb g₁ a₁ h₁) (hb g₂ a₂ h₂)) (hb g₃ a₃ h₃)
    _ = G*(‖a₁‖+‖a₂‖+‖a₃‖)*‖u‖ := by ring
    _ ≤ G*((‖a₂‖+‖a₃‖)+‖a₂‖+‖a₃‖)*‖u‖ := by
      have ha : ‖a₁‖ ≤ ‖a₂‖ + ‖a₃‖ := norm_shiftFour_diagonal_increment_le D ψ
      gcongr
    _ = _ := by dsimp only [G]; ring

def phaseConstantFour (c : ℂ) : Lp ℂ 4 (law D) :=
  (memLp_const (μ := law D) (p := 4) c).toLp _

private theorem shiftFour_constant (x : Lattice) (c : ℂ) :
    shiftFour D x (phaseConstantFour D c) = phaseConstantFour D c := by
  apply Lp.ext
  have hc : phaseConstantFour D c =ᵐ[law D] fun _ => c := MemLp.coeFn_toLp _
  filter_upwards [coeFn_translateLp D 4 x (phaseConstantFour D c),
    ae_comp (measurePreserving_augTranslate D x) hc, hc] with a ht ha ht'
  change shiftFour D x (phaseConstantFour D c) a = _ at ht
  rw [ht, ha, ht']

private theorem phaseStreamFour_center (ψ u : Lp ℂ 4 (law D)) (c : ℂ) :
    phaseStreamFour D (ψ - phaseConstantFour D c) u = phaseStreamFour D ψ u := by
  have h (x y : Lattice) :
      shiftFour D x (ψ - phaseConstantFour D c) - shiftFour D y (ψ - phaseConstantFour D c) =
        shiftFour D x ψ - shiftFour D y ψ := by
    simp only [shiftFour_sub, shiftFour_constant]
    abel
  have h₁ := h (-step 1) 0
  have h₂ := h 0 (-step 0)
  simp only [shiftFour_zero] at h₁ h₂
  rw [phaseStreamFour_eq_shifted, phaseStreamFour_eq_shifted, h₁, h₂,
    h (-(step 0 + step 1)) (-step 1), h (-step 0) (-(step 0 + step 1))]

private theorem norm_diagonalFour_le (u : Lp ℂ 4 (law D)) :
    ‖diagonalPlusFour D u‖ + ‖diagonalMinusFour D u‖ ≤
      2 * (‖shiftFour D (step 0) u - u‖ + ‖shiftFour D (step 1) u - u‖) := by
  have hp : diagonalPlusFour D u = shiftFour D (step 0) (shiftFour D (step 1) u - u) +
      (shiftFour D (step 0) u - u) := by
    simp only [diagonalPlusFour, shiftFour_sub, shiftFour_add]
    abel
  have hm : diagonalMinusFour D u = (shiftFour D (step 1) u - u) -
      (shiftFour D (step 0) u - u) := by
    unfold diagonalMinusFour
    abel
  have h₁ : ‖diagonalPlusFour D u‖ ≤ ‖shiftFour D (step 1) u - u‖ + ‖shiftFour D (step 0) u - u‖ := by
    rw [hp]
    exact (norm_add_le _ _).trans_eq
      (congrArg (fun x => x + ‖shiftFour D (step 0) u - u‖) ((translateLp D 4 (step 0)).norm_map _))
  have h₂ : ‖diagonalMinusFour D u‖ ≤ ‖shiftFour D (step 1) u - u‖ + ‖shiftFour D (step 0) u - u‖ := by
    rw [hm]
    exact norm_sub_le _ _
  linarith only [h₁, h₂]

/-- The first stream estimate with the sum of the two nearest-neighbour differences. -/
private theorem phaseStreamFour_first
    {m : ℝ} (hm : 0 < m) (ψ u : Lp ℂ 4 (law D)) (c : ℂ) :
    ‖phaseMassiveInverseSqrt D hm (phaseStreamFour D ψ u)‖ ≤
      8 * ‖ψ - phaseConstantFour D c‖ *
        (‖shiftFour D (step 0) u-u‖ + ‖shiftFour D (step 1) u-u‖) := by
  rw [← phaseStreamFour_center D ψ u c]
  exact (phaseStreamFour_first_diagonal D hm (ψ-phaseConstantFour D c) u).trans (by
    have h := mul_le_mul_of_nonneg_left (norm_diagonalFour_le D u)
      (show 0 ≤ 4*‖ψ-phaseConstantFour D c‖ by positivity)
    convert h using 1
    ring)

def phaseFourToTwo (u : Lp ℂ 4 (law D)) : phaseH D :=
  ((Lp.memLp u).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).toLp u

private theorem coeFn_phaseFourToTwo (u : Lp ℂ 4 (law D)) :
    phaseFourToTwo D u =ᵐ[law D] u := MemLp.coeFn_toLp _

private theorem phaseFourToTwo_shift (x : Lattice) (u : Lp ℂ 4 (law D)) :
    phaseFourToTwo D (shiftFour D x u) = phaseTranslate D x (phaseFourToTwo D u) := by
  apply Lp.ext
  filter_upwards [coeFn_phaseFourToTwo D (shiftFour D x u), coeFn_translateLp D 4 x u,
    coeFn_phaseTranslate D x (phaseFourToTwo D u),
    ae_comp (measurePreserving_augTranslate D x) (coeFn_phaseFourToTwo D u)] with a h₁ h₂ h₃ h₄
  change shiftFour D x u a = _ at h₂
  rw [h₁, h₂, h₃, h₄]

private theorem phaseFourToTwo_sub (u v : Lp ℂ 4 (law D)) :
    phaseFourToTwo D (u - v) = phaseFourToTwo D u - phaseFourToTwo D v := by
  apply Lp.ext
  filter_upwards [coeFn_phaseFourToTwo D (u - v), coeFn_phaseFourToTwo D u,
    coeFn_phaseFourToTwo D v, Lp.coeFn_sub u v,
    Lp.coeFn_sub (phaseFourToTwo D u) (phaseFourToTwo D v)] with a h₁ h₂ h₃ h₄ h₅
  simp only [h₁, h₂, h₃, h₄, h₅, Pi.sub_apply]

private theorem productFour_eq_phaseMul (ψ : Lp ℂ 4 (law D)) (χ : Lp ℂ ∞ (law D))
    (hψ : ψ =ᵐ[law D] χ) (u : Lp ℂ 4 (law D)) :
    productFour D ψ u = phaseMul D χ (phaseFourToTwo D u) := by
  apply Lp.ext
  filter_upwards [hψ, coeFn_productFour D ψ u,
    coeFn_phaseMul D χ (phaseFourToTwo D u), coeFn_phaseFourToTwo D u] with a h₁ h₂ h₃ h₄
  rw [h₂, h₁, h₃, h₄]

/-- On bounded stream coefficients the fourth-integrable construction agrees with the operator on `L²`. -/
theorem phaseStreamFour_eq_bounded (ψ : Lp ℂ 4 (law D)) (χ : Lp ℂ ∞ (law D))
    (hψ : ψ =ᵐ[law D] χ) (u : Lp ℂ 4 (law D)) :
    phaseStreamFour D ψ u = phaseStreamOperator D χ (phaseFourToTwo D u) := by
  simp only [phaseStreamFour, phaseStreamOperator, sub_apply, ContinuousLinearMap.comp_apply,
    productFour_eq_phaseMul D ψ χ hψ, diagonalPlusFour, diagonalMinusFour, phaseFourToTwo_sub,
    phaseFourToTwo_shift, diagonalPlus, diagonalMinus, ContinuousLinearMap.id_apply]

/-- The four oriented edges of the face, with the same normalization as `phaseFaceMap`. -/
def phaseFaceMapFour (u : Lp ℂ 4 (law D)) : PiLp 4 (fun _ : Fin 4 => Lp ℂ 4 (law D)) :=
  WithLp.toLp 4 ![((SquareIce.Stream.faceScale : ℂ) • (shiftFour D (step 0) u-u)),
    ((SquareIce.Stream.faceScale : ℂ) • shiftFour D (step 0) (shiftFour D (step 1) u-u)),
    (-(SquareIce.Stream.faceScale : ℂ) • shiftFour D (step 1) (shiftFour D (step 0) u-u)),
    (-(SquareIce.Stream.faceScale : ℂ) • (shiftFour D (step 1) u-u))]

private theorem two_norm_faceScale_ge_one : 1 ≤ 2*‖(SquareIce.Stream.faceScale : ℂ)‖ := by
  have h : 0 ≤ SquareIce.Stream.faceScale := by unfold SquareIce.Stream.faceScale; positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]
  apply (sq_le_sq₀ zero_le_one (by positivity)).mp
  have hsq : SquareIce.Stream.faceScale^2 = (2 : ℝ)⁻¹ := by
    simpa only [pow_two] using SquareIce.Stream.faceScale_sq
  rw [mul_pow, hsq]
  norm_num

private theorem sum_nearest_forward_four_le (u : Lp ℂ 4 (law D)) :
    ‖shiftFour D (step 0) u-u‖ + ‖shiftFour D (step 1) u-u‖ ≤ 4*‖phaseFaceMapFour D u‖ := by
  have h₀ := PiLp.norm_apply_le (phaseFaceMapFour D u) (0 : Fin 4)
  have h₁ := PiLp.norm_apply_le (phaseFaceMapFour D u) (3 : Fin 4)
  change ‖(SquareIce.Stream.faceScale : ℂ) • (shiftFour D (step 0) u-u)‖ ≤ _ at h₀
  change ‖(-(SquareIce.Stream.faceScale : ℂ)) • (shiftFour D (step 1) u-u)‖ ≤ _ at h₁
  simp only [norm_smul, norm_neg] at h₀ h₁
  have h (v : Lp ℂ 4 (law D)) (hv : ‖(SquareIce.Stream.faceScale : ℂ)‖*‖v‖ ≤ ‖phaseFaceMapFour D u‖) :
      ‖v‖ ≤ 2*‖phaseFaceMapFour D u‖ := by
    have h' := mul_le_mul_of_nonneg_right two_norm_faceScale_ge_one (norm_nonneg v)
    rw [one_mul, mul_assoc] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  linarith only [h _ h₀, h _ h₁]

/-- The first centered stream bound with the four-face gradient norm. -/
theorem phaseStreamFour_first_face
    {m : ℝ} (hm : 0 < m) (ψ u : Lp ℂ 4 (law D)) (c : ℂ) :
    ‖phaseMassiveInverseSqrt D hm (phaseStreamFour D ψ u)‖ ≤
      32 * ‖ψ - phaseConstantFour D c‖ * ‖phaseFaceMapFour D u‖ := by
  refine (phaseStreamFour_first D hm ψ u c).trans ?_
  calc
    _ ≤ (8 * ‖ψ - phaseConstantFour D c‖) * (4*‖phaseFaceMapFour D u‖) :=
      mul_le_mul_of_nonneg_left (sum_nearest_forward_four_le D u) (by positivity)
    _ = _ := by ring

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
