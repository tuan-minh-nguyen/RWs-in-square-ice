import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowModelZeroThirdAngular

/-!
# Third-order symbol control on the full fundamental cell

The tight-core cubic estimates are extended to the literal zero low-frequency
model on `|x|, |y| ≤ 1/2`. Exact product formulas are used on the cutoff
transition, and every derivative vanishes locally beyond the cutoff support.
The constants below depend on the fixed cutoff and on `2 * π`, but not on `μ`.
No spatial kernel or weak-endpoint assertion is made.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- A fixed mass-independent bound for the cutoff through order three. -/
lemma exists_b1A2LowCutoff_third_addendum :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ x y, ‖partialX (partialX (partialX b1A2LowCutoff)) x y‖ ≤ K) ∧
      (∀ x y, ‖partialY (partialY (partialY b1A2LowCutoff)) x y‖ ≤ K) ∧
      (∀ x y, ‖partialY (partialX (partialX b1A2LowCutoff)) x y‖ ≤ K) ∧
      (∀ x y, ‖partialX (partialY (partialY b1A2LowCutoff)) x y‖ ≤ K) := by
  let A := b1A2LowCutoff
  have hc := contDiff_b1A2LowCutoff
  have hx := contDiff_partialX hc
  have hxx := contDiff_partialX hx
  have hy := contDiff_partialY hc
  have hyy := contDiff_partialY hy
  have hpx : ∀ y, Function.Periodic (fun x => A x y) 1 := periodic_x_b1A2LowCutoff
  have hpy : ∀ x, Function.Periodic (A x) 1 := periodic_y_b1A2LowCutoff
  have hpx1 := periodicX_partialX (hc.differentiable (by simp)) hpx
  have hpx2 := periodicX_partialX (hx.differentiable (by simp)) hpx1
  have hpy1 := periodicY_partialY (hc.differentiable (by simp)) hpy
  have hpy2 := periodicY_partialY (hy.differentiable (by simp)) hpy1
  have hpyx1 := periodicY_partialX (hc.differentiable (by simp)) hpy
  have hpyx2 := periodicY_partialX (hx.differentiable (by simp)) hpyx1
  have hpxy1 := periodicX_partialY (hc.differentiable (by simp)) hpx
  have hpxy2 := periodicX_partialY (hy.differentiable (by simp)) hpxy1
  obtain ⟨Cxxx, hxxx0, hxxx⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialX hxx).continuous
    (periodicX_partialX (hxx.differentiable (by simp)) hpx2)
    (periodicY_partialX (hxx.differentiable (by simp)) hpyx2)
  obtain ⟨Cyyy, hyyy0, hyyy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialY hyy).continuous
    (periodicX_partialY (hyy.differentiable (by simp)) hpxy2)
    (periodicY_partialY (hyy.differentiable (by simp)) hpy2)
  obtain ⟨Cxxy, hxxy0, hxxy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialY hxx).continuous
    (periodicX_partialY (hxx.differentiable (by simp)) hpx2)
    (periodicY_partialY (hxx.differentiable (by simp)) hpyx2)
  obtain ⟨Cxyy, hxyy0, hxyy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialX hyy).continuous
    (periodicX_partialX (hyy.differentiable (by simp)) hpxy2)
    (periodicY_partialX (hyy.differentiable (by simp)) hpy2)
  refine ⟨Cxxx + Cyyy + Cxxy + Cxyy, by positivity, ?_, ?_, ?_, ?_⟩
  · exact fun x y => (hxxx x y).trans (by linarith)
  · exact fun x y => (hyyy x y).trans (by linarith)
  · exact fun x y => (hxxy x y).trans (by linarith)
  · exact fun x y => (hxyy x y).trans (by linarith)

/-- The explicit sum of the previous second-order bound and the four new
periodic third-derivative bounds. -/
noncomputable def b1A2LowCutoffThirdOrderBound : ℝ :=
  b1A2LowCutoffAngularBound + Classical.choose exists_b1A2LowCutoff_third_addendum

lemma b1A2LowCutoffThirdOrderBound_nonneg : 0 ≤ b1A2LowCutoffThirdOrderBound := by
  unfold b1A2LowCutoffThirdOrderBound
  have h := (Classical.choose_spec exists_b1A2LowCutoff_third_addendum).1
  exact add_nonneg b1A2LowCutoffAngularBound_nonneg h

private lemma cutoffThirdAddendum_nonneg :
    0 ≤ Classical.choose exists_b1A2LowCutoff_third_addendum :=
  (Classical.choose_spec exists_b1A2LowCutoff_third_addendum).1

lemma norm_b1A2LowCutoff_le_thirdOrderBound (x y : ℝ) :
    ‖b1A2LowCutoff x y‖ ≤ b1A2LowCutoffThirdOrderBound := by
  unfold b1A2LowCutoffThirdOrderBound
  exact (norm_b1A2LowCutoff_le_angularBound x y).trans (by
    have := cutoffThirdAddendum_nonneg
    linarith)

lemma norm_partialX_b1A2LowCutoff_le_thirdOrderBound (x y : ℝ) :
    ‖partialX b1A2LowCutoff x y‖ ≤ b1A2LowCutoffThirdOrderBound := by
  unfold b1A2LowCutoffThirdOrderBound
  exact (norm_partialX_b1A2LowCutoff_le_angularBound x y).trans (by
    have := cutoffThirdAddendum_nonneg
    linarith)

lemma norm_partialY_b1A2LowCutoff_le_thirdOrderBound (x y : ℝ) :
    ‖partialY b1A2LowCutoff x y‖ ≤ b1A2LowCutoffThirdOrderBound := by
  unfold b1A2LowCutoffThirdOrderBound
  exact (norm_partialY_b1A2LowCutoff_le_angularBound x y).trans (by
    have := cutoffThirdAddendum_nonneg
    linarith)

lemma norm_partialXX_b1A2LowCutoff_le_thirdOrderBound (x y : ℝ) :
    ‖partialX (partialX b1A2LowCutoff) x y‖ ≤ b1A2LowCutoffThirdOrderBound := by
  unfold b1A2LowCutoffThirdOrderBound
  exact (norm_partialXX_b1A2LowCutoff_le_angularBound x y).trans (by
    have := cutoffThirdAddendum_nonneg
    linarith)

lemma norm_partialYY_b1A2LowCutoff_le_thirdOrderBound (x y : ℝ) :
    ‖partialY (partialY b1A2LowCutoff) x y‖ ≤ b1A2LowCutoffThirdOrderBound := by
  unfold b1A2LowCutoffThirdOrderBound
  exact (norm_partialYY_b1A2LowCutoff_le_angularBound x y).trans (by
    have := cutoffThirdAddendum_nonneg
    linarith)

lemma norm_partialXY_b1A2LowCutoff_le_thirdOrderBound (x y : ℝ) :
    ‖partialY (partialX b1A2LowCutoff) x y‖ ≤ b1A2LowCutoffThirdOrderBound := by
  unfold b1A2LowCutoffThirdOrderBound
  exact (norm_partialXY_b1A2LowCutoff_le_angularBound x y).trans (by
    have := cutoffThirdAddendum_nonneg
    linarith)

lemma norm_partialXXX_b1A2LowCutoff_le_thirdOrderBound (x y : ℝ) :
    ‖partialX (partialX (partialX b1A2LowCutoff)) x y‖ ≤
      b1A2LowCutoffThirdOrderBound := by
  unfold b1A2LowCutoffThirdOrderBound
  exact ((Classical.choose_spec exists_b1A2LowCutoff_third_addendum).2.1 x y).trans
    (by have := b1A2LowCutoffAngularBound_nonneg; linarith)

lemma norm_partialYYY_b1A2LowCutoff_le_thirdOrderBound (x y : ℝ) :
    ‖partialY (partialY (partialY b1A2LowCutoff)) x y‖ ≤
      b1A2LowCutoffThirdOrderBound := by
  unfold b1A2LowCutoffThirdOrderBound
  exact ((Classical.choose_spec exists_b1A2LowCutoff_third_addendum).2.2.1 x y).trans
    (by have := b1A2LowCutoffAngularBound_nonneg; linarith)

lemma norm_partialXXY_b1A2LowCutoff_le_thirdOrderBound (x y : ℝ) :
    ‖partialY (partialX (partialX b1A2LowCutoff)) x y‖ ≤
      b1A2LowCutoffThirdOrderBound := by
  unfold b1A2LowCutoffThirdOrderBound
  exact ((Classical.choose_spec exists_b1A2LowCutoff_third_addendum).2.2.2.1 x y).trans
    (by have := b1A2LowCutoffAngularBound_nonneg; linarith)

lemma norm_partialXYY_b1A2LowCutoff_le_thirdOrderBound (x y : ℝ) :
    ‖partialX (partialY (partialY b1A2LowCutoff)) x y‖ ≤
      b1A2LowCutoffThirdOrderBound := by
  unfold b1A2LowCutoffThirdOrderBound
  exact ((Classical.choose_spec exists_b1A2LowCutoff_third_addendum).2.2.2.2 x y).trans
    (by have := b1A2LowCutoffAngularBound_nonneg; linarith)

namespace Product

lemma partialX_two {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    partialX (fun x y => 2 * f x y) = fun x y => 2 * partialX f x y := by
  have hc : partialX (fun _ _ : ℝ => (2 : ℂ)) = fun _ _ => 0 := by
    funext x y
    change (fderiv ℝ (fun _ : ℝ × ℝ => (2 : ℂ)) (x, y)) (1, 0) = 0
    simp
  rw [partialX_mul_high contDiff_const hf, hc]
  funext x y
  simp

lemma partialY_two {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    partialY (fun x y => 2 * f x y) = fun x y => 2 * partialY f x y := by
  have hc : partialY (fun _ _ : ℝ => (2 : ℂ)) = fun _ _ => 0 := by
    funext x y
    change (fderiv ℝ (fun _ : ℝ × ℝ => (2 : ℂ)) (x, y)) (0, 1) = 0
    simp
  rw [partialY_mul_high contDiff_const hf, hc]
  funext x y
  simp

/-- Smooth mixed partials are symmetric, including their orientation in the
coordinate-pair formulation used here. -/
lemma partialXY_comm {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    partialX (partialY f) = partialY (partialX f) := by
  funext x y
  simp only [partialX, partialY]
  change (fderiv ℝ (fun p : ℝ × ℝ =>
      fderiv ℝ (Function.uncurry f) p (0, 1)) (x, y)) (1, 0) =
    (fderiv ℝ (fun p : ℝ × ℝ =>
      fderiv ℝ (Function.uncurry f) p (1, 0)) (x, y)) (0, 1)
  have hfd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (x, y) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (x, y)
  rw [fderiv_clm_apply hfd (differentiableAt_const ((0 : ℝ), (1 : ℝ))),
    fderiv_clm_apply hfd (differentiableAt_const ((1 : ℝ), (0 : ℝ)))]
  have hsym := hf.contDiffAt.isSymmSndFDerivAt (x := (x, y)) (n := (∞ : ℕ∞ω))
    (by rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr le_top) (1, 0) (0, 1)
  simpa using hsym

/-- Third pure outer derivative of a product, with binomial coefficients three. -/
lemma partialXXX_mul {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialX (partialX (partialX (fun x y => f x y * g x y))) = fun x y =>
      partialX (partialX (partialX f)) x y * g x y +
      3 * partialX (partialX f) x y * partialX g x y +
      3 * partialX f x y * partialX (partialX g) x y +
      f x y * partialX (partialX (partialX g)) x y := by
  have hfx := contDiff_partialX hf
  have hfxx := contDiff_partialX hfx
  have hgx := contDiff_partialX hg
  have hgxx := contDiff_partialX hgx
  rw [partialXX_mul_phase hf hg]
  rw [partialX_add_high
    (f := fun x y => partialX (partialX f) x y * g x y +
      2 * partialX f x y * partialX g x y)
    (g := fun x y => f x y * partialX (partialX g) x y)
    ((hfxx.mul hg).add ((contDiff_const.mul hfx).mul hgx)) (hf.mul hgxx),
    partialX_add_high
    (f := fun x y => partialX (partialX f) x y * g x y)
    (g := fun x y => 2 * partialX f x y * partialX g x y)
    (hfxx.mul hg) ((contDiff_const.mul hfx).mul hgx),
    partialX_mul_high hfxx hg,
    partialX_mul_high (contDiff_const.mul hfx) hgx,
    partialX_two hfx, partialX_mul_high hf hgxx]
  funext x y
  ring

/-- Third pure inner derivative of a product. -/
lemma partialYYY_mul {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialY (partialY (partialY (fun x y => f x y * g x y))) = fun x y =>
      partialY (partialY (partialY f)) x y * g x y +
      3 * partialY (partialY f) x y * partialY g x y +
      3 * partialY f x y * partialY (partialY g) x y +
      f x y * partialY (partialY (partialY g)) x y := by
  have hfy := contDiff_partialY hf
  have hfyy := contDiff_partialY hfy
  have hgy := contDiff_partialY hg
  have hgyy := contDiff_partialY hgy
  rw [partialYY_mul_phase hf hg]
  rw [partialY_add_high
    (f := fun x y => partialY (partialY f) x y * g x y +
      2 * partialY f x y * partialY g x y)
    (g := fun x y => f x y * partialY (partialY g) x y)
    ((hfyy.mul hg).add ((contDiff_const.mul hfy).mul hgy)) (hf.mul hgyy),
    partialY_add_high
    (f := fun x y => partialY (partialY f) x y * g x y)
    (g := fun x y => 2 * partialY f x y * partialY g x y)
    (hfyy.mul hg) ((contDiff_const.mul hfy).mul hgy),
    partialY_mul_high hfyy hg,
    partialY_mul_high (contDiff_const.mul hfy) hgy,
    partialY_two hfy, partialY_mul_high hf hgyy]
  funext x y
  ring

/-- One inner derivative of the second pure outer derivative. -/
lemma partialYXX_mul {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialY (partialX (partialX (fun x y => f x y * g x y))) = fun x y =>
      partialY (partialX (partialX f)) x y * g x y +
      partialX (partialX f) x y * partialY g x y +
      2 * partialY (partialX f) x y * partialX g x y +
      2 * partialX f x y * partialY (partialX g) x y +
      partialY f x y * partialX (partialX g) x y +
      f x y * partialY (partialX (partialX g)) x y := by
  have hfx := contDiff_partialX hf
  have hfxx := contDiff_partialX hfx
  have hfy := contDiff_partialY hf
  have hfxy := contDiff_partialY hfx
  have hgx := contDiff_partialX hg
  have hgxx := contDiff_partialX hgx
  have hgxy := contDiff_partialY hgx
  rw [partialXX_mul_phase hf hg]
  rw [partialY_add_high
    (f := fun x y => partialX (partialX f) x y * g x y +
      2 * partialX f x y * partialX g x y)
    (g := fun x y => f x y * partialX (partialX g) x y)
    ((hfxx.mul hg).add ((contDiff_const.mul hfx).mul hgx)) (hf.mul hgxx),
    partialY_add_high
    (f := fun x y => partialX (partialX f) x y * g x y)
    (g := fun x y => 2 * partialX f x y * partialX g x y)
    (hfxx.mul hg) ((contDiff_const.mul hfx).mul hgx),
    partialY_mul_high hfxx hg,
    partialY_mul_high (contDiff_const.mul hfx) hgx,
    partialY_two hfx, partialY_mul_high hf hgxx]
  funext x y
  ring

/-- One outer derivative of the second pure inner derivative. -/
lemma partialXYY_mul {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialX (partialY (partialY (fun x y => f x y * g x y))) = fun x y =>
      partialX (partialY (partialY f)) x y * g x y +
      partialY (partialY f) x y * partialX g x y +
      2 * partialX (partialY f) x y * partialY g x y +
      2 * partialY f x y * partialX (partialY g) x y +
      partialX f x y * partialY (partialY g) x y +
      f x y * partialX (partialY (partialY g)) x y := by
  have hfy := contDiff_partialY hf
  have hfyy := contDiff_partialY hfy
  have hfx := contDiff_partialX hf
  have hfyx := contDiff_partialX hfy
  have hgy := contDiff_partialY hg
  have hgyy := contDiff_partialY hgy
  have hgyx := contDiff_partialX hgy
  rw [partialYY_mul_phase hf hg]
  rw [partialX_add_high
    (f := fun x y => partialY (partialY f) x y * g x y +
      2 * partialY f x y * partialY g x y)
    (g := fun x y => f x y * partialY (partialY g) x y)
    ((hfyy.mul hg).add ((contDiff_const.mul hfy).mul hgy)) (hf.mul hgyy),
    partialX_add_high
    (f := fun x y => partialY (partialY f) x y * g x y)
    (g := fun x y => 2 * partialY f x y * partialY g x y)
    (hfyy.mul hg) ((contDiff_const.mul hfy).mul hgy),
    partialX_mul_high hfyy hg,
    partialX_mul_high (contDiff_const.mul hfy) hgy,
    partialX_two hfy, partialX_mul_high hf hgyy]
  funext x y
  ring

end Product

/-- The alternate mixed-partial identification needed in the `D_x D_y^2` tower. -/
lemma partialX_b1A2LocalRieszDy_cell {μ : ℝ} (hμ : 0 < μ) :
    partialX (b1A2LocalRieszDy μ) = b1A2LocalRieszDxy μ := by
  calc
    partialX (b1A2LocalRieszDy μ) = partialX (partialY (b1A2LocalRiesz μ)) := by
      rw [partialY_b1A2LocalRiesz hμ]
    _ = partialY (partialX (b1A2LocalRiesz μ)) :=
      Product.partialXY_comm (contDiff_b1A2LocalRiesz hμ)
    _ = partialY (b1A2LocalRieszDx μ) := by rw [partialX_b1A2LocalRiesz hμ]
    _ = b1A2LocalRieszDxy μ := partialY_b1A2LocalRieszDx hμ

/-- Exact third derivative product formulas for the literal zero model. -/
theorem b1A2LowModelZero_third_product_formulas {μ : ℝ} (hμ : 0 < μ) :
    partialX (partialX (partialX (b1A2LowModelZero μ))) = (fun x y =>
      partialX (partialX (partialX b1A2LowCutoff)) x y * (2 * b1A2LocalRiesz μ x y) +
      3 * partialX (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRieszDx μ x y) +
      3 * partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDxx μ x y) +
      b1A2LowCutoff x y * (2 * b1A2LocalRieszDxxx μ x y)) ∧
    partialY (partialY (partialY (b1A2LowModelZero μ))) = (fun x y =>
      partialY (partialY (partialY b1A2LowCutoff)) x y * (2 * b1A2LocalRiesz μ x y) +
      3 * partialY (partialY b1A2LowCutoff) x y * (2 * b1A2LocalRieszDy μ x y) +
      3 * partialY b1A2LowCutoff x y * (2 * b1A2LocalRieszDyy μ x y) +
      b1A2LowCutoff x y * (2 * b1A2LocalRieszDyyy μ x y)) ∧
    partialY (partialX (partialX (b1A2LowModelZero μ))) = (fun x y =>
      partialY (partialX (partialX b1A2LowCutoff)) x y * (2 * b1A2LocalRiesz μ x y) +
      partialX (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRieszDy μ x y) +
      2 * partialY (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRieszDx μ x y) +
      2 * partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDxy μ x y) +
      partialY b1A2LowCutoff x y * (2 * b1A2LocalRieszDxx μ x y) +
      b1A2LowCutoff x y * (2 * b1A2LocalRieszDxxy μ x y)) ∧
    partialX (partialY (partialY (b1A2LowModelZero μ))) = (fun x y =>
      partialX (partialY (partialY b1A2LowCutoff)) x y * (2 * b1A2LocalRiesz μ x y) +
      partialY (partialY b1A2LowCutoff) x y * (2 * b1A2LocalRieszDx μ x y) +
      2 * partialX (partialY b1A2LowCutoff) x y * (2 * b1A2LocalRieszDy μ x y) +
      2 * partialY b1A2LowCutoff x y * (2 * b1A2LocalRieszDxy μ x y) +
      partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDyy μ x y) +
      b1A2LowCutoff x y * (2 * b1A2LocalRieszDxyy μ x y)) := by
  have hR := contDiff_b1A2LocalRiesz hμ
  have hRx : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDx μ)) := by
    rw [← partialX_b1A2LocalRiesz hμ]
    exact contDiff_partialX hR
  have hRy : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDy μ)) := by
    rw [← partialY_b1A2LocalRiesz hμ]
    exact contDiff_partialY hR
  have hRxx : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDxx μ)) := by
    rw [← partialX_b1A2LocalRieszDx hμ]
    exact contDiff_partialX hRx
  have hRyy : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDyy μ)) := by
    rw [← partialY_b1A2LocalRieszDy hμ]
    exact contDiff_partialY hRy
  refine ⟨?_, ?_, ?_, ?_⟩
  · change partialX (partialX (partialX (fun x y => b1A2LowCutoff x y *
      (2 * b1A2LocalRiesz μ x y)))) = _
    rw [Product.partialXXX_mul contDiff_b1A2LowCutoff (contDiff_const.mul hR)]
    simp only [Product.partialX_two hR, partialX_b1A2LocalRiesz hμ,
      Product.partialX_two hRx, partialX_b1A2LocalRieszDx hμ,
      Product.partialX_two hRxx, partialX_b1A2LocalRieszDxx hμ]
  · change partialY (partialY (partialY (fun x y => b1A2LowCutoff x y *
      (2 * b1A2LocalRiesz μ x y)))) = _
    rw [Product.partialYYY_mul contDiff_b1A2LowCutoff (contDiff_const.mul hR)]
    simp only [Product.partialY_two hR, partialY_b1A2LocalRiesz hμ,
      Product.partialY_two hRy, partialY_b1A2LocalRieszDy hμ,
      Product.partialY_two hRyy, partialY_b1A2LocalRieszDyy hμ]
  · change partialY (partialX (partialX (fun x y => b1A2LowCutoff x y *
      (2 * b1A2LocalRiesz μ x y)))) = _
    rw [Product.partialYXX_mul contDiff_b1A2LowCutoff (contDiff_const.mul hR)]
    simp only [Product.partialX_two hR, Product.partialY_two hR,
      partialX_b1A2LocalRiesz hμ, partialY_b1A2LocalRiesz hμ,
      Product.partialX_two hRx, Product.partialY_two hRx,
      partialY_b1A2LocalRieszDx hμ, partialX_b1A2LocalRieszDx hμ,
      Product.partialY_two hRxx, partialY_b1A2LocalRieszDxx hμ]
  · change partialX (partialY (partialY (fun x y => b1A2LowCutoff x y *
      (2 * b1A2LocalRiesz μ x y)))) = _
    rw [Product.partialXYY_mul contDiff_b1A2LowCutoff (contDiff_const.mul hR)]
    simp only [Product.partialY_two hR, Product.partialX_two hR,
      partialY_b1A2LocalRiesz hμ, partialX_b1A2LocalRiesz hμ,
      Product.partialY_two hRy, Product.partialX_two hRy,
      partialX_b1A2LocalRieszDy_cell hμ, partialY_b1A2LocalRieszDy hμ,
      Product.partialX_two hRyy, partialX_b1A2LocalRieszDyy hμ]

/-- All four third derivatives vanish locally beyond the cutoff support. -/
lemma b1A2LowModelZero_third_derivatives_exterior (μ : ℝ) {x y : ℝ}
    (hρ : (3 / 16 : ℝ) < b1A2LowCutoffRho x y) :
    partialX (partialX (partialX (b1A2LowModelZero μ))) x y = 0 ∧
    partialY (partialY (partialY (b1A2LowModelZero μ))) x y = 0 ∧
    partialY (partialX (partialX (b1A2LowModelZero μ))) x y = 0 ∧
    partialX (partialY (partialY (b1A2LowModelZero μ))) x y = 0 := by
  have hopen : IsOpen {p : ℝ × ℝ | (3 / 16 : ℝ) < b1A2LowCutoffRho p.1 p.2} :=
    isOpen_lt continuous_const contDiff_b1A2LowCutoffRho.continuous
  have heq (u v : ℝ) (hu : (3 / 16 : ℝ) < b1A2LowCutoffRho u v) :
      Function.uncurry (b1A2LowModelZero μ) =ᶠ[𝓝 (u, v)] 0 := by
    filter_upwards [hopen.mem_nhds hu] with p hp
    change b1A2LowCutoff p.1 p.2 * (2 * b1A2LocalRiesz μ p.1 p.2) = 0
    rw [b1A2LowCutoff, b1A2LowCutoffReal_eq_zero hp.le]
    simp
  have hxev (u v : ℝ) (hu : (3 / 16 : ℝ) < b1A2LowCutoffRho u v) :
      Function.uncurry (partialX (b1A2LowModelZero μ)) =ᶠ[𝓝 (u, v)] 0 := by
    filter_upwards [hopen.mem_nhds hu] with p hp
    exact partialX_zero_congr_phase (heq p.1 p.2 hp)
  have hyev (u v : ℝ) (hu : (3 / 16 : ℝ) < b1A2LowCutoffRho u v) :
      Function.uncurry (partialY (b1A2LowModelZero μ)) =ᶠ[𝓝 (u, v)] 0 := by
    filter_upwards [hopen.mem_nhds hu] with p hp
    exact partialY_zero_congr_phase (heq p.1 p.2 hp)
  have hxxev (u v : ℝ) (hu : (3 / 16 : ℝ) < b1A2LowCutoffRho u v) :
      Function.uncurry (partialX (partialX (b1A2LowModelZero μ))) =ᶠ[𝓝 (u, v)] 0 := by
    filter_upwards [hopen.mem_nhds hu] with p hp
    exact partialX_zero_congr_phase (hxev p.1 p.2 hp)
  have hyyev (u v : ℝ) (hu : (3 / 16 : ℝ) < b1A2LowCutoffRho u v) :
      Function.uncurry (partialY (partialY (b1A2LowModelZero μ))) =ᶠ[𝓝 (u, v)] 0 := by
    filter_upwards [hopen.mem_nhds hu] with p hp
    exact partialY_zero_congr_phase (hyev p.1 p.2 hp)
  exact ⟨partialX_zero_congr_phase (hxxev x y hρ),
    partialY_zero_congr_phase (hyyev x y hρ),
    partialY_zero_congr_phase (hxxev x y hρ),
    partialX_zero_congr_phase (hyyev x y hρ)⟩

private lemma denominator_inverse_bounds {μ x y : ℝ} (hμ : 0 < μ)
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    1 / b1A2LocalDenominator μ x y ≤ 16 ∧
    1 / b1A2LocalDenominator μ x y ^ 2 ≤ 256 ∧
    1 / b1A2LocalDenominator μ x y ^ 3 ≤ 4096 := by
  have hDp := b1A2LocalDenominator_pos hμ x y
  have h1 : 1 / b1A2LocalDenominator μ x y ≤ (16 : ℝ) := by
    rw [div_le_iff₀ hDp]
    linarith
  have h2 : 1 / b1A2LocalDenominator μ x y ^ 2 ≤ (256 : ℝ) := by
    rw [← one_div_pow]
    calc
      (1 / b1A2LocalDenominator μ x y) ^ 2 ≤ (16 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      _ = 256 := by norm_num
  have h3 : 1 / b1A2LocalDenominator μ x y ^ 3 ≤ (4096 : ℝ) := by
    rw [← one_div_pow]
    calc
      (1 / b1A2LocalDenominator μ x y) ^ 3 ≤ (16 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      _ = 4096 := by norm_num
  exact ⟨h1, h2, h3⟩

private lemma transverse_div_bounds {D N : ℝ} (hD : 0 < D) (hND : N ≤ D) :
    N / D ^ 2 ≤ 1 / D ∧ N / D ^ 3 ≤ 1 / D ^ 2 ∧ N / D ^ 4 ≤ 1 / D ^ 3 := by
  have hratio : N / D ≤ 1 := (div_le_one hD).2 hND
  refine ⟨?_, ?_, ?_⟩
  · calc
      N / D ^ 2 = (N / D) * (1 / D) := by field_simp [hD.ne']
      _ ≤ 1 * (1 / D) := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = 1 / D := one_mul _
  · calc
      N / D ^ 3 = (N / D) * (1 / D ^ 2) := by field_simp [hD.ne']
      _ ≤ 1 * (1 / D ^ 2) := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = 1 / D ^ 2 := one_mul _
  · calc
      N / D ^ 4 = (N / D) * (1 / D ^ 3) := by field_simp [hD.ne']
      _ ≤ 1 * (1 / D ^ 3) := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = 1 / D ^ 3 := one_mul _

private lemma abs_div_pow_real (a D : ℝ) (hD : 0 < D) (n : ℕ) :
    |a / D ^ n| = |a| / D ^ n := by
  rw [abs_div, abs_pow, abs_of_pos hD]

/-- Transition bound for the exact third pure-`x` local derivative. -/
lemma norm_b1A2LocalRieszDxxx_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖b1A2LocalRieszDxxx μ x y‖ ≤ 202880 * (2 * Real.pi) ^ 3 := by
  let p := 2 * Real.pi
  let s := Real.sin (2 * Real.pi * x)
  let c := Real.cos (2 * Real.pi * x)
  let N := μ + Real.sin (2 * Real.pi * y) ^ 2
  let B := c ^ 2 - s ^ 2
  let D := b1A2LocalDenominator μ x y
  have hp : 0 < p := by dsimp [p]; positivity
  have hDp : 0 < D := b1A2LocalDenominator_pos hμ x y
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have hND : N ≤ D := b1A2LocalDenominator_ge_transverse hμ x y
  obtain ⟨hi1, hi2, hi3⟩ := denominator_inverse_bounds hμ hD
  obtain ⟨hN2, hN3, hN4⟩ := transverse_div_bounds hDp hND
  have hsc : |s| ≤ 1 := Real.abs_sin_le_one _
  have hcc : |c| ≤ 1 := Real.abs_cos_le_one _
  have hB : |B| ≤ 1 := abs_cos_sq_sub_sin_sq_le_one _
  have hn1 : |s * c * N| ≤ N := by
    simp only [abs_mul, abs_of_nonneg hN0]
    calc
      |s| * |c| * N ≤ 1 * 1 * N := by gcongr
      _ = N := by ring
  have hn2 : |s * c * B * N| ≤ N := by
    simp only [abs_mul, abs_of_nonneg hN0]
    calc
      |s| * |c| * |B| * N ≤ 1 * 1 * 1 * N := by gcongr
      _ = N := by ring
  have hn3 : |s ^ 3 * c ^ 3 * N| ≤ N := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hN0]
    calc
      |s| ^ 3 * |c| ^ 3 * N ≤ 1 ^ 3 * 1 ^ 3 * N := by gcongr
      _ = N := by ring
  have h1 : |s * c * N / D ^ 2| ≤ 16 := by
    rw [abs_div_pow_real _ _ hDp]
    exact (div_le_div_of_nonneg_right hn1 (sq_nonneg D)).trans (hN2.trans hi1)
  have h2 : |s * c * B * N / D ^ 3| ≤ 256 := by
    rw [abs_div_pow_real _ _ hDp]
    exact (div_le_div_of_nonneg_right hn2 (by positivity)).trans (hN3.trans hi2)
  have h3 : |s ^ 3 * c ^ 3 * N / D ^ 4| ≤ 4096 := by
    rw [abs_div_pow_real _ _ hDp]
    exact (div_le_div_of_nonneg_right hn3 (by positivity)).trans (hN4.trans hi3)
  change ‖b1A2LocalRieszDxxx μ x y‖ ≤ 202880 * p ^ 3
  rw [b1A2LocalRieszDxxx, Complex.norm_real, Real.norm_eq_abs]
  change |-8 * p ^ 3 * (s * c * N / D ^ 2) -
    24 * p ^ 3 * (s * c * B * N / D ^ 3) +
    48 * p ^ 3 * (s ^ 3 * c ^ 3 * N / D ^ 4)| ≤ 202880 * p ^ 3
  calc
    _ ≤ 8 * p ^ 3 * |s * c * N / D ^ 2| +
        24 * p ^ 3 * |s * c * B * N / D ^ 3| +
        48 * p ^ 3 * |s ^ 3 * c ^ 3 * N / D ^ 4| := by
      calc
        _ ≤ |-8 * p ^ 3 * (s * c * N / D ^ 2)| +
            |24 * p ^ 3 * (s * c * B * N / D ^ 3)| +
            |48 * p ^ 3 * (s ^ 3 * c ^ 3 * N / D ^ 4)| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub_le_add_abs _ _) le_rfl)
        _ = _ := by
          simp only [abs_mul, abs_of_pos (pow_pos hp 3)]
          ring
    _ ≤ 8 * p ^ 3 * 16 + 24 * p ^ 3 * 256 + 48 * p ^ 3 * 4096 := by gcongr
    _ = _ := by ring

/-- The coordinate-swapped transition bound for the third pure-`y` derivative. -/
lemma norm_b1A2LocalRieszDyyy_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖b1A2LocalRieszDyyy μ x y‖ ≤ 202880 * (2 * Real.pi) ^ 3 := by
  let p := 2 * Real.pi
  let s := Real.sin (2 * Real.pi * x)
  let t := Real.sin (2 * Real.pi * y)
  let z := Real.cos (2 * Real.pi * y)
  let U := s ^ 2
  let B := z ^ 2 - t ^ 2
  let D := b1A2LocalDenominator μ x y
  have hp : 0 < p := by dsimp [p]; positivity
  have hDp : 0 < D := b1A2LocalDenominator_pos hμ x y
  have hU0 : 0 ≤ U := sq_nonneg s
  have hUD : U ≤ D := b1A2LocalDenominator_ge_sine_sq hμ x y
  obtain ⟨hi1, hi2, hi3⟩ := denominator_inverse_bounds hμ hD
  obtain ⟨hU2, hU3, hU4⟩ := transverse_div_bounds hDp hUD
  have ht : |t| ≤ 1 := Real.abs_sin_le_one _
  have hz : |z| ≤ 1 := Real.abs_cos_le_one _
  have hB : |B| ≤ 1 := abs_cos_sq_sub_sin_sq_le_one _
  have hn1 : |t * z * U| ≤ U := by
    simp only [abs_mul, abs_of_nonneg hU0]
    calc
      |t| * |z| * U ≤ 1 * 1 * U := by gcongr
      _ = U := by ring
  have hn2 : |t * z * B * U| ≤ U := by
    simp only [abs_mul, abs_of_nonneg hU0]
    calc
      |t| * |z| * |B| * U ≤ 1 * 1 * 1 * U := by gcongr
      _ = U := by ring
  have hn3 : |t ^ 3 * z ^ 3 * U| ≤ U := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hU0]
    calc
      |t| ^ 3 * |z| ^ 3 * U ≤ 1 ^ 3 * 1 ^ 3 * U := by gcongr
      _ = U := by ring
  have h1 : |t * z * U / D ^ 2| ≤ 16 := by
    rw [abs_div_pow_real _ _ hDp]
    exact (div_le_div_of_nonneg_right hn1 (sq_nonneg D)).trans (hU2.trans hi1)
  have h2 : |t * z * B * U / D ^ 3| ≤ 256 := by
    rw [abs_div_pow_real _ _ hDp]
    exact (div_le_div_of_nonneg_right hn2 (by positivity)).trans (hU3.trans hi2)
  have h3 : |t ^ 3 * z ^ 3 * U / D ^ 4| ≤ 4096 := by
    rw [abs_div_pow_real _ _ hDp]
    exact (div_le_div_of_nonneg_right hn3 (by positivity)).trans (hU4.trans hi3)
  change ‖b1A2LocalRieszDyyy μ x y‖ ≤ 202880 * p ^ 3
  rw [b1A2LocalRieszDyyy, Complex.norm_real, Real.norm_eq_abs]
  change |8 * p ^ 3 * (t * z * U / D ^ 2) +
    24 * p ^ 3 * (t * z * B * U / D ^ 3) -
    48 * p ^ 3 * (t ^ 3 * z ^ 3 * U / D ^ 4)| ≤ 202880 * p ^ 3
  calc
    _ ≤ 8 * p ^ 3 * |t * z * U / D ^ 2| +
        24 * p ^ 3 * |t * z * B * U / D ^ 3| +
        48 * p ^ 3 * |t ^ 3 * z ^ 3 * U / D ^ 4| := by
      calc
        _ ≤ |8 * p ^ 3 * (t * z * U / D ^ 2)| +
            |24 * p ^ 3 * (t * z * B * U / D ^ 3)| +
            |48 * p ^ 3 * (t ^ 3 * z ^ 3 * U / D ^ 4)| :=
          (abs_sub_le_add_abs _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = _ := by
          simp only [abs_mul, abs_of_pos (pow_pos hp 3)]
          ring
    _ ≤ 8 * p ^ 3 * 16 + 24 * p ^ 3 * 256 + 48 * p ^ 3 * 4096 := by gcongr
    _ = _ := by ring

private lemma abs_sum4_cell (a b c d : ℝ) :
    |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  calc
    |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
    _ ≤ (|a + b| + |c|) + |d| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((|a| + |b|) + |c|) + |d| := by gcongr; exact abs_add_le _ _

/-- Transition bound for two outer derivatives followed by one inner derivative. -/
lemma norm_b1A2LocalRieszDxxy_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖b1A2LocalRieszDxxy μ x y‖ ≤ 265216 * (2 * Real.pi) ^ 3 := by
  let p := 2 * Real.pi
  let s := Real.sin (2 * Real.pi * x)
  let c := Real.cos (2 * Real.pi * x)
  let t := Real.sin (2 * Real.pi * y)
  let z := Real.cos (2 * Real.pi * y)
  let B := c ^ 2 - s ^ 2
  let N := μ + t ^ 2
  let D := b1A2LocalDenominator μ x y
  have hp : 0 < p := by dsimp [p]; positivity
  have hDp : 0 < D := b1A2LocalDenominator_pos hμ x y
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have hND : N ≤ D := b1A2LocalDenominator_ge_transverse hμ x y
  obtain ⟨_hi1, hi2, hi3⟩ := denominator_inverse_bounds hμ hD
  obtain ⟨_hN2, hN3, hN4⟩ := transverse_div_bounds hDp hND
  have hs : |s| ≤ 1 := Real.abs_sin_le_one _
  have hc : |c| ≤ 1 := Real.abs_cos_le_one _
  have ht : |t| ≤ 1 := Real.abs_sin_le_one _
  have hz : |z| ≤ 1 := Real.abs_cos_le_one _
  have hB : |B| ≤ 1 := abs_cos_sq_sub_sin_sq_le_one _
  have hn1 : |B * t * z| ≤ 1 := by
    simp only [abs_mul]
    calc
      |B| * |t| * |z| ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  have hn2 : |B * N * t * z| ≤ N := by
    simp only [abs_mul, abs_of_nonneg hN0]
    calc
      |B| * N * |t| * |z| ≤ 1 * N * 1 * 1 := by gcongr
      _ = N := by ring
  have hn3 : |s ^ 2 * c ^ 2 * t * z| ≤ 1 := by
    simp only [abs_mul, abs_pow]
    calc
      |s| ^ 2 * |c| ^ 2 * |t| * |z| ≤ 1 ^ 2 * 1 ^ 2 * 1 * 1 := by gcongr
      _ = 1 := by ring
  have hn4 : |s ^ 2 * c ^ 2 * N * t * z| ≤ N := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hN0]
    calc
      |s| ^ 2 * |c| ^ 2 * N * |t| * |z| ≤ 1 ^ 2 * 1 ^ 2 * N * 1 * 1 := by gcongr
      _ = N := by ring
  have h1 : |B * t * z / D ^ 2| ≤ 256 := by
    rw [abs_div_pow_real _ _ hDp]
    exact (div_le_div_of_nonneg_right hn1 (sq_nonneg D)).trans hi2
  have h2 : |B * N * t * z / D ^ 3| ≤ 256 := by
    rw [abs_div_pow_real _ _ hDp]
    exact (div_le_div_of_nonneg_right hn2 (by positivity)).trans (hN3.trans hi2)
  have h3 : |s ^ 2 * c ^ 2 * t * z / D ^ 3| ≤ 4096 := by
    rw [abs_div_pow_real _ _ hDp]
    exact (div_le_div_of_nonneg_right hn3 (by positivity)).trans hi3
  have h4 : |s ^ 2 * c ^ 2 * N * t * z / D ^ 4| ≤ 4096 := by
    rw [abs_div_pow_real _ _ hDp]
    exact (div_le_div_of_nonneg_right hn4 (by positivity)).trans (hN4.trans hi3)
  change ‖b1A2LocalRieszDxxy μ x y‖ ≤ 265216 * p ^ 3
  rw [b1A2LocalRieszDxxy, Complex.norm_real, Real.norm_eq_abs]
  change |4 * p ^ 3 * (B * t * z / D ^ 2) -
    8 * p ^ 3 * (B * N * t * z / D ^ 3) -
    16 * p ^ 3 * (s ^ 2 * c ^ 2 * t * z / D ^ 3) +
    48 * p ^ 3 * (s ^ 2 * c ^ 2 * N * t * z / D ^ 4)| ≤ 265216 * p ^ 3
  calc
    _ ≤ 4 * p ^ 3 * |B * t * z / D ^ 2| +
        8 * p ^ 3 * |B * N * t * z / D ^ 3| +
        16 * p ^ 3 * |s ^ 2 * c ^ 2 * t * z / D ^ 3| +
        48 * p ^ 3 * |s ^ 2 * c ^ 2 * N * t * z / D ^ 4| := by
      calc
        _ = |4 * p ^ 3 * (B * t * z / D ^ 2) +
            (-8 * p ^ 3 * (B * N * t * z / D ^ 3)) +
            (-16 * p ^ 3 * (s ^ 2 * c ^ 2 * t * z / D ^ 3)) +
            48 * p ^ 3 * (s ^ 2 * c ^ 2 * N * t * z / D ^ 4)| := by ring_nf
        _ ≤ |4 * p ^ 3 * (B * t * z / D ^ 2)| +
            |-8 * p ^ 3 * (B * N * t * z / D ^ 3)| +
            |-16 * p ^ 3 * (s ^ 2 * c ^ 2 * t * z / D ^ 3)| +
            |48 * p ^ 3 * (s ^ 2 * c ^ 2 * N * t * z / D ^ 4)| :=
          abs_sum4_cell _ _ _ _
        _ = _ := by
          simp only [abs_mul, abs_neg, abs_of_pos (pow_pos hp 3)]
          ring
    _ ≤ 4 * p ^ 3 * 256 + 8 * p ^ 3 * 256 +
        16 * p ^ 3 * 4096 + 48 * p ^ 3 * 4096 := by gcongr
    _ = _ := by ring

/-- Transition bound for one outer derivative followed by two inner derivatives. -/
lemma norm_b1A2LocalRieszDxyy_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖b1A2LocalRieszDxyy μ x y‖ ≤ 265216 * (2 * Real.pi) ^ 3 := by
  let p := 2 * Real.pi
  let s := Real.sin (2 * Real.pi * x)
  let c := Real.cos (2 * Real.pi * x)
  let t := Real.sin (2 * Real.pi * y)
  let z := Real.cos (2 * Real.pi * y)
  let U := s ^ 2
  let B := z ^ 2 - t ^ 2
  let D := b1A2LocalDenominator μ x y
  have hp : 0 < p := by dsimp [p]; positivity
  have hDp : 0 < D := b1A2LocalDenominator_pos hμ x y
  have hU0 : 0 ≤ U := sq_nonneg s
  have hUD : U ≤ D := b1A2LocalDenominator_ge_sine_sq hμ x y
  obtain ⟨_hi1, hi2, hi3⟩ := denominator_inverse_bounds hμ hD
  obtain ⟨_hU2, hU3, hU4⟩ := transverse_div_bounds hDp hUD
  have hs : |s| ≤ 1 := Real.abs_sin_le_one _
  have hc : |c| ≤ 1 := Real.abs_cos_le_one _
  have ht : |t| ≤ 1 := Real.abs_sin_le_one _
  have hz : |z| ≤ 1 := Real.abs_cos_le_one _
  have hB : |B| ≤ 1 := abs_cos_sq_sub_sin_sq_le_one _
  have hn1 : |B * s * c| ≤ 1 := by
    simp only [abs_mul]
    calc
      |B| * |s| * |c| ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  have hn2 : |B * U * s * c| ≤ U := by
    simp only [abs_mul, abs_of_nonneg hU0]
    calc
      |B| * U * |s| * |c| ≤ 1 * U * 1 * 1 := by gcongr
      _ = U := by ring
  have hn3 : |t ^ 2 * z ^ 2 * s * c| ≤ 1 := by
    simp only [abs_mul, abs_pow]
    calc
      |t| ^ 2 * |z| ^ 2 * |s| * |c| ≤ 1 ^ 2 * 1 ^ 2 * 1 * 1 := by gcongr
      _ = 1 := by ring
  have hn4 : |t ^ 2 * z ^ 2 * U * s * c| ≤ U := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hU0]
    calc
      |t| ^ 2 * |z| ^ 2 * U * |s| * |c| ≤ 1 ^ 2 * 1 ^ 2 * U * 1 * 1 := by gcongr
      _ = U := by ring
  have h1 : |B * s * c / D ^ 2| ≤ 256 := by
    rw [abs_div_pow_real _ _ hDp]
    exact (div_le_div_of_nonneg_right hn1 (sq_nonneg D)).trans hi2
  have h2 : |B * U * s * c / D ^ 3| ≤ 256 := by
    rw [abs_div_pow_real _ _ hDp]
    exact (div_le_div_of_nonneg_right hn2 (by positivity)).trans (hU3.trans hi2)
  have h3 : |t ^ 2 * z ^ 2 * s * c / D ^ 3| ≤ 4096 := by
    rw [abs_div_pow_real _ _ hDp]
    exact (div_le_div_of_nonneg_right hn3 (by positivity)).trans hi3
  have h4 : |t ^ 2 * z ^ 2 * U * s * c / D ^ 4| ≤ 4096 := by
    rw [abs_div_pow_real _ _ hDp]
    exact (div_le_div_of_nonneg_right hn4 (by positivity)).trans (hU4.trans hi3)
  change ‖b1A2LocalRieszDxyy μ x y‖ ≤ 265216 * p ^ 3
  rw [b1A2LocalRieszDxyy, Complex.norm_real, Real.norm_eq_abs]
  change |-4 * p ^ 3 * (B * s * c / D ^ 2) +
    8 * p ^ 3 * (B * U * s * c / D ^ 3) +
    16 * p ^ 3 * (t ^ 2 * z ^ 2 * s * c / D ^ 3) -
    48 * p ^ 3 * (t ^ 2 * z ^ 2 * U * s * c / D ^ 4)| ≤ 265216 * p ^ 3
  calc
    _ ≤ 4 * p ^ 3 * |B * s * c / D ^ 2| +
        8 * p ^ 3 * |B * U * s * c / D ^ 3| +
        16 * p ^ 3 * |t ^ 2 * z ^ 2 * s * c / D ^ 3| +
        48 * p ^ 3 * |t ^ 2 * z ^ 2 * U * s * c / D ^ 4| := by
      calc
        _ = |(-4 * p ^ 3 * (B * s * c / D ^ 2)) +
            8 * p ^ 3 * (B * U * s * c / D ^ 3) +
            16 * p ^ 3 * (t ^ 2 * z ^ 2 * s * c / D ^ 3) +
            (-48 * p ^ 3 * (t ^ 2 * z ^ 2 * U * s * c / D ^ 4))| := by ring_nf
        _ ≤ |-4 * p ^ 3 * (B * s * c / D ^ 2)| +
            |8 * p ^ 3 * (B * U * s * c / D ^ 3)| +
            |16 * p ^ 3 * (t ^ 2 * z ^ 2 * s * c / D ^ 3)| +
            |-48 * p ^ 3 * (t ^ 2 * z ^ 2 * U * s * c / D ^ 4)| :=
          abs_sum4_cell _ _ _ _
        _ = _ := by
          simp only [abs_mul, abs_neg, abs_of_pos (pow_pos hp 3)]
          ring
    _ ≤ 4 * p ^ 3 * 256 + 8 * p ^ 3 * 256 +
        16 * p ^ 3 * 4096 + 48 * p ^ 3 * 4096 := by gcongr
    _ = _ := by ring

/-- Pure third-order transition constant, mass independent by construction. -/
noncomputable def b1A2LowModelZeroPureTransitionThirdBound : ℝ :=
  2 * b1A2LowCutoffThirdOrderBound +
    192 * b1A2LowCutoffThirdOrderBound * (2 * Real.pi) +
    960 * b1A2LowCutoffThirdOrderBound * (2 * Real.pi) ^ 2 +
    405760 * (2 * Real.pi) ^ 3

/-- Mixed third-order transition constant, mass independent by construction. -/
noncomputable def b1A2LowModelZeroMixedTransitionThirdBound : ℝ :=
  2 * b1A2LowCutoffThirdOrderBound +
    192 * b1A2LowCutoffThirdOrderBound * (2 * Real.pi) +
    1088 * b1A2LowCutoffThirdOrderBound * (2 * Real.pi) ^ 2 +
    530432 * (2 * Real.pi) ^ 3

lemma b1A2LowModelZeroPureTransitionThirdBound_nonneg :
    0 ≤ b1A2LowModelZeroPureTransitionThirdBound := by
  unfold b1A2LowModelZeroPureTransitionThirdBound
  have hK := b1A2LowCutoffThirdOrderBound_nonneg
  positivity

lemma b1A2LowModelZeroMixedTransitionThirdBound_nonneg :
    0 ≤ b1A2LowModelZeroMixedTransitionThirdBound := by
  unfold b1A2LowModelZeroMixedTransitionThirdBound
  have hK := b1A2LowCutoffThirdOrderBound_nonneg
  positivity

lemma norm_partialXXX_b1A2LowModelZero_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖partialX (partialX (partialX (b1A2LowModelZero μ))) x y‖ ≤
      b1A2LowModelZeroPureTransitionThirdBound := by
  obtain ⟨hxxx, _hyyy, _hxxy, _hxyy⟩ := b1A2LowModelZero_third_product_formulas hμ
  rw [hxxx]
  let K := b1A2LowCutoffThirdOrderBound
  have hK : 0 ≤ K := b1A2LowCutoffThirdOrderBound_nonneg
  calc
    _ ≤ ‖partialX (partialX (partialX b1A2LowCutoff)) x y *
          (2 * b1A2LocalRiesz μ x y)‖ +
        ‖3 * partialX (partialX b1A2LowCutoff) x y *
          (2 * b1A2LocalRieszDx μ x y)‖ +
        ‖3 * partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDxx μ x y)‖ +
        ‖b1A2LowCutoff x y * (2 * b1A2LocalRieszDxxx μ x y)‖ := by
      linarith [norm_add_le
        (partialX (partialX (partialX b1A2LowCutoff)) x y * (2 * b1A2LocalRiesz μ x y) +
          3 * partialX (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRieszDx μ x y) +
          3 * partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDxx μ x y))
        (b1A2LowCutoff x y * (2 * b1A2LocalRieszDxxx μ x y)),
        norm_add_le
        (partialX (partialX (partialX b1A2LowCutoff)) x y * (2 * b1A2LocalRiesz μ x y) +
          3 * partialX (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRieszDx μ x y))
        (3 * partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDxx μ x y)),
        norm_add_le
        (partialX (partialX (partialX b1A2LowCutoff)) x y * (2 * b1A2LocalRiesz μ x y))
        (3 * partialX (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRieszDx μ x y))]
    _ ≤ K * (2 * 1) + (3 * K) * (2 * (32 * (2 * Real.pi))) +
        (3 * K) * (2 * (160 * (2 * Real.pi) ^ 2)) +
        1 * (2 * (202880 * (2 * Real.pi) ^ 3)) := by
      apply add_le_add
      apply add_le_add
      apply add_le_add
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_partialXXX_b1A2LowCutoff_le_thirdOrderBound x y
        · exact norm_b1A2LocalRiesz_le_one hμ x y
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_partialXX_b1A2LowCutoff_le_thirdOrderBound x y
        · exact norm_b1A2LocalRieszDx_middle hμ hD
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_partialX_b1A2LowCutoff_le_thirdOrderBound x y
        · exact norm_b1A2LocalRieszDxx_middle hμ hD
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_b1A2LowCutoff_le_one x y
        · exact norm_b1A2LocalRieszDxxx_middle hμ hD
    _ = b1A2LowModelZeroPureTransitionThirdBound := by
      unfold b1A2LowModelZeroPureTransitionThirdBound
      dsimp [K]
      ring

lemma norm_partialYYY_b1A2LowModelZero_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖partialY (partialY (partialY (b1A2LowModelZero μ))) x y‖ ≤
      b1A2LowModelZeroPureTransitionThirdBound := by
  obtain ⟨_hxxx, hyyy, _hxxy, _hxyy⟩ := b1A2LowModelZero_third_product_formulas hμ
  rw [hyyy]
  let K := b1A2LowCutoffThirdOrderBound
  have hK : 0 ≤ K := b1A2LowCutoffThirdOrderBound_nonneg
  calc
    _ ≤ ‖partialY (partialY (partialY b1A2LowCutoff)) x y *
          (2 * b1A2LocalRiesz μ x y)‖ +
        ‖3 * partialY (partialY b1A2LowCutoff) x y *
          (2 * b1A2LocalRieszDy μ x y)‖ +
        ‖3 * partialY b1A2LowCutoff x y * (2 * b1A2LocalRieszDyy μ x y)‖ +
        ‖b1A2LowCutoff x y * (2 * b1A2LocalRieszDyyy μ x y)‖ := by
      linarith [norm_add_le
        (partialY (partialY (partialY b1A2LowCutoff)) x y * (2 * b1A2LocalRiesz μ x y) +
          3 * partialY (partialY b1A2LowCutoff) x y * (2 * b1A2LocalRieszDy μ x y) +
          3 * partialY b1A2LowCutoff x y * (2 * b1A2LocalRieszDyy μ x y))
        (b1A2LowCutoff x y * (2 * b1A2LocalRieszDyyy μ x y)),
        norm_add_le
        (partialY (partialY (partialY b1A2LowCutoff)) x y * (2 * b1A2LocalRiesz μ x y) +
          3 * partialY (partialY b1A2LowCutoff) x y * (2 * b1A2LocalRieszDy μ x y))
        (3 * partialY b1A2LowCutoff x y * (2 * b1A2LocalRieszDyy μ x y)),
        norm_add_le
        (partialY (partialY (partialY b1A2LowCutoff)) x y * (2 * b1A2LocalRiesz μ x y))
        (3 * partialY (partialY b1A2LowCutoff) x y * (2 * b1A2LocalRieszDy μ x y))]
    _ ≤ K * (2 * 1) + (3 * K) * (2 * (32 * (2 * Real.pi))) +
        (3 * K) * (2 * (160 * (2 * Real.pi) ^ 2)) +
        1 * (2 * (202880 * (2 * Real.pi) ^ 3)) := by
      apply add_le_add
      apply add_le_add
      apply add_le_add
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_partialYYY_b1A2LowCutoff_le_thirdOrderBound x y
        · exact norm_b1A2LocalRiesz_le_one hμ x y
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_partialYY_b1A2LowCutoff_le_thirdOrderBound x y
        · exact norm_b1A2LocalRieszDy_middle hμ hD
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_partialY_b1A2LowCutoff_le_thirdOrderBound x y
        · exact norm_b1A2LocalRieszDyy_middle hμ hD
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_b1A2LowCutoff_le_one x y
        · exact norm_b1A2LocalRieszDyyy_middle hμ hD
    _ = b1A2LowModelZeroPureTransitionThirdBound := by
      unfold b1A2LowModelZeroPureTransitionThirdBound
      dsimp [K]
      ring

private lemma norm_sum6_le (a b c d e f : ℂ) :
    ‖a + b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  linarith [norm_add_le (a + b + c + d + e) f, norm_add_le (a + b + c + d) e,
    norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]

lemma norm_partialYXX_b1A2LowModelZero_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖partialY (partialX (partialX (b1A2LowModelZero μ))) x y‖ ≤
      b1A2LowModelZeroMixedTransitionThirdBound := by
  obtain ⟨_hxxx, _hyyy, hxxy, _hxyy⟩ := b1A2LowModelZero_third_product_formulas hμ
  rw [hxxy]
  let K := b1A2LowCutoffThirdOrderBound
  have hK : 0 ≤ K := b1A2LowCutoffThirdOrderBound_nonneg
  calc
    _ ≤ ‖partialY (partialX (partialX b1A2LowCutoff)) x y *
          (2 * b1A2LocalRiesz μ x y)‖ +
        ‖partialX (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRieszDy μ x y)‖ +
        ‖2 * partialY (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRieszDx μ x y)‖ +
        ‖2 * partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDxy μ x y)‖ +
        ‖partialY b1A2LowCutoff x y * (2 * b1A2LocalRieszDxx μ x y)‖ +
        ‖b1A2LowCutoff x y * (2 * b1A2LocalRieszDxxy μ x y)‖ :=
      norm_sum6_le _ _ _ _ _ _
    _ ≤ K * (2 * 1) + K * (2 * (32 * (2 * Real.pi))) +
        (2 * K) * (2 * (32 * (2 * Real.pi))) +
        (2 * K) * (2 * (192 * (2 * Real.pi) ^ 2)) +
        K * (2 * (160 * (2 * Real.pi) ^ 2)) +
        1 * (2 * (265216 * (2 * Real.pi) ^ 3)) := by
      apply add_le_add
      apply add_le_add
      apply add_le_add
      apply add_le_add
      apply add_le_add
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_partialXXY_b1A2LowCutoff_le_thirdOrderBound x y
        · exact norm_b1A2LocalRiesz_le_one hμ x y
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_partialXX_b1A2LowCutoff_le_thirdOrderBound x y
        · exact norm_b1A2LocalRieszDy_middle hμ hD
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_partialXY_b1A2LowCutoff_le_thirdOrderBound x y
        · exact norm_b1A2LocalRieszDx_middle hμ hD
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_partialX_b1A2LowCutoff_le_thirdOrderBound x y
        · exact norm_b1A2LocalRieszDxy_middle hμ hD
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_partialY_b1A2LowCutoff_le_thirdOrderBound x y
        · exact norm_b1A2LocalRieszDxx_middle hμ hD
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_b1A2LowCutoff_le_one x y
        · exact norm_b1A2LocalRieszDxxy_middle hμ hD
    _ = b1A2LowModelZeroMixedTransitionThirdBound := by
      unfold b1A2LowModelZeroMixedTransitionThirdBound
      dsimp [K]
      ring

lemma norm_partialXYY_b1A2LowModelZero_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖partialX (partialY (partialY (b1A2LowModelZero μ))) x y‖ ≤
      b1A2LowModelZeroMixedTransitionThirdBound := by
  obtain ⟨_hxxx, _hyyy, _hxxy, hxyy⟩ := b1A2LowModelZero_third_product_formulas hμ
  rw [hxyy]
  let K := b1A2LowCutoffThirdOrderBound
  have hK : 0 ≤ K := b1A2LowCutoffThirdOrderBound_nonneg
  calc
    _ ≤ ‖partialX (partialY (partialY b1A2LowCutoff)) x y *
          (2 * b1A2LocalRiesz μ x y)‖ +
        ‖partialY (partialY b1A2LowCutoff) x y * (2 * b1A2LocalRieszDx μ x y)‖ +
        ‖2 * partialX (partialY b1A2LowCutoff) x y * (2 * b1A2LocalRieszDy μ x y)‖ +
        ‖2 * partialY b1A2LowCutoff x y * (2 * b1A2LocalRieszDxy μ x y)‖ +
        ‖partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDyy μ x y)‖ +
        ‖b1A2LowCutoff x y * (2 * b1A2LocalRieszDxyy μ x y)‖ :=
      norm_sum6_le _ _ _ _ _ _
    _ ≤ K * (2 * 1) + K * (2 * (32 * (2 * Real.pi))) +
        (2 * K) * (2 * (32 * (2 * Real.pi))) +
        (2 * K) * (2 * (192 * (2 * Real.pi) ^ 2)) +
        K * (2 * (160 * (2 * Real.pi) ^ 2)) +
        1 * (2 * (265216 * (2 * Real.pi) ^ 3)) := by
      apply add_le_add
      apply add_le_add
      apply add_le_add
      apply add_le_add
      apply add_le_add
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_partialXYY_b1A2LowCutoff_le_thirdOrderBound x y
        · exact norm_b1A2LocalRiesz_le_one hμ x y
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_partialYY_b1A2LowCutoff_le_thirdOrderBound x y
        · exact norm_b1A2LocalRieszDx_middle hμ hD
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · rw [Product.partialXY_comm contDiff_b1A2LowCutoff]
          exact norm_partialXY_b1A2LowCutoff_le_thirdOrderBound x y
        · exact norm_b1A2LocalRieszDy_middle hμ hD
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_partialY_b1A2LowCutoff_le_thirdOrderBound x y
        · exact norm_b1A2LocalRieszDxy_middle hμ hD
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_partialX_b1A2LowCutoff_le_thirdOrderBound x y
        · exact norm_b1A2LocalRieszDyy_middle hμ hD
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_b1A2LowCutoff_le_one x y
        · exact norm_b1A2LocalRieszDxyy_middle hμ hD
    _ = b1A2LowModelZeroMixedTransitionThirdBound := by
      unfold b1A2LowModelZeroMixedTransitionThirdBound
      dsimp [K]
      ring

/-- Full-cell pure third-order constant: tight-core contribution plus transition. -/
noncomputable def b1A2LowModelZeroCellThirdPureBound : ℝ :=
  26 * (2 * Real.pi) ^ 3 + b1A2LowModelZeroPureTransitionThirdBound

/-- Full-cell mixed third-order constant: tight-core contribution plus transition. -/
noncomputable def b1A2LowModelZeroCellThirdMixedBound : ℝ :=
  19 * (2 * Real.pi) ^ 3 + b1A2LowModelZeroMixedTransitionThirdBound

lemma b1A2LowModelZeroCellThirdPureBound_nonneg :
    0 ≤ b1A2LowModelZeroCellThirdPureBound := by
  unfold b1A2LowModelZeroCellThirdPureBound
  have hp : 0 ≤ (2 * Real.pi) ^ 3 := by positivity
  exact add_nonneg (by positivity) b1A2LowModelZeroPureTransitionThirdBound_nonneg

lemma b1A2LowModelZeroCellThirdMixedBound_nonneg :
    0 ≤ b1A2LowModelZeroCellThirdMixedBound := by
  unfold b1A2LowModelZeroCellThirdMixedBound
  have hp : 0 ≤ (2 * Real.pi) ^ 3 := by positivity
  exact add_nonneg (by positivity) b1A2LowModelZeroMixedTransitionThirdBound_nonneg

/-- **Mass-uniform third-order symbol estimates for the literal zero model on
its full fundamental cell.**  The three cutoff regions are handled separately.
-/
theorem b1A2LowModelZero_cubic_angular_cell {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 *
        ‖partialX (partialX (partialX (b1A2LowModelZero μ))) x y‖ ≤
      b1A2LowModelZeroCellThirdPureBound ∧
    (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 *
        ‖partialY (partialY (partialY (b1A2LowModelZero μ))) x y‖ ≤
      b1A2LowModelZeroCellThirdPureBound ∧
    (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 *
        ‖partialY (partialX (partialX (b1A2LowModelZero μ))) x y‖ ≤
      b1A2LowModelZeroCellThirdMixedBound ∧
    (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 *
        ‖partialX (partialY (partialY (b1A2LowModelZero μ))) x y‖ ≤
      b1A2LowModelZeroCellThirdMixedBound := by
  have hp3 : 0 ≤ (2 * Real.pi) ^ 3 := by positivity
  have hx2 : x ^ 2 ≤ (1 / 4 : ℝ) := by
    have hprod : 0 ≤ (1 / 2 - |x|) * (1 / 2 + |x|) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [sq_abs x]
  have hy2 : y ^ 2 ≤ (1 / 4 : ℝ) := by
    have hprod : 0 ≤ (1 / 2 - |y|) * (1 / 2 + |y|) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [sq_abs y]
  have hq1 : x ^ 2 + y ^ 2 ≤ 1 := by linarith
  have hr1 : Real.sqrt (x ^ 2 + y ^ 2) ≤ 1 := Real.sqrt_le_one.2 hq1
  have hr3 : (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr1 3
      _ = 1 := one_pow _
  by_cases hc : b1A2LowCutoffRho x y < (1 / 16 : ℝ)
  · obtain ⟨hxxx, hyyy, hxxy, hxyy⟩ := b1A2LowModelZero_cubic_angular_core hμ hx hy hc
    refine ⟨hxxx.trans ?_, hyyy.trans ?_, hxxy.trans ?_, hxyy.trans ?_⟩
    · exact le_add_of_nonneg_right b1A2LowModelZeroPureTransitionThirdBound_nonneg
    · exact le_add_of_nonneg_right b1A2LowModelZeroPureTransitionThirdBound_nonneg
    · exact le_add_of_nonneg_right b1A2LowModelZeroMixedTransitionThirdBound_nonneg
    · exact le_add_of_nonneg_right b1A2LowModelZeroMixedTransitionThirdBound_nonneg
  by_cases he : (3 / 16 : ℝ) < b1A2LowCutoffRho x y
  · obtain ⟨hxxx, hyyy, hxxy, hxyy⟩ := b1A2LowModelZero_third_derivatives_exterior μ he
    rw [hxxx, hyyy, hxxy, hxyy]
    simp only [norm_zero, mul_zero]
    exact ⟨b1A2LowModelZeroCellThirdPureBound_nonneg,
      b1A2LowModelZeroCellThirdPureBound_nonneg,
      b1A2LowModelZeroCellThirdMixedBound_nonneg,
      b1A2LowModelZeroCellThirdMixedBound_nonneg⟩
  have hlo : (1 / 16 : ℝ) ≤ b1A2LowCutoffRho x y := le_of_not_gt hc
  have hhi : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ) := le_of_not_gt he
  have hD := b1A2LocalDenominator_middle_lower hμ hx hy hlo hhi
  have corePure : 0 ≤ 26 * (2 * Real.pi) ^ 3 := by positivity
  have coreMixed : 0 ≤ 19 * (2 * Real.pi) ^ 3 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ ‖partialX (partialX (partialX (b1A2LowModelZero μ))) x y‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hr3
          (norm_nonneg (partialX (partialX (partialX (b1A2LowModelZero μ))) x y))
      _ ≤ b1A2LowModelZeroPureTransitionThirdBound :=
        norm_partialXXX_b1A2LowModelZero_middle hμ hD
      _ ≤ 26 * (2 * Real.pi) ^ 3 + b1A2LowModelZeroPureTransitionThirdBound :=
        le_add_of_nonneg_left corePure
  · calc
      _ ≤ ‖partialY (partialY (partialY (b1A2LowModelZero μ))) x y‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hr3
          (norm_nonneg (partialY (partialY (partialY (b1A2LowModelZero μ))) x y))
      _ ≤ b1A2LowModelZeroPureTransitionThirdBound :=
        norm_partialYYY_b1A2LowModelZero_middle hμ hD
      _ ≤ 26 * (2 * Real.pi) ^ 3 + b1A2LowModelZeroPureTransitionThirdBound :=
        le_add_of_nonneg_left corePure
  · calc
      _ ≤ ‖partialY (partialX (partialX (b1A2LowModelZero μ))) x y‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hr3
          (norm_nonneg (partialY (partialX (partialX (b1A2LowModelZero μ))) x y))
      _ ≤ b1A2LowModelZeroMixedTransitionThirdBound :=
        norm_partialYXX_b1A2LowModelZero_middle hμ hD
      _ ≤ 19 * (2 * Real.pi) ^ 3 + b1A2LowModelZeroMixedTransitionThirdBound :=
        le_add_of_nonneg_left coreMixed
  · calc
      _ ≤ ‖partialX (partialY (partialY (b1A2LowModelZero μ))) x y‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hr3
          (norm_nonneg (partialX (partialY (partialY (b1A2LowModelZero μ))) x y))
      _ ≤ b1A2LowModelZeroMixedTransitionThirdBound :=
        norm_partialXYY_b1A2LowModelZero_middle hμ hD
      _ ≤ 19 * (2 * Real.pi) ^ 3 + b1A2LowModelZeroMixedTransitionThirdBound :=
        le_add_of_nonneg_left coreMixed

end
end SquareIce.MassiveMultiplier
