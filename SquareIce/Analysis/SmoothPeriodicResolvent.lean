import SquareIce.Analysis.DiscreteMikhlin3
import SquareIce.InfiniteVolume.PhaseAugmented

/-!
# Smooth periodic symbols have summable two-dimensional Fourier kernels

This module packages the explicit derivative towers of `DiscreteMikhlin3` using
Fréchet partial derivatives.  A separately one-periodic `C^∞` symbol therefore
has an absolutely summable `periodicKernel2`, without any manual third/mixed
derivative calculations.  The result is instantiated by the nondegenerate
massive nearest-neighbour walk symbol.

This is only the regular smooth periodic `ℓ¹` theorem.  It is not a singular
Mikhlin theorem and does not identify the periodic coefficients with the
time-integrated Bessel coefficients.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal
open Filter MeasureTheory Set
open Complex

namespace DiscreteMikhlin

noncomputable section

set_option maxHeartbeats 800000

/-- Fréchet partial derivative in the first coordinate. -/
def partialX (m : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => fderiv ℝ (Function.uncurry m) (x, y) (1, 0)

/-- Fréchet partial derivative in the second coordinate. -/
def partialY (m : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => fderiv ℝ (Function.uncurry m) (x, y) (0, 1)

lemma contDiff_partialX {m : ℝ → ℝ → ℂ}
    (hm : ContDiff ℝ ∞ (Function.uncurry m)) :
    ContDiff ℝ ∞ (Function.uncurry (partialX m)) := by
  have h := hm.fderiv_right (m := ∞) (by simp)
  unfold Function.uncurry partialX
  exact h.clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => ((1, 0) : ℝ × ℝ)))

lemma contDiff_partialY {m : ℝ → ℝ → ℂ}
    (hm : ContDiff ℝ ∞ (Function.uncurry m)) :
    ContDiff ℝ ∞ (Function.uncurry (partialY m)) := by
  have h := hm.fderiv_right (m := ∞) (by simp)
  unfold Function.uncurry partialY
  exact h.clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => ((0, 1) : ℝ × ℝ)))

lemma hasDerivAt_partialX {m : ℝ → ℝ → ℂ}
    (hm : Differentiable ℝ (Function.uncurry m)) (x y : ℝ) :
    HasDerivAt (fun t => m t y) (partialX m x y) x := by
  have h := (hm (x, y)).hasFDerivAt.comp_hasDerivAt x
    (hasFDerivAt_prodMk_left x y).hasDerivAt
  simpa only [Function.comp_def, Function.uncurry_apply_pair, partialX,
    ContinuousLinearMap.inl_apply, one_smul, zero_smul, add_zero] using h

lemma hasDerivAt_partialY {m : ℝ → ℝ → ℂ}
    (hm : Differentiable ℝ (Function.uncurry m)) (x y : ℝ) :
    HasDerivAt (m x) (partialY m x y) y := by
  have h := (hm (x, y)).hasFDerivAt.comp_hasDerivAt y
    (hasFDerivAt_prodMk_right x y).hasDerivAt
  simpa only [Function.comp_def, Function.uncurry_apply_pair, partialY,
    ContinuousLinearMap.inr_apply, one_smul, zero_smul, zero_add] using h

lemma partialX_eq_deriv {m : ℝ → ℝ → ℂ}
    (hm : Differentiable ℝ (Function.uncurry m)) (x y : ℝ) :
    partialX m x y = deriv (fun t => m t y) x :=
  (hasDerivAt_partialX hm x y).deriv.symm

lemma partialY_eq_deriv {m : ℝ → ℝ → ℂ}
    (hm : Differentiable ℝ (Function.uncurry m)) (x y : ℝ) :
    partialY m x y = deriv (m x) y :=
  (hasDerivAt_partialY hm x y).deriv.symm

lemma periodicX_partialX {m : ℝ → ℝ → ℂ}
    (hm : Differentiable ℝ (Function.uncurry m))
    (hp : ∀ y, Function.Periodic (fun x => m x y) 1) (y : ℝ) :
    Function.Periodic (fun x => partialX m x y) 1 := by
  have hd : Differentiable ℝ (fun x => m x y) := fun x =>
    (hasDerivAt_partialX hm x y).differentiableAt
  have hper := periodic_deriv (hp y) hd
  intro x
  change partialX m (x + 1) y = partialX m x y
  rw [partialX_eq_deriv hm, partialX_eq_deriv hm]
  exact hper x

lemma periodicY_partialX {m : ℝ → ℝ → ℂ}
    (hm : Differentiable ℝ (Function.uncurry m))
    (hp : ∀ x, Function.Periodic (m x) 1) (x : ℝ) :
    Function.Periodic (partialX m x) 1 := by
  intro y
  have hfun : (fun t => m t (y + 1)) = (fun t => m t y) := by
    funext t
    exact hp t y
  rw [partialX_eq_deriv hm, partialX_eq_deriv hm, hfun]

lemma periodicY_partialY {m : ℝ → ℝ → ℂ}
    (hm : Differentiable ℝ (Function.uncurry m))
    (hp : ∀ x, Function.Periodic (m x) 1) (x : ℝ) :
    Function.Periodic (partialY m x) 1 := by
  have hd : Differentiable ℝ (m x) := fun y =>
    (hasDerivAt_partialY hm x y).differentiableAt
  have hper := periodic_deriv (hp x) hd
  intro y
  rw [partialY_eq_deriv hm, partialY_eq_deriv hm]
  exact hper y

lemma periodicX_partialY {m : ℝ → ℝ → ℂ}
    (hm : Differentiable ℝ (Function.uncurry m))
    (hp : ∀ y, Function.Periodic (fun x => m x y) 1) (y : ℝ) :
    Function.Periodic (fun x => partialY m x y) 1 := by
  intro x
  change partialY m (x + 1) y = partialY m x y
  have hfun : m (x + 1) = m x := by
    funext t
    exact hp t x
  rw [partialY_eq_deriv hm, partialY_eq_deriv hm, hfun]


lemma continuous_left {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (y : ℝ) :
    Continuous (fun x => m x y) := by
  exact hm.comp (continuous_id.prodMk continuous_const)

lemma continuous_right {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (x : ℝ) :
    Continuous (m x) := by
  exact hm.comp (continuous_const.prodMk continuous_id)

/-- The full third/mixed derivative tower is automatic for a smooth symbol.
The two separate periodicity hypotheses are the only non-smoothness inputs. -/
theorem periodicMixedThird_of_contDiff {m : ℝ → ℝ → ℂ}
    (hm : ContDiff ℝ ∞ (Function.uncurry m))
    (hpx : ∀ y, Function.Periodic (fun x => m x y) 1)
    (hpy : ∀ x, Function.Periodic (m x) 1) :
    PeriodicMixedThird m
      (partialX m) (partialX (partialX m)) (partialX (partialX (partialX m)))
      (partialY m) (partialY (partialY m)) (partialY (partialY (partialY m)))
      (partialY (partialX (partialX (partialX m))))
      (partialY (partialY (partialX (partialX (partialX m)))))
      (partialY (partialY (partialY (partialX (partialX (partialX m)))))) := by
  have hmx1 := contDiff_partialX hm
  have hmx2 := contDiff_partialX hmx1
  have hmx3 := contDiff_partialX hmx2
  have hmy1 := contDiff_partialY hm
  have hmy2 := contDiff_partialY hmy1
  have hmy3 := contDiff_partialY hmy2
  have hmxy1 := contDiff_partialY hmx3
  have hmxy2 := contDiff_partialY hmxy1
  have hmxy3 := contDiff_partialY hmxy2
  have hdm : Differentiable ℝ (Function.uncurry m) := hm.differentiable (by simp)
  have hdx1 : Differentiable ℝ (Function.uncurry (partialX m)) :=
    hmx1.differentiable (by simp)
  have hdx2 : Differentiable ℝ (Function.uncurry (partialX (partialX m))) :=
    hmx2.differentiable (by simp)
  have hdx3 : Differentiable ℝ (Function.uncurry (partialX (partialX (partialX m)))) :=
    hmx3.differentiable (by simp)
  have hdy1 : Differentiable ℝ (Function.uncurry (partialY m)) :=
    hmy1.differentiable (by simp)
  have hdy2 : Differentiable ℝ (Function.uncurry (partialY (partialY m))) :=
    hmy2.differentiable (by simp)
  have hdxy1 : Differentiable ℝ
      (Function.uncurry (partialY (partialX (partialX (partialX m))))) :=
    hmxy1.differentiable (by simp)
  have hdxy2 : Differentiable ℝ
      (Function.uncurry (partialY (partialY (partialX (partialX (partialX m)))))) :=
    hmxy2.differentiable (by simp)
  have hpx1 := periodicX_partialX hdm hpx
  have hpx2 := periodicX_partialX hdx1 hpx1
  have hpy1 := periodicY_partialY hdm hpy
  have hpy2 := periodicY_partialY hdy1 hpy1
  have hpyx1 := periodicY_partialX hdm hpy
  have hpyx2 := periodicY_partialX hdx1 hpyx1
  have hpyx3 := periodicY_partialX hdx2 hpyx2
  have hpyxy1 := periodicY_partialY hdx3 hpyx3
  have hpyxy2 := periodicY_partialY hdxy1 hpyxy1
  exact {
    continuous_m := hm.continuous
    continuous_mx3 := hmx3.continuous
    periodic_x_m := hpx
    periodic_x_mx1 := hpx1
    periodic_x_mx2 := hpx2
    deriv_x_m := hasDerivAt_partialX hdm
    deriv_x_mx1 := hasDerivAt_partialX hdx1
    deriv_x_mx2 := hasDerivAt_partialX hdx2
    continuous_x_mx2 := continuous_left hmx2.continuous
    continuous_x_mx3 := continuous_left hmx3.continuous
    periodic_y_m := hpy
    periodic_y_my1 := hpy1
    periodic_y_my2 := hpy2
    deriv_y_m := hasDerivAt_partialY hdm
    deriv_y_my1 := hasDerivAt_partialY hdy1
    deriv_y_my2 := hasDerivAt_partialY hdy2
    continuous_y_my2 := continuous_right hmy2.continuous
    continuous_y_my3 := continuous_right hmy3.continuous
    periodic_y_mx3 := hpyx3
    periodic_y_mxy1 := hpyxy1
    periodic_y_mxy2 := hpyxy2
    deriv_y_mx3 := hasDerivAt_partialY hdx3
    deriv_y_mxy1 := hasDerivAt_partialY hdxy1
    deriv_y_mxy2 := hasDerivAt_partialY hdxy2
    continuous_y_mxy2 := continuous_right hmxy2.continuous
    continuous_y_mxy3 := continuous_right hmxy3.continuous }


/-- A continuous function of two variables has an explicit (not necessarily
constructive) norm bound on either oriented unit period rectangle. -/
lemma exists_norm_le_uIoc_uIoc {f : ℝ → ℝ → ℂ}
    (hf : Continuous (Function.uncurry f)) :
    ∃ C : ℝ, ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖f x y‖ ≤ C := by
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, ?_⟩
  intro x hx y hy
  have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := by
    simpa only [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
  have hy' : y ∈ Set.Ioc (0 : ℝ) 1 := by
    simpa only [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
  exact hC (x, y) ⟨Set.Ioc_subset_Icc_self hx', Set.Ioc_subset_Icc_self hy'⟩

/-- **Smooth separately periodic symbols have absolutely summable Fourier
kernels on `ℤ²`.**  All third and sixth-order mixed derivative bounds are
obtained from compactness; no derivative formula is left as an assumption. -/
theorem summable_periodicKernel2_contDiff {m : ℝ → ℝ → ℂ}
    (hm : ContDiff ℝ ∞ (Function.uncurry m))
    (hpx : ∀ y, Function.Periodic (fun x => m x y) 1)
    (hpy : ∀ x, Function.Periodic (m x) 1) :
    Summable (periodicKernel2 m) := by
  have hmx3 := contDiff_partialX (contDiff_partialX (contDiff_partialX hm))
  have hmy3 := contDiff_partialY (contDiff_partialY (contDiff_partialY hm))
  have hmxy3 := contDiff_partialY (contDiff_partialY (contDiff_partialY
    (contDiff_partialX (contDiff_partialX (contDiff_partialX hm)))))
  obtain ⟨Cx, hCx⟩ := exists_norm_le_uIoc_uIoc hmx3.continuous
  obtain ⟨Cy, hCy⟩ := exists_norm_le_uIoc_uIoc hmy3.continuous
  obtain ⟨Cxy, hCxy⟩ := exists_norm_le_uIoc_uIoc hmxy3.continuous
  exact summable_periodicKernel2 (periodicMixedThird_of_contDiff hm hpx hpy)
    Cx Cy Cxy hCx hCy hCxy

/-- The corresponding uniform finite-convolution estimate for a smooth
separately periodic symbol. -/
theorem norm_finiteKernelConvolution_periodicKernel2_contDiff_le
    {m : ℝ → ℝ → ℂ}
    (hm : ContDiff ℝ ∞ (Function.uncurry m))
    (hpx : ∀ y, Function.Periodic (fun x => m x y) 1)
    (hpy : ∀ x, Function.Periodic (m x) 1)
    (f : (Fin 2 → ℤ) → ℂ) (s : Finset (Fin 2 → ℤ)) (n : Fin 2 → ℤ) :
    ‖finiteKernelConvolution (periodicKernel2 m) f s n‖ ≤
      (∑' k, ‖periodicKernel2 m k‖) * ∑ j ∈ s, ‖f j‖ :=
  norm_finiteKernelConvolution_le (summable_periodicKernel2_contDiff hm hpx hpy) f s n

end

end DiscreteMikhlin

namespace SquareIce.MassiveHeat

open DiscreteMikhlin InfiniteVolume InfiniteVolume.PhaseAugmented

noncomputable section

/-- The nondegenerate symbol of the rate-four nearest-neighbour walk with mass
`μ`, in the Fourier variables `2πx` and `2πy`. -/
def massiveWalkPeriodicDenominator (μ x y : ℝ) : ℝ :=
  μ + 4 - 2 * Real.cos (2 * Real.pi * x) - 2 * Real.cos (2 * Real.pi * y)

/-- The smooth periodic resolvent symbol as a complex-valued multiplier. -/
def massiveWalkPeriodicSymbol (μ : ℝ) : ℝ → ℝ → ℂ :=
  fun x y => (massiveWalkPeriodicDenominator μ x y : ℂ)⁻¹

lemma massiveWalkPeriodicDenominator_pos {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    0 < massiveWalkPeriodicDenominator μ x y := by
  have hx := Real.cos_le_one (2 * Real.pi * x)
  have hy := Real.cos_le_one (2 * Real.pi * y)
  unfold massiveWalkPeriodicDenominator
  linarith

lemma contDiff_massiveWalkPeriodicSymbol {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (massiveWalkPeriodicSymbol μ)) := by
  unfold massiveWalkPeriodicSymbol Function.uncurry
  apply ContDiff.inv
  · unfold massiveWalkPeriodicDenominator
    apply ofRealCLM.contDiff.comp
    have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos (2 * Real.pi * p.1)) :=
      Real.contDiff_cos.comp (by fun_prop)
    have hy : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos (2 * Real.pi * p.2)) :=
      Real.contDiff_cos.comp (by fun_prop)
    exact ((contDiff_const.add contDiff_const).sub
      (contDiff_const.mul hx)).sub (contDiff_const.mul hy)
  · rintro ⟨x, y⟩
    exact Complex.ofReal_ne_zero.mpr
      (ne_of_gt (massiveWalkPeriodicDenominator_pos hμ x y))

lemma periodic_x_massiveWalkPeriodicSymbol (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => massiveWalkPeriodicSymbol μ x y) 1 := by
  intro x
  unfold massiveWalkPeriodicSymbol massiveWalkPeriodicDenominator
  dsimp only
  have hx : Real.cos (2 * Real.pi * (x + 1)) = Real.cos (2 * Real.pi * x) := by
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  rw [hx]

lemma periodic_y_massiveWalkPeriodicSymbol (μ : ℝ) (x : ℝ) :
    Function.Periodic (massiveWalkPeriodicSymbol μ x) 1 := by
  intro y
  unfold massiveWalkPeriodicSymbol massiveWalkPeriodicDenominator
  have hy : Real.cos (2 * Real.pi * (y + 1)) = Real.cos (2 * Real.pi * y) := by
    rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  rw [hy]

/-- The actual smooth periodic nearest-neighbour resolvent symbol has an
absolutely summable two-dimensional Fourier coefficient sequence. -/
theorem summable_periodicKernel2_massiveWalkPeriodicSymbol {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (massiveWalkPeriodicSymbol μ)) :=
  summable_periodicKernel2_contDiff (contDiff_massiveWalkPeriodicSymbol hμ)
    (periodic_x_massiveWalkPeriodicSymbol μ)
    (periodic_y_massiveWalkPeriodicSymbol μ)

/-- Every finitely truncated convolution by the actual smooth periodic
resolvent kernel is bounded by its genuine `ℓ¹` norm times the input mass. -/
theorem norm_finiteKernelConvolution_massiveWalkPeriodicSymbol_le
    {μ : ℝ} (hμ : 0 < μ)
    (f : (Fin 2 → ℤ) → ℂ) (s : Finset (Fin 2 → ℤ)) (n : Fin 2 → ℤ) :
    ‖finiteKernelConvolution (periodicKernel2 (massiveWalkPeriodicSymbol μ)) f s n‖ ≤
      (∑' k, ‖periodicKernel2 (massiveWalkPeriodicSymbol μ) k‖) *
        ∑ j ∈ s, ‖f j‖ :=
  norm_finiteKernelConvolution_periodicKernel2_contDiff_le
    (contDiff_massiveWalkPeriodicSymbol hμ)
    (periodic_x_massiveWalkPeriodicSymbol μ)
    (periodic_y_massiveWalkPeriodicSymbol μ) f s n

/-- Reindex a `(Fin 2 → ℤ)` Fourier kernel on the actual square lattice. -/
def smoothPeriodicKernel2Lattice (m : ℝ → ℝ → ℂ) : Lattice → ℂ :=
  fun z => periodicKernel2 m ((finTwoArrowEquiv ℤ).symm z)

lemma summable_smoothPeriodicKernel2Lattice {m : ℝ → ℝ → ℂ}
    (hm : ContDiff ℝ ∞ (Function.uncurry m))
    (hpx : ∀ y, Function.Periodic (fun x => m x y) 1)
    (hpy : ∀ x, Function.Periodic (m x) 1) :
    Summable (smoothPeriodicKernel2Lattice m) := by
  change Summable (fun z : ℤ × ℤ =>
    periodicKernel2 m ((finTwoArrowEquiv ℤ).symm z))
  exact (finTwoArrowEquiv ℤ).symm.summable_iff.mpr
    (summable_periodicKernel2_contDiff hm hpx hpy)

lemma tsum_norm_smoothPeriodicKernel2Lattice (m : ℝ → ℝ → ℂ) :
    (∑' z, ‖smoothPeriodicKernel2Lattice m z‖) =
      ∑' n, ‖periodicKernel2 m n‖ := by
  change (∑' z : ℤ × ℤ, ‖periodicKernel2 m ((finTwoArrowEquiv ℤ).symm z)‖) = _
  exact (finTwoArrowEquiv ℤ).symm.tsum_eq (fun n => ‖periodicKernel2 m n‖)

/-- A smooth separately periodic symbol defines a bounded convolution on
phase-augmented environment `Lp`, uniformly for every `1 ≤ p ≤ ∞`. -/
theorem norm_convolutionOperator_smoothPeriodicKernel2_contDiff_le
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℝ → ℝ → ℂ}
    (hm : ContDiff ℝ ∞ (Function.uncurry m))
    (hpx : ∀ y, Function.Periodic (fun x => m x y) 1)
    (hpy : ∀ x, Function.Periodic (m x) 1) :
    ‖convolutionOperator D p (smoothPeriodicKernel2Lattice m)‖ ≤
      ∑' n, ‖periodicKernel2 m n‖ := by
  calc
    ‖convolutionOperator D p (smoothPeriodicKernel2Lattice m)‖
        ≤ ∑' z, ‖smoothPeriodicKernel2Lattice m z‖ :=
      norm_convolutionOperator_le D p
        (summable_smoothPeriodicKernel2Lattice hm hpx hpy)
    _ = ∑' n, ‖periodicKernel2 m n‖ := tsum_norm_smoothPeriodicKernel2Lattice m

/-- The actual massive nearest-neighbour periodic symbol therefore gives a
bounded convolution on every phase-augmented environment `Lp`. -/
theorem norm_convolutionOperator_massiveWalkPeriodicSymbol_le
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D p (smoothPeriodicKernel2Lattice
      (massiveWalkPeriodicSymbol μ))‖ ≤
        ∑' n, ‖periodicKernel2 (massiveWalkPeriodicSymbol μ) n‖ :=
  norm_convolutionOperator_smoothPeriodicKernel2_contDiff_le D p
    (contDiff_massiveWalkPeriodicSymbol hμ)
    (periodic_x_massiveWalkPeriodicSymbol μ)
    (periodic_y_massiveWalkPeriodicSymbol μ)

#print axioms DiscreteMikhlin.periodicMixedThird_of_contDiff
#print axioms DiscreteMikhlin.summable_periodicKernel2_contDiff
#print axioms SquareIce.MassiveHeat.summable_periodicKernel2_massiveWalkPeriodicSymbol
#print axioms SquareIce.MassiveHeat.norm_finiteKernelConvolution_massiveWalkPeriodicSymbol_le
#print axioms SquareIce.MassiveHeat.norm_convolutionOperator_massiveWalkPeriodicSymbol_le

end

end SquareIce.MassiveHeat
