import SquareIce.Analysis.Reversible.ReversibleResolventConvexity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Reversible height/resolvent identities

This module contains the deterministic operator and geometric-time algebra used
in Appendix B.  It does not assume a spectral measure, independence of height
observables, or a logarithmic height estimate.  All quadratic forms are real
parts of the canonical complex inner product.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.Analysis.ReversibleHeightResolvent

open SquareIce SquareIce.InfiniteVolume
open SquareIce.Analysis.DissipativeSkewPair

noncomputable section

/-- The ratio in the simple-walk Neumann series at mass `lambda`. -/
def geometricRatio (lambda : ℝ) : ℝ := 2 / (lambda + 2)

lemma geometricRatio_pos {lambda : ℝ} (hlambda : 0 < lambda) :
    0 < geometricRatio lambda := by
  unfold geometricRatio
  positivity

lemma geometricRatio_lt_one {lambda : ℝ} (hlambda : 0 < lambda) :
    geometricRatio lambda < 1 := by
  rw [geometricRatio, div_lt_one (by positivity)]
  linarith

lemma one_sub_geometricRatio {lambda : ℝ} (hlambda : 0 < lambda) :
    1 - geometricRatio lambda = lambda / (lambda + 2) := by
  rw [geometricRatio]
  field_simp
  ring

lemma geometricRatio_ne_zero {lambda : ℝ} (hlambda : 0 < lambda) :
    geometricRatio lambda ≠ 0 := ne_of_gt (geometricRatio_pos hlambda)

/-- Quadratic growth gives absolute convergence against a nonnegative
geometric weight.  No sign assumption on `v` is made. -/
theorem summable_geometric_mul_of_sq_bound {r : ℝ} {v : ℕ → ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hv : ∀ n, |v n| ≤ (n : ℝ) ^ 2) :
    Summable (fun n => r ^ n * v n) := by
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  apply Summable.of_norm_bounded
    (summable_pow_mul_geometric_of_norm_lt_one 2 hnorm)
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0]
  calc
    r ^ n * |v n| ≤ r ^ n * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (hv n) (pow_nonneg hr0 n)
    _ = (n : ℝ) ^ 2 * r ^ n := mul_comm _ _

/-- Absolute convergence of the once-shifted weighted sequence. -/
theorem summable_geometric_mul_succ_of_sq_bound {r : ℝ} {v : ℕ → ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hv : ∀ n, |v n| ≤ (n : ℝ) ^ 2) :
    Summable (fun n => r ^ n * v (n + 1)) := by
  have hs := summable_geometric_mul_of_sq_bound hr0.le hr1 hv
  have hshift : Summable (fun n => r ^ (n + 1) * v (n + 1)) := by
    exact (summable_nat_add_iff 1).2 hs
  have hs' := hshift.mul_left r⁻¹
  apply hs'.congr
  intro n
  field_simp [ne_of_gt hr0]
  ring

/-- Absolute convergence of the weighted increment sequence. -/
theorem summable_geometric_mul_increment_of_sq_bound {r : ℝ} {v : ℕ → ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hv : ∀ n, |v n| ≤ (n : ℝ) ^ 2) :
    Summable (fun n => r ^ n * (v (n + 1) - v n)) := by
  have hsucc := summable_geometric_mul_succ_of_sq_bound hr0 hr1 hv
  have hs := summable_geometric_mul_of_sq_bound hr0.le hr1 hv
  apply (hsucc.sub hs).congr
  intro n
  ring

/-- The geometric-time telescoping identity, including the boundary term at
zero.  The displayed form makes the convention `r ^ n * v n` explicit. -/
theorem geometric_increment_tsum {r : ℝ} {v : ℕ → ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hv : ∀ n, |v n| ≤ (n : ℝ) ^ 2) :
    r * ∑' n, r ^ n * (v (n + 1) - v n) =
      (1 - r) * (∑' n, r ^ n * v n) - v 0 := by
  let w : ℕ → ℝ := fun n => r ^ n * v n
  let u : ℕ → ℝ := fun n => r ^ n * v (n + 1)
  have hw : Summable w := summable_geometric_mul_of_sq_bound hr0.le hr1 hv
  have hu : Summable u := summable_geometric_mul_succ_of_sq_bound hr0 hr1 hv
  have hshift : Summable (fun n => w (n + 1)) := (summable_nat_add_iff 1).2 hw
  have hshift_eq : ∑' n, w (n + 1) = (∑' n, w n) - w 0 := by
    have h := hw.tsum_eq_zero_add
    dsimp only [w] at h ⊢
    linarith
  have hshift_r : ∑' n, w (n + 1) = r * ∑' n, u n := by
    rw [← hu.tsum_mul_left r]
    apply tsum_congr
    intro n
    dsimp only [w, u]
    rw [pow_succ]
    ring
  have hdiff : ∑' n, r ^ n * (v (n + 1) - v n) =
      (∑' n, u n) - ∑' n, w n := by
    rw [← hu.tsum_sub hw]
    apply tsum_congr
    intro n
    dsimp only [u, w]
    ring
  rw [hdiff]
  have hu_eq : (∑' n, u n) = r⁻¹ * (∑' n, w (n + 1)) := by
    rw [hshift_r]
    field_simp [ne_of_gt hr0]
  rw [hu_eq, hshift_eq]
  dsimp only [w]
  simp only [pow_zero, one_mul]
  field_simp [ne_of_gt hr0]
  ring

/-- Geometric-time telescoping when the initial value is zero. -/
theorem geometric_increment_tsum_of_zero {r : ℝ} {v : ℕ → ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hv : ∀ n, |v n| ≤ (n : ℝ) ^ 2)
    (hv0 : v 0 = 0) :
    r * ∑' n, r ^ n * (v (n + 1) - v n) =
      (1 - r) * ∑' n, r ^ n * v n := by
  rw [geometric_increment_tsum hr0 hr1 hv, hv0, sub_zero]

/-- Midpoint parallelogram identity for the canonical reversible dual energy.
The hypothesis is exactly invariance under `T`; no cross covariance is
assumed to be nonnegative or to vanish. -/
theorem hMinusEnergy_half_add_of_invariant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : DissipativeSkewPair E) {lambda : ℝ} (hlambda : 0 < lambda)
    (T : E →L[ℂ] E)
    (hT : ∀ g, P.hMinusEnergy hlambda (T g) = P.hMinusEnergy hlambda g)
    (f : E) :
    P.hMinusEnergy hlambda (((1 / 2 : ℝ) : ℂ) • (f + T f)) =
      P.hMinusEnergy hlambda f -
        (1 / 4 : ℝ) * P.hMinusEnergy hlambda (f - T f) := by
  have hadd := P.hMinusEnergy_add hlambda f (T f)
  have hsub := P.hMinusEnergy_sub hlambda f (T f)
  rw [hT f] at hadd hsub
  rw [P.hMinusEnergy_real_smul]
  rw [hadd]
  let x := re ⟪f, (P.hEquiv hlambda).symm (T f)⟫_ℂ
  change (1 / 2 : ℝ) ^ 2 *
      (P.hMinusEnergy hlambda f + 2 * x + P.hMinusEnergy hlambda f) = _
  change P.hMinusEnergy hlambda (f - T f) =
    P.hMinusEnergy hlambda f - 2 * x + P.hMinusEnergy hlambda f at hsub
  rw [hsub]
  ring


/-- The reversible resolvent applied to a vector is the simple-walk Neumann
series.  `M` is the one-step lattice average and `P.S = 2 (M - I)` pointwise. -/
theorem dualResolvent_apply_eq_geometric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : DissipativeSkewPair E) (M : E →L[ℂ] E)
    {lambda : ℝ} (hlambda : 0 < lambda) (hM : ‖M‖ ≤ 1)
    (hS : ∀ v, P.S v = (2 : ℂ) • (M v - v)) (f : E) :
    P.dualResolvent lambda f = ((lambda + 2 : ℝ) : ℂ)⁻¹ •
      (∑' n : ℕ, (((geometricRatio lambda : ℝ) : ℂ) • M) ^ n) f := by
  let r : ℝ := geometricRatio lambda
  let A : E →L[ℂ] E := (r : ℂ) • M
  let X : E →L[ℂ] E := ∑' n : ℕ, A ^ n
  have hr0 : 0 ≤ r := (geometricRatio_pos hlambda).le
  have hr1 : r < 1 := geometricRatio_lt_one hlambda
  have hrcast : ‖(r : ℂ)‖ ≤ r := by
    simp [abs_of_nonneg hr0]
  have hA : ‖A‖ < 1 := by
    calc
      ‖A‖ ≤ ‖(r : ℂ)‖ * ‖M‖ := norm_smul_le _ _
      _ ≤ r * 1 := mul_le_mul hrcast hM (norm_nonneg _) (by positivity)
      _ = r := mul_one r
      _ < 1 := hr1
  have hAX : (1 - A) * X = 1 := by
    exact mul_neg_geom_series A hA
  have hAXf : (1 - A) (X f) = f := by
    have h := congrArg (fun L : E →L[ℂ] E => L f) hAX
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
  have hr : ((lambda + 2 : ℝ) : ℂ) * (r : ℂ) = 2 := by
    rw [← Complex.ofReal_mul]
    apply congrArg (fun x : ℝ => (x : ℂ))
    dsimp only [r, geometricRatio]
    field_simp [ne_of_gt (show 0 < lambda + 2 by positivity)]
    norm_num
  have hH : P.H lambda = ((lambda + 2 : ℝ) : ℂ) • (1 - A) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [H, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, one_apply_eq_self]
    rw [hS v]
    change (lambda : ℂ) • v - (2 : ℂ) • (M v - v) =
      ((lambda + 2 : ℝ) : ℂ) • (v - (r : ℂ) • M v)
    calc
      (lambda : ℂ) • v - (2 : ℂ) • (M v - v) =
          ((lambda + 2 : ℝ) : ℂ) • v - (2 : ℂ) • M v := by
            push_cast
            module
      _ = ((lambda + 2 : ℝ) : ℂ) • v -
          (((lambda + 2 : ℝ) : ℂ) * (r : ℂ)) • M v := by rw [hr]
      _ = ((lambda + 2 : ℝ) : ℂ) • (v - (r : ℂ) • M v) := by module
  have hc : ((lambda + 2 : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < lambda + 2 by positivity))
  have hY : P.H lambda (((lambda + 2 : ℝ) : ℂ)⁻¹ • X f) = f := by
    rw [hH]
    simp only [smul_apply, map_smul, smul_smul, hAXf]
    rw [inv_mul_cancel₀ hc, one_smul]
  change P.dualResolvent lambda f = ((lambda + 2 : ℝ) : ℂ)⁻¹ • X f
  rw [P.dualResolvent_eq_hInverse hlambda]
  apply (P.H_bijective hlambda).1
  change P.H lambda ((P.hEquiv hlambda).symm f) = _
  rw [P.H_apply_inverse hlambda f]
  exact hY.symm


/-- The real covariance coefficients in the Neumann expansion form an
absolutely summable real series. -/
theorem summable_geometric_covariance
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : E →L[ℂ] E) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hM : ‖M‖ ≤ 1) (f : E) :
    Summable (fun n : ℕ => r ^ n * re ⟪f, (M ^ n) f⟫_ℂ) := by
  let A : E →L[ℂ] E := (r : ℂ) • M
  have hrcast : ‖(r : ℂ)‖ ≤ r := by
    simp [abs_of_nonneg hr0]
  have hA : ‖A‖ < 1 := by
    calc
      ‖A‖ ≤ ‖(r : ℂ)‖ * ‖M‖ := norm_smul_le _ _
      _ ≤ r * 1 := mul_le_mul hrcast hM (norm_nonneg _) (by positivity)
      _ = r := mul_one r
      _ < 1 := hr1
  have hsA : Summable (fun n : ℕ => A ^ n) := summable_geometric_of_norm_lt_one hA
  have hsv : Summable (fun n : ℕ => (A ^ n) f) :=
    (ContinuousLinearMap.apply ℂ E f).summable hsA
  have hsInner : Summable (fun n : ℕ => ⟪f, (A ^ n) f⟫_ℂ) :=
    (innerSL ℂ f).summable hsv
  have hsReal := Complex.reCLM.summable hsInner
  apply hsReal.congr
  intro n
  change re ⟪f, (A ^ n) f⟫_ℂ = r ^ n * re ⟪f, (M ^ n) f⟫_ℂ
  rw [show A ^ n = (r : ℂ) ^ n • M ^ n from smul_pow (r : ℂ) M n]
  simp only [smul_apply, inner_smul_right]
  rw [← Complex.ofReal_pow]
  exact RCLike.re_ofReal_mul _ _

/-- Exact reversible energy as an absolutely convergent one-step covariance
series. -/
theorem dualEnergyAtMass_eq_geometric_covariance
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : DissipativeSkewPair E) (M : E →L[ℂ] E)
    {lambda : ℝ} (hlambda : 0 < lambda) (hM : ‖M‖ ≤ 1)
    (hS : ∀ v, P.S v = (2 : ℂ) • (M v - v)) (f : E) :
    P.dualEnergyAtMass f lambda = (lambda + 2)⁻¹ *
      ∑' n : ℕ, geometricRatio lambda ^ n * re ⟪f, (M ^ n) f⟫_ℂ := by
  let r : ℝ := geometricRatio lambda
  let A : E →L[ℂ] E := (r : ℂ) • M
  have hr0 : 0 ≤ r := (geometricRatio_pos hlambda).le
  have hr1 : r < 1 := geometricRatio_lt_one hlambda
  have hrcast : ‖(r : ℂ)‖ ≤ r := by simp [abs_of_nonneg hr0]
  have hA : ‖A‖ < 1 := by
    calc
      ‖A‖ ≤ ‖(r : ℂ)‖ * ‖M‖ := norm_smul_le _ _
      _ ≤ r * 1 := mul_le_mul hrcast hM (norm_nonneg _) (by positivity)
      _ = r := mul_one r
      _ < 1 := hr1
  have hsA : Summable (fun n : ℕ => A ^ n) := summable_geometric_of_norm_lt_one hA
  have hsv : Summable (fun n : ℕ => (A ^ n) f) :=
    (ContinuousLinearMap.apply ℂ E f).summable hsA
  have hsInner : Summable (fun n : ℕ => ⟪f, (A ^ n) f⟫_ℂ) :=
    (innerSL ℂ f).summable hsv
  have hX : (∑' n : ℕ, A ^ n) f = ∑' n : ℕ, (A ^ n) f :=
    (ContinuousLinearMap.apply ℂ E f).map_tsum hsA
  have hres := dualResolvent_apply_eq_geometric P M hlambda hM hS f
  change P.dualResolvent lambda f = ((lambda + 2 : ℝ) : ℂ)⁻¹ • _ at hres
  change re ⟪f, P.dualResolvent lambda f⟫_ℂ = _
  rw [hres, inner_smul_right]
  rw [← Complex.ofReal_inv]
  have hreal (z : ℂ) : re (((((lambda + 2)⁻¹ : ℝ) : ℂ)) * z) =
      (lambda + 2)⁻¹ * re z := RCLike.re_ofReal_mul _ _
  rw [hreal]
  congr 1
  change re ⟪f, (∑' n : ℕ, A ^ n) f⟫_ℂ = _
  rw [hX]
  change re ((innerSL ℂ f) (∑' n : ℕ, (A ^ n) f)) = _
  rw [(innerSL ℂ f).map_tsum hsv]
  change Complex.reCLM (∑' n : ℕ, ⟪f, (A ^ n) f⟫_ℂ) = _
  rw [Complex.reCLM.map_tsum hsInner]
  apply tsum_congr
  intro n
  change re ⟪f, (A ^ n) f⟫_ℂ = r ^ n * re ⟪f, (M ^ n) f⟫_ℂ
  rw [show A ^ n = (r : ℂ) ^ n • M ^ n from smul_pow (r : ℂ) M n]
  simp only [smul_apply, inner_smul_right]
  rw [← Complex.ofReal_pow]
  exact RCLike.re_ofReal_mul _ _


/-- The simple symmetric nearest-neighbor average on the original stationary
full-plane `L²` space. -/
noncomputable def latticeAverage (D : StationaryModel) : D.H →L[ℂ] D.H :=
  (4 : ℂ)⁻¹ • ∑ i : Axis,
    (D.translateL (step i) + D.translateL (-step i))

lemma latticeAverage_apply (D : StationaryModel) (f : D.H) :
    latticeAverage D f = (4 : ℂ)⁻¹ • ∑ i : Axis,
      (D.translateL (step i) f + D.translateL (-step i) f) := by
  simp only [latticeAverage, smul_apply,
    sum_apply, add_apply]

lemma norm_latticeAverage_apply_le (D : StationaryModel) (f : D.H) :
    ‖latticeAverage D f‖ ≤ ‖f‖ := by
  rw [latticeAverage_apply, Fin.sum_univ_two]
  have htriangle :
      ‖D.translateL (step 0) f + D.translateL (-step 0) f +
        (D.translateL (step 1) f + D.translateL (-step 1) f)‖ ≤ 4 * ‖f‖ := by
    calc
      _ ≤ ‖D.translateL (step 0) f + D.translateL (-step 0) f‖ +
          ‖D.translateL (step 1) f + D.translateL (-step 1) f‖ := norm_add_le _ _
      _ ≤ (‖D.translateL (step 0) f‖ + ‖D.translateL (-step 0) f‖) +
          (‖D.translateL (step 1) f‖ + ‖D.translateL (-step 1) f‖) :=
        add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ = 4 * ‖f‖ := by
        rw [D.norm_translateL, D.norm_translateL, D.norm_translateL, D.norm_translateL]
        ring
  calc
    ‖(4 : ℂ)⁻¹ • (D.translateL (step 0) f + D.translateL (-step 0) f +
        (D.translateL (step 1) f + D.translateL (-step 1) f))‖ =
        ‖(4 : ℂ)⁻¹‖ *
          ‖D.translateL (step 0) f + D.translateL (-step 0) f +
            (D.translateL (step 1) f + D.translateL (-step 1) f)‖ := norm_smul _ _
    _ = (1 / 4 : ℝ) *
          ‖D.translateL (step 0) f + D.translateL (-step 0) f +
            (D.translateL (step 1) f + D.translateL (-step 1) f)‖ := by norm_num [norm_inv]
    _ ≤ (1 / 4 : ℝ) * (4 * ‖f‖) :=
      mul_le_mul_of_nonneg_left htriangle (by norm_num)
    _ = ‖f‖ := by ring

lemma norm_latticeAverage_le (D : StationaryModel) : ‖latticeAverage D‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using norm_latticeAverage_apply_le D f

/-- `D.symmetricPart = 2 (P - I)` for the literal nearest-neighbor average. -/
lemma symmetricPart_eq_two_latticeAverage_sub (D : StationaryModel) (f : D.H) :
    D.symmetricPart f = (2 : ℂ) • (latticeAverage D f - f) := by
  rw [D.symmetricPart_eq_explicit]
  rw [latticeAverage_apply]
  unfold StationaryModel.explicitSymmetric
  simp only [smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, Fin.sum_univ_two]
  module

/-- The original symmetric part commutes with every spatial translation. -/
lemma symmetricPart_translate (D : StationaryModel) (z : Lattice) (f : D.H) :
    D.symmetricPart (D.translateL z f) = D.translateL z (D.symmetricPart f) := by
  rw [D.symmetricPart_eq_explicit, D.symmetricPart_eq_explicit]
  unfold StationaryModel.explicitSymmetric
  simp only [smul_apply, sum_apply, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, map_sum, map_add, map_sub, map_smul,
    D.translateL_apply_translateL]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [add_comm z]

/-- The canonical reversible resolvent commutes with every translation. -/
lemma hInverse_translate (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (z : Lattice) (f : D.H) :
    (D.dissipativeSkewPair.hEquiv hlambda).symm (D.translateL z f) =
      D.translateL z ((D.dissipativeSkewPair.hEquiv hlambda).symm f) := by
  let P := D.dissipativeSkewPair
  apply (P.H_bijective hlambda).1
  change P.H lambda ((P.hEquiv hlambda).symm (D.translateL z f)) =
    P.H lambda (D.translateL z ((P.hEquiv hlambda).symm f))
  rw [P.H_apply_inverse hlambda]
  change D.translateL z f =
    (lambda : ℂ) • D.translateL z ((P.hEquiv hlambda).symm f) -
      D.symmetricPart (D.translateL z ((P.hEquiv hlambda).symm f))
  rw [symmetricPart_translate, ← map_smul, ← map_sub]
  change _ = D.translateL z (P.H lambda ((P.hEquiv hlambda).symm f))
  rw [P.H_apply_inverse hlambda]

/-- Translation invariance of the canonical reversible dual energy. -/
lemma hMinusEnergy_translate (D : StationaryModel) {lambda : ℝ}
    (hlambda : 0 < lambda) (z : Lattice) (f : D.H) :
    D.dissipativeSkewPair.hMinusEnergy hlambda (D.translateL z f) =
      D.dissipativeSkewPair.hMinusEnergy hlambda f := by
  rw [DissipativeSkewPair.hMinusEnergy, DissipativeSkewPair.hMinusEnergy,
    hInverse_translate]
  have h := (D.translateL z).adjoint_inner_right f
    (D.translateL z ((D.dissipativeSkewPair.hEquiv hlambda).symm f))
  rw [D.adjoint_translateL, D.translateL_neg_apply] at h
  exact congrArg re h.symm

/-- Canonical parallelogram identity for one spatial translation. -/
lemma hMinusEnergy_half_add_translate (D : StationaryModel) {lambda : ℝ}
    (hlambda : 0 < lambda) (z : Lattice) (f : D.H) :
    D.dissipativeSkewPair.hMinusEnergy hlambda
      (((1 / 2 : ℝ) : ℂ) • (f + D.translateL z f)) =
      D.dissipativeSkewPair.hMinusEnergy hlambda f -
        (1 / 4 : ℝ) * D.dissipativeSkewPair.hMinusEnergy hlambda
          (f - D.translateL z f) := by
  exact hMinusEnergy_half_add_of_invariant D.dissipativeSkewPair hlambda
    (D.translateL z) (hMinusEnergy_translate D hlambda z) f

/-- Geometric resolvent expansion on the original `StationaryModel` carrier. -/
lemma stationaryModel_dualResolvent_apply_eq_geometric
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    D.dissipativeSkewPair.dualResolvent lambda f = ((lambda + 2 : ℝ) : ℂ)⁻¹ •
      (∑' n : ℕ, (((geometricRatio lambda : ℝ) : ℂ) • latticeAverage D) ^ n) f := by
  exact dualResolvent_apply_eq_geometric D.dissipativeSkewPair (latticeAverage D)
    hlambda (norm_latticeAverage_le D) (symmetricPart_eq_two_latticeAverage_sub D) f

/-- Walk-covariance expansion of the original `dualEnergyAtMass`. -/
lemma stationaryModel_dualEnergyAtMass_eq_geometric_covariance
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    D.dissipativeSkewPair.dualEnergyAtMass f lambda = (lambda + 2)⁻¹ *
      ∑' n : ℕ, geometricRatio lambda ^ n * re ⟪f, (latticeAverage D ^ n) f⟫_ℂ := by
  exact dualEnergyAtMass_eq_geometric_covariance D.dissipativeSkewPair
    (latticeAverage D) hlambda (norm_latticeAverage_le D)
    (symmetricPart_eq_two_latticeAverage_sub D) f

/-- The same expansion at positive mass for `hMinusEnergy`. -/
lemma stationaryModel_hMinusEnergy_eq_geometric_covariance
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    D.dissipativeSkewPair.hMinusEnergy hlambda f = (lambda + 2)⁻¹ *
      ∑' n : ℕ, geometricRatio lambda ^ n * re ⟪f, (latticeAverage D ^ n) f⟫_ℂ := by
  rw [← D.dissipativeSkewPair.dualEnergyAtMass_eq_hMinusEnergy hlambda f]
  exact stationaryModel_dualEnergyAtMass_eq_geometric_covariance D hlambda f


/-- Unitarity expands the quadratic form of a translated difference, with the
re-anchor sign visible in the final `T (-z)` term. -/
lemma inner_sub_translate_sq (D : StationaryModel) (z : Lattice) (f y : D.H) :
    ⟪f - D.translateL z f, y - D.translateL z y⟫_ℂ =
      ⟪f, (2 : ℂ) • y - D.translateL z y - D.translateL (-z) y⟫_ℂ := by
  have hunit := (D.translateL z).adjoint_inner_right f (D.translateL z y)
  rw [D.adjoint_translateL, D.translateL_neg_apply] at hunit
  have hadj := (D.translateL z).adjoint_inner_right f y
  rw [D.adjoint_translateL] at hadj
  simp only [inner_sub_left, inner_sub_right, inner_smul_right]
  linear_combination -hunit + hadj

/-- Resolvent energy of a translated difference, before summing the two axes. -/
lemma hMinusEnergy_sub_translate (D : StationaryModel) {lambda : ℝ}
    (hlambda : 0 < lambda) (z : Lattice) (f : D.H) :
    D.dissipativeSkewPair.hMinusEnergy hlambda (f - D.translateL z f) =
      re ⟪f, (2 : ℂ) •
          ((D.dissipativeSkewPair.hEquiv hlambda).symm f) -
        D.translateL z ((D.dissipativeSkewPair.hEquiv hlambda).symm f) -
        D.translateL (-z) ((D.dissipativeSkewPair.hEquiv hlambda).symm f)⟫_ℂ := by
  rw [DissipativeSkewPair.hMinusEnergy, map_sub, hInverse_translate]
  exact congrArg re (inner_sub_translate_sq D z f _)

/-- Exact symmetric-resolvent mass balance.  This is the source of the
`[0,1]` correction estimate; no sign assumption on cross covariances occurs. -/
lemma lambda_hMinusEnergy_add_half_translation_energies
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    lambda * D.dissipativeSkewPair.hMinusEnergy hlambda f +
        (1 / 2 : ℝ) * ∑ i : Axis,
          D.dissipativeSkewPair.hMinusEnergy hlambda
            (f - D.translateL (-step i) f) = ‖f‖ ^ 2 := by
  let P := D.dissipativeSkewPair
  let y : D.H := (P.hEquiv hlambda).symm f
  have hdiff (i : Axis) :
      P.hMinusEnergy hlambda (f - D.translateL (-step i) f) =
        re ⟪f, (2 : ℂ) • y - D.translateL (-step i) y -
          D.translateL (step i) y⟫_ℂ := by
    simpa only [neg_neg] using hMinusEnergy_sub_translate D hlambda (-step i) f
  have hspec : (lambda : ℂ) • y - D.symmetricPart y = f := by
    have h := P.H_apply_inverse hlambda f
    change P.H lambda y = f at h
    exact h
  have hA : ((2 : ℂ) • y - D.translateL (-step 0) y - D.translateL (step 0) y) +
      ((2 : ℂ) • y - D.translateL (-step 1) y - D.translateL (step 1) y) =
        -(2 : ℂ) • D.symmetricPart y := by
    rw [D.symmetricPart_eq_explicit]
    unfold StationaryModel.explicitSymmetric
    simp only [smul_apply, sub_apply, add_apply,
      ContinuousLinearMap.id_apply, Fin.sum_univ_two]
    module
  have hAre :
      re ⟪f, (2 : ℂ) • y - D.translateL (-step 0) y - D.translateL (step 0) y⟫_ℂ +
      re ⟪f, (2 : ℂ) • y - D.translateL (-step 1) y - D.translateL (step 1) y⟫_ℂ =
        -2 * re ⟪f, D.symmetricPart y⟫_ℂ := by
    calc
      _ = re ⟪f, ((2 : ℂ) • y - D.translateL (-step 0) y - D.translateL (step 0) y) +
          ((2 : ℂ) • y - D.translateL (-step 1) y - D.translateL (step 1) y)⟫_ℂ := by
        simp only [inner_add_right]
        exact (Complex.add_re _ _).symm
      _ = re ⟪f, -(2 : ℂ) • D.symmetricPart y⟫_ℂ := by rw [hA]
      _ = -2 * re ⟪f, D.symmetricPart y⟫_ℂ := by
        have h := RCLike.re_ofReal_mul (-2 : ℝ) ⟪f, D.symmetricPart y⟫_ℂ
        simp only [inner_smul_right]
        norm_num at h ⊢
  rw [Fin.sum_univ_two, hdiff 0, hdiff 1, hAre]
  change lambda * re ⟪f, y⟫_ℂ + (1 / 2 : ℝ) *
    (-2 * re ⟪f, D.symmetricPart y⟫_ℂ) = ‖f‖ ^ 2
  have hy := congrArg (fun v : D.H => re ⟪f, v⟫_ℂ) hspec
  simp only [inner_sub_right, inner_smul_right, map_sub] at hy
  have hreal (z : ℂ) : re ((lambda : ℂ) * z) = lambda * re z :=
    RCLike.re_ofReal_mul _ _
  rw [hreal] at hy
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f]
  change lambda * re ⟪f, y⟫_ℂ + (1 / 2 : ℝ) *
    (-2 * re ⟪f, D.symmetricPart y⟫_ℂ) = re ⟪f, f⟫_ℂ
  linarith

/-- One negative-step correction, including its factor `1/4`, is at most half
the squared source norm. -/
lemma quarter_hMinusEnergy_sub_neg_translate_le
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (i : Axis) (f : D.H) :
    (1 / 4 : ℝ) * D.dissipativeSkewPair.hMinusEnergy hlambda
      (f - D.translateL (-step i) f) ≤ (1 / 2 : ℝ) * ‖f‖ ^ 2 := by
  have hm := lambda_hMinusEnergy_add_half_translation_energies D hlambda f
  rw [Fin.sum_univ_two] at hm
  have hmass : 0 ≤ lambda * D.dissipativeSkewPair.hMinusEnergy hlambda f :=
    mul_nonneg hlambda.le (D.dissipativeSkewPair.hMinusEnergy_nonneg hlambda f)
  have h0 := D.dissipativeSkewPair.hMinusEnergy_nonneg hlambda
    (f - D.translateL (-step 0) f)
  have h1 := D.dissipativeSkewPair.hMinusEnergy_nonneg hlambda
    (f - D.translateL (-step 1) f)
  fin_cases i
  · change (1 / 4 : ℝ) * D.dissipativeSkewPair.hMinusEnergy hlambda
      (f - D.translateL (-step 0) f) ≤ (1 / 2 : ℝ) * ‖f‖ ^ 2
    nlinarith
  · change (1 / 4 : ℝ) * D.dissipativeSkewPair.hMinusEnergy hlambda
      (f - D.translateL (-step 1) f) ≤ (1 / 2 : ℝ) * ‖f‖ ^ 2
    nlinarith

/-- The two Appendix-B corrections together lie in `[0,1]` for two unit-norm
height increments. -/
lemma two_corrections_mem_unit_interval
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (f0 f1 : D.H) (hf0 : ‖f0‖ = 1) (hf1 : ‖f1‖ = 1) :
    (1 / 4 : ℝ) *
      (D.dissipativeSkewPair.hMinusEnergy hlambda
          (f0 - D.translateL (-step 0) f0) +
       D.dissipativeSkewPair.hMinusEnergy hlambda
          (f1 - D.translateL (-step 1) f1)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hq0 := D.dissipativeSkewPair.hMinusEnergy_nonneg hlambda
    (f0 - D.translateL (-step 0) f0)
  have hq1 := D.dissipativeSkewPair.hMinusEnergy_nonneg hlambda
    (f1 - D.translateL (-step 1) f1)
  constructor
  · exact mul_nonneg (by norm_num) (add_nonneg hq0 hq1)
  · have h0 := quarter_hMinusEnergy_sub_neg_translate_le D hlambda 0 f0
    have h1 := quarter_hMinusEnergy_sub_neg_translate_le D hlambda 1 f1
    rw [hf0] at h0
    rw [hf1] at h1
    norm_num at h0 h1 ⊢
    linarith


/-- Sign flips do not change reversible energy. -/
lemma hMinusEnergy_neg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : DissipativeSkewPair E) {lambda : ℝ} (hlambda : 0 < lambda) (f : E) :
    P.hMinusEnergy hlambda (-f) = P.hMinusEnergy hlambda f := by
  simp [DissipativeSkewPair.hMinusEnergy]

/-- From the exact lattice-covariance identity and quadratic growth to the
geometric-time second moment.  The walk expectation itself is left as `v`, so
all remaining probabilistic content is visible in the two hypotheses. -/
lemma sum_hMinusEnergy_eq_geometric_walkMoment
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (b : Axis → D.H) (v : ℕ → ℝ)
    (hv : ∀ n, |v n| ≤ (n : ℝ) ^ 2) (hv0 : v 0 = 0)
    (hcov : ∀ n, ∑ i : Axis, re ⟪b i, (latticeAverage D ^ n) (b i)⟫_ℂ =
      2 * (v (n + 1) - v n)) :
    (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (b i)) =
      (1 - geometricRatio lambda) * ∑' n : ℕ, geometricRatio lambda ^ n * v n := by
  let r := geometricRatio lambda
  have hr0 : 0 < r := geometricRatio_pos hlambda
  have hr1 : r < 1 := geometricRatio_lt_one hlambda
  have hs0 : Summable (fun n : ℕ => r ^ n *
      re ⟪b 0, (latticeAverage D ^ n) (b 0)⟫_ℂ) :=
    summable_geometric_covariance (latticeAverage D) hr0.le hr1
      (norm_latticeAverage_le D) (b 0)
  have hs1 : Summable (fun n : ℕ => r ^ n *
      re ⟪b 1, (latticeAverage D ^ n) (b 1)⟫_ℂ) :=
    summable_geometric_covariance (latticeAverage D) hr0.le hr1
      (norm_latticeAverage_le D) (b 1)
  calc
    (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (b i)) =
        D.dissipativeSkewPair.hMinusEnergy hlambda (b 0) +
          D.dissipativeSkewPair.hMinusEnergy hlambda (b 1) := Fin.sum_univ_two _
    _ = (lambda + 2)⁻¹ *
        ((∑' n : ℕ, r ^ n * re ⟪b 0, (latticeAverage D ^ n) (b 0)⟫_ℂ) +
          (∑' n : ℕ, r ^ n * re ⟪b 1, (latticeAverage D ^ n) (b 1)⟫_ℂ)) := by
      rw [stationaryModel_hMinusEnergy_eq_geometric_covariance D hlambda,
        stationaryModel_hMinusEnergy_eq_geometric_covariance D hlambda, mul_add]
    _ = (lambda + 2)⁻¹ * ∑' n : ℕ,
        (r ^ n * re ⟪b 0, (latticeAverage D ^ n) (b 0)⟫_ℂ +
         r ^ n * re ⟪b 1, (latticeAverage D ^ n) (b 1)⟫_ℂ) := by
      rw [hs0.tsum_add hs1]
    _ = (lambda + 2)⁻¹ * ∑' n : ℕ,
        2 * (r ^ n * (v (n + 1) - v n)) := by
      congr 1
      apply tsum_congr
      intro n
      have h := hcov n
      rw [Fin.sum_univ_two] at h
      calc
        _ = geometricRatio lambda ^ n *
            (re ⟪b 0, (latticeAverage D ^ n) (b 0)⟫_ℂ +
             re ⟪b 1, (latticeAverage D ^ n) (b 1)⟫_ℂ) := by ring
        _ = geometricRatio lambda ^ n * (2 * (v (n + 1) - v n)) := by rw [h]
        _ = 2 * (geometricRatio lambda ^ n * (v (n + 1) - v n)) := by ring
    _ = r * ∑' n : ℕ, r ^ n * (v (n + 1) - v n) := by
      rw [tsum_mul_left]
      have hden : lambda + 2 ≠ 0 := ne_of_gt (by positivity)
      dsimp only [r, geometricRatio]
      field_simp [hden]
    _ = (1 - r) * ∑' n : ℕ, r ^ n * v n :=
      geometric_increment_tsum_of_zero hr0 hr1 hv hv0

/-- The two signed physical drift decompositions imply the exact two-component
reversible identity with the Appendix-B directions and factor `1/4`. -/
lemma sum_phi_hMinusEnergy_eq_sources_sub_corrections
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (b : Axis → D.H)
    (hphi0 : D.phi 0 = ((1 / 2 : ℝ) : ℂ) •
      (b 1 + D.translateL (-step 0) (b 1)))
    (hphi1 : D.phi 1 = -(((1 / 2 : ℝ) : ℂ) •
      (b 0 + D.translateL (-step 1) (b 0)))) :
    (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) =
      (D.dissipativeSkewPair.hMinusEnergy hlambda (b 0) +
        D.dissipativeSkewPair.hMinusEnergy hlambda (b 1)) -
      (1 / 4 : ℝ) *
        (D.dissipativeSkewPair.hMinusEnergy hlambda
            (b 1 - D.translateL (-step 0) (b 1)) +
         D.dissipativeSkewPair.hMinusEnergy hlambda
            (b 0 - D.translateL (-step 1) (b 0))) := by
  rw [Fin.sum_univ_two, hphi0, hphi1, hMinusEnergy_neg,
    hMinusEnergy_half_add_translate D hlambda (-step 0) (b 1),
    hMinusEnergy_half_add_translate D hlambda (-step 1) (b 0)]
  ring

/-- Correction bound in the orientation induced by the signed physical drift:
`b 1` is translated by `-step 0`, while `b 0` is translated by `-step 1`. -/
lemma physical_correction_mem_unit_interval
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (b : Axis → D.H) (hb0 : ‖b 0‖ = 1) (hb1 : ‖b 1‖ = 1) :
    (1 / 4 : ℝ) *
      (D.dissipativeSkewPair.hMinusEnergy hlambda
          (b 1 - D.translateL (-step 0) (b 1)) +
       D.dissipativeSkewPair.hMinusEnergy hlambda
          (b 0 - D.translateL (-step 1) (b 0))) ∈ Set.Icc (0 : ℝ) 1 := by
  exact two_corrections_mem_unit_interval D hlambda (b 1) (b 0) hb1 hb0

/-- At augmented mass `m = 2 lambda`, the symmetric response with source
`F = -2 Phi` is exactly twice the original reversible energy.  This theorem is
for the symmetric operator only; it is not an assertion about `D.massiveResponse`
for the full nonreversible generator. -/
lemma augmentedMass_two_neg_source_hMinusEnergy
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : DissipativeSkewPair E) {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    (P.scaleSymmetric 2 (by norm_num : (0 : ℝ) ≤ 2)).hMinusEnergy
        (show 0 < 2 * lambda by positivity) (-(2 : ℂ) • V) =
      2 * P.hMinusEnergy hlambda V := by
  let P2 := P.scaleSymmetric 2 (by norm_num : (0 : ℝ) ≤ 2)
  have h2 : 0 < 2 * lambda := by positivity
  have hs := P.scaleSymmetric_hMinusEnergy (nu := 2) (lambda := lambda)
    (by norm_num) hlambda V
  have hsmul := P2.hMinusEnergy_real_smul h2 (-2 : ℝ) V
  norm_num at hsmul
  change P2.hMinusEnergy h2 (-(2 : ℂ) • V) = _
  rw [neg_smul]
  calc
    _ = 4 * P2.hMinusEnergy h2 V := hsmul
    _ = 4 * (2⁻¹ * P.hMinusEnergy hlambda V) := by rw [hs]
    _ = 2 * P.hMinusEnergy hlambda V := by ring

end

end SquareIce.Analysis.ReversibleHeightResolvent
