import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian
import SquareIce.Analysis.FiniteCell.CellPerturbation
import SquareIce.Probability.Estimates.Rademacher

/-!
# Deterministic algebra for the short-cutoff comparison

This module isolates steps in the proof of `celshort` which require no
probabilistic or geometric input. In particular, it does not assert the
circuit, band-oscillation, local-mixing, or cell-decay estimates of the paper.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Finset
open SquareIce.FiniteCell.Perturbation

namespace SquareIce
namespace FiniteCell
namespace ShortInterval

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
abbrev Vec := Fin 4 → ℝ

/-- The generator of the one-parameter shear group. -/
def shearGenerator : Mat :=
  ![![0, 0, 0, 0],
    ![0, 0, 0, 0],
    ![0, 2, 0, 0],
    ![-2, 0, 0, 0]]

lemma shearMatrix_eq_one_add (c : ℝ) :
    shearMatrix c = 1 + c • shearGenerator := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [shearMatrix, shearGenerator, Matrix.cons_val] <;> ring

@[simp] lemma shearGenerator_sq : shearGenerator * shearGenerator = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [shearGenerator, Fin.sum_univ_four, Matrix.cons_val]

/-- The exact second-order expansion of a gauged matrix. There is no cubic
remainder because the shear generator is nilpotent. -/
theorem conj_shearMatrix_expand (A : Mat) (c : ℝ) :
    (shearMatrix c)ᴴ * A * shearMatrix c = A +
      c • (shearGeneratorᴴ * A + A * shearGenerator) +
      c ^ 2 • (shearGeneratorᴴ * A * shearGenerator) := by
  rw [shearMatrix_eq_one_add]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, star_trivial]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
  rw [show c * c = c ^ 2 by ring]
  abel

/-- The exact expansion at a fixed datum, with separate frozen-base, linear,
and quadratic coefficients. -/
theorem gauged_dotProduct_expand (A : Mat) (c : ℝ) (x : Vec) :
    star x ⬝ᵥ (((shearMatrix c)ᴴ * A * shearMatrix c) *ᵥ x) =
      star x ⬝ᵥ (A *ᵥ x) +
      c * (star x ⬝ᵥ ((shearGeneratorᴴ * A + A * shearGenerator) *ᵥ x)) +
      c ^ 2 * (star x ⬝ᵥ ((shearGeneratorᴴ * A * shearGenerator) *ᵥ x)) := by
  rw [conj_shearMatrix_expand]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

/-- Uniform averaging of a quadratic expression. The statement is purely
algebraic and works for any nonempty finite conditional sign space. -/
theorem expect_gauged_dotProduct {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Mat) (x : Vec) (c : ι → ℝ) :
    (𝔼 ε, star x ⬝ᵥ
      (((shearMatrix (c ε))ᴴ * A * shearMatrix (c ε)) *ᵥ x)) =
      star x ⬝ᵥ (A *ᵥ x) +
      (𝔼 ε, c ε) * (star x ⬝ᵥ
        ((shearGeneratorᴴ * A + A * shearGenerator) *ᵥ x)) +
      (𝔼 ε, c ε ^ 2) *
        (star x ⬝ᵥ ((shearGeneratorᴴ * A * shearGenerator) *ᵥ x)) := by
  simp_rw [gauged_dotProduct_expand]
  rw [Finset.expect_add_distrib Finset.univ,
    Finset.expect_add_distrib Finset.univ, Fintype.expect_const,
    ← Finset.expect_mul Finset.univ, ← Finset.expect_mul Finset.univ]

/-- A centered band of new signs cancels the complete linear shear term. -/
theorem expect_band_gauged_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (A : Mat) (x : Vec) :
    (𝔼 ε : ι → Bool, star x ⬝ᵥ
      (((shearMatrix (ComponentSigns.band s a ε))ᴴ * A *
        shearMatrix (ComponentSigns.band s a ε)) *ᵥ x)) =
      star x ⬝ᵥ (A *ᵥ x) +
      ComponentSigns.energy s a *
        (star x ⬝ᵥ ((shearGeneratorᴴ * A * shearGenerator) *ᵥ x)) := by
  rw [expect_gauged_dotProduct, ComponentSigns.expect_band_zero,
    ComponentSigns.expect_band_sq]
  ring

/-- Euclidean squared norm on the two-dimensional potential datum. -/
def planeNormSq (p : Plane) : ℝ := p.1 ^ 2 + p.2 ^ 2

@[simp] lemma planeNormSq_nonneg (p : Plane) : 0 ≤ planeNormSq p := by
  unfold planeNormSq
  positivity

/-- Embed a flux vector in the last two coordinates of datum space. -/
def fluxCoord (q : Plane) : Vec := ![0, 0, q.1, q.2]

/-- The scalar normalization used before `celstart`. -/
noncomputable def normalizedDatum (s : ℝ) (p q : Plane) : Datum :=
  ((Real.sqrt s)⁻¹ • p, Real.sqrt s • q)

@[simp] lemma planeNormSq_neg_constantData_smul (t : ℝ) (p : Plane) :
    planeNormSq (-constantData 1 (t • p)) = 4 * t ^ 2 * planeNormSq p := by
  simp [planeNormSq, constantData]
  ring

lemma shearGenerator_mulVec_datumCoord (X : Datum) :
    shearGenerator *ᵥ datumCoord X = fluxCoord (-constantData 1 X.1) := by
  funext i
  fin_cases i <;>
    simp [shearGenerator, datumCoord, fluxCoord, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, constantData, Matrix.cons_val]

lemma secondOrder_datumCoord (A : Mat) (X : Datum) :
    star (datumCoord X) ⬝ᵥ
      ((shearGeneratorᴴ * A * shearGenerator) *ᵥ datumCoord X) =
      star (fluxCoord (-constantData 1 X.1)) ⬝ᵥ
        (A *ᵥ fluxCoord (-constantData 1 X.1)) := by
  rw [dotProduct_conjTranspose_mul_mul, shearGenerator_mulVec_datumCoord]

/-- The quadratic shear term involves only `A_{qq}`.  The displayed
coefficient `4/s` is exact; there is no norm-equivalence constant. -/
theorem secondOrder_normalized_le {s κ : ℝ} (hs : 0 < s)
    (A : Mat) (p q : Plane)
    (hqq : ∀ r : Plane, star (fluxCoord r) ⬝ᵥ (A *ᵥ fluxCoord r) ≤
      κ * planeNormSq r) :
    star (datumCoord (normalizedDatum s p q)) ⬝ᵥ
      ((shearGeneratorᴴ * A * shearGenerator) *ᵥ
        datumCoord (normalizedDatum s p q)) ≤
      (4 * κ / s) * planeNormSq p := by
  rw [secondOrder_datumCoord]
  calc
    star (fluxCoord (-constantData 1 (normalizedDatum s p q).1)) ⬝ᵥ
        (A *ᵥ fluxCoord (-constantData 1 (normalizedDatum s p q).1)) ≤
        κ * planeNormSq (-constantData 1 (normalizedDatum s p q).1) := hqq _
    _ = (4 * κ / s) * planeNormSq p := by
      have hsquare : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
      change κ * planeNormSq (-constantData 1 ((Real.sqrt s)⁻¹ • p)) = _
      rw [planeNormSq_neg_constantData_smul, inv_pow, hsquare]
      ring

/-- Conditional centering leaves only a second-moment response.  If the new
band has second moment at most `E₂`, its contribution at the normalized datum
is at most `4 * ν⁻¹ * E₂ / s * |p|²`, exactly the scale in `celstart`. -/
theorem expect_gauged_normalized_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {s ν E₂ : ℝ} (hs : 0 < s) (hν : 0 < ν)
    (A : Mat) (p q : Plane) (c : ι → ℝ)
    (hc : (𝔼 ε, c ε) = 0) (hc2 : (𝔼 ε, c ε ^ 2) ≤ E₂)
    (hqq : ∀ r : Plane, star (fluxCoord r) ⬝ᵥ (A *ᵥ fluxCoord r) ≤
      ν⁻¹ * planeNormSq r) :
    (𝔼 ε, star (datumCoord (normalizedDatum s p q)) ⬝ᵥ
      (((shearMatrix (c ε))ᴴ * A * shearMatrix (c ε)) *ᵥ
        datumCoord (normalizedDatum s p q))) ≤
      star (datumCoord (normalizedDatum s p q)) ⬝ᵥ
        (A *ᵥ datumCoord (normalizedDatum s p q)) +
      (4 * ν⁻¹ * E₂ / s) * planeNormSq p := by
  let x := datumCoord (normalizedDatum s p q)
  let L := star x ⬝ᵥ ((shearGeneratorᴴ * A + A * shearGenerator) *ᵥ x)
  let Q := star x ⬝ᵥ ((shearGeneratorᴴ * A * shearGenerator) *ᵥ x)
  have hQ : Q ≤ (4 * ν⁻¹ / s) * planeNormSq p := by
    exact secondOrder_normalized_le hs A p q hqq
  have hmoment : 0 ≤ (𝔼 ε, c ε ^ 2) := by
    apply Finset.expect_nonneg
    intro ε hε
    positivity
  rw [expect_gauged_dotProduct]
  change star x ⬝ᵥ (A *ᵥ x) + (𝔼 ε, c ε) * L + (𝔼 ε, c ε ^ 2) * Q ≤ _
  rw [hc, zero_mul, add_zero]
  have hνinv : 0 ≤ ν⁻¹ := inv_nonneg.mpr (le_of_lt hν)
  have hp : 0 ≤ planeNormSq p := planeNormSq_nonneg p
  have hB : 0 ≤ (4 * ν⁻¹ / s) * planeNormSq p := by positivity
  calc
    star x ⬝ᵥ (A *ᵥ x) + (𝔼 ε, c ε ^ 2) * Q ≤
        star x ⬝ᵥ (A *ᵥ x) + (𝔼 ε, c ε ^ 2) * ((4 * ν⁻¹ / s) * planeNormSq p) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hQ hmoment)
    _ ≤ star x ⬝ᵥ (A *ᵥ x) + E₂ * ((4 * ν⁻¹ / s) * planeNormSq p) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hc2 hB)
    _ = _ := by ring

/-- Old configurations and new component signs can be averaged in either
order.  This is a finite product-space model of conditional sign independence,
not an independence assertion about the underlying square-ice arrows. -/
theorem expect_old_new_band_gauged_dotProduct
    {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (a : Ω → ι → ℝ) (A : Ω → Mat) (x : Ω → Vec) :
    (𝔼 z : Ω × (ι → Bool), star (x z.1) ⬝ᵥ
      (((shearMatrix (ComponentSigns.band s (a z.1) z.2))ᴴ * A z.1 *
        shearMatrix (ComponentSigns.band s (a z.1) z.2)) *ᵥ x z.1)) =
      (𝔼 ω : Ω, (star (x ω) ⬝ᵥ (A ω *ᵥ x ω) +
        ComponentSigns.energy s (a ω) *
          (star (x ω) ⬝ᵥ
            ((shearGeneratorᴴ * A ω * shearGenerator) *ᵥ x ω)))) := by
  let F : Ω × (ι → Bool) → ℝ := fun z => star (x z.1) ⬝ᵥ
    (((shearMatrix (ComponentSigns.band s (a z.1) z.2))ᴴ * A z.1 *
      shearMatrix (ComponentSigns.band s (a z.1) z.2)) *ᵥ x z.1)
  have hprod := Finset.expect_product (Finset.univ : Finset Ω)
    (Finset.univ : Finset (ι → Bool)) F
  change (𝔼 z, F z) = _
  calc
    (𝔼 z, F z) = 𝔼 ω : Ω, 𝔼 ε : ι → Bool, F (ω, ε) := by
      simpa using hprod
    _ = _ := by
      apply Finset.expect_congr rfl
      intro ω hω
      exact expect_band_gauged_dotProduct s (a ω) (A ω) (x ω)

/-- Product-space version of the normalized response estimate.  The old cell
matrix may be arbitrary and old-dependent; the required conditional law is
exactly independent centered new signs with second moment `energy s a`. -/
theorem expect_old_new_band_gauged_normalized_le
    {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    {s ν : ℝ} (hs : 0 < s) (hν : 0 < ν)
    (band : Finset ι) (a : ι → ℝ) (A : Ω → Mat) (p q : Plane)
    (hqq : ∀ (ω : Ω) (r : Plane), star (fluxCoord r) ⬝ᵥ
      (A ω *ᵥ fluxCoord r) ≤ ν⁻¹ * planeNormSq r) :
    (𝔼 z : Ω × (ι → Bool),
      star (datumCoord (normalizedDatum s p q)) ⬝ᵥ
        (((shearMatrix (ComponentSigns.band band a z.2))ᴴ * A z.1 *
          shearMatrix (ComponentSigns.band band a z.2)) *ᵥ
            datumCoord (normalizedDatum s p q))) ≤
      (𝔼 ω : Ω, star (datumCoord (normalizedDatum s p q)) ⬝ᵥ
        (A ω *ᵥ datumCoord (normalizedDatum s p q))) +
      (4 * ν⁻¹ * ComponentSigns.energy band a / s) * planeNormSq p := by
  let F : Ω × (ι → Bool) → ℝ := fun z =>
    star (datumCoord (normalizedDatum s p q)) ⬝ᵥ
      (((shearMatrix (ComponentSigns.band band a z.2))ᴴ * A z.1 *
        shearMatrix (ComponentSigns.band band a z.2)) *ᵥ
          datumCoord (normalizedDatum s p q))
  let G : Ω → ℝ := fun ω => star (datumCoord (normalizedDatum s p q)) ⬝ᵥ
    (A ω *ᵥ datumCoord (normalizedDatum s p q))
  have hprod := Finset.expect_product (Finset.univ : Finset Ω)
    (Finset.univ : Finset (ι → Bool)) F
  change (𝔼 z, F z) ≤ (𝔼 ω, G ω) + _
  calc
    (𝔼 z, F z) = 𝔼 ω : Ω, 𝔼 ε : ι → Bool, F (ω, ε) := by
      simpa using hprod
    _ ≤ (𝔼 ω : Ω, (G ω +
        (4 * ν⁻¹ * ComponentSigns.energy band a / s) * planeNormSq p)) := by
      apply Finset.expect_le_expect
      intro ω hω
      apply expect_gauged_normalized_le hs hν (A ω) p q
        (ComponentSigns.band band a)
      · exact ComponentSigns.expect_band_zero band a
      · exact le_of_eq (ComponentSigns.expect_band_sq band a)
      · exact hqq ω
    _ = _ := by
      rw [Finset.expect_add_distrib Finset.univ, Fintype.expect_const]

/-- Exact change of normalization in the last step of `celshort`. -/
theorem discrepancy_normalization_identity (a b : ℝ) :
    2 * (a * b - 1) = 2 * b * (a + b - 2) - 2 * (b - 1) ^ 2 := by
  ring

/-- The normalization defect is controlled by the symmetric cell energy, with
no sign assumption on `a + b - 2`. -/
theorem discrepancy_normalization_le {a b E : ℝ} (hb : 0 ≤ b)
    (hE : a + b - 2 ≤ E) :
    2 * (a * b - 1) ≤ 2 * b * E := by
  rw [discrepancy_normalization_identity]
  have hsquare : 0 ≤ 2 * (b - 1) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * b by positivity)
  linarith

/-- A refined version which isolates the mixed normalization/energy error.
The remaining analytic task is precisely to estimate `|b-1| * |a+b-2|`. -/
theorem discrepancy_normalization_refined (a b : ℝ) :
    2 * (a * b - 1) ≤
      2 * (a + b - 2) + 2 * |b - 1| * |a + b - 2| := by
  rw [discrepancy_normalization_identity]
  have hmul : (b - 1) * (a + b - 2) ≤ |b - 1| * |a + b - 2| := by
    calc
      (b - 1) * (a + b - 2) ≤ |(b - 1) * (a + b - 2)| := le_abs_self _
      _ = |b - 1| * |a + b - 2| := abs_mul _ _
  have hsquare : 0 ≤ 2 * (b - 1) ^ 2 := by positivity
  nlinarith

/-- If `b ≥ 1/2`, the new scalar coefficient `s/b` differs from `s` by at
most the displayed multiple of the old normalization error. -/
theorem coefficient_change_le {s b C d : ℝ} (hs : 0 < s)
    (hb : 1 / 2 ≤ b) (hd : 0 ≤ d)
    (hb_error : |b - 1| ≤ C * (d + (Real.log s) ^ 2 / s)) :
    |s / b - s| ≤ 2 * C * (s * d + (Real.log s) ^ 2) := by
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hs0 : 0 ≤ s := le_of_lt hs
  have hB : 0 ≤ d + (Real.log s) ^ 2 / s := by positivity
  have hsb : s / b ≤ 2 * s := by
    apply (div_le_iff₀ hb0).2
    nlinarith
  have hnonneg : 0 ≤ s / b := div_nonneg hs0 hb0.le
  have hid : s / b - s = -(s / b) * (b - 1) := by
    field_simp
    ring
  rw [hid, abs_mul, abs_neg, abs_of_nonneg hnonneg]
  calc
    s / b * |b - 1| ≤ (2 * s) * (C * (d + (Real.log s) ^ 2 / s)) := by
      apply mul_le_mul hsb hb_error (abs_nonneg _) (by positivity)
    _ = 2 * C * (s * d + (Real.log s) ^ 2) := by
      field_simp

/-- Operator norm from two-sided Rayleigh-quotient bounds.  This is the
self-adjoint form of the projection/operator-norm step used in `celnewl2`. -/
theorem clm_norm_le_of_rayleigh_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    {u : ℝ} (hu : 0 ≤ u)
    (hupper : ∀ x, T.reApplyInnerSelf x ≤ u * ‖x‖ ^ 2)
    (hlower : ∀ x, -u * ‖x‖ ^ 2 ≤ T.reApplyInnerSelf x) :
    ‖T‖ ≤ u := by
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T hT]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · subst x
    simp [ContinuousLinearMap.rayleighQuotient, hu]
  · have hxnorm : 0 < ‖x‖ ^ 2 := by positivity
    rw [ContinuousLinearMap.rayleighQuotient, abs_div,
      abs_of_nonneg (sq_nonneg ‖x‖)]
    apply (div_le_iff₀ hxnorm).2
    exact abs_le.mpr ⟨by simpa [neg_mul] using hlower x, hupper x⟩

/-- The exact Loewner sandwich used after `celnewup` implies the stated
operator-norm distance.  In particular `(1+u)⁻¹ ≤ 1-u` is not needed; the
valid lower coefficient is `1 - u/(1+u)`. -/
theorem clm_norm_sub_id_le_of_sandwich
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    {u : ℝ} (hu : 0 ≤ u)
    (hupper : ∀ x, T.reApplyInnerSelf x ≤ (1 + u) * ‖x‖ ^ 2)
    (hlower : ∀ x, (1 + u)⁻¹ * ‖x‖ ^ 2 ≤ T.reApplyInnerSelf x) :
    ‖T - ContinuousLinearMap.id ℝ E‖ ≤ u := by
  let D := T - ContinuousLinearMap.id ℝ E
  have hD : (D : E →ₗ[ℝ] E).IsSymmetric := by
    exact LinearMap.IsSymmetric.sub hT LinearMap.IsSymmetric.id
  apply clm_norm_le_of_rayleigh_bounds D hD hu
  · intro x
    have h := hupper x
    have hnorm : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    dsimp [D]
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply,
      sub_apply, ContinuousLinearMap.coe_id', id_eq,
      inner_sub_left, map_sub, real_inner_self_eq_norm_sq]
    change T.reApplyInnerSelf x - ‖x‖ ^ 2 ≤ u * ‖x‖ ^ 2
    nlinarith
  · intro x
    have h := hlower x
    have hu0 : 0 < 1 + u := by linarith
    have hfrac : u / (1 + u) ≤ u := by
      apply (div_le_iff₀ hu0).2
      nlinarith [sq_nonneg u]
    have hcoef : -u ≤ (1 + u)⁻¹ - 1 := by
      have hid : (1 + u)⁻¹ - 1 = -u / (1 + u) := by
        field_simp
        ring
      rw [hid]
      simpa [neg_div] using neg_le_neg hfrac
    have hnorm : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have hscaled := mul_le_mul_of_nonneg_right hcoef hnorm
    dsimp [D]
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply,
      sub_apply, ContinuousLinearMap.coe_id', id_eq,
      inner_sub_left, map_sub, real_inner_self_eq_norm_sq]
    change -u * ‖x‖ ^ 2 ≤ T.reApplyInnerSelf x - ‖x‖ ^ 2
    nlinarith

/-- A finite weighted sum of cell matrices.  In `celnewup`, the weights are
`|Q|/|V|`, but their sum need not be normalized for the order lemmas below. -/
def convexCombination {ι n : Type*} [Fintype n] [DecidableEq n]
    (t : Finset ι) (w : ι → ℝ) (A : ι → Matrix n n ℝ) : Matrix n n ℝ :=
  ∑ i ∈ t, w i • A i

/-- Nonnegative weighted sums preserve the Loewner comparisons of every old
and new cell. -/
theorem convexCombination_posSemidef_sub
    {ι n : Type*} [Fintype n] [DecidableEq n]
    (t : Finset ι) (w : ι → ℝ) (N D : ι → Matrix n n ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i)
    (h : ∀ i ∈ t, (D i - N i).PosSemidef) :
    (convexCombination t w D - convexCombination t w N).PosSemidef := by
  have hsum : (∑ i ∈ t, w i • (D i - N i)).PosSemidef :=
    Matrix.posSemidef_sum t (fun i hi => (h i hi).smul (hw i hi))
  convert hsum using 1
  simp only [convexCombination, smul_sub]
  rw [Finset.sum_sub_distrib]

@[simp] lemma trace_convexCombination {ι n : Type*} [Fintype n] [DecidableEq n]
    (t : Finset ι) (w : ι → ℝ) (A : ι → Matrix n n ℝ) :
    (convexCombination t w A).trace = ∑ i ∈ t, w i * (A i).trace := by
  simp [convexCombination]

lemma trace_le_of_posSemidef_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (h : (B - A).PosSemidef) : A.trace ≤ B.trace := by
  have ht := h.trace_nonneg
  rw [Matrix.trace_sub] at ht
  linarith

lemma toEuclideanCLM_reApplyInnerSelf {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A).reApplyInnerSelf x =
      star x ⬝ᵥ (A *ᵥ x) := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  change RCLike.re (inner ℝ
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x) x) = _
  rw [real_inner_comm]
  simp only [Matrix.inner_toEuclideanCLM]
  rfl

/-- Matrix form of the self-adjoint Rayleigh-norm bound, using the genuine
Euclidean (`l2`) operator norm on matrices. -/
theorem matrix_l2_norm_le_of_quadratic_bounds
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsSymm) {u : ℝ} (hu : 0 ≤ u)
    (hupper : ∀ x : EuclideanSpace ℝ n,
      star x ⬝ᵥ (A *ᵥ x) ≤ u * ‖x‖ ^ 2)
    (hlower : ∀ x : EuclideanSpace ℝ n,
      -u * ‖x‖ ^ 2 ≤ star x ⬝ᵥ (A *ᵥ x)) :
    ‖A‖ ≤ u := by
  let T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A
  have hT : (T : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n).IsSymmetric := by
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hA)
  change ‖T‖ ≤ u
  apply clm_norm_le_of_rayleigh_bounds T hT hu
  · simpa [T, toEuclideanCLM_reApplyInnerSelf] using hupper
  · simpa [T, toEuclideanCLM_reApplyInnerSelf] using hlower

/-- The matrix version of the exact post-`celnewup` sandwich. -/
theorem matrix_l2_norm_sub_one_le_of_sandwich
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsSymm) {u : ℝ} (hu : 0 ≤ u)
    (hupper : ∀ x : EuclideanSpace ℝ n,
      star x ⬝ᵥ (A *ᵥ x) ≤ (1 + u) * ‖x‖ ^ 2)
    (hlower : ∀ x : EuclideanSpace ℝ n,
      (1 + u)⁻¹ * ‖x‖ ^ 2 ≤ star x ⬝ᵥ (A *ᵥ x)) :
    ‖A - 1‖ ≤ u := by
  apply matrix_l2_norm_le_of_quadratic_bounds (A - 1) (hA.sub (by simp)) hu
  · intro x
    have h := hupper x
    have hnorm : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have hone : star x ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ x) = ‖x‖ ^ 2 := by
      rw [Matrix.one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
      exact real_inner_self_eq_norm_sq x
    rw [Matrix.sub_mulVec, dotProduct_sub, hone]
    nlinarith
  · intro x
    have h := hlower x
    have hu0 : 0 < 1 + u := by linarith
    have hfrac : u / (1 + u) ≤ u := by
      apply (div_le_iff₀ hu0).2
      nlinarith [sq_nonneg u]
    have hcoef : -u ≤ (1 + u)⁻¹ - 1 := by
      have hid : (1 + u)⁻¹ - 1 = -u / (1 + u) := by
        field_simp
        ring
      rw [hid]
      simpa [neg_div] using neg_le_neg hfrac
    have hnorm : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have hscaled := mul_le_mul_of_nonneg_right hcoef hnorm
    have hone : star x ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ x) = ‖x‖ ^ 2 := by
      rw [Matrix.one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
      exact real_inner_self_eq_norm_sq x
    rw [Matrix.sub_mulVec, dotProduct_sub, hone]
    nlinarith

end ShortInterval
end FiniteCell
end SquareIce
