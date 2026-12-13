import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Exact finite-cell gauge and perturbation estimates

This standalone module formalizes the variational part of `celgaug` and
`celosc2`. The edge space is finite-dimensional and the solenoidal variation
space is literally `potᗮ`; the projected competitor uses Mathlib's orthogonal
projection onto `pot`. Constant data are embedded from `ℝ × ℝ`.

The remaining geometric inputs are explicit: the constant-height operator must
commute with the data embedding and map `pot0` into `potᗮ`, and the perturbation
operator must satisfy the stated operator norm bound. No grid estimate or
probabilistic statement is assumed.
-/

namespace SquareIce
namespace FiniteCell
namespace Perturbation

noncomputable section

open scoped BigOperators Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Residual gradient `ν⁻¹(J-KF)`. -/
def residual (ν : ℝ) (K : E →ₗ[ℝ] E) (F J : E) : E :=
  ν⁻¹ • (J - K F)

/-- The cell energy in `celmin`. -/
def streamEnergy (ν : ℝ) (K : E →ₗ[ℝ] E) (F J : E) : ℝ :=
  ν * ‖F‖ ^ 2 + ν⁻¹ * ‖J - K F‖ ^ 2

/-- The same energy as `ν(‖F‖²+‖R‖²)`. -/
def residualEnergy (ν : ℝ) (F R : E) : ℝ :=
  ν * (‖F‖ ^ 2 + ‖R‖ ^ 2)

lemma streamEnergy_eq_residualEnergy (ν : ℝ) (K : E →ₗ[ℝ] E) (F J : E)
    (hν : ν ≠ 0) :
    streamEnergy ν K F J = residualEnergy ν F (residual ν K F J) := by
  simp only [streamEnergy, residualEnergy, residual, norm_smul, Real.norm_eq_abs,
    abs_inv, mul_pow, inv_pow, sq_abs]
  field_simp

lemma streamEnergy_nonneg {ν : ℝ} (hν : 0 ≤ ν) (K : E →ₗ[ℝ] E) (F J : E) :
    0 ≤ streamEnergy ν K F J := by
  exact add_nonneg (mul_nonneg hν (sq_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hν) (sq_nonneg _))

/-- Energies over zero-boundary gradients and zero-mean solenoidal fields. -/
def cellEnergies (ν : ℝ) (K : E →ₗ[ℝ] E) (p q : E)
    (pot0 pot : Submodule ℝ E) : Set ℝ :=
  {e | ∃ u ∈ pot0, ∃ j ∈ potᗮ,
    e = streamEnergy ν K (p + u) (q + j)}

/-- Cell minimum as an infimum; no minimizer-existence premise is needed. -/
def cellInf (ν : ℝ) (K : E →ₗ[ℝ] E) (p q : E)
    (pot0 pot : Submodule ℝ E) : ℝ :=
  sInf (cellEnergies ν K p q pot0 pot)

lemma cellEnergies_nonempty (ν : ℝ) (K : E →ₗ[ℝ] E) (p q : E)
    (pot0 pot : Submodule ℝ E) : (cellEnergies ν K p q pot0 pot).Nonempty := by
  refine ⟨streamEnergy ν K p q, 0, pot0.zero_mem, 0, potᗮ.zero_mem, ?_⟩
  simp

lemma cellEnergies_bddBelow {ν : ℝ} (hν : 0 ≤ ν) (K : E →ₗ[ℝ] E) (p q : E)
    (pot0 pot : Submodule ℝ E) : BddBelow (cellEnergies ν K p q pot0 pot) := by
  refine ⟨0, ?_⟩
  rintro e ⟨u, hu, j, hj, rfl⟩
  exact streamEnergy_nonneg hν K _ _

lemma cellInf_nonneg {ν : ℝ} (hν : 0 ≤ ν) (K : E →ₗ[ℝ] E) (p q : E)
    (pot0 pot : Submodule ℝ E) : 0 ≤ cellInf ν K p q pot0 pot := by
  apply le_csInf (cellEnergies_nonempty ν K p q pot0 pot)
  rintro e ⟨u, hu, j, hj, rfl⟩
  exact streamEnergy_nonneg hν K _ _

/-- Exact residual covariance under the constant-height shear. -/
lemma streamEnergy_gauge_competitor (ν : ℝ) (K C : E →ₗ[ℝ] E) (F J : E) :
    streamEnergy ν (K + C) F (J + C F) = streamEnergy ν K F J := by
  have hres : J + C F - (K + C) F = J - K F := by
    simp only [LinearMap.add_apply]
    abel
  unfold streamEnergy
  rw [hres]

/-- Equality of all admissible energies in `celgaug`. -/
lemma cellEnergies_gauge (ν : ℝ) (K C : E →ₗ[ℝ] E) (p q : E)
    (pot0 pot : Submodule ℝ E) (hC : pot0.map C ≤ potᗮ) :
    cellEnergies ν (K + C) p q pot0 pot =
      cellEnergies ν K p (q - C p) pot0 pot := by
  ext e
  constructor
  · rintro ⟨u, hu, j, hj, rfl⟩
    refine ⟨u, hu, j - C u, potᗮ.sub_mem hj (hC ⟨u, hu, rfl⟩), ?_⟩
    have hJ : q + j = (q - C p + (j - C u)) + C (p + u) := by
      simp only [map_add]
      abel
    rw [hJ, streamEnergy_gauge_competitor]
  · rintro ⟨u, hu, j, hj, rfl⟩
    refine ⟨u, hu, j + C u, potᗮ.add_mem hj (hC ⟨u, hu, rfl⟩), ?_⟩
    have hJ : q + (j + C u) = (q - C p + j) + C (p + u) := by
      simp only [map_add]
      abel
    rw [hJ, streamEnergy_gauge_competitor]

/-- Infimum form of the exact gauge identity. -/
lemma cellInf_gauge (ν : ℝ) (K C : E →ₗ[ℝ] E) (p q : E)
    (pot0 pot : Submodule ℝ E) (hC : pot0.map C ≤ potᗮ) :
    cellInf ν (K + C) p q pot0 pot = cellInf ν K p (q - C p) pot0 pot := by
  unfold cellInf
  rw [cellEnergies_gauge ν K C p q pot0 pot hC]

/-- Comparison of infima under a directed competitor construction. -/
lemma csInf_le_mul_csInf {M : ℝ} (hM : 0 < M) {A B : Set ℝ}
    (hA : A.Nonempty) (hB : BddBelow B)
    (h : ∀ a ∈ A, ∃ b ∈ B, b ≤ M * a) :
    sInf B ≤ M * sInf A := by
  have hdiv : sInf B / M ≤ sInf A := by
    apply le_csInf hA
    intro a ha
    obtain ⟨b, hb, hba⟩ := h a ha
    have hinf : sInf B ≤ b := csInf_le hB hb
    apply (div_le_iff₀ hM).mpr
    calc
      sInf B ≤ b := hinf
      _ ≤ M * a := hba
      _ = a * M := by ring
  apply (div_le_iff₀ hM).mp at hdiv
  calc
    sInf B ≤ sInf A * M := hdiv
    _ = M * sInf A := by ring

lemma cellInf_le_of_competitor_comparison {ν M : ℝ} (hν : 0 < ν) (hM : 0 < M)
    (K K' : E →ₗ[ℝ] E) (p q : E) (pot0 pot : Submodule ℝ E)
    (h : ∀ u ∈ pot0, ∀ j ∈ potᗮ, ∃ u' ∈ pot0, ∃ j' ∈ potᗮ,
      streamEnergy ν K' (p + u') (q + j') ≤
        M * streamEnergy ν K (p + u) (q + j)) :
    cellInf ν K' p q pot0 pot ≤ M * cellInf ν K p q pot0 pot := by
  unfold cellInf
  apply csInf_le_mul_csInf hM (cellEnergies_nonempty ν K p q pot0 pot)
    (cellEnergies_bddBelow hν.le K' p q pot0 pot)
  rintro a ⟨u, hu, j, hj, rfl⟩
  obtain ⟨u', hu', j', hj', hle⟩ := h u hu j hj
  exact ⟨streamEnergy ν K' (p + u') (q + j'),
    ⟨u', hu', j', hj', rfl⟩, hle⟩

/-- The `L²` direct sum used to compare transformed residual fields. -/
abbrev PairSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  WithLp 2 (E × E)

def pairField (F R : E) : PairSpace E := WithLp.toLp 2 (F, R)

@[simp] lemma inner_pairField (F R f r : E) :
    inner ℝ (pairField F R) (pairField f r) = inner ℝ F f + inner ℝ R r := rfl

@[simp] lemma norm_pairField_sq (F R : E) :
    ‖pairField F R‖ ^ 2 = ‖F‖ ^ 2 + ‖R‖ ^ 2 := by
  exact WithLp.prod_norm_sq_eq_of_L2 (pairField F R)

@[simp] lemma norm_pairField_eq_residualEnergy (ν : ℝ) (F R : E) :
    ν * ‖pairField F R‖ ^ 2 = residualEnergy ν F R := by
  simp [residualEnergy]

@[simp] lemma pairField_add (F₁ R₁ F₂ R₂ : E) :
    pairField (F₁ + F₂) (R₁ + R₂) = pairField F₁ R₁ + pairField F₂ R₂ := rfl

lemma scaled_norm_add_sq_le {H : Type*} [NormedAddCommGroup H]
    {ν ε : ℝ} (hν : 0 < ν) (hε : 0 ≤ ε) (x y : H)
    (hy : ν * ‖y‖ ^ 2 ≤ ε ^ 2 * (ν * ‖x‖ ^ 2)) :
    ν * ‖x + y‖ ^ 2 ≤ (1 + ε) ^ 2 * (ν * ‖x‖ ^ 2) := by
  have hy_sq : ‖y‖ ^ 2 ≤ (ε * ‖x‖) ^ 2 := by
    apply le_of_mul_le_mul_left _ hν
    calc
      ν * ‖y‖ ^ 2 ≤ ε ^ 2 * (ν * ‖x‖ ^ 2) := hy
      _ = ν * (ε * ‖x‖) ^ 2 := by ring
  have hεx : 0 ≤ ε * ‖x‖ := mul_nonneg hε (norm_nonneg _)
  have hy_norm : ‖y‖ ≤ ε * ‖x‖ :=
    (sq_le_sq₀ (norm_nonneg _) hεx).mp hy_sq
  have htri : ‖x + y‖ ≤ (1 + ε) * ‖x‖ := by
    calc
      ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
      _ ≤ (1 + ε) * ‖x‖ := by linarith
  have hrhs : 0 ≤ (1 + ε) * ‖x‖ := mul_nonneg (by linarith) (norm_nonneg _)
  have hsq : ‖x + y‖ ^ 2 ≤ ((1 + ε) * ‖x‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hrhs).mpr htri
  calc
    ν * ‖x + y‖ ^ 2 ≤ ν * ((1 + ε) * ‖x‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hν.le
    _ = (1 + ε) ^ 2 * (ν * ‖x‖ ^ 2) := by ring

lemma residualEnergy_add_le {ν ε : ℝ} (hν : 0 < ν) (hε : 0 ≤ ε)
    (F R P : E) (hP : ν * ‖P‖ ^ 2 ≤ ε ^ 2 * residualEnergy ν F R) :
    residualEnergy ν F (R + P) ≤ (1 + ε) ^ 2 * residualEnergy ν F R := by
  have hy : ν * ‖pairField (0 : E) P‖ ^ 2 ≤
      ε ^ 2 * (ν * ‖pairField F R‖ ^ 2) := by
    simpa [residualEnergy] using hP
  have h := scaled_norm_add_sq_le hν hε
    (pairField F R) (pairField (0 : E) P) hy
  have hadd : pairField F R + pairField (0 : E) P = pairField F (R + P) := by
    rw [← pairField_add]
    simp
  rw [hadd] at h
  simpa only [norm_pairField_eq_residualEnergy] using h

/-- The zero-mean solenoidal correction `(I-Π_pot) D F`. -/
def solenoidalCorrection [FiniteDimensional ℝ E] (pot : Submodule ℝ E)
    (D : E →ₗ[ℝ] E) (F : E) : E :=
  D F - pot.starProjection (D F)

lemma solenoidalCorrection_mem [FiniteDimensional ℝ E] (pot : Submodule ℝ E)
    (D : E →ₗ[ℝ] E) (F : E) : solenoidalCorrection pot D F ∈ potᗮ := by
  exact Submodule.sub_starProjection_mem_orthogonal _

/-- The exact flux used in the perturbation competitor. -/
def projectedFlux [FiniteDimensional ℝ E] (pot : Submodule ℝ E)
    (D : E →ₗ[ℝ] E) (F J : E) : E :=
  J + solenoidalCorrection pot D F

lemma projectedFlux_mem [FiniteDimensional ℝ E] (pot : Submodule ℝ E)
    (D : E →ₗ[ℝ] E) (F J : E) (hJ : J ∈ potᗮ) :
    projectedFlux pot D F J ∈ potᗮ := by
  exact potᗮ.add_mem hJ (solenoidalCorrection_mem pot D F)

/-- Direct subtraction for the projected competitor in `celosc2`. -/
lemma residual_projectedFlux [FiniteDimensional ℝ E]
    (ν : ℝ) (K D : E →ₗ[ℝ] E) (pot : Submodule ℝ E) (F J : E) :
    residual ν (K + D) F (projectedFlux pot D F J) =
      residual ν K F J + (-ν⁻¹ • pot.starProjection (D F)) := by
  simp only [residual, projectedFlux, solenoidalCorrection, LinearMap.add_apply]
  module

/-- The exact residual estimate for the orthogonal-projection competitor.
Here `η` is the paper's `Cδ`; no rounding of the factor occurs. -/
lemma projection_residual_bound [FiniteDimensional ℝ E]
    {ν η : ℝ} (hν : 0 < ν) (hη : 0 ≤ η)
    (D : E →ₗ[ℝ] E) (pot : Submodule ℝ E) (F R : E)
    (hD : ∀ x, ‖D x‖ ≤ η * ‖x‖) :
    ν * ‖-ν⁻¹ • pot.starProjection (D F)‖ ^ 2 ≤
      (η / ν) ^ 2 * residualEnergy ν F R := by
  have hproj : ‖pot.starProjection (D F)‖ ≤ η * ‖F‖ :=
    (pot.norm_starProjection_apply_le (D F)).trans (hD F)
  have hright : 0 ≤ η * ‖F‖ := mul_nonneg hη (norm_nonneg _)
  have hsq : ‖pot.starProjection (D F)‖ ^ 2 ≤ (η * ‖F‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hright).mpr hproj
  have hnorm : ‖(-ν⁻¹ : ℝ)‖ = ν⁻¹ := by
    rw [Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hν]
  calc
    ν * ‖-ν⁻¹ • pot.starProjection (D F)‖ ^ 2 =
        ν⁻¹ * ‖pot.starProjection (D F)‖ ^ 2 := by
      rw [norm_smul, hnorm, mul_pow]
      field_simp
    _ ≤ ν⁻¹ * (η * ‖F‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hν.le)
    _ ≤ ν⁻¹ * ((η * ‖F‖) ^ 2 + η ^ 2 * ‖R‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hν.le)
      nlinarith [sq_nonneg (η * ‖R‖)]
    _ = (η / ν) ^ 2 * residualEnergy ν F R := by
      unfold residualEnergy
      field_simp

/-- One-sided `celosc2`: the competitor is
`J + (I - orthogonalProjection pot) D F`. -/
lemma cellInf_add_le [FiniteDimensional ℝ E]
    {ν η : ℝ} (hν : 0 < ν) (hη : 0 ≤ η)
    (K D : E →ₗ[ℝ] E) (p q : E) (pot0 pot : Submodule ℝ E)
    (hD : ∀ x, ‖D x‖ ≤ η * ‖x‖) :
    cellInf ν (K + D) p q pot0 pot ≤
      (1 + η / ν) ^ 2 * cellInf ν K p q pot0 pot := by
  apply cellInf_le_of_competitor_comparison hν (by positivity : 0 < (1 + η / ν) ^ 2)
  intro u hu j hj
  let x : E := D (p + u) - pot.starProjection (D (p + u))
  have hx : x ∈ potᗮ := by
    exact Submodule.sub_starProjection_mem_orthogonal _
  refine ⟨u, hu, j + x, potᗮ.add_mem hj hx, ?_⟩
  have hres :
      residual ν (K + D) (p + u) (q + (j + x)) =
        residual ν K (p + u) (q + j) +
          (-ν⁻¹ • pot.starProjection (D (p + u))) := by
    dsimp [x]
    simp only [residual, LinearMap.add_apply, map_add]
    module
  rw [streamEnergy_eq_residualEnergy ν (K + D) _ _ hν.ne',
    streamEnergy_eq_residualEnergy ν K _ _ hν.ne', hres]
  exact residualEnergy_add_le hν (div_nonneg hη hν.le) _ _ _
    (projection_residual_bound hν hη D pot _
      (residual ν K (p + u) (q + j)) hD)

/-- The reverse competitor uses `-D` and gives the lower Loewner constant. -/
lemma cellInf_add_lower [FiniteDimensional ℝ E]
    {ν η : ℝ} (hν : 0 < ν) (hη : 0 ≤ η)
    (K D : E →ₗ[ℝ] E) (p q : E) (pot0 pot : Submodule ℝ E)
    (hD : ∀ x, ‖D x‖ ≤ η * ‖x‖) :
    ((1 + η / ν) ^ 2)⁻¹ * cellInf ν K p q pot0 pot ≤
      cellInf ν (K + D) p q pot0 pot := by
  have hneg : ∀ x, ‖(-D) x‖ ≤ η * ‖x‖ := by
    intro x
    simpa using hD x
  have hrev := cellInf_add_le hν hη (K + D) (-D) p q pot0 pot hneg
  have hKD : (K + D) + (-D) = K := by
    ext x
    simp
  rw [hKD] at hrev
  have hM : 0 < (1 + η / ν) ^ 2 := by positivity
  calc
    ((1 + η / ν) ^ 2)⁻¹ * cellInf ν K p q pot0 pot ≤
        ((1 + η / ν) ^ 2)⁻¹ *
          ((1 + η / ν) ^ 2 * cellInf ν (K + D) p q pot0 pot) :=
      mul_le_mul_of_nonneg_left hrev (inv_nonneg.mpr hM.le)
    _ = cellInf ν (K + D) p q pot0 pot := by field_simp

/-- Both projection-competitor inequalities, before inserting the gauge. -/
lemma cellInf_add_order [FiniteDimensional ℝ E]
    {ν η : ℝ} (hν : 0 < ν) (hη : 0 ≤ η)
    (K D : E →ₗ[ℝ] E) (p q : E) (pot0 pot : Submodule ℝ E)
    (hD : ∀ x, ‖D x‖ ≤ η * ‖x‖) :
    ((1 + η / ν) ^ 2)⁻¹ * cellInf ν K p q pot0 pot ≤
      cellInf ν (K + D) p q pot0 pot ∧
    cellInf ν (K + D) p q pot0 pot ≤
      (1 + η / ν) ^ 2 * cellInf ν K p q pot0 pot := by
  exact ⟨cellInf_add_lower hν hη K D p q pot0 pot hD,
    cellInf_add_le hν hη K D p q pot0 pot hD⟩

/-- The two-dimensional space of constant vector data. -/
abbrev Plane := ℝ × ℝ

/-- A pair `(p,q)` of prescribed constant potential and flux data. -/
abbrev Datum := Plane × Plane

/-- The paper's `J(p₁,p₂)=(p₂,-p₁)`. -/
def planeJ : Plane →ₗ[ℝ] Plane where
  toFun p := (p.2, -p.1)
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' a p := by ext <;> simp

@[simp] lemma planeJ_apply (p : Plane) : planeJ p = (p.2, -p.1) := rfl

/-- `C_c=-2cJ`, hence `C_c(p)=(-2c p₂,2c p₁)`. -/
def constantData (c : ℝ) : Plane →ₗ[ℝ] Plane := (-2 * c) • planeJ

@[simp] lemma constantData_apply (c : ℝ) (p : Plane) :
    constantData c p = (-2 * c * p.2, 2 * c * p.1) := by
  ext <;> simp [constantData]

lemma constantData_neg (c : ℝ) : constantData (-c) = -constantData c := by
  apply LinearMap.ext
  intro p
  ext <;> simp [constantData]

/-- The shear `T_c(p,q)=(p,q-C_cp)`. -/
def shear (c : ℝ) : Datum →ₗ[ℝ] Datum where
  toFun X := (X.1, X.2 - constantData c X.1)
  map_add' X Y := by ext <;> simp <;> ring
  map_smul' a X := by ext <;> simp <;> ring

@[simp] lemma shear_apply (c : ℝ) (X : Datum) :
    shear c X = (X.1, X.2 - constantData c X.1) := rfl

@[simp] lemma shear_neg_shear (c : ℝ) (X : Datum) :
    shear (-c) (shear c X) = X := by
  rcases X with ⟨p, q⟩
  ext <;> simp [constantData]

@[simp] lemma shear_shear_neg (c : ℝ) (X : Datum) :
    shear c (shear (-c) X) = X := by
  rcases X with ⟨p, q⟩
  ext <;> simp [constantData]

lemma shear_surjective (c : ℝ) : Function.Surjective (shear c) := by
  intro X
  exact ⟨shear (-c) X, shear_shear_neg c X⟩

/-- Quadratic form of the coarse matrix after a constant-field embedding.
`cellForm ν K … X` is exactly `X ⋅ A X` in the paper. -/
def cellForm (ν : ℝ) (K : E →ₗ[ℝ] E) (const : Plane →ₗ[ℝ] E)
    (pot0 pot : Submodule ℝ E) (X : Datum) : ℝ :=
  cellInf ν K (const X.1) (const X.2) pot0 pot

/-- Exact `celgaug` on two-dimensional constant data. Evaluating the right side
at `shear c X` is precisely evaluating `T_cᵀ A T_c` at `X`. -/
theorem celgaug (ν : ℝ) (K C : E →ₗ[ℝ] E) (c : ℝ)
    (const : Plane →ₗ[ℝ] E) (pot0 pot : Submodule ℝ E)
    (hC : pot0.map C ≤ potᗮ)
    (hCconst : ∀ p, C (const p) = const (constantData c p)) (X : Datum) :
    cellForm ν (K + C) const pot0 pot X =
      cellForm ν K const pot0 pot (shear c X) := by
  rcases X with ⟨p, q⟩
  change cellInf ν (K + C) (const p) (const q) pot0 pot =
    cellInf ν K (const p) (const (q - constantData c p)) pot0 pot
  rw [map_sub, ← hCconst]
  exact cellInf_gauge ν K C (const p) (const q) pot0 pot hC

/-- Both inequalities in `celosc2`, with the paper's displayed constants.
`η = Cδ`; the upper and lower factors are `(1+η/ν)^2` and `(1+η/ν)^(-2)`.
The target operator is `K+C+D`, while `K+C` is the gauged unperturbed problem. -/
theorem celosc2 [FiniteDimensional ℝ E]
    {ν η : ℝ} (hν : 0 < ν) (hη : 0 ≤ η)
    (K C D : E →ₗ[ℝ] E) (c : ℝ) (const : Plane →ₗ[ℝ] E)
    (pot0 pot : Submodule ℝ E) (hC : pot0.map C ≤ potᗮ)
    (hCconst : ∀ p, C (const p) = const (constantData c p))
    (hD : ∀ x, ‖D x‖ ≤ η * ‖x‖) (X : Datum) :
    (1 + η / ν)⁻¹ ^ 2 * cellForm ν K const pot0 pot (shear c X) ≤
        cellForm ν (K + C + D) const pot0 pot X ∧
    cellForm ν (K + C + D) const pot0 pot X ≤
        (1 + η / ν) ^ 2 * cellForm ν K const pot0 pot (shear c X) := by
  have hg := celgaug ν K C c const pot0 pot hC hCconst X
  have hfactor : (1 + η / ν)⁻¹ ^ 2 = ((1 + η / ν) ^ 2)⁻¹ := by
    rw [inv_pow]
  constructor
  · rw [hfactor, ← hg]
    exact cellInf_add_lower hν hη (K + C) D _ _ pot0 pot hD
  · rw [← hg]
    exact cellInf_add_le hν hη (K + C) D _ _ pot0 pot hD

/-- Pointwise quadratic-form order on datum forms. This is Loewner order for
any symmetric matrices representing those forms. -/
def FormLE (A B : Datum → ℝ) : Prop := ∀ X, A X ≤ B X

/-- Loewner-order packaging of `celosc2`, with all normalizations explicit. -/
theorem celosc2_formOrder [FiniteDimensional ℝ E]
    {ν η : ℝ} (hν : 0 < ν) (hη : 0 ≤ η)
    (K C D : E →ₗ[ℝ] E) (c : ℝ) (const : Plane →ₗ[ℝ] E)
    (pot0 pot : Submodule ℝ E) (hC : pot0.map C ≤ potᗮ)
    (hCconst : ∀ p, C (const p) = const (constantData c p))
    (hD : ∀ x, ‖D x‖ ≤ η * ‖x‖) :
    FormLE
      (fun X => (1 + η / ν)⁻¹ ^ 2 * cellForm ν K const pot0 pot (shear c X))
      (cellForm ν (K + C + D) const pot0 pot) ∧
    FormLE (cellForm ν (K + C + D) const pot0 pot)
      (fun X => (1 + η / ν) ^ 2 * cellForm ν K const pot0 pot (shear c X)) := by
  constructor
  · intro X
    exact (celosc2 hν hη K C D c const pot0 pot hC hCconst hD X).1
  · intro X
    exact (celosc2 hν hη K C D c const pot0 pot hC hCconst hD X).2

/-- Standard coordinates `(p₁,p₂,q₁,q₂)` on `Datum`. -/
def datumCoord (X : Datum) : Fin 4 → ℝ := ![X.1.1, X.1.2, X.2.1, X.2.2]

/-- The exact `4 × 4` matrix of `T_c`. -/
def shearMatrix (c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 2 * c, 1, 0],
    ![-2 * c, 0, 0, 1]]

@[simp] lemma shearMatrix_mulVec_datumCoord (c : ℝ) (X : Datum) :
    shearMatrix c *ᵥ datumCoord X = datumCoord (shear c X) := by
  funext i
  fin_cases i <;>
    simp [shearMatrix, datumCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      shear, constantData] <;> ring

/-- Convert pointwise quadratic-form inequalities to positive semidefiniteness
of a matrix difference. -/
lemma posSemidef_sub_of_dotProduct_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ x, star x ⬝ᵥ (A *ᵥ x) ≤ star x ⬝ᵥ (B *ᵥ x)) :
    (B - A).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_iff_isSymm.mpr (hB.sub hA)
  · intro x
    rw [Matrix.sub_mulVec, dotProduct_sub]
    exact sub_nonneg.mpr (h x)

/-- The quadratic form represented by `Tᴴ A T` is the pullback along `T`.
Over `ℝ`, `Tᴴ = Tᵀ`. -/
lemma dotProduct_conjTranspose_mul_mul (A T : Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) :
    star x ⬝ᵥ ((Tᴴ * A * T) *ᵥ x) =
      star (T *ᵥ x) ⬝ᵥ (A *ᵥ (T *ᵥ x)) := by
  simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul]

/-- Loewner-order consequence of `celosc2` for any symmetric matrices
representing the ungauged and target cell forms. The sheared matrix is literally
`T_cᵀ A T_c`; no additional equality or minimizer hypothesis is used here. -/
theorem celosc2_matrixOrder [FiniteDimensional ℝ E]
    {ν η : ℝ} (hν : 0 < ν) (hη : 0 ≤ η)
    (K C D : E →ₗ[ℝ] E) (c : ℝ) (const : Plane →ₗ[ℝ] E)
    (pot0 pot : Submodule ℝ E) (hC : pot0.map C ≤ potᗮ)
    (hCconst : ∀ p, C (const p) = const (constantData c p))
    (hD : ∀ x, ‖D x‖ ≤ η * ‖x‖)
    (A B : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.IsSymm) (hB : B.IsSymm)
    (hrepA : ∀ X, star (datumCoord X) ⬝ᵥ (A *ᵥ datumCoord X) =
      cellForm ν K const pot0 pot X)
    (hrepB : ∀ X, star (datumCoord X) ⬝ᵥ (B *ᵥ datumCoord X) =
      cellForm ν (K + C + D) const pot0 pot X) :
    (B - ((1 + η / ν)⁻¹ ^ 2) •
        ((shearMatrix c)ᴴ * A * shearMatrix c)).PosSemidef ∧
    (((1 + η / ν) ^ 2) • ((shearMatrix c)ᴴ * A * shearMatrix c) - B).PosSemidef := by
  let T : Matrix (Fin 4) (Fin 4) ℝ := shearMatrix c
  let S : Matrix (Fin 4) (Fin 4) ℝ := Tᴴ * A * T
  have hAherm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hSherm : S.IsHermitian := by
    exact Matrix.isHermitian_conjTranspose_mul_mul T hAherm
  have hS : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hSherm
  have hrepS : ∀ X, star (datumCoord X) ⬝ᵥ (S *ᵥ datumCoord X) =
      cellForm ν K const pot0 pot (shear c X) := by
    intro X
    dsimp [S, T]
    rw [dotProduct_conjTranspose_mul_mul, shearMatrix_mulVec_datumCoord, hrepA]
    rfl
  constructor
  · apply posSemidef_sub_of_dotProduct_le (hS.smul _) hB
    intro x
    let X : Datum := ((x 0, x 1), (x 2, x 3))
    have hx : datumCoord X = x := by
      funext i
      fin_cases i <;> rfl
    rw [← hx]
    have hpoint := (celosc2 hν hη K C D c const pot0 pot hC hCconst hD X).1
    rw [Matrix.smul_mulVec, dotProduct_smul, hrepS, hrepB]
    simpa [smul_eq_mul] using hpoint
  · apply posSemidef_sub_of_dotProduct_le hB (hS.smul _)
    intro x
    let X : Datum := ((x 0, x 1), (x 2, x 3))
    have hx : datumCoord X = x := by
      funext i
      fin_cases i <;> rfl
    rw [← hx]
    have hpoint := (celosc2 hν hη K C D c const pot0 pot hC hCconst hD X).2
    rw [Matrix.smul_mulVec, dotProduct_smul, hrepS, hrepB]
    simpa [smul_eq_mul] using hpoint

end
end Perturbation
end FiniteCell
end SquareIce
