import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Exact finite-edge gluing for discrete cell problems

This file supplies the finite-cell geometry used by the gluing identity
`celstr`.  All edge inner products are explicit finite weighted sums.  The
local-to-global coefficients are exactly

`w_Q e / w_U e`; the area factor `|Q| / |U|` multiplies normalized cell
energies, not pointwise fields.

No abstract inner-product-space argument is used for the weighted geometry.
The face-operator compatibility needed for residual averaging is isolated in
`FaceGluing`; it is not a consequence of edge-weight cover by itself.
-/

namespace SquareIce
namespace CellGluing

noncomputable section

open scoped BigOperators

variable {ι ε : Type*} [Fintype ι] [Fintype ε]

/-- A finite partition of an edge space with normalized cell weights.
`volume` is `|U|` and `cellVolume Q` is `|Q|`.  The displayed cover identity is
exactly the incident-cell weight identity in the paper. -/
structure EdgePartition (ι ε : Type*) [Fintype ι] [Fintype ε] where
  volume : ℝ
  cellVolume : ι → ℝ
  weight : ε → ℝ
  cellWeight : ι → ε → ℝ
  volume_pos : 0 < volume
  cellVolume_pos : ∀ Q, 0 < cellVolume Q
  weight_pos : ∀ e, 0 < weight e
  cellWeight_nonneg : ∀ Q e, 0 ≤ cellWeight Q e
  volume_sum : ∑ Q, cellVolume Q = volume
  weight_cover : ∀ e, ∑ Q, cellWeight Q e = weight e

namespace EdgePartition

variable (P : EdgePartition ι ε)

/-- The cell-area factor `|Q| / |U|`. -/
def mass (Q : ι) : ℝ := P.cellVolume Q / P.volume

/-- The incident-edge coefficient `w_Q(e) / w_U(e)`. -/
def coeff (Q : ι) (e : ε) : ℝ := P.cellWeight Q e / P.weight e

/-- Weighted average of local edge fields. -/
def glue (F : ι → ε → ℝ) : ε → ℝ := fun e => ∑ Q, P.coeff Q e * F Q e

/-- The normalized local edge pairing. -/
def localDot (Q : ι) (F G : ε → ℝ) : ℝ :=
  (P.cellVolume Q)⁻¹ * ∑ e, P.cellWeight Q e * F e * G e

/-- The normalized global edge pairing. -/
def globalDot (F G : ε → ℝ) : ℝ :=
  P.volume⁻¹ * ∑ e, P.weight e * F e * G e

/-- Local weighted squared norm, before taking a square root. -/
def localSq (Q : ι) (F : ε → ℝ) : ℝ := P.localDot Q F F

/-- Global weighted squared norm, before taking a square root. -/
def globalSq (F : ε → ℝ) : ℝ := P.globalDot F F

@[simp] lemma mass_pos (Q : ι) : 0 < P.mass Q :=
  div_pos (P.cellVolume_pos Q) P.volume_pos

@[simp] lemma mass_nonneg (Q : ι) : 0 ≤ P.mass Q := (P.mass_pos Q).le

@[simp] lemma coeff_nonneg (Q : ι) (e : ε) : 0 ≤ P.coeff Q e :=
  div_nonneg (P.cellWeight_nonneg Q e) (P.weight_pos e).le

lemma sum_mass : ∑ Q, P.mass Q = 1 := by
  unfold mass
  rw [← Finset.sum_div, P.volume_sum, div_self P.volume_pos.ne']

lemma sum_coeff (e : ε) : ∑ Q, P.coeff Q e = 1 := by
  unfold coeff
  rw [← Finset.sum_div, P.weight_cover, div_self (P.weight_pos e).ne']

lemma weight_mul_coeff (Q : ι) (e : ε) :
    P.weight e * P.coeff Q e = P.cellWeight Q e := by
  unfold coeff
  field_simp [(P.weight_pos e).ne']

lemma mass_mul_cellVolume_inv (Q : ι) :
    P.mass Q * (P.cellVolume Q)⁻¹ = P.volume⁻¹ := by
  unfold mass
  field_simp [(P.cellVolume_pos Q).ne', P.volume_pos.ne']

@[simp] lemma glue_const (F : ε → ℝ) : P.glue (fun _ => F) = F := by
  funext e
  simp [glue, ← Finset.sum_mul, P.sum_coeff]

@[simp] lemma glue_zero : P.glue (fun _ _ => 0) = 0 := by
  funext e
  simp [glue]

lemma glue_add (F G : ι → ε → ℝ) :
    P.glue (fun Q => F Q + G Q) = P.glue F + P.glue G := by
  funext e
  simp only [glue, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro Q hQ
  ring

lemma glue_sub (F G : ι → ε → ℝ) :
    P.glue (fun Q => F Q - G Q) = P.glue F - P.glue G := by
  funext e
  simp only [glue, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro Q hQ
  ring

lemma glue_smul (c : ℝ) (F : ι → ε → ℝ) :
    P.glue (fun Q => c • F Q) = c • P.glue F := by
  funext e
  simp only [glue, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q hQ
  ring

lemma localDot_comm (Q : ι) (F G : ε → ℝ) :
    P.localDot Q F G = P.localDot Q G F := by
  unfold localDot
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  ring

lemma globalDot_comm (F G : ε → ℝ) :
    P.globalDot F G = P.globalDot G F := by
  unfold globalDot
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  ring

lemma localDot_zero_left (Q : ι) (G : ε → ℝ) : P.localDot Q 0 G = 0 := by
  simp [localDot]

lemma localDot_zero_right (Q : ι) (F : ε → ℝ) : P.localDot Q F 0 = 0 := by
  simp [localDot]

lemma globalDot_zero_left (G : ε → ℝ) : P.globalDot 0 G = 0 := by
  simp [globalDot]

lemma globalDot_zero_right (F : ε → ℝ) : P.globalDot F 0 = 0 := by
  simp [globalDot]

lemma localDot_add_left (Q : ι) (F G H : ε → ℝ) :
    P.localDot Q (F + G) H = P.localDot Q F H + P.localDot Q G H := by
  unfold localDot
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.add_apply]
  ring

lemma localDot_add_right (Q : ι) (F G H : ε → ℝ) :
    P.localDot Q F (G + H) = P.localDot Q F G + P.localDot Q F H := by
  rw [P.localDot_comm Q F (G + H), P.localDot_add_left,
    P.localDot_comm Q G F, P.localDot_comm Q H F]

lemma globalDot_add_left (F G H : ε → ℝ) :
    P.globalDot (F + G) H = P.globalDot F H + P.globalDot G H := by
  unfold globalDot
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.add_apply]
  ring

lemma globalDot_add_right (F G H : ε → ℝ) :
    P.globalDot F (G + H) = P.globalDot F G + P.globalDot F H := by
  rw [P.globalDot_comm F (G + H), P.globalDot_add_left,
    P.globalDot_comm G F, P.globalDot_comm H F]

lemma localDot_sub_left (Q : ι) (F G H : ε → ℝ) :
    P.localDot Q (F - G) H = P.localDot Q F H - P.localDot Q G H := by
  unfold localDot
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.sub_apply]
  ring

lemma localDot_sub_right (Q : ι) (F G H : ε → ℝ) :
    P.localDot Q F (G - H) = P.localDot Q F G - P.localDot Q F H := by
  rw [P.localDot_comm Q F (G - H), P.localDot_sub_left,
    P.localDot_comm Q G F, P.localDot_comm Q H F]

lemma globalDot_sub_left (F G H : ε → ℝ) :
    P.globalDot (F - G) H = P.globalDot F H - P.globalDot G H := by
  unfold globalDot
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.sub_apply]
  ring

lemma globalDot_sub_right (F G H : ε → ℝ) :
    P.globalDot F (G - H) = P.globalDot F G - P.globalDot F H := by
  rw [P.globalDot_comm F (G - H), P.globalDot_sub_left,
    P.globalDot_comm G F, P.globalDot_comm H F]

lemma localDot_smul_left (Q : ι) (c : ℝ) (F G : ε → ℝ) :
    P.localDot Q (c • F) G = c * P.localDot Q F G := by
  unfold localDot
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    (P.cellVolume Q)⁻¹ * ∑ e, P.cellWeight Q e * (c * F e) * G e =
        (P.cellVolume Q)⁻¹ * ∑ e, c * (P.cellWeight Q e * F e * G e) := by
      congr 1
      apply Finset.sum_congr rfl
      intro e he
      ring
    _ = (P.cellVolume Q)⁻¹ * (c * ∑ e, P.cellWeight Q e * F e * G e) := by
      congr 1
      rw [Finset.mul_sum]
    _ = c * ((P.cellVolume Q)⁻¹ * ∑ e, P.cellWeight Q e * F e * G e) := by
      ring

lemma localDot_smul_right (Q : ι) (c : ℝ) (F G : ε → ℝ) :
    P.localDot Q F (c • G) = c * P.localDot Q F G := by
  rw [P.localDot_comm Q F (c • G), P.localDot_smul_left,
    P.localDot_comm Q G F]

lemma globalDot_smul_left (c : ℝ) (F G : ε → ℝ) :
    P.globalDot (c • F) G = c * P.globalDot F G := by
  unfold globalDot
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    P.volume⁻¹ * ∑ e, P.weight e * (c * F e) * G e =
        P.volume⁻¹ * ∑ e, c * (P.weight e * F e * G e) := by
      congr 1
      apply Finset.sum_congr rfl
      intro e he
      ring
    _ = P.volume⁻¹ * (c * ∑ e, P.weight e * F e * G e) := by
      congr 1
      rw [Finset.mul_sum]
    _ = c * (P.volume⁻¹ * ∑ e, P.weight e * F e * G e) := by
      ring

lemma globalDot_smul_right (c : ℝ) (F G : ε → ℝ) :
    P.globalDot F (c • G) = c * P.globalDot F G := by
  rw [P.globalDot_comm F (c • G), P.globalDot_smul_left, P.globalDot_comm G F]

lemma localSq_nonneg (Q : ι) (F : ε → ℝ) : 0 ≤ P.localSq Q F := by
  unfold localSq localDot
  exact mul_nonneg (inv_nonneg.mpr (P.cellVolume_pos Q).le)
    (Finset.sum_nonneg fun e he => by
      simpa only [mul_assoc] using
        mul_nonneg (P.cellWeight_nonneg Q e) (mul_self_nonneg (F e)))

lemma globalSq_nonneg (F : ε → ℝ) : 0 ≤ P.globalSq F := by
  unfold globalSq globalDot
  exact mul_nonneg (inv_nonneg.mpr P.volume_pos.le)
    (Finset.sum_nonneg fun e he => by
      simpa only [mul_assoc] using
        mul_nonneg (P.weight_pos e).le (mul_self_nonneg (F e)))

lemma localSq_sub (Q : ι) (F G : ε → ℝ) :
    P.localSq Q (F - G) = P.localSq Q F + P.localSq Q G -
      2 * P.localDot Q F G := by
  unfold localSq
  rw [P.localDot_sub_left, P.localDot_sub_right, P.localDot_sub_right]
  rw [P.localDot_comm Q G F]
  ring

lemma globalSq_sub (F G : ε → ℝ) :
    P.globalSq (F - G) = P.globalSq F + P.globalSq G -
      2 * P.globalDot F G := by
  unfold globalSq
  rw [P.globalDot_sub_left, P.globalDot_sub_right, P.globalDot_sub_right]
  rw [P.globalDot_comm G F]
  ring

/-- The fundamental weighted restriction identity.  This is the exact finite
sum used to turn local Euler pairings into a global pairing with a glued field. -/
lemma globalDot_glue (F : ι → ε → ℝ) (G : ε → ℝ) :
    P.globalDot (P.glue F) G = ∑ Q, P.mass Q * P.localDot Q (F Q) G := by
  unfold globalDot localDot
  calc
    P.volume⁻¹ * ∑ e, P.weight e * P.glue F e * G e =
        P.volume⁻¹ * ∑ e, ∑ Q, P.cellWeight Q e * F Q e * G e := by
      congr 1
      apply Finset.sum_congr rfl
      intro e he
      unfold glue
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Q hQ
      rw [← P.weight_mul_coeff]
      ring
    _ = P.volume⁻¹ * ∑ Q, ∑ e, P.cellWeight Q e * F Q e * G e := by
      rw [Finset.sum_comm]
    _ = ∑ Q, P.mass Q *
        ((P.cellVolume Q)⁻¹ * ∑ e, P.cellWeight Q e * F Q e * G e) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Q hQ
      rw [← mul_assoc, P.mass_mul_cellVolume_inv]

lemma weighted_localSq_constant (F : ε → ℝ) :
    ∑ Q, P.mass Q * P.localSq Q F = P.globalSq F := by
  have h := P.globalDot_glue (fun _ => F) F
  rw [P.glue_const] at h
  exact h.symm

/-- Averaging a fixed local family against the global field glued from that
same family gives its global squared norm. -/
lemma weighted_localDot_glue (F : ι → ε → ℝ) :
    ∑ Q, P.mass Q * P.localDot Q (F Q) (P.glue F) = P.globalSq (P.glue F) := by
  exact (P.globalDot_glue F (P.glue F)).symm

/-- Positive-definiteness of the explicit normalized global pairing. -/
lemma globalDot_eq_zero_iff [DecidableEq ε] (F : ε → ℝ) :
    P.globalDot F F = 0 ↔ F = 0 := by
  constructor
  · intro h
    funext e
    have hterm : P.weight e * F e * F e = 0 := by
      have hs : ∑ e', P.weight e' * F e' * F e' = 0 := by
        have hv : 0 < P.volume⁻¹ := inv_pos.mpr P.volume_pos
        unfold globalDot at h
        exact (mul_eq_zero.mp h).resolve_left hv.ne'
      have hn : ∀ e' ∈ Finset.univ, 0 ≤ P.weight e' * F e' * F e' :=
        fun e' he' => by
          simpa only [mul_assoc] using
            mul_nonneg (P.weight_pos e').le (mul_self_nonneg (F e'))
      exact (Finset.sum_eq_zero_iff_of_nonneg hn).mp hs e (Finset.mem_univ e)
    have hw := (P.weight_pos e).ne'
    have hterm' : P.weight e * (F e * F e) = 0 := by
      simpa only [mul_assoc] using hterm
    have hf : F e * F e = 0 := (mul_eq_zero.mp hterm').resolve_left hw
    exact mul_self_eq_zero.mp hf
  · rintro rfl
    exact P.globalDot_zero_left 0

/-- Nondegeneracy in the first argument of the explicit global pairing. -/
lemma eq_of_globalDot_eq_left [DecidableEq ε] {F G : ε → ℝ}
    (h : ∀ A, P.globalDot A F = P.globalDot A G) : F = G := by
  have hz : P.globalDot (F - G) (F - G) = 0 := by
    rw [P.globalDot_sub_left, P.globalDot_sub_right, P.globalDot_sub_right, h F, h G]
    ring
  exact sub_eq_zero.mp ((P.globalDot_eq_zero_iff (F - G)).mp hz)

/-- Exact residual variance on shared edges. -/
lemma gluing_variance (F : ι → ε → ℝ) :
    (∑ Q, P.mass Q * P.localSq Q (F Q)) - P.globalSq (P.glue F) =
      ∑ Q, P.mass Q * P.localSq Q (F Q - P.glue F) := by
  have hpoint : ∀ Q, P.mass Q * P.localSq Q (F Q - P.glue F) =
      P.mass Q * P.localSq Q (F Q) + P.mass Q * P.localSq Q (P.glue F) -
        2 * (P.mass Q * P.localDot Q (F Q) (P.glue F)) := by
    intro Q
    rw [P.localSq_sub]
    ring
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    P.weighted_localSq_constant]
  have hcross := P.weighted_localDot_glue F
  rw [← Finset.mul_sum] at *
  rw [hcross]
  ring

end EdgePartition

/-- The residual `ν⁻¹ (J - K F)` in the exact cell normalization. -/
def residual (ν : ℝ) (K : (ε → ℝ) →ₗ[ℝ] (ε → ℝ))
    (F J : ε → ℝ) : ε → ℝ := ν⁻¹ • (J - K F)

namespace EdgePartition

variable (P : EdgePartition ι ε)

/-- Pointwise residual averaging follows from compatibility of the face
operator with glued fields.  The latter is a geometric property of `(celk)`;
it is deliberately not inferred from weight cover. -/
lemma glue_residual (ν : ℝ) (K : (ε → ℝ) →ₗ[ℝ] (ε → ℝ))
    (Kloc : ι → (ε → ℝ) →ₗ[ℝ] (ε → ℝ)) (F J : ι → ε → ℝ)
    (hK : P.glue (fun Q => Kloc Q (F Q)) = K (P.glue F)) :
    P.glue (fun Q => residual ν (Kloc Q) (F Q) (J Q)) =
      residual ν K (P.glue F) (P.glue J) := by
  unfold residual
  rw [P.glue_smul, P.glue_sub, hK]

/-- The precise dual face-form identity needed for residual averaging.  The
left side is the global `(celk)` pairing and the right side is the normalized
sum of local face pairings.  When this identity is proved from plaquettes, the
vector-valued residual formula follows by nondegeneracy. -/
lemma glue_operator_of_pairing [DecidableEq ε]
    (K : (ε → ℝ) →ₗ[ℝ] (ε → ℝ))
    (Kloc : ι → (ε → ℝ) →ₗ[ℝ] (ε → ℝ)) (F : ι → ε → ℝ)
    (hpair : ∀ A, P.globalDot A (K (P.glue F)) =
      ∑ Q, P.mass Q * P.localDot Q A (Kloc Q (F Q))) :
    P.glue (fun Q => Kloc Q (F Q)) = K (P.glue F) := by
  symm
  apply P.eq_of_globalDot_eq_left
  intro A
  rw [hpair A, P.globalDot_comm A, P.globalDot_glue]
  apply Finset.sum_congr rfl
  intro Q hQ
  rw [P.localDot_comm Q A]

/-- Residual averaging stated using the pairings in `(celk)`, without adding a
separate vector-compatibility assumption. -/
lemma glue_residual_of_pairing [DecidableEq ε] (ν : ℝ)
    (K : (ε → ℝ) →ₗ[ℝ] (ε → ℝ))
    (Kloc : ι → (ε → ℝ) →ₗ[ℝ] (ε → ℝ)) (F J : ι → ε → ℝ)
    (hpair : ∀ A, P.globalDot A (K (P.glue F)) =
      ∑ Q, P.mass Q * P.localDot Q A (Kloc Q (F Q))) :
    P.glue (fun Q => residual ν (Kloc Q) (F Q) (J Q)) =
      residual ν K (P.glue F) (P.glue J) :=
  P.glue_residual ν K Kloc F J (P.glue_operator_of_pairing K Kloc F hpair)

/-- When plaquettes (unlike boundary edges) have a unique owner, face
form decomposition is just the one nonzero local contribution and agreement
of the glued field on that plaquette. -/
lemma face_decompose_of_unique {φ : Type*} [Fintype φ]
    (face : φ → (ε → ℝ) → (ε → ℝ) → ℝ)
    (faceLoc : ι → φ → (ε → ℝ) → (ε → ℝ) → ℝ) (F : ι → ε → ℝ)
    (owner : φ → ι)
    (hother : ∀ x A Q, Q ≠ owner x → faceLoc Q x A (F Q) = 0)
    (howner : ∀ x A, faceLoc (owner x) x A (F (owner x)) = face x A (P.glue F)) :
    ∀ x A, face x A (P.glue F) = ∑ Q, faceLoc Q x A (F Q) := by
  intro x A
  rw [← howner x A]
  symm
  apply Finset.sum_eq_single_of_mem (owner x) (Finset.mem_univ (owner x))
  intro Q hQ hne
  exact hother x A Q hne

/-- Plaquette-form version of residual compatibility.  The factors `-2/|U|`
and `-2/|Q|` cancel exactly with `mass * localDot`; no informal normalization
step is left in the adapter. -/
lemma glue_operator_pairing_of_faces {φ : Type*} [Fintype φ]
    (K : (ε → ℝ) →ₗ[ℝ] (ε → ℝ))
    (Kloc : ι → (ε → ℝ) →ₗ[ℝ] (ε → ℝ))
    (face : φ → (ε → ℝ) → (ε → ℝ) → ℝ)
    (faceLoc : ι → φ → (ε → ℝ) → (ε → ℝ) → ℝ) (F : ι → ε → ℝ)
    (hK : ∀ A, P.globalDot A (K (P.glue F)) =
      (-2 / P.volume) * ∑ x, face x A (P.glue F))
    (hKloc : ∀ Q A, P.localDot Q A (Kloc Q (F Q)) =
      (-2 / P.cellVolume Q) * ∑ x, faceLoc Q x A (F Q))
    (hface : ∀ x A, face x A (P.glue F) = ∑ Q, faceLoc Q x A (F Q)) :
    ∀ A, P.globalDot A (K (P.glue F)) =
      ∑ Q, P.mass Q * P.localDot Q A (Kloc Q (F Q)) := by
  have hcoeff (Q : ι) : P.mass Q * (-2 / P.cellVolume Q) = -2 / P.volume := by
    unfold mass
    field_simp [(P.cellVolume_pos Q).ne', P.volume_pos.ne']
  intro A
  rw [hK]
  calc
    (-2 / P.volume) * ∑ x, face x A (P.glue F) =
        (-2 / P.volume) * ∑ x, ∑ Q, faceLoc Q x A (F Q) := by
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      exact hface x A
    _ = (-2 / P.volume) * ∑ Q, ∑ x, faceLoc Q x A (F Q) := by
      rw [Finset.sum_comm]
    _ = ∑ Q, P.mass Q * P.localDot Q A (Kloc Q (F Q)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Q hQ
      rw [hKloc]
      calc
        (-2 / P.volume) * ∑ x, faceLoc Q x A (F Q) =
            (P.mass Q * (-2 / P.cellVolume Q)) * ∑ x, faceLoc Q x A (F Q) := by
          rw [hcoeff]
        _ = P.mass Q * ((-2 / P.cellVolume Q) * ∑ x, faceLoc Q x A (F Q)) := by
          ring

/-- Residual averaging directly from the plaquette formula. -/
lemma glue_residual_of_faces {φ : Type*} [Fintype φ] [DecidableEq ε] (ν : ℝ)
    (K : (ε → ℝ) →ₗ[ℝ] (ε → ℝ))
    (Kloc : ι → (ε → ℝ) →ₗ[ℝ] (ε → ℝ))
    (face : φ → (ε → ℝ) → (ε → ℝ) → ℝ)
    (faceLoc : ι → φ → (ε → ℝ) → (ε → ℝ) → ℝ) (F J : ι → ε → ℝ)
    (hK : ∀ A, P.globalDot A (K (P.glue F)) =
      (-2 / P.volume) * ∑ x, face x A (P.glue F))
    (hKloc : ∀ Q A, P.localDot Q A (Kloc Q (F Q)) =
      (-2 / P.cellVolume Q) * ∑ x, faceLoc Q x A (F Q))
    (hface : ∀ x A, face x A (P.glue F) = ∑ Q, faceLoc Q x A (F Q)) :
    P.glue (fun Q => residual ν (Kloc Q) (F Q) (J Q)) =
      residual ν K (P.glue F) (P.glue J) :=
  P.glue_residual_of_pairing ν K Kloc F J
    (P.glue_operator_pairing_of_faces K Kloc face faceLoc F hK hKloc hface)

/-- Orthogonal complement of a potential space for a local normalized edge
pairing.  This is a real submodule, not an abstract label. -/
def localOrth (Q : ι) (V : Submodule ℝ (ε → ℝ)) : Submodule ℝ (ε → ℝ) where
  carrier := {j | ∀ f ∈ V, P.localDot Q f j = 0}
  zero_mem' := by
    intro f hf
    exact P.localDot_zero_right Q f
  add_mem' := by
    intro a b ha hb f hf
    rw [P.localDot_add_right, ha f hf, hb f hf, add_zero]
  smul_mem' := by
    intro c a ha f hf
    rw [P.localDot_smul_right, ha f hf, mul_zero]

/-- Orthogonal complement for the global normalized edge pairing. -/
def globalOrth (V : Submodule ℝ (ε → ℝ)) : Submodule ℝ (ε → ℝ) where
  carrier := {j | ∀ f ∈ V, P.globalDot f j = 0}
  zero_mem' := by
    intro f hf
    exact P.globalDot_zero_right f
  add_mem' := by
    intro a b ha hb f hf
    rw [P.globalDot_add_right, ha f hf, hb f hf, add_zero]
  smul_mem' := by
    intro c a ha f hf
    rw [P.globalDot_smul_right, ha f hf, mul_zero]

/-- The normalized local weighted edge mean. -/
def localMean (Q : ι) (F : ε → ℝ) : ℝ :=
  (P.cellVolume Q)⁻¹ * ∑ e, P.cellWeight Q e * F e

/-- The normalized global weighted edge mean. -/
def globalMean (F : ε → ℝ) : ℝ :=
  P.volume⁻¹ * ∑ e, P.weight e * F e

lemma localMean_eq_zero_of_mem_localOrth (Q : ι) (V : Submodule ℝ (ε → ℝ))
    (hone : (fun _ => 1) ∈ V) {j : ε → ℝ} (hj : j ∈ P.localOrth Q V) :
    P.localMean Q j = 0 := by
  have hzero := hj (fun _ => 1) hone
  simpa [localMean, localDot] using hzero

lemma globalMean_eq_zero_of_mem_globalOrth (V : Submodule ℝ (ε → ℝ))
    (hone : (fun _ => 1) ∈ V) {j : ε → ℝ} (hj : j ∈ P.globalOrth V) :
    P.globalMean j = 0 := by
  have hzero := hj (fun _ => 1) hone
  simpa [globalMean, globalDot] using hzero

/-- The weighted glued zero-mean flux is globally solenoidal.  Restriction of
an all-gradient test to each cell is the only geometric input required. -/
lemma glue_mem_globalOrth (j : ι → ε → ℝ)
    (V : Submodule ℝ (ε → ℝ)) (Vloc : ι → Submodule ℝ (ε → ℝ))
    (hj : ∀ Q, j Q ∈ P.localOrth Q (Vloc Q))
    (hrestrict : ∀ f ∈ V, ∀ Q, f ∈ Vloc Q) :
    P.glue j ∈ P.globalOrth V := by
  change ∀ f ∈ V, P.globalDot f (P.glue j) = 0
  intro f hf
  rw [P.globalDot_comm, P.globalDot_glue]
  apply Finset.sum_eq_zero
  intro Q hQ
  rw [P.localDot_comm Q (j Q) f, hj Q f (hrestrict f hf Q), mul_zero]

end EdgePartition

section PotentialGluing

variable {V : Type*}

/-- The oriented discrete difference associated with an edge. -/
def discreteGradient (src dst : ε → V) (u : V → ℝ) : ε → ℝ := fun e =>
  u (dst e) - u (src e)

/-- Zero-extended local potentials are already functions on the global vertex
type, so their global representative is their sum. -/
def zeroExtendedPotential (u : ι → V → ℝ) : V → ℝ := fun v => ∑ Q, u Q v

lemma zeroExtendedPotential_eq_zero (interior : ι → V → Prop) (u : ι → V → ℝ)
    (hu : ∀ Q v, ¬ interior Q v → u Q v = 0) (v : V)
    (hv : ∀ Q, ¬ interior Q v) : zeroExtendedPotential u v = 0 := by
  unfold zeroExtendedPotential
  apply Finset.sum_eq_zero
  intro Q hQ
  exact hu Q v (hv Q)

omit [Fintype ι] [Fintype ε] in
lemma discreteGradient_eq_zero_of_support {src dst : ε → V}
    (interior : ι → V → Prop) (u : ι → V → ℝ)
    (hu : ∀ Q v, ¬ interior Q v → u Q v = 0) (Q : ι) (e : ε)
    (hs : ¬ interior Q (src e)) (ht : ¬ interior Q (dst e)) :
    discreteGradient src dst (u Q) e = 0 := by
  rw [discreteGradient, hu Q _ ht, hu Q _ hs, sub_zero]

omit [Fintype ε] in
@[simp] lemma discreteGradient_zeroExtendedPotential (src dst : ε → V)
    (u : ι → V → ℝ) :
    discreteGradient src dst (zeroExtendedPotential u) =
      ∑ Q, discreteGradient src dst (u Q) := by
  funext e
  simp [discreteGradient, zeroExtendedPotential, Finset.sum_sub_distrib]

omit [Fintype ε] in
lemma discreteGradient_zeroExtendedPotential_mem (src dst : ε → V)
    (U : Submodule ℝ (ε → ℝ)) (u : ι → V → ℝ)
    (hu : ∀ Q, discreteGradient src dst (u Q) ∈ U) :
    discreteGradient src dst (zeroExtendedPotential u) ∈ U := by
  rw [discreteGradient_zeroExtendedPotential]
  exact U.sum_mem fun Q hQ => hu Q

namespace EdgePartition

variable (P : EdgePartition ι ε)

/-- Every nonzero global edge weight has at least one incident local weight. -/
lemma exists_cellWeight_ne_zero (e : ε) : ∃ Q, P.cellWeight Q e ≠ 0 := by
  by_contra! h
  have hc := P.weight_cover e
  simp [h] at hc
  linarith [P.weight_pos e]

/-- At a shared edge all local zero-boundary gradients vanish.  At an edge
incident to only one cell, the single glue coefficient is one.  These two
facts give exact zero-extension of potential gradients. -/
lemma sum_gradient_eq_sum_coeff_gradient (src dst : ε → V) (u : ι → V → ℝ)
    (hout : ∀ Q e, P.cellWeight Q e = 0 → discreteGradient src dst (u Q) e = 0)
    (hshared : ∀ Q Q' e, Q ≠ Q' → P.cellWeight Q e ≠ 0 →
      P.cellWeight Q' e ≠ 0 → discreteGradient src dst (u Q) e = 0)
    (e : ε) :
    (∑ Q, discreteGradient src dst (u Q) e) =
      ∑ Q, P.coeff Q e * discreteGradient src dst (u Q) e := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := P.exists_cellWeight_ne_zero e
  by_cases hm : ∃ Q, Q ≠ Q₀ ∧ P.cellWeight Q e ≠ 0
  · obtain ⟨Q₁, hne, hQ₁⟩ := hm
    have hz : ∀ Q, discreteGradient src dst (u Q) e = 0 := by
      intro Q
      by_cases hQ : Q = Q₀
      · subst Q
        exact hshared Q₀ Q₁ e hne.symm hQ₀ hQ₁
      by_cases hw : P.cellWeight Q e = 0
      · exact hout Q e hw
      exact hshared Q Q₀ e hQ hw hQ₀
    simp [hz]
  · push Not at hm
    have hout' : ∀ Q, Q ≠ Q₀ → discreteGradient src dst (u Q) e = 0 :=
      fun Q hQ => hout Q e (hm Q hQ)
    have hcoeff : ∀ Q, Q ≠ Q₀ → P.coeff Q e = 0 := by
      intro Q hQ
      simp [coeff, hm Q hQ]
    have hsumC : ∑ Q, P.coeff Q e = P.coeff Q₀ e := by
      apply Finset.sum_eq_single_of_mem Q₀ (Finset.mem_univ Q₀)
      intro Q hQ hne
      exact hcoeff Q hne
    have hc : P.coeff Q₀ e = 1 := by
      rw [← hsumC]
      exact P.sum_coeff e
    calc
      (∑ Q, discreteGradient src dst (u Q) e) =
          discreteGradient src dst (u Q₀) e := by
        apply Finset.sum_eq_single_of_mem Q₀ (Finset.mem_univ Q₀)
        intro Q hQ hne
        exact hout' Q hne
      _ = P.coeff Q₀ e * discreteGradient src dst (u Q₀) e := by rw [hc, one_mul]
      _ = ∑ Q, P.coeff Q e * discreteGradient src dst (u Q) e := by
        symm
        apply Finset.sum_eq_single_of_mem Q₀ (Finset.mem_univ Q₀)
        intro Q hQ hne
        rw [hcoeff Q hne, zero_mul]

/-- Exact gluing of local discrete gradients. -/
lemma glue_zeroBoundaryGradient (src dst : ε → V) (u : ι → V → ℝ)
    (hout : ∀ Q e, P.cellWeight Q e = 0 → discreteGradient src dst (u Q) e = 0)
    (hshared : ∀ Q Q' e, Q ≠ Q' → P.cellWeight Q e ≠ 0 →
      P.cellWeight Q' e ≠ 0 → discreteGradient src dst (u Q) e = 0) :
    P.glue (fun Q => discreteGradient src dst (u Q)) =
      discreteGradient src dst (zeroExtendedPotential u) := by
  funext e
  unfold glue discreteGradient zeroExtendedPotential
  rw [← Finset.sum_sub_distrib]
  exact (P.sum_gradient_eq_sum_coeff_gradient src dst u hout hshared e).symm

/-- Vertex-support formulation of the zero-boundary gluing hypotheses.  The
two conditions say that a nonincident edge has no interior endpoint, and that
a properly shared edge has no endpoint interior to either incident cell.
These are precisely the aligned rectangular-cell boundary conditions. -/
lemma glue_zeroBoundaryGradient_of_support (src dst : ε → V)
    (interior : ι → V → Prop) (u : ι → V → ℝ)
    (hu : ∀ Q v, ¬ interior Q v → u Q v = 0)
    (houtside : ∀ Q e, P.cellWeight Q e = 0 →
      ¬ interior Q (src e) ∧ ¬ interior Q (dst e))
    (hshared : ∀ Q Q' e, Q ≠ Q' → P.cellWeight Q e ≠ 0 → P.cellWeight Q' e ≠ 0 →
      ¬ interior Q (src e) ∧ ¬ interior Q (dst e)) :
    P.glue (fun Q => discreteGradient src dst (u Q)) =
      discreteGradient src dst (zeroExtendedPotential u) := by
  apply P.glue_zeroBoundaryGradient src dst u
  · intro Q e he
    exact discreteGradient_eq_zero_of_support interior u hu Q e
      (houtside Q e he).1 (houtside Q e he).2
  · intro Q Q' e hne hQ hQ'
    exact discreteGradient_eq_zero_of_support interior u hu Q e
      (hshared Q Q' e hne hQ hQ').1 (hshared Q Q' e hne hQ hQ').2

/-- The first glued field remains an affine datum plus an admissible discrete
zero-boundary gradient. -/
lemma glue_potentialField (src dst : ε → V) (p : ε → ℝ) (u : ι → V → ℝ)
    (hout : ∀ Q e, P.cellWeight Q e = 0 → discreteGradient src dst (u Q) e = 0)
    (hshared : ∀ Q Q' e, Q ≠ Q' → P.cellWeight Q e ≠ 0 →
      P.cellWeight Q' e ≠ 0 → discreteGradient src dst (u Q) e = 0) :
    P.glue (fun Q => p + discreteGradient src dst (u Q)) =
      p + discreteGradient src dst (zeroExtendedPotential u) := by
  have h := P.glue_add (fun _ => p) (fun Q => discreteGradient src dst (u Q))
  rw [P.glue_const, P.glue_zeroBoundaryGradient src dst u hout hshared] at h
  exact h

end EdgePartition

end PotentialGluing

section CellEnergy

namespace EdgePartition

variable (P : EdgePartition ι ε)

/-- The local residual energy `ν (‖F‖_Q² + ‖R‖_Q²)`. -/
def localEnergy (ν : ℝ) (Q : ι) (F R : ε → ℝ) : ℝ :=
  ν * (P.localSq Q F + P.localSq Q R)

/-- The global residual energy `ν (‖F‖_U² + ‖R‖_U²)`. -/
def globalEnergy (ν : ℝ) (F R : ε → ℝ) : ℝ :=
  ν * (P.globalSq F + P.globalSq R)

lemma localEnergy_nonneg {ν : ℝ} (hν : 0 ≤ ν) (Q : ι) (F R : ε → ℝ) :
    0 ≤ P.localEnergy ν Q F R :=
  mul_nonneg hν (add_nonneg (P.localSq_nonneg Q F) (P.localSq_nonneg Q R))

lemma globalEnergy_nonneg {ν : ℝ} (hν : 0 ≤ ν) (F R : ε → ℝ) :
    0 ≤ P.globalEnergy ν F R :=
  mul_nonneg hν (add_nonneg (P.globalSq_nonneg F) (P.globalSq_nonneg R))

lemma globalSq_add_smul (c : ℝ) (F G : ε → ℝ) :
    P.globalSq (F + c • G) = P.globalSq F + 2 * c * P.globalDot F G +
      c ^ 2 * P.globalSq G := by
  unfold globalSq
  simp only [P.globalDot_add_left, P.globalDot_add_right,
    P.globalDot_smul_left, P.globalDot_smul_right]
  rw [P.globalDot_comm G F]
  ring

lemma globalEnergy_line (ν t : ℝ) (F R A B : ε → ℝ) :
    P.globalEnergy ν (F + t • A) (R + t • B) =
      P.globalEnergy ν F R +
        ν * (2 * t * (P.globalDot F A + P.globalDot R B) +
          t ^ 2 * (P.globalSq A + P.globalSq B)) := by
  unfold globalEnergy
  rw [P.globalSq_add_smul, P.globalSq_add_smul]
  ring

/-- A quadratic minimum forces its linear coefficient to vanish. -/
lemma cross_eq_zero_of_quadratic_min {z c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ 2 * t * z + t ^ 2 * c) : z = 0 := by
  have hd : 0 < c + 1 := by linarith
  have htest := h (-z / (c + 1))
  have heval : 2 * (-z / (c + 1)) * z + (-z / (c + 1)) ^ 2 * c =
      -z ^ 2 * (c + 2) / (c + 1) ^ 2 := by
    field_simp
    ring
  rw [heval] at htest
  by_contra hz
  have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz
  have hc2 : 0 < c + 2 := by linarith
  have hneg : -z ^ 2 * (c + 2) / (c + 1) ^ 2 < 0 := by
    apply div_neg_of_neg_of_pos
    · have hp : 0 < z ^ 2 * (c + 2) := mul_pos hz2 hc2
      linarith
    · positivity
  exact (not_lt_of_ge htest) hneg

/-- Global Euler identity obtained by testing the global minimum along the
line to the glued competitor. -/
lemma globalEuler_of_line_min {ν : ℝ} (hν : 0 < ν) (F R Fg Rg : ε → ℝ)
    (hmin : ∀ t : ℝ, P.globalEnergy ν F R ≤
      P.globalEnergy ν (F + t • (Fg - F)) (R + t • (Rg - R))) :
    P.globalDot F Fg + P.globalDot R Rg = P.globalSq F + P.globalSq R := by
  let z := P.globalDot F (Fg - F) + P.globalDot R (Rg - R)
  let c := P.globalSq (Fg - F) + P.globalSq (Rg - R)
  have hc : 0 ≤ c := add_nonneg (P.globalSq_nonneg _) (P.globalSq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * z + t ^ 2 * c := by
    intro t
    have h := hmin t
    rw [P.globalEnergy_line] at h
    have hn : 0 ≤ ν * (2 * t * z + t ^ 2 * c) := by
      dsimp [z, c]
      linarith
    exact nonneg_of_mul_nonneg_right hn hν
  have hz := cross_eq_zero_of_quadratic_min hc hquad
  dsimp [z] at hz
  rw [P.globalDot_sub_right, P.globalDot_sub_right] at hz
  unfold globalSq
  linarith

/-- Exact finite-cell gluing gap `(celstr)`, once the global Euler pairing has
been supplied. -/
lemma celstr_of_euler (ν : ℝ) (F R : ι → ε → ℝ) (f r : ε → ℝ)
    (hEuler : (∑ Q, P.mass Q *
      (P.localDot Q (F Q) f + P.localDot Q (R Q) r)) = P.globalSq f + P.globalSq r) :
    (∑ Q, P.mass Q * P.localEnergy ν Q (F Q) (R Q)) - P.globalEnergy ν f r =
      ∑ Q, P.mass Q * P.localEnergy ν Q (F Q - f) (R Q - r) := by
  have hpoint : ∀ Q, P.mass Q * P.localEnergy ν Q (F Q - f) (R Q - r) =
      P.mass Q * P.localEnergy ν Q (F Q) (R Q) +
        ν * (P.mass Q * P.localSq Q f) + ν * (P.mass Q * P.localSq Q r) -
        2 * ν * (P.mass Q * (P.localDot Q (F Q) f + P.localDot Q (R Q) r)) := by
    intro Q
    unfold localEnergy
    rw [P.localSq_sub, P.localSq_sub]
    ring
  have hsum : (∑ Q, P.mass Q * P.localEnergy ν Q (F Q - f) (R Q - r)) =
      (∑ Q, P.mass Q * P.localEnergy ν Q (F Q) (R Q)) +
        ν * (∑ Q, P.mass Q * P.localSq Q f) +
        ν * (∑ Q, P.mass Q * P.localSq Q r) -
        2 * ν * (∑ Q, P.mass Q *
          (P.localDot Q (F Q) f + P.localDot Q (R Q) r)) := by
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [hsum, P.weighted_localSq_constant, P.weighted_localSq_constant, hEuler]
  unfold globalEnergy
  ring

/-- The right side of `celstr` is nonnegative with the actual cell signs. -/
lemma celstr_gap_nonneg {ν : ℝ} (hν : 0 ≤ ν) (F R : ι → ε → ℝ) (f r : ε → ℝ) :
    0 ≤ ∑ Q, P.mass Q * P.localEnergy ν Q (F Q - f) (R Q - r) := by
  apply Finset.sum_nonneg
  intro Q hQ
  exact mul_nonneg (P.mass_nonneg Q) (P.localEnergy_nonneg hν Q _ _)

/-- In particular, the coarse energy is bounded by the normalized sum of fine
cell energies. -/
lemma globalEnergy_le_local_of_euler {ν : ℝ} (hν : 0 ≤ ν)
    (F R : ι → ε → ℝ) (f r : ε → ℝ)
    (hEuler : (∑ Q, P.mass Q *
      (P.localDot Q (F Q) f + P.localDot Q (R Q) r)) = P.globalSq f + P.globalSq r) :
    P.globalEnergy ν f r ≤ ∑ Q, P.mass Q * P.localEnergy ν Q (F Q) (R Q) := by
  have hgap := P.celstr_of_euler ν F R f r hEuler
  have hn := P.celstr_gap_nonneg hν F R f r
  linarith

end EdgePartition

end CellEnergy

section VariationalGluing

/-- Admissibility in the zero-boundary cell variational problem. -/
def Competitor {ε : Type*} (p q : ε → ℝ)
    (U S : Submodule ℝ (ε → ℝ)) (F J : ε → ℝ) : Prop :=
  ∃ u ∈ U, ∃ j ∈ S, F = p + u ∧ J = q + j

lemma Competitor.line {ε : Type*} {p q : ε → ℝ} {U S : Submodule ℝ (ε → ℝ)}
    {F J Fg Jg : ε → ℝ} (h : Competitor p q U S F J)
    (hg : Competitor p q U S Fg Jg) (t : ℝ) :
    Competitor p q U S (F + t • (Fg - F)) (J + t • (Jg - J)) := by
  rcases h with ⟨u, hu, j, hj, rfl, rfl⟩
  rcases hg with ⟨v, hv, k, hk, rfl, rfl⟩
  refine ⟨u + t • (v - u), U.add_mem hu (U.smul_mem t (U.sub_mem hv hu)),
    j + t • (k - j), S.add_mem hj (S.smul_mem t (S.sub_mem hk hj)), ?_, ?_⟩
  · module
  · module

lemma residual_line {ε : Type*} (ν : ℝ) (K : (ε → ℝ) →ₗ[ℝ] (ε → ℝ))
    (F J Fg Jg : ε → ℝ) (t : ℝ) :
    residual ν K (F + t • (Fg - F)) (J + t • (Jg - J)) =
      residual ν K F J + t • (residual ν K Fg Jg - residual ν K F J) := by
  unfold residual
  simp only [map_add, map_sub, map_smul]
  module

namespace EdgePartition

variable (P : EdgePartition ι ε)

/-- The explicit potential/flux construction is admissible for the global
cell problem.  `U` is the global zero-boundary gradient space and the flux
space is the actual weighted orthogonal complement of the all-gradient space. -/
lemma gluedCompetitor {V : Type*} {src dst : ε → V} {p q : ε → ℝ}
    {U : Submodule ℝ (ε → ℝ)} {Vpot : Submodule ℝ (ε → ℝ)}
    {Vloc : ι → Submodule ℝ (ε → ℝ)} (u : ι → V → ℝ) (j : ι → ε → ℝ)
    (hu : ∀ Q, discreteGradient src dst (u Q) ∈ U)
    (hout : ∀ Q e, P.cellWeight Q e = 0 → discreteGradient src dst (u Q) e = 0)
    (hshared : ∀ Q Q' e, Q ≠ Q' → P.cellWeight Q e ≠ 0 →
      P.cellWeight Q' e ≠ 0 → discreteGradient src dst (u Q) e = 0)
    (hj : ∀ Q, j Q ∈ P.localOrth Q (Vloc Q))
    (hrestrict : ∀ f ∈ Vpot, ∀ Q, f ∈ Vloc Q) :
    Competitor p q U (P.globalOrth Vpot)
      (P.glue (fun Q => p + discreteGradient src dst (u Q)))
      (P.glue (fun Q => q + j Q)) := by
  have hgrad : discreteGradient src dst (zeroExtendedPotential u) ∈ U :=
    discreteGradient_zeroExtendedPotential_mem src dst U u hu
  have hflux : P.glue j ∈ P.globalOrth Vpot :=
    P.glue_mem_globalOrth j Vpot Vloc hj hrestrict
  refine ⟨discreteGradient src dst (zeroExtendedPotential u), hgrad, P.glue j, hflux,
    P.glue_potentialField src dst p u hout hshared, ?_⟩
  have hadd := P.glue_add (fun _ => q) j
  rw [P.glue_const] at hadd
  exact hadd

/-- Derive the Euler pairing from the actual cell minimum, rather than
postulating it. -/
lemma glueEuler_of_cellMin {ν : ℝ} (hν : 0 < ν)
    (K : (ε → ℝ) →ₗ[ℝ] (ε → ℝ)) (p q : ε → ℝ)
    (U S : Submodule ℝ (ε → ℝ)) (F J R : ι → ε → ℝ) (f j : ε → ℝ)
    (hR : P.glue R = residual ν K (P.glue F) (P.glue J))
    (hcompGlue : Competitor p q U S (P.glue F) (P.glue J))
    (hcompBase : Competitor p q U S f j)
    (hmin : ∀ F' J', Competitor p q U S F' J' →
      P.globalEnergy ν f (residual ν K f j) ≤
        P.globalEnergy ν F' (residual ν K F' J')) :
    P.globalDot f (P.glue F) + P.globalDot (residual ν K f j) (P.glue R) =
      P.globalSq f + P.globalSq (residual ν K f j) := by
  apply P.globalEuler_of_line_min hν
  intro t
  have hc : Competitor p q U S (f + t • (P.glue F - f))
      (j + t • (P.glue J - j)) := hcompBase.line hcompGlue t
  have h := hmin _ _ hc
  rw [residual_line, ← hR] at h
  exact h

/-- Full energy form of `(celstr)`.  `R` is the local residual family and its
weighted average is the residual of the glued fields. -/
lemma celstr_of_cellMin {ν : ℝ} (hν : 0 < ν)
    (K : (ε → ℝ) →ₗ[ℝ] (ε → ℝ)) (p q : ε → ℝ)
    (U S : Submodule ℝ (ε → ℝ)) (F J R : ι → ε → ℝ) (f j : ε → ℝ)
    (hR : P.glue R = residual ν K (P.glue F) (P.glue J))
    (hcompGlue : Competitor p q U S (P.glue F) (P.glue J))
    (hcompBase : Competitor p q U S f j)
    (hmin : ∀ F' J', Competitor p q U S F' J' →
      P.globalEnergy ν f (residual ν K f j) ≤
        P.globalEnergy ν F' (residual ν K F' J')) :
    (∑ Q, P.mass Q * P.localEnergy ν Q (F Q) (R Q)) -
        P.globalEnergy ν f (residual ν K f j) =
      ∑ Q, P.mass Q * P.localEnergy ν Q (F Q - f)
        (R Q - residual ν K f j) := by
  apply P.celstr_of_euler
  have he := P.glueEuler_of_cellMin hν K p q U S F J R f j hR hcompGlue hcompBase hmin
  rw [P.globalDot_comm f, P.globalDot_comm (residual ν K f j)] at he
  calc
    (∑ Q, P.mass Q * (P.localDot Q (F Q) f + P.localDot Q (R Q) (residual ν K f j))) =
        (∑ Q, P.mass Q * P.localDot Q (F Q) f) +
          ∑ Q, P.mass Q * P.localDot Q (R Q) (residual ν K f j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro Q hQ
      ring
    _ = P.globalSq f + P.globalSq (residual ν K f j) := by
      rw [← P.globalDot_glue F f, ← P.globalDot_glue R (residual ν K f j)]
      exact he

/-- Coarse/fine energy order obtained directly from the global cell minimum. -/
lemma globalEnergy_le_local_of_cellMin {ν : ℝ} (hν : 0 < ν)
    (K : (ε → ℝ) →ₗ[ℝ] (ε → ℝ)) (p q : ε → ℝ)
    (U S : Submodule ℝ (ε → ℝ)) (F J R : ι → ε → ℝ) (f j : ε → ℝ)
    (hR : P.glue R = residual ν K (P.glue F) (P.glue J))
    (hcompGlue : Competitor p q U S (P.glue F) (P.glue J))
    (hcompBase : Competitor p q U S f j)
    (hmin : ∀ F' J', Competitor p q U S F' J' →
      P.globalEnergy ν f (residual ν K f j) ≤
        P.globalEnergy ν F' (residual ν K F' J')) :
    P.globalEnergy ν f (residual ν K f j) ≤
      ∑ Q, P.mass Q * P.localEnergy ν Q (F Q) (R Q) := by
  have h := P.celstr_of_cellMin hν K p q U S F J R f j hR hcompGlue hcompBase hmin
  have hn := P.celstr_gap_nonneg hν.le F R f (residual ν K f j)
  linarith

/-- Integrated discrete `celstr`.  Local potentials are zero-extended and
local fluxes are averaged with their exact shared-edge weights.  The only
remaining geometric hypothesis about the stream operator is `hpair`, namely
the local/global form of the plaquette definition `(celk)`. -/
lemma celstr_discrete [DecidableEq ε] {V : Type*} {src dst : ε → V}
    {ν : ℝ} (hν : 0 < ν) (K : (ε → ℝ) →ₗ[ℝ] (ε → ℝ))
    (Kloc : ι → (ε → ℝ) →ₗ[ℝ] (ε → ℝ)) (p q : ε → ℝ)
    (U Vpot : Submodule ℝ (ε → ℝ)) (Vloc : ι → Submodule ℝ (ε → ℝ))
    (u : ι → V → ℝ) (j : ι → ε → ℝ) (f jbase : ε → ℝ)
    (hu : ∀ Q, discreteGradient src dst (u Q) ∈ U)
    (hout : ∀ Q e, P.cellWeight Q e = 0 → discreteGradient src dst (u Q) e = 0)
    (hshared : ∀ Q Q' e, Q ≠ Q' → P.cellWeight Q e ≠ 0 →
      P.cellWeight Q' e ≠ 0 → discreteGradient src dst (u Q) e = 0)
    (hj : ∀ Q, j Q ∈ P.localOrth Q (Vloc Q))
    (hrestrict : ∀ g ∈ Vpot, ∀ Q, g ∈ Vloc Q)
    (hpair : ∀ A, P.globalDot A (K (P.glue (fun Q => p + discreteGradient src dst (u Q)))) =
      ∑ Q, P.mass Q * P.localDot Q A (Kloc Q (p + discreteGradient src dst (u Q))))
    (hcompBase : Competitor p q U (P.globalOrth Vpot) f jbase)
    (hmin : ∀ F' J', Competitor p q U (P.globalOrth Vpot) F' J' →
      P.globalEnergy ν f (residual ν K f jbase) ≤
        P.globalEnergy ν F' (residual ν K F' J')) :
    (∑ Q, P.mass Q * P.localEnergy ν Q (p + discreteGradient src dst (u Q))
        (residual ν (Kloc Q) (p + discreteGradient src dst (u Q)) (q + j Q))) -
        P.globalEnergy ν f (residual ν K f jbase) =
      ∑ Q, P.mass Q * P.localEnergy ν Q (p + discreteGradient src dst (u Q) - f)
        (residual ν (Kloc Q) (p + discreteGradient src dst (u Q)) (q + j Q) -
          residual ν K f jbase) := by
  have hc := P.gluedCompetitor (p := p) (q := q) u j hu hout hshared hj hrestrict
  have hR := P.glue_residual_of_pairing ν K Kloc
    (fun Q => p + discreteGradient src dst (u Q)) (fun Q => q + j Q) hpair
  exact P.celstr_of_cellMin hν K p q U (P.globalOrth Vpot)
    (fun Q => p + discreteGradient src dst (u Q)) (fun Q => q + j Q)
    (fun Q => residual ν (Kloc Q) (p + discreteGradient src dst (u Q)) (q + j Q))
    f jbase hR hc hcompBase hmin

end EdgePartition

end VariationalGluing

end
end CellGluing
end SquareIce
