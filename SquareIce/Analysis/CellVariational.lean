import Mathlib

/-!
# Algebraic core of the finite-cell variational problem

This file isolates three exact steps of Section 5 of Nguyen's square-ice paper:
residual energy duality (`celj`), weighted gluing (`celstr`), and the
constant-height gauge transformation (`celgaug`).  The results are stated for
real inner-product spaces and do not presuppose any scaling or mixing estimate.

The weighted gluing theorem deliberately exposes the Euler pairing and the
partition-of-unity identities as hypotheses.  Thus it proves the algebraic
passage, rather than hiding the analytic construction of glued minimizers.
-/

namespace SquareIce
namespace Cell

noncomputable section

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The residual gradient `R = ν⁻¹ (J - K F)`. -/
def residual (ν : ℝ) (K : E →ₗ[ℝ] E) (F J : E) : E :=
  ν⁻¹ • (J - K F)

/-- The cell energy `ν ‖F‖² + ν⁻¹ ‖J - K F‖²`. -/
def streamEnergy (ν : ℝ) (K : E →ₗ[ℝ] E) (F J : E) : ℝ :=
  ν * ‖F‖ ^ 2 + ν⁻¹ * ‖J - K F‖ ^ 2

/-- The same cell energy, written in terms of the residual gradient. -/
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
  unfold streamEnergy
  exact add_nonneg (mul_nonneg hν (sq_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hν) (sq_nonneg _))

/-- A bilinear skew-symmetry condition, sufficient for all skew cancellations
used below.  It does not require existence of an adjoint. -/
def SkewSymmetric (K : E →ₗ[ℝ] E) : Prop :=
  ∀ x y, inner ℝ (K x) y = - inner ℝ x (K y)

lemma SkewSymmetric.apply_self {K : E →ₗ[ℝ] E} (hK : SkewSymmetric K) (x : E) :
    inner ℝ (K x) x = 0 := by
  have h := hK x x
  rw [real_inner_comm x (K x)] at h ⊢
  linarith

/-- Polarized identity for the norm of a residual difference. -/
lemma norm_residual_sub_sq (ν : ℝ) (F R : E) :
    ν * ‖R - F‖ ^ 2 =
      residualEnergy ν F R - 2 * ν * inner ℝ R F := by
  rw [norm_sub_sq_real]
  unfold residualEnergy
  ring

/-- The exact quadratic identity leading to `celj`.  The term `⟪F,J⟫`
becomes `p ⋅ q` for an admissible zero-boundary cell competitor. -/
lemma residual_sub_energy (ν : ℝ) (K : E →ₗ[ℝ] E) (F J : E)
    (hν : ν ≠ 0) (hK : inner ℝ (K F) F = 0) :
    ν * ‖residual ν K F J - F‖ ^ 2 =
      streamEnergy ν K F J - 2 * inner ℝ F J := by
  rw [norm_residual_sub_sq, ← streamEnergy_eq_residualEnergy ν K F J hν]
  have hpair : ν * inner ℝ (residual ν K F J) F = inner ℝ J F := by
    simp only [residual, real_inner_smul_left, inner_sub_left, hK, sub_zero]
    field_simp
  have hresp : 2 * ν * inner ℝ (residual ν K F J) F = 2 * inner ℝ F J := by
    calc
      _ = 2 * (ν * inner ℝ (residual ν K F J) F) := by ring
      _ = 2 * inner ℝ J F := by rw [hpair]
      _ = 2 * inner ℝ F J := by rw [real_inner_comm F J]
  rw [hresp]

/-- Half the cell energy minus the mean pairing is precisely the peak of the
concave dual quadratic in the paper. -/
lemma dual_peak_eq_energy (ν : ℝ) (K : E →ₗ[ℝ] E) (F J : E)
    (hν : ν ≠ 0) (hK : inner ℝ (K F) F = 0) :
    (ν / 2) * ‖residual ν K F J - F‖ ^ 2 =
      streamEnergy ν K F J / 2 - inner ℝ F J := by
  have h := residual_sub_energy ν K F J hν hK
  linarith

/-- A concave quadratic on a real inner-product space, with the normalization
used in the dual cell problem. -/
def dualObjective (a : ℝ) (b w : E) : ℝ :=
  -a * ‖w‖ ^ 2 + inner ℝ b w

lemma dualObjective_completion {a : ℝ} (ha : a ≠ 0) (b w : E) :
    dualObjective a b w =
      ‖b‖ ^ 2 / (4 * a) - a * ‖w - (2 * a)⁻¹ • b‖ ^ 2 := by
  unfold dualObjective
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm w b,
    norm_smul, mul_pow]
  have hn : ‖(2 * a)⁻¹‖ ^ 2 = ((2 * a)⁻¹) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
  rw [hn]
  field_simp
  ring

/-- Completing the square gives both the exact max imizer and its value.  The
space may be a subtype, so this also applies to the adjoint-harmonic gradient
subspace in `celj`. -/
lemma isGreatest_dualObjective {a : ℝ} (ha : 0 < a) (b : E) :
    IsGreatest (Set.range (dualObjective a b)) (‖b‖ ^ 2 / (4 * a)) := by
  constructor
  · refine ⟨(2 * a)⁻¹ • b, ?_⟩
    rw [dualObjective_completion ha.ne']
    simp
  · rintro _ ⟨w, rfl⟩
    rw [dualObjective_completion ha.ne']
    have hs : 0 ≤ a * ‖w - (2 * a)⁻¹ • b‖ ^ 2 :=
      mul_nonneg ha.le (sq_nonneg _)
    linarith

/-- The coefficient normalization in `celj`: a maximum of
`-ν/2 ‖w‖² + ν ⟪v,w⟫` has value `ν/2 ‖v‖²`. -/
lemma isGreatest_paperDualObjective {ν : ℝ} (hν : 0 < ν) (v : E) :
    IsGreatest
      (Set.range (fun w : E => -(ν / 2) * ‖w‖ ^ 2 + ν * inner ℝ v w))
      ((ν / 2) * ‖v‖ ^ 2) := by
  let b : E := ν • v
  have ha : 0 < ν / 2 := by positivity
  have h := isGreatest_dualObjective (E := E) ha b
  have hb : ∀ w, dualObjective (ν / 2) b w =
      -(ν / 2) * ‖w‖ ^ 2 + ν * inner ℝ v w := by
    intro w
    simp [dualObjective, b, real_inner_smul_left]
  have hvalue : ‖b‖ ^ 2 / (4 * (ν / 2)) = (ν / 2) * ‖v‖ ^ 2 := by
    simp [b, norm_smul, Real.norm_eq_abs, abs_of_pos hν, mul_pow]
    field_simp
    ring
  have hrange : Set.range (dualObjective (ν / 2) b) =
      Set.range (fun w : E => -(ν / 2) * ‖w‖ ^ 2 + ν * inner ℝ v w) := by
    congr 1
    funext w
    exact hb w
  rw [← hvalue, ← hrange]
  exact h

/-- Energies appearing in a cell problem with variation subspaces `U` for the
zero-boundary potential gradient and `S` for the zero-mean solenoidal flux. -/
def cellEnergies (ν : ℝ) (K : E →ₗ[ℝ] E) (p q : E)
    (U S : Submodule ℝ E) : Set ℝ :=
  {e | ∃ u ∈ U, ∃ j ∈ S,
    e = streamEnergy ν K (p + u) (q + j)}

/-- The lower cell energy; no existence of a minimizer is assumed. -/
def cellInf (ν : ℝ) (K : E →ₗ[ℝ] E) (p q : E)
    (U S : Submodule ℝ E) : ℝ :=
  sInf (cellEnergies ν K p q U S)

lemma cellEnergies_nonempty (ν : ℝ) (K : E →ₗ[ℝ] E) (p q : E)
    (U S : Submodule ℝ E) : (cellEnergies ν K p q U S).Nonempty := by
  refine ⟨streamEnergy ν K p q, 0, U.zero_mem, 0, S.zero_mem, ?_⟩
  simp

lemma cellEnergies_bddBelow {ν : ℝ} (hν : 0 ≤ ν) (K : E →ₗ[ℝ] E) (p q : E)
    (U S : Submodule ℝ E) : BddBelow (cellEnergies ν K p q U S) := by
  refine ⟨0, ?_⟩
  rintro e ⟨u, hu, j, hj, rfl⟩
  exact streamEnergy_nonneg hν K _ _

/-- Adding a constant-height operator to the stream and shearing the flux
leave the transformed residual unchanged. -/
lemma streamEnergy_gauge_competitor (ν : ℝ) (K C : E →ₗ[ℝ] E) (F J : E) :
    streamEnergy ν (K + C) F (J + C F) = streamEnergy ν K F J := by
  have hres : J + C F - (K + C) F = J - K F := by
    simp only [LinearMap.add_apply]
    abel
  unfold streamEnergy
  rw [hres]

/-- Exact constant-height gauge covariance at the level of all cell energies.
The hypothesis `U.map C ≤ S` is precisely the discrete boundary cancellation
`K_c ∇u ∈ L²_sol,0` used in the paper. -/
lemma cellEnergies_gauge (ν : ℝ) (K C : E →ₗ[ℝ] E) (p q : E)
    (U S : Submodule ℝ E) (hC : U.map C ≤ S) :
    cellEnergies ν (K + C) p q U S =
      cellEnergies ν K p (q - C p) U S := by
  ext e
  constructor
  · rintro ⟨u, hu, j, hj, rfl⟩
    refine ⟨u, hu, j - C u, S.sub_mem hj (hC ⟨u, hu, rfl⟩), ?_⟩
    have hJ : q + j = (q - C p + (j - C u)) + C (p + u) := by
      simp only [map_add]
      abel
    rw [hJ, streamEnergy_gauge_competitor]
  · rintro ⟨u, hu, j, hj, rfl⟩
    refine ⟨u, hu, j + C u, S.add_mem hj (hC ⟨u, hu, rfl⟩), ?_⟩
    have hJ : q + (j + C u) = (q - C p + j) + C (p + u) := by
      simp only [map_add]
      abel
    rw [hJ, streamEnergy_gauge_competitor]

/-- Infimum form of `celgaug`; this is an equality of sets of energies, not an
assumption that either cell problem has a minimizer. -/
lemma cellInf_gauge (ν : ℝ) (K C : E →ₗ[ℝ] E) (p q : E)
    (U S : Submodule ℝ E) (hC : U.map C ≤ S) :
    cellInf ν (K + C) p q U S = cellInf ν K p (q - C p) U S := by
  unfold cellInf
  rw [cellEnergies_gauge ν K C p q U S hC]

/-- The `L²` direct sum of the gradient and residual spaces. -/
abbrev PairSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  WithLp 2 (E × E)

/-- Package a gradient and its residual in the `L²` direct sum. -/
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

/-- Triangle-inequality form of the perturbation estimate in `celosc2`. -/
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

/-- A residual perturbation controlled in the energy norm gives the exact
one-sided comparison used for both directions of `celosc2`. -/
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

/-- Comparison of conditionally complete infima under a directed competitor
construction. -/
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

/-- Extension of `csInf_le_mul_csInf` to two cell variational problems.  To
obtain the two-sided `celosc2` estimate, apply this theorem in both directions
with the shear-modified competitors described in the paper. -/
lemma cellInf_le_of_competitor_comparison {ν M : ℝ} (hν : 0 < ν) (hM : 0 < M)
    (K K' : E →ₗ[ℝ] E) (p q : E) (U S : Submodule ℝ E)
    (h : ∀ u ∈ U, ∀ j ∈ S, ∃ u' ∈ U, ∃ j' ∈ S,
      streamEnergy ν K' (p + u') (q + j') ≤
        M * streamEnergy ν K (p + u) (q + j)) :
    cellInf ν K' p q U S ≤ M * cellInf ν K p q U S := by
  unfold cellInf
  apply csInf_le_mul_csInf hM (cellEnergies_nonempty ν K p q U S)
    (cellEnergies_bddBelow hν.le K' p q U S)
  rintro a ⟨u, hu, j, hj, rfl⟩
  obtain ⟨u', hu', j', hj', hle⟩ := h u hu j hj
  exact ⟨streamEnergy ν K' (p + u') (q + j'),
    ⟨u', hu', j', hj', rfl⟩, hle⟩

/-- Expansion of a one-parameter quadratic variation. -/
lemma quadratic_expand {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ν t : ℝ) (x v : H) :
    ν * ‖x + t • v‖ ^ 2 = ν * ‖x‖ ^ 2 +
      ν * (2 * t * inner ℝ x v + t ^ 2 * ‖v‖ ^ 2) := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow]
  have ht : ‖t‖ ^ 2 = t ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  rw [ht]
  ring

/-- First-order condition for a quadratic minimum.  This elementary proof uses
both signs through a single explicit negative test scale and needs no calculus. -/
lemma inner_eq_zero_of_quadratic_min {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ν : ℝ} (hν : 0 < ν) (x v : H)
    (hmin : ∀ t : ℝ, ν * ‖x‖ ^ 2 ≤ ν * ‖x + t • v‖ ^ 2) :
    inner ℝ x v = 0 := by
  have hineq (t : ℝ) : 0 ≤ 2 * t * inner ℝ x v + t ^ 2 * ‖v‖ ^ 2 := by
    have h := hmin t
    rw [quadratic_expand] at h
    have hnonneg : 0 ≤ ν * (2 * t * inner ℝ x v + t ^ 2 * ‖v‖ ^ 2) := by
      linarith
    exact nonneg_of_mul_nonneg_right hnonneg hν
  let z := inner ℝ x v
  let c := ‖v‖ ^ 2
  have hc : 0 ≤ c := sq_nonneg _
  have hd : 0 < c + 1 := by positivity
  have h := hineq (-z / (c + 1))
  have heval : 2 * (-z / (c + 1)) * z + (-z / (c + 1)) ^ 2 * c =
      -z ^ 2 * (c + 2) / (c + 1) ^ 2 := by
    field_simp
    ring
  rw [heval] at h
  by_contra hz
  have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz
  have hneg : -z ^ 2 * (c + 2) / (c + 1) ^ 2 < 0 := by
    apply div_neg_of_neg_of_pos
    · have : 0 < z ^ 2 * (c + 2) := mul_pos hz2 (by positivity)
      linarith
    · positivity
  exact (not_lt_of_ge h) hneg

/-- The global minimizer pairs with any glued competitor to give the global
energy. -/
lemma inner_competitor_eq_norm_sq_of_quadratic_min {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ν : ℝ} (hν : 0 < ν)
    (x y : H)
    (hmin : ∀ t : ℝ, ν * ‖x‖ ^ 2 ≤ ν * ‖x + t • (y - x)‖ ^ 2) :
    inner ℝ x y = ‖x‖ ^ 2 := by
  have hzero := inner_eq_zero_of_quadratic_min hν x (y - x) hmin
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hzero
  linarith

/-- Weighted-sum form of the preceding Euler identity. -/
lemma weighted_inner_eq_norm_sq_of_quadratic_min {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ν : ℝ}
    (hν : 0 < ν) (s : Finset ι) (a : ι → ℝ) (Z : ι → H) (x : H)
    (hmin : ∀ t : ℝ, ν * ‖x‖ ^ 2 ≤
      ν * ‖x + t • ((∑ i ∈ s, a i • Z i) - x)‖ ^ 2) :
    (∑ i ∈ s, a i * inner ℝ (Z i) x) = ‖x‖ ^ 2 := by
  have h := inner_competitor_eq_norm_sq_of_quadratic_min hν x
    (∑ i ∈ s, a i • Z i) hmin
  rw [inner_sum] at h
  simp_rw [real_inner_smul_right] at h
  calc
    _ = ∑ i ∈ s, a i * inner ℝ x (Z i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [real_inner_comm]
    _ = _ := h

/-- Algebraic form of the exact gluing identity `celstr`.  The weights sum to
one and `hEuler` is the global Euler equation applied to the glued competitor.
No nonnegativity of weights is needed for the identity. -/
lemma weighted_gluing_gap {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ν : ℝ) (F R : ι → E) (f r : E)
    (ha : ∑ i ∈ s, a i = 1)
    (hEuler : ∑ i ∈ s, a i *
      (ν * (inner ℝ (F i) f + inner ℝ (R i) r)) =
        residualEnergy ν f r) :
    (∑ i ∈ s, a i * residualEnergy ν (F i) (R i)) - residualEnergy ν f r =
      ∑ i ∈ s, a i *
        (ν * (‖F i - f‖ ^ 2 + ‖R i - r‖ ^ 2)) := by
  have hpoint : ∀ i, ν * (‖F i - f‖ ^ 2 + ‖R i - r‖ ^ 2) =
      residualEnergy ν (F i) (R i) + residualEnergy ν f r -
        2 * (ν * (inner ℝ (F i) f + inner ℝ (R i) r)) := by
    intro i
    rw [norm_sub_sq_real, norm_sub_sq_real]
    unfold residualEnergy
    ring
  have hcross : (∑ i ∈ s, a i *
      (2 * (ν * (inner ℝ (F i) f + inner ℝ (R i) r)))) =
      2 * residualEnergy ν f r := by
    calc
      _ = 2 * ∑ i ∈ s, a i *
          (ν * (inner ℝ (F i) f + inner ℝ (R i) r)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = _ := by rw [hEuler]
  symm
  calc
    _ = ∑ i ∈ s, a i *
        (residualEnergy ν (F i) (R i) + residualEnergy ν f r -
          2 * (ν * (inner ℝ (F i) f + inner ℝ (R i) r))) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← hpoint]
    _ = ∑ i ∈ s, (a i * residualEnergy ν (F i) (R i) +
          a i * residualEnergy ν f r -
          a i * (2 * (ν * (inner ℝ (F i) f + inner ℝ (R i) r)))) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
    _ = (∑ i ∈ s, (a i * residualEnergy ν (F i) (R i) +
          a i * residualEnergy ν f r)) -
        ∑ i ∈ s, a i *
          (2 * (ν * (inner ℝ (F i) f + inner ℝ (R i) r))) := by
            rw [Finset.sum_sub_distrib]
    _ = ((∑ i ∈ s, a i * residualEnergy ν (F i) (R i)) +
          ∑ i ∈ s, a i * residualEnergy ν f r) -
        ∑ i ∈ s, a i *
          (2 * (ν * (inner ℝ (F i) f + inner ℝ (R i) r))) := by
            rw [Finset.sum_add_distrib]
    _ = _ := by
      rw [← Finset.sum_mul, ha, one_mul, hcross]
      ring

/-- The Euler hypothesis in `weighted_gluing_gap` follows from minimality of
the global pair along the line toward the weighted glued pair. -/
lemma gluingEuler_of_quadratic_min {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    {ν : ℝ} (hν : 0 < ν) (F R : ι → E) (f r : E)
    (hmin : ∀ t : ℝ, ν * ‖pairField f r‖ ^ 2 ≤
      ν * ‖pairField f r + t •
        ((∑ i ∈ s, a i • pairField (F i) (R i)) - pairField f r)‖ ^ 2) :
    (∑ i ∈ s, a i *
      (ν * (inner ℝ (F i) f + inner ℝ (R i) r))) = residualEnergy ν f r := by
  have h := weighted_inner_eq_norm_sq_of_quadratic_min hν s a
    (fun i => pairField (F i) (R i)) (pairField f r) hmin
  simp only [inner_pairField] at h
  calc
    _ = ν * ∑ i ∈ s, a i * inner ℝ (pairField (F i) (R i)) (pairField f r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [inner_pairField]
      ring
    _ = ν * ‖pairField f r‖ ^ 2 := by
      simp only [inner_pairField]
      rw [h]
    _ = residualEnergy ν f r := norm_pairField_eq_residualEnergy ν f r

/-- Full algebraic gluing step with its Euler pairing derived from the global
quadratic minimum. -/
lemma weighted_gluing_gap_of_quadratic_min {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    {ν : ℝ} (hν : 0 < ν) (F R : ι → E) (f r : E)
    (ha : ∑ i ∈ s, a i = 1)
    (hmin : ∀ t : ℝ, ν * ‖pairField f r‖ ^ 2 ≤
      ν * ‖pairField f r + t •
        ((∑ i ∈ s, a i • pairField (F i) (R i)) - pairField f r)‖ ^ 2) :
    (∑ i ∈ s, a i * residualEnergy ν (F i) (R i)) - residualEnergy ν f r =
      ∑ i ∈ s, a i *
        (ν * (‖F i - f‖ ^ 2 + ‖R i - r‖ ^ 2)) := by
  exact weighted_gluing_gap s a ν F R f r ha
    (gluingEuler_of_quadratic_min s a hν F R f r hmin)

omit [InnerProductSpace ℝ E] in
/-- Nonnegativity of the weighted squared gap, under the actual cell weights'
sign conditions. -/
lemma weighted_squared_gap_nonneg {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    {ν : ℝ} (hν : 0 ≤ ν) (ha : ∀ i ∈ s, 0 ≤ a i)
    (F R : ι → E) (f r : E) :
    0 ≤ ∑ i ∈ s, a i * (ν * (‖F i - f‖ ^ 2 + ‖R i - r‖ ^ 2)) := by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (ha i hi)
    (mul_nonneg hν (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Consequence of gluing when all weighted local gaps are nonnegative: the
coarse energy is at most the weighted fine energy. -/
lemma global_energy_le_weighted_local {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ν : ℝ) (F R : ι → E) (f r : E)
    (ha : ∑ i ∈ s, a i = 1)
    (hEuler : ∑ i ∈ s, a i *
      (ν * (inner ℝ (F i) f + inner ℝ (R i) r)) = residualEnergy ν f r)
    (hgap : 0 ≤ ∑ i ∈ s, a i *
      (ν * (‖F i - f‖ ^ 2 + ‖R i - r‖ ^ 2))) :
    residualEnergy ν f r ≤ ∑ i ∈ s, a i * residualEnergy ν (F i) (R i) := by
  have h := weighted_gluing_gap s a ν F R f r ha hEuler
  linarith

end
end Cell
end SquareIce
