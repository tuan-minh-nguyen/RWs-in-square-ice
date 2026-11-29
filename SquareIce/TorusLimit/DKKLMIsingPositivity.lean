import SquareIce.TorusLimit.DKKLMTorusIsingFactors

/-!
# Positivity and normalizer identities for the DKKLM Ising factors

These are finite algebraic facts about the canonical weights.  No statement
in this module identifies a weight with a projected or conditioned E8 law.
-/

open scoped BigOperators
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

variable {V E : Type*}

/-- The compatible-colouring count is positive on a finite vertex type. -/
theorem constantSpinCount_pos [Fintype V] (u v : E → V) (b : E → Bool) :
    0 < constantSpinCount u v b := by
  classical
  rw [constantSpinCount]
  exact Nat.card_pos

/-- Both Bernoulli alternatives are positive for an interior parameter. -/
theorem isingEdgeFactor_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (b : Bool) :
    0 < isingEdgeFactor p b := by
  cases b <;> simp [isingEdgeFactor, hp₀, sub_pos.mpr hp₁]

/-- A dual Ising atom is positive when every coupling is interior. -/
theorem dualIsingWeight_pos [Fintype E] [Fintype V] (u v : E → V) {a : E → ℝ}
    (ha₀ : ∀ e, 0 < a e) (ha₁ : ∀ e, a e < 1) (b : E → Bool) :
    0 < dualIsingWeight u v a b := by
  unfold dualIsingWeight
  exact mul_pos (by exact_mod_cast constantSpinCount_pos u v b)
    (Finset.prod_pos fun e _ => isingEdgeFactor_pos (ha₀ e) (ha₁ e) (b e))

/-- Under nonnegativity, positivity of an atom is exactly positivity of all
its edge factors. -/
theorem dualIsingWeight_pos_iff [Fintype E] [Fintype V] (u v : E → V) {a : E → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (b : E → Bool) :
    0 < dualIsingWeight u v a b ↔ ∀ e, 0 < isingEdgeFactor (a e) (b e) := by
  have hf (e : E) : 0 ≤ isingEdgeFactor (a e) (b e) := by
    cases b e
    · simp only [isingEdgeFactor, Bool.false_eq_true, ↓reduceIte]
      exact sub_nonneg.mpr (ha₁ e)
    · simp only [isingEdgeFactor, ↓reduceIte]
      exact ha₀ e
  have hprod : 0 < ∏ e, isingEdgeFactor (a e) (b e) ↔
      ∀ e, 0 < isingEdgeFactor (a e) (b e) := by
    constructor
    · intro h e
      by_contra he
      have hz : isingEdgeFactor (a e) (b e) = 0 := le_antisymm (le_of_not_gt he) (hf e)
      have hzero : ∏ e, isingEdgeFactor (a e) (b e) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e) hz
      rw [hzero] at h
      exact (lt_irrefl 0 h).elim
    · intro h
      exact Finset.prod_pos fun e _ => h e
  unfold dualIsingWeight
  have hc : 0 < (constantSpinCount u v b : ℝ) := by
    exact_mod_cast constantSpinCount_pos u v b
  constructor
  · intro h
    exact hprod.mp ((mul_pos_iff_of_pos_left hc).mp h)
  · intro h
    exact mul_pos hc (hprod.mpr h)

/-- The product-carrier normalizer factors into the two canonical Ising
partition sums. -/
theorem sum_prod_dualIsingWeight [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype V]
    (u v : E → V) (a a' : E → ℝ) :
    (∑ p : (E → Bool) × (E → Bool),
      dualIsingWeight u v a p.1 * dualIsingWeight u v a' p.2) =
        isingPartition u v a * isingPartition u v a' := by
  classical
  rw [Fintype.sum_prod_type, isingPartition_eq_sum_dualIsingWeight,
    isingPartition_eq_sum_dualIsingWeight, Finset.sum_mul_sum]

/-- Numerators depending separately on the two signed coordinates factor
over the product carrier. -/
theorem sum_prod_dualIsingWeight_mul [Fintype E] [DecidableEq E] [Fintype V]
    (u v : E → V) (a a' : E → ℝ) (f g : (E → Bool) → ℝ) :
    (∑ p : (E → Bool) × (E → Bool),
      (dualIsingWeight u v a p.1 * f p.1) *
        (dualIsingWeight u v a' p.2 * g p.2)) =
      (∑ b, dualIsingWeight u v a b * f b) *
        (∑ d, dualIsingWeight u v a' d * g d) := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- A normalized product atom has the product of the two partition sums as
its exact denominator. -/
theorem dualIsingWeight_div_mul_div [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype V]
    (u v : E → V) (a a' : E → ℝ) (b d : E → Bool) :
    (dualIsingWeight u v a b / isingPartition u v a) *
        (dualIsingWeight u v a' d / isingPartition u v a') =
      (dualIsingWeight u v a b * dualIsingWeight u v a' d) /
        (isingPartition u v a * isingPartition u v a') :=
  div_mul_div_comm _ _ _ _

/-- The two canonical partition sums together give a positive product
normalizer. -/
theorem isingPartition_mul_pos [Fintype E] [DecidableEq V] [Fintype V]
    (u v : E → V) {a a' : E → ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') :
    0 < isingPartition u v a * isingPartition u v a' := by
  classical
  exact mul_pos (isingPartition_pos u v ha) (isingPartition_pos u v ha')

/-- Normalized dual Ising weights have total mass one. -/
theorem sum_dualIsingWeight_div_isingPartition [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype V]
    (u v : E → V) {a : E → ℝ} (ha : 0 ≤ a) :
    (∑ b, dualIsingWeight u v a b / isingPartition u v a) = 1 := by
  classical
  rw [← Finset.sum_div, ← isingPartition_eq_sum_dualIsingWeight]
  exact div_self (isingPartition_pos u v ha).ne'

variable {L : ℕ} [NeZero L]

/-- Every signed odd-diagonal partition sum is positive, including frozen
zero and one couplings. -/
theorem torusSignedIsingPartition_pos (hL : Even L) (s : Bool)
    (Q Qs : Finset (Vertex L)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (σ : Vertex L → Bool) :
    0 < torusSignedIsingPartition hL s Q Qs r σ := by
  exact isingPartition_pos _ _ (torusSignedCoupling_mem_Icc s Q Qs r hr σ).1

/-- The factorized even-spin weight is nonnegative for `c ≥ 1`. -/
theorem torusFactorizedEvenSpinWeight_nonneg (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L)) (ξ σ : Vertex L → Bool) :
    0 ≤ torusFactorizedEvenSpinWeight hL c R Q Qplus Qminus ξ σ := by
  classical
  have hr : c⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (zero_le_one.trans hc), inv_le_one_of_one_le₀ hc⟩
  unfold torusFactorizedEvenSpinWeight
  split_ifs
  · exact mul_nonneg
      (mul_nonneg (pow_nonneg (zero_le_one.trans hc) _)
        (torusSignedIsingPartition_pos hL true Q Qplus hr σ).le)
      (torusSignedIsingPartition_pos hL false Q Qminus hr σ).le
  · exact le_rfl

/-- On the support imposed by the fixed spins, the factorized weight is
strictly positive; off that support it vanishes. -/
theorem torusFactorizedEvenSpinWeight_pos_iff (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L)) (ξ σ : Vertex L → Bool) :
    0 < torusFactorizedEvenSpinWeight hL c R Q Qplus Qminus ξ σ ↔
      ∀ x ∈ R, σ x = ξ x := by
  classical
  have hr : c⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (zero_le_one.trans hc), inv_le_one_of_one_le₀ hc⟩
  unfold torusFactorizedEvenSpinWeight
  split_ifs with hσ
  · constructor
    · intro _
      exact hσ
    · intro _
      exact mul_pos
        (mul_pos (pow_pos (zero_lt_one.trans_le hc) _)
          (torusSignedIsingPartition_pos hL true Q Qplus hr σ))
        (torusSignedIsingPartition_pos hL false Q Qminus hr σ)
  · constructor
    · intro hpos
      exact (lt_irrefl 0 hpos).elim
    · intro h
      exact (hσ h).elim

/-- Its full finite normalizing sum is positive, witnessed by `σ = ξ`. -/
theorem sum_torusFactorizedEvenSpinWeight_pos (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L)) (ξ : Vertex L → Bool) :
    0 < ∑ σ : Vertex L → Bool,
      torusFactorizedEvenSpinWeight hL c R Q Qplus Qminus ξ σ := by
  classical
  apply Finset.sum_pos'
  · intro σ _
    exact torusFactorizedEvenSpinWeight_nonneg hL hc R Q Qplus Qminus ξ σ
  · refine ⟨ξ, Finset.mem_univ _, ?_⟩
    exact (torusFactorizedEvenSpinWeight_pos_iff hL hc R Q Qplus Qminus ξ ξ).mpr
      (by simp)

/-- Normalized factorized even-spin weights have total mass one. -/
theorem sum_torusFactorizedEvenSpinWeight_div (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L)) (ξ : Vertex L → Bool) :
    (∑ σ : Vertex L → Bool,
      torusFactorizedEvenSpinWeight hL c R Q Qplus Qminus ξ σ /
        ∑ τ : Vertex L → Bool,
          torusFactorizedEvenSpinWeight hL c R Q Qplus Qminus ξ τ) = 1 := by
  classical
  rw [← Finset.sum_div]
  exact div_self (sum_torusFactorizedEvenSpinWeight_pos hL hc R Q Qplus Qminus ξ).ne'

/-- Multiplication by the exact finite normalizer cancels normalization. -/
theorem torusFactorizedEvenSpinWeight_div_sum_mul_sum (hL : Even L) {c : ℝ}
    (hc : 1 ≤ c) (R Q Qplus Qminus : Finset (Vertex L)) (ξ σ : Vertex L → Bool) :
    (torusFactorizedEvenSpinWeight hL c R Q Qplus Qminus ξ σ /
        ∑ τ : Vertex L → Bool,
          torusFactorizedEvenSpinWeight hL c R Q Qplus Qminus ξ τ) *
      (∑ τ : Vertex L → Bool,
        torusFactorizedEvenSpinWeight hL c R Q Qplus Qminus ξ τ) =
      torusFactorizedEvenSpinWeight hL c R Q Qplus Qminus ξ σ := by
  classical
  exact div_mul_cancel₀ _ (sum_torusFactorizedEvenSpinWeight_pos hL hc R Q Qplus Qminus ξ).ne'

end SquareIce.TorusLimit.DKKLMAuxiliary
