/-
Weighted square-torus six-vertex bridge.

The local vertex-weight mechanism is independently implemented from
PottsDiscontinuity's SixVertex/Defs.lean and SixVertex/LocalWeight.lean at
commit 435fb57856860eda7a65c8fec9e5fb29eff2b46b (Apache-2.0).  The root-law
transport and normalized cylinder results are new.  No upstream module is
imported.
-/
import SquareIce.SixVertex.FiniteWeight
import SquareIce.TorusLimit.TorusLimit

namespace SquareIce.Environment.Torus.SixVertexWeightedBridge

open Finset
open scoped BigOperators ENNReal
open SquareIce.Environment.Torus.SixVertexBridge

noncomputable section

/-- Pull the general weight back to the actual root six-vertex state space. -/
def rootIceWeight (a b c : ℝ) (n : ℕ) (ω : IceEnvironment (n + 1)) : ℝ :=
  iceWeight a b c (iceEnvironmentEquiv n ω)

/-- The root finite-volume partition function transported through the exact state equivalence. -/
def rootPartition (a b c : ℝ) (n : ℕ) : ℝ := ∑ ω : IceEnvironment (n + 1), rootIceWeight a b c n ω

/-- Normalized real probability weights for nondegenerate parameter choices. -/
def rootNormalizedWeight (a b c : ℝ) (n : ℕ) (ω : IceEnvironment (n + 1)) : ℝ :=
  rootIceWeight a b c n ω / rootPartition a b c n

/-- Expectation of an arbitrary root observable in the weighted torus law. -/
def weightedExpectation (a b c : ℝ) (n : ℕ) (f : IceEnvironment (n + 1) → ℝ) : ℝ :=
  ∑ ω, rootNormalizedWeight a b c n ω * f ω

/-- Weighted probability of an arbitrary finite cylinder represented by its subtype. -/
def cylinderProbability (a b c : ℝ) (n : ℕ)
    (s : Set (IceEnvironment (n + 1))) [Fintype s] : ℝ :=
  ∑ ω : s, rootNormalizedWeight a b c n ω.1

/-- The root partition sum is exactly the mirrored `Z6V`, including a nonzero internal sum. -/
theorem rootPartition_eq_Z6V (a b c : ℝ) (n : ℕ) :
    rootPartition a b c n = Z6V a b c (n + 1) (n + 1) := by
  rw [Z6V_eq_sum_ice]
  exact Fintype.sum_equiv (iceEnvironmentEquiv n) (rootIceWeight a b c n)
    (iceWeight a b c) (fun _ => rfl)

/-- The pulled-back root mass is pointwise the full mirrored six-vertex weight. -/
theorem rootIceWeight_eq_w6V (a b c : ℝ) (n : ℕ) (ω : IceEnvironment (n + 1)) :
    rootIceWeight a b c n ω = w6V a b c (iceEnvironmentEquiv n ω).1 := by
  unfold rootIceWeight iceWeight
  exact (w6V_of_ice a b c (iceEnvironmentEquiv n ω).1 (iceEnvironmentEquiv n ω).2).symm

/-- Every pulled-back weight is nonnegative for nonnegative parameters. -/
theorem rootIceWeight_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (n : ℕ) (ω : IceEnvironment (n + 1)) : 0 ≤ rootIceWeight a b c n ω := by
  unfold rootIceWeight iceWeight
  exact mul_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)) (pow_nonneg hc _)

/-- The root partition function is nonnegative for nonnegative parameters. -/
theorem rootPartition_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ rootPartition a b c n := by
  unfold rootPartition
  exact Finset.sum_nonneg (fun ω _ => rootIceWeight_nonneg ha hb hc n ω)

/-- Every ice configuration has strictly positive weight for strictly positive parameters. -/
theorem rootIceWeight_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) (ω : IceEnvironment (n + 1)) : 0 < rootIceWeight a b c n ω := by
  unfold rootIceWeight iceWeight
  exact mul_pos (mul_pos (pow_pos ha _) (pow_pos hb _)) (pow_pos hc _)

/-- Nondegeneracy of the normalisation: it uses existence of an actual root ice configuration. -/
theorem rootPartition_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    0 < rootPartition a b c n := by
  unfold rootPartition
  exact Finset.sum_pos (fun ω _ => rootIceWeight_pos ha hb hc n ω) Finset.univ_nonempty

/-- For positive parameters the normalized root weights sum to one. -/
theorem rootNormalizedWeight_total {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) : ∑ ω, rootNormalizedWeight a b c n ω = 1 := by
  simp only [rootNormalizedWeight, ← Finset.sum_div]
  exact div_self (ne_of_gt (rootPartition_pos ha hb hc n))

/-- Every normalized root weight is nonnegative for nonnegative parameters. -/
theorem rootNormalizedWeight_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (n : ℕ) (ω : IceEnvironment (n + 1)) : 0 ≤ rootNormalizedWeight a b c n ω := by
  exact div_nonneg (rootIceWeight_nonneg ha hb hc n ω) (rootPartition_nonneg ha hb hc n)

/-- With positive parameters, no normalized point mass exceeds one. -/
theorem rootNormalizedWeight_le_one {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) (ω : IceEnvironment (n + 1)) : rootNormalizedWeight a b c n ω ≤ 1 := by
  rw [rootNormalizedWeight, div_le_iff₀ (rootPartition_pos ha hb hc n), one_mul]
  exact Finset.single_le_sum
    (fun η _ => rootIceWeight_nonneg ha.le hb.le hc.le n η) (Finset.mem_univ ω)

/-- Weighted expectation is the unnormalised weighted sum divided by the partition function. -/
theorem weightedExpectation_eq_quotient (a b c : ℝ) (n : ℕ)
    (f : IceEnvironment (n + 1) → ℝ) :
    weightedExpectation a b c n f =
      (∑ ω, rootIceWeight a b c n ω * f ω) / rootPartition a b c n := by
  simp only [weightedExpectation, rootNormalizedWeight, div_mul_eq_mul_div, Finset.sum_div]

/-- Arbitrary observables transport to the mirrored weighted ice subtype. -/
theorem weightedExpectation_eq_upstream (a b c : ℝ) (n : ℕ)
    (f : IceEnvironment (n + 1) → ℝ) :
    weightedExpectation a b c n f =
      (∑ ω : {ω : ArrowConfig (n + 1) (n + 1) // ω.IceRule},
        w6V a b c ω.1 * f ((iceEnvironmentEquiv n).symm ω)) / Z6V a b c (n + 1) (n + 1) := by
  rw [weightedExpectation_eq_quotient, rootPartition_eq_Z6V]
  congr 1
  exact Fintype.sum_equiv (iceEnvironmentEquiv n)
    (fun ω => rootIceWeight a b c n ω * f ω)
    (fun ω => w6V a b c ω.1 * f ((iceEnvironmentEquiv n).symm ω))
    (fun ω => by simp [rootIceWeight_eq_w6V])

/-- Every weighted cylinder probability is an explicit unnormalised-sum ratio. -/
theorem cylinderProbability_eq_quotient (a b c : ℝ) (n : ℕ)
    (s : Set (IceEnvironment (n + 1))) [Fintype s] :
    cylinderProbability a b c n s =
      (∑ ω : s, rootIceWeight a b c n ω.1) / rootPartition a b c n := by
  simp only [cylinderProbability, rootNormalizedWeight, Finset.sum_div]

/-- Cylinder probabilities are nonnegative for nonnegative parameters. -/
theorem cylinderProbability_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (n : ℕ) (s : Set (IceEnvironment (n + 1))) [Fintype s] :
    0 ≤ cylinderProbability a b c n s := by
  exact Finset.sum_nonneg (fun ω _ => rootNormalizedWeight_nonneg ha hb hc n ω.1)

/-- Cylinder probabilities are at most one for positive parameters. -/
theorem cylinderProbability_le_one {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) (s : Set (IceEnvironment (n + 1))) [Fintype s] :
    cylinderProbability a b c n s ≤ 1 := by
  classical
  calc
    cylinderProbability a b c n s =
        ∑ ω : IceEnvironment (n + 1),
          if ω ∈ s then rootNormalizedWeight a b c n ω else 0 := by
      unfold cylinderProbability
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (univ.filter fun ω : IceEnvironment (n + 1) => ω ∈ s)
        (by simp) _).symm
    _ ≤ ∑ ω, rootNormalizedWeight a b c n ω := by
      apply Finset.sum_le_sum
      intro ω _
      split_ifs
      · exact le_rfl
      · exact rootNormalizedWeight_nonneg ha.le hb.le hc.le n ω
    _ = 1 := rootNormalizedWeight_total ha hb hc n

/-- At unit parameters every pulled-back weight is one. -/
theorem rootIceWeight_one (n : ℕ) (ω : IceEnvironment (n + 1)) :
    rootIceWeight 1 1 1 n ω = 1 := by
  simp [rootIceWeight, iceWeight]

/-- At unit parameters the root partition function is the root state-space cardinality. -/
theorem rootPartition_one (n : ℕ) :
    rootPartition 1 1 1 n = Fintype.card (IceEnvironment (n + 1)) := by
  simp [rootPartition, rootIceWeight_one]

/-- The normalized unit weights are the literal reciprocal-cardinality root masses. -/
theorem rootNormalizedWeight_one (n : ℕ) (ω : IceEnvironment (n + 1)) :
    rootNormalizedWeight 1 1 1 n ω = (uniformData (n + 1)).mass ω := by
  simp [rootNormalizedWeight, rootPartition_one, rootIceWeight_one, uniformData]

/-- Specialising the weighted expectation recovers the actual root torus expectation. -/
theorem uniform_expectation_eq_weighted (n : ℕ) (f : IceEnvironment (n + 1) → ℝ) :
    (uniformData (n + 1)).expectation f = weightedExpectation 1 1 1 n f := by
  simp only [weightedExpectation, rootNormalizedWeight_one]
  rfl

/-- The actual root probability measure on any cylinder is the unit-weight cylinder sum. -/
theorem uniformMeasure_toReal_eq_cylinderProbability (n : ℕ)
    (s : Set (IceEnvironment (n + 1))) [Fintype s] :
    (SquareIce.TorusLimit.uniformMeasure (n + 1) s).toReal =
      cylinderProbability 1 1 1 n s := by
  rw [SquareIce.TorusLimit.uniformMeasure_apply]
  simp [cylinderProbability, rootNormalizedWeight, rootPartition_one,
    rootIceWeight_one, div_eq_mul_inv]

end
end SquareIce.Environment.Torus.SixVertexWeightedBridge
