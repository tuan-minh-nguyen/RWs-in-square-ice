import SquareIce.TorusLimit.WiredPivotalResidualRecurrence

/-!
# Positive wired multiplicities give quantitative packing residuals

The actual mass of an inserted absolute profile is its `2^k` signed-fibre
weight, hence is at least one.  Therefore restricted candidate cardinality
lower-bounds candidate charge.  Charging this through the old/new conflict
packing and retaining the exact next-level residual gives

  `S.card / card Ω + d_S * residual ≤ d_S * nextProbability`.

For the canonical packing, `degree + 1 ≤ 2*n*n` gives the explicit bound

  `residual ≤ nextProbability -
    card Candidates / ((2*n*n - 1) * card Ω)`.

The residual is consequently strict whenever candidates exist.  The factor
is finite-torus dependent; no scale-uniform ratio, coverage, arm decay,
`thm:main`, or `qip` is asserted.  Old/new candidate multiplicities remain.

The conflict-cardinality mechanism was reviewed against the complete proof
`ElboimSly.Paper.Heavy.greedy_separated`, `scottnarmstrong/elboim-sly`
commit `3191c5f9c55c0662ee0bc92b8c79ff27f22f7d46` (Apache-2.0,
Lean 4.35.0).  No foreign declaration or toolchain is imported.
-/

open scoped BigOperators ENNReal Classical
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

variable {n : ℕ} [NeZero n] {B : Set (Vertex n)}
variable {seed : Lattice} {R r : ℝ} {m : ℕ}

lemma insertedProfileMass_eq_positiveBoundaryWeight
    (ξ : NonnegativeTorusHeight n)
    (hξ : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) :
    insertedProfileMass B ξ = positiveBoundaryWeight
      (⟨ξ, hξ⟩ : PositiveBoundaryProfile n B) := by
  classical
  unfold insertedProfileMass finiteEventCount
  let F : NonnegativeTorusHeight n → ℝ := fun ζ => if ζ = ξ then 1 else 0
  change (∑ ω, F (positiveBoundaryAbsoluteHeight ω)) = _
  rw [sum_positiveBoundaryZeroWinding_abs n B F]
  rw [sum_positiveBoundary_abs n B F]
  simp only [F, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (⟨ξ, hξ⟩ : PositiveBoundaryProfile n B)]
  · simp
  · intro ζ _hζ hne
    have hval : ζ.1 ≠ ξ := fun h => hne (Subtype.ext h)
    simp [hval]
  · simp

lemma one_le_cutArmCandidateWeight
    (f : CutArmCandidate n B seed R r m) :
    1 ≤ cutArmCandidateWeight B f := by
  let hBnew := positiveBoundaryCondition_insertion_of_not_mem
    f.1.insertion B f.1.oldBoundary f.1.siteNotBoundary
  rw [cutArmCandidateWeight,
    insertedProfileMass_eq_positiveBoundaryWeight (B := B) f.1.new hBnew]
  unfold positiveBoundaryWeight
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

lemma card_le_sum_cutArmCandidateWeight
    (S : Finset (CutArmCandidate n B seed R r m)) :
    (S.card : ℝ) ≤ ∑ f ∈ S, cutArmCandidateWeight B f := by
  calc
    (S.card : ℝ) = ∑ f ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ f ∈ S, cutArmCandidateWeight B f := by
      exact Finset.sum_le_sum fun f _hf => one_le_cutArmCandidateWeight (B := B) f

lemma card_div_le_cutArmCandidateChargeOn
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (S : Finset (CutArmCandidate n B seed R r m)) :
    (S.card : ℝ) /
        (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) ≤
      cutArmCandidateChargeOn S := by
  unfold cutArmCandidateChargeOn
  exact div_le_div_of_nonneg_right (card_le_sum_cutArmCandidateWeight (B := B) S)
    (Nat.cast_nonneg _)

lemma fibreConflictDegree_pos_of_nonempty
    {ι ζ : Type*}
    {old new : ι → ζ} {S : Finset ι} (hS : S.Nonempty) :
    0 < fibreConflictDegree old new S := by
  obtain ⟨i, hi⟩ := hS
  have hiConflict : i ∈ S.filter fun j => FibreKeyConflict old new i j := by
    simp [hi, fibreConflict_refl]
  have hc : 0 < (S.filter fun j => FibreKeyConflict old new i j).card :=
    Finset.card_pos.mpr ⟨i, hiConflict⟩
  exact hc.trans_le (Finset.le_sup (f := fun i =>
    (S.filter fun j => FibreKeyConflict old new i j).card) hi)

variable {n : ℕ} [NeZero n] {B : Set (Vertex n)}
variable {seed : Lattice} {R r : ℝ} {m : ℕ}

lemma exists_cutArm_restricted_candidateCount_residual_budget
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (S : Finset (CutArmCandidate n B seed R r m)) :
    ∃ A : Finset (CutArmCandidate n B seed R r m), A ⊆ S ∧
      FibreKeyIndependent (fun f : CutArmCandidate n B seed R r m => f.1.old)
        (fun f => f.1.new) A ∧
      (S.card : ℝ) /
          (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) +
        (fibreConflictDegree (fun f : CutArmCandidate n B seed R r m => f.1.old)
          (fun f => f.1.new) S : ℝ) * cutArmPackingResidualProbability A ≤
      (fibreConflictDegree (fun f : CutArmCandidate n B seed R r m => f.1.old)
        (fun f => f.1.new) S : ℝ) * cutArmProbability B seed R r (m + 1) := by
  obtain ⟨A, hAS, hkeys, _hne, _hdis, hcharge, hpartition⟩ :=
    exists_cutArm_restricted_nextLevel_packing
      (B := B) (seed := seed) (R := R) (r := r) (m := m) S
  refine ⟨A, hAS, hkeys, ?_⟩
  have hc := (card_div_le_cutArmCandidateChargeOn (B := B) S).trans hcharge
  have hmul := congrArg (fun x : ℝ =>
    (fibreConflictDegree (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) S : ℝ) * x) hpartition
  nlinarith

lemma exists_cutArm_restricted_residual_lt_of_nonempty
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (S : Finset (CutArmCandidate n B seed R r m)) (hS : S.Nonempty) :
    ∃ A : Finset (CutArmCandidate n B seed R r m), A ⊆ S ∧
      FibreKeyIndependent (fun f : CutArmCandidate n B seed R r m => f.1.old)
        (fun f => f.1.new) A ∧
      cutArmPackingResidualProbability A < cutArmProbability B seed R r (m + 1) := by
  obtain ⟨A, hAS, hkeys, hbudget⟩ :=
    exists_cutArm_restricted_candidateCount_residual_budget
      (B := B) (seed := seed) (R := R) (r := r) (m := m) S
  refine ⟨A, hAS, hkeys, ?_⟩
  have hdNat := fibreConflictDegree_pos_of_nonempty
    (old := fun f : CutArmCandidate n B seed R r m => f.1.old)
    (new := fun f => f.1.new) hS
  have hd : (0 : ℝ) < (fibreConflictDegree
      (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) S : ℝ) := by exact_mod_cast hdNat
  have hW : (0 : ℝ) <
      (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card
      (PositiveBoundaryZeroWindingEnvironment n B))
  have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hq : 0 < (S.card : ℝ) /
      (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) :=
    div_pos hcard hW
  apply lt_of_mul_lt_mul_left (a := (fibreConflictDegree
    (fun f : CutArmCandidate n B seed R r m => f.1.old)
    (fun f => f.1.new) S : ℝ)) ?_ hd.le
  nlinarith

lemma cutArmCandidateCharge_le_two_mul_sq_sub_one_mul_residualPackingProbability
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    cutArmCandidateCharge B seed R r m ≤
      ((2 * n * n - 1 : ℕ) : ℝ) *
        cutArmPackingProbability B seed R r m
          (cutArmResidualPacking (B := B) seed R r m) := by
  have hcharge := (cutArmResidualPacking_spec
    (B := B) (seed := seed) (R := R) (r := r) (m := m)).2.2.2.2.1
  rw [cutArmCandidateChargeOn_univ] at hcharge
  have hdegreeNat : fibreConflictDegree
      (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) Finset.univ ≤ 2 * n * n - 1 := by
    simpa only [cutArmConflictDegree] using
      cutArmConflictDegree_le_two_mul_sq_sub_one B seed R r m
  have hdegree : (fibreConflictDegree
      (fun f : CutArmCandidate n B seed R r m => f.1.old)
      (fun f => f.1.new) Finset.univ : ℝ) ≤ ((2 * n * n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hdegreeNat
  exact hcharge.trans (mul_le_mul_of_nonneg_right hdegree
    (cutArmPackingProbability_nonneg (cutArmResidualPacking
      (B := B) seed R r m)))

lemma candidateCount_add_two_mul_sq_sub_one_mul_residual_budget
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    (Fintype.card (CutArmCandidate n B seed R r m) : ℝ) /
        (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) +
      ((2 * n * n - 1 : ℕ) : ℝ) *
        cutArmPackingResidualProbability
          (cutArmResidualPacking (B := B) seed R r m) ≤
      ((2 * n * n - 1 : ℕ) : ℝ) * cutArmProbability B seed R r (m + 1) := by
  have hcharge := cutArmCandidateCharge_le_two_mul_sq_sub_one_mul_residualPackingProbability
    (B := B) seed R r m
  have hc := (card_div_le_cutArmCandidateChargeOn
    (B := B) (Finset.univ : Finset (CutArmCandidate n B seed R r m))).trans
      ((le_of_eq cutArmCandidateChargeOn_univ).trans hcharge)
  simp only [Finset.card_univ] at hc
  have hmul := congrArg (fun x : ℝ => ((2 * n * n - 1 : ℕ) : ℝ) * x)
    (cutArmResidualPacking_partition (B := B) seed R r m)
  nlinarith

lemma cutArmPackingGeometricLoss_pos {n : ℕ} [NeZero n] :
    (0 : ℝ) < ((2 * n * n - 1 : ℕ) : ℝ) := by
  have hnn : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr
    (mul_ne_zero (NeZero.ne n) (NeZero.ne n))
  have hgNat : 0 < 2 * (n * n) - 1 := by omega
  have hgNat' : 0 < 2 * n * n - 1 := by
    simpa only [Nat.mul_assoc] using hgNat
  exact_mod_cast hgNat'

open InfiniteVolume ComponentBandBridge

variable {n : ℕ} [NeZero n] {B : Set (Vertex n)}
variable {seed : Lattice} {R r : ℝ}

lemma cutArmResidualProbability_le_next_sub_candidateCount
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    cutArmPackingResidualProbability
        (cutArmResidualPacking (B := B) seed R r m) ≤
      cutArmProbability B seed R r (m + 1) -
        (Fintype.card (CutArmCandidate n B seed R r m) : ℝ) /
          (((2 * n * n - 1 : ℕ) : ℝ) *
            (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ)) := by
  have hbudget := candidateCount_add_two_mul_sq_sub_one_mul_residual_budget
    (B := B) seed R r m
  have hg : (0 : ℝ) < ((2 * n * n - 1 : ℕ) : ℝ) := cutArmPackingGeometricLoss_pos
  have hW : (0 : ℝ) <
      (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card
      (PositiveBoundaryZeroWindingEnvironment n B))
  have hgoal :
      cutArmPackingResidualProbability (cutArmResidualPacking (B := B) seed R r m) +
        (Fintype.card (CutArmCandidate n B seed R r m) : ℝ) /
          (((2 * n * n - 1 : ℕ) : ℝ) *
            (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ)) ≤
        cutArmProbability B seed R r (m + 1) := by
    apply le_of_mul_le_mul_left (a := ((2 * n * n - 1 : ℕ) : ℝ)) ?_ hg
    calc
      ((2 * n * n - 1 : ℕ) : ℝ) *
          (cutArmPackingResidualProbability (cutArmResidualPacking (B := B) seed R r m) +
            (Fintype.card (CutArmCandidate n B seed R r m) : ℝ) /
              (((2 * n * n - 1 : ℕ) : ℝ) *
                (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ))) =
          (Fintype.card (CutArmCandidate n B seed R r m) : ℝ) /
              (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) +
            ((2 * n * n - 1 : ℕ) : ℝ) *
              cutArmPackingResidualProbability
                (cutArmResidualPacking (B := B) seed R r m) := by
        field_simp [hg.ne', hW.ne']
        ring
      _ ≤ ((2 * n * n - 1 : ℕ) : ℝ) * cutArmProbability B seed R r (m + 1) := hbudget
  linarith

lemma cutArmResidualProbability_lt_next_of_candidateCard_pos
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ)
    (hcard : 0 < Fintype.card (CutArmCandidate n B seed R r m)) :
    cutArmPackingResidualProbability
        (cutArmResidualPacking (B := B) seed R r m) <
      cutArmProbability B seed R r (m + 1) := by
  have hle := cutArmResidualProbability_le_next_sub_candidateCount
    (B := B) seed R r m
  have hg : (0 : ℝ) < ((2 * n * n - 1 : ℕ) : ℝ) := cutArmPackingGeometricLoss_pos
  have hW : (0 : ℝ) <
      (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card
      (PositiveBoundaryZeroWindingEnvironment n B))
  have hc : (0 : ℝ) < (Fintype.card (CutArmCandidate n B seed R r m) : ℝ) := by
    exact_mod_cast hcard
  have hq : 0 < (Fintype.card (CutArmCandidate n B seed R r m) : ℝ) /
      (((2 * n * n - 1 : ℕ) : ℝ) *
        (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ)) :=
    div_pos hc (mul_pos hg hW)
  exact hle.trans_lt (sub_lt_self _ hq)

end
end SquareIce.TorusLimit
