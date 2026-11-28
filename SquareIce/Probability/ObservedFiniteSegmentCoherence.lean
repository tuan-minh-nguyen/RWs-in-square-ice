/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedFiniteSegmentPredictableFinite

set_option maxHeartbeats 1000000
set_option autoImplicit false

/-!
# Cross-cutoff coherence of the observed clock/choice experiment

The finite observed segments are restrictions of one full residual-gap and
observed-walk carrier.  All probability laws below are pushforwards of the
original history-conditioned `realTimeFullFutureKernel`; no spatial product law
is introduced.  Restricting an arbitrary predictable coefficient family gives
an exact common-horizon identity for the normalized process and its bracket.
This is an arrival-indexed projective statement, not a continuous-time process,
optional-stopping theorem, bracket limit, tightness result, or FCLT.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.Coherence

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableFinite
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeFullSkeleton

/-- The shared carrier consisting of every residual gap and every observed
lattice state.  The state at offset `i` still comes from the original spatial
choice history, not from a fresh independent skeleton. -/
abbrev ObservedFullSegment := (ℕ → ℝ) × (ℕ → Lattice)

/-- The full observed lattice trajectory after `a` completed choices. -/
def observedFullWalk (start : Lattice) (a : ℕ) (C : ℕ → Choice) :
    ℕ → Lattice :=
  fun i ↦ walkState start C (a + 1 + i)

/-- The original renewed full future, viewed on the shared observed carrier. -/
def observedFullFutureProjection (start : Lattice) (a : ℕ)
    (u : (ℕ → ℝ) × (ℕ → Choice)) : ObservedFullSegment :=
  (u.1, observedFullWalk start a u.2)

/-- Restriction of the shared carrier to residual gaps and observed states
with offsets at most `n`. -/
def observedFullRestrict (n : ℕ) :
    ObservedFullSegment → ResidualGapSegment n × ObservedWalkSegment n :=
  fun z ↦ (frestrictLe n z.1, fun i ↦ z.2 i.1)

/-- Canonical inclusion of finite offset indices along a cutoff inequality. -/
def observedIndexCast {m n : ℕ} (hmn : m ≤ n) (i : ↥(Finset.Iic m)) :
    ↥(Finset.Iic n) :=
  ⟨i.1, Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp i.2) hmn)⟩

/-- Canonical restriction between two finite observed segments. -/
def observedSegmentRestrict {m n : ℕ} (hmn : m ≤ n) :
    ResidualGapSegment n × ObservedWalkSegment n →
      ResidualGapSegment m × ObservedWalkSegment m :=
  fun z ↦ (fun i ↦ z.1 (observedIndexCast hmn i),
    fun i ↦ z.2 (observedIndexCast hmn i))

lemma measurable_observedFullWalk (start : Lattice) (a : ℕ) :
    Measurable (observedFullWalk start a) := by
  exact measurable_pi_lambda _ (fun i ↦ measurable_walkState start (a + 1 + i))

lemma measurable_observedFullFutureProjection (start : Lattice) (a : ℕ) :
    Measurable (observedFullFutureProjection start a) := by
  exact measurable_fst.prodMk
    ((measurable_observedFullWalk start a).comp measurable_snd)

lemma measurable_observedFullRestrict (n : ℕ) :
    Measurable (observedFullRestrict n) := by
  apply Measurable.prodMk
  · exact (measurable_frestrictLe n).comp measurable_fst
  · exact measurable_pi_lambda _ (fun i ↦
      (measurable_pi_apply i.1).comp measurable_snd)

lemma measurable_observedSegmentRestrict {m n : ℕ} (hmn : m ≤ n) :
    Measurable (observedSegmentRestrict hmn) := by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ (fun i ↦
      (measurable_pi_apply (observedIndexCast hmn i)).comp measurable_fst)
  · exact measurable_pi_lambda _ (fun i ↦
      (measurable_pi_apply (observedIndexCast hmn i)).comp measurable_snd)

/-- Every root finite observation is literally a finite restriction of the
shared full observation. -/
theorem observedFullRestrict_comp (start : Lattice) (a n : ℕ) :
    observedFullRestrict n ∘ observedFullFutureProjection start a =
      observedFutureProjection start a n := by
  rfl

/-- Finite restrictions obey the cutoff tower on the shared carrier. -/
theorem observedSegmentRestrict_comp_fullRestrict {m n : ℕ} (hmn : m ≤ n) :
    observedSegmentRestrict hmn ∘ observedFullRestrict n = observedFullRestrict m := by
  funext z
  apply Prod.ext <;> funext i <;> rfl

/-- Finite restrictions compose, including when all three cutoffs differ. -/
theorem observedSegmentRestrict_comp {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    observedSegmentRestrict hlm ∘ observedSegmentRestrict hmn =
      observedSegmentRestrict (le_trans hlm hmn) := by
  funext z
  apply Prod.ext <;> funext i <;> rfl

/-- The common observed law on the full carrier.  It is conditional on exactly
the same completed clock/choice past as every root finite observed kernel. -/
noncomputable def observedFullKernel (ω : Environment) (start : Lattice) (a : ℕ) :
    Kernel ((↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
      ObservedFullSegment :=
  (realTimeFullFutureKernel ω start a).map (observedFullFutureProjection start a)

instance observedFullKernel_isMarkov (ω : Environment) (start : Lattice) (a : ℕ) :
    IsMarkovKernel (observedFullKernel ω start a) := by
  exact Kernel.IsMarkovKernel.map _ (measurable_observedFullFutureProjection start a)

/-- The root finite observed kernel is the exact finite marginal of the common
full observed kernel. -/
theorem observedFullKernel_map_restrict (ω : Environment) (start : Lattice)
    (a n : ℕ) (p : (↥(Finset.range (a + 1)) → ℝ) ×
      ((i : ↥(Finset.Iic a)) → Choice)) :
    (observedFullKernel ω start a).map (observedFullRestrict n) p =
      observedFiniteKernel ω start a n p := by
  rw [observedFullKernel, observedFiniteKernel,
    Kernel.map_apply _ (measurable_observedFullRestrict n),
    Kernel.map_apply _ (measurable_observedFullFutureProjection start a),
    Kernel.map_apply _ (measurable_observedFutureProjection start a n),
    Measure.map_map (measurable_observedFullRestrict n)
      (measurable_observedFullFutureProjection start a),
    observedFullRestrict_comp]

/-- **Exact conditional projectivity across cutoffs.**  No compatibility
assumption on spatial choices is needed: both sides are computed from the same
original history-conditioned full future. -/
theorem observedFiniteKernel_map_restrict (ω : Environment) (start : Lattice)
    (a : ℕ) {m n : ℕ} (hmn : m ≤ n)
    (p : (↥(Finset.range (a + 1)) → ℝ) ×
      ((i : ↥(Finset.Iic a)) → Choice)) :
    (observedFiniteKernel ω start a n).map (observedSegmentRestrict hmn) p =
      observedFiniteKernel ω start a m p := by
  calc
    _ = Measure.map (observedSegmentRestrict hmn)
        (observedFiniteKernel ω start a n p) :=
      Kernel.map_apply _ (measurable_observedSegmentRestrict hmn) p
    _ = Measure.map (observedSegmentRestrict hmn)
        ((observedFullKernel ω start a).map (observedFullRestrict n) p) := by
      rw [observedFullKernel_map_restrict]
    _ = Measure.map (observedSegmentRestrict hmn)
        (Measure.map (observedFullRestrict n) (observedFullKernel ω start a p)) := by
      rw [Kernel.map_apply _ (measurable_observedFullRestrict n)]
    _ = Measure.map (observedSegmentRestrict hmn ∘ observedFullRestrict n)
        (observedFullKernel ω start a p) := by
      rw [Measure.map_map (measurable_observedSegmentRestrict hmn)
        (measurable_observedFullRestrict n)]
    _ = Measure.map (observedFullRestrict m) (observedFullKernel ω start a p) := by
      rw [observedSegmentRestrict_comp_fullRestrict]
    _ = (observedFullKernel ω start a).map (observedFullRestrict m) p := by
      rw [Kernel.map_apply _ (measurable_observedFullRestrict m)]
    _ = observedFiniteKernel ω start a m p := observedFullKernel_map_restrict ω start a m p

/-- Reindex a completed prefix from a small cutoff into the corresponding
prefix at a larger cutoff.  Every coordinate is present: at arrival `i ≤ m`,
both prefixes contain exactly the same clock and state indices. -/
def observedPrefixCutoffEmbed {m n : ℕ} (i : ↥(Finset.Iic m)) :
    ObservedPrefix m i.1 → ObservedPrefix n i.1 :=
  fun p ↦
    (fun j ↦ p.1 ⟨⟨j.1.1, Finset.mem_Iic.mpr
      (le_trans (Nat.le_of_lt j.2) (Finset.mem_Iic.mp i.2))⟩, j.2⟩,
      fun j ↦ p.2 ⟨⟨j.1.1, Finset.mem_Iic.mpr
        (le_trans j.2 (Finset.mem_Iic.mp i.2))⟩, j.2⟩)

/-- Reindex a completed prefix from a large cutoff back to a smaller cutoff. -/
def observedPrefixCutoffRestrict {m n : ℕ} (hmn : m ≤ n) (i : ↥(Finset.Iic m)) :
    ObservedPrefix n i.1 → ObservedPrefix m i.1 :=
  fun p ↦
    (fun j ↦ p.1 ⟨observedIndexCast hmn j.1, j.2⟩,
      fun j ↦ p.2 ⟨observedIndexCast hmn j.1, j.2⟩)

lemma measurable_observedPrefixCutoffEmbed {m n : ℕ}
    (i : ↥(Finset.Iic m)) :
    Measurable (observedPrefixCutoffEmbed (n := n) i) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro j
    let k : ObservedClockPrefix m i.1 :=
      ⟨⟨j.1.1, Finset.mem_Iic.mpr
        (le_trans (Nat.le_of_lt j.2) (Finset.mem_Iic.mp i.2))⟩, j.2⟩
    exact (measurable_pi_apply k).comp measurable_fst
  · apply measurable_pi_lambda
    intro j
    let k : ObservedStatePrefix m i.1 :=
      ⟨⟨j.1.1, Finset.mem_Iic.mpr
        (le_trans j.2 (Finset.mem_Iic.mp i.2))⟩, j.2⟩
    exact (measurable_pi_apply k).comp measurable_snd

lemma measurable_observedPrefixCutoffRestrict {m n : ℕ} (hmn : m ≤ n)
    (i : ↥(Finset.Iic m)) :
    Measurable (observedPrefixCutoffRestrict hmn i) := by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ (fun j ↦
      (measurable_pi_apply (⟨observedIndexCast hmn j.1, j.2⟩ :
        ObservedClockPrefix n i.1)).comp measurable_fst)
  · exact measurable_pi_lambda _ (fun j ↦
      (measurable_pi_apply (⟨observedIndexCast hmn j.1, j.2⟩ :
        ObservedStatePrefix n i.1)).comp measurable_snd)

/-- The two prefix reindexings are inverse. -/
theorem observedPrefixCutoffRestrict_embed {m n : ℕ} (hmn : m ≤ n)
    (i : ↥(Finset.Iic m)) :
    observedPrefixCutoffRestrict hmn i ∘ observedPrefixCutoffEmbed i = id := by
  funext p
  apply Prod.ext <;> funext j <;> rfl

/-- The inverse prefix reindexing in the other direction. -/
theorem observedPrefixCutoffEmbed_restrict {m n : ℕ} (hmn : m ≤ n)
    (i : ↥(Finset.Iic m)) :
    observedPrefixCutoffEmbed i ∘ observedPrefixCutoffRestrict hmn i = id := by
  funext p
  apply Prod.ext <;> funext j <;> rfl

/-- Restrict an arbitrary large-cutoff predictable coefficient family.  This
keeps all of its genuine clock and spatial history on every shared prefix. -/
def observedCoefficientFamilyRestrict {m n : ℕ} (hmn : m ≤ n)
    (F : ObservedCoefficientFamily n) : ObservedCoefficientFamily m :=
  fun i p ↦ F (observedIndexCast hmn i) (observedPrefixCutoffEmbed i p)

lemma measurable_observedCoefficientFamilyRestrict {m n : ℕ} (hmn : m ≤ n)
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    (i : ↥(Finset.Iic m)) :
    Measurable (observedCoefficientFamilyRestrict hmn F i) := by
  exact (hF (observedIndexCast hmn i)).comp
    (measurable_observedPrefixCutoffEmbed (n := n) i)

/-- Restriction intertwines the actual completed-prefix projections. -/
theorem observedPrefixCutoffEmbed_observedPrefix {m n : ℕ} (hmn : m ≤ n)
    (i : ↥(Finset.Iic m)) (z : ResidualGapSegment n × ObservedWalkSegment n) :
    observedPrefixCutoffEmbed i
        (observedPrefix i.1 (observedSegmentRestrict hmn z)) =
      observedPrefix i.1 z := by
  apply Prod.ext <;> funext j <;> rfl

/-- A restricted coefficient evaluates to the original coefficient on the
actual shared history. -/
theorem observedCoefficientFamilyRestrict_observedPrefix {m n : ℕ} (hmn : m ≤ n)
    (F : ObservedCoefficientFamily n) (i : ↥(Finset.Iic m))
    (z : ResidualGapSegment n × ObservedWalkSegment n) :
    observedCoefficientFamilyRestrict hmn F i
        (observedPrefix i.1 (observedSegmentRestrict hmn z)) =
      F (observedIndexCast hmn i) (observedPrefix i.1 z) := by
  rw [observedCoefficientFamilyRestrict, observedPrefixCutoffEmbed_observedPrefix]

/-- Exact restriction of one compensated innovation, preserving its residual
gap and its arbitrary predictable coefficient history. -/
theorem observedFiniteInnovation_restrict {m n : ℕ} (hmn : m ≤ n)
    (F : ObservedCoefficientFamily n) (i : ↥(Finset.Iic m))
    (z : ResidualGapSegment n × ObservedWalkSegment n) :
    observedFiniteInnovation (observedCoefficientFamilyRestrict hmn F) i
        (observedSegmentRestrict hmn z) =
      observedFiniteInnovation F (observedIndexCast hmn i) z := by
  rw [observedFiniteInnovation, observedFiniteInnovation,
    observedCoefficientFamilyRestrict_observedPrefix]
  rfl

/-- Exact restriction of one explicit predictable bracket increment. -/
theorem observedFiniteBracketIncrement_restrict {m n : ℕ} (hmn : m ≤ n)
    (F : ObservedCoefficientFamily n) (i : ↥(Finset.Iic m))
    (z : ResidualGapSegment n × ObservedWalkSegment n) :
    observedFiniteBracketIncrement (observedCoefficientFamilyRestrict hmn F) i
        (observedSegmentRestrict hmn z) =
      observedFiniteBracketIncrement F (observedIndexCast hmn i) z := by
  rw [observedFiniteBracketIncrement, observedFiniteBracketIncrement,
    observedCoefficientFamilyRestrict_observedPrefix]
  rfl

/-- Version of innovation restriction with arbitrary but equal natural
indices, useful after expanding the root natural-index wrappers. -/
theorem observedFiniteInnovation_restrict_of_eq {m n : ℕ} (hmn : m ≤ n)
    (F : ObservedCoefficientFamily n) (i : ↥(Finset.Iic m)) (j : ↥(Finset.Iic n))
    (hij : j.1 = i.1) (z : ResidualGapSegment n × ObservedWalkSegment n) :
    observedFiniteInnovation (observedCoefficientFamilyRestrict hmn F) i
        (observedSegmentRestrict hmn z) = observedFiniteInnovation F j z := by
  have hj : j = observedIndexCast hmn i := Subtype.ext hij
  subst j
  exact observedFiniteInnovation_restrict hmn F i z

/-- Bracket counterpart of `observedFiniteInnovation_restrict_of_eq`. -/
theorem observedFiniteBracketIncrement_restrict_of_eq {m n : ℕ} (hmn : m ≤ n)
    (F : ObservedCoefficientFamily n) (i : ↥(Finset.Iic m)) (j : ↥(Finset.Iic n))
    (hij : j.1 = i.1) (z : ResidualGapSegment n × ObservedWalkSegment n) :
    observedFiniteBracketIncrement (observedCoefficientFamilyRestrict hmn F) i
        (observedSegmentRestrict hmn z) = observedFiniteBracketIncrement F j z := by
  have hj : j = observedIndexCast hmn i := Subtype.ext hij
  subst j
  exact observedFiniteBracketIncrement_restrict hmn F i z

/-- Natural-index innovation restriction before the common terminal arrival. -/
theorem observedFiniteInnovationAt_restrict_of_lt {m n : ℕ} (hmn : m ≤ n)
    (F : ObservedCoefficientFamily n) {k : ℕ} (hk : k < m + 1)
    (z : ResidualGapSegment n × ObservedWalkSegment n) :
    observedFiniteInnovationAt (observedCoefficientFamilyRestrict hmn F) k
        (observedSegmentRestrict hmn z) = observedFiniteInnovationAt F k z := by
  have hkn : k < n + 1 := by omega
  simp only [observedFiniteInnovationAt, dif_pos hk, dif_pos hkn]
  exact observedFiniteInnovation_restrict_of_eq hmn F _ _ rfl z

/-- Natural-index bracket restriction before the common terminal arrival. -/
theorem observedFiniteBracketIncrementAt_restrict_of_lt {m n : ℕ} (hmn : m ≤ n)
    (F : ObservedCoefficientFamily n) {k : ℕ} (hk : k < m + 1)
    (z : ResidualGapSegment n × ObservedWalkSegment n) :
    observedFiniteBracketIncrementAt (observedCoefficientFamilyRestrict hmn F) k
        (observedSegmentRestrict hmn z) = observedFiniteBracketIncrementAt F k z := by
  have hkn : k < n + 1 := by omega
  simp only [observedFiniteBracketIncrementAt, dif_pos hk, dif_pos hkn]
  exact observedFiniteBracketIncrement_restrict_of_eq hmn F _ _ rfl z

/-- **Common-horizon process coherence.**  Every arbitrary history-dependent
coefficient family can be restricted so that all sums through arrival `m`
agree exactly, not merely in conditional expectation. -/
theorem observedFiniteProcess_restrict {m n : ℕ} (hmn : m ≤ n)
    (F : ObservedCoefficientFamily n) {t : ℕ} (ht : t ≤ m + 1)
    (z : ResidualGapSegment n × ObservedWalkSegment n) :
    observedFiniteProcess (observedCoefficientFamilyRestrict hmn F) t
        (observedSegmentRestrict hmn z) = observedFiniteProcess F t z := by
  unfold observedFiniteProcess
  apply Finset.sum_congr rfl
  intro k hk
  apply observedFiniteInnovationAt_restrict_of_lt hmn F
  have hkt : k < t := Finset.mem_range.mp hk
  omega

/-- **Common-horizon normalized-process coherence**, with exactly the root's
real-amplitude scale. -/
theorem normalizedObservedFiniteProcess_restrict {m n : ℕ} (hmn : m ≤ n)
    (scale : ℝ) (F : ObservedCoefficientFamily n) {t : ℕ} (ht : t ≤ m + 1)
    (z : ResidualGapSegment n × ObservedWalkSegment n) :
    normalizedObservedFiniteProcess scale (observedCoefficientFamilyRestrict hmn F) t
        (observedSegmentRestrict hmn z) = normalizedObservedFiniteProcess scale F t z := by
  rw [normalizedObservedFiniteProcess, normalizedObservedFiniteProcess,
    observedFiniteProcess_restrict hmn F ht]

/-- **Common-horizon bracket coherence.**  The same path-dependent sum of
quarter-squared coefficients is obtained at both cutoffs. -/
theorem observedFiniteBracket_restrict {m n : ℕ} (hmn : m ≤ n)
    (F : ObservedCoefficientFamily n) {t : ℕ} (ht : t ≤ m + 1)
    (z : ResidualGapSegment n × ObservedWalkSegment n) :
    observedFiniteBracket (observedCoefficientFamilyRestrict hmn F) t
        (observedSegmentRestrict hmn z) = observedFiniteBracket F t z := by
  unfold observedFiniteBracket
  apply Finset.sum_congr rfl
  intro k hk
  apply observedFiniteBracketIncrementAt_restrict_of_lt hmn F
  have hkt : k < t := Finset.mem_range.mp hk
  omega

/-- Normalized bracket coherence with the root's inverse-square scaling. -/
theorem normalizedObservedFiniteBracket_restrict {m n : ℕ} (hmn : m ≤ n)
    (scale : ℝ) (F : ObservedCoefficientFamily n) {t : ℕ} (ht : t ≤ m + 1)
    (z : ResidualGapSegment n × ObservedWalkSegment n) :
    normalizedObservedFiniteBracket scale (observedCoefficientFamilyRestrict hmn F) t
        (observedSegmentRestrict hmn z) = normalizedObservedFiniteBracket scale F t z := by
  rw [normalizedObservedFiniteBracket, normalizedObservedFiniteBracket,
    observedFiniteBracket_restrict hmn F ht]

/-- The compensated square is coherent as well as its two summands. -/
theorem normalizedObservedFiniteCompensatedSquare_restrict {m n : ℕ} (hmn : m ≤ n)
    (scale : ℝ) (F : ObservedCoefficientFamily n) {t : ℕ} (ht : t ≤ m + 1)
    (z : ResidualGapSegment n × ObservedWalkSegment n) :
    normalizedObservedFiniteCompensatedSquare scale
        (observedCoefficientFamilyRestrict hmn F) t (observedSegmentRestrict hmn z) =
      normalizedObservedFiniteCompensatedSquare scale F t z := by
  rw [normalizedObservedFiniteCompensatedSquare, normalizedObservedFiniteCompensatedSquare,
    normalizedObservedFiniteProcess_restrict hmn scale F ht,
    normalizedObservedFiniteBracket_restrict hmn scale F ht]

lemma measurable_observedFiniteInnovationAt {n : ℕ}
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i)) (k : ℕ) :
    Measurable (observedFiniteInnovationAt F k) := by
  by_cases hk : k < n + 1
  · rw [observedFiniteInnovationAt_of_lt F hk]
    exact measurable_observedFiniteInnovation F hF _
  · have hzero : observedFiniteInnovationAt F k = 0 := by
      funext z
      simp [observedFiniteInnovationAt, hk]
    rw [hzero]
    exact measurable_const

lemma measurable_observedFiniteBracketIncrementAt {n : ℕ}
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i)) (k : ℕ) :
    Measurable (observedFiniteBracketIncrementAt F k) := by
  by_cases hk : k < n + 1
  · rw [observedFiniteBracketIncrementAt_of_lt F hk]
    exact measurable_observedFiniteBracketIncrement F hF _
  · have hzero : observedFiniteBracketIncrementAt F k = 0 := by
      funext z
      simp [observedFiniteBracketIncrementAt, hk]
    rw [hzero]
    exact measurable_const

lemma measurable_observedFiniteProcess {n : ℕ}
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i)) (t : ℕ) :
    Measurable (observedFiniteProcess F t) := by
  unfold observedFiniteProcess
  apply Finset.measurable_sum
  intro k _hk
  exact measurable_observedFiniteInnovationAt F hF k

lemma measurable_observedFiniteBracket {n : ℕ}
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i)) (t : ℕ) :
    Measurable (observedFiniteBracket F t) := by
  unfold observedFiniteBracket
  apply Finset.measurable_sum
  intro k _hk
  exact measurable_observedFiniteBracketIncrementAt F hF k

/-- Joint normalized process/bracket observation at a fixed arrival time. -/
def normalizedObservedProfile {n : ℕ} (scale : ℝ)
    (F : ObservedCoefficientFamily n) (t : ℕ)
    (z : ResidualGapSegment n × ObservedWalkSegment n) : ℝ × ℝ :=
  (normalizedObservedFiniteProcess scale F t z,
    normalizedObservedFiniteBracket scale F t z)

lemma measurable_normalizedObservedProfile {n : ℕ} (scale : ℝ)
    (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i)) (t : ℕ) :
    Measurable (normalizedObservedProfile scale F t) := by
  exact (measurable_const.mul (measurable_observedFiniteProcess F hF t)).prodMk
    (measurable_const.mul (measurable_observedFiniteBracket F hF t))

/-- Functional form of joint normalized process/bracket coherence. -/
theorem normalizedObservedProfile_comp_restrict {m n : ℕ} (hmn : m ≤ n)
    (scale : ℝ) (F : ObservedCoefficientFamily n) {t : ℕ} (ht : t ≤ m + 1) :
    normalizedObservedProfile scale (observedCoefficientFamilyRestrict hmn F) t ∘
        observedSegmentRestrict hmn = normalizedObservedProfile scale F t := by
  funext z
  apply Prod.ext
  · exact normalizedObservedFiniteProcess_restrict hmn scale F ht z
  · exact normalizedObservedFiniteBracket_restrict hmn scale F ht z

/-- **Exact common conditional law of the joint normalized profile.**  This is
a projective statement on the original square-ice clock/choice kernels.  It
keeps the amplitude and inverse-square bracket normalizations, all spatial
histories, and the arbitrary correlation of lattice states. -/
theorem observedFiniteKernel_map_normalizedObservedProfile {m n : ℕ} (hmn : m ≤ n)
    (ω : Environment) (start : Lattice) (a : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (scale : ℝ) (F : ObservedCoefficientFamily n) (hF : ∀ i, Measurable (F i))
    {t : ℕ} (ht : t ≤ m + 1) :
    (observedFiniteKernel ω start a n).map (normalizedObservedProfile scale F t) p =
      (observedFiniteKernel ω start a m).map
        (normalizedObservedProfile scale (observedCoefficientFamilyRestrict hmn F) t) p := by
  have hmF : ∀ i, Measurable (observedCoefficientFamilyRestrict hmn F i) :=
    fun i ↦ measurable_observedCoefficientFamilyRestrict hmn F hF i
  calc
    _ = Measure.map (normalizedObservedProfile scale F t)
        (observedFiniteKernel ω start a n p) :=
      Kernel.map_apply _ (measurable_normalizedObservedProfile scale F hF t) p
    _ = Measure.map (normalizedObservedProfile scale
        (observedCoefficientFamilyRestrict hmn F) t ∘ observedSegmentRestrict hmn)
        (observedFiniteKernel ω start a n p) := by
      rw [normalizedObservedProfile_comp_restrict hmn scale F ht]
    _ = Measure.map (normalizedObservedProfile scale
        (observedCoefficientFamilyRestrict hmn F) t)
        (Measure.map (observedSegmentRestrict hmn) (observedFiniteKernel ω start a n p)) := by
      rw [Measure.map_map
        (measurable_normalizedObservedProfile scale
          (observedCoefficientFamilyRestrict hmn F) hmF t)
        (measurable_observedSegmentRestrict hmn)]
    _ = Measure.map (normalizedObservedProfile scale
        (observedCoefficientFamilyRestrict hmn F) t)
        ((observedFiniteKernel ω start a n).map (observedSegmentRestrict hmn) p) := by
      rw [Kernel.map_apply _ (measurable_observedSegmentRestrict hmn)]
    _ = Measure.map (normalizedObservedProfile scale
        (observedCoefficientFamilyRestrict hmn F) t)
        (observedFiniteKernel ω start a m p) := by
      rw [observedFiniteKernel_map_restrict ω start a hmn p]
    _ = (observedFiniteKernel ω start a m).map
        (normalizedObservedProfile scale (observedCoefficientFamilyRestrict hmn F) t) p :=
      (Kernel.map_apply _ (measurable_normalizedObservedProfile scale
        (observedCoefficientFamilyRestrict hmn F) hmF t) p).symm

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.Coherence
