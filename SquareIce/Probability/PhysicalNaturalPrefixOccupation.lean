import SquareIce.Probability.NaturalPhysicalOccupationCandidate
import SquareIce.Probability.DeterministicTimePredictableOccupation

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Strict-prefix measurability of physical occupation

The fixed-time physical bracket occupation is already known to be continuous
pathwise and ambient measurable. This file proves the missing strict-clock/
choice-prefix statement: on every good real-time count stratum, its completed
bracket, centered-holding defect and unfinished current-age term are all
measurable from the literal real-time past. Consequently the literal
occupation is measurable for the stratified pre-stopping sigma-algebra.

The good-fibre hypothesis is used only to identify realized holding times with
raw gaps. The fallback clock remains in the global statement through ambient
measurability. This is not adaptation to the smaller joint corrected-path
filtration: no reverse reconstruction of the clock/choice prefix from that
path is asserted, and neither strong predictability nor a compensating
martingale is claimed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.PhysicalNaturalPrefixOccupation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.DeterministicTimePredictableOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

/-- Restriction gives monotonicity of the strict real-time past in the number
of completed jumps. -/
lemma realTimeStratumPast_mono : Monotone realTimeStratumPast := by
  apply monotone_nat_of_le_succ
  intro a
  cases a with
  | zero => exact bot_le
  | succ a =>
      change MeasurableSpace.comap (realTimePast a) inferInstance ≤
        MeasurableSpace.comap (realTimePast (a + 1)) inferInstance
      let R : RealTimePastData (a + 1) → RealTimePastData a := fun p =>
        ((fun j : ↥(Finset.range (a + 1)) =>
          p.1 ⟨j.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp j.2))⟩),
        (fun j : ↥(Finset.Iic a) =>
          p.2 ⟨j.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp j.2).trans (Nat.le_succ a))⟩))
      have hR : Measurable R := by
        apply Measurable.prodMk
        · exact measurable_pi_lambda _ (fun j =>
            (measurable_pi_apply
              (⟨j.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp j.2))⟩ :
                ↥(Finset.range (a + 2)))).comp measurable_fst)
        · exact measurable_pi_lambda _ (fun j =>
            (measurable_pi_apply
              (⟨j.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp j.2).trans (Nat.le_succ a))⟩ :
                ↥(Finset.Iic (a + 1)))).comp measurable_snd)
      have heq : realTimePast a = R ∘ realTimePast (a + 1) := by
        funext z
        apply Prod.ext
        · funext j
          rfl
        · rfl
      rw [heq]
      exact (hR.comp (Measurable.of_comap_le le_rfl)).comap_le

/-- Completed-jump energy is visible in the strict real-time past via its
exact relation to physical jump energy. -/
lemma stronglyMeasurable_completedJumpBracketDensity_stratumPast
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[realTimeStratumPast k]
      (completedJumpBracketDensity i F ω start k) := by
  have heq : completedJumpBracketDensity i F ω start k = fun z =>
      (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start k z := by
    funext z
    rw [physicalJumpBracketDensity_eq_two_completed]
    ring
  rw [heq]
  exact (stronglyMeasurable_physicalJumpBracketDensity_stratumPast
    i F ω start k).const_mul (1 / 2 : ℝ)

/-- Every finite cumulative completed-arrival bracket is strictly-prefix
measurable. -/
lemma stronglyMeasurable_completedJumpCumulativeBracket_stratumPast
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[realTimeStratumPast k]
      (completedJumpCumulativeBracket i F ω start k) := by
  unfold completedJumpCumulativeBracket
  apply Finset.stronglyMeasurable_sum
  intro j hj
  exact (stronglyMeasurable_completedJumpBracketDensity_stratumPast
    i F ω start j).mono (realTimeStratumPast_mono (Nat.le_of_lt (Finset.mem_range.mp hj)))

/-- A raw gap strictly before jump `a+1` is visible from its strict past. -/
lemma stronglyMeasurable_rawGap_stratumPast {a j : ℕ} (hj : j < a + 1) :
    StronglyMeasurable[realTimeStratumPast (a + 1)] (fun z : QuenchedSpace => z.1 j) := by
  change StronglyMeasurable[MeasurableSpace.comap (realTimePast a) inferInstance]
    (fun z : QuenchedSpace => z.1 j)
  have hp : Measurable[MeasurableSpace.comap (realTimePast a) inferInstance]
      (realTimePast a) := Measurable.of_comap_le le_rfl
  have hgap : (fun z : QuenchedSpace => z.1 j) =
      (fun p : RealTimePastData a => p.1 ⟨j, Finset.mem_range.mpr hj⟩) ∘
        realTimePast a := by
    funext z
    rfl
  rw [hgap]
  exact ((measurable_pi_apply ⟨j, Finset.mem_range.mpr hj⟩).comp
    (measurable_fst.comp hp)).stronglyMeasurable

lemma stronglyMeasurable_rawGap_le_stratumPast {k j : ℕ} (hj : j < k) :
    StronglyMeasurable[realTimeStratumPast k] (fun z : QuenchedSpace => z.1 j) := by
  cases k with
  | zero => omega
  | succ a => exact stronglyMeasurable_rawGap_stratumPast hj

/-- The age at the fixed count, computed only from strict raw gaps. -/
noncomputable def realTimePrefixAge (s : ℝ≥0) (k : ℕ) (z : QuenchedSpace) : ℝ :=
  (s : ℝ) - ∑ j ∈ Finset.range k, z.1 j

lemma realTimePrefixAge_eq_currentAge (s : ℝ≥0) (a : ℕ) (z : QuenchedSpace) :
    realTimePrefixAge s (a + 1) z = realTimeCurrentAge (s : ℝ) (realTimePast a z).1 := by
  unfold realTimePrefixAge realTimeCurrentAge
  congr 1
  exact (Finset.sum_attach (Finset.range (a + 1)) (fun j => z.1 j)).symm

lemma stronglyMeasurable_realTimePrefixAge (s : ℝ≥0) (k : ℕ) :
    StronglyMeasurable[realTimeStratumPast k] (realTimePrefixAge s k) := by
  cases k with
  | zero =>
      have heq : realTimePrefixAge s 0 = fun _ : QuenchedSpace => (s : ℝ) := by
        funext z
        simp [realTimePrefixAge]
      rw [heq]
      exact stronglyMeasurable_const
  | succ a =>
      have heq : realTimePrefixAge s (a + 1) =
          realTimeCurrentAge (s : ℝ) ∘ (fun z => (realTimePast a z).1) := by
        funext z
        exact realTimePrefixAge_eq_currentAge s a z
      rw [heq]
      have hp : Measurable[MeasurableSpace.comap (realTimePast a) inferInstance]
          (realTimePast a) := Measurable.of_comap_le le_rfl
      exact ((measurable_realTimeCurrentAge (s : ℝ) a).comp
        (measurable_fst.comp hp)).stronglyMeasurable

/-- The strict-prefix representative uses raw gaps in the centered-holding
defect deliberately; they equal realized holding times only on good fibres. -/
noncomputable def strictPrefixPhysicalOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (k : ℕ) (z : QuenchedSpace) : ℝ :=
  completedJumpCumulativeBracket i F ω start k z +
    (∑ j ∈ Finset.range k, 2 * (z.1 j - 1 / 2) *
      completedJumpBracketDensity i F ω start j z) +
    realTimePrefixAge s k z * physicalJumpBracketDensity i F ω start k z

lemma stronglyMeasurable_strictPrefixPhysicalOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (k : ℕ) :
    StronglyMeasurable[realTimeStratumPast k]
      (strictPrefixPhysicalOccupation i F ω start s k) := by
  apply StronglyMeasurable.add
  · apply StronglyMeasurable.add
    · exact stronglyMeasurable_completedJumpCumulativeBracket_stratumPast
        i F ω start k
    · have heq : (fun z : QuenchedSpace => ∑ j ∈ Finset.range k,
          2 * (z.1 j - 1 / 2) * completedJumpBracketDensity i F ω start j z) =
          ∑ j ∈ Finset.range k, fun z : QuenchedSpace =>
            2 * (z.1 j - 1 / 2) * completedJumpBracketDensity i F ω start j z := by
        funext z
        simp only [Finset.sum_apply]
      rw [heq]
      apply Finset.stronglyMeasurable_sum
      intro j hj
      apply StronglyMeasurable.mul
      · exact (stronglyMeasurable_rawGap_le_stratumPast
          (Finset.mem_range.mp hj)).sub
          stronglyMeasurable_const |>.const_mul 2
      · exact (stronglyMeasurable_completedJumpBracketDensity_stratumPast
          i F ω start j).mono (realTimeStratumPast_mono
            (Nat.le_of_lt (Finset.mem_range.mp hj)))
  · exact (stronglyMeasurable_realTimePrefixAge s k).mul
      (stronglyMeasurable_physicalJumpBracketDensity_stratumPast i F ω start k)

/-- On a good stratum the representative is exactly the actual occupied
integral, including its current age and all signed holding terms. -/
theorem fixedTimePhysicalBracketOccupation_eq_strictPrefix_of_mem_goodStratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {k : ℕ} {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s k) :
    fixedTimePhysicalBracketOccupation i F ω start s z =
      strictPrefixPhysicalOccupation i F ω start s k z := by
  have hcount : (realizedJumpClock z.1).count (s : ℝ) = k := by
    change ClockBridge.realizedCount z.1 s = k
    rw [realizedCount_eq_of_good z.1 hz.2]
    calc
      count canonicalGap s z.1 = realTimeStratifiedCount s z :=
        (realTimeStratifiedCount_eq_count_of_good hz.2).symm
      _ = k := realTimeStratifiedCount_eq_of_mem_goodStratum hz
  rw [fixedTimePhysicalBracketOccupation_eq_explicit, hcount]
  unfold strictPrefixPhysicalOccupation completedHoldingBracketDefect
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hH := realizedHoldingTime_of_good z.1 hz.2 j
    change 2 * (realizedHoldingTime z.1 j - 1 / 2) *
      completedJumpBracketDensity i F ω start j z = _
    rw [hH]
  · unfold realTimePrefixAge
    have hSum : (∑ j ∈ Finset.range k, realizedHoldingTime z.1 j) =
        ∑ j ∈ Finset.range k, z.1 j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hH := realizedHoldingTime_of_good z.1 hz.2 j
      change realizedHoldingTime z.1 j = z.1 j
      exact hH
    rw [hSum]

/-- Global stratified pre-stopping measurability of the actual occupied
integral. The strict-prefix representative is used only on good strata; the
ambient theorem accounts for the explicit regular fallback elsewhere. -/
theorem measurable_fixedTimePhysicalBracketOccupation_preStopping
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Measurable[realTimePreStoppingMeasurableSpace s]
      (fixedTimePhysicalBracketOccupation i F ω start s) := by
  intro C hC
  refine ⟨measurable_fixedTimePhysicalBracketOccupation i F ω start s hC,
    fun k => ?_⟩
  let B : Set QuenchedSpace := strictPrefixPhysicalOccupation i F ω start s k ⁻¹' C
  refine ⟨B, (stronglyMeasurable_strictPrefixPhysicalOccupation
    i F ω start s k).measurable hC, ?_⟩
  ext z
  by_cases hz : z ∈ goodRealTimeStratum s k
  · have heq := fixedTimePhysicalBracketOccupation_eq_strictPrefix_of_mem_goodStratum
      i F ω start hz
    simp [B, hz, heq]
  · simp [B, hz]

/-- One-arrival client: the completed old interval contributes twice its raw
gap times old energy, and the unfinished interval contributes exact age times
the new outgoing physical density. -/
theorem fixedTimePhysicalBracketOccupation_eq_two_mul_gap_zero_add_current_of_mem_goodStratum_one
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s 1) :
    fixedTimePhysicalBracketOccupation i F ω start s z =
      2 * z.1 0 * completedJumpBracketDensity i F ω start 0 z +
        realTimeCurrentAge (s : ℝ) (realTimePast 0 z).1 *
          physicalJumpBracketDensity i F ω start 1 z := by
  rw [fixedTimePhysicalBracketOccupation_eq_strictPrefix_of_mem_goodStratum
    i F ω start hz]
  unfold strictPrefixPhysicalOccupation
  rw [realTimePrefixAge_eq_currentAge]
  simp only [Finset.range_one, Finset.sum_singleton, completedJumpCumulativeBracket,
    physicalJumpBracketDensity_eq_two_completed]
  ring

end

end SquareIce.FullPlaneWalk.PhysicalNaturalPrefixOccupation
