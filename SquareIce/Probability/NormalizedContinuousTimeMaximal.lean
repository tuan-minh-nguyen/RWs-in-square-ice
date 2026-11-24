import SquareIce.Probability.NormalizedFiniteGridMaximal
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continuous-time maximal control for the corrected vector path

The finite-grid weak Doob estimate is extended to a genuine strict crossing of
an interval by the literal two-axis corrected trajectory.  Nested dyadic grids
exhaust all possible crossing times.  At an interior time, right-continuity of
the actual path preserves a strict crossing on a small interval to its right;
the next dyadic point then detects it.  The endpoint is already on every grid
after refinement.  Continuity from below for the quenched probability measure
finishes the estimate with the unchanged terminal second moment.

This is an interval-corridor estimate for the corrected path, not a uniform
terminal-moment estimate, a modulus-of-continuity bound, corrector removal, or
J1 tightness.  No assumption of path continuity is introduced.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ContinuousTimeMaximal

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

/-- Mesh of the level-`n` dyadic partition of the window `[s,t]`. -/
def dyadicMesh (s t : ℝ≥0) (n : ℕ) : ℝ≥0 := (t - s) / (2 : ℝ≥0) ^ n

lemma dyadicMesh_pos {s t : ℝ≥0} (hst : s < t) (n : ℕ) : 0 < dyadicMesh s t n := by
  exact div_pos (tsub_pos_of_lt hst) (pow_pos (by norm_num) n)

/-- The level-`n` dyadic points, with terminal index `2^n`. -/
def dyadicGridTime (s t : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  correctedGridTime s (dyadicMesh s t n) k

lemma monotone_dyadicGridTime (s t : ℝ≥0) (n : ℕ) : Monotone (dyadicGridTime s t n) := by
  exact monotone_correctedGridTime s (dyadicMesh s t n)

lemma dyadicGridTime_terminal {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) :
    dyadicGridTime s t n (2 ^ n) = t := by
  unfold dyadicGridTime correctedGridTime dyadicMesh
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_cancel₀ _ (ne_of_gt (pow_pos (by norm_num : (0 : ℝ≥0) < 2) n))]
  exact add_tsub_cancel_of_le hst

@[simp] lemma dyadicGridTime_zero (s t : ℝ≥0) (n : ℕ) :
    dyadicGridTime s t n 0 = s := by
  simp [dyadicGridTime, correctedGridTime]

/-- Refinement doubles a grid index and leaves its time unchanged. -/
lemma dyadicGridTime_refine (s t : ℝ≥0) (n k : ℕ) :
    dyadicGridTime s t (n + 1) (2 * k) = dyadicGridTime s t n k := by
  unfold dyadicGridTime correctedGridTime dyadicMesh
  simp only [Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  congr 1
  field_simp [ne_of_gt (pow_pos (by norm_num : (0 : ℝ≥0) < 2) n)]

lemma tendsto_dyadicMesh (s t : ℝ≥0) : Tendsto (dyadicMesh s t) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hmul := hpow.const_mul (t - s)
  change Tendsto (fun n : ℕ => (t - s) * ((2 : ℝ≥0) ^ n)⁻¹) atTop (𝓝 0)
  simpa only [mul_zero, one_div, one_mul, inv_pow] using hmul

/-- **Right dyadic approximation.**  If `u` lies strictly before both `t` and
`b`, some point of a sufficiently fine `[s,t]` grid lies strictly between `u`
and both endpoints.  The explicit `floor + 1` index avoids choosing `u` itself,
which is essential when only right-continuity is available. -/
lemma exists_dyadicGridTime_between {s u t b : ℝ≥0} (hsu : s ≤ u)
    (hut : u < t) (hub : u < b) :
    ∃ n k : ℕ, k ≤ 2 ^ n ∧ u < dyadicGridTime s t n k ∧
      dyadicGridTime s t n k < t ∧ dyadicGridTime s t n k < b := by
  let η : ℝ≥0 := min (t - u) (b - u)
  have hη : 0 < η := lt_min (tsub_pos_of_lt hut) (tsub_pos_of_lt hub)
  have hev : ∀ᶠ n in atTop, dyadicMesh s t n < η :=
    (tendsto_dyadicMesh s t).eventually (Iio_mem_nhds hη)
  obtain ⟨n, hn⟩ := hev.exists
  let x : ℝ≥0 := (u - s) / (t - s)
  let r : ℝ≥0 := x * (2 : ℝ≥0) ^ n
  let k : ℕ := ⌊r⌋₊ + 1
  have hδ : 0 < dyadicMesh s t n := dyadicMesh_pos (hsu.trans_lt hut) n
  have hts : 0 < t - s := tsub_pos_of_lt (hsu.trans_lt hut)
  have hx : x < 1 := by
    exact (div_lt_one hts).2 (tsub_lt_tsub_right_of_le hsu hut)
  have hr : r < (2 : ℝ≥0) ^ n := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hx (pow_pos (by norm_num) n)
  have hk : k ≤ 2 ^ n := by
    exact Nat.add_one_le_iff.2 ((Nat.floor_lt (zero_le)).2 (by simpa using hr))
  have hxident : r * dyadicMesh s t n = u - s := by
    dsimp [r, x, dyadicMesh]
    field_simp [ne_of_gt hts, ne_of_gt (pow_pos (by norm_num : (0 : ℝ≥0) < 2) n)]
  have hlower : u < dyadicGridTime s t n k := by
    have hkr : r < (k : ℝ≥0) := by
      simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one r
    have hm := mul_lt_mul_of_pos_right hkr hδ
    rw [hxident] at hm
    unfold dyadicGridTime correctedGridTime
    rw [show u = s + (u - s) from (add_tsub_cancel_of_le hsu).symm]
    exact add_lt_add_right hm s
  have hupper : dyadicGridTime s t n k < u + η := by
    have hkr : (k : ℝ≥0) ≤ r + 1 := by
      simp only [k, Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (Nat.floor_le zero_le) 1
    have hm := mul_le_mul_of_nonneg_right hkr hδ.le
    rw [add_mul, hxident, one_mul] at hm
    have hgrid : dyadicGridTime s t n k ≤ u + dyadicMesh s t n := by
      unfold dyadicGridTime correctedGridTime
      rw [show u = s + (u - s) from (add_tsub_cancel_of_le hsu).symm]
      simpa only [add_assoc] using add_le_add_right hm s
    exact hgrid.trans_lt (add_lt_add_right hn u)
  refine ⟨n, k, hk, hlower, ?_, ?_⟩
  · exact hupper.trans_le (by
      rw [show t = u + (t - u) from (add_tsub_cancel_of_le hut.le).symm]
      exact add_le_add_right (min_le_left _ _) u)
  · exact hupper.trans_le (by
      rw [show b = u + (b - u) from (add_tsub_cancel_of_le hub.le).symm]
      exact add_le_add_right (min_le_right _ _) u)

/-- The actual vector path is right-continuous after restriction to nonnegative
real time.  Coordinatewise càdlàg regularity and continuity of `WithLp.toLp`
are used; there is no continuity assumption at jump times. -/
lemma continuousWithinAt_realizedCorrectedVectorProcess_Ioi
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) (u : ℝ≥0) :
    ContinuousWithinAt (fun v : ℝ≥0 => realizedCorrectedVectorProcess F ω start v z)
      (Set.Ioi u) u := by
  have hreal : ContinuousWithinAt
      (fun r : ℝ => WithLp.toLp 2 (fun i => continuousCorrectedProcess
        (realizedJumpClock z.1) i F ω start z.2 r)) (Set.Ioi (u : ℝ)) (u : ℝ) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Axis => ℂ)).continuousAt.comp_continuousWithinAt
    rw [continuousWithinAt_pi]
    intro i
    exact (isCadlagPath_continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2).1 (u : ℝ)
  exact hreal.comp NNReal.continuous_coe.continuousAt.continuousWithinAt
    (fun _ hv => hv)

lemma continuousWithinAt_realizedCorrectedVectorIncrement_normSq_Ioi
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) (s u : ℝ≥0) :
    ContinuousWithinAt (fun v : ℝ≥0 =>
      ‖realizedCorrectedVectorIncrement F ω start s v z‖ ^ 2) (Set.Ioi u) u := by
  exact ((continuousWithinAt_realizedCorrectedVectorProcess_Ioi F ω start z u).sub
    continuousWithinAt_const).norm.pow 2


/-- Strict crossing on the level-`n` dyadic grid. -/
def correctedDyadicCrossing
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s t : ℝ≥0) (ε : ℝ) (n : ℕ) : Set QuenchedSpace :=
  {z | ε < correctedVectorWindowMaxSq F ω start s (dyadicMesh s t n) (2 ^ n) z}

/-- Strict crossing at some genuine time in the full interval `[s,t]`.  This
is an existential interval event, not a sampling-grid event. -/
def correctedIntervalCrossing
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s t : ℝ≥0) (ε : ℝ) : Set QuenchedSpace :=
  {z | ∃ u : ℝ≥0, s ≤ u ∧ u ≤ t ∧
    ε < ‖realizedCorrectedVectorIncrement F ω start s u z‖ ^ 2}

lemma correctedDyadicCrossing_subset_succ
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s t : ℝ≥0) (ε : ℝ) (n : ℕ) :
    correctedDyadicCrossing F ω start s t ε n ⊆
      correctedDyadicCrossing F ω start s t ε (n + 1) := by
  intro z hz
  rw [correctedDyadicCrossing, mem_ofPred_eq, correctedVectorWindowMaxSq,
    Finset.lt_sup'_iff] at hz ⊢
  obtain ⟨k, hk, hεk⟩ := hz
  have hk' : k ≤ 2 ^ n := by
    simpa only [Finset.mem_range, Nat.lt_add_one_iff] using hk
  refine ⟨2 * k, ?_, ?_⟩
  · rw [Finset.mem_range, Nat.lt_add_one_iff, pow_succ]
    simpa only [mul_comm] using Nat.mul_le_mul_left 2 hk'
  · change ε < ‖realizedCorrectedVectorIncrement F ω start s
      (dyadicGridTime s t (n + 1) (2 * k)) z‖ ^ 2
    rw [dyadicGridTime_refine]
    exact hεk

lemma monotone_correctedDyadicCrossing
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s t : ℝ≥0) (ε : ℝ) : Monotone (correctedDyadicCrossing F ω start s t ε) := by
  apply monotone_nat_of_le_succ
  exact correctedDyadicCrossing_subset_succ F ω start s t ε

lemma mem_correctedDyadicCrossing_of_terminal
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) {ε : ℝ} {z : QuenchedSpace}
    (hz : ε < ‖realizedCorrectedVectorIncrement F ω start s t z‖ ^ 2) :
    z ∈ correctedDyadicCrossing F ω start s t ε 0 := by
  rw [correctedDyadicCrossing, mem_ofPred_eq, correctedVectorWindowMaxSq,
    Finset.lt_sup'_iff]
  refine ⟨1, by simp, ?_⟩
  change ε < ‖realizedCorrectedVectorIncrement F ω start s
    (dyadicGridTime s t 0 1) z‖ ^ 2
  have ht : dyadicGridTime s t 0 1 = t := by
    simpa using dyadicGridTime_terminal hst 0
  rw [ht]
  exact hz

lemma mem_correctedDyadicCrossing_of_interior
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s u t : ℝ≥0} (hsu : s ≤ u) (hut : u < t) {ε : ℝ} {z : QuenchedSpace}
    (hz : ε < ‖realizedCorrectedVectorIncrement F ω start s u z‖ ^ 2) :
    ∃ n, z ∈ correctedDyadicCrossing F ω start s t ε n := by
  have hcont := continuousWithinAt_realizedCorrectedVectorIncrement_normSq_Ioi
    F ω start z s u
  have hevent : {v : ℝ≥0 | ε <
      ‖realizedCorrectedVectorIncrement F ω start s v z‖ ^ 2} ∈ 𝓝[>] u :=
    hcont (Ioi_mem_nhds hz)
  obtain ⟨b, hub, hb⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hut).1 hevent
  obtain ⟨n, k, hk, hug, _hkt, hkb⟩ :=
    exists_dyadicGridTime_between hsu hut hub
  refine ⟨n, ?_⟩
  rw [correctedDyadicCrossing, mem_ofPred_eq, correctedVectorWindowMaxSq,
    Finset.lt_sup'_iff]
  refine ⟨k, ?_, ?_⟩
  · simpa only [Finset.mem_range, Nat.lt_add_one_iff] using hk
  · exact hb ⟨hug, hkb⟩

/-- **Countable exhaustion of the actual interval event.**  No regularity is
needed beyond the proved right-continuity of the corrected path.  In particular,
a jump overshoot at a non-grid time is not lost. -/
theorem correctedIntervalCrossing_eq_iUnion_dyadic
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) (ε : ℝ) :
    correctedIntervalCrossing F ω start s t ε =
      ⋃ n, correctedDyadicCrossing F ω start s t ε n := by
  ext z
  constructor
  · rintro ⟨u, hsu, hut, hεu⟩
    rcases eq_or_lt_of_le hut with rfl | hut'
    · exact mem_iUnion.2 ⟨0, mem_correctedDyadicCrossing_of_terminal
        F ω start hst hεu⟩
    · exact mem_iUnion.2 (mem_correctedDyadicCrossing_of_interior
        F ω start hsu hut' hεu)
  · intro hz
    obtain ⟨n, hz⟩ := mem_iUnion.1 hz
    rw [correctedDyadicCrossing, mem_ofPred_eq, correctedVectorWindowMaxSq,
      Finset.lt_sup'_iff] at hz
    obtain ⟨k, hk, hεk⟩ := hz
    have hk' : k ≤ 2 ^ n := by simpa only [Finset.mem_range, Nat.lt_add_one_iff] using hk
    refine ⟨dyadicGridTime s t n k, ?_, ?_, hεk⟩
    · change s ≤ s + (k : ℝ≥0) * dyadicMesh s t n
      exact le_add_of_nonneg_right (by positivity)
    · calc
        dyadicGridTime s t n k ≤ dyadicGridTime s t n (2 ^ n) :=
          monotone_dyadicGridTime s t n hk'
        _ = t := dyadicGridTime_terminal hst n

lemma measurableSet_correctedDyadicCrossing
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s t : ℝ≥0) (ε : ℝ) (n : ℕ) :
    MeasurableSet (correctedDyadicCrossing F ω start s t ε n) := by
  exact measurableSet_lt measurable_const
    (measurable_correctedVectorWindowMaxSq F ω start s (dyadicMesh s t n) (2 ^ n))

theorem measurableSet_correctedIntervalCrossing
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) (ε : ℝ) :
    MeasurableSet (correctedIntervalCrossing F ω start s t ε) := by
  rw [correctedIntervalCrossing_eq_iUnion_dyadic F ω start hst ε]
  exact MeasurableSet.iUnion (measurableSet_correctedDyadicCrossing F ω start s t ε)

/-- Every strict dyadic crossing has the original finite-grid Doob bound, with
its terminal time identified as exactly `t`. -/
theorem measureReal_correctedDyadicCrossing_le
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) (ε : ℝ≥0) (hε : 0 < ε) :
    (independentQuenchedLaw ω start).real
      (correctedDyadicCrossing F ω start s t (ε : ℝ) n) ≤
      (∫ z, ‖realizedCorrectedVectorIncrement F ω start s t z‖ ^ 2
        ∂independentQuenchedLaw ω start) / (ε : ℝ) := by
  have hmain := measureReal_correctedVectorWindowMaxSq_le
    F ω start s (dyadicMesh s t n) (2 ^ n) ε hε
  rw [show correctedGridTime s (dyadicMesh s t n) (2 ^ n) = t from
    dyadicGridTime_terminal hst n] at hmain
  apply (measureReal_mono ?_).trans hmain
  intro z hz
  change (ε : ℝ) < correctedVectorWindowMaxSq F ω start s
    (dyadicMesh s t n) (2 ^ n) z at hz
  change (ε : ℝ) ≤ correctedVectorWindowMaxSq F ω start s
    (dyadicMesh s t n) (2 ^ n) z
  exact hz.le

/-- **Continuous-time weak Doob corridor for the literal corrected path.**  The
probability of exceeding `ε` at *any* time in `[s,t]` is at most the terminal
second moment divided by `ε`.  The numerator and denominator are unchanged
from the finite-grid theorem; no grid index remains. -/
theorem measureReal_correctedIntervalCrossing_le
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) (ε : ℝ≥0) (hε : 0 < ε) :
    (independentQuenchedLaw ω start).real
      (correctedIntervalCrossing F ω start s t (ε : ℝ)) ≤
      (∫ z, ‖realizedCorrectedVectorIncrement F ω start s t z‖ ^ 2
        ∂independentQuenchedLaw ω start) / (ε : ℝ) := by
  let P := independentQuenchedLaw ω start
  let A := correctedIntervalCrossing F ω start s t (ε : ℝ)
  let D := correctedDyadicCrossing F ω start s t (ε : ℝ)
  let I := ∫ z, ‖realizedCorrectedVectorIncrement F ω start s t z‖ ^ 2 ∂P
  have hI : 0 ≤ I := integral_nonneg fun z => sq_nonneg _
  have hR : 0 ≤ I / (ε : ℝ) := div_nonneg hI (by exact_mod_cast hε.le)
  have hD : ∀ n, P (D n) ≤ ENNReal.ofReal (I / (ε : ℝ)) := by
    intro n
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (D n))]
    exact ENNReal.ofReal_le_ofReal (measureReal_correctedDyadicCrossing_le
      F ω start hst n ε hε)
  have hA : A = ⋃ n, D n := correctedIntervalCrossing_eq_iUnion_dyadic
    F ω start hst (ε : ℝ)
  have hμ : P A ≤ ENNReal.ofReal (I / (ε : ℝ)) := by
    rw [hA, (monotone_correctedDyadicCrossing F ω start s t (ε : ℝ)).measure_iUnion]
    exact iSup_le hD
  change P.real A ≤ I / (ε : ℝ)
  rw [measureReal_def]
  simpa only [ENNReal.toReal_ofReal hR] using
    (ENNReal.toReal_le_toReal (measure_ne_top P A) ENNReal.ofReal_ne_top).2 hμ

/-- Faithful normalization of the continuous-time interval corridor: amplitude
`a` divides the path, hence `a²` divides its squared Euclidean norm. -/
theorem measureReal_normalizedCorrectedIntervalCrossing_le
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    (independentQuenchedLaw ω start).real {z | ∃ u : ℝ≥0, s ≤ u ∧ u ≤ t ∧
      ε < ‖realizedCorrectedVectorIncrement F ω start s u z‖ ^ 2 / a ^ 2} ≤
      (∫ z, ‖realizedCorrectedVectorIncrement F ω start s t z‖ ^ 2
        ∂independentQuenchedLaw ω start) / (ε * a ^ 2) := by
  let ε' : ℝ≥0 := ⟨ε * a ^ 2, mul_nonneg hε.le (sq_nonneg a)⟩
  have hε' : 0 < ε' := mul_pos hε (sq_pos_of_pos ha)
  have hmain := measureReal_correctedIntervalCrossing_le F ω start hst ε' hε'
  have hset : {z : QuenchedSpace | ∃ u : ℝ≥0, s ≤ u ∧ u ≤ t ∧
      ε < ‖realizedCorrectedVectorIncrement F ω start s u z‖ ^ 2 / a ^ 2} =
      correctedIntervalCrossing F ω start s t (ε' : ℝ) := by
    ext z
    simp only [mem_ofPred_eq, correctedIntervalCrossing]
    apply exists_congr
    intro u
    apply and_congr_right
    intro _hsu
    apply and_congr_right
    intro _hut
    change ε < ‖realizedCorrectedVectorIncrement F ω start s u z‖ ^ 2 / a ^ 2 ↔
      ε * a ^ 2 < ‖realizedCorrectedVectorIncrement F ω start s u z‖ ^ 2
    exact (lt_div_iff₀ (a := ε)
      (b := ‖realizedCorrectedVectorIncrement F ω start s u z‖ ^ 2)
      (c := a ^ 2) (sq_pos_of_pos ha))
  rw [hset]
  exact hmain

/-- A terminal normalized second-moment bound `K` now controls the full-time
interval crossing by `K / ε`, rather than only every finite mesh separately. -/
theorem measureReal_normalizedCorrectedIntervalCrossing_le_of_secondMoment_le
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) {a ε K : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hK : (∫ z, ‖realizedCorrectedVectorIncrement F ω start s t z‖ ^ 2
      ∂independentQuenchedLaw ω start) / a ^ 2 ≤ K) :
    (independentQuenchedLaw ω start).real {z | ∃ u : ℝ≥0, s ≤ u ∧ u ≤ t ∧
      ε < ‖realizedCorrectedVectorIncrement F ω start s u z‖ ^ 2 / a ^ 2} ≤
      K / ε := by
  let I := ∫ z, ‖realizedCorrectedVectorIncrement F ω start s t z‖ ^ 2
    ∂independentQuenchedLaw ω start
  calc
    (independentQuenchedLaw ω start).real {z | ∃ u : ℝ≥0, s ≤ u ∧ u ≤ t ∧
      ε < ‖realizedCorrectedVectorIncrement F ω start s u z‖ ^ 2 / a ^ 2} ≤
        I / (ε * a ^ 2) :=
      measureReal_normalizedCorrectedIntervalCrossing_le F ω start hst ha hε
    _ = (I / a ^ 2) / ε := by
      field_simp [ne_of_gt ha, ne_of_gt hε]
    _ ≤ K / ε := div_le_div_of_nonneg_right hK hε.le

end

end SquareIce.FullPlaneWalk.ContinuousTimeMaximal
