import SquareIce.Probability.Martingale.ContinuousCorrectedNaturalTwoTime
import Mathlib.Probability.Martingale.Basic

set_option maxHeartbeats 400000

/-!
# The continuous corrected trajectory is a natural-path martingale

The fixed-stratum identity expresses the next raw completed-jump innovation as
the negated age correction minus the unfinished correction.  Conditioning this
identity on the natural path past and comparing it with the proved renewed
pre-stopping law cancels the age correction.  Thus the unfinished correction
has conditional mean zero, without asserting natural-past measurability of the
unfinished correction, the arrival count, or the current age separately.

At time zero the natural past is bottom because the corrected path through
zero is the constant zero path.  The tower rule then transports the zero
conditional residue at a positive later time to every earlier natural time.
The resulting theorem concerns the literal realized continuous corrected
process and its own natural filtration.  It does not construct a normalized
bracket, prove tightness, or prove either paper target.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.PoissonRestart
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.CompletedArrival

/-- On a good real-time stratum, the realized unfinished correction is the
fixed-index correction used by the raw-innovation identity. -/
lemma realizedUnfinishedCorrection_eq_of_mem_goodStratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {k : ℕ} {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s k) :
    realizedUnfinishedCorrection i F ω start s z =
      unfinishedStraddleCorrection i F ω start (s : ℝ) k z :=
  realizedUnfinishedCorrection_eq_of_good_straddle i F ω start z hz.2 hz.1

/-- The realized next raw innovation is the realized negated age correction
minus the realized unfinished correction, almost everywhere.  No filtration
measurability of either summand is asserted here. -/
theorem realizedNextRawInnovation_ae_eq_negAge_sub_unfinished
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    let P := independentQuenchedLaw ω start
    realizedNextRawInnovation i F ω start s =ᵐ[P]
      (fun z => realizedNegAgeDriftCorrection i F ω start s z) -
        realizedUnfinishedCorrection i F ω start s := by
  let P := independentQuenchedLaw ω start
  filter_upwards [ae_mem_iUnion_goodRealTimeStratum ω start s] with z hz
  obtain ⟨k, hk⟩ := mem_iUnion.mp hz
  change realizedNextRawInnovation i F ω start s z =
    realizedNegAgeDriftCorrection i F ω start s z -
      realizedUnfinishedCorrection i F ω start s z
  rw [realizedNextRawInnovation_eq_of_mem_goodStratum i F ω start hk,
    realizedNegAgeDriftCorrection_eq_of_mem_goodStratum i F ω start hk,
    realizedUnfinishedCorrection_eq_of_mem_goodStratum i F ω start hk,
    raw_eq_neg_unfinished_sub_ageCorrection]
  abel

/-- At deterministic time zero the entire corrected past path is the constant
zero path, so the coordinate-generated natural sigma-algebra is bottom. -/
theorem correctedNaturalFiltration_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    correctedNaturalFiltration i F ω start 0 = ⊥ := by
  have hpath : correctedPastPath i F ω start 0 =
      fun _z : QuenchedSpace => (fun _u : Set.Iic (0 : ℝ≥0) => (0 : ℂ)) := by
    funext z u
    change continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (u.1 : ℝ) = 0
    have hu : u.1 = 0 := le_antisymm u.2 zero_le
    rw [hu, NNReal.coe_zero, continuousCorrectedProcess_zero]
  change MeasurableSpace.comap (correctedPastPath i F ω start 0) inferInstance = ⊥
  rw [hpath, MeasurableSpace.comap_const]

/-- The unfinished correction at zero has conditional mean zero on the
natural past, by its unconditional mean zero and the trivial initial past. -/
theorem condExp_realizedUnfinishedCorrection_natural_zero_at_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    let P := independentQuenchedLaw ω start
    P[realizedUnfinishedCorrection i F ω start 0 |
      correctedNaturalFiltration i F ω start 0] =ᵐ[P] 0 := by
  let P := independentQuenchedLaw ω start
  have hzero : P[realizedUnfinishedCorrection i F ω start 0 |
      correctedNaturalFiltration i F ω start 0] = 0 := by
    rw [correctedNaturalFiltration_zero, condExp_bot,
      integral_realizedUnfinishedCorrection]
    rfl
  exact Filter.EventuallyEq.of_eq hzero

/-- For positive deterministic time, cancel the common age-correction term in
the natural-past conditional raw-innovation identity. -/
theorem condExp_realizedUnfinishedCorrection_natural_zero_of_pos
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    let P := independentQuenchedLaw ω start
    P[realizedUnfinishedCorrection i F ω start s |
      correctedNaturalFiltration i F ω start s] =ᵐ[P] 0 := by
  let P := independentQuenchedLaw ω start
  have hmN : correctedNaturalFiltration i F ω start s ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    (correctedNaturalFiltration i F ω start).le s
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmN) := isFiniteMeasure_trim hmN
  let _ : SigmaFinite (P.trim hmN) := inferInstance
  have hneg := integrable_realizedNegAgeDriftCorrection i F ω start hs
  have hres := integrable_realizedUnfinishedCorrection i F ω start s
  have hdecomp := realizedNextRawInnovation_ae_eq_negAge_sub_unfinished
    i F ω start s
  have hchange := condExp_congr_ae
    (m := correctedNaturalFiltration i F ω start s) hdecomp
  have hsub := condExp_sub hneg hres (correctedNaturalFiltration i F ω start s)
  have hlaw := condExp_realizedNextRawInnovation_natural i F ω start hs
  filter_upwards [hlaw, hchange, hsub] with z hlawz hchangez hsubz
  simp only [Pi.sub_apply] at hsubz ⊢
  change P[realizedUnfinishedCorrection i F ω start s |
    correctedNaturalFiltration i F ω start s] z = 0
  have hzero : P[realizedNegAgeDriftCorrection i F ω start s |
      correctedNaturalFiltration i F ω start s] z =
      P[realizedNegAgeDriftCorrection i F ω start s |
        correctedNaturalFiltration i F ω start s] z -
        P[realizedUnfinishedCorrection i F ω start s |
          correctedNaturalFiltration i F ω start s] z :=
    hlawz.symm.trans (hchangez.trans hsubz)
  exact sub_eq_self.mp hzero.symm

/-- The unfinished correction has zero conditional expectation on its own
continuous natural path past at every nonnegative deterministic time. -/
theorem condExp_realizedUnfinishedCorrection_natural_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    let P := independentQuenchedLaw ω start
    P[realizedUnfinishedCorrection i F ω start s |
      correctedNaturalFiltration i F ω start s] =ᵐ[P] 0 := by
  by_cases hs : s = 0
  · subst s
    exact condExp_realizedUnfinishedCorrection_natural_zero_at_zero i F ω start
  · exact condExp_realizedUnfinishedCorrection_natural_zero_of_pos
      i F ω start (pos_iff_ne_zero.mpr hs)

/-- The later unfinished residue remains centered after conditioning on an
earlier natural past.  At positive later time this is the two-natural-time
tower rule; at zero both times coincide. -/
theorem condExp_realizedUnfinishedCorrection_natural_of_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[realizedUnfinishedCorrection i F ω start t |
      correctedNaturalFiltration i F ω start s] =ᵐ[P] 0 := by
  let P := independentQuenchedLaw ω start
  by_cases ht : t = 0
  · have hs : s = 0 := le_antisymm (ht ▸ hst) zero_le
    subst s
    subst t
    exact condExp_realizedUnfinishedCorrection_natural_zero i F ω start 0
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    have hmT : correctedNaturalFiltration i F ω start t ≤
        (inferInstance : MeasurableSpace QuenchedSpace) :=
      (correctedNaturalFiltration i F ω start).le t
    let _ : IsProbabilityMeasure P := inferInstance
    let _ : IsFiniteMeasure (P.trim hmT) := isFiniteMeasure_trim hmT
    let _ : SigmaFinite (P.trim hmT) := inferInstance
    have hzero := condExp_realizedUnfinishedCorrection_natural_zero_of_pos
      i F ω start htpos
    have hinner : P[P[realizedUnfinishedCorrection i F ω start t |
        correctedNaturalFiltration i F ω start t] |
        correctedNaturalFiltration i F ω start s] =ᵐ[P] 0 := by
      simpa only [condExp_zero] using condExp_congr_ae
        (m := correctedNaturalFiltration i F ω start s) hzero
    have htower := condExp_condExp_of_le
      (f := realizedUnfinishedCorrection i F ω start t)
      (μ := P) (m₀ := inferInstance)
      (m₁ := correctedNaturalFiltration i F ω start s)
      (m₂ := correctedNaturalFiltration i F ω start t)
      ((correctedNaturalFiltration i F ω start).mono hst) hmT
    exact htower.symm.trans hinner

/-- **The actual two-natural-time increment has conditional mean zero.**  The
unfinished-residue difference in the decomposition cancels by the
proved natural zero-residue theorem and the tower rule. -/
theorem condExp_realizedContinuousCorrectedIncrement_natural_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[(fun z => continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) -
      (fun z => continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (s : ℝ)) |
      correctedNaturalFiltration i F ω start s] =ᵐ[P] 0 := by
  let P := independentQuenchedLaw ω start
  have hincr := condExp_realizedContinuousCorrectedIncrement_natural
    i F ω start hst
  have hRt := condExp_realizedUnfinishedCorrection_natural_of_le
    i F ω start hst
  have hRs := condExp_realizedUnfinishedCorrection_natural_zero
    i F ω start s
  filter_upwards [hincr, hRt, hRs] with z hincrz hRtz hRsz
  simp only [Pi.sub_apply] at hincrz ⊢
  simp only [Pi.zero_apply] at hRtz hRsz ⊢
  rw [hincrz, hRtz, hRsz]
  simp

/-- The literal realized continuous corrected process has the natural-path
martingale conditional-expectation identity at every ordered pair of times. -/
theorem condExp_realizedContinuousCorrectedProcess_natural
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[fun z => continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ) |
      correctedNaturalFiltration i F ω start s] =ᵐ[P]
    fun z => continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ) := by
  let P := independentQuenchedLaw ω start
  have hred := condExp_realizedContinuousCorrectedProcess_natural_residue
    i F ω start hst
  have hRt := condExp_realizedUnfinishedCorrection_natural_of_le
    i F ω start hst
  have hRs := condExp_realizedUnfinishedCorrection_natural_zero
    i F ω start s
  filter_upwards [hred, hRt, hRs] with z hredz hRtz hRsz
  rw [hredz, hRtz, hRsz]
  simp

/-- Packaged as Mathlib's `Martingale` predicate for the actual continuous
corrected trajectory and its coordinate-generated natural filtration. -/
theorem martingale_realizedContinuousCorrectedProcess_natural
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ))
      (correctedNaturalFiltration i F ω start)
      (independentQuenchedLaw ω start) := by
  refine ⟨stronglyAdapted_realized_continuousCorrectedProcess i F ω start, ?_⟩
  intro s t hst
  exact condExp_realizedContinuousCorrectedProcess_natural i F ω start hst

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
