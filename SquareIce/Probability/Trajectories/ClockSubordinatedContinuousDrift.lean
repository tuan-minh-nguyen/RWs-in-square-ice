import SquareIce.Probability.Trajectories.ArrivalMeasurability
import SquareIce.Probability.Trajectories.CadlagContinuousDrift

/-!
# Strong `J₁` measurability of clock-subordinated paths with continuous drift

The finite-arrival stratification for the realized clock is extended to an
arbitrary measurable holding sequence and a fixed continuous drift.  This
covers the continuous compensator between arrivals, including an arrival at
the right endpoint and the zero-horizon case.  It does not assume second
countability of the `J₁` path space.

The arrival construction is adapted from the current project's
`ScaledSquareIceArrivalMeasurability.lean`; the new mathematical input is the
general holding sequence and the genuine continuous-drift operation.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.CorrectedArrivalJumpDictionary

noncomputable section

set_option maxHeartbeats 1200000

private abbrev QuenchedSample := RateTwoClockSpace × (ℕ → Choice)

/-- Accelerate a nonexplosive clock by a positive scalar. -/
private def acceleratedClock (c : JumpClock) (T : ℝ) (hT : 0 < T) : JumpClock where
  jumpTime n := c.jumpTime n / T
  first_pos := div_pos c.first_pos hT
  strictMono := fun _ _ h => div_lt_div_of_pos_right (c.strictMono h) hT
  unbounded t := by
    obtain ⟨n, hn⟩ := c.unbounded (T * t)
    exact ⟨n, by rw [lt_div_iff₀ hT, mul_comm]; exact hn⟩

@[simp] private lemma acceleratedClock_jumpTime (c : JumpClock) (T : ℝ)
    (hT : 0 < T) (n : ℕ) :
    (acceleratedClock c T hT).jumpTime n = c.jumpTime n / T := rfl

private lemma acceleratedClock_count (c : JumpClock) (T : ℝ) (hT : 0 < T)
    (t : ℝ) :
    (acceleratedClock c T hT).count t = c.count (T * t) := by
  apply (Nat.find_eq_iff ((acceleratedClock c T hT).unbounded t)).2
  constructor
  · apply (lt_div_iff₀ hT).2
    nlinarith [c.lt_jumpTime_count (T * t)]
  · intro m hm
    have hle := c.jumpTime_le_of_lt_count (t := T * t) hm
    exact not_lt.mpr ((div_le_iff₀ hT).2 (by nlinarith [hle]))

/-- The literal clock of the scaled path, with its fallback retained. -/
private noncomputable def scaledArrivalClock (T : ℝ≥0) (hT : 0 < (T : ℝ))
    (z : QuenchedSample) : JumpClock :=
  acceleratedClock (realizedJumpClock z.1) (T : ℝ) hT

@[simp] private lemma scaledArrivalClock_jumpTime (T : ℝ≥0) (hT : 0 < (T : ℝ))
    (z : QuenchedSample) (n : ℕ) :
    (scaledArrivalClock T hT z).jumpTime n = (realizedJumpClock z.1).jumpTime n / (T : ℝ) :=
  rfl

private lemma scaledArrivalClock_count (T : ℝ≥0) (hT : 0 < (T : ℝ))
    (z : QuenchedSample) (t : ℝ) :
    (scaledArrivalClock T hT z).count t = (realizedJumpClock z.1).count ((T : ℝ) * t) :=
  acceleratedClock_count _ _ _ _

private lemma measurable_scaledArrivalClock_jumpTime (T : ℝ≥0)
    (hT : 0 < (T : ℝ)) (n : ℕ) :
    Measurable (fun z : QuenchedSample => (scaledArrivalClock T hT z).jumpTime n) := by
  exact ((measurable_realizedJumpTime n).comp measurable_fst).div_const (T : ℝ)

private lemma measurable_scaledArrivalClock_count (U T : ℝ≥0)
    (hT : 0 < (T : ℝ)) :
    Measurable (fun z : QuenchedSample => (scaledArrivalClock T hT z).count (U : ℝ)) := by
  have h : Measurable (fun z : QuenchedSample => ClockBridge.realizedCount z.1 (T * U)) :=
    (measurable_realizedCount (T * U)).comp measurable_fst
  rw [show (fun z : QuenchedSample => (scaledArrivalClock T hT z).count (U : ℝ)) =
      (fun z => ClockBridge.realizedCount z.1 (T * U)) by
    funext z
    rw [scaledArrivalClock_count]
    rfl]
  exact h

/-- The right endpoint of a bounded horizon. -/
private def rightEndpoint (U : ℝ≥0) : Horizon U :=
  ⟨(U : ℝ), U.2, le_rfl⟩

@[simp] private lemma rightEndpoint_coe (U : ℝ≥0) :
    (rightEndpoint U : ℝ) = (U : ℝ) := rfl

private lemma le_rightEndpoint {U : ℝ≥0} (t : Horizon U) : t ≤ rightEndpoint U :=
  t.2.2

private lemma timeChange_rightEndpoint {U : ℝ≥0} (e : TimeChange U) :
    e (rightEndpoint U) = rightEndpoint U := by
  apply le_antisymm (le_rightEndpoint _)
  obtain ⟨t, ht⟩ := e.surjective (rightEndpoint U)
  calc
    rightEndpoint U = e t := ht.symm
    _ ≤ e (rightEndpoint U) := e.monotone (le_rightEndpoint t)

/-- Replace only the value at the right endpoint. This operation also covers
an arrival exactly at the horizon, which cannot be an interior knot. -/
private def withRightValue {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (x : CadlagInterval U E) (w : E) : CadlagInterval U E where
  val t := if t = rightEndpoint U then w else x t
  property := by
    constructor
    · intro t
      by_cases ht : t = rightEndpoint U
      · subst t
        rw [ContinuousWithinAt]
        have hempty : Set.Ioi (rightEndpoint U) = (∅ : Set (Horizon U)) := by
          ext s
          simp only [Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
          exact not_lt_of_ge (le_rightEndpoint s)
        simp [hempty]
      · have hlt : t < rightEndpoint U := (le_rightEndpoint t).lt_of_ne ht
        refine (x.property.1 t).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with s hs
          exact if_neg hs.ne
        · exact if_neg ht
    · intro t
      obtain ⟨l, hl⟩ := x.property.2 t
      refine ⟨l, (tendsto_congr' ?_).2 hl⟩
      by_cases ht : t = rightEndpoint U
      · subst t
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact if_neg hs.ne
      · have hlt : t < rightEndpoint U := (le_rightEndpoint t).lt_of_ne ht
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with s hs
        exact if_neg hs.ne

@[simp] private lemma withRightValue_apply {U : ℝ≥0} {E : Type*}
    [TopologicalSpace E] (x : CadlagInterval U E) (w : E) (t : Horizon U) :
    withRightValue x w t = if t = rightEndpoint U then w else x t := rfl

private lemma distortion_withRightValue_le {U : ℝ≥0} {E : Type*}
    [PseudoEMetricSpace E] (x y : CadlagInterval U E) (w w' : E)
    (e : TimeChange U) :
    distortion (withRightValue x w) (withRightValue y w') e ≤
      max (distortion x y e) (boundedEDist w w') := by
  apply max_le
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · refine iSup_le fun t => ?_
    by_cases ht : t = rightEndpoint U
    · subst t
      simp only [withRightValue_apply, ↓reduceIte, timeChange_rightEndpoint]
      exact le_max_right _ _
    · have het : e t ≠ rightEndpoint U := by
        intro he
        apply ht
        apply e.injective
        rw [he, timeChange_rightEndpoint]
      simp only [withRightValue_apply, if_neg ht, if_neg het]
      exact (le_iSup (fun s => boundedEDist (x s) (y (e s))) t).trans
        ((le_max_right _ _).trans (le_max_left _ _))

/-- Right-endpoint replacement is jointly continuous in the genuine `J₁`
topology and in the supplied terminal value. -/
private theorem continuous_withRightValue {U : ℝ≥0} {E : Type*}
    [PseudoEMetricSpace E] :
    Continuous (fun q : CadlagInterval U E × E => withRightValue q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, w⟩
  rw [EMetric.continuousAt_iff']
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := exists_between hε
  have hx : ∀ᶠ q : CadlagInterval U E × E in 𝓝 (x, w), edist q.1 x < η :=
    EMetric.tendsto_nhds.mp continuous_fst.continuousAt η hη
  have hw : ∀ᶠ q : CadlagInterval U E × E in 𝓝 (x, w), edist q.2 w < η :=
    EMetric.tendsto_nhds.mp continuous_snd.continuousAt η hη
  filter_upwards [hx, hw] with q hq hqw
  obtain ⟨e, he⟩ : ∃ e : TimeChange U, distortion q.1 x e < η := by
    apply iInf_lt_iff.mp
    exact hq
  calc
    edist (withRightValue q.1 q.2) (withRightValue x w) =
        j1EDist (withRightValue q.1 q.2) (withRightValue x w) := rfl
    _ ≤ distortion (withRightValue q.1 q.2) (withRightValue x w) e := iInf_le _ _
    _ ≤ max (distortion q.1 x e) (boundedEDist q.2 w) :=
      distortion_withRightValue_le _ _ _ _ _
    _ < η := max_lt he ((min_le_right _ _).trans_lt hqw)
    _ < ε := hηε

/-- The data vector consisting of two endpoints and `K` scaled arrivals. -/
private def rawArrivalKnots (U T : ℝ≥0) (hT : 0 < (T : ℝ)) (K : ℕ)
    (z : QuenchedSample) : Fin (K + 2) → ℝ :=
  Fin.cases 0 (fun q : Fin (K + 1) => Fin.lastCases (U : ℝ)
    (fun k : Fin K => (scaledArrivalClock T hT z).jumpTime k.1) q)

@[simp] private lemma rawArrivalKnots_zero (U T : ℝ≥0) (hT : 0 < (T : ℝ))
    (K : ℕ) (z : QuenchedSample) : rawArrivalKnots U T hT K z 0 = 0 := rfl

@[simp] private lemma rawArrivalKnots_last (U T : ℝ≥0) (hT : 0 < (T : ℝ))
    (K : ℕ) (z : QuenchedSample) :
    rawArrivalKnots U T hT K z (Fin.last (K + 1)) = (U : ℝ) := by
  rw [← Fin.succ_last K]
  simp only [rawArrivalKnots, Fin.cases_succ, Fin.lastCases_last]

@[simp] private lemma rawArrivalKnots_internal (U T : ℝ≥0) (hT : 0 < (T : ℝ))
    (K : ℕ) (z : QuenchedSample) (k : Fin K) :
    rawArrivalKnots U T hT K z k.castSucc.succ =
      (scaledArrivalClock T hT z).jumpTime k.1 := by
  simp [rawArrivalKnots]

private lemma measurable_rawArrivalKnots (U T : ℝ≥0) (hT : 0 < (T : ℝ))
    (K : ℕ) (i : Fin (K + 2)) :
    Measurable (fun z : QuenchedSample => rawArrivalKnots U T hT K z i) := by
  refine Fin.cases measurable_const (fun q : Fin (K + 1) => ?_) i
  induction q using Fin.lastCases with
  | last =>
      simpa only [rawArrivalKnots, Fin.cases_succ, Fin.lastCases_last] using
        (measurable_const : Measurable (fun _ : QuenchedSample => (U : ℝ)))
  | cast k =>
      simpa only [rawArrivalKnots, Fin.cases_succ, Fin.lastCases_castSucc] using
        measurable_scaledArrivalClock_jumpTime T hT k.1

/-- The raw data are ordered exactly on the fibres used below. -/
private def ArrivalKnotsOK (U T : ℝ≥0) (hT : 0 < (T : ℝ)) (K : ℕ)
    (z : QuenchedSample) : Prop :=
  StrictMono (rawArrivalKnots U T hT K z)

private lemma measurableSet_arrivalKnotsOK (U T : ℝ≥0) (hT : 0 < (T : ℝ))
    (K : ℕ) : MeasurableSet {z : QuenchedSample | ArrivalKnotsOK U T hT K z} := by
  rw [show {z : QuenchedSample | ArrivalKnotsOK U T hT K z} =
      ⋂ i : Fin (K + 1), {z | rawArrivalKnots U T hT K z i.castSucc <
        rawArrivalKnots U T hT K z i.succ} by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, ArrivalKnotsOK]
    exact Fin.strictMono_iff_lt_succ]
  exact MeasurableSet.iInter fun i => measurableSet_lt
    (measurable_rawArrivalKnots U T hT K i.castSucc)
    (measurable_rawArrivalKnots U T hT K i.succ)


/-- A deterministic ordered reference knot vector on a positive horizon. -/
private noncomputable def regularKnots (U : ℝ≥0) (hU : 0 < (U : ℝ)) (K : ℕ) :
    OrderedJumpKnots U K := by
  let f : Fin (K + 2) → ℝ := fun i => (i : ℝ) / (K + 1) * (U : ℝ)
  have hf0 : f 0 = 0 := by simp [f]
  have hfLast : f (Fin.last (K + 1)) = (U : ℝ) := by
    simp only [f, Fin.val_last, Nat.cast_add, Nat.cast_one]
    field_simp
  have hmono : StrictMono f := by
    intro i j hij
    have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right hij' (by positivity)) hU
  exact ⟨f, hmono, hf0, hfLast⟩

/-- Replace invalid raw data off the intended fibres by the deterministic
reference vector.  This makes the selector total and measurable. -/
private noncomputable def selectedArrivalKnots (U T : ℝ≥0)
    (hU : 0 < (U : ℝ)) (hT : 0 < (T : ℝ)) (K : ℕ) (z : QuenchedSample) :
    OrderedJumpKnots U K := by
  classical
  exact ⟨if ArrivalKnotsOK U T hT K z then rawArrivalKnots U T hT K z else
      (regularKnots U hU K).1, by
    split_ifs with h
    · exact ⟨h, rawArrivalKnots_zero U T hT K z, rawArrivalKnots_last U T hT K z⟩
    · exact (regularKnots U hU K).2⟩

@[simp] private lemma selectedArrivalKnots_of_ok (U T : ℝ≥0)
    (hU : 0 < (U : ℝ)) (hT : 0 < (T : ℝ)) (K : ℕ) (z : QuenchedSample)
    (hz : ArrivalKnotsOK U T hT K z) (i : Fin (K + 2)) :
    (selectedArrivalKnots U T hU hT K z).1 i = rawArrivalKnots U T hT K z i := by
  simp [selectedArrivalKnots, hz]

private lemma measurable_selectedArrivalKnots (U T : ℝ≥0)
    (hU : 0 < (U : ℝ)) (hT : 0 < (T : ℝ)) (K : ℕ) :
    Measurable (selectedArrivalKnots U T hU hT K) := by
  apply Measurable.subtype_mk
  exact Measurable.ite (measurableSet_arrivalKnotsOK U T hT K)
    (measurable_pi_lambda _ (measurable_rawArrivalKnots U T hT K)) measurable_const

private lemma arrivalKnotsOK_of_pos_lt (U T : ℝ≥0)
    (hU : 0 < (U : ℝ)) (hT : 0 < (T : ℝ)) (K : ℕ) (z : QuenchedSample)
    (hpos : ∀ k : Fin K, 0 < (scaledArrivalClock T hT z).jumpTime k.1)
    (hlast : ∀ k : Fin K, (scaledArrivalClock T hT z).jumpTime k.1 < (U : ℝ)) :
    ArrivalKnotsOK U T hT K z := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  refine Fin.lastCases ?_ (fun q : Fin K => ?_) i
  · rw [Fin.succ_last, rawArrivalKnots_last]
    cases K with
    | zero => simpa [rawArrivalKnots] using hU
    | succ n =>
        have heq : (Fin.last (n + 1)).castSucc = (Fin.last n).castSucc.succ := by
          apply Fin.ext
          rfl
        rw [heq, rawArrivalKnots_internal]
        exact hlast (Fin.last n)
  · cases K with
    | zero => exact Fin.elim0 q
    | succ n =>
        refine Fin.cases ?_ (fun j : Fin n => ?_) q
        · change rawArrivalKnots U T hT (n + 1) z 0 <
            rawArrivalKnots U T hT (n + 1) z (0 : Fin (n + 1)).castSucc.succ
          rw [rawArrivalKnots_zero, rawArrivalKnots_internal]
          exact hpos 0
        · change rawArrivalKnots U T hT (n + 1) z j.succ.castSucc.castSucc <
            rawArrivalKnots U T hT (n + 1) z j.succ.castSucc.succ
          have hleft : j.succ.castSucc.castSucc = j.castSucc.castSucc.succ := by
            apply Fin.ext
            rfl
          rw [hleft, rawArrivalKnots_internal, rawArrivalKnots_internal]
          exact (scaledArrivalClock T hT z).strictMono (Nat.lt_succ_self j.1)

private lemma jumpTime_pos {c : JumpClock} (n : ℕ) : 0 < c.jumpTime n := by
  calc
    0 < c.jumpTime 0 := c.first_pos
    _ ≤ c.jumpTime n := c.strictMono.monotone (Nat.zero_le n)


/-- The bounded path subordinated to the actual accelerated realized clock,
with arbitrary holding values. -/
noncomputable def scaledSubordinatedPath {E : Type*} [TopologicalSpace E]
    (U T : ℝ≥0) (hT : 0 < (T : ℝ))
    (V : (RateTwoClockSpace × (ℕ → Choice)) → ℕ → E)
    (z : RateTwoClockSpace × (ℕ → Choice)) : CadlagInterval U E :=
  restrictRealPath U (fun t => V z ((scaledArrivalClock T hT z).count t))
    ((scaledArrivalClock T hT z).isCadlagPath_subordinate (V z))

/-- Pointwise formula using the unaccelerated realized clock. -/
@[simp] theorem scaledSubordinatedPath_apply_realizedCount
    {E : Type*} [TopologicalSpace E] (U T : ℝ≥0) (hT : 0 < (T : ℝ))
    (V : (RateTwoClockSpace × (ℕ → Choice)) → ℕ → E)
    (z : RateTwoClockSpace × (ℕ → Choice)) (t : Horizon U) :
    scaledSubordinatedPath U T hT V z t =
      V z ((realizedJumpClock z.1).count ((T : ℝ) * t.1)) := by
  change V z ((scaledArrivalClock T hT z).count t.1) = _
  rw [scaledArrivalClock_count]

/-- Add a fixed continuous drift to a clock-subordinated path. -/
noncomputable def scaledSubordinatedPathWithDrift {E : Type*} [NormedAddCommGroup E]
    (U T : ℝ≥0) (hT : 0 < (T : ℝ))
    (V : (RateTwoClockSpace × (ℕ → Choice)) → ℕ → E)
    (g : Horizon U → E) (hg : Continuous g)
    (z : RateTwoClockSpace × (ℕ → Choice)) : CadlagInterval U E :=
  CadlagInterval.addContinuous (scaledSubordinatedPath U T hT V z) g hg

@[simp] private lemma scaledSubordinatedPath_apply_scaledArrivalClock
    {E : Type*} [TopologicalSpace E] (U T : ℝ≥0) (hT : 0 < (T : ℝ))
    (V : (RateTwoClockSpace × (ℕ → Choice)) → ℕ → E)
    (z : RateTwoClockSpace × (ℕ → Choice)) (t : Horizon U) :
    scaledSubordinatedPath U T hT V z t =
      V z ((scaledArrivalClock T hT z).count t.1) := rfl

/-- Pointwise formula for the path with its continuous drift retained. -/
@[simp] theorem scaledSubordinatedPathWithDrift_apply
    {E : Type*} [NormedAddCommGroup E] (U T : ℝ≥0) (hT : 0 < (T : ℝ))
    (V : (RateTwoClockSpace × (ℕ → Choice)) → ℕ → E)
    (g : Horizon U → E) (hg : Continuous g)
    (z : RateTwoClockSpace × (ℕ → Choice)) (t : Horizon U) :
    scaledSubordinatedPathWithDrift U T hT V g hg z t =
      V z ((realizedJumpClock z.1).count ((T : ℝ) * t.1)) + g t := by
  rw [scaledSubordinatedPathWithDrift, CadlagInterval.addContinuous_apply,
    scaledSubordinatedPath_apply_realizedCount]

/-- The finite step path on a specified count/terminal stratum. -/
private noncomputable def finiteArrivalStep {E : Type*} [TopologicalSpace E]
    (U T : ℝ≥0) (hU : 0 < (U : ℝ)) (hT : 0 < (T : ℝ))
    (V : QuenchedSample → ℕ → E) (K : ℕ) (terminal : Bool)
    (z : QuenchedSample) : CadlagInterval U E :=
  match K, terminal with
  | K, false => finiteJumpPath (selectedArrivalKnots U T hU hT K z)
      (fun k => V z k.1)
  | 0, true => finiteJumpPath (selectedArrivalKnots U T hU hT 0 z)
      (fun k => V z k.1)
  | M + 1, true => withRightValue
      (finiteJumpPath (selectedArrivalKnots U T hU hT M z)
        (fun k => V z k.1)) (V z (M + 1))

/-- The corresponding finite step path with the continuous drift retained. -/
private noncomputable def finiteArrivalPath {E : Type*} [NormedAddCommGroup E]
    (U T : ℝ≥0) (hU : 0 < (U : ℝ)) (hT : 0 < (T : ℝ))
    (V : QuenchedSample → ℕ → E) (g : Horizon U → E) (hg : Continuous g)
    (K : ℕ) (terminal : Bool) (z : QuenchedSample) : CadlagInterval U E :=
  CadlagInterval.addContinuous (finiteArrivalStep U T hU hT V K terminal z) g hg

private lemma stronglyMeasurable_finiteArrivalStep {E : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    (U T : ℝ≥0) (hU : 0 < (U : ℝ)) (hT : 0 < (T : ℝ))
    (V : QuenchedSample → ℕ → E) (hV : ∀ n, Measurable (fun z => V z n))
    (K : ℕ) (terminal : Bool) :
    StronglyMeasurable (finiteArrivalStep U T hU hT V K terminal) := by
  cases terminal
  · exact stronglyMeasurable_finiteJumpPath
      (measurable_selectedArrivalKnots U T hU hT K)
      (measurable_pi_lambda _ fun k => hV k.1)
  · cases K with
    | zero =>
        exact stronglyMeasurable_finiteJumpPath
          (measurable_selectedArrivalKnots U T hU hT 0)
          (measurable_pi_lambda _ fun k => hV k.1)
    | succ M =>
        have hb : StronglyMeasurable (fun z : QuenchedSample =>
            finiteJumpPath (selectedArrivalKnots U T hU hT M z)
              (fun k => V z k.1)) :=
          stronglyMeasurable_finiteJumpPath
            (measurable_selectedArrivalKnots U T hU hT M)
            (measurable_pi_lambda _ fun k => hV k.1)
        exact continuous_withRightValue.comp_stronglyMeasurable
          (hb.prodMk (hV (M + 1)).stronglyMeasurable)

private lemma stronglyMeasurable_finiteArrivalPath {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    (U T : ℝ≥0) (hU : 0 < (U : ℝ)) (hT : 0 < (T : ℝ))
    (V : QuenchedSample → ℕ → E) (hV : ∀ n, Measurable (fun z => V z n))
    (g : Horizon U → E) (hg : Continuous g) (K : ℕ) (terminal : Bool) :
    StronglyMeasurable (finiteArrivalPath U T hU hT V g hg K terminal) :=
  stronglyMeasurable_addContinuous (stronglyMeasurable_finiteArrivalStep U T hU hT V hV K terminal) g hg

private lemma jumpCount_eq_of_threshold_iff {c d : JumpClock} {t u : ℝ} {K : ℕ}
    (hc : c.count t ≤ K) (hd : d.count u ≤ K)
    (h : ∀ n < K, (t < c.jumpTime n ↔ u < d.jumpTime n)) :
    c.count t = d.count u := by
  rcases lt_trichotomy (c.count t) (d.count u) with hlt | heq | hgt
  · have hn : c.count t < K := hlt.trans_le hd
    have hleft : t < c.jumpTime (c.count t) := c.lt_jumpTime_count t
    have hright : u < d.jumpTime (c.count t) := (h _ hn).1 hleft
    exact False.elim ((not_lt_of_ge (d.jumpTime_le_of_lt_count hlt)) hright)
  · exact heq
  · have hn : d.count u < K := hgt.trans_le hc
    have hright : u < d.jumpTime (d.count u) := d.lt_jumpTime_count u
    have hleft : t < c.jumpTime (d.count u) := (h _ hn).2 hright
    exact False.elim ((not_lt_of_ge (c.jumpTime_le_of_lt_count hgt)) hleft)


/-- On a no-terminal-arrival fibre, the selected finite step path is literally
the clock-subordinated path. -/
private lemma scaledSubordinatedPath_eq_finiteArrivalStep_of_nonterminal
    {E : Type*} [TopologicalSpace E] (U T : ℝ≥0)
    (hU : 0 < (U : ℝ)) (hT : 0 < (T : ℝ)) (V : QuenchedSample → ℕ → E)
    (z : QuenchedSample) (K : ℕ)
    (hcount : (scaledArrivalClock T hT z).count (U : ℝ) = K)
    (hterm : ¬ ∃ n, (scaledArrivalClock T hT z).jumpTime n = (U : ℝ)) :
    scaledSubordinatedPath U T hT V z =
      finiteArrivalStep U T hU hT V K false z := by
  let c := scaledArrivalClock T hT z
  have hpos (k : Fin K) : 0 < c.jumpTime k.1 := jumpTime_pos k.1
  have hlast (k : Fin K) : c.jumpTime k.1 < (U : ℝ) := by
    have hk : k.1 < c.count (U : ℝ) := by rw [hcount]; exact k.2
    have hle := c.jumpTime_le_of_lt_count hk
    exact lt_of_le_of_ne hle (fun heq => hterm ⟨k.1, heq⟩)
  have hOK : ArrivalKnotsOK U T hT K z :=
    arrivalKnotsOK_of_pos_lt U T hU hT K z hpos hlast
  let s := selectedArrivalKnots U T hU hT K z
  have hknots (k : Fin K) : c.jumpTime k.1 = s.1 k.castSucc.succ := by
    rw [selectedArrivalKnots_of_ok U T hU hT K z hOK, rawArrivalKnots_internal]
  have hnext : (U : ℝ) < c.jumpTime K := by
    rw [← hcount]
    exact c.lt_jumpTime_count (U : ℝ)
  have hbase := finiteJumpPath_eq_restrictRealPath c (V z) s hknots hnext
  change scaledSubordinatedPath U T hT V z = finiteJumpPath s (fun k => V z k.1)
  rw [hbase]
  apply Subtype.ext
  funext t
  exact scaledSubordinatedPath_apply_scaledArrivalClock U T hT V z t

/-- A clock retaining the first `M` arrivals and placing all later arrivals
strictly beyond `U`. -/
private noncomputable def trimmedClock (c : JumpClock) (U : ℝ) (hU : 0 < U)
    (M : ℕ) (hlast : ∀ n < M, c.jumpTime n < U) : JumpClock where
  jumpTime n := if hn : n < M then c.jumpTime n else U + ((n - M : ℕ) : ℝ) + 1
  first_pos := by
    by_cases hM : 0 < M
    · simp only [hM, ↓reduceDIte]
      exact c.first_pos
    · have hn : ¬0 < M := hM
      simp only [hn, ↓reduceDIte]
      linarith
  strictMono := by
    intro m n hmn
    by_cases hn : n < M
    · have hm : m < M := hmn.trans hn
      simp only [hm, hn, ↓reduceDIte]
      exact c.strictMono hmn
    · by_cases hm : m < M
      · simp only [hm, hn, ↓reduceDIte]
        have h := hlast m hm
        have hnonneg : 0 ≤ ((n - M : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      · simp only [hm, hn, ↓reduceDIte]
        have hsub : m - M < n - M := by omega
        have hcast : ((m - M : ℕ) : ℝ) < ((n - M : ℕ) : ℝ) := by exact_mod_cast hsub
        linarith
  unbounded t := by
    obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (t - U - 1)
    refine ⟨M + n, ?_⟩
    have hnot : ¬ M + n < M := by omega
    simp only [hnot, ↓reduceDIte]
    have hcast : ((M + n - M : ℕ) : ℝ) = (n : ℝ) := by
      congr 1
      omega
    rw [hcast]
    linarith

private lemma trimmedClock_jumpTime_of_lt (c : JumpClock) (U : ℝ) (hU : 0 < U)
    (M : ℕ) (hlast : ∀ n < M, c.jumpTime n < U) {n : ℕ} (hn : n < M) :
    (trimmedClock c U hU M hlast).jumpTime n = c.jumpTime n := by
  simp [trimmedClock, hn]

private lemma trimmedClock_jumpTime_boundary (c : JumpClock) (U : ℝ) (hU : 0 < U)
    (M : ℕ) (hlast : ∀ n < M, c.jumpTime n < U) :
    (trimmedClock c U hU M hlast).jumpTime M = U + 1 := by
  simp [trimmedClock]


/-- The terminal-arrival identity for arbitrary holding values. -/
private lemma scaledSubordinatedPath_eq_finiteArrivalStep_of_terminal
    {E : Type*} [TopologicalSpace E] (U T : ℝ≥0)
    (hU : 0 < (U : ℝ)) (hT : 0 < (T : ℝ)) (V : QuenchedSample → ℕ → E)
    (z : QuenchedSample) (M : ℕ)
    (hcount : (scaledArrivalClock T hT z).count (U : ℝ) = M + 1)
    (hterm : ∃ n, (scaledArrivalClock T hT z).jumpTime n = (U : ℝ)) :
    scaledSubordinatedPath U T hT V z =
      finiteArrivalStep U T hU hT V (M + 1) true z := by
  let c := scaledArrivalClock T hT z
  obtain ⟨n, hn⟩ := hterm
  have hnlt : n < M + 1 := by
    rw [← hcount]
    exact c.lt_count_of_jumpTime_le hn.le
  have hMle : M ≤ n := by
    by_contra! hlt
    have hn1 : n + 1 < c.count (U : ℝ) := by rw [hcount]; omega
    have hle := c.jumpTime_le_of_lt_count hn1
    have hgt := c.strictMono (Nat.lt_succ_self n)
    rw [hn] at hgt
    exact (not_lt_of_ge hle) hgt
  have hnM : n = M := by omega
  subst n
  have hlast (k : Fin M) : c.jumpTime k.1 < (U : ℝ) := by
    have h := c.strictMono k.2
    exact h.trans_eq hn
  have hpos (k : Fin M) : 0 < c.jumpTime k.1 := jumpTime_pos k.1
  have hOK : ArrivalKnotsOK U T hT M z :=
    arrivalKnotsOK_of_pos_lt U T hU hT M z hpos hlast
  have hlastNat : ∀ k < M, c.jumpTime k < (U : ℝ) := by
    intro k hk
    exact hlast ⟨k, hk⟩
  let d := trimmedClock c (U : ℝ) hU M hlastNat
  let s := selectedArrivalKnots U T hU hT M z
  have hknots (k : Fin M) : d.jumpTime k.1 = s.1 k.castSucc.succ := by
    rw [trimmedClock_jumpTime_of_lt c (U : ℝ) hU M hlastNat k.2,
      selectedArrivalKnots_of_ok U T hU hT M z hOK, rawArrivalKnots_internal]
  have hnext : (U : ℝ) < d.jumpTime M := by
    rw [trimmedClock_jumpTime_boundary]
    linarith
  have hbase := finiteJumpPath_eq_restrictRealPath d (V z) s hknots hnext
  change scaledSubordinatedPath U T hT V z = withRightValue (finiteJumpPath s
    (fun k => V z k.1)) (V z (M + 1))
  apply Subtype.ext
  funext t
  by_cases ht : t = rightEndpoint U
  · subst t
    simp only [withRightValue_apply, ↓reduceIte]
    rw [scaledSubordinatedPath_apply_scaledArrivalClock U T hT V z (rightEndpoint U)]
    exact congrArg (V z) hcount
  · have htU : t.1 < (U : ℝ) := by
      have ht' : t < rightEndpoint U := (le_rightEndpoint t).lt_of_ne ht
      exact ht'
    simp only [withRightValue_apply, if_neg ht]
    rw [scaledSubordinatedPath_apply_scaledArrivalClock]
    have hc : c.count t.1 ≤ M := by
      apply c.count_le_of_lt
      exact htU.trans_eq hn.symm
    have hd : d.count t.1 ≤ M := by
      apply d.count_le_of_lt
      rw [trimmedClock_jumpTime_boundary]
      linarith
    have hcounts : d.count t.1 = c.count t.1 := by
      apply jumpCount_eq_of_threshold_iff hd hc
      intro k hk
      rw [trimmedClock_jumpTime_of_lt c (U : ℝ) hU M hlastNat hk]
    have hb : finiteJumpPath s (fun k => V z k.1) t = V z (d.count t.1) := by
      rw [hbase]
      rfl
    exact (congrArg (V z) hcounts.symm).trans hb.symm

/-- Whether the scaled clock has an arrival exactly at the horizon. -/
private def HasTerminalArrival (U T : ℝ≥0) (hT : 0 < (T : ℝ))
    (z : QuenchedSample) : Prop :=
  ∃ n, (scaledArrivalClock T hT z).jumpTime n = (U : ℝ)

private lemma measurableSet_hasTerminalArrival (U T : ℝ≥0) (hT : 0 < (T : ℝ)) :
    MeasurableSet {z : QuenchedSample | HasTerminalArrival U T hT z} := by
  have heq : {z : QuenchedSample | HasTerminalArrival U T hT z} =
      ⋃ n : ℕ, {z | (scaledArrivalClock T hT z).jumpTime n = (U : ℝ)} := by
    ext z
    simp [HasTerminalArrival]
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_eq_fun (measurable_scaledArrivalClock_jumpTime T hT n) measurable_const

/-- A finite-arrival/terminal-status cell. -/
private def arrivalCell (U T : ℝ≥0) (hT : 0 < (T : ℝ))
    (i : ℕ × Bool) : Set QuenchedSample :=
  {z | (scaledArrivalClock T hT z).count (U : ℝ) = i.1 ∧
    if i.2 then HasTerminalArrival U T hT z else ¬HasTerminalArrival U T hT z}

private lemma measurableSet_arrivalCell (U T : ℝ≥0) (hT : 0 < (T : ℝ))
    (i : ℕ × Bool) : MeasurableSet (arrivalCell U T hT i) := by
  have hK : MeasurableSet {z : QuenchedSample |
      (scaledArrivalClock T hT z).count (U : ℝ) = i.1} :=
    measurable_scaledArrivalClock_count U T hT (measurableSet_singleton i.1)
  have hP := measurableSet_hasTerminalArrival U T hT
  rcases i with ⟨K, b⟩
  cases b
  · exact hK.inter hP.compl
  · exact hK.inter hP

private lemma pairwise_disjoint_arrivalCell (U T : ℝ≥0) (hT : 0 < (T : ℝ)) :
    Pairwise (Disjoint on arrivalCell U T hT) := by
  rintro ⟨K, b⟩ ⟨L, c⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hzK hzL
  apply hne
  have hK := hzK.1
  have hL := hzL.1
  change (scaledArrivalClock T hT z).count (U : ℝ) = K at hK
  change (scaledArrivalClock T hT z).count (U : ℝ) = L at hL
  have hKL : K = L := hK.symm.trans hL
  subst L
  cases b <;> cases c <;> simp_all [arrivalCell]

private lemma not_hasTerminalArrival_of_count_zero (U T : ℝ≥0) (hT : 0 < (T : ℝ))
    (z : QuenchedSample) (hcount : (scaledArrivalClock T hT z).count (U : ℝ) = 0) :
    ¬HasTerminalArrival U T hT z := by
  rintro ⟨n, hn⟩
  have hnlt := (scaledArrivalClock T hT z).lt_count_of_jumpTime_le hn.le
  rw [hcount] at hnlt
  exact Nat.not_lt_zero n hnlt


/-- Positive-horizon strong `J₁` measurability of a clock-subordinated path
with its fixed continuous drift retained on every interval. -/
theorem stronglyMeasurable_scaledSubordinatedPathWithDrift_of_pos
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [SecondCountableTopology E] [BorelSpace E]
    (U T : ℝ≥0) (hU : 0 < (U : ℝ)) (hT : 0 < (T : ℝ))
    (V : (RateTwoClockSpace × (ℕ → Choice)) → ℕ → E)
    (hV : ∀ n, Measurable (fun z => V z n))
    (g : Horizon U → E) (hg : Continuous g) :
    StronglyMeasurable (scaledSubordinatedPathWithDrift U T hT V g hg) := by
  let cells : ℕ × Bool → Set QuenchedSample := arrivalCell U T hT
  let ι := {i : ℕ × Bool // (cells i).Nonempty}
  let sets : ι → Set QuenchedSample := fun i => cells i.1
  have hdis : Pairwise (Disjoint on sets) := by
    intro i j hij
    apply pairwise_disjoint_arrivalCell U T hT
    intro heq
    exact hij (Subtype.ext heq)
  have hpart : IndexedPartition sets := IndexedPartition.mk' sets hdis
    (fun i => i.2) (fun z => by
      by_cases hz : HasTerminalArrival U T hT z
      · let i : ℕ × Bool := ((scaledArrivalClock T hT z).count (U : ℝ), true)
        have hzi : z ∈ cells i := ⟨rfl, hz⟩
        exact ⟨⟨i, ⟨z, hzi⟩⟩, hzi⟩
      · let i : ℕ × Bool := ((scaledArrivalClock T hT z).count (U : ℝ), false)
        have hzi : z ∈ cells i := ⟨rfl, hz⟩
        exact ⟨⟨i, ⟨z, hzi⟩⟩, hzi⟩)
  let branches : ι → QuenchedSample → CadlagInterval U E :=
    fun i => finiteArrivalPath U T hU hT V g hg i.1.1 i.1.2
  have hsm : StronglyMeasurable (hpart.piecewise branches) :=
    hpart.stronglyMeasurable_piecewise
      (fun i => measurableSet_arrivalCell U T hT i.1)
      (fun i => stronglyMeasurable_finiteArrivalPath U T hU hT V hV g hg i.1.1 i.1.2)
  have heq : scaledSubordinatedPathWithDrift U T hT V g hg = hpart.piecewise branches := by
    funext z
    let i := hpart.index z
    have hz : z ∈ sets i := hpart.mem_index z
    change scaledSubordinatedPathWithDrift U T hT V g hg z = branches i z
    rcases i with ⟨⟨K, b⟩, hnonempty⟩
    change z ∈ arrivalCell U T hT (K, b) at hz
    change CadlagInterval.addContinuous (scaledSubordinatedPath U T hT V z) g hg =
      CadlagInterval.addContinuous (finiteArrivalStep U T hU hT V K b z) g hg
    apply congrArg (fun x : CadlagInterval U E => CadlagInterval.addContinuous x g hg)
    cases b
    · exact scaledSubordinatedPath_eq_finiteArrivalStep_of_nonterminal
        U T hU hT V z K hz.1 hz.2
    · cases K with
      | zero => exact False.elim (not_hasTerminalArrival_of_count_zero U T hT z hz.1 hz.2)
      | succ M =>
          exact scaledSubordinatedPath_eq_finiteArrivalStep_of_terminal
            U T hU hT V z M hz.1 hz.2
  rw [heq]
  exact hsm

/-- On the zero horizon, a clock-subordinated path with drift is the
continuous sole-value embedding of its measurable initial value. -/
theorem stronglyMeasurable_scaledSubordinatedPathWithDrift_horizon_zero
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [SecondCountableTopology E] [BorelSpace E]
    (T : ℝ≥0) (hT : 0 < (T : ℝ))
    (V : (RateTwoClockSpace × (ℕ → Choice)) → ℕ → E)
    (hV : ∀ n, Measurable (fun z => V z n))
    (g : Horizon 0 → E) (hg : Continuous g) :
    StronglyMeasurable (scaledSubordinatedPathWithDrift 0 T hT V g hg) := by
  let t0 : Horizon 0 := ⟨0, le_rfl, le_rfl⟩
  have heq : scaledSubordinatedPathWithDrift 0 T hT V g hg = fun z =>
      CadlagInterval.constZeroHorizon (V z 0 + g t0) := by
    funext z
    apply Subtype.ext
    funext t
    have ht : t = t0 := Subtype.ext (le_antisymm t.2.2 t.2.1)
    subst t
    have hc : (scaledArrivalClock T hT z).count 0 = 0 :=
      ((scaledArrivalClock T hT z).count_eq_zero_iff 0).2
        (scaledArrivalClock T hT z).first_pos
    change V z ((scaledArrivalClock T hT z).count 0) + g t0 = V z 0 + g t0
    rw [hc]
  rw [heq]
  exact uniformContinuous_constZeroHorizon.continuous.comp_stronglyMeasurable
    ((hV 0).stronglyMeasurable.add stronglyMeasurable_const)

/-- Strong `J₁` measurability on every bounded horizon, with measurable
holding values and a continuous drift between all arrivals. -/
theorem stronglyMeasurable_scaledSubordinatedPathWithDrift
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [SecondCountableTopology E] [BorelSpace E]
    (U T : ℝ≥0) (hT : 0 < (T : ℝ))
    (V : (RateTwoClockSpace × (ℕ → Choice)) → ℕ → E)
    (hV : ∀ n, Measurable (fun z => V z n))
    (g : Horizon U → E) (hg : Continuous g) :
    StronglyMeasurable (scaledSubordinatedPathWithDrift U T hT V g hg) := by
  by_cases hU : U = 0
  · subst U
    exact stronglyMeasurable_scaledSubordinatedPathWithDrift_horizon_zero T hT V hV g hg
  · exact stronglyMeasurable_scaledSubordinatedPathWithDrift_of_pos U T
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hU)) hT V hV g hg

end
end SquareIce.FullPlaneWalk.QuenchedJ1
