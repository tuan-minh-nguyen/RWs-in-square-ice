/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalJointPrefixVisibility

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalJointCorrectorCollision

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.TorusLimit
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalJointPrefixVisibility
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLossClient

/-- The bit-coded native arrow field on the three-torus. -/
def collisionArrows (x : Vertex 3) (i : Fin 2) : Arrow :=
  if Nat.testBit 23001 ((x.1.val * 3 + x.2.val) * 2 + i.val) then .forward else .backward

/-- Integer ice rule, phrased so that finite kernel computation is available. -/
def collisionIceAtInt (ω : Vertex 3 → Fin 2 → Arrow) (x : Vertex 3) : Prop :=
  (∑ i, ((arrowIntValue (ω x i) : ℤ) - arrowIntValue (ω (x - step 3 i) i))) = 0

lemma collisionIceAtInt_iff (ω : Vertex 3 → Fin 2 → Arrow) (x : Vertex 3) :
    collisionIceAtInt ω x ↔ IceAt (Configuration.mk ω) x := by
  constructor
  · intro h
    unfold IceAt
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    simpa only [Int.cast_sum, Int.cast_sub, coe_arrowIntValue, Int.cast_zero] using h'
  · intro h
    unfold IceAt at h
    simp only [← coe_arrowIntValue] at h
    exact_mod_cast h

local instance decidableCollisionIceAtInt : DecidablePred (collisionIceAtInt collisionArrows) := by
  intro x
  unfold collisionIceAtInt
  infer_instance

lemma collisionArrows_ice (x : Vertex 3) : collisionIceAtInt collisionArrows x := by
  revert x
  decide

/-- An explicit nonuniform, three-periodic square-ice configuration. -/
def collisionTorusEnvironment : IceEnvironment 3 where
  val := ⟨collisionArrows⟩
  property x := (collisionIceAtInt_iff collisionArrows x).mp (collisionArrows_ice x)

/-- Its full-plane periodic lift, used by the literal quenched walk. -/
def collisionEnvironment : Environment := periodicLift collisionTorusEnvironment

/-- A bounded three-arrow observable.  Its values along the east/south
successor environments produce a genuine nonzero corrector. -/
def collisionObservable : BoundedObservable where
  toFun η := (-(3 / 2 : ℂ)) * (arrow 0 η 0 : ℂ) +
    (-(1 / 2 : ℂ)) * (arrow 1 η 0 : ℂ) - (arrow 0 η (0, 1) : ℂ)
  measurable :=
    (((measurable_arrowComplex 0 0).const_mul (-(3 / 2 : ℂ))).add
      ((measurable_arrowComplex 1 0).const_mul (-(1 / 2 : ℂ)))).sub
        (measurable_arrowComplex 0 (0, 1))
  bound := 3
  norm_le η := by
    calc
      ‖(-(3 / 2 : ℂ)) * (arrow 0 η 0 : ℂ) +
          (-(1 / 2 : ℂ)) * (arrow 1 η 0 : ℂ) - (arrow 0 η (0, 1) : ℂ)‖
          ≤ ‖(-(3 / 2 : ℂ)) * (arrow 0 η 0 : ℂ)‖ +
            ‖(-(1 / 2 : ℂ)) * (arrow 1 η 0 : ℂ)‖ + ‖(arrow 0 η (0, 1) : ℂ)‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = 3 := by simp only [norm_mul, norm_arrowComplex]; norm_num

lemma collision_observable_zero :
    collisionObservable.toFun collisionEnvironment = 0 := by
  have h0 : arrow 0 collisionEnvironment 0 = 1 := by decide
  have h1 : arrow 1 collisionEnvironment 0 = -1 := by decide
  have h2 : arrow 0 collisionEnvironment (0, 1) = -1 := by decide
  simp only [collisionObservable]
  rw [h0, h1, h2]
  norm_num

lemma collision_observable_east :
    collisionObservable.toFun (translate (InfiniteVolume.step 0) collisionEnvironment) = -3 := by
  have h0 : arrow 0 collisionEnvironment (1, 0) = 1 := by decide
  have h1 : arrow 1 collisionEnvironment (1, 0) = 1 := by decide
  have h2 : arrow 0 collisionEnvironment (1, 1) = 1 := by decide
  simp only [collisionObservable, arrow_translate]
  norm_num [h0, h1, h2]

lemma collision_observable_south :
    collisionObservable.toFun (translate (-InfiniteVolume.step 1) collisionEnvironment) = -2 := by
  have h0 : arrow 0 collisionEnvironment (0, -1) = 1 := by decide
  have h1 : arrow 1 collisionEnvironment (0, -1) = -1 := by decide
  have h2 : arrow 0 collisionEnvironment 0 = 1 := by decide
  have h2u : collisionEnvironment.omega1 (0, 0) = 1 := by decide
  simp only [collisionObservable, arrow_translate]
  norm_num [h0, h1, h2, h2u]


lemma collision_observable_eastEast :
    collisionObservable.toFun (translate (2, 0) collisionEnvironment) = -2 := by
  have h0 : arrow 0 collisionEnvironment (2, 0) = 1 := by decide
  have h1 : arrow 1 collisionEnvironment (2, 0) = -1 := by decide
  have h2 : arrow 0 collisionEnvironment (2, 1) = 1 := by decide
  simp only [collisionObservable, arrow_translate]
  norm_num [h0, h1, h2]

lemma collision_observable_eastNorth :
    collisionObservable.toFun (translate (1, 1) collisionEnvironment) = 0 := by
  have h0 : arrow 0 collisionEnvironment (1, 1) = 1 := by decide
  have h1 : arrow 1 collisionEnvironment (1, 1) = -1 := by decide
  have h2 : arrow 0 collisionEnvironment (1, 2) = -1 := by decide
  simp only [collisionObservable, arrow_translate]
  norm_num [h0, h1, h2]

lemma collision_observable_southEast :
    collisionObservable.toFun (translate (1, -1) collisionEnvironment) = 0 := by
  have h0 : arrow 0 collisionEnvironment (1, -1) = -1 := by decide
  have h1 : arrow 1 collisionEnvironment (1, -1) = 1 := by decide
  have h2 : arrow 0 collisionEnvironment (1, 0) = 1 := by decide
  simp only [collisionObservable, arrow_translate]
  norm_num [h0, h1, h2]

lemma collision_observable_southWest :
    collisionObservable.toFun (translate (-1, -1) collisionEnvironment) = 1 := by
  have h0 : arrow 0 collisionEnvironment (-1, -1) = -1 := by decide
  have h1 : arrow 1 collisionEnvironment (-1, -1) = -1 := by decide
  have h2 : arrow 0 collisionEnvironment (-1, 0) = 1 := by decide
  simp only [collisionObservable, arrow_translate]
  norm_num [h0, h1, h2]

lemma collision_generator_zero :
    complexEnvironmentGenerator collisionObservable.toFun collisionEnvironment = -5 := by
  have hE : currentRate collisionEnvironment 0 ((0 : Axis), true) = 1 := by
    have h : arrow 0 collisionEnvironment 0 = 1 := by decide
    norm_num [currentRate, currentForwardRate, h]
  have hW : currentRate collisionEnvironment 0 ((0 : Axis), false) = 0 := by
    have h : arrow 0 collisionEnvironment (-1, 0) = 1 := by decide
    norm_num [currentRate, currentBackwardRate, InfiniteVolume.step, h]
  have hN : currentRate collisionEnvironment 0 ((1 : Axis), true) = 0 := by
    have h : arrow 1 collisionEnvironment 0 = -1 := by decide
    norm_num [currentRate, currentForwardRate, h]
  have hS : currentRate collisionEnvironment 0 ((1 : Axis), false) = 1 := by
    have h : arrow 1 collisionEnvironment (0, -1) = -1 := by decide
    norm_num [currentRate, currentBackwardRate, InfiniteVolume.step, h]
  have hFe : collisionObservable.toFun (translate (1, 0) collisionEnvironment) = -3 := by
    simpa [InfiniteVolume.step] using collision_observable_east
  have hFs : collisionObservable.toFun (translate (0, -1) collisionEnvironment) = -2 := by
    simpa [InfiniteVolume.step] using collision_observable_south
  rw [complexEnvironmentGenerator_eq_choices]
  norm_num [hFe, hFs, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool,
    hE, hW, hN, hS, spatialJump, InfiniteVolume.step, collision_observable_zero,
    collision_observable_east, collision_observable_south]


lemma collision_generator_east :
    complexEnvironmentGenerator collisionObservable.toFun
      (translate (InfiniteVolume.step 0) collisionEnvironment) = 4 := by
  have hE : currentRate (translate (InfiniteVolume.step 0) collisionEnvironment) 0
      ((0 : Axis), true) = 1 := by
    have h : collisionEnvironment.omega1 (1, 0) = 1 := by decide
    norm_num [currentRate, currentForwardRate, arrow_translate, InfiniteVolume.step, h]
  have hW : currentRate (translate (InfiniteVolume.step 0) collisionEnvironment) 0
      ((0 : Axis), false) = 0 := by
    have h : collisionEnvironment.omega1 (0, 0) = 1 := by decide
    norm_num [currentRate, currentBackwardRate, arrow_translate, InfiniteVolume.step, h]
  have hN : currentRate (translate (InfiniteVolume.step 0) collisionEnvironment) 0
      ((1 : Axis), true) = 1 := by
    have h : arrow 1 collisionEnvironment (1, 0) = 1 := by decide
    norm_num [currentRate, currentForwardRate, arrow_translate, InfiniteVolume.step, h]
  have hS : currentRate (translate (InfiniteVolume.step 0) collisionEnvironment) 0
      ((1 : Axis), false) = 0 := by
    have h : arrow 1 collisionEnvironment (1, -1) = 1 := by decide
    norm_num [currentRate, currentBackwardRate, arrow_translate, InfiniteVolume.step, h]
  simp only [show InfiniteVolume.step 0 = (1, 0) from rfl] at hE hW hN hS
  have hFe : collisionObservable.toFun (translate (1, 0) collisionEnvironment) = -3 := by
    simpa [InfiniteVolume.step] using collision_observable_east
  rw [complexEnvironmentGenerator_eq_choices]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool,
    hE, hW, hN, hS, hFe, spatialJump, InfiniteVolume.step, translate_translate,
    collision_observable_eastEast, collision_observable_eastNorth]

lemma collision_generator_south :
    complexEnvironmentGenerator collisionObservable.toFun
      (translate (-InfiniteVolume.step 1) collisionEnvironment) = 5 := by
  have hE : currentRate (translate (-InfiniteVolume.step 1) collisionEnvironment) 0
      ((0 : Axis), true) = 1 := by
    have h : arrow 0 collisionEnvironment (1, -1) = -1 := by decide
    have h' : arrow 0 collisionEnvironment (0, -1) = 1 := by decide
    norm_num [currentRate, currentForwardRate, arrow_translate, InfiniteVolume.step, h, h']
  have hW : currentRate (translate (-InfiniteVolume.step 1) collisionEnvironment) 0
      ((0 : Axis), false) = 1 := by
    have h : arrow 0 collisionEnvironment (-1, -1) = -1 := by decide
    norm_num [currentRate, currentBackwardRate, arrow_translate, InfiniteVolume.step, h]
  have hN : currentRate (translate (-InfiniteVolume.step 1) collisionEnvironment) 0
      ((1 : Axis), true) = 0 := by
    have h : arrow 1 collisionEnvironment (0, -1) = -1 := by decide
    norm_num [currentRate, currentForwardRate, arrow_translate, InfiniteVolume.step, h]
  have hS : currentRate (translate (-InfiniteVolume.step 1) collisionEnvironment) 0
      ((1 : Axis), false) = 0 := by
    have h : collisionEnvironment.omega2 (0, -2) = 1 := by decide
    norm_num [currentRate, currentBackwardRate, arrow_translate, InfiniteVolume.step, h]
  simp only [show -InfiniteVolume.step 1 = (0, -1) by rfl] at hE hW hN hS
  have hFs : collisionObservable.toFun (translate (0, -1) collisionEnvironment) = -2 := by
    simpa [InfiniteVolume.step] using collision_observable_south
  rw [complexEnvironmentGenerator_eq_choices]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool,
    hE, hW, hN, hS, hFs, spatialJump, InfiniteVolume.step, translate_translate,
    collision_observable_southEast, collision_observable_southWest]


/-- The two outgoing choices used in the collision. -/
def collisionEast : Choice := (0, true)
def collisionSouth : Choice := (1, false)

lemma collision_drift_zero_axis0 : drift 0 collisionEnvironment = 1 := by
  have h0 : collisionEnvironment.omega1 0 = 1 := by decide
  have h1 : collisionEnvironment.omega1 (-1, 0) = 1 := by decide
  norm_num [drift, InfiniteVolume.step, InfiniteVolume.arrow, h0, h1]

lemma collision_drift_zero_axis1 : drift 1 collisionEnvironment = -1 := by
  have h0 : collisionEnvironment.omega2 0 = -1 := by decide
  have h1 : collisionEnvironment.omega2 (0, -1) = -1 := by decide
  norm_num [drift, InfiniteVolume.step, InfiniteVolume.arrow, h0, h1]

lemma collision_drift_east_axis0 : drift 0 (translate (InfiniteVolume.step 0) collisionEnvironment) = 1 := by
  have h0 : collisionEnvironment.omega1 (1, 0) = 1 := by decide
  have h1 : collisionEnvironment.omega1 (0, 0) = 1 := by decide
  norm_num [drift, InfiniteVolume.step, InfiniteVolume.arrow, SquareIce.translate, h0, h1]

lemma collision_drift_east_axis1 : drift 1 (translate (InfiniteVolume.step 0) collisionEnvironment) = 1 := by
  have h0 : collisionEnvironment.omega2 (1, 0) = 1 := by decide
  have h1 : collisionEnvironment.omega2 (1, -1) = 1 := by decide
  norm_num [drift, InfiniteVolume.step, InfiniteVolume.arrow, SquareIce.translate, h0, h1]

lemma collision_drift_south_axis0 : drift 0 (translate (-InfiniteVolume.step 1) collisionEnvironment) = 0 := by
  have h0 : collisionEnvironment.omega1 (0, -1) = 1 := by decide
  have h1 : collisionEnvironment.omega1 (-1, -1) = -1 := by decide
  norm_num [drift, InfiniteVolume.step, InfiniteVolume.arrow, SquareIce.translate, h0, h1]

lemma collision_drift_south_axis1 : drift 1 (translate (-InfiniteVolume.step 1) collisionEnvironment) = 0 := by
  have h0 : collisionEnvironment.omega2 (0, -1) = -1 := by decide
  have h1 : collisionEnvironment.omega2 (0, -2) = 1 := by decide
  norm_num [drift, InfiniteVolume.step, InfiniteVolume.arrow, SquareIce.translate, h0, h1]

lemma environmentSeen_collision_zero (C : ℕ → Choice) :
    environmentSeen collisionEnvironment 0 C 0 = collisionEnvironment := by
  simp [environmentSeen]

lemma environmentSeen_collision_east_one {C : ℕ → Choice} (hC : C 0 = collisionEast) :
    environmentSeen collisionEnvironment 0 C 1 = translate (InfiniteVolume.step 0) collisionEnvironment := by
  simp [environmentSeen, walkState, hC, collisionEast, spatialJump, InfiniteVolume.step]

lemma environmentSeen_collision_south_one {D : ℕ → Choice} (hD : D 0 = collisionSouth) :
    environmentSeen collisionEnvironment 0 D 1 = translate (-InfiniteVolume.step 1) collisionEnvironment := by
  simp [environmentSeen, walkState, hD, collisionSouth, spatialJump, InfiniteVolume.step]

lemma collision_continuousDrift_zero_axis0 (C : ℕ → Choice) :
    continuousCorrectedDrift 0 collisionObservable collisionEnvironment 0 C 0 = -4 := by
  rw [continuousCorrectedDrift, environmentSeen_collision_zero,
    collision_drift_zero_axis0, collision_generator_zero]
  norm_num

lemma collision_continuousDrift_zero_axis1 (C : ℕ → Choice) :
    continuousCorrectedDrift 1 collisionObservable collisionEnvironment 0 C 0 = -6 := by
  rw [continuousCorrectedDrift, environmentSeen_collision_zero,
    collision_drift_zero_axis1, collision_generator_zero]
  norm_num

lemma collision_continuousDrift_east_one_axis0 {C : ℕ → Choice} (hC : C 0 = collisionEast) :
    continuousCorrectedDrift 0 collisionObservable collisionEnvironment 0 C 1 = 5 := by
  rw [continuousCorrectedDrift, environmentSeen_collision_east_one hC,
    collision_drift_east_axis0, collision_generator_east]
  norm_num

lemma collision_continuousDrift_east_one_axis1 {C : ℕ → Choice} (hC : C 0 = collisionEast) :
    continuousCorrectedDrift 1 collisionObservable collisionEnvironment 0 C 1 = 5 := by
  rw [continuousCorrectedDrift, environmentSeen_collision_east_one hC,
    collision_drift_east_axis1, collision_generator_east]
  norm_num

lemma collision_continuousDrift_south_one_axis0 {D : ℕ → Choice} (hD : D 0 = collisionSouth) :
    continuousCorrectedDrift 0 collisionObservable collisionEnvironment 0 D 1 = 5 := by
  rw [continuousCorrectedDrift, environmentSeen_collision_south_one hD,
    collision_drift_south_axis0, collision_generator_south]
  norm_num

lemma collision_continuousDrift_south_one_axis1 {D : ℕ → Choice} (hD : D 0 = collisionSouth) :
    continuousCorrectedDrift 1 collisionObservable collisionEnvironment 0 D 1 = 5 := by
  rw [continuousCorrectedDrift, environmentSeen_collision_south_one hD,
    collision_drift_south_axis1, collision_generator_south]
  norm_num

/-- The first completed corrected innovations agree, although the raw steps
and the nonzero corrector increments are different. -/
lemma collision_first_innovation (clock : JumpClock) (i : Axis)
    {C D : ℕ → Choice} (hC : C 0 = collisionEast) (hD : D 0 = collisionSouth) :
    continuousDynkinInnovation clock i collisionObservable collisionEnvironment 0 C 0 =
      continuousDynkinInnovation clock i collisionObservable collisionEnvironment 0 D 0 := by
  rw [continuousDynkinInnovation_eq_raw, continuousDynkinInnovation_eq_raw,
    environmentSeen_collision_zero C, environmentSeen_collision_zero D,
    environmentSeen_collision_east_one hC, environmentSeen_collision_south_one hD,
    collision_observable_zero, collision_observable_east, collision_observable_south]
  have hdrift : continuousCorrectedDrift i collisionObservable collisionEnvironment 0 C 0 =
      continuousCorrectedDrift i collisionObservable collisionEnvironment 0 D 0 := by
    simp [continuousCorrectedDrift, environmentSeen]
  rw [hdrift]
  fin_cases i <;>
    norm_num [hC, hD, collisionEast, collisionSouth, latticeCoordinate,
      spatialJump, InfiniteVolume.step]

lemma collision_continuousDrift_one_eq (i : Axis) {C D : ℕ → Choice}
    (hC : C 0 = collisionEast) (hD : D 0 = collisionSouth) :
    continuousCorrectedDrift i collisionObservable collisionEnvironment 0 C 1 =
      continuousCorrectedDrift i collisionObservable collisionEnvironment 0 D 1 := by
  fin_cases i
  · exact (collision_continuousDrift_east_one_axis0 hC).trans
      (collision_continuousDrift_south_one_axis0 hD).symm
  · exact (collision_continuousDrift_east_one_axis1 hC).trans
      (collision_continuousDrift_south_one_axis1 hD).symm

/-- On any clock interval containing only the first arrival, the joint paths
are equal for arbitrary later choices. -/
theorem collision_process_of_count_one (clock : JumpClock)
    (hclock : clock.count 1 = 1) (i : Axis) {C D : ℕ → Choice}
    (hC : C 0 = collisionEast) (hD : D 0 = collisionSouth)
    {t : ℝ} (ht : t ≤ 1) :
    continuousCorrectedProcess clock i collisionObservable collisionEnvironment 0 C t =
      continuousCorrectedProcess clock i collisionObservable collisionEnvironment 0 D t := by
  have hle : clock.count t ≤ 1 := by
    rw [← hclock]
    exact clock.monotone_count ht
  have hn : clock.count t = 0 ∨ clock.count t = 1 := by omega
  rcases hn with hn | hn
  · rw [continuousCorrectedProcess_eq_rawCorrectedValue,
      continuousCorrectedProcess_eq_rawCorrectedValue, hn,
      rawCorrectedValue_zero, rawCorrectedValue_zero]
  · rw [continuousCorrectedProcess_eq_sum_dynkinInnovations,
      continuousCorrectedProcess_eq_sum_dynkinInnovations, hn]
    simp only [Finset.sum_range_one]
    rw [collision_first_innovation clock i hC hD,
      collision_continuousDrift_one_eq i hC hD]


/-- The complete joint corrected pasts collide on the good one-arrival stratum. -/
theorem jointCorrectedPastPath_collision_on_good_one
    {g : RateTwoClockSpace} {C D : ℕ → Choice}
    (hC : C 0 = collisionEast) (hD : D 0 = collisionSouth)
    (hz : (g, C) ∈ goodRealTimeStratum 1 1) :
    jointCorrectedPastPath collisionObservable collisionEnvironment 0 1 (g, C) =
      jointCorrectedPastPath collisionObservable collisionEnvironment 0 1 (g, D) := by
  have hg : GoodRateTwoGaps g := hz.2
  have hclock : (realizedJumpClock g).count 1 = 1 := by
    rw [realizedJumpClock_of_good g hg]
    exact goodJumpClock_count_eq_of_quenchedStraddle (g, C) hg hz.1
  funext i t
  exact collision_process_of_count_one (realizedJumpClock g) hclock i hC hD t.2

lemma realTimePast_collision_ne (g : RateTwoClockSpace) {C D : ℕ → Choice}
    (hC : C 0 = collisionEast) (hD : D 0 = collisionSouth) :
    realTimePast 0 (g, C) ≠ realTimePast 0 (g, D) := by
  intro h
  have hc := congrArg (fun p => p.2 ⟨0, by simp⟩) h
  simp only [realTimePast, frestrictLe_apply] at hc
  rw [hC, hD] at hc
  norm_num [collisionEast, collisionSouth] at hc

/-- A collision of joint corrected paths on one good positive-count stratum
rules out every path-dependent exact strict-prefix reconstruction, regardless
of its measurability fields. -/
theorem not_joint_prefixReconstruction_of_collision
    {F : BoundedObservable} {ω : Environment} {start : Lattice}
    {s : ℝ≥0} {a : ℕ} {z w : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s (a + 1))
    (hw : w ∈ goodRealTimeStratum s (a + 1))
    (hpath : jointCorrectedPastPath F ω start s z = jointCorrectedPastPath F ω start s w)
    (hpast : realTimePast a z ≠ realTimePast a w)
    (reconstruct : (Axis → Set.Iic s → ℂ) → RealTimePastData a)
    (hreconstruct : ∀ {z : QuenchedSpace}, z ∈ goodRealTimeStratum s (a + 1) →
      reconstruct (jointCorrectedPastPath F ω start s z) = realTimePast a z) : False := by
  apply hpast
  exact (hreconstruct hz).symm.trans ((congrArg reconstruct hpath).trans (hreconstruct hw))

/-- The concrete nonzero-corrector example disproves exact reconstruction of
already the first strict clock/choice prefix from both corrected coordinates. -/
theorem no_exact_joint_prefixReconstruction_nonzeroCorrector
    (reconstruct : (Axis → Set.Iic (1 : ℝ≥0) → ℂ) → RealTimePastData 0)
    (hreconstruct : ∀ {z : QuenchedSpace}, z ∈ goodRealTimeStratum 1 1 →
      reconstruct (jointCorrectedPastPath collisionObservable collisionEnvironment 0 1 z) =
        realTimePast 0 z) :
    (∃ (g : RateTwoClockSpace) (C D : ℕ → Choice),
      C 0 = collisionEast ∧ D 0 = collisionSouth ∧
      (g, C) ∈ goodRealTimeStratum 1 1) → False := by
  rintro ⟨g, C, D, hC, hD, hz⟩
  have hw : (g, D) ∈ goodRealTimeStratum 1 1 := hz
  exact not_joint_prefixReconstruction_of_collision hz hw
    (jointCorrectedPastPath_collision_on_good_one hC hD hz)
    (realTimePast_collision_ne g hC hD) reconstruct hreconstruct


/-- A concrete good clock with its first arrival exactly at time one. -/
def unitCollisionClock : RateTwoClockSpace := fun _ => 1

lemma good_unitCollisionClock : GoodRateTwoGaps unitCollisionClock where
  positive _ := by norm_num [unitCollisionClock]
  unbounded t := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine ⟨n, ?_⟩
    simp only [arrivalTime, unitCollisionClock, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    norm_num at *
    linarith

lemma unitCollisionClock_mem_good_one (C : ℕ → Choice) :
    (unitCollisionClock, C) ∈ goodRealTimeStratum 1 1 := by
  refine ⟨?_, good_unitCollisionClock⟩
  norm_num [DeterministicTime.quenchedStraddle, SquareIce.PoissonRestart.straddleEvent,
    SquareIce.PoissonRestart.arrival, DeterministicTime.quenchedGap,
    unitCollisionClock, arrivalTime, Finset.sum_range_succ]

/-- Nonvacuity of the concrete collision: both choices are instantiated on a
literal good one-arrival stratum. -/
theorem collision_good_witness :
    ∃ (g : RateTwoClockSpace) (C D : ℕ → Choice),
      C 0 = collisionEast ∧ D 0 = collisionSouth ∧
      (g, C) ∈ goodRealTimeStratum 1 1 := by
  exact ⟨unitCollisionClock, fun _ => collisionEast, fun _ => collisionSouth,
    rfl, rfl, unitCollisionClock_mem_good_one _⟩

/-- The decoder-independent final form of nonreconstruction. -/
theorem no_joint_prefixReconstruction_collisionClient
    (reconstruct : (Axis → Set.Iic (1 : ℝ≥0) → ℂ) → RealTimePastData 0)
    (hreconstruct : ∀ {z : QuenchedSpace}, z ∈ goodRealTimeStratum 1 1 →
      reconstruct (jointCorrectedPastPath collisionObservable collisionEnvironment 0 1 z) =
        realTimePast 0 z) : False :=
  no_exact_joint_prefixReconstruction_nonzeroCorrector reconstruct hreconstruct
    collision_good_witness


/-- Both initial outgoing edges have rate one; the other two have rate zero. -/
lemma collision_currentRate (c : Choice) :
    currentRate collisionEnvironment 0 c =
      if c = collisionEast ∨ c = collisionSouth then 1 else 0 := by
  have hE : arrow 0 collisionEnvironment 0 = 1 := by decide
  have hW : arrow 0 collisionEnvironment (-1, 0) = 1 := by decide
  have hN : arrow 1 collisionEnvironment 0 = -1 := by decide
  have hS : arrow 1 collisionEnvironment (0, -1) = -1 := by decide
  rcases c with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    norm_num [currentRate, currentForwardRate, currentBackwardRate, InfiniteVolume.step,
      collisionEast, collisionSouth, hE, hW, hN, hS]

/-- Swap exactly the two possible initial outgoing choices. -/
def collisionSwap : Choice → Choice := fun c =>
  if c = collisionEast then collisionSouth else if c = collisionSouth then collisionEast else c

lemma measurable_collisionSwap : Measurable collisionSwap := measurable_of_finite _

@[simp] lemma collisionSwap_east : collisionSwap collisionEast = collisionSouth := by
  norm_num [collisionSwap, collisionEast, collisionSouth]

@[simp] lemma collisionSwap_south : collisionSwap collisionSouth = collisionEast := by
  norm_num [collisionSwap, collisionEast, collisionSouth]

lemma collisionSwap_involutive (c : Choice) : collisionSwap (collisionSwap c) = c := by
  by_cases hE : c = collisionEast
  · subst c; simp
  by_cases hS : c = collisionSouth
  · subst c; simp
  simp [collisionSwap, hE, hS]

/-- The initial outgoing PMF is invariant under the east/south swap. -/
lemma map_collisionSwap_choicePMF :
    (choicePMF collisionEnvironment 0).map collisionSwap = choicePMF collisionEnvironment 0 := by
  classical
  apply PMF.ext
  intro c
  rw [PMF.map_apply]
  rcases c with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    simp [tsum_fintype, Fintype.sum_prod_type, Fin.sum_univ_two,
      collisionSwap, collisionEast, collisionSouth, choicePMF_apply, collision_currentRate]

lemma measureMap_collisionSwap_choicePMF :
    Measure.map collisionSwap (choicePMF collisionEnvironment 0).toMeasure =
      (choicePMF collisionEnvironment 0).toMeasure := by
  rw [PMF.toMeasure_map collisionSwap (choicePMF collisionEnvironment 0) measurable_collisionSwap,
    map_collisionSwap_choicePMF]


/-- Only the full clock and first choice are needed on a one-arrival stratum. -/
abbrev CollisionReducedData := RateTwoClockSpace × Choice

def collisionReduced (z : QuenchedSpace) : CollisionReducedData := (z.1, z.2 0)

def collisionSwapReduced : CollisionReducedData → CollisionReducedData :=
  fun q => (q.1, collisionSwap q.2)

lemma hasLaw_collisionFirstChoice :
    HasLaw (fun z : QuenchedSpace => z.2 0) (choicePMF collisionEnvironment 0).toMeasure
      (independentQuenchedLaw collisionEnvironment 0) := by
  have hbase : HasLaw (fun C : ℕ → Choice => C 0) (choicePMF collisionEnvironment 0).toMeasure
      (skeletonLaw collisionEnvironment 0) :=
    ⟨(measurable_pi_apply 0).aemeasurable, skeletonLaw_map_zero collisionEnvironment 0⟩
  exact hbase.fun_comp (hasLaw_independentQuenched_skeleton collisionEnvironment 0)

lemma hasLaw_collisionReduced :
    HasLaw collisionReduced
      (rateTwoGapLaw.prod (choicePMF collisionEnvironment 0).toMeasure)
      (independentQuenchedLaw collisionEnvironment 0) := by
  have hi := (indepFun_independentQuenched collisionEnvironment 0).comp
    measurable_id (measurable_pi_apply 0)
  exact (show HasLaw (fun z : QuenchedSpace => (z.1, z.2 0))
    (rateTwoGapLaw.prod (choicePMF collisionEnvironment 0).toMeasure)
    (independentQuenchedLaw collisionEnvironment 0) from
      hi.hasLaw_prod (hasLaw_independentQuenched_clock collisionEnvironment 0)
        hasLaw_collisionFirstChoice)

lemma hasLaw_collisionSwapFirstChoice :
    HasLaw (fun z : QuenchedSpace => collisionSwap (z.2 0))
      (choicePMF collisionEnvironment 0).toMeasure
      (independentQuenchedLaw collisionEnvironment 0) := by
  have hswap : HasLaw collisionSwap (choicePMF collisionEnvironment 0).toMeasure
      (choicePMF collisionEnvironment 0).toMeasure :=
    ⟨measurable_collisionSwap.aemeasurable, measureMap_collisionSwap_choicePMF⟩
  simpa [Function.comp_def] using hswap.comp hasLaw_collisionFirstChoice

lemma hasLaw_collisionSwapReduced :
    HasLaw (fun z => collisionSwapReduced (collisionReduced z))
      (rateTwoGapLaw.prod (choicePMF collisionEnvironment 0).toMeasure)
      (independentQuenchedLaw collisionEnvironment 0) := by
  have hi := (indepFun_independentQuenched collisionEnvironment 0).comp
    measurable_id (measurable_collisionSwap.comp (measurable_pi_apply 0))
  simpa [collisionSwapReduced, collisionReduced, id, Function.comp_def] using hi.hasLaw_prod
    (hasLaw_independentQuenched_clock collisionEnvironment 0) hasLaw_collisionSwapFirstChoice

/-- A one-arrival cylinder with prescribed first choice. -/
def collisionCylinder (c : Choice) (l u : ℝ) : Set QuenchedSpace :=
  {z | z.1 0 ∈ Set.Ioc l u ∧ 1 < z.1 1 ∧ z.2 0 = c}

def collisionDataCylinder (c : Choice) (l u : ℝ) : Set CollisionReducedData :=
  {q | q.1 0 ∈ Set.Ioc l u ∧ 1 < q.1 1 ∧ q.2 = c}

lemma measurableSet_collisionCylinder (c : Choice) (l u : ℝ) :
    MeasurableSet (collisionCylinder c l u) := by
  unfold collisionCylinder
  measurability

lemma measurableSet_collisionDataCylinder (c : Choice) (l u : ℝ) :
    MeasurableSet (collisionDataCylinder c l u) := by
  unfold collisionDataCylinder
  measurability

lemma mem_good_one_of_mem_collisionCylinder {c : Choice} {l u : ℝ}
    (hu : u ≤ 1) {z : QuenchedSpace} (hz : z ∈ collisionCylinder c l u)
    (hgood : GoodRateTwoGaps z.1) : z ∈ goodRealTimeStratum 1 1 := by
  refine ⟨?_, hgood⟩
  have h0 : z.1 0 ≤ 1 := hz.1.2.trans hu
  have h1 : 1 < z.1 1 := hz.2.1
  have h0pos : 0 < z.1 0 := hgood.positive 0
  have h12 : 1 < z.1 0 + z.1 1 := by linarith
  simpa [DeterministicTime.quenchedStraddle, SquareIce.PoissonRestart.straddleEvent,
    SquareIce.PoissonRestart.arrival, DeterministicTime.quenchedGap,
    Finset.sum_range_succ] using And.intro h0 h12

/-- Canonical path and past using a constant continuation of the first choice. -/
noncomputable def collisionCanonicalPath (q : CollisionReducedData) : Axis → Set.Iic (1 : ℝ≥0) → ℂ :=
  jointCorrectedPastPath collisionObservable collisionEnvironment 0 1 (q.1, fun _ => q.2)

noncomputable def collisionCanonicalPast (q : CollisionReducedData) : RealTimePastData 0 :=
  realTimePast 0 (q.1, fun _ => q.2)

lemma measurable_collisionCanonicalQuenched :
    Measurable (fun q : CollisionReducedData => (q.1, fun _ : ℕ => q.2)) := by
  exact measurable_fst.prodMk (measurable_pi_lambda _ (fun _ => measurable_snd))

lemma measurable_collisionCanonicalPath : Measurable collisionCanonicalPath := by
  exact (measurable_jointCorrectedPastPath collisionObservable collisionEnvironment 0 1).comp
    measurable_collisionCanonicalQuenched

lemma measurable_collisionCanonicalPast : Measurable collisionCanonicalPast := by
  exact (measurable_realTimePast 0).comp measurable_collisionCanonicalQuenched

lemma realTimePast_eq_collisionCanonicalPast (z : QuenchedSpace) :
    realTimePast 0 z = collisionCanonicalPast (collisionReduced z) := by
  apply Prod.ext
  · funext j
    rfl
  · funext j
    have hj0 : j.1 = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp j.2)
    have hj : j = ⟨0, by simp⟩ := Subtype.ext hj0
    subst j
    rfl

lemma realTimePast_const_first_eq (z : QuenchedSpace) :
    realTimePast 0 (z.1, fun _ => z.2 0) = realTimePast 0 z := by
  symm
  exact realTimePast_eq_collisionCanonicalPast z

lemma collisionCanonicalPath_eq_actual_on_good {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum 1 1) :
    collisionCanonicalPath (collisionReduced z) =
      jointCorrectedPastPath collisionObservable collisionEnvironment 0 1 z := by
  have hz' : (z.1, fun _ => z.2 0) ∈ goodRealTimeStratum 1 1 := hz
  funext i t
  change correctedPastPath i collisionObservable collisionEnvironment 0 1
      (z.1, fun _ => z.2 0) t =
    correctedPastPath i collisionObservable collisionEnvironment 0 1 z t
  rw [correctedPastPath_eq_prefix_on_stratum i collisionObservable
      collisionEnvironment 0 (s := 1) (a := 0) (z := (z.1, fun _ => z.2 0)) hz',
    correctedPastPath_eq_prefix_on_stratum i collisionObservable
      collisionEnvironment 0 (s := 1) (a := 0) (z := z) hz]
  rw [realTimePast_const_first_eq]

/-- The two canonical fibres are path-identical on an east cylinder. -/
lemma collisionCanonicalPath_swap_of_east {l u : ℝ} (hu : u ≤ 1)
    {q : CollisionReducedData} (hq : q ∈ collisionDataCylinder collisionEast l u)
    (hgood : GoodRateTwoGaps q.1) :
    collisionCanonicalPath (collisionSwapReduced q) = collisionCanonicalPath q := by
  have hz : (q.1, fun _ => collisionEast) ∈ collisionCylinder collisionEast l u := by
    refine ⟨hq.1, hq.2.1, ?_⟩
    rfl
  have hzgood : (q.1, fun _ => collisionEast) ∈ goodRealTimeStratum 1 1 :=
    mem_good_one_of_mem_collisionCylinder hu hz hgood
  have h := jointCorrectedPastPath_collision_on_good_one
    (g := q.1) (C := fun _ => collisionEast) (D := fun _ => collisionSouth)
    rfl rfl hzgood
  simpa only [collisionCanonicalPath, collisionSwapReduced, hq.2.2,
    collisionSwap_east] using h.symm

lemma collisionCanonicalPast_swap_ne_of_east {q : CollisionReducedData}
    (hq : q.2 = collisionEast) :
    collisionCanonicalPast (collisionSwapReduced q) ≠ collisionCanonicalPast q := by
  unfold collisionCanonicalPast collisionSwapReduced
  rw [hq, collisionSwap_east]
  exact (realTimePast_collision_ne q.1
    (C := fun _ => collisionEast) (D := fun _ => collisionSouth) rfl rfl).symm


structure JointCorrectedNaturalAEPrefixReconstruction
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) where
  stratum_measurable (k : ℕ) :
    MeasurableSet[jointCorrectedNaturalFiltration F ω start s] (goodRealTimeStratum s k)
  reconstruct (a : ℕ) : (Axis → Set.Iic s → ℂ) → RealTimePastData a
  measurable_reconstruct (a : ℕ) : Measurable (reconstruct a)
  reconstruct_eq_realTimePast {a : ℕ} :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      z ∈ goodRealTimeStratum s (a + 1) →
        reconstruct a (jointCorrectedPastPath F ω start s z) = realTimePast a z


lemma collision_choicePMF_east : choicePMF collisionEnvironment 0 collisionEast = 1 / 2 := by
  rw [choicePMF_apply]
  have h : currentRate collisionEnvironment 0 collisionEast = 1 := by
    simpa [collisionEast, collisionSouth] using collision_currentRate collisionEast
  rw [h, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private lemma hasLaw_collisionFirstTwoGaps :
    HasLaw (fun z : QuenchedSpace => (z.1 0, z.1 1))
      ((expMeasure (2 : ℝ)).prod (expMeasure (2 : ℝ)))
      (independentQuenchedLaw collisionEnvironment 0) := by
  exact ((iIndepFun_quenchedGap collisionEnvironment 0).indepFun
    (by decide : (0 : ℕ) ≠ 1)).hasLaw_prod
      (hasLaw_quenchedGap collisionEnvironment 0 0)
      (hasLaw_quenchedGap collisionEnvironment 0 1)

private lemma hasLaw_collisionFirstTwoGapsFirstChoice :
    HasLaw (fun z : QuenchedSpace => ((z.1 0, z.1 1), z.2 0))
      (((expMeasure (2 : ℝ)).prod (expMeasure (2 : ℝ))).prod
        (choicePMF collisionEnvironment 0).toMeasure)
      (independentQuenchedLaw collisionEnvironment 0) := by
  have hmClock : Measurable (fun g : RateTwoClockSpace => (g 0, g 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hmChoice : Measurable (fun C : ℕ → Choice => C 0) := measurable_pi_apply 0
  have hi := (indepFun_independentQuenched collisionEnvironment 0).comp hmClock hmChoice
  exact hi.hasLaw_prod hasLaw_collisionFirstTwoGaps hasLaw_collisionFirstChoice

private lemma collision_expMeasure_Ioc {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    expMeasure (2 : ℝ) (Set.Ioc l u) =
      ENNReal.ofReal (Real.exp (-(2 * l)) - Real.exp (-(2 * u))) := by
  let _ : IsProbabilityMeasure (expMeasure (2 : ℝ)) := isProbabilityMeasure_expMeasure (by norm_num)
  rw [← ProbabilityTheory.measure_cdf (μ := expMeasure (2 : ℝ)),
    StieltjesFunction.measure_Ioc, ProbabilityTheory.cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 2),
    ProbabilityTheory.cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 2), if_pos hl, if_pos hu]
  congr 1
  ring

/-- Exact quenched mass of either prescribed first-choice cylinder. -/
theorem measure_collisionCylinder (c : Choice) {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    independentQuenchedLaw collisionEnvironment 0 (collisionCylinder c l u) =
      ENNReal.ofReal (Real.exp (-(2 * l)) - Real.exp (-(2 * u))) *
        ENNReal.ofReal (Real.exp (-2)) * choicePMF collisionEnvironment 0 c := by
  let P := independentQuenchedLaw collisionEnvironment 0
  have hset : MeasurableSet {q : (ℝ × ℝ) × Choice |
      q.1.1 ∈ Set.Ioc l u ∧ q.1.2 ∈ Set.Ioi 1 ∧ q.2 = c} := by
    measurability
  have h := hasLaw_collisionFirstTwoGapsFirstChoice.measure_eq hset
  change P (collisionCylinder c l u) = _ at *
  rw [h]
  have hsetEq : {q : (ℝ × ℝ) × Choice |
      q.1.1 ∈ Set.Ioc l u ∧ q.1.2 ∈ Set.Ioi 1 ∧ q.2 = c} =
      (Set.Ioc l u ×ˢ Set.Ioi 1) ×ˢ {c} := by
    ext q
    simp [and_assoc]
  rw [hsetEq, Measure.prod_prod, Measure.prod_prod,
    PoissonRestart.expMeasure_Ioi (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 1),
    collision_expMeasure_Ioc hl hu,
    PMF.toMeasure_apply_singleton (choicePMF collisionEnvironment 0) c
      (measurableSet_singleton _)]
  norm_num

theorem measure_collisionCylinder_east_ne_zero {l u : ℝ}
    (hl : 0 ≤ l) (hlu : l < u) :
    independentQuenchedLaw collisionEnvironment 0
      (collisionCylinder collisionEast l u) ≠ 0 := by
  rw [measure_collisionCylinder collisionEast hl (hl.trans hlu.le), collision_choicePMF_east]
  have hexp : 0 < Real.exp (-(2 * l)) - Real.exp (-(2 * u)) := by
    rw [sub_pos]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  exact mul_ne_zero (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hexp)
    (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))) (by norm_num)


/-- Reconstruction correctness, after reduction to the full clock and first choice. -/
def collisionDataVisible (reconstruct : (Axis → Set.Iic (1 : ℝ≥0) → ℂ) → RealTimePastData 0)
    (q : CollisionReducedData) : Prop :=
  GoodRateTwoGaps q.1 ∧ reconstruct (collisionCanonicalPath q) = collisionCanonicalPast q

lemma measurable_collisionDataVisible
    {reconstruct : (Axis → Set.Iic (1 : ℝ≥0) → ℂ) → RealTimePastData 0}
    (hrec : Measurable reconstruct) : Measurable (collisionDataVisible reconstruct) := by
  have hgood : MeasurableSet {q : CollisionReducedData | GoodRateTwoGaps q.1} :=
    measurableSet_goodRateTwoGaps.preimage measurable_fst
  have heq : MeasurableSet {q : CollisionReducedData |
      reconstruct (collisionCanonicalPath q) = collisionCanonicalPast q} :=
    measurableSet_eq_fun (hrec.comp measurable_collisionCanonicalPath)
      measurable_collisionCanonicalPast
  exact (MeasurableSet.mem hgood).and (MeasurableSet.mem heq)

lemma measurable_collisionVisibleInput
    {reconstruct : (Axis → Set.Iic (1 : ℝ≥0) → ℂ) → RealTimePastData 0}
    (hrec : Measurable reconstruct) (c : Choice) (l u : ℝ) :
    Measurable (fun q => q ∈ collisionDataCylinder c l u → collisionDataVisible reconstruct q) := by
  apply Measurable.imp
  · exact MeasurableSet.mem (measurableSet_collisionDataCylinder c l u)
  · exact measurable_collisionDataVisible hrec

lemma ae_collisionVisible_on_cylinder
    (R : JointCorrectedNaturalAEPrefixReconstruction collisionObservable collisionEnvironment 0 1)
    (c : Choice) {l u : ℝ} (hu : u ≤ 1) :
    ∀ᵐ z ∂independentQuenchedLaw collisionEnvironment 0,
      z ∈ collisionCylinder c l u → collisionDataVisible (R.reconstruct 0) (collisionReduced z) := by
  have hgood : ∀ᵐ z ∂independentQuenchedLaw collisionEnvironment 0, GoodRateTwoGaps z.1 :=
    ae_goodRateTwoGaps_quenched collisionEnvironment 0
  filter_upwards [R.reconstruct_eq_realTimePast (a := 0), hgood] with z hrec hg
  intro hz
  have hzgood : z ∈ goodRealTimeStratum 1 1 :=
    mem_good_one_of_mem_collisionCylinder hu hz hg
  refine ⟨hg, ?_⟩
  rw [collisionCanonicalPath_eq_actual_on_good hzgood,
    ← realTimePast_eq_collisionCanonicalPast z]
  exact hrec hzgood

/-- **Positive-mass joint corrector obstruction.**  Both corrected coordinates,
all measurability fields and an arbitrary exceptional null set are allowed.
Nevertheless the first strict clock/choice prefix cannot be recovered almost
surely on the explicit nonzero-corrector native model. -/
theorem no_aeJointPrefixReconstruction_nonzeroCorrector :
    JointCorrectedNaturalAEPrefixReconstruction collisionObservable collisionEnvironment 0 1 →
      False := by
  intro R
  let P := independentQuenchedLaw collisionEnvironment 0
  let ν := rateTwoGapLaw.prod (choicePMF collisionEnvironment 0).toMeasure
  let l : ℝ := 2 / 3
  let u : ℝ := 3 / 4
  let E := collisionCylinder collisionEast l u
  have hu : u ≤ 1 := by norm_num [u]
  have hEast : ∀ᵐ z ∂P, z ∈ E → collisionDataVisible (R.reconstruct 0) (collisionReduced z) :=
    ae_collisionVisible_on_cylinder R collisionEast hu
  have hSouth : ∀ᵐ z ∂P, z ∈ collisionCylinder collisionSouth l u →
      collisionDataVisible (R.reconstruct 0) (collisionReduced z) :=
    ae_collisionVisible_on_cylinder R collisionSouth hu
  have hmSouth : Measurable (fun q => q ∈ collisionDataCylinder collisionSouth l u →
      collisionDataVisible (R.reconstruct 0) q) :=
    measurable_collisionVisibleInput (R.measurable_reconstruct 0) collisionSouth l u
  have hνSouth : ∀ᵐ q ∂ν, q ∈ collisionDataCylinder collisionSouth l u →
      collisionDataVisible (R.reconstruct 0) q := by
    exact (hasLaw_collisionReduced.ae_iff hmSouth).mp hSouth
  have hswap : ∀ᵐ z ∂P,
      collisionSwapReduced (collisionReduced z) ∈ collisionDataCylinder collisionSouth l u →
        collisionDataVisible (R.reconstruct 0) (collisionSwapReduced (collisionReduced z)) := by
    exact (hasLaw_collisionSwapReduced.ae_iff hmSouth).mpr hνSouth
  have hswapEast : ∀ᵐ z ∂P, z ∈ E →
      collisionDataVisible (R.reconstruct 0) (collisionSwapReduced (collisionReduced z)) := by
    filter_upwards [hswap] with z hz
    intro hzE
    apply hz
    exact ⟨hzE.1, hzE.2.1, by simp [collisionSwapReduced, collisionReduced, hzE.2.2]⟩
  have hE : P E ≠ 0 := measure_collisionCylinder_east_ne_zero
    (by norm_num [l]) (by norm_num [l, u])
  have hBoth : ∀ᵐ z ∂P.restrict E,
      (z ∈ E → collisionDataVisible (R.reconstruct 0) (collisionReduced z)) ∧
      (z ∈ E → collisionDataVisible (R.reconstruct 0)
        (collisionSwapReduced (collisionReduced z))) :=
    (ae_restrict_of_ae hEast).and (ae_restrict_of_ae hswapEast)
  obtain ⟨z, hzE, hzeast, hzsouth⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hE hBoth
  have he := hzeast hzE
  have hs := hzsouth hzE
  have hq : collisionReduced z ∈ collisionDataCylinder collisionEast l u :=
    ⟨hzE.1, hzE.2.1, hzE.2.2⟩
  have hpath := collisionCanonicalPath_swap_of_east hu hq he.1
  have hpast : collisionCanonicalPast (collisionSwapReduced (collisionReduced z)) =
      collisionCanonicalPast (collisionReduced z) :=
    hs.2.symm.trans ((congrArg (R.reconstruct 0) hpath).trans he.2)
  exact collisionCanonicalPast_swap_ne_of_east hq.2.2 hpast

end
end SquareIce.FullPlaneWalk.CorrectedNaturalJointCorrectorCollision
