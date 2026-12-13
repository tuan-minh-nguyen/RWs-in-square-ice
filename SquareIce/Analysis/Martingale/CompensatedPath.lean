import Mathlib.Topology.Metrizable.ContinuousMap
import SquareIce.Analysis.InvariancePrinciple.CorrectorExit
import SquareIce.Probability.Trajectories.ClockSubordinatedContinuousDrift

/-! # The compensated walk as a measurable random path

We add the continuous integrated drift to the jump path in the
bounded-interval Skorokhod topology. Both terms depend on the walk.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- Joint continuity in the Skorokhod and uniform topologies. -/
theorem continuous_add_drift {H : ℝ≥0} {E : Type*} [NormedAddCommGroup E] :
    Continuous (fun q : CadlagInterval H E × ContinuousHorizonPath H E =>
      CadlagInterval.addContinuous q.1 q.2 q.2.continuous) := by
  have hle (x : CadlagInterval H E) (g f : ContinuousHorizonPath H E) :
      edist (x.addContinuous g g.continuous) (x.addContinuous f f.continuous) ≤ edist g f := by
    apply le_trans (iInf_le
      (distortion (x.addContinuous g g.continuous) (x.addContinuous f f.continuous))
      (OrderIso.refl _))
    rw [ContinuousMap.edist_eq_iSup]
    apply max_le
    · simp [timeDistortion]
    · apply iSup_mono
      intro t
      simp only [OrderIso.refl_apply, CadlagInterval.addContinuous_apply,
        boundedEDist, edist_add_left]
      exact min_le_right _ _
  rw [continuous_iff_continuousAt]
  intro q
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  have he := ENNReal.half_pos hε.ne'
  have hg := (continuous_addContinuous q.2 q.2.continuous).comp
    (continuous_fst (Y := ContinuousHorizonPath H E))
  filter_upwards [EMetric.tendsto_nhds.mp (continuous_snd.continuousAt (x := q)) _ he,
    EMetric.tendsto_nhds.mp (hg.continuousAt (x := q)) _ he] with p hp hq
  refine (edist_triangle _ (p.1.addContinuous q.2 q.2.continuous) _).trans_lt ?_
  exact (ENNReal.add_lt_add ((hle p.1 p.2 q.2).trans_lt hp) hq).trans_eq (ENNReal.add_halves ε)

variable (U : ℕ → Rect) (n : ℕ) (R s b : ℝ) (w : CommonEnvironment U)

private def correctedValue (z : QuenchedSpace) (k : ℕ) : WithLp 2 (ℝ × ℝ) :=
  let y := walkState 0 z.2 k
  b⁻¹ • (euclideanEmbed y + (commonVectorPotential U n R s (commonTranslate U y w) -
    commonVectorPotential U n R s w))

private def continuousDrift (H : ℝ≥0) (z : QuenchedSpace) :
    ContinuousHorizonPath H (WithLp 2 (ℝ × ℝ)) where
  toFun t := -(b⁻¹ • commonVectorDrift U n R s w (2 ^ n * t.1) z)
  continuous_toFun := by
    have hc (i : Axis) : Continuous (fun t : Horizon H =>
        commonOccupation U (commonJumpDrift U (commonGradient U n R (jumpDatum s i))) w 0
          (2 ^ n * t.1) z) :=
      (continuousOn_commonOccupation U _ w 0 z (2 ^ n * H)).comp_continuous
        (show Continuous (fun t : Horizon H => (2:ℝ) ^ n * t.1) by fun_prop)
        (fun t => ⟨mul_nonneg (by positivity) t.2.1,
          mul_le_mul_of_nonneg_left t.2.2 (by positivity)⟩)
    exact (((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
      ((hc 0).prodMk (hc 1))).const_smul b⁻¹).neg

/-- The two components of (qmart) on the accelerated interval. -/
def scaledCompensatedPath (H : ℝ≥0) (z : QuenchedSpace) :
    CadlagInterval H (WithLp 2 (ℝ × ℝ)) :=
  let g := continuousDrift U n R s b w H z
  scaledSubordinatedPathWithDrift H (2 ^ n) (by positivity)
    (correctedValue U n R s b w) g g.continuous z

theorem scaledCompensatedPath_apply (H : ℝ≥0) (z : QuenchedSpace) (t : Horizon H) :
    scaledCompensatedPath U n R s b w H z t =
      b⁻¹ • commonVectorCompensatedSum U n R s w (2 ^ n * t.1) z := by
  rw [scaledCompensatedPath, scaledSubordinatedPathWithDrift_apply, commonVector_qmart,
    smul_sub, sub_eq_add_neg]
  simp only [correctedValue, commonWalkPosition, commonTimeState, NNReal.coe_pow,
    NNReal.coe_ofNat]
  rfl

/-- For a fixed environment, only the values on its countable orbit enter
the occupation integral. -/
theorem measurable_occupation_on_walk (F : CommonEnvironment U → ℝ) (T : ℝ) :
    Measurable (commonOccupation U F w 0 T) := by
  have hp : Measurable (fun q : QuenchedSpace × ℝ =>
      walkState 0 q.1.2 ((realizedJumpClock q.1.1).count q.2)) :=
    (measurable_subordinatedState 0).comp
      ((measurable_clock_count.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
        measurable_fst.snd)
  have hi := (measurable_of_countable (fun y => F (commonTranslate U y w))).comp hp
  exact (hi.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 T))).measurable

theorem stronglyMeasurable_scaledCompensatedPath (H : ℝ≥0) :
    StronglyMeasurable (scaledCompensatedPath U n R s b w H) := by
  let f := correctedValue U n R s b w
  have hf (k : ℕ) : Measurable (fun z => f z k) :=
    (measurable_of_countable (fun y : Lattice =>
      b⁻¹ • (euclideanEmbed y + (commonVectorPotential U n R s (commonTranslate U y w) -
        commonVectorPotential U n R s w)))).comp ((measurable_walkState 0 k).comp measurable_snd)
  have hT : 0 < (((2:ℝ≥0)^n):ℝ) := by positivity
  have hX : StronglyMeasurable (scaledSubordinatedPath H (2 ^ n) hT f) := by
    have h := stronglyMeasurable_scaledSubordinatedPathWithDrift H (2 ^ n) hT f hf
      (fun _ => 0) continuous_const
    convert h using 1
    funext z
    apply Subtype.ext
    funext t
    exact (add_zero _).symm
  have hg : Measurable (continuousDrift U n R s b w H) := by
    apply continuousMap_measurable_iff_eval.mpr
    intro t
    have hm (i : Axis) : Measurable (fun z =>
        commonOccupation U (commonJumpDrift U (commonGradient U n R (jumpDatum s i))) w 0
          (2 ^ n * t.1) z) :=
      measurable_occupation_on_walk U w (commonJumpDrift U (commonGradient U n R (jumpDatum s i)))
        (2 ^ n * t.1)
    exact (((WithLp.prod_continuous_toLp 2 ℝ ℝ).measurable.comp
      ((hm 0).prodMk (hm 1))).const_smul b⁻¹).neg
  exact continuous_add_drift.comp_stronglyMeasurable (hX.prodMk hg.stronglyMeasurable)

end
end SquareIce.FiniteCell.ShortInterval
