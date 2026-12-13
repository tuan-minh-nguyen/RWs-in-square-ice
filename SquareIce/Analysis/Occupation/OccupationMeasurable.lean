import SquareIce.Analysis.Occupation.OccupationEvent
import SquareIce.Probability.Martingale.CorrectedArrivalJumpDictionary

/-! # Measurability of the occupation events in Proposition 6.13 -/

set_option autoImplicit false
set_option maxHeartbeats 500000

open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.NativeO3VertexExtension
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning CorrectedArrivalJumpDictionary

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

/-- The number of completed jumps is measurable jointly in the path of
the clock and the observation time, including the time of a jump. -/
theorem measurable_clock_count :
    Measurable (fun q : RateTwoClockSpace × ℝ => (realizedJumpClock q.1).count q.2) := by
  have hm (k : ℕ) : Measurable (fun q : RateTwoClockSpace × ℝ =>
      (realizedJumpClock q.1).jumpTime k) := (measurable_realizedJumpTime k).comp measurable_fst
  apply measurable_to_countable'
  intro n
  cases n with
  | zero =>
    simp only [preimage, mem_singleton_iff, JumpClock.count_eq_zero_iff]
    exact measurableSet_lt measurable_snd (hm 0)
  | succ k =>
    simp only [preimage, mem_singleton_iff, JumpClock.count_eq_succ_iff]
    exact (measurableSet_le (hm k) measurable_snd).inter (measurableSet_lt measurable_snd (hm (k+1)))

/-- Measurability in the common environment and the walk, at any fixed
horizon, for any measurable stationary observable. -/
theorem measurable_commonOccupation (U : ℕ → Rect) {F : CommonEnvironment U → ℝ}
    (hF : Measurable F) (start : Lattice) (T : ℝ) :
    Measurable (fun q : CommonEnvironment U × QuenchedSpace =>
      commonOccupation U F q.1 start T q.2) := by
  have ht : Measurable (fun q : CommonEnvironment U × Lattice => commonTranslate U q.2 q.1) := by
    apply measurable_from_prod_countable_left
    intro x
    refine ((measurable_augTranslate x).comp measurable_fst).prodMk
      (measurable_pi_lambda _ (fun n => ?_))
    exact (measurable_of_finite (fun θ : GridOffset (U n) => θ - offsetCast (U n) x)).comp
      ((measurable_pi_apply n).comp measurable_snd)
  have hp : Measurable (fun q : (CommonEnvironment U × QuenchedSpace) × ℝ =>
      walkState start q.1.2.2 ((realizedJumpClock q.1.2.1).count q.2)) :=
    (measurable_subordinatedState start).comp
      ((measurable_clock_count.comp (measurable_fst.snd.fst.prodMk measurable_snd)).prodMk
        measurable_fst.snd.snd)
  have hi := hF.comp (ht.comp (measurable_fst.fst.prodMk hp))
  exact (hi.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 T))).measurable

/-- Each fixed walk visits finitely many vertices on a bounded time
interval. Its occupation integral is continuous even at the jump times. -/
theorem continuousOn_commonOccupation (U : ℕ → Rect) (F : CommonEnvironment U → ℝ)
    (a : CommonEnvironment U) (start : Lattice) (z : QuenchedSpace) (T : ℝ) :
    ContinuousOn (fun t => commonOccupation U F a start t z) (Icc 0 T) := by
  let Y (k : ℕ) := F (commonTranslate U (walkState start z.2 k) a)
  apply intervalIntegral.continuousOn_primitive
  exact (integrableOn_Icc_iff_integrableOn_Ioc).2
    ((realizedJumpClock z.1).integrableOn_Ioc_subordinate Y)

/-- By continuity we may test the strict deviation inequality on a
countable dense subset of the entire time interval. -/
theorem measurableSet_occupationEvent (D : StationaryModel) (x : ℕ) (C₀ A δ m : ℝ) (n : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) (e : Bool) :
    MeasurableSet (occupationEvent D x C₀ A δ m n p e) := by
  let U := occupationCells D A
  let s := occupationScale D A n
  let T := (2 : ℝ) ^ n
  let R := occupationCutoff D x C₀ A n
  let P := pair p (s • p)
  let F := commonDensity U n R P s e
  let E := ∫ a, F a ∂commonLaw D U
  let L := T * s ^ (-δ)
  let Y (q : CommonEnvironment U × QuenchedSpace) (v : Icc 0 m) :=
    |commonOccupation U F q.1 0 (T*v.val) q.2 - T*v.val*E|
  let Φ : (Face (U n) → ℝ) → Vertex (U n) → ℝ :=
    if e then fun g => canonicalDifferenceDensity (U n) g P s
    else fun g => canonicalEnergyDensity (U n) g P
  have hF : Measurable F := (planar_vertex_measurable_bounded R (U n) Φ 0).1.comp
    (measurePreserving_commonProjection D U n).measurable
  have ht : 0 ≤ T := by unfold T; positivity
  have hc (q : CommonEnvironment U × QuenchedSpace) : Continuous (Y q) := by
    have hI := continuousOn_commonOccupation U F q.1 0 q.2 (T*m)
    have hmul : Continuous (fun v : Icc 0 m => T*v.val) :=
      continuous_const.mul continuous_subtype_val
    exact ((hI.comp_continuous hmul (fun v =>
      ⟨mul_nonneg ht v.property.1, mul_le_mul_of_nonneg_left v.property.2 ht⟩)).sub
      (hmul.mul continuous_const)).abs
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense (Icc 0 m)
  have he : occupationEvent D x C₀ A δ m n p e =
      ⋃ v : S, {q | L < Y q v.val} := by
    ext q
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨w, hw, hw'⟩ := hd.exists_mem_open ((hc q).isOpen_preimage (Ioi L) isOpen_Ioi)
        ⟨⟨v, hv⟩, h⟩
      exact mem_iUnion.mpr ⟨⟨w, hw⟩, hw'⟩
    · intro h
      obtain ⟨v, hv⟩ := mem_iUnion.mp h
      exact ⟨v.val.val, v.val.property, hv⟩
  rw [he]
  let _ : Countable S := hS.to_subtype
  apply MeasurableSet.iUnion
  intro v
  exact measurableSet_lt measurable_const
    (((measurable_commonOccupation U hF 0 (T*v.val.val)).sub measurable_const).abs)

end
end SquareIce.FiniteCell.ShortInterval
