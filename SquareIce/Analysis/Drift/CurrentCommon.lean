import SquareIce.Analysis.Drift.CurrentCrossing
import SquareIce.Analysis.Martingale.CommonDrift
import SquareIce.Analysis.Martingale.CommonOccupation

/-! # The exponential inequality on the common sequence of offsets -/

set_option autoImplicit false
set_option maxHeartbeats 400000

open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

/-- We project both occupations to the same offset and path. The crossing
can be over an arbitrary real time in the interval. -/
theorem common_qfreed (D : StationaryModel) (U : ℕ → Rect) (n : ℕ)
    (ho : Odd (U n).m) (ho' : Odd (U n).n) (V : Axis → Ω × GridOffset (U n) → ℝ)
    (hm : ∀ i, Measurable (V i)) {T b x v : ℝ} (hT : 0 ≤ T)
    (hb : 0 ≤ b) (hV : ∀ i a, |V i a| ≤ b) (hx : 0 < x) (hv : 0 < v) :
    let F := fun i => V i ∘ commonProjection U n
    let E := fun a => ∑ i : Axis, (F i a ^ 2 + F i (commonTranslate U (-step i) a) ^ 2)
    (commonQuenchedLaw D U 0).real {q | (∃ t ∈ Icc 0 T,
      x < |commonOccupation U (commonDivergence U F) q.1 0 t q.2|) ∧
      commonOccupation U E q.1 0 T q.2 ≤ v} ≤
      16384 * Real.exp (-(x ^ 2 / (16384 * (v + b * x)))) := by
  intro F E
  let W := doubleCell (U n)
  let X := fun i => V i ∘ phaseOffsetMap (U n)
  let G (a : Ω × GridOffset (U n)) :=
    ∑ i : Axis, (V i (augmentedJointTranslate (U n) (-step i) a) - V i a)
  let H (a : Ω × GridOffset (U n)) :=
    ∑ i : Axis, (V i a ^ 2 + V i (augmentedJointTranslate (U n) (-step i) a) ^ 2)
  let I (f : Ω × GridOffset (U n) → ℝ) (a : Ω × GridOffset (U n)) (t : ℝ)
      (z : QuenchedSpace) :=
    ∫ u, f (augmentedJointTranslate (U n)
      (walkState 0 z.2 ((realizedJumpClock z.1).count u)) a) ∂volume.restrict (Ioc 0 t)
  let S := {q : (Ω × GridOffset (U n)) × QuenchedSpace |
    (∃ t ∈ Icc 0 T, x < |I G q.1 t q.2|) ∧ I H q.1 T q.2 ≤ v}
  have hX (i) : Measurable (X i) :=
    (hm i).comp (measurePreserving_phaseOffsetMap D (U n) ho ho').measurable
  have hG : qfbCurrentDivergence W X = G ∘ phaseOffsetMap (U n) := by
    funext a
    simp only [W, X, G, qfbCurrentDivergence, qfbCurrentTranslate, Function.comp_apply,
      phaseOffsetMap_translate]
  have hH : qfbCurrentEnergy W X = H ∘ phaseOffsetMap (U n) := by
    funext a
    simp only [W, X, H, qfbCurrentEnergy, qfbCurrentTranslate, Function.comp_apply,
      phaseOffsetMap_translate]
  refine le_trans ?_ (planar_qfreed D W X hX 0 hT hb (fun i _ => hV i _) hx hv)
  rw [hG, hH]
  simp only [W, common_projection_occupation U n G, common_projection_occupation U n H]
  have hfin (Y : Rect) (B : Set ((Environment × GridOffset Y) × QuenchedSpace)) :
      tiledAugmentedQuenchedLaw D Y 0 B ≠ ⊤ := measure_ne_top _ _
  apply ENNReal.toReal_mono (hfin W _)
  exact ((measurePreserving_commonProjectionPath D U n 0).measure_preimage_le S).trans_eq
    (measure_phaseOffsetPath D (U n) ho ho' 0 S)

end
end SquareIce.FiniteCell.ShortInterval
