import SquareIce.Analysis.InvariancePrinciple.CovarianceIsometry
import SquareIce.Analysis.Drift.CurrentSquare

/-! # The compensated gradient and its square on the common extension

For every choice of the initial environment and grid offsets, we work
on the actual clock and choice space with the quenched law. All scales
and all boundary data share the same real-time filtration.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory
open scoped ENNReal NNReal
open SquareIce.CellGrid SquareIce.FiniteCell.Grid
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable (U : ℕ → Rect) (n : ℕ) (R : ℝ) (P : Datum2)
  (ho : Odd (U n).m) (ho' : Odd (U n).n) (a : CommonEnvironment U)

include ho ho' in
private lemma commonGradient_projection :
    ∃ b : Environment × GridOffset (doubleCell (U n)), a.1.1 = b.1 ∧
      (∀ t, commonCompensatedSum U (commonGradient U n R P) a 0 t =
        qfbForwardResidual (doubleCell (U n)) (doubledGradient U n R P) b 0 t) ∧
      ∀ t, commonOccupation U (commonBracketDensity U n R P) a 0 t =
        qfbCurrentOccupation (doubleCell (U n))
          (qfbForwardBracketDensity (doubleCell (U n)) (doubledGradient U n R P)) b 0 t := by
  obtain ⟨b, hb⟩ := phaseOffsetMap_surjective (U n) ho ho' (commonProjection U n a)
  refine ⟨b, congrArg (fun u => u.1.1) hb.symm, fun t =>
    funext (commonCompensatedSum_eq_doubledGradient U n R P hb.symm t), ?_⟩
  have hd (x : Lattice) :
      commonBracketDensity U n R P (commonTranslate U x a) =
        qfbForwardBracketDensity (doubleCell (U n)) (doubledGradient U n R P)
          (jointTranslate (doubleCell (U n)) x b) := by
    apply commonBracketDensity_eq_doubledGradient
    rw [commonProjection_translate, phaseOffsetMap_translate, hb]
  intro t
  funext z
  simp only [commonOccupation, qfbCurrentOccupation, tiledClockSkeletonState, tiledSkeletonState, hd]

include ho ho'

theorem martingale_commonCompensatedSum :
    Martingale (fun t : ℝ≥0 => commonCompensatedSum U (commonGradient U n R P) a 0 t)
      realTimeWalkFiltration (independentQuenchedLaw a.1.1 0) := by
  obtain ⟨b, hb, hm, _⟩ := commonGradient_projection U n R P ho ho' a
  obtain ⟨hV, _, hB⟩ := measurable_bounded_doubledGradient U n R P
  simp only [hm, hb]
  exact martingale_qfbForwardResidual _ hB b 0 hV

theorem memLp_commonCompensatedSum (t : ℝ≥0) :
    MemLp (commonCompensatedSum U (commonGradient U n R P) a 0 t) 2
      (independentQuenchedLaw a.1.1 0) := by
  obtain ⟨b, hb, hm, _⟩ := commonGradient_projection U n R P ho ho' a
  obtain ⟨_, _, hB⟩ := measurable_bounded_doubledGradient U n R P
  rw [hm, hb]
  exact memLp_qfbForwardResidual _ hB b 0 t

theorem martingale_commonCompensatedSum_sq_sub :
    Martingale (fun (t : ℝ≥0) z =>
      commonCompensatedSum U (commonGradient U n R P) a 0 t z ^ 2 -
        commonOccupation U (commonBracketDensity U n R P) a 0 t z)
      realTimeWalkFiltration (independentQuenchedLaw a.1.1 0) := by
  obtain ⟨b, hb, hm, hq⟩ := commonGradient_projection U n R P ho ho' a
  obtain ⟨hV, _, hB⟩ := measurable_bounded_doubledGradient U n R P
  simp only [hm, hq, hb]
  exact martingale_qfbForwardResidual_sq_sub _ hB b 0 hV

end

end SquareIce.FiniteCell.ShortInterval
