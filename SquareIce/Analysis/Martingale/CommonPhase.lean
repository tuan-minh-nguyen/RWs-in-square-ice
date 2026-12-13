import SquareIce.Analysis.Martingale.CommonEnvironment
import SquareIce.Analysis.Occupation.ActualJointOccupation

/-! # Time integrals of phase observables on the common extension -/

set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.Analysis.O2ActualJointOccupation
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private def phaseWalk (start : Lattice) : Kernel Ω QuenchedSpace :=
  (QuenchedJ1.quenchedClockSkeletonKernel start).comap Prod.fst measurable_fst

private instance (start : Lattice) : IsMarkovKernel (phaseWalk start) := by
  unfold phaseWalk
  infer_instance

private theorem phase_walk_projection (D : StationaryModel) (W : Rect) (start : Lattice)
    (π : Environment × GridOffset W → Ω) (hπ : MeasurePreserving π (jointLaw D W) (law D))
    (h : ∀ a, (π a).1 = a.1) :
    MeasurePreserving (Prod.map π id) (tiledAugmentedQuenchedLaw D W start)
      (law D ⊗ₘ phaseWalk start) := by
  apply measurePreserving_walkProjection hπ (tiledAugmentedQuenchedKernel W start) (phaseWalk start)
  intro a
  rw [tiledAugmentedQuenchedKernel_apply, phaseWalk, Kernel.comap_apply,
    QuenchedJ1.quenchedClockSkeletonKernel_apply, h]

/-- An occupation observable that depends only on the arrows and phase. -/
private def phaseEighth (v : Ω → ℝ) (start : Lattice) (H : ℝ) (q : Ω × QuenchedSpace) : ℝ≥0∞ :=
  ⨆ t : Set.Icc (0 : ℝ) H, ENNReal.ofReal
    ((∫ u, v (augTranslate (walkState start q.2.2 ((realizedJumpClock q.2.1).count u)) q.1)
      ∂(volume.restrict (Set.Ioc 0 t.val))) ^ 8)

private theorem phaseEighth_projection (v : Ω → ℝ) (start : Lattice) (H : ℝ)
    (q : (Environment × GridOffset phaseRect) × QuenchedSpace) :
    phaseEighth v start H (Prod.map phaseStateOfOffset id q) =
      ⨆ t : Set.Icc (0 : ℝ) H, ENNReal.ofReal
        (qfbCurrentOccupation phaseRect (v ∘ phaseStateOfOffset) q.1 start t.val q.2 ^ 8) := by
  simp only [qfbCurrentOccupation, tiledClockSkeletonState, Function.comp_apply,
    phaseStateOfOffset_skeleton]
  rfl

private theorem measurable_phaseEighth (D : StationaryModel)
    (v : Ω → ℝ) (hv : Measurable v) (start : Lattice) (H : ℝ) :
    Measurable (phaseEighth v start H) := by
  let g (a : Ω) : Environment × GridOffset phaseRect := (a.1, a.2, 0)
  have hg : Measurable g := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have hinv (a : Ω) : phaseStateOfOffset (g a) = a := by
    simp [g, phaseStateOfOffset, phaseOfOffset]
  have hm := (measurable_iSup_qfbCurrentOccupation_pow_eight _ (hv.comp
    (measurePreserving_phaseStateOfOffset D).measurable) start (T := H)).comp
      (hg.prodMap (measurable_id (α := QuenchedSpace)))
  convert hm using 1
  funext q
  exact ((phaseEighth_projection v start H (Prod.map g id q)).symm.trans
    (congrArg (phaseEighth v start H) (Prod.ext (hinv q.1) rfl))).symm

/-- We may take the supremum in the eighth moment estimate of Lemma 6.14
on the common extension. The identity holds for every measurable phase
observable and for every horizon, independently of the grid sequence. -/
theorem common_phase_eighth (D : StationaryModel) (U : ℕ → Rect)
    (v : Ω → ℝ) (hv : Measurable v) (start : Lattice) (H : ℝ) :
    (∫⁻ q, ⨆ t : Set.Icc (0 : ℝ) H, ENNReal.ofReal
      (commonOccupation U (fun a => v a.1) q.1 start t.val q.2 ^ 8) ∂commonQuenchedLaw D U start) =
    ∫⁻ q, ⨆ t : Set.Icc (0 : ℝ) H, ENNReal.ofReal
      (qfbCurrentOccupation phaseRect (v ∘ phaseStateOfOffset) q.1 start t.val q.2 ^ 8)
        ∂tiledAugmentedQuenchedLaw D phaseRect start := by
  have h₁ : MeasurePreserving Prod.fst (commonLaw D U) (law D) := MeasureTheory.measurePreserving_fst
  have h₂ := measurePreserving_walkProjection h₁ (commonWalk U start) (phaseWalk start) (fun _ => rfl)
  have h₃ := phase_walk_projection D phaseRect start phaseStateOfOffset
    (measurePreserving_phaseStateOfOffset D) (fun _ => rfl)
  have hm := measurable_phaseEighth D v hv start H
  exact (h₂.lintegral_comp hm).trans ((h₃.lintegral_comp hm).symm.trans
    (lintegral_congr fun q => phaseEighth_projection v start H q))

end
end SquareIce.FiniteCell.ShortInterval
