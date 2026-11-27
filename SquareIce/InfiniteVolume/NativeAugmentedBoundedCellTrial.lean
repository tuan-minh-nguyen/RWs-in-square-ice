/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativePhaseAugmentedBoundedBridge
import SquareIce.InfiniteVolume.NativeSuccessorCellCorrector
import SquareIce.Probability.NormalizedDyadicChangingCellIntegration
import SquareIce.InfiniteVolume.NativeTiledTrialU4

/-!
# Finite-cell statistics on the bounded augmented native carrier

The cell datum is the restriction of the literal field on `Environment × Phase`.
It is not replaced by a finite-range field, and odd translations act on both
coordinates. Joint measurability and moment bounds are proved from boundedness
and coordinatewise measurability alone.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance nativeCellNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance nativeCellNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

local instance nativeCellOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Literal restriction of a bounded augmented field to the cell containing `x`. -/
def augmentedCellFaceData (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (a : Ω × GridOffset U) (x : Lattice) : Rect.Face U → ℝ :=
  cellFaceData U a.2 x (G.toFun a.1)

@[simp] theorem augmentedCellFaceData_apply (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (a : Ω × GridOffset U) (x : Lattice) (f : Rect.Face U) :
    augmentedCellFaceData G U a x f =
      G.toFun a.1 (cellAnchor U a.2 x + ((f.1.val : ℤ), (f.2.val : ℤ))) := rfl

/-- The generic datum is exactly the successor-corrector datum for the
canonical native cumulative field. -/
theorem augmentedCellFaceData_cumulative (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (a : Ω × GridOffset U) (x : Lattice) :
    augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a x =
      cumulativeNormalizedPhaseCellFaceData D hfinite N U a x := rfl

/-- Fixed-offset cell data are jointly measurable on environment and phase. -/
theorem measurable_augmentedCellFaceData_fixedOffset
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (θ : GridOffset U) (x : Lattice) :
    Measurable (fun a : Ω => augmentedCellFaceData G U (a, θ) x) := by
  apply measurable_pi_lambda
  intro f
  change Measurable (fun a : Ω => G.toFun a
    (cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ))))
  exact G.measurable_toFun _

/-- Joint environment/phase/offset measurability, using finiteness of the offset
rather than finite range of the scalar field. -/
theorem measurable_augmentedCellFaceData_joint
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (x : Lattice) :
    Measurable (fun a : Ω × GridOffset U => augmentedCellFaceData G U a x) := by
  classical
  apply measurable_pi_lambda
  intro f
  have heq : (fun a : Ω × GridOffset U => augmentedCellFaceData G U a x f) =
      (fun a => ∑ θ : GridOffset U, if a.2 = θ then
        augmentedCellFaceData G U (a.1, θ) x f else 0) := by
    funext a
    simp
  rw [heq]
  apply Finset.measurable_sum
  intro θ _
  have hs : MeasurableSet {a : Ω × GridOffset U | a.2 = θ} := by
    change MeasurableSet ((Prod.snd : Ω × GridOffset U → GridOffset U) ⁻¹' {θ})
    exact (measurableSet_singleton θ).preimage measurable_snd
  exact Measurable.ite hs
    ((measurable_pi_apply f).comp
      ((measurable_augmentedCellFaceData_fixedOffset G U θ x).comp measurable_fst))
    measurable_const

/-- Every literal face observable inherits the field's uniform bound. -/
theorem norm_augmentedCellFaceData_le (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (a : Ω × GridOffset U) (x : Lattice) (f : Rect.Face U) :
    ‖augmentedCellFaceData G U a x f‖ ≤ G.bound := by
  exact G.norm_le a.1 _

/-- The absolute-value form used by the constant-competitor estimates. -/
theorem abs_augmentedCellFaceData_le (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (a : Ω × GridOffset U) (x : Lattice) (f : Rect.Face U) :
    |augmentedCellFaceData G U a x f| ≤ G.bound := by
  simpa only [Real.norm_eq_abs] using norm_augmentedCellFaceData_le G U a x f

/-- Cell restriction respects simultaneous augmented-environment and offset
translation. Odd translations retain the phase increment. -/
theorem augmentedCellFaceData_translate (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (z x : Lattice) (a : Ω × GridOffset U) :
    augmentedCellFaceData G U (augmentedJointTranslate U z a) (x - z) =
      augmentedCellFaceData G U a x := by
  rcases a with ⟨a, θ⟩
  funext f
  change G.toFun (augTranslate z a)
      (cellAnchor U (θ - offsetCast U z) (x - z) +
        ((f.1.val : ℤ), (f.2.val : ℤ))) = _
  rw [G.covariant]
  have ha := cellAnchor_translate U θ x z
  rw [add_right_comm, ha]
  rfl

/-- Every face observable has every finite `Lp` moment under every finite
measure on the augmented environment/offset carrier. -/
theorem memLp_augmentedCellFaceData_apply (U : Rect) {μ : Measure (Ω × GridOffset U)}
    [IsFiniteMeasure μ] (G : AugmentedBoundedCovariantFaceField)
    (x : Lattice) (p : ℝ≥0∞) (f : Rect.Face U) :
    MemLp (fun a => augmentedCellFaceData G U a x f) p μ := by
  apply MemLp.of_bound (μ := μ)
    ((measurable_pi_apply f).comp
      (measurable_augmentedCellFaceData_joint G U x)).aestronglyMeasurable
    G.bound
  exact ae_of_all _ (fun a => norm_augmentedCellFaceData_le G U a x f)

/-- Products of two literal face observables are integrable, hence their mixed
second moments and covariances are well-defined on the actual carrier. -/
theorem integrable_augmentedCellFaceData_mul (U : Rect) {μ : Measure (Ω × GridOffset U)}
    [IsFiniteMeasure μ] (G : AugmentedBoundedCovariantFaceField)
    (x y : Lattice) (f g : Rect.Face U) :
    Integrable (fun a => augmentedCellFaceData G U a x f *
      augmentedCellFaceData G U a y g) μ := by
  have hm : Measurable (fun a : Ω × GridOffset U =>
      augmentedCellFaceData G U a x f * augmentedCellFaceData G U a y g) :=
    (((measurable_pi_apply f).comp (measurable_augmentedCellFaceData_joint G U x)).mul
      ((measurable_pi_apply g).comp (measurable_augmentedCellFaceData_joint G U y)))
  apply Integrable.of_bound (μ := μ) hm.aestronglyMeasurable (G.bound * G.bound)
  filter_upwards with a
  have hnonneg : 0 ≤ G.bound :=
    (norm_nonneg (G.toFun a.1 0)).trans (G.norm_le a.1 0)
  rw [norm_mul]
  exact mul_le_mul (norm_augmentedCellFaceData_le G U a x f)
    (norm_augmentedCellFaceData_le G U a y g) (norm_nonneg _) hnonneg

/-- Simultaneous translation preserves the augmented environment/offset law. -/
theorem measurePreserving_augmentedCellJointTranslate (D : StationaryModel)
    (U : Rect) (z : Lattice) :
    MeasurePreserving (augmentedJointTranslate U z)
      ((law D).prod (offsetLaw U)) ((law D).prod (offsetLaw U)) := by
  exact (measurePreserving_augTranslate D z).prod
    (measurePreserving_offset_sub U (offsetCast U z))

end

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial

#check @nativeCellNeZeroM
#check @nativeCellNeZeroN
#check @nativeCellOffsetProbability
#check @augmentedCellFaceData
#check @augmentedCellFaceData_apply
#check @augmentedCellFaceData_cumulative
#check @measurable_augmentedCellFaceData_fixedOffset
#check @measurable_augmentedCellFaceData_joint
#check @norm_augmentedCellFaceData_le
#check @abs_augmentedCellFaceData_le
#check @augmentedCellFaceData_translate
#check @memLp_augmentedCellFaceData_apply
#check @integrable_augmentedCellFaceData_mul
#check @measurePreserving_augmentedCellJointTranslate

#print axioms nativeCellNeZeroM
#print axioms nativeCellNeZeroN
#print axioms nativeCellOffsetProbability
#print axioms augmentedCellFaceData
#print axioms augmentedCellFaceData_apply
#print axioms augmentedCellFaceData_cumulative
#print axioms measurable_augmentedCellFaceData_fixedOffset
#print axioms measurable_augmentedCellFaceData_joint
#print axioms norm_augmentedCellFaceData_le
#print axioms abs_augmentedCellFaceData_le
#print axioms augmentedCellFaceData_translate
#print axioms memLp_augmentedCellFaceData_apply
#print axioms integrable_augmentedCellFaceData_mul
#print axioms measurePreserving_augmentedCellJointTranslate
