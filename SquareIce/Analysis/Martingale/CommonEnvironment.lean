import SquareIce.Analysis.Occupation.OccupationDensities
import Mathlib.Probability.ProductMeasure

/-! # Common probability space for the sequence of odd grids in Section 6

We keep a single checkerboard phase and adjoin an independent uniform
offset for each grid. Along every path all the offsets move by the same
lattice displacement.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.NativeO3VertexExtension
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- Arrows, one checkerboard phase, and the sequence of grid offsets. -/
abbrev CommonEnvironment (U : ℕ → Rect) := Ω × (∀ n, GridOffset (U n))

/-- All offsets are independent of the arrows and of the common phase. -/
def commonLaw (D : StationaryModel) (U : ℕ → Rect) : Measure (CommonEnvironment U) :=
  (law D).prod (Measure.infinitePi (fun n => offsetLaw (U n)))

instance (D : StationaryModel) (U : ℕ → Rect) : IsProbabilityMeasure (commonLaw D U) := by
  unfold commonLaw
  infer_instance

def commonTranslate (U : ℕ → Rect) (z : Lattice) (a : CommonEnvironment U) :
    CommonEnvironment U :=
  (augTranslate z a.1, fun n => a.2 n - offsetCast (U n) z)

@[simp] theorem commonTranslate_zero (U : ℕ → Rect) (a : CommonEnvironment U) :
    commonTranslate U 0 a = a := by
  rcases a with ⟨a, θ⟩
  simp [commonTranslate, offsetCast, ← Prod.zero_eq_mk]

theorem commonTranslate_add (U : ℕ → Rect) (x y : Lattice) (a : CommonEnvironment U) :
    commonTranslate U (x + y) a = commonTranslate U x (commonTranslate U y a) := by
  apply Prod.ext
  · exact augTranslate_add x y a.1
  · funext n
    apply Prod.ext <;> simp [commonTranslate, offsetCast, sub_eq_add_neg, add_assoc, add_comm]

theorem measurePreserving_commonOffsets (U : ℕ → Rect) (z : Lattice) :
    let ν := fun n => offsetLaw (U n)
    MeasurePreserving (fun (θ : ∀ n, GridOffset (U n)) n => θ n - offsetCast (U n) z)
      (Measure.infinitePi ν) (Measure.infinitePi ν) := by
  intro ν
  have h (n) : MeasurePreserving (fun θ => θ - offsetCast (U n) z) (ν n) (ν n) :=
    measurePreserving_offset_sub _ _
  refine ⟨measurable_pi_lambda _ (fun n => (h n).measurable.comp (measurable_pi_apply n)), ?_⟩
  rw [Measure.infinitePi_map_pi ν (fun n => (h n).measurable)]
  exact congrArg Measure.infinitePi (funext fun n => (h n).map_eq)

theorem measurePreserving_commonTranslate (D : StationaryModel) (U : ℕ → Rect) (z : Lattice) :
    MeasurePreserving (commonTranslate U z) (commonLaw D U) (commonLaw D U) :=
  (measurePreserving_augTranslate D z).prod (measurePreserving_commonOffsets U z)

def commonProjection (U : ℕ → Rect) (n : ℕ) (a : CommonEnvironment U) :
    Ω × GridOffset (U n) := (a.1, a.2 n)

theorem measurePreserving_commonProjection (D : StationaryModel) (U : ℕ → Rect) (n : ℕ) :
    MeasurePreserving (commonProjection U n) (commonLaw D U)
      ((law D).prod (offsetLaw (U n))) :=
  (MeasurePreserving.id (law D)).prod
    (measurePreserving_eval_infinitePi (fun n => offsetLaw (U n)) n)

theorem commonProjection_translate (U : ℕ → Rect) (n : ℕ) (z : Lattice)
    (a : CommonEnvironment U) :
    commonProjection U n (commonTranslate U z a) =
      augmentedJointTranslate (U n) z (commonProjection U n a) := rfl

/-- The time-zero observable at scale `n`. -/
def commonDensity (U : ℕ → Rect) (n : ℕ) (R : ℝ) (P : Datum2) (s : ℝ) (e : Bool)
    (a : CommonEnvironment U) : ℝ :=
  augmentedLocalVertexValue (planarAugmentedFaceField R) (U n)
    (if e then fun g => canonicalDifferenceDensity (U n) g P s
     else fun g => canonicalEnergyDensity (U n) g P) (commonProjection U n a) 0

/-- The walk conditionally on all the data at time zero. Only the
arrow configuration enters the choice probabilities. -/
def commonWalk (U : ℕ → Rect) (start : Lattice) : Kernel (CommonEnvironment U) QuenchedSpace :=
  (QuenchedJ1.quenchedClockSkeletonKernel start).comap (fun a => a.1.1) measurable_fst.fst

instance (U : ℕ → Rect) (start : Lattice) : IsMarkovKernel (commonWalk U start) := by
  unfold commonWalk
  infer_instance

@[simp] theorem commonWalk_apply (U : ℕ → Rect) (start : Lattice) (a : CommonEnvironment U) :
    commonWalk U start a = independentQuenchedLaw a.1.1 start := by
  rw [commonWalk, Kernel.comap_apply, QuenchedJ1.quenchedClockSkeletonKernel_apply]

/-- Joint law of the common environment and the actual walk. -/
def commonQuenchedLaw (D : StationaryModel) (U : ℕ → Rect) (start : Lattice) :
    Measure (CommonEnvironment U × QuenchedSpace) :=
  commonLaw D U ⊗ₘ commonWalk U start

instance (D : StationaryModel) (U : ℕ → Rect) (start : Lattice) :
    IsProbabilityMeasure (commonQuenchedLaw D U start) := by
  unfold commonQuenchedLaw
  infer_instance

/-- Time integral along the same path for all scales. -/
def commonOccupation (U : ℕ → Rect) (Φ : CommonEnvironment U → ℝ) (a : CommonEnvironment U)
    (start : Lattice) (T : ℝ) (z : QuenchedSpace) : ℝ :=
  ∫ u, Φ (commonTranslate U (walkState start z.2 ((realizedJumpClock z.1).count u)) a)
    ∂(volume.restrict (Set.Ioc 0 T))

/-- Projecting the initial state leaves the conditional path unchanged
whenever the arrow configuration is unchanged. -/
theorem measurePreserving_walkProjection {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {π : α → β} (hπ : MeasurePreserving π μ ν)
    (κ : Kernel α QuenchedSpace) (η : Kernel β QuenchedSpace)
    [IsMarkovKernel κ] [IsMarkovKernel η] (hk : ∀ a, κ a = η (π a)) :
    MeasurePreserving (Prod.map π id) (μ ⊗ₘ κ) (ν ⊗ₘ η) := by
  have hm := hπ.measurable.prodMap (measurable_id (α := QuenchedSpace))
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS, Measure.compProd_apply (hm hS), Measure.compProd_apply hS]
  simp_rw [hk]
  exact hπ.lintegral_comp (Kernel.measurable_kernel_prodMk_left hS)

/-- The joint law at a single scale, with the phase kept explicitly. -/
def singleWalk (U : Rect) (start : Lattice) : Kernel (Ω × GridOffset U) QuenchedSpace :=
  (QuenchedJ1.quenchedClockSkeletonKernel start).comap (fun a => a.1.1) measurable_fst.fst

instance (U : Rect) (start : Lattice) : IsMarkovKernel (singleWalk U start) := by
  unfold singleWalk
  infer_instance

@[simp] theorem singleWalk_apply (U : Rect) (start : Lattice) (a : Ω × GridOffset U) :
    singleWalk U start a = independentQuenchedLaw a.1.1 start := by
  rw [singleWalk, Kernel.comap_apply, QuenchedJ1.quenchedClockSkeletonKernel_apply]

def singleQuenchedLaw (D : StationaryModel) (U : Rect) (start : Lattice) :
    Measure ((Ω × GridOffset U) × QuenchedSpace) :=
  ((law D).prod (offsetLaw U)) ⊗ₘ singleWalk U start

instance (D : StationaryModel) (U : Rect) (start : Lattice) :
    IsProbabilityMeasure (singleQuenchedLaw D U start) := by
  unfold singleQuenchedLaw
  infer_instance

theorem measurePreserving_commonProjectionPath (D : StationaryModel) (U : ℕ → Rect)
    (n : ℕ) (start : Lattice) :
    MeasurePreserving (Prod.map (commonProjection U n) id) (commonQuenchedLaw D U start)
      (singleQuenchedLaw D (U n) start) :=
  measurePreserving_walkProjection (measurePreserving_commonProjection D U n)
    (commonWalk U start) (singleWalk (U n) start) (fun _ => rfl)

private theorem measurePreserving_singleWalk (D : StationaryModel) (U W : Rect)
    (π : Environment × GridOffset W → Ω × GridOffset U)
    (hp : MeasurePreserving π (jointLaw D W) ((law D).prod (offsetLaw U)))
    (hπ : ∀ a, (π a).1.1 = a.1) (start : Lattice) :
    MeasurePreserving (Prod.map π id)
      (tiledAugmentedQuenchedLaw D W start) (singleQuenchedLaw D U start) := by
  apply measurePreserving_walkProjection hp
    (tiledAugmentedQuenchedKernel W start) (singleWalk U start)
  intro a
  rw [tiledAugmentedQuenchedKernel_apply, singleWalk_apply, hπ]

theorem measurePreserving_phaseOffsetPath (D : StationaryModel) (U : Rect)
    (ho : Odd U.m) (ho' : Odd U.n) (start : Lattice) :
    MeasurePreserving (Prod.map (phaseOffsetMap U) id)
      (tiledAugmentedQuenchedLaw D (doubleCell U) start) (singleQuenchedLaw D U start) :=
  measurePreserving_singleWalk D U (doubleCell U) (phaseOffsetMap U)
    (measurePreserving_phaseOffsetMap D U ho ho') (phaseOffsetMap_arrows U) start

end
end SquareIce.FiniteCell.ShortInterval
