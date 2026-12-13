import SquareIce.Analysis.Drift.DriftHeight
import SquareIce.Analysis.Occupation.LocalGradient

/-! # An explicit current for the omitted stream acting on a cell corrector

We subtract the omitted height at the lower left face in each square.
The potential vanishes on grid lines, so the extra current has zero
divergence, also at vertices common to several squares.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

open MeasureTheory Set Filter
open scoped ENNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The scalar forcing in Lemma 6.14. We keep the omitted forcing intact
and estimate its time integral by averaging its increments separately. -/
def planarOmittedForcing (R : ℝ) (p : Axis → ℝ) (b : Ω) : ℝ :=
  rawHeightForcing (omittedHeight R b) p

/-- Face increments relative to the corner of each cell. -/
def centeredOmittedHeight (R : ℝ) (U : Rect) (a : Ω × GridOffset U) (x : Lattice) : ℝ :=
  omittedHeight R a.1 x - omittedHeight R a.1 (cellAnchor U a.2 x)

/-- The two components of the omitted current at the origin. -/
def planarDriftCurrent (R : ℝ) (U : Rect) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) : ℝ :=
  fullStreamData (centeredOmittedHeight R U a)
    (forwardGradient (augmentedTiledPotentialValue (planarAugmentedFaceField R) U 1 one_pos P a)) i 0

theorem centeredOmittedHeight_translate (R : ℝ) (U : Rect)
    (a : Ω × GridOffset U) (x z : Lattice) :
    centeredOmittedHeight R U (augmentedJointTranslate U z a) (x - z) =
      centeredOmittedHeight R U a x := by
  simp only [centeredOmittedHeight, augmentedJointTranslate, omittedHeight_translate,
    sub_add_cancel, cellAnchor_translate, sub_sub_sub_cancel_right]

theorem planarDriftCurrent_translate (R : ℝ) (U : Rect) (P : Datum2)
    (i : Axis) (a : Ω × GridOffset U) (x : Lattice) :
    planarDriftCurrent R U P i (augmentedJointTranslate U x a) =
      fullStreamData (centeredOmittedHeight R U a)
        (forwardGradient (augmentedTiledPotentialValue (planarAugmentedFaceField R) U 1 one_pos P a))
        i x := by
  have ht (j : Axis) (y : Lattice) :
      forwardGradient (augmentedTiledPotentialValue (planarAugmentedFaceField R) U 1 one_pos P
        (augmentedJointTranslate U x a)) j (y - x) =
      forwardGradient (augmentedTiledPotentialValue (planarAugmentedFaceField R) U 1 one_pos P a)
        j y := by
    unfold forwardGradient
    rw [show y - x + step j = y + step j - x by abel, augmentedTiledPotentialValue_translate,
      augmentedTiledPotentialValue_translate]
  have he (y : Lattice) : centeredOmittedHeight R U (augmentedJointTranslate U x a) y =
      centeredOmittedHeight R U a (y + x) := by
    simpa only [add_sub_cancel_right] using centeredOmittedHeight_translate R U a (y + x) x
  have hg (j : Axis) (y : Lattice) :
      forwardGradient (augmentedTiledPotentialValue (planarAugmentedFaceField R) U 1 one_pos P
        (augmentedJointTranslate U x a)) j y =
      forwardGradient (augmentedTiledPotentialValue (planarAugmentedFaceField R) U 1 one_pos P a)
        j (y + x) := by
    simpa only [add_sub_cancel_right] using ht j (y + x)
  unfold planarDriftCurrent
  rw [funext he, funext (fun j => funext (hg j))]
  simpa only [sub_self] using fullStreamData_translate (centeredOmittedHeight R U a)
    (forwardGradient (augmentedTiledPotentialValue (planarAugmentedFaceField R) U 1 one_pos P a))
    i x x

private theorem rawDiagonalStream_centered (R : ℝ) (U : Rect) (P : Datum2)
    (a : Ω × GridOffset U) :
    let u := augmentedTiledPotentialValue (planarAugmentedFaceField R) U 1 one_pos P a
    rawDiagonalStream (centeredOmittedHeight R U a) u = rawDiagonalStream (omittedHeight R a.1) u := by
  intro u
  let B (x : Lattice) := omittedHeight R a.1 (cellAnchor U a.2 x)
  have hA (x : Lattice) :
      (B x - B (x - step 1)) * u (x + step 0) = 0 ∧
      (B x - B (x - step 1)) * u x = 0 := by
    by_cases hx : localCoordinate a.2.2 x.2 = 0
    · have h₀ : u x = 0 := augmentedTiledPotentialValue_eq_zero_of_boundary _ _ _ _ _ _ _ (.inr hx)
      have h₁ : u (x + step 0) = 0 :=
        augmentedTiledPotentialValue_eq_zero_of_boundary _ _ _ _ _ _ _ (.inr (by simpa [step] using hx))
      simp only [h₀, h₁, mul_zero, and_self]
    · simp only [B, cellAnchor_sub_step_one_of_ne_zero U a.2 x hx, sub_self, zero_mul, and_self]
  have hB (x : Lattice) :
      (B x - B (x - step 0)) * u (x + step 1) = 0 ∧
      (B x - B (x - step 0)) * u x = 0 := by
    by_cases hx : localCoordinate a.2.1 x.1 = 0
    · have h₀ : u x = 0 := augmentedTiledPotentialValue_eq_zero_of_boundary _ _ _ _ _ _ _ (.inl hx)
      have h₁ : u (x + step 1) = 0 :=
        augmentedTiledPotentialValue_eq_zero_of_boundary _ _ _ _ _ _ _ (.inl (by simpa [step] using hx))
      simp only [h₀, h₁, mul_zero, and_self]
    · simp only [B, cellAnchor_sub_step_zero_of_ne_zero U a.2 x hx, sub_self, zero_mul, and_self]
  have h0 := (hA 0).1
  have h1 := (hB 0).1
  have h2 := (hA (-step 0)).2
  have h3 := (hB (-step 1)).2
  simp only [zero_add, zero_sub, show -step 1 - step 0 = -step 0 - step 1 by abel] at h0 h1 h2 h3
  change rawDiagonalStream (fun x => omittedHeight R a.1 x - B x) u = _
  simp only [rawDiagonalStream]
  linarith only [h0, h1, h2, h3]

/-- With the original rates, the generator applied to the affine
function plus the tiled potential equals this drift. -/
def planarCorrectedDrift (ω : Environment) (p : Axis → ℝ) (u : Lattice → ℝ) : ℝ :=
  ∑ i : Axis, (((1 + (arrow i ω 0 : ℝ)) / 2) * (p i + u (step i) - u 0) +
    ((1 - (arrow i ω (-step i) : ℝ)) / 2) * (-p i + u (-step i) - u 0))

private theorem drift_stream (ω : Environment) (p : Axis → ℝ) (u : Lattice → ℝ) :
    -2 * planarCorrectedDrift ω p u =
      backwardDivergence (forwardGradient u) 0 +
      rawHeightForcing (fun x => (normalizedHeight ω x : ℝ)) p +
      rawDiagonalStream (fun x => (normalizedHeight ω x : ℝ)) u := by
  have h₀ := (normalizedHeight_rep ω 0).1
  have h₁ := (normalizedHeight_rep ω 0).2
  have h₂ := (normalizedHeight_rep ω (-step 1)).2
  have h₃ := (normalizedHeight_rep ω (-step 0)).1
  simp only [planarCorrectedDrift, Fin.sum_univ_two, arrow_zero, arrow_one, h₀, h₁, h₂, h₃,
    backwardDivergence, forwardGradient, rawHeightForcing, rawDiagonalStream]
  simp [step, ← Prod.zero_eq_mk]
  ring

private theorem div_tiled_z (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (P : Datum2) (a : Ω × GridOffset U) :
    let u := augmentedTiledPotentialValue G U 1 one_pos P a
    let H := G.toFun a.1
    let Z := fun i => augmentedResidualZValue G U 1 one_pos P i a
    backwardDivergence Z 0 =
      backwardDivergence (forwardGradient u) 0 + rawHeightForcing H (WithLp.fst P).ofLp +
      rawDiagonalStream H u := by
  intro u H Z
  let J := fun i => tiledFluxData U 1 one_pos P i H a.2
  have hj : backwardDivergence J 0 = 0 := tiledFluxData_divergence U 1 one_pos P H a.2 0
  let p := (WithLp.fst P).ofLp
  have he (i : Axis) (x : Lattice) :
      Z i x = p i + forwardGradient u i x + (datumStream H p i x +
        fullStreamData H (forwardGradient u) i x) - J i x := by
    change augmentedResidualZValue G U 1 one_pos P i a x = _
    rw [augmentedResidualZValue_eq_physical, inv_one, one_mul, one_mul]
    simp_rw [tiledGradientData_eq_augmentedPotential G U P]
    change p i + forwardGradient u i x +
      fullStreamData H (fun j y => p j + forwardGradient u j y) i x - J i x = _
    rw [fullStreamData_add H (fun j _ => p j) (forwardGradient u)]
    rfl
  rw [← backwardDivergence_datumStream, ← backwardDivergence_fullStreamData_forwardGradient]
  simp only [backwardDivergence, he] at hj ⊢
  dsimp only [p] at *
  linarith only [hj]

/-- The drift identity holds pointwise, with the common checkerboard
phase and the uniform offset of the original corrector. -/
theorem planar_drift_decomposition (R : ℝ) (U : Rect) (P : Datum2) (a : Ω × GridOffset U) :
    let G := planarAugmentedFaceField R
    let u := augmentedTiledPotentialValue G U 1 one_pos P a
    let p := (WithLp.fst P).ofLp
    let Z := fun i => augmentedResidualZValue G U 1 one_pos P i a
    (-2) * planarCorrectedDrift a.1.1 p u = planarOmittedForcing R p a.1 +
      MinimizerDivergence.currentDivergenceData
        (fun i x => Z i x + planarDriftCurrent R U P i (augmentedJointTranslate U x a)) 0 := by
  intro G u p Z
  have hz := div_tiled_z G U P a
  let H := centeredOmittedHeight R U a
  have he : rawDiagonalStream H u = rawDiagonalStream (omittedHeight R a.1) u :=
    rawDiagonalStream_centered R U P a
  rw [drift_stream]
  simp_rw [planarDriftCurrent_translate]
  have hadd : ∀ (V W : Axis → Lattice → ℝ),
      MinimizerDivergence.currentDivergenceData (fun i x => V i x + W i x) 0 =
        backwardDivergence V 0 + backwardDivergence W 0 := by
    intros
    unfold MinimizerDivergence.currentDivergenceData backwardDivergence
    ring
  rw [hadd Z (fun i x => fullStreamData H (forwardGradient u) i x),
    backwardDivergence_fullStreamData_forwardGradient, he]
  change _ = _ + (backwardDivergence Z 0 + _)
  rw [show backwardDivergence Z 0 = backwardDivergence (forwardGradient u) 0 +
    rawHeightForcing (G.toFun a.1) p + rawDiagonalStream (G.toFun a.1) u from hz]
  simp only [planarOmittedForcing, rawHeightForcing, rawDiagonalStream, omittedHeight, G]
  ring

end
end SquareIce.FiniteCell.ShortInterval
