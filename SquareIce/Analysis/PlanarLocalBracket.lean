import SquareIce.Analysis.PlanarLocalGradient
import SquareIce.Analysis.PlanarLocalBracketIncidence
import SquareIce.Probability.FullPlaneWalk

/-! # The residual current and the bracket of the local corrector in Section 6 -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.InfiniteVolume.NativeO3VertexExtension
open SquareIce.InfiniteVolume.NativeO3AdjointExtension

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open SquareIce.FullPlaneWalk
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

variable (G : AugmentedBoundedCovariantFaceField) (U : Rect) (P : Datum2)

/-- We recover the two densities of Proposition 6.12 from the four
incident edges and their weighted cell copies. -/
theorem extended_densities_eq_incident {s : ℝ} (hs : 0 < s)
    (a : Ω × GridOffset U) (x : Lattice) :
    let F := fun g => localGradient U 1 one_pos g P
    let B := fun g => localResidual U 1 one_pos g P
    let d := augmentedLocalVertexValue G U (fun g => canonicalEnergyDensity U g P) a x
    let b := augmentedLocalVertexValue G U (fun g => canonicalDifferenceDensity U g P s) a x
    2 * d = incidentEdgeSum G U (fun g e => F g e ^ 2) a x +
        incidentEdgeSum G U (fun g e => B g e ^ 2) a x ∧
    2 * s * b = incidentEdgeSum G U (fun g e => (F g e - B g e) ^ 2) a x := by
  intro F B d b
  constructor
  · rw [incidentEdgeSum_sq G U F, incidentEdgeSum_sq G U B, ← mul_add]
    exact congrArg (2 * ·) (augmentedLocalVertexValue_add G U
      (fun g => cellProductDensity U (F g) (F g))
      (fun g => cellProductDensity U (B g) (B g)) a x)
  · rw [incidentEdgeSum_sq G U (fun g e => F g e - B g e), mul_assoc]
    apply congrArg (2 * ·)
    unfold b augmentedLocalVertexValue
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    dsimp only [canonicalDifferenceDensity]
    rw [mul_left_comm, ← mul_assoc s, mul_inv_cancel₀ hs.ne', one_mul]
    rfl

/-- The squared residual current on the four incident edges is bounded
pointwise by the normalized difference density, as in (qz). -/
theorem augmented_residual_incident_sq_le {s : ℝ} (hs : 0 < s)
    (a : Ω × GridOffset U) (x : Lattice) :
    let Z := fun i => augmentedResidualZValue G U 1 one_pos P i a
    (∑ i : Axis, (Z i x ^ 2 + Z i (x - step i) ^ 2)) ≤
      2 * s * augmentedLocalVertexValue G U (fun g => canonicalDifferenceDensity U g P s) a x := by
  intro Z
  let D := fun g => localDifference U 1 one_pos g P
  have he (i : Axis) (y : Lattice) :
      Z i y ^ 2 ≤ augmentedLocalEdgeValue G U (fun g e => D g e ^ 2) i a y := by
    unfold Z
    rw [augmentedResidualZValue_eq_glued]
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl | rfl
    · exact augmentedLocalEdgeValue_horizontal_sq_le G U D a y
    · exact augmentedLocalEdgeValue_vertical_sq_le G U D a y
  rw [(extended_densities_eq_incident G U P hs a x).2]
  exact Finset.sum_le_sum (fun i _ => add_le_add (he i x) (he i (x - step i)))

/-- On shared edges the two minimizing fields have identical tangential
component, so squaring commutes with the weighted extension. -/
theorem augmented_localGradient_sq (i : Axis) (a : Ω × GridOffset U) (x : Lattice) :
    augmentedLocalEdgeValue G U (fun g e => localGradient U 1 one_pos g P e ^ 2) i a x =
      tiledGradientData U 1 one_pos P (G.toFun a.1) i a.2 x ^ 2 := by
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl | rfl
  · rw [tiledGradientData_horizontal_current]
    change gluedCellHorizontalData U (fun θ y e =>
        localGradient U 1 one_pos (augmentedCellFaceData G U (a.1, θ) y) P e ^ 2) a.2 x =
      localGradient U 1 one_pos (augmentedCellFaceData G U a x) P (Sum.inl (gridHEdge U a.2 x)) ^ 2
    by_cases hb : localCoordinate a.2.2 x.2 = 0
    · have h₀ := localGradient_horizontal_boundary U 1 one_pos
        (augmentedCellFaceData G U a x) P (gridHEdge U a.2 x) (Or.inl hb)
      have h₁ := localGradient_horizontal_boundary U 1 one_pos
        (augmentedCellFaceData G U a (x - step 1)) P (cellTopHEdge U a.2 x) (Or.inr rfl)
      simp only [gluedCellHorizontalData, hb, if_pos, h₀, h₁]
      simp [coordWeight, gridHEdge, localVertexCoordinate, hb, cellTopHEdge]
      ring
    · simp only [gluedCellHorizontalData, if_neg hb, add_zero,
        show coordWeight U.n (gridHEdge U a.2 x).2 = 1 from
          coordWeight_localVertex_eq_one a.2.2 x.2 hb, one_mul]
  · rw [tiledGradientData_vertical_current]
    change gluedCellVerticalData U (fun θ y e =>
        localGradient U 1 one_pos (augmentedCellFaceData G U (a.1, θ) y) P e ^ 2) a.2 x =
      localGradient U 1 one_pos (augmentedCellFaceData G U a x) P (Sum.inr (gridVEdge U a.2 x)) ^ 2
    by_cases hb : localCoordinate a.2.1 x.1 = 0
    · have h₀ := localGradient_vertical_boundary U 1 one_pos
        (augmentedCellFaceData G U a x) P (gridVEdge U a.2 x) (Or.inl hb)
      have h₁ := localGradient_vertical_boundary U 1 one_pos
        (augmentedCellFaceData G U a (x - step 0)) P (cellRightVEdge U a.2 x) (Or.inr rfl)
      simp only [gluedCellVerticalData, hb, if_pos, h₀, h₁]
      simp [coordWeight, gridVEdge, localVertexCoordinate, hb, cellRightVEdge]
      ring
    · simp only [gluedCellVerticalData, if_neg hb, add_zero,
        show coordWeight U.m (gridVEdge U a.2 x).1 = 1 from
          coordWeight_localVertex_eq_one a.2.1 x.1 hb, one_mul]

/-- The rate-weighted square of the corrected jump, with the backward
field sampled at the initial vertex of the positive edge. -/
def planarBracketDensity (R : ℝ) (U : Rect) (P : Datum2) (a : Ω × GridOffset U)
    (x : Lattice) : ℝ :=
  let F := fun i => tiledGradientData U 1 one_pos P ((planarAugmentedFaceField R).toFun a.1) i a.2
  ∑ i : Axis, (currentForwardRate a.1.1 x i * F i x ^ 2 +
    currentBackwardRate a.1.1 x i * F i (x - step i) ^ 2)

/-- We sum the difference of the two squares with the same incident-cell
weights as in the energy density. -/
def planarBracketError (R : ℝ) (U : Rect) (P : Datum2) (a : Ω × GridOffset U)
    (x : Lattice) : ℝ :=
  let G := planarAugmentedFaceField R
  (incidentEdgeSum G U (fun g e => localGradient U 1 one_pos g P e ^ 2) a x -
    incidentEdgeSum G U (fun g e => localResidual U 1 one_pos g P e ^ 2) a x) / 4

/-- At the planar cutoff we obtain (qbrack) at every lattice vertex,
with the incoming-minus-outgoing divergence. -/
theorem planar_qbrack (R : ℝ) (U : Rect) (P : Datum2) {s : ℝ} (hs : 0 < s)
    (a : Ω × GridOffset U) (x : Lattice) :
    let G := planarAugmentedFaceField R
    let F := fun i => tiledGradientData U 1 one_pos P (G.toFun a.1) i a.2
    let d := augmentedLocalVertexValue G U (fun g => canonicalEnergyDensity U g P) a x
    let b := augmentedLocalVertexValue G U (fun g => canonicalDifferenceDensity U g P s) a x
    planarBracketDensity R U P a x = d / 2 -
      MinimizerDivergence.currentDivergenceData (fun i y => (arrow i a.1.1 y : ℝ) * F i y ^ 2) x / 2 +
        planarBracketError R U P a x ∧
    |planarBracketError R U P a x| ≤ Real.sqrt (s * b * d / 2) := by
  intro G F d b
  let A := fun g => localGradient U 1 one_pos g P
  let B := fun g => localResidual U 1 one_pos g P
  let W := fun (φ : (Face U → ℝ) → EdgeField U) => incidentEdgeSum G U φ a x
  let V := fun (i : Axis) (y : Lattice) => (arrow i a.1.1 y : ℝ) * F i y ^ 2
  obtain ⟨hd, hb⟩ := extended_densities_eq_incident G U P hs a x
  change 2 * d = W (fun g e => A g e ^ 2) + W (fun g e => B g e ^ 2) at hd
  change 2 * s * b = W (fun g e => (A g e - B g e) ^ 2) at hb
  have hε : planarBracketError R U P a x =
      (W (fun g e => A g e ^ 2) - W (fun g e => B g e ^ 2)) / 4 := rfl
  constructor
  · have hsym : planarBracketDensity R U P a x =
        W (fun g e => A g e ^ 2) / 2 - MinimizerDivergence.currentDivergenceData V x / 2 := by
      unfold W A incidentEdgeSum
      simp only [augmented_localGradient_sq, planarBracketDensity, currentForwardRate,
        currentBackwardRate, MinimizerDivergence.currentDivergenceData, V, F, G, Fin.sum_univ_two]
      ring
    change _ = d / 2 - MinimizerDivergence.currentDivergenceData V x / 2 + _
    linarith only [hsym, hd, hε]
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs, hε, div_pow]
    have h := incidentEdgeSum_difference_sq_le G U A B a x
    change (W (fun g e => A g e ^ 2) - W (fun g e => B g e ^ 2)) ^ 2 ≤
      2 * W (fun g e => (A g e - B g e) ^ 2) *
        (W (fun g e => A g e ^ 2) + W (fun g e => B g e ^ 2)) at h
    rw [← hd, ← hb] at h
    linarith only [h]

/-- We translate the phase and grid together with the arrows, including
the field at the other endpoint of each backward edge. -/
theorem planar_bracket_translate (R : ℝ) (U : Rect) (P : Datum2) (z x : Lattice)
    (a : Ω × GridOffset U) :
    planarBracketDensity R U P (augmentedJointTranslate U z a) (x - z) =
      planarBracketDensity R U P a x ∧
    planarBracketError R U P (augmentedJointTranslate U z a) (x - z) =
      planarBracketError R U P a x := by
  have hF (i : Axis) (y : Lattice) :
      tiledGradientData U 1 one_pos P
        ((planarAugmentedFaceField R).toFun (augmentedJointTranslate U z a).1)
        i (augmentedJointTranslate U z a).2 (y - z) =
      tiledGradientData U 1 one_pos P ((planarAugmentedFaceField R).toFun a.1) i a.2 y :=
    augmentedLocalEdgeValue_translate _ U (fun g => localGradient U 1 one_pos g P) i z y a
  have ha (i : Axis) (y : Lattice) :
      arrow i (augmentedJointTranslate U z a).1.1 (y - z) = arrow i a.1.1 y := by
    change arrow i (translate z a.1.1) _ = _
    rw [arrow_translate, sub_add_cancel]
  have hz (i : Axis) : x - z - step i = x - step i - z := by abel
  constructor
  · simp only [planarBracketDensity, currentForwardRate, currentBackwardRate, hz, ha, hF]
  · have he (Φ : (Face U → ℝ) → EdgeField U) :
        incidentEdgeSum (planarAugmentedFaceField R) U Φ (augmentedJointTranslate U z a) (x - z) =
          incidentEdgeSum (planarAugmentedFaceField R) U Φ a x := by
      unfold incidentEdgeSum
      apply Finset.sum_congr rfl
      intro i _
      rw [hz]
      exact congrArg₂ (· + ·) (augmentedLocalEdgeValue_translate _ U Φ i z x a)
        (augmentedLocalEdgeValue_translate _ U Φ i z (x - step i) a)
    exact congrArg (fun t : ℝ => t / 4) (congrArg₂ (· - ·)
      (he (fun g e => localGradient U 1 one_pos g P e ^ 2))
      (he (fun g e => localResidual U 1 one_pos g P e ^ 2)))

end
end SquareIce.FiniteCell.ShortInterval
