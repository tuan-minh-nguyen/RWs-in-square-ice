import SquareIce.Components.Heights.ComponentNormalizedGlobalGradient
import SquareIce.Probability.JumpMoments.QuarticStatistics

/-!
# Pointwise changing-cell statistics for normalized dyadic bands

The one-copy normalized dyadic bands are bounded covariant fields, but their
whole-function range need not be finite. This module uses the existing
`BoundedCovariantFaceField` interface, which makes no false finite-range
assertion. It restricts the literal changing family to a cell and applies the
proved constant-competitor estimate to the *actual minimizing gradient* of
that changing field.

The conclusions are deterministic at every environment and grid offset. No
integrated cell-moment series, Moser iteration, `qhtail`, or QIP input is
asserted. The almost-sure component-finiteness parameter remains exactly the
one used to construct the existing dyadic bands.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.ComponentNormalized

open SquareIce Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection.GridTranspose

noncomputable section

/-- Erase the checkerboard label without discarding odd-translation
covariance: the phase read at `x` is the parity of `x` itself. -/
noncomputable def toBoundedCovariantFaceField
    (F : SaturatedActualPhase.BoundedCovariantPhaseFaceField) :
    BoundedCovariantFaceField where
  toFun ω x := F.toFun (phaseIncrement x) ω x
  measurable_toFun := fun x => F.measurable_toFun (phaseIncrement x) x
  bound := F.bound
  norm_le := fun ω x => F.norm_le (phaseIncrement x) ω x
  covariant := by
    intro z ω x
    have h := F.covariant (phaseIncrement (x + z)) z ω x
    have hphase : phaseIncrement (x + z) + phaseIncrement z = phaseIncrement x := by
      calc
        phaseIncrement (x + z) + phaseIncrement z =
            phaseIncrement x + (2 : Phase) * phaseIncrement z := by
          rw [phaseIncrement_add]
          ring
        _ = phaseIncrement x := by
          rw [show (2 : Phase) = 0 by decide]
          simp
    rw [hphase] at h
    exact h

@[simp] theorem toBoundedCovariantFaceField_apply
    (F : SaturatedActualPhase.BoundedCovariantPhaseFaceField)
    (ω : Environment) (x : Lattice) :
    (toBoundedCovariantFaceField F).toFun ω x =
      F.toFun (phaseIncrement x) ω x := rfl

/-- Local cell data for a bounded covariant field, paralleling the old
finite-range construction without assuming finite range in function space. -/
def boundedCovariantCellFaceData (G : BoundedCovariantFaceField)
    (U : Rect) (a : Environment × GridOffset U) (x : Lattice) : Rect.Face U → ℝ :=
  cellFaceData U a.2 x (G.toFun a.1)

lemma boundedCovariantCellFaceData_toFun (G : BoundedCovariantFaceField)
    (U : Rect) (a : Environment × GridOffset U) (x : Lattice) (f : Rect.Face U) :
    boundedCovariantCellFaceData G U a x f =
      G.toFun a.1 (cellAnchor U a.2 x + ((f.1.val : ℤ), (f.2.val : ℤ))) := rfl

/-- Finite-dimensional cell data at a fixed grid offset are measurable using
only measurability at individual faces. -/
theorem measurable_boundedCovariantCellFaceData_fixedOffset
    (G : BoundedCovariantFaceField) (U : Rect) (θ : GridOffset U) (x : Lattice) :
    Measurable (fun ω : Environment => boundedCovariantCellFaceData G U (ω, θ) x) := by
  apply measurable_pi_lambda
  intro f
  change Measurable (fun ω : Environment =>
    G.toFun ω (cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ))))
  exact G.measurable_toFun _

/-- The same numerical bound holds after restriction to every cell. -/
theorem abs_boundedCovariantCellFaceData_le (G : BoundedCovariantFaceField)
    (U : Rect) (a : Environment × GridOffset U) (x : Lattice) (f : Rect.Face U) :
    |boundedCovariantCellFaceData G U a x f| ≤ G.bound := by
  simpa only [Real.norm_eq_abs, boundedCovariantCellFaceData_toFun] using
    G.norm_le a.1 (cellAnchor U a.2 x + ((f.1.val : ℤ), (f.2.val : ℤ)))

/-- Cell restriction respects joint environment/grid translation. -/
theorem boundedCovariantCellFaceData_translate (G : BoundedCovariantFaceField)
    (U : Rect) (z x : Lattice) (a : Environment × GridOffset U) :
    boundedCovariantCellFaceData G U (jointTranslate U z a) (x - z) =
      boundedCovariantCellFaceData G U a x := by
  rcases a with ⟨ω, θ⟩
  funext f
  change G.toFun (translate z ω)
      (cellAnchor U (θ - offsetCast U z) (x - z) +
        ((f.1.val : ℤ), (f.2.val : ℤ))) = _
  rw [G.covariant]
  have ha := cellAnchor_translate U θ x z
  rw [add_right_comm, ha]
  rfl

/-- **Pointwise changing-cell quartic minimizer bound.** The minimizing
field is computed from the supplied bounded covariant cell data themselves;
there is no finite-range or finite-support premise. -/
theorem fourthEnergy_boundedCovariantCellData_at_one_le_fifty_sq
    (G : BoundedCovariantFaceField) (U : Rect)
    (a : Environment × GridOffset U) (i : Axis) (s : ℝ)
    (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s) :
    Rect.fourthEnergy U (localGradient U 1 one_pos
      (boundedCovariantCellFaceData G U a 0)
      (FullPlaneWalk.coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))) ≤
        50 * Rect.area U * s ^ 4 := by
  exact InfiniteVolume.StationaryCellTrial.fourthEnergy_coordinateDatum_at_one_le_fifty_sq
    U (boundedCovariantCellFaceData G U a 0) i s G.bound
    (abs_boundedCovariantCellFaceData_le G U a 0) hs hsC

/-- The literal one-copy normalized `n`-th dyadic band as bounded covariant
scalar face data. -/
noncomputable def dyadicNormalizedFaceField (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) :
    BoundedCovariantFaceField :=
  toBoundedCovariantFaceField (dyadicNormalizedPhaseField D hfinite n)

@[simp] theorem dyadicNormalizedFaceField_apply (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ)
    (ω : Environment) (x : Lattice) :
    (dyadicNormalizedFaceField D hfinite n).toFun ω x =
      normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n)
        (phaseIncrement x) x ω := rfl

/-- At the origin the scalar field is exactly the existing normalized value
of the literal dyadic band. -/
theorem dyadicNormalizedFaceField_zero (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ)
    (ω : Environment) :
    (dyadicNormalizedFaceField D hfinite n).toFun ω 0 =
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) 0 ω := by
  simp

@[simp] theorem dyadicNormalizedFaceField_bound (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) :
    (dyadicNormalizedFaceField D hfinite n).bound =
      (AEActualBandData.dyadicBand D hfinite n).sameScaleValueBound := rfl

/-- Canonical admissible source amplitude for the `n`-th actual band. -/
noncomputable def dyadicCellAmplitude (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) : ℝ :=
  max 1 (2 * (AEActualBandData.dyadicBand D hfinite n).sameScaleValueBound)

lemma one_le_dyadicCellAmplitude (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) :
    1 ≤ dyadicCellAmplitude D hfinite n := by
  exact le_max_left _ _

lemma two_mul_bound_le_dyadicCellAmplitude (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) :
    2 * (dyadicNormalizedFaceField D hfinite n).bound ≤
      dyadicCellAmplitude D hfinite n := by
  rw [dyadicNormalizedFaceField_bound]
  exact le_max_right _ _

/-- Every environment and offset of every literal normalized dyadic band has
the quartic bound for its actual local minimizing field. -/
theorem fourthEnergy_dyadicNormalizedCellData_at_one_le_fifty_sq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ)
    (U : Rect) (a : Environment × GridOffset U) (i : Axis) (s : ℝ)
    (hs : 1 ≤ s)
    (hsC : 2 * (AEActualBandData.dyadicBand D hfinite n).sameScaleValueBound ≤ s) :
    Rect.fourthEnergy U (localGradient U 1 one_pos
      (boundedCovariantCellFaceData (dyadicNormalizedFaceField D hfinite n) U a 0)
      (FullPlaneWalk.coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))) ≤
        50 * Rect.area U * s ^ 4 := by
  apply fourthEnergy_boundedCovariantCellData_at_one_le_fifty_sq
  · exact hs
  · simpa only [dyadicNormalizedFaceField_bound] using hsC

/-- The same estimate at the canonical amplitude associated to the actual
band, with no extra source-size hypothesis. -/
theorem fourthEnergy_dyadicNormalizedCellData_canonicalAmplitude
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ)
    (U : Rect) (a : Environment × GridOffset U) (i : Axis) :
    Rect.fourthEnergy U (localGradient U 1 one_pos
      (boundedCovariantCellFaceData (dyadicNormalizedFaceField D hfinite n) U a 0)
      (FullPlaneWalk.coordinateDatum i
        (dyadicCellAmplitude D hfinite n • EuclideanSpace.single i (1 : ℝ)))) ≤
        50 * Rect.area U * (dyadicCellAmplitude D hfinite n) ^ 4 := by
  exact fourthEnergy_boundedCovariantCellData_at_one_le_fifty_sq
    (dyadicNormalizedFaceField D hfinite n) U a i
    (dyadicCellAmplitude D hfinite n)
    (one_le_dyadicCellAmplitude D hfinite n)
    (two_mul_bound_le_dyadicCellAmplitude D hfinite n)

/-- Square-cell form with the literal area `N²`. -/
theorem fourthEnergy_dyadicNormalizedSquareCell_canonicalAmplitude
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n N : ℕ) (hN : 0 < N)
    (a : Environment × GridOffset (squareRect N hN)) (i : Axis) :
    Rect.fourthEnergy (squareRect N hN) (localGradient (squareRect N hN)
      1 one_pos
      (boundedCovariantCellFaceData (dyadicNormalizedFaceField D hfinite n)
        (squareRect N hN) a 0)
      (FullPlaneWalk.coordinateDatum i
        (dyadicCellAmplitude D hfinite n • EuclideanSpace.single i (1 : ℝ)))) ≤
        50 * (N : ℝ) ^ 2 * (dyadicCellAmplitude D hfinite n) ^ 4 := by
  rw [← FullPlaneWalk.area_squareRect N hN]
  exact fourthEnergy_dyadicNormalizedCellData_canonicalAmplitude D hfinite n
    (squareRect N hN) a i

end
end SquareIce.ComponentBandBridge.ComponentNormalized
