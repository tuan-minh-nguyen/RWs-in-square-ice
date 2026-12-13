import SquareIce.InfiniteVolume.NativeBoundedCumulativeCutoffBridge
import SquareIce.Analysis.HeightSpectrum.CumulativeSpectralGradient

/-!
# Native cumulative cutoff dictionary on the checkerboard-phase action

The scalar four-face promotion cannot change the covariance of its unphased
input.  The alternative implemented by the manuscript is to retain the phase
coordinate.  Here every finite path is translated by the same checkerboard
anchor as the environment, and the literal cumulative phase field has the
corresponding exact endpoint identity.  The three native paths and all
finite-component quantifiers are retained.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativeSpectralGradient
open SquareIce.ComponentTranslation

noncomputable section

/-- Translate an actual finite nearest-neighbour component path, including its
endpoint types and every retained adjacency proof. -/
def nativeShiftPath {u v : Lattice} (z : Lattice) :
    ComponentFacePath u v → ComponentFacePath (u + z) (v + z)
  | .refl _ => .refl _
  | .tail p h => .tail (nativeShiftPath z p) (adjacent_add z h)

@[simp] theorem nativeShiftPath_refl (z u : Lattice) :
    nativeShiftPath z (ComponentFacePath.refl u) = .refl (u + z) := rfl

@[simp] theorem nativeShiftPath_tail {u v w : Lattice} (z : Lattice)
    (p : ComponentFacePath u v) (h : Adjacent v w) :
    nativeShiftPath z (.tail p h) =
      .tail (nativeShiftPath z p) (adjacent_add z h) := rfl

/-- Pull a path back to the coordinate system of its checkerboard anchor. -/
def phaseAnchoredPath (σ : Phase) {u v : Lattice}
    (p : ComponentFacePath u v) :
    ComponentFacePath (u + -phaseAnchor σ) (v + -phaseAnchor σ) :=
  nativeShiftPath (-phaseAnchor σ) p

/-- Explicit negative-`x` path used at phase one.  Its source and target are
`-e₀` and `(-2,0)`, not the origin and `-e₀` of the unshifted native path. -/
def phaseOneAnchoredNegXPath : ComponentFacePath ((-1, 0) : Lattice) ((-2, 0) : Lattice) := by
  simpa [phaseAnchoredPath, phaseOneAnchor, step] using
    (phaseAnchoredPath (1 : Phase) nativeNegXPath)

/-- A fixed-phase path sum: both the environment and every path vertex are
translated by the phase anchor.  No unshifted path sum is identified with it. -/
noncomputable def cumulativePhasePathSum
    (_D : StationaryModel) (N : ℕ) (σ : Phase) (ω : Environment)
    {u v : Lattice} (p : ComponentFacePath u v) : ℝ :=
  cumulativeNormalizedPathSum N (translate (phaseAnchor σ) ω)
    (phaseAnchoredPath σ p)

/-- Exact arbitrary-path endpoint identity for the native cumulative phase
field.  The common finite-component event is pulled back through precisely the
same stationary anchor translation as in `cumulativePhasePathSum`. -/
theorem cumulativePhaseValue_sub_eq_cumulativePhasePathSum
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) {u v : Lattice} (p : ComponentFacePath u v) :
    ∀ᵐ ω ∂D.π,
      cumulativePhaseValue D hfinite N σ v ω -
        cumulativePhaseValue D hfinite N σ u ω =
          cumulativePhasePathSum D N σ ω p := by
  have hfin : ∀ᵐ ω ∂D.π, ∀ seed : OddFaceIndex,
      FiniteComponentAt seed.1 (translate (phaseAnchor σ) ω) :=
    D.ae_translate (phaseAnchor σ) (ae_all_iff.mpr hfinite)
  filter_upwards [hfin] with ω hω
  induction p with
  | refl =>
      simp [cumulativePhaseValue, cumulativePhasePathSum, phaseAnchoredPath,
        nativeShiftPath]
  | tail p huv ih =>
      have hstep := cumulativePhaseValue_sub_eq_cumulativeFaceGradient
        D hfinite N σ huv ω hω
      simp only [sub_eq_add_neg] at hstep
      simp only [cumulativePhasePathSum, phaseAnchoredPath, nativeShiftPath,
        cumulativeNormalizedPathSum] at ih ⊢
      rw [← ih, ← hstep]
      ring

/-- At phase zero the anchored path sum is literally the original unphased
cumulative sum. -/
theorem cumulativePhasePathSum_zero
    (D : StationaryModel) (N : ℕ) (ω : Environment)
    {u v : Lattice} (p : ComponentFacePath u v) :
    cumulativePhasePathSum D N 0 ω p = cumulativeNormalizedPathSum N ω p := by
  unfold cumulativePhasePathSum phaseAnchoredPath
  induction p with
  | refl => simp [nativeShiftPath]
  | tail p h ih =>
      simp only [nativeShiftPath, cumulativeNormalizedPathSum] at ih ⊢
      rw [ih]
      simp [phaseAnchor_zero]

/-- Consequently every original unphased path identity is retained at phase
zero, while phase one uses the nontrivial anchor shift. -/
theorem cumulativePhaseValue_zero_sub_eq_unphasedPathSum
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) {u v : Lattice} (p : ComponentFacePath u v) :
    ∀ᵐ ω ∂D.π,
      (cumulativeNormalizedPhaseField D hfinite N).toFun 0 ω v -
        (cumulativeNormalizedPhaseField D hfinite N).toFun 0 ω u =
          cumulativeNormalizedPathSum N ω p := by
  filter_upwards [cumulativePhaseValue_sub_eq_cumulativePhasePathSum
    D hfinite N 0 p] with ω hω
  change cumulativePhaseValue D hfinite N 0 v ω -
    cumulativePhaseValue D hfinite N 0 u ω = _
  rw [hω, cumulativePhasePathSum_zero]

/-- The phase-indexed replacement for the three-path scalar dictionary.  Its
paths are the actual global paths; `cumulativePhasePathSum` performs the
mandatory anchor shift internally. -/
structure PhaseCumulativeCutoffDictionary
    (D : StationaryModel) (F : BoundedCovariantPhaseFaceField) (N : ℕ) where
  negYPath : ComponentFacePath 0 (-step 1)
  negXPath : ComponentFacePath 0 (-step 0)
  negDiagonalPath : ComponentFacePath 0 (-(step 0 + step 1))
  negY_gradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
    F.toFun σ ω (-step 1) - F.toFun σ ω 0 =
      cumulativePhasePathSum D N σ ω negYPath
  negX_gradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
    F.toFun σ ω (-step 0) - F.toFun σ ω 0 =
      cumulativePhasePathSum D N σ ω negXPath
  negDiagonal_gradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
    F.toFun σ ω (-(step 0 + step 1)) - F.toFun σ ω 0 =
      cumulativePhasePathSum D N σ ω negDiagonalPath

/-- The literal native finite dyadic sum supplies the phase dictionary on both
checkerboard sectors. -/
noncomputable def nativePhaseCumulativeCutoffDictionary
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) :
    PhaseCumulativeCutoffDictionary D (cumulativeNormalizedPhaseField D hfinite N) N where
  negYPath := nativeNegYPath
  negXPath := nativeNegXPath
  negDiagonalPath := nativeNegDiagonalPath
  negY_gradient σ := by
    simpa only [cumulativePhaseValue] using
      cumulativePhaseValue_sub_eq_cumulativePhasePathSum
        D hfinite N σ nativeNegYPath
  negX_gradient σ := by
    simpa only [cumulativePhaseValue] using
      cumulativePhaseValue_sub_eq_cumulativePhasePathSum
        D hfinite N σ nativeNegXPath
  negDiagonal_gradient σ := by
    simpa only [cumulativePhaseValue] using
      cumulativePhaseValue_sub_eq_cumulativePhasePathSum
        D hfinite N σ nativeNegDiagonalPath

/-- Phase zero really is the original unphased finite dyadic field, pointwise
at every environment and face. -/
theorem cumulativeNormalizedPhaseField_zero_eq_unphased
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (ω : Environment) (x : Lattice) :
    (cumulativeNormalizedPhaseField D hfinite N).toFun 0 ω x =
      (cumulativeUnphasedFaceField D hfinite N).toFun ω x := by
  change (∑ n ∈ Finset.range (N + 1),
      normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) 0 x ω) = _
  simp only [normalizedPhaseValue_zero, cumulativeUnphasedFaceField_apply]

/-- The four scalar agreements all hold pointwise on phase zero.  Odd-face
covariance has not been inferred from them: full covariance belongs to the
phase-indexed field and changes the phase under an odd translation. -/
theorem native_zeroPhase_fourFace_agreement
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (ω : Environment) :
    (cumulativeNormalizedPhaseField D hfinite N).toFun 0 ω 0 =
        (cumulativeUnphasedFaceField D hfinite N).toFun ω 0 ∧
    (cumulativeNormalizedPhaseField D hfinite N).toFun 0 ω (-step 1) =
        (cumulativeUnphasedFaceField D hfinite N).toFun ω (-step 1) ∧
    (cumulativeNormalizedPhaseField D hfinite N).toFun 0 ω (-step 0) =
        (cumulativeUnphasedFaceField D hfinite N).toFun ω (-step 0) ∧
    (cumulativeNormalizedPhaseField D hfinite N).toFun 0 ω (-(step 0 + step 1)) =
        (cumulativeUnphasedFaceField D hfinite N).toFun ω (-(step 0 + step 1)) := by
  exact ⟨cumulativeNormalizedPhaseField_zero_eq_unphased D hfinite N ω 0,
    cumulativeNormalizedPhaseField_zero_eq_unphased D hfinite N ω (-step 1),
    cumulativeNormalizedPhaseField_zero_eq_unphased D hfinite N ω (-step 0),
    cumulativeNormalizedPhaseField_zero_eq_unphased D hfinite N ω (-(step 0 + step 1))⟩

/-- Explicit full covariance retained by the phase dictionary. -/
theorem cumulativeNormalizedPhaseField_covariant
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (z x : Lattice) (ω : Environment) :
    (cumulativeNormalizedPhaseField D hfinite N).toFun
        (σ + phaseIncrement z) (translate z ω) x =
      (cumulativeNormalizedPhaseField D hfinite N).toFun σ ω (x + z) :=
  (cumulativeNormalizedPhaseField D hfinite N).covariant σ z ω x

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
