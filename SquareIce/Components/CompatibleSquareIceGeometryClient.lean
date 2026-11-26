import SquareIce.Components.CompatibleSquareIceGeometry

/-!
# Direct clients of the bounded compatible-model geometry

These tests use the same conditional E1/E5 inputs as the principal module.
They exercise the dependent path constructor, a genuine order-two radius
moment, and the fixed-scale downstream normalization.  They do not inhabit
E1 or E5 and do not assert full O1.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.CompatibleO1.Client

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized
open SquareIce.TorusLimit E1

noncomputable section

/-- A two-edge nearest-neighbour path reconstructs by exactly two global
one-copy gradient terms on the common event supplied by the principal
package. -/
theorem ae_twoStep_height_reconstruction (E : BalancedPlaneLimit)
    (seed : Lattice) (hseed : OddFace seed) (C β : ℝ) (hβ : 0 < β)
    (htail : ∀ L : ℝ, 64 ≤ L → E.model.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) :
    ∀ᵐ ω ∂E.model.π, ∀ {u v w : Lattice}
      (_huv : Adjacent u v) (_hvw : Adjacent v w),
      ((normalizedHeight ω w - normalizedHeight ω u : ℤ) : ℝ) =
        globalNormalizedGradient u v ω + globalNormalizedGradient v w ω := by
  filter_upwards [ae_balancedPlane_simultaneous_oneCopy
    E seed hseed C β hβ htail] with ω hω
  intro u v w huv hvw
  have hp := hω.2.1 (ComponentFacePath.tail
    (ComponentFacePath.tail (ComponentFacePath.refl u) huv) hvw)
  simpa only [globalNormalizedPathSum, globalNormalizedPathSum_refl,
    zero_add] using hp

/-- The order-two case of the literal uncapped component-radius moment on
the same full-plane law. -/
theorem balancedPlane_secondRadiusMoment_le (E : BalancedPlaneLimit)
    (seed : Lattice) (hseed : OddFace seed) (C β : ℝ) (hC : 0 ≤ C)
    (hβ : 2 < β)
    (htail : ∀ L : ℝ, 64 ≤ L → E.model.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) (i : OddFaceIndex) :
    (∫⁻ ω, (componentRadiusTop (normalizedHeight ω) i.1) ^ (2 : ℕ) ∂E.model.π) ≤
      ENNReal.ofReal (componentRadiusMomentBound C β 2) := by
  exact balancedPlane_radiusMoment_le E seed hseed C β hC 2 (by omega)
    (by exact_mod_cast hβ) htail i

/-- A genuine fixed-scale full-process numerical specialization at band zero,
unit cell, mass `1/2`, initial vertex zero and time one. -/
theorem balancedPlane_fixedScale_numeric_client (E : BalancedPlaneLimit)
    (seed : Lattice) (hseed : OddFace seed) (C β : ℝ) (hβ : 0 < β)
    (htail : ∀ L : ℝ, 64 ≤ L → E.model.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) :
    let hfinite := singleTailFiniteComponents E seed hseed C β hβ htail
    FullPlaneWalk.fullPlaneAnnealedCorrectedFourthJumpMoment E.model
      (FullPlaneWalk.boundedCovariantTiledTrialVector E.model
        (ComponentNormalized.dyadicNormalizedFaceField E.model hfinite 0)
        (CelisoReflection.GridTranspose.squareRect 1 (by omega))
        (1 / 2 : ℝ) (by norm_num)
        (FullPlaneWalk.coordinateDatum 0
          (ComponentNormalized.dyadicCellAmplitude E.model hfinite 0 •
            EuclideanSpace.single 0 (1 : ℝ)))
        (FullPlaneWalk.coordinateDatum 1
          (ComponentNormalized.dyadicCellAmplitude E.model hfinite 0 •
            EuclideanSpace.single 1 (1 : ℝ)))) 0 1 ≤
      12800 * TorusWalk.timeCut 1 *
        ComponentNormalized.dyadicCellAmplitude E.model hfinite 0 ^ 4 := by
  dsimp only
  have h := balancedPlane_dyadic_smallMass_fixedScale E seed hseed C β hβ htail
    0 1 (by omega) (1 / 2 : ℝ) (by norm_num) (by norm_num) 0 1
  norm_num at h ⊢
  convert h using 1
  ring

end

end SquareIce.ComponentBandBridge.CompatibleO1.Client
