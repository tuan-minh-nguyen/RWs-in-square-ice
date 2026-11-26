import SquareIce.Probability.QuenchedJ1StrongCorrectorRemoval
import SquareIce.Probability.CadlagFiniteJumpTimeChange

/-!
# Measurable finite-knot corrections to the actual scaled path

The generic strong-corrector theorem is tested on the literal square-ice path
and a finite-knot/finite-valued càdlàg path whose knot and value data are
measurable. The client proves strong measurability of the exact `j1Dist`
correction integrand and null-measurability of its exceedance event. It makes
no claim that the correction is small or that the finite-knot paths converge
to Brownian motion.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume

noncomputable section

/-- The exact bounded-`J₁` correction between a literal scaled square-ice path
and a measurable finite-knot path is strongly measurable on the quenched
clock/skeleton law. No second-countability theorem for the whole path space is
used. -/
theorem stronglyMeasurable_j1Dist_scaledSquareIcePath_finiteJumpPath
    (sbar : ℝ → ℝ) (ω : Environment) (start : Lattice)
    {U : ℝ≥0} (T : ℝ≥0) {K : ℕ}
    (s : (RateTwoClockSpace × (ℕ → Choice)) → OrderedJumpKnots U K)
    (v : (RateTwoClockSpace × (ℕ → Choice)) →
      Fin (K + 1) → WithLp 2 (ℝ × ℝ))
    (hs : Measurable s) (hv : Measurable v) :
    AEStronglyMeasurable (fun z => j1Dist
      (scaledSquareIcePath U T (paperSpatialScale sbar T) start z)
      (finiteJumpPath (s z) (v z))) (independentQuenchedLaw ω start) := by
  let _ : PseudoMetricSpace (CadlagInterval U (WithLp 2 (ℝ × ℝ))) :=
    PseudoEMetricSpace.toPseudoMetricSpace
      (fun x y => ne_top_of_le_ne_top (by simp) (j1EDist_le_one x y))
  exact ((stronglyMeasurable_scaledSquareIcePath U T
    (paperSpatialScale sbar T) start).dist
      (stronglyMeasurable_finiteJumpPath hs hv)).aestronglyMeasurable

/-- The bad event in the actual correction-distance estimate is
null-measurable for every threshold. In particular, its measure and the
corresponding restricted integrals in the Slutsky proof are well-defined on
this genuine finite-knot/raw-square-ice pair. -/
theorem nullMeasurableSet_scaledSquareIcePath_finiteJumpPath_correction
    (sbar : ℝ → ℝ) (ω : Environment) (start : Lattice)
    {U : ℝ≥0} (T : ℝ≥0) {K : ℕ}
    (s : (RateTwoClockSpace × (ℕ → Choice)) → OrderedJumpKnots U K)
    (v : (RateTwoClockSpace × (ℕ → Choice)) →
      Fin (K + 1) → WithLp 2 (ℝ × ℝ))
    (hs : Measurable s) (hv : Measurable v) (ε : ℝ) :
    NullMeasurableSet
      {z | ε ≤ j1Dist
        (scaledSquareIcePath U T (paperSpatialScale sbar T) start z)
        (finiteJumpPath (s z) (v z))}
      (independentQuenchedLaw ω start) := by
  apply nullMeasurableSet_le aemeasurable_const
  exact (stronglyMeasurable_j1Dist_scaledSquareIcePath_finiteJumpPath
    sbar ω start T s v hs hv).aemeasurable

end
end SquareIce.FullPlaneWalk.QuenchedJ1
