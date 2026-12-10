import SquareIce.TorusLimit.SquareIceNativeColoringTranslation
import SquareIce.TorusLimit.BalancedPlaneE1

/-! The shifted colouring law of the balanced infinite-volume arrow limit. -/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact

noncomputable section

namespace E1

/-- Precise full-plane identification with the supplied balanced square-ice
limit: a shift-invariant Ray--Spinka candidate is the native law iff its
anchored ice marginal is the balanced limit. -/
theorem balanced_coloring_identification (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit)
    (μ : ProbabilityMeasure ProperColoring)
    (hshift : ∀ t : ZMod 3,
      Measure.map (colorTranslation t) (μ : Measure ProperColoring) = μ)
    (hanchored : anchoredEnvironmentLaw μ = E.law) :
    μ = shiftedColoringLaw E.law :=
  (eq_shiftedColoringLaw_iff hshift).2 hanchored

/-- The shifted balanced sequence converges to the native independently shifted
colouring law obtained from the same full balanced limit. -/
theorem balanced_shiftedColoring_tendsto (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit) :
    Tendsto (fun k => shiftedColoringLaw (balancedProbability k)) atTop
      (𝓝 (shiftedColoringLaw E.law)) :=
  tendsto_shiftedColoringLaw balancedProbability E.law E.limit

/-- Cylinder-level form of the identification. The hypothesis is precisely the
remaining comparison of anchored Ray--Spinka height cylinders with the balanced
square-ice cylinders; it is not a premise asserting the final colouring law. -/
theorem balanced_coloring_identification_of_height_cylinders
    (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit)
    (μ : ProbabilityMeasure ProperColoring)
    (hshift : ∀ t : ZMod 3,
      Measure.map (colorTranslation t) (μ : Measure ProperColoring) = μ)
    (hcyl : ∀ C ∈ finiteHeightCylinders,
      (anchoredEnvironmentLaw μ : Measure Environment).real C =
        (E.law : Measure Environment).real C) :
    μ = shiftedColoringLaw E.law := by
  apply balanced_coloring_identification E μ hshift
  exact probabilityMeasure_eq_of_finiteHeightCylinder_eq
    (anchoredEnvironmentLaw μ) E.law hcyl

/-- The shifted balanced sequence has at most one full weak limit, namely its
native independently shifted colouring law. -/
theorem balanced_shiftedColoringLaw_unique
    (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit)
    {ν : ProbabilityMeasure ProperColoring}
    (hlim : Tendsto (fun k => shiftedColoringLaw (balancedProbability k)) atTop (𝓝 ν)) :
    ν = shiftedColoringLaw E.law := by
  letI : SecondCountableTopology ProperColoring :=
    TopologicalSpace.secondCountableTopology_induced _ _ (Subtype.val : ProperColoring → _)
  letI : PseudoMetrizableSpace ProperColoring := inferInstance
  exact tendsto_nhds_unique hlim (balanced_shiftedColoring_tendsto E)

/-- Global colour-shift symmetry of the balanced limiting colouring law. -/
theorem measurePreserving_balanced_colorTranslation
    (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit) (t : ZMod 3) :
    MeasurePreserving (colorTranslation t)
      (shiftedColoringLaw E.law : Measure ProperColoring)
      (shiftedColoringLaw E.law : Measure ProperColoring) :=
  measurePreserving_colorTranslation_shiftedColoringLaw E.law t

/-- Native lattice-translation symmetry of the same balanced limiting law. -/
theorem measurePreserving_balanced_nativeColorTranslate
    (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit) (z : Lattice) :
    MeasurePreserving (nativeColorTranslate z)
      (shiftedColoringLaw E.law : Measure ProperColoring)
      (shiftedColoringLaw E.law : Measure ProperColoring) := by
  exact measurePreserving_nativeColorTranslate_shiftedColoringLaw E.law z
    (E.model.stationary z)

end E1

end

end SquareIce.TorusLimit.M7
