import SquareIce.TorusLimit.SquareIceNativeColoringTransferM7

/-!
# Independent client for the full-plane square-ice colouring dictionary

These examples deliberately use the independent-fibre decomposition, the
uniform colour fibre, translation covariance, and the balanced fixed-cylinder
identification rather than merely importing the module.
-/

open scoped ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact

noncomputable section

example (μ : ProbabilityMeasure ProperColoring)
    (hshift : ∀ t : ZMod 3,
      Measure.map (colorTranslation t) (μ : Measure ProperColoring) = μ) :
    shiftedColoringLaw (anchoredEnvironmentLaw μ) = μ := by
  exact shiftedColoringLaw_anchoredEnvironmentLaw μ hshift

example (μ : ProbabilityMeasure ProperColoring)
    (hshift : ∀ t : ZMod 3,
      Measure.map (colorTranslation t) (μ : Measure ProperColoring) = μ) :
    originColorLaw μ = uniformShiftProbability := by
  exact originColorLaw_eq_uniform μ hshift

example (π : ProbabilityMeasure Environment) :
    anchoredEnvironmentLaw (shiftedColoringLaw π) = π := by
  exact anchoredEnvironmentLaw_shiftedColoringLaw π

example (π : ProbabilityMeasure Environment) (z : Lattice)
    (hstat : MeasurePreserving (translate z) (π : Measure Environment) π) :
    MeasurePreserving (nativeColorTranslate z)
      (shiftedColoringLaw π : Measure ProperColoring) (shiftedColoringLaw π) := by
  exact measurePreserving_nativeColorTranslate_shiftedColoringLaw π z hstat

example (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit)
    (μ : ProbabilityMeasure ProperColoring)
    (hshift : ∀ t : ZMod 3,
      Measure.map (colorTranslation t) (μ : Measure ProperColoring) = μ)
    (hcyl : ∀ C ∈ finiteHeightCylinders,
      (anchoredEnvironmentLaw μ : Measure Environment).real C =
        (E.law : Measure Environment).real C) :
    μ = shiftedColoringLaw E.law := by
  exact M7.E1.balanced_coloring_identification_of_height_cylinders E μ hshift hcyl

example (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit) (z : Lattice) :
    MeasurePreserving (nativeColorTranslate z)
      (shiftedColoringLaw E.law : Measure ProperColoring)
      (shiftedColoringLaw E.law : Measure ProperColoring) := by
  exact M7.E1.measurePreserving_balanced_nativeColorTranslate E z

end

end SquareIce.TorusLimit.M7
