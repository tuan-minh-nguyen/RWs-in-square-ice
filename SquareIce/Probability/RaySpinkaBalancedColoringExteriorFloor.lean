/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaNativeColoringCoupling
import SquareIce.TorusLimit.BalancedPlaneE1

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped BigOperators ENNReal ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.M7

namespace SquareIce.RaySpinka.BalancedColoringExterior

open SquareIce.RaySpinka.LimitCoupling
open SquareIce.RaySpinka.NativeCellCovariance
open SquareIce.RaySpinka.NativeColoringCoupling

noncomputable section

/-- The intended independently shifted law of a balanced full-plane limit. -/
def balancedColoringLaw (E : E1.BalancedPlaneLimit) : ProbabilityMeasure ProperColoring :=
  shiftedColoringLaw E.law

/-- The raw three-colour field law used by `LimitCoupling.ExteriorCoupling`. -/
def rawBalancedColoringLaw (E : E1.BalancedPlaneLimit) :
    ProbabilityMeasure (Lattice → ZMod 3) :=
  (balancedColoringLaw E).map measurable_subtype_coe.aemeasurable

@[simp] theorem balancedColoringLaw_toMeasure (E : E1.BalancedPlaneLimit) :
    (balancedColoringLaw E : Measure ProperColoring) = shiftedColoringLaw E.law := rfl

@[simp] theorem rawBalancedColoringLaw_toMeasure (E : E1.BalancedPlaneLimit) :
    (rawBalancedColoringLaw E : Measure (Lattice → ZMod 3)) =
      Measure.map (Subtype.val : ProperColoring → (Lattice → ZMod 3))
        (balancedColoringLaw E : Measure ProperColoring) := rfl

/-- The canonical proper-colouring law has exactly native marginal `E.model.π`. -/
theorem map_environment_balancedColoringLaw (E : E1.BalancedPlaneLimit) :
    Measure.map environmentOfColoring (balancedColoringLaw E : Measure ProperColoring) =
      E.model.π := by
  exact congrArg ProbabilityMeasure.toMeasure
    (anchoredEnvironmentLaw_shiftedColoringLaw E.law)

/-- Every vertex colour is uniform under the intended balanced colouring. -/
theorem map_color_balancedColoringLaw (E : E1.BalancedPlaneLimit) (x : Lattice) :
    Measure.map (fun c : ProperColoring => c.1 x)
      (balancedColoringLaw E : Measure ProperColoring) = uniformShiftMeasure := by
  calc
    Measure.map (fun c : ProperColoring => c.1 x)
        (balancedColoringLaw E : Measure ProperColoring) =
      Measure.map ((fun c : ProperColoring => c.1 0) ∘ nativeColorTranslate x)
        (balancedColoringLaw E : Measure ProperColoring) := by
      congr 1
      funext c
      simp [nativeColorTranslate]
    _ = Measure.map (fun c : ProperColoring => c.1 0)
        (Measure.map (nativeColorTranslate x)
          (balancedColoringLaw E : Measure ProperColoring)) :=
      (Measure.map_map ((measurable_pi_apply 0).comp measurable_subtype_coe)
        (measurable_nativeColorTranslate x)).symm
    _ = Measure.map (fun c : ProperColoring => c.1 0)
        (balancedColoringLaw E : Measure ProperColoring) := by
      change Measure.map (fun c : ProperColoring => c.1 0)
        (Measure.map (nativeColorTranslate x)
          (shiftedColoringLaw E.law : Measure ProperColoring)) =
        Measure.map (fun c : ProperColoring => c.1 0)
          (shiftedColoringLaw E.law : Measure ProperColoring)
      rw [(measurePreserving_nativeColorTranslate_shiftedColoringLaw E.law x
        (E.model.stationary x)).map_eq]
    _ = uniformShiftMeasure := by
      exact congrArg ProbabilityMeasure.toMeasure
        (originColorLaw_shiftedColoringLaw E.law)

/-- The one-coordinate law after forgetting properness on raw configuration space. -/
theorem map_eval_rawBalancedColoringLaw (E : E1.BalancedPlaneLimit) (x : Lattice) :
    Measure.map (fun f : Lattice → ZMod 3 => f x)
      (rawBalancedColoringLaw E : Measure (Lattice → ZMod 3)) = uniformShiftMeasure := by
  rw [rawBalancedColoringLaw_toMeasure,
    Measure.map_map (measurable_pi_apply x) measurable_subtype_coe]
  exact map_color_balancedColoringLaw E x

end

end SquareIce.RaySpinka.BalancedColoringExterior
