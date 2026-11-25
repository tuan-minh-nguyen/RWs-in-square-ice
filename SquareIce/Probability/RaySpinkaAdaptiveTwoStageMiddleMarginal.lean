import SquareIce.Probability.RaySpinkaAdaptiveTwoStageMarginal

/-!
# The newly resampled middle marginal of two-stage adaptive exploration

The second resampling step preserves the retained pair, but its newly sampled
coordinate has its own exact marginal.  If the retained input is the product
of the uniform first law and an arbitrary second law, forgetting the retained
first coordinate recovers the original one-stage adaptive exterior coupling.
Consequently second-stage stopping compatibility makes the middle law uniform
and makes the middle/third pair independent, without making the retained first
and middle coordinates independent.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

variable {V W H K : Type*} [Fintype V] [Fintype W] [Fintype K]

/-- Forgetting the retained first coordinate of a second-stage product input
recovers the original one-stage adaptive exterior coupling.  No stopping
compatibility is needed for this literal kernel identity. -/
theorem adaptiveExteriorSecondStage_map_middle_third_independent
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : H → K → V) (τ : Coloring M → H)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N)) :
    (adaptiveExteriorSecondStage
      (independentColoringCoupling (PMF.uniformOfFintype (Coloring M)) ν) ι τ).map
        (fun z => (z.2.1, z.2.2)) =
      adaptiveExteriorIndependentCoupling M N ι τ ν := by
  classical
  simp only [adaptiveExteriorSecondStage, independentColoringCoupling,
    adaptiveExteriorIndependentCoupling, PMF.bind_bind, PMF.map_bind, PMF.bind_map,
    PMF.map_comp, Function.comp_def]
  congr 1
  funext a
  simp only [PMF.map, Function.comp_def]
  exact PMF.bind_comm ν
    (fiberResamplingLaw M (ι (τ a)) (observedPattern M (ι (τ a)) a))
    (fun d c => PMF.pure (c, d))

/-- The middle and untouched third coordinates of the complete two-stage law
have exactly the old one-stage law for the second observation rule. -/
theorem adaptiveExteriorTwoStageIndependentCoupling_map_middle_third
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι₁ : H → K → V) (τ₁ : Coloring M → H)
    (ι₂ : H → K → V) (τ₂ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ₁ : AdaptiveObservationRule ι₁ τ₁)
    (ν : PMF (Coloring N)) :
    (adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν).map
        (fun z => (z.2.1, z.2.2)) =
      adaptiveExteriorIndependentCoupling M N ι₂ τ₂ ν := by
  rw [adaptiveExteriorTwoStageIndependentCoupling,
    adaptiveExteriorIndependentCoupling_eq_independent M N ι₁ τ₁ hτ₁,
    adaptiveExteriorSecondStage_map_middle_third_independent]

/-- With both stopping rules compatible, the middle/third pair is the product
of the uniform first-colouring law and the supplied retained law `ν`. -/
theorem adaptiveExteriorTwoStageIndependentCoupling_map_middle_third_independent
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι₁ : H → K → V) (τ₁ : Coloring M → H)
    (ι₂ : H → K → V) (τ₂ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ₁ : AdaptiveObservationRule ι₁ τ₁)
    (hτ₂ : AdaptiveObservationRule ι₂ τ₂) (ν : PMF (Coloring N)) :
    (adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν).map
        (fun z => (z.2.1, z.2.2)) =
      independentColoringCoupling (PMF.uniformOfFintype (Coloring M)) ν := by
  rw [adaptiveExteriorTwoStageIndependentCoupling_map_middle_third
    M N ι₁ τ₁ ι₂ τ₂ hτ₁,
    adaptiveExteriorIndependentCoupling_eq_independent M N ι₂ τ₂ hτ₂]

/-- The newly resampled middle marginal equals the retained first marginal,
namely the original uniform law. -/
@[simp] theorem adaptiveExteriorTwoStageIndependentCoupling_map_middle
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι₁ : H → K → V) (τ₁ : Coloring M → H)
    (ι₂ : H → K → V) (τ₂ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ₁ : AdaptiveObservationRule ι₁ τ₁)
    (hτ₂ : AdaptiveObservationRule ι₂ τ₂) (ν : PMF (Coloring N)) :
    (adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν).map
        (fun z => z.2.1) = PMF.uniformOfFintype (Coloring M) := by
  calc
    _ = ((adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν).map
        (fun z => (z.2.1, z.2.2))).map Prod.fst := by
      rw [PMF.map_comp]
      rfl
    _ = _ := by rw [adaptiveExteriorTwoStageIndependentCoupling_map_middle_third_independent
      M N ι₁ τ₁ ι₂ τ₂ hτ₁ hτ₂, independentColoringCoupling_fst]

/-- Exact point masses of the independent middle/third projection. -/
theorem adaptiveExteriorTwoStageIndependentCoupling_middle_third_apply
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι₁ : H → K → V) (τ₁ : Coloring M → H)
    (ι₂ : H → K → V) (τ₂ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ₁ : AdaptiveObservationRule ι₁ τ₁)
    (hτ₂ : AdaptiveObservationRule ι₂ τ₂) (ν : PMF (Coloring N))
    (b : Coloring M) (d : Coloring N) :
    ((adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν).map
        (fun z => (z.2.1, z.2.2))) (b, d) =
      PMF.uniformOfFintype (Coloring M) b * ν d := by
  rw [adaptiveExteriorTwoStageIndependentCoupling_map_middle_third_independent
    M N ι₁ τ₁ ι₂ τ₂ hτ₁ hτ₂, independentColoringCoupling_apply]

/-- The retained first marginal is also exactly uniform. -/
@[simp] theorem adaptiveExteriorTwoStageIndependentCoupling_map_first
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι₁ : H → K → V) (τ₁ : Coloring M → H)
    (ι₂ : H → K → V) (τ₂ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ₁ : AdaptiveObservationRule ι₁ τ₁)
    (ν : PMF (Coloring N)) :
    (adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν).map
        (fun z => z.1) = PMF.uniformOfFintype (Coloring M) := by
  calc
    _ = ((adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν).map
        (fun z => (z.1, z.2.2))).map Prod.fst := by
      rw [PMF.map_comp]
      rfl
    _ = (independentColoringCoupling (PMF.uniformOfFintype (Coloring M)) ν).map
        Prod.fst := by rw [adaptiveExteriorTwoStageIndependentCoupling_map_retained_independent
      M N ι₁ τ₁ ι₂ τ₂ hτ₁]
    _ = _ := independentColoringCoupling_fst _ _

/-- The retained and newly resampled first-type marginals are equal as PMFs. -/
theorem adaptiveExteriorTwoStageIndependentCoupling_map_first_eq_middle
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι₁ : H → K → V) (τ₁ : Coloring M → H)
    (ι₂ : H → K → V) (τ₂ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ₁ : AdaptiveObservationRule ι₁ τ₁)
    (hτ₂ : AdaptiveObservationRule ι₂ τ₂) (ν : PMF (Coloring N)) :
    (adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν).map
        (fun z => z.1) =
      (adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν).map
        (fun z => z.2.1) := by
  rw [adaptiveExteriorTwoStageIndependentCoupling_map_first
    M N ι₁ τ₁ ι₂ τ₂ hτ₁,
    adaptiveExteriorTwoStageIndependentCoupling_map_middle
    M N ι₁ τ₁ ι₂ τ₂ hτ₁ hτ₂]

/-- Every middle-colouring observable has the same expectation as under the
retained uniform first law. -/
theorem adaptiveExteriorTwoStageIndependentCoupling_middle_expect
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι₁ : H → K → V) (τ₁ : Coloring M → H)
    (ι₂ : H → K → V) (τ₂ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ₁ : AdaptiveObservationRule ι₁ τ₁)
    (hτ₂ : AdaptiveObservationRule ι₂ τ₂) (ν : PMF (Coloring N))
    (F : Coloring M → ℝ) :
    Coupling.expect
        (adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν)
        (fun z => F z.2.1) =
      Coupling.expect (PMF.uniformOfFintype (Coloring M)) F := by
  exact Coupling.expect_comp_of_map _ _ _
    (adaptiveExteriorTwoStageIndependentCoupling_map_middle
      M N ι₁ τ₁ ι₂ τ₂ hτ₁ hτ₂ ν) F

end

end SquareIce.RaySpinka
