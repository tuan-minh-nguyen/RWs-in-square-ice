import SquareIce.Probability.RaySpinkaAdaptiveTwoStageConditional

/-!
# Exact marginal tower for two-stage adaptive exterior resampling

The second resampling step preserves the retained pair, not merely its point
probabilities. Equivalently, for every retained point the fibre kernel is
normalized. We record the resulting PMF projection, arbitrary-test
expectation and charged-fibre conditional expectation, and then specialize
the retained and untouched coordinates of the independent two-stage law.

No equality of the first and newly resampled colourings, independence of the
three output coordinates, or spatial/nested Ray--Spinka mixing is asserted.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

variable {V W H K : Type*} [Fintype V] [Fintype W] [Fintype K]

/-- Forgetting the newly resampled middle colouring recovers exactly the law
which was supplied to the second stage. The proof uses normalization of every
literal extension-fibre law. -/
@[simp] theorem adaptiveExteriorSecondStage_map_retained
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (μ : PMF (Coloring M × Coloring N))
    (ι : H → K → V) (τ : Coloring M → H) :
    (adaptiveExteriorSecondStage μ ι τ).map (fun z => (z.1, z.2.2)) = μ := by
  classical
  simp only [adaptiveExteriorSecondStage, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  have hconst (z : Coloring M × Coloring N) :
      (fiberResamplingLaw M (ι (τ z.1))
        (observedPattern M (ι (τ z.1)) z.1)).map
          (fun _ : Coloring M => z) = PMF.pure z := by
    convert PMF.map_const
      (fiberResamplingLaw M (ι (τ z.1))
        (observedPattern M (ι (τ z.1)) z.1)) z
    rfl
  simp_rw [hconst]
  exact PMF.bind_pure μ

/-- Pointwise form of retained-pair compatibility: the second-kernel row sums
are one, with the original retained point mass factored out unchanged. -/
theorem adaptiveExteriorSecondStage_retained_tsum
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (μ : PMF (Coloring M × Coloring N))
    (ι : H → K → V) (τ : Coloring M → H)
    (a : Coloring M) (d : Coloring N) :
    (∑' b, adaptiveExteriorSecondStage μ ι τ (a, b, d)) = μ (a, d) := by
  classical
  simp_rw [adaptiveExteriorSecondStage_apply]
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- Every observable of the retained pair has exactly the same unconditional
expectation before and after the second resampling step. -/
theorem adaptiveExteriorSecondStage_retained_expect
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (μ : PMF (Coloring M × Coloring N))
    (ι : H → K → V) (τ : Coloring M → H)
    (F : Coloring M × Coloring N → ℝ) :
    Coupling.expect (adaptiveExteriorSecondStage μ ι τ)
        (fun z => F (z.1, z.2.2)) = Coupling.expect μ F := by
  exact Coupling.expect_comp_of_map _ _ _
    (adaptiveExteriorSecondStage_map_retained μ ι τ) F

/-- The retained first marginal is the old first marginal. -/
@[simp] theorem adaptiveExteriorSecondStage_map_first
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (μ : PMF (Coloring M × Coloring N))
    (ι : H → K → V) (τ : Coloring M → H) :
    (adaptiveExteriorSecondStage μ ι τ).map (fun z => z.1) = μ.map Prod.fst := by
  calc
    _ = ((adaptiveExteriorSecondStage μ ι τ).map
        (fun z => (z.1, z.2.2))).map Prod.fst := by
      rw [PMF.map_comp]
      rfl
    _ = _ := by rw [adaptiveExteriorSecondStage_map_retained]

/-- The untouched last coordinate retains the old second marginal. -/
@[simp] theorem adaptiveExteriorSecondStage_map_third
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (μ : PMF (Coloring M × Coloring N))
    (ι : H → K → V) (τ : Coloring M → H) :
    (adaptiveExteriorSecondStage μ ι τ).map (fun z => z.2.2) = μ.map Prod.snd := by
  calc
    _ = ((adaptiveExteriorSecondStage μ ι τ).map
        (fun z => (z.1, z.2.2))).map Prod.snd := by
      rw [PMF.map_comp]
      rfl
    _ = _ := by rw [adaptiveExteriorSecondStage_map_retained]

/-- The one-step independent pair always retains its second-coordinate law;
no stopping compatibility is needed for this projection. -/
@[simp] theorem adaptiveExteriorIndependentCoupling_snd
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : H → K → V) (τ : Coloring M → H)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N)) :
    (adaptiveExteriorIndependentCoupling M N ι τ ν).map Prod.snd = ν := by
  classical
  simp only [adaptiveExteriorIndependentCoupling, PMF.map_bind,
    independentColoringCoupling_snd, PMF.bind_const]

/-- The retained pair of the complete two-stage law is exactly the original
independent uniform/`ν` pair when the first observation rule is compatible. -/
theorem adaptiveExteriorTwoStageIndependentCoupling_map_retained_independent
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι₁ : H → K → V) (τ₁ : Coloring M → H)
    (ι₂ : H → K → V) (τ₂ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ₁ : AdaptiveObservationRule ι₁ τ₁)
    (ν : PMF (Coloring N)) :
    (adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν).map
        (fun z => (z.1, z.2.2)) =
      independentColoringCoupling (PMF.uniformOfFintype (Coloring M)) ν := by
  rw [adaptiveExteriorTwoStageIndependentCoupling,
    adaptiveExteriorSecondStage_map_retained,
    adaptiveExteriorIndependentCoupling_eq_independent M N ι₁ τ₁ hτ₁]

/-- The literal second colouring sampled from `ν` remains exactly `ν` after
both adaptive resampling steps. -/
@[simp] theorem adaptiveExteriorTwoStageIndependentCoupling_map_third
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι₁ : H → K → V) (τ₁ : Coloring M → H)
    (ι₂ : H → K → V) (τ₂ : Coloring M → H)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N)) :
    (adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν).map
        (fun z => z.2.2) = ν := by
  rw [adaptiveExteriorTwoStageIndependentCoupling,
    adaptiveExteriorSecondStage_map_third,
    adaptiveExteriorIndependentCoupling_snd]

/-- Unconditional arbitrary-test form of preservation of the original `ν`
coordinate after two stages. -/
theorem adaptiveExteriorTwoStageIndependentCoupling_third_expect
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι₁ : H → K → V) (τ₁ : Coloring M → H)
    (ι₂ : H → K → V) (τ₂ : Coloring M → H)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N))
    (G : Coloring N → ℝ) :
    Coupling.expect
        (adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν)
        (fun z => G z.2.2) = Coupling.expect ν G := by
  exact Coupling.expect_comp_of_map _ _ _
    (adaptiveExteriorTwoStageIndependentCoupling_map_third
      M N ι₁ τ₁ ι₂ τ₂ ν) G

/-- On a charged retained point, normalizing the restricted arbitrary-test
expectation gives exactly the fibre-kernel expectation of the new colouring. -/
theorem adaptiveExteriorSecondStage_normalized_conditional_expect
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (μ : PMF (Coloring M × Coloring N))
    (ι : H → K → V) (τ : Coloring M → H)
    (a : Coloring M) (d : Coloring N) (hμ : 0 < μ (a, d))
    (F : Coloring M → ℝ) :
    (Coupling.expect (adaptiveExteriorSecondStage μ ι τ)
        (fun z => if z.1 = a ∧ z.2.2 = d then F z.2.1 else 0)) /
      (μ (a, d)).toReal =
    Coupling.expect
      (fiberResamplingLaw M (ι (τ a)) (observedPattern M (ι (τ a)) a)) F := by
  classical
  have hμreal : (μ (a, d)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hμ.ne', μ.apply_ne_top _⟩
  rw [Coupling.expect, Coupling.expect]
  simp only [Fintype.sum_prod_type, adaptiveExteriorSecondStage_apply,
    ENNReal.toReal_mul]
  simp only [mul_ite, mul_zero, ite_and, Finset.sum_ite_irrel,
    Finset.sum_ite_eq', Finset.sum_const_zero, Finset.mem_univ, if_true]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  field_simp

end

end SquareIce.RaySpinka
