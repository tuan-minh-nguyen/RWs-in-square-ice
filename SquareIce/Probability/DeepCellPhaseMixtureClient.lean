import SquareIce.Probability.DeepCellPhaseMixture

set_option warningAsError true
set_option autoImplicit false

/-!
# Actual four-source client of the normalized deep-cell phase mixture

The cell is the genuinely doubly reflected `(1,1)` cell at `M=26`, depth `6`.
The client applies the large-diamond comparison to the four-source conditioned
law itself and checks its observation against `quadPhaseMap` on proper colourings.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.Client

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.RaySpinka.QuadReflectedAlternating
open SquareIce.RaySpinka.QuadMaxEntropy
open SquareIce.RaySpinka.TranslatedLocalMixing
open SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase

noncomputable section

/-- The conditional observation on the actual `(1,1)` reflected cell is a
coordinate restriction of the pre-existing four-source `quadPhaseMap`. -/
theorem oddCell_observation_eq_quadPhaseMap_26_6
    (f : QuadSources 26) (a : FixedCellResidual 26 6)
    (u : signedBox 2 (cellSign ((1 : Fin 2).val : ℤ)) (cellSign ((1 : Fin 2).val : ℤ))) :
    fixedCellQuadObservation 26 2 6 (by norm_num) 1 1 (f, a) u =
      (quadPhaseMap 26 (by norm_num)
        (f, deepPhaseCandidate 26 6 (((1 : Fin 2), (1 : Fin 2)), a))).1
        (axisSignPoint (cellSign ((1 : Fin 2).val : ℤ)) (cellSign ((1 : Fin 2).val : ℤ)) u.1) := rfl

/-- Exact normalized identification on the actual four-source carrier. -/
theorem oddCell_conditioned_marginal_26_6 :
    fixedCellConditionedQuadProbability 26 2 6 (by norm_num) 1 1 =
      fixedCellPhaseMixture 26 2 6 (by norm_num) 1 1 := by
  exact fixedCellConditionedQuadProbability_eq_phaseMixture 26 2 6
    (by norm_num) (by norm_num) 1 1

/-- The actual four-source conditioned marginal has total mass one. -/
theorem oddCell_conditioned_mass_26_6 :
    (fixedCellConditionedQuadProbability 26 2 6 (by norm_num) 1 1 : Measure
      (signedBox 2 (cellSign ((1 : Fin 2).val : ℤ)) (cellSign ((1 : Fin 2).val : ℤ)) → ZMod 3)) Set.univ = 1 := by
  exact measure_univ

/-- A direct comparison of the actual `(1,1)` four-source conditioned law with
an arbitrary supplied large-diamond limit, with exact coefficient `9 ρ 3`. -/
theorem oddCell_conditioned_comparison_26_6 {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun L => (largeDiamondField L).paddedLaw a₀) atTop (𝓝 π))
    (E : Set (signedBox 2 (cellSign ((1 : Fin 2).val : ℤ)) (cellSign ((1 : Fin 2).val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    dist ((fixedCellConditionedQuadProbability 26 2 6 (by norm_num) 1 1 : Measure
      (signedBox 2 (cellSign ((1 : Fin 2).val : ℤ)) (cellSign ((1 : Fin 2).val : ℤ)) → ZMod 3)).real E)
      ((π : Measure (Lattice → ZMod 3)).real
        (cylinder (signedBox 2 (cellSign ((1 : Fin 2).val : ℤ)) (cellSign ((1 : Fin 2).val : ℤ))) E)) ≤ 9 * ρ 3 := by
  rw [oddCell_conditioned_marginal_26_6]
  have h := fixedCellPhaseMixture_dist_largeDiamondLimit_real S
    (M := 26) (N := 2) (n := 6) (k := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) a₀ hπ 1 1 E hE
  norm_num at h ⊢
  exact h

/-- The finite-integral normalization instantiated on the actual conditioned
four-source law at the same cell. -/
theorem oddCell_conditioned_integral_26_6
    (f : (signedBox 2 (cellSign ((1 : Fin 2).val : ℤ)) (cellSign ((1 : Fin 2).val : ℤ)) → ZMod 3) → ℝ) :
    (∫ x, f x ∂(fixedCellConditionedQuadProbability 26 2 6 (by norm_num) 1 1 : Measure
      (signedBox 2 (cellSign ((1 : Fin 2).val : ℤ)) (cellSign ((1 : Fin 2).val : ℤ)) → ZMod 3))) =
    𝔼 a : FixedCellResidual 26 6,
      ∫ x, f x ∂(sourceSignedProbability 26 2 ((1 : Fin 2).val : ℤ) ((1 : Fin 2).val : ℤ)
        (deepPhaseCandidate 26 6 (((1 : Fin 2), (1 : Fin 2)), a)) : Measure
          (signedBox 2 (cellSign ((1 : Fin 2).val : ℤ)) (cellSign ((1 : Fin 2).val : ℤ)) → ZMod 3)) := by
  rw [oddCell_conditioned_marginal_26_6]
  exact fixedCellPhaseMixture_integral 26 2 6 (by norm_num) 1 1 f

/-- The third explicit scalable cell has side `49`; its residual phases are
deep at width `6`, and the corresponding local-mixing separation is `3`. -/
theorem phaseMixtureScale_three : phaseMixtureScale 3 = 49 := by norm_num [phaseMixtureScale]

/-- The same explicit scale satisfies the deep-cell residual inequality. -/
theorem phaseMixtureScale_three_deep : 2 * (2 * 3) + 2 ≤ phaseMixtureScale 3 := by
  norm_num [phaseMixtureScale_three]

end

end SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.Client
