/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaProperLimitIdentification

/-!
# Independent clients for the proper full-plane law identification
-/

open scoped ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.M7

namespace SquareIce.RaySpinka.ProperLimitIdentification.Client

open SquareIce.RaySpinka.ProperLimitIdentification
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.NativeCellCovariance
open SquareIce.TorusLimit.Entropy

noncomputable section
set_option warningAsError true

/-- Visible-domain marginals determine the same limit for every choice of
full extension; this is the projective compatibility used for Ray--Spinka
finite-volume limits. -/
example (μ : ℕ → M7.FieldLaw Lattice (ZMod 3))
    (ν : ℕ → ProbabilityMeasure ProperColoring)
    (hcompat : ∀ i {I : Finset Lattice} (hID : (I : Set Lattice) ⊆ (μ i).domain),
      M7.FieldLaw.ambientMarginal ((ν i).map measurable_subtype_coe.aemeasurable) I =
        (μ i).marginal hID)
    (hD : ∀ v : Lattice, ∀ᶠ i in atTop, v ∈ (μ i).domain)
    (a₀ : ZMod 3) {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun i => (μ i).paddedLaw a₀) atTop (𝓝 π)) :
    ∃ ρ : ProbabilityMeasure ProperColoring,
      Tendsto ν atTop (𝓝 ρ) ∧ ρ.map measurable_subtype_coe.aemeasurable = π := by
  exact exists_properColoringLimit_of_tendsto_paddedLaw μ ν hcompat hD a₀ hπ

/-- Every permutation of the three colours preserves a maximal-entropy law,
by stationarity and finite-box entropy invariance together with uniqueness. -/
example {htop : ℝ} (U : MaxEntropyColoringUniquenessInput htop)
    {μ : ProbabilityMeasure ProperColoring}
    (hmax : IsMaxEntropyColoringLaw htop μ) (e : ZMod 3 ≃ ZMod 3) :
    MeasurePreserving (coloringPermutation e) (μ : Measure ProperColoring) μ := by
  exact measurePreserving_coloringPermutation_of_maxEntropy U hmax e

/-- A raw full-plane limit has a genuine proper-colouring limit and exact raw
range; its finite-dimensional projective marginals therefore come from the
proper model rather than an arbitrary AE extension. -/
example (ν : ℕ → ProbabilityMeasure ProperColoring)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun i => (ν i).map measurable_subtype_coe.aemeasurable)
      atTop (𝓝 π)) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      Tendsto ν atTop (𝓝 μ) ∧
      μ.map measurable_subtype_coe.aemeasurable = π ∧
      (π : Measure (Lattice → ZMod 3))
        (Set.range (Subtype.val : ProperColoring → Lattice → ZMod 3)) = 1 := by
  obtain ⟨μ, hlim, hmap⟩ := exists_properColoringLimit_of_tendsto_map_val ν hπ
  exact ⟨μ, hlim, hmap, rawRange_eq_one_of_properColoringLimit hmap⟩

/-- The manuscript joint law and the actual common native marginal are both
available before any exterior-coupling input is supplied. -/
example (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) {μ : ProbabilityMeasure ProperColoring}
    (hmax : IsMaxEntropyColoringLaw boxTopologicalEntropy μ) :
    disintegratedColoringLaw μ = E.law.prod uniformShiftProbability ∧
      Measure.map environmentOfColoring (μ : Measure ProperColoring) = E.model.π := by
  exact ⟨disintegratedColoringLaw_eq_balancedModel_prod_uniform H U E hmax,
    map_environmentOfColoring_eq_balancedModel H U E hmax⟩

/-- Actual downstream consumer: A1's raw full-plane exterior coupling is
transported to `E.model` with no separate `hμ` assumption. -/
example (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) {μ : ProbabilityMeasure ProperColoring}
    (hmax : IsMaxEntropyColoringLaw boxTopologicalEntropy μ)
    (C : Set Lattice) (r : Lattice → ℝ)
    (c : LimitCoupling.ExteriorCoupling
      (μ.map measurable_subtype_coe.aemeasurable)
      (μ.map measurable_subtype_coe.aemeasurable) Set.univ C r) :
    NativeExteriorCoupling E.model Set.univ
      (arrowUnsupportedBy (Set.univ \ C))
      (fun q => r q.2 + r (q.2 - arrowPrevious q.1)) := by
  exact nativeExteriorCouplingOfRaySpinkaProperLaw H U E hmax C r c

end

end SquareIce.RaySpinka.ProperLimitIdentification.Client
