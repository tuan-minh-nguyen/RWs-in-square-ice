import SquareIce.Probability.FiniteGrid.LenglartStoppedIncrement

/-!
# Finite families of stopped grid windows and stopping-value unions

The one-pair discrete Lenglart estimate controls a stopped increment by a
random bracket-exceedance probability and an explicit quadratic penalty.  This
module makes the two finite union bounds used when several ordered bounded
stopping pairs are considered simultaneously.  First, a random bracket
exceedance is contained in the union of the deterministic bracket exceedances
over all possible values `0 ≤ s ≤ r ≤ n` of the two stopping rules.  Second,
the bad event for a finite family of stopped increments is bounded by the
corresponding sum of all those deterministic bracket probabilities and the
family's quadratic penalty.  Both cardinality factors are explicit.

This is a finite discrete-grid estimate.  It is not a continuous-time Aldous
condition, a bound uniform over all stopping times, a bracket-convergence
statement, or a tightness result.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridStoppedWindowUnion

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableConvergence
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridLenglart
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

noncomputable section

variable {Ω : Type*}

/-- Expand the bracket-exceedance event of an ordered pair of random natural
indices with common bound `n` into the union over all their possible ordered
values.  The sum retains every deterministic bracket-exceedance probability;
no monotonicity or smallness of the bracket is assumed. -/
theorem measure_stopped_gridPredictableQuadraticVariation_exceedance_le_valueUnion
    {m : MeasurableSpace Ω} {μ : Measure Ω} {f : Filtration ℕ m} {X : ℕ → Ω → ℝ}
    {σ ρ : Ω → ℕ} (n : ℕ) (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρn : ∀ ω, ρ ω ≤ n) (η₀ : ℝ) :
    μ {ω | η₀ < gridPredictableQuadraticVariation μ f X (ρ ω) ω -
        gridPredictableQuadraticVariation μ f X (σ ω) ω} ≤
      ∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc s n,
        μ {ω | η₀ < gridPredictableQuadraticVariation μ f X r ω -
          gridPredictableQuadraticVariation μ f X s ω} := by
  let E : ℕ → ℕ → Set Ω := fun s r =>
    {ω | η₀ < gridPredictableQuadraticVariation μ f X r ω -
      gridPredictableQuadraticVariation μ f X s ω}
  have hsubset :
      {ω | η₀ < gridPredictableQuadraticVariation μ f X (ρ ω) ω -
        gridPredictableQuadraticVariation μ f X (σ ω) ω} ⊆
        ⋃ s ∈ Finset.range (n + 1), ⋃ r ∈ Finset.Icc s n, E s r := by
    intro ω hω
    simp only [Set.mem_iUnion]
    refine ⟨σ ω, ?_, ρ ω, ?_, hω⟩
    · have hsn : σ ω ≤ n := (hσρ ω).trans (hρn ω)
      simp only [Finset.mem_range]
      omega
    · simp only [Finset.mem_Icc]
      exact ⟨hσρ ω, hρn ω⟩
  calc
    _ ≤ μ (⋃ s ∈ Finset.range (n + 1), ⋃ r ∈ Finset.Icc s n, E s r) :=
      measure_mono hsubset
    _ ≤ ∑ s ∈ Finset.range (n + 1), μ (⋃ r ∈ Finset.Icc s n, E s r) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc s n, μ (E s r) := by
      exact Finset.sum_le_sum fun s _ => measure_biUnion_finset_le _ _
    _ = _ := rfl

/-- Simultaneous Lenglart control for an arbitrary finite family of genuinely
random ordered bounded stopping pairs.  The first term is the explicit sum
over every family member and every deterministic ordered pair of possible
stopping values; the second is the sum of the individual quadratic penalties.
In particular, neither the family cardinality nor the grid-value cardinality
is hidden in an unnamed constant. -/
theorem measure_biUnion_abs_sub_stopped_le_deterministic_gridPredictableVariation
    {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Filtration ℕ m} {X : ℕ → Ω → ℝ}
    (hX : Martingale X f μ) (hX2 : ∀ i, MemLp (X i) 2 μ)
    {ι : Type*} (I : Finset ι) (σ ρ : ι → Ω → ℕ)
    (hσ : ∀ q ∈ I, IsStoppingTime f (fun ω => (σ q ω : WithTop ℕ)))
    (hρ : ∀ q ∈ I, IsStoppingTime f (fun ω => (ρ q ω : WithTop ℕ))) (n : ℕ)
    (hσρ : ∀ q ∈ I, ∀ ω, σ q ω ≤ ρ q ω)
    (hρn : ∀ q ∈ I, ∀ ω, ρ q ω ≤ n) {ε η₀ : ℝ} (hε : 0 < ε) (hη₀ : 0 < η₀) :
    μ (⋃ q ∈ I, {ω | ε ≤ |X (ρ q ω) ω - X (σ q ω) ω|}) ≤
      (I.card : ℝ≥0∞) *
          (∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc s n,
            μ {ω | η₀ < gridPredictableQuadraticVariation μ f X r ω -
              gridPredictableQuadraticVariation μ f X s ω}) +
        (I.card : ℝ≥0∞) * ENNReal.ofReal (η₀ / ε ^ 2) := by
  let B : ℝ≥0∞ := ∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc s n,
    μ {ω | η₀ < gridPredictableQuadraticVariation μ f X r ω -
      gridPredictableQuadraticVariation μ f X s ω}
  have hsingle (q : ι) (hq : q ∈ I) :
      μ {ω | ε ≤ |X (ρ q ω) ω - X (σ q ω) ω|} ≤
        B + ENNReal.ofReal (η₀ / ε ^ 2) := by
    have hlen := measure_abs_sub_stopped_le_gridPredictableQuadraticVariation
      hX hX2 (hσ q hq) (hρ q hq) n (hσρ q hq) (hρn q hq) hε hη₀
    have hvalues := measure_stopped_gridPredictableQuadraticVariation_exceedance_le_valueUnion
      (μ := μ) (f := f) (X := X) n (hσρ q hq) (hρn q hq) η₀
    exact hlen.trans (add_le_add hvalues le_rfl)
  calc
    _ ≤ ∑ q ∈ I, μ {ω | ε ≤ |X (ρ q ω) ω - X (σ q ω) ω|} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ I, (B + ENNReal.ofReal (η₀ / ε ^ 2)) := by
      exact Finset.sum_le_sum fun q hq => hsingle q hq
    _ = _ := by simp [B]

/-- The finite-family estimate on the literal normalized real observation of
the actual sampled continuous corrected path.  Every stopping rule uses the
sampled joint natural filtration, and every bracket term is the existing
finite-grid conditional-square variation at deterministic indices. -/
theorem measure_biUnion_abs_sub_stopped_normalizedContinuousWindowGridRealPath_le_valueUnion
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0)
    {ι : Type*} (I : Finset ι) (σ ρ : ι → QuenchedSpace → ℕ)
    (hσ : ∀ q ∈ I, IsStoppingTime (correctedGridFiltration F ω start s δ)
      (fun z => (σ q z : WithTop ℕ)))
    (hρ : ∀ q ∈ I, IsStoppingTime (correctedGridFiltration F ω start s δ)
      (fun z => (ρ q z : WithTop ℕ))) (n : ℕ)
    (hσρ : ∀ q ∈ I, ∀ z, σ q z ≤ ρ q z)
    (hρn : ∀ q ∈ I, ∀ z, ρ q z ≤ n) {ε η₀ : ℝ} (hε : 0 < ε) (hη₀ : 0 < η₀) :
    (independentQuenchedLaw ω start) (⋃ q ∈ I, {z | ε ≤
      |normalizedContinuousWindowGridRealPath a L i F ω start s δ (ρ q z) z -
        normalizedContinuousWindowGridRealPath a L i F ω start s δ (σ q z) z|}) ≤
      (I.card : ℝ≥0∞) *
          (∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.Icc u n,
            (independentQuenchedLaw ω start) {z | η₀ <
              normalizedContinuousWindowGridRealPredictableVariation
                a L i F ω start s δ v z -
              normalizedContinuousWindowGridRealPredictableVariation
                a L i F ω start s δ u z}) +
        (I.card : ℝ≥0∞) * ENNReal.ofReal (η₀ / ε ^ 2) :=
  measure_biUnion_abs_sub_stopped_le_deterministic_gridPredictableVariation
    (martingale_normalizedContinuousWindowGridRealPath a L i F ω start s δ)
    (memLp_normalizedContinuousWindowGridRealPath_two a L i F ω start s δ)
    I σ ρ hσ hρ n hσρ hρn hε hη₀

end

end SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridStoppedWindowUnion
