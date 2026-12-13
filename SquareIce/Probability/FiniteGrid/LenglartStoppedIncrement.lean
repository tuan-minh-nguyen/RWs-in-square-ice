import SquareIce.Probability.FiniteGrid.PredictableVariationConvergence
import SquareIce.Probability.Whitt.Lenglart

/-! # Lenglart's inequality for stopped increments

We apply the discrete inequality to the corrected walk sampled on a grid.
For a finite family of stopping times, we sum over the possible pairs of
stopping values.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridLenglart

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableConvergence
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

noncomputable section

variable {Ω : Type*}

/-- We bound the increment between two bounded stopping times by the
increment of the predictable quadratic variation and a deterministic error. -/
theorem measure_abs_sub_stopped_le_gridPredictableQuadraticVariation
    {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Filtration ℕ m} {X : ℕ → Ω → ℝ}
    (hX : Martingale X f μ) (hX2 : ∀ i, MemLp (X i) 2 μ)
    {σ ρ : Ω → ℕ}
    (hσ : IsStoppingTime f (fun ω => (σ ω : WithTop ℕ)))
    (hρ : IsStoppingTime f (fun ω => (ρ ω : WithTop ℕ))) (n : ℕ)
    (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρn : ∀ ω, ρ ω ≤ n)
    {ε η₀ : ℝ} (hε : 0 < ε) (hη₀ : 0 < η₀) :
    μ {ω | ε ≤ |X (ρ ω) ω - X (σ ω) ω|} ≤
      μ {ω | η₀ < gridPredictableQuadraticVariation μ f X (ρ ω) ω -
        gridPredictableQuadraticVariation μ f X (σ ω) ω} +
        ENNReal.ofReal (η₀ / ε ^ 2) := by
  let x : ℕ → Ω → ℝ := fun i ω => X (i + 1) ω - X i ω
  have hx : ∀ i, StronglyMeasurable[f (i + 1)] (x i) := by
    intro i
    exact (hX.stronglyAdapted (i + 1)).sub
      ((hX.stronglyAdapted i).mono (f.mono (Nat.le_succ i)))
  have hx0 : ∀ i, μ[x i | f i] =ᵐ[μ] 0 := by
    intro i
    refine (condExp_sub (hX.integrable (i + 1)) (hX.integrable i) (f i)).trans ?_
    simpa only [sub_self] using
      (hX.condExp_ae_eq (Nat.le_succ i)).sub (hX.condExp_ae_eq (le_refl i))
  have hx2 : ∀ i, MemLp (x i) 2 μ := by
    intro i
    exact (hX2 (i + 1)).sub (hX2 i)
  have hcore := measure_abs_sub_stopped_le hx hx0 hx2 hσ hρ n hσρ hρn hε hη₀
  have hinc (ω : Ω) :
      (∑ i ∈ Finset.range (ρ ω), x i ω) - ∑ i ∈ Finset.range (σ ω), x i ω =
        X (ρ ω) ω - X (σ ω) ω := by
    dsimp only [x]
    rw [Finset.sum_range_sub (fun i => X i ω) (ρ ω),
      Finset.sum_range_sub (fun i => X i ω) (σ ω)]
    abel
  have hbracket (ω : Ω) :
      (∑ j ∈ Finset.Ico (σ ω) (ρ ω), (μ[fun z => x j z ^ 2 | f j]) ω) =
        gridPredictableQuadraticVariation μ f X (ρ ω) ω -
          gridPredictableQuadraticVariation μ f X (σ ω) ω := by
    simpa only [gridPredictableQuadraticVariation, x] using
      (Finset.sum_Ico_eq_sub
        (fun j => (μ[fun z => (X (j + 1) z - X j z) ^ 2 | f j]) ω) (hσρ ω))
  simpa only [hinc, hbracket] using hcore

/-- The stopped increment estimate for the corrected walk. -/
theorem measure_abs_sub_stopped_normalizedContinuousWindowGridRealPath_le
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) {σ ρ : QuenchedSpace → ℕ}
    (hσ : IsStoppingTime (correctedGridFiltration F ω start s δ)
      (fun z => (σ z : WithTop ℕ)))
    (hρ : IsStoppingTime (correctedGridFiltration F ω start s δ)
      (fun z => (ρ z : WithTop ℕ))) (n : ℕ)
    (hσρ : ∀ z, σ z ≤ ρ z) (hρn : ∀ z, ρ z ≤ n)
    {ε η₀ : ℝ} (hε : 0 < ε) (hη₀ : 0 < η₀) :
    (independentQuenchedLaw ω start) {z | ε ≤
      |normalizedContinuousWindowGridRealPath a L i F ω start s δ (ρ z) z -
        normalizedContinuousWindowGridRealPath a L i F ω start s δ (σ z) z|} ≤
      (independentQuenchedLaw ω start) {z | η₀ <
        normalizedContinuousWindowGridRealPredictableVariation
          a L i F ω start s δ (ρ z) z -
        normalizedContinuousWindowGridRealPredictableVariation
          a L i F ω start s δ (σ z) z} +
      ENNReal.ofReal (η₀ / ε ^ 2) :=
  measure_abs_sub_stopped_le_gridPredictableQuadraticVariation
    (martingale_normalizedContinuousWindowGridRealPath a L i F ω start s δ)
    (memLp_normalizedContinuousWindowGridRealPath_two a L i F ω start s δ)
    hσ hρ n hσρ hρn hε hη₀

end

end SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridLenglart

/-! ## Finite families of stopping times -/

namespace SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridStoppedWindowUnion

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableConvergence
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridLenglart
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

noncomputable section

variable {Ω : Type*}

/-- We sum over all possible pairs of stopping values up to n. -/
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
    exact ⟨σ ω, Finset.mem_range.mpr (Nat.lt_succ_of_le ((hσρ ω).trans (hρn ω))),
      ρ ω, Finset.mem_Icc.mpr ⟨hσρ ω, hρn ω⟩, hω⟩
  exact (measure_mono hsubset).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _))

/-- We sum the Lenglart bound over a finite family of pairs. -/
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

/-- The finite family estimate for the corrected walk. -/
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
