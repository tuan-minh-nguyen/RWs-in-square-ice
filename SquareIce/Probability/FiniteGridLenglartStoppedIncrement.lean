import SquareIce.Probability.FiniteGridPredictableVariationConvergence
import SquareIce.Probability.Whitt.Lenglart

/-! We apply the discrete Lenglart inequality to the sampled square-ice process. -/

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

/-- Process form of the discrete Lenglart estimate, with the bracket written
using the native cumulative conditional quadratic variation.  The stopping
rules take values in `ℕ`; the separate horizon assumption makes them bounded. -/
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
    have hsub := condExp_sub (hX.integrable (i + 1)) (hX.integrable i) (f i)
    have hm := hX.condExp_ae_eq (Nat.le_succ i)
    have hself : μ[X i | f i] = X i :=
      condExp_of_stronglyMeasurable (f.le i) (hX.stronglyAdapted i) (hX.integrable i)
    filter_upwards [hsub, hm, Filter.EventuallyEq.of_eq hself] with z hz hmz hselfz
    change μ[fun z => X (i + 1) z - X i z | f i] z = 0
    change μ[fun z => X (i + 1) z - X i z | f i] z =
      μ[X (i + 1) | f i] z - μ[X i | f i] z at hz
    rw [hz, hmz, hselfz, sub_self]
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

/-- The Lenglart estimate on the literal normalized real observation of the
actual continuous corrected path sampled at `s + kδ`.  Both stopping rules use
the sampled joint natural filtration; the quadratic-variation event is the
increment of the existing native cumulative conditional-square process.  No
clock-hitting representation, bracket convergence, Aldous bound or tightness
is asserted. -/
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
