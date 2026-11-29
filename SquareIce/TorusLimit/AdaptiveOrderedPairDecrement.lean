import SquareIce.TorusLimit.AdaptiveStartSideBlocking

/-!
# Ordered-pair decrements on stable adaptive exterior fibres

The fixed-domain ordered-pair reduction is extended to an adaptive summary and
its summary-dependent explored domain. Stability identifies each adaptive
fibre kernel with the corresponding fixed exterior kernel. The global law and
every fibre remain on the literal both-zero-winding torus carrier.

The local blocking inequality is retained as an explicit premise. This module
proves neither a positive partial-circuit estimate nor a uniform lower bound.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.AdaptiveOrderedPairDecrement

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit.OrderedPairDecrement
open SquareIce.TorusLimit.AdaptiveStartSideBlocking

noncomputable section

/-- Total probability on the actual adaptive exterior fibres, with the original
atom masses as weights and no additional summary marginal. -/
theorem measureReal_zeroWinding_eq_sum_adaptiveExteriorConditional
    {n : ℕ} [NeZero n] [Nonempty (ZeroWindingEnvironment n)] {ι : Type*}
    (summary : ZeroWindingEnvironment n → ι) (domain : ι → Set Lattice)
    (S : Set (ZeroWindingEnvironment n)) :
    (zeroWindingMeasure n).real S =
      ∑ ω : ZeroWindingEnvironment n,
        (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure.real S *
          (zeroWindingMeasure n).real {ω} := by
  let μ := zeroWindingMeasure n
  let κ := fun ω : ZeroWindingEnvironment n =>
    (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure
  have hDLR := zeroWindingMeasure_adaptiveExteriorDLR
    (n := n) (summary := summary) (domain := domain)
  have hmass : μ S = ∑ ω : ZeroWindingEnvironment n, κ ω S * μ {ω} := by
    calc
      μ S = (μ.bind κ) S := congrArg (fun ν : Measure _ => ν S) hDLR.symm
      _ = ∫⁻ ω, κ ω S ∂μ := Measure.bind_apply (by trivial) Measurable.of_discrete.aemeasurable
      _ = ∑ ω : ZeroWindingEnvironment n, κ ω S * μ {ω} := lintegral_fintype _
  rw [Measure.real, hmass, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro ω hω
    rw [ENNReal.toReal_mul]
    rfl
  · intro ω hω
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

/-- A blocking estimate on every fixed exterior fibre associated with a stable
adaptive explored domain gives the successive comparison on the actual
both-zero-winding law. The local estimate is not supplied here. -/
theorem zeroWinding_measureReal_next_le_of_stableAdaptive_fiberwise_block
    {n : ℕ} [NeZero n] [Nonempty (ZeroWindingEnvironment n)] {ι : Type*}
    (summary : ZeroWindingEnvironment n → ι) (domain : ι → Set Lattice)
    (hτ : AdaptiveZeroWindingObservationRule summary domain)
    (O N E B : Set (ZeroWindingEnvironment n)) (δ : ℝ)
    (hNO : N ⊆ O) (hBE : B ⊆ O ∩ E) (hBN : Disjoint B N)
    (hlocal : ∀ ω : ZeroWindingEnvironment n,
      δ * (zeroWindingExteriorConditionalLaw n (domain (summary ω)) ω).toMeasure.real
          (O ∩ E) ≤
        (zeroWindingExteriorConditionalLaw n (domain (summary ω)) ω).toMeasure.real B) :
    (zeroWindingMeasure n).real (N ∩ E) ≤
      (1 - δ) * (zeroWindingMeasure n).real (O ∩ E) := by
  classical
  let μ := zeroWindingMeasure n
  let κ := fun ω : ZeroWindingEnvironment n =>
    (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure
  have hlocal' (ω : ZeroWindingEnvironment n) :
      δ * (κ ω).real (O ∩ E) ≤ (κ ω).real B := by
    rw [show κ ω =
      (zeroWindingExteriorConditionalLaw n (domain (summary ω)) ω).toMeasure from
        congrArg PMF.toMeasure (adaptiveZeroWindingExteriorConditionalLaw_eq hτ ω)]
    exact hlocal ω
  have hglobal : δ * μ.real (O ∩ E) ≤ μ.real B := by
    calc
      δ * μ.real (O ∩ E) =
          ∑ ω : ZeroWindingEnvironment n,
            δ * (κ ω).real (O ∩ E) * μ.real {ω} := by
        rw [show μ.real (O ∩ E) = ∑ ω : ZeroWindingEnvironment n,
          (κ ω).real (O ∩ E) * μ.real {ω} from
            measureReal_zeroWinding_eq_sum_adaptiveExteriorConditional summary domain (O ∩ E),
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ω hω
        ring
      _ ≤ ∑ ω : ZeroWindingEnvironment n, (κ ω).real B * μ.real {ω} := by
        apply Finset.sum_le_sum
        intro ω hω
        have hweight : 0 ≤ μ.real {ω} := ENNReal.toReal_nonneg
        calc
          δ * (κ ω).real (O ∩ E) * μ.real {ω} =
              μ.real {ω} * (δ * (κ ω).real (O ∩ E)) := by ring
          _ ≤ μ.real {ω} * (κ ω).real B :=
            mul_le_mul_of_nonneg_left (hlocal' ω) hweight
          _ = (κ ω).real B * μ.real {ω} := by ring
      _ = μ.real B :=
        (measureReal_zeroWinding_eq_sum_adaptiveExteriorConditional summary domain B).symm
  have hBres : B ⊆ (O ∩ E) \ N := by
    intro ω hω
    exact ⟨hBE hω, fun hωN => Set.disjoint_left.mp hBN hω hωN⟩
  have hresidual : μ.real B ≤ μ.real ((O ∩ E) \ N) :=
    measureReal_mono hBres (measure_ne_top _ _)
  have haccounting : μ.real (O ∩ E) = μ.real (N ∩ E) + μ.real ((O ∩ E) \ N) :=
    measureReal_odd_inter_eq_next_add_residual μ O N E hNO trivial trivial trivial
  have hfinal : (1 - δ) * μ.real (O ∩ E) = μ.real (O ∩ E) - δ * μ.real (O ∩ E) := by
    ring
  rw [hfinal]
  linarith

/-- The stable adaptive-fibre input specialized to one successive ordered-pair
step. The protective set and remote slot remain arbitrary and explicit. -/
theorem zeroWinding_orderedPair_le_of_stableAdaptive_fiberwise_block
    {n : ℕ} [NeZero n] [Nonempty (ZeroWindingEnvironment n)] {ι : Type*}
    (summary : ZeroWindingEnvironment n → ι) (domain : ι → Set Lattice)
    (hτ : AdaptiveZeroWindingObservationRule summary domain)
    (x : Lattice) (t : ℝ) (d : Fin 4) (j : ℕ) (δ : ℝ)
    (E B : Set (ZeroWindingEnvironment n))
    (hL : 48 * crossingN t + 1 < n)
    (hBE : B ⊆ torusOrderedCrossingEvent n x (crossingN t) d 1 (2 * j + 1) ∩ E)
    (hBN : Disjoint B (torusOrderedCrossingEvent n x (crossingN t) d 1 (2 * (j + 1))))
    (hlocal : ∀ ω : ZeroWindingEnvironment n,
      δ * (zeroWindingExteriorConditionalLaw n (domain (summary ω)) ω).toMeasure.real
          (torusOrderedCrossingEvent n x (crossingN t) d 1 (2 * j + 1) ∩ E) ≤
        (zeroWindingExteriorConditionalLaw n (domain (summary ω)) ω).toMeasure.real B) :
    (zeroWindingMeasure n).real
        (torusOrderedCrossingEvent n x (crossingN t) d 1 (2 * (j + 1)) ∩ E) ≤
      (1 - δ) * (zeroWindingMeasure n).real
        (torusOrderedCrossingEvent n x (crossingN t) d 1 (2 * j + 1) ∩ E) := by
  apply zeroWinding_measureReal_next_le_of_stableAdaptive_fiberwise_block
    summary domain hτ _ _ E B δ _ hBE hBN hlocal
  intro ω hω
  apply (torusHasOrderedCrossings_iff ω x d 1 (2 * j + 1) hL).mpr
  apply HasOrderedCrossings.prefix (show 2 * j + 1 ≤ 2 * (j + 1) by omega)
  exact (torusHasOrderedCrossings_iff ω x d 1 (2 * (j + 1)) hL).mp hω

/-- The concrete start-side blocker reduces the fixed-domain ordered-pair
estimate to its remaining every-fibre mass inequality. The inclusion and
disjointness are the deterministic facts proved on the actual torus lift. -/
theorem zeroWinding_orderedPair_le_of_startSideBlock
    {n : ℕ} [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (D : Set Lattice) (x : Lattice) (t : ℝ) (d : Fin 4) (j : ℕ) (δ : ℝ)
    (E : Set (ZeroWindingEnvironment n)) (hL : 48 * crossingN t + 1 < n)
    (hlocal : ∀ ω : ZeroWindingEnvironment n,
      δ * (zeroWindingExteriorConditionalLaw n D ω).toMeasure.real
          (torusOrderedCrossingEvent n x (crossingN t) d 1 (2 * j + 1) ∩ E) ≤
        (zeroWindingExteriorConditionalLaw n D ω).toMeasure.real
          (zeroWindingAdaptiveStartSideBlock n x t d j ∩ E)) :
    (zeroWindingMeasure n).real
        (torusOrderedCrossingEvent n x (crossingN t) d 1 (2 * (j + 1)) ∩ E) ≤
      (1 - δ) * (zeroWindingMeasure n).real
        (torusOrderedCrossingEvent n x (crossingN t) d 1 (2 * j + 1) ∩ E) := by
  exact zeroWinding_orderedPair_le_of_fiberwise_block n D x t d j δ E
    (zeroWindingAdaptiveStartSideBlock n x t d j ∩ E) hL
    (zeroWindingAdaptiveStartSideBlock_inter_subset_odd_inter x t d j E hL)
    (disjoint_zeroWindingAdaptiveStartSideBlock_inter_next x t d j E hL) hlocal

end

end SquareIce.TorusLimit.AdaptiveOrderedPairDecrement
