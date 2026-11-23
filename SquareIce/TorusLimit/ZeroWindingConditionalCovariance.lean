import SquareIce.TorusLimit.ZeroWindingDihedralInvariance
import Mathlib.Probability.ConditionalProbability

/-!
# Conditional gradient covariance for zero-winding full-plane laws

Transposition transports conditioning on a full-plane event `C` to conditioning
on its preimage. This file proves the induced exact transport of the centered
covariance of the literal normalized-height forward gradients. The result is
specialized both to finite zero-winding torus lifts and to every full-plane
weak cluster point of the positive-even zero-winding sequence.

An explicit finite-arrow-cylinder event is included. Positive mass is kept as
a separate hypothesis in the probability-law statement; the algebraic measure
identity also holds in the zero-mass case, when both conditioned measures vanish.

This is a conditional symmetry identity, not a DLR/Gibbs property, not a domain
Markov theorem, and not a proof of `celiso`. In particular it does not assert
cancellation of the mixed forward-gradient entry or of the previously computed
nonzero original-cell `pp`/`qq` off-diagonal entries.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.CelisoSymmetry

open InfiniteVolume TorusLimit

noncomputable section

/-- Mean of a literal oriented normalized-height forward gradient. -/
noncomputable def heightGradientMean (μ : Measure Environment)
    (i : Axis) (x : Lattice) : ℝ :=
  ∫ ω, heightGradient i x ω ∂μ

/-- Centered covariance of two literal normalized-height forward gradients. -/
noncomputable def heightGradientCovariance (μ : Measure Environment)
    (i j : Axis) (x y : Lattice) : ℝ :=
  ∫ ω, (heightGradient i x ω - heightGradientMean μ i x) *
    (heightGradient j y ω - heightGradientMean μ j y) ∂μ

/-- A finite arrow cylinder, with prescribed integer arrow values on `S`.
Only finitely many coordinates occur in its definition. -/
def finiteArrowEvent (S : Finset (Axis × Lattice))
    (a : Axis × Lattice → ℤ) : Set Environment :=
  {ω | ∀ q ∈ S, arrow q.1 ω q.2 = a q}

lemma measurableSet_finiteArrowEvent (S : Finset (Axis × Lattice))
    (a : Axis × Lattice → ℤ) : MeasurableSet (finiteArrowEvent S a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp [finiteArrowEvent]
  | @insert q S hq ih =>
      have hqs : MeasurableSet {ω : Environment | arrow q.1 ω q.2 = a q} :=
        measurableSet_eq_fun (measurable_arrow q.1 q.2) measurable_const
      rw [show finiteArrowEvent (insert q S) a =
        {ω : Environment | arrow q.1 ω q.2 = a q} ∩ finiteArrowEvent S a by
          ext ω
          simp [finiteArrowEvent]]
      exact hqs.inter ih

/-- Conditioning commutes with transposition on an invariant measure. -/
lemma measurePreserving_transpose_cond {μ : Measure Environment}
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    {C : Set Environment} (hC : MeasurableSet C) :
    MeasurePreserving transposeEnvironment (μ[|transposeEnvironment ⁻¹' C]) (μ[|C]) := by
  refine ⟨measurable_transposeEnvironment, ?_⟩
  calc
    Measure.map transposeEnvironment (μ[|transposeEnvironment ⁻¹' C]) =
        (Measure.map transposeEnvironment μ)[|C] := by
      ext t ht
      rw [Measure.map_apply measurable_transposeEnvironment ht,
        ProbabilityTheory.cond_apply (hC.preimage measurable_transposeEnvironment),
        ProbabilityTheory.cond_apply hC,
        Measure.map_apply measurable_transposeEnvironment hC,
        Measure.map_apply measurable_transposeEnvironment (hC.inter ht),
        ← Set.preimage_inter]
    _ = μ[|C] := by rw [htrans.map_eq]

/-- On a transpose-invariant probability law, positive-mass conditioning gives
probability measures on both sides of the preceding transport statement. -/
lemma cond_transpose_probability {μ : Measure Environment} [IsProbabilityMeasure μ]
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    {C : Set Environment} (hC : MeasurableSet C) (hpos : μ C ≠ 0) :
    IsProbabilityMeasure (μ[|transposeEnvironment ⁻¹' C]) ∧
      IsProbabilityMeasure (μ[|C]) := by
  have hmass : μ (transposeEnvironment ⁻¹' C) = μ C := by
    calc
      μ (transposeEnvironment ⁻¹' C) = Measure.map transposeEnvironment μ C :=
        (Measure.map_apply measurable_transposeEnvironment hC).symm
      _ = μ C := by rw [htrans.map_eq]
  exact ⟨ProbabilityTheory.cond_isProbabilityMeasure (by rwa [hmass]),
    ProbabilityTheory.cond_isProbabilityMeasure hpos⟩

/-- Transposition negates and swaps a conditional gradient mean. -/
lemma heightGradientMean_transpose {μ ν : Measure Environment}
    (htrans : MeasurePreserving transposeEnvironment μ ν) (i : Axis) (x : Lattice) :
    heightGradientMean μ i x =
      -heightGradientMean ν (axisSwap i) (swapPoint x) := by
  have hcomp := MeasurePreserving.integral_comp' (f := transposeMeasurableEquiv) htrans
    (fun ω => heightGradient (axisSwap i) (swapPoint x) ω)
  dsimp only [transposeMeasurableEquiv] at hcomp
  unfold heightGradientMean
  rw [← hcomp, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with ω
  change heightGradient i x ω =
    -heightGradient (axisSwap i) (swapPoint x) (transposeEnvironment ω)
  have hdouble (z : Lattice) : swapPoint (swapPoint z) = z := rfl
  simp only [heightGradient_transpose, axisSwap_axisSwap, hdouble, neg_neg]

/-- Exact transport of centered gradient covariance under transposition. -/
lemma heightGradientCovariance_transpose {μ ν : Measure Environment}
    (htrans : MeasurePreserving transposeEnvironment μ ν)
    (i j : Axis) (x y : Lattice) :
    heightGradientCovariance μ i j x y =
      heightGradientCovariance ν (axisSwap i) (axisSwap j) (swapPoint x) (swapPoint y) := by
  have hcomp := MeasurePreserving.integral_comp' (f := transposeMeasurableEquiv) htrans
    (fun ω => (heightGradient (axisSwap i) (swapPoint x) ω -
        heightGradientMean ν (axisSwap i) (swapPoint x)) *
      (heightGradient (axisSwap j) (swapPoint y) ω -
        heightGradientMean ν (axisSwap j) (swapPoint y)))
  dsimp only [transposeMeasurableEquiv] at hcomp
  unfold heightGradientCovariance
  rw [← hcomp]
  apply integral_congr_ae
  filter_upwards [] with ω
  have hi := heightGradientMean_transpose htrans i x
  have hj := heightGradientMean_transpose htrans j y
  have hi' : heightGradientMean ν (axisSwap i) (swapPoint x) =
      -heightGradientMean μ i x := by linarith
  have hj' : heightGradientMean ν (axisSwap j) (swapPoint y) =
      -heightGradientMean μ j y := by linarith
  have hdouble (z : Lattice) : swapPoint (swapPoint z) = z := rfl
  change (heightGradient i x ω - heightGradientMean μ i x) *
      (heightGradient j y ω - heightGradientMean μ j y) =
    (heightGradient (axisSwap i) (swapPoint x) (transposeEnvironment ω) -
        heightGradientMean ν (axisSwap i) (swapPoint x)) *
      (heightGradient (axisSwap j) (swapPoint y) (transposeEnvironment ω) -
        heightGradientMean ν (axisSwap j) (swapPoint y))
  rw [heightGradient_transpose, heightGradient_transpose, hi', hj']
  simp only [axisSwap_axisSwap, hdouble]
  ring

/-- Conditional centered covariance on every finite zero-winding torus lift. -/
theorem heightGradientCovariance_zeroWindingFiniteVolume_cond_transpose
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    {C : Set Environment} (hC : MeasurableSet C) (i j : Axis) (x y : Lattice) :
    heightGradientCovariance
        ((zeroWindingFiniteVolumeMeasure n)[|transposeEnvironment ⁻¹' C]) i j x y =
      heightGradientCovariance ((zeroWindingFiniteVolumeMeasure n)[|C])
        (axisSwap i) (axisSwap j) (swapPoint x) (swapPoint y) := by
  exact heightGradientCovariance_transpose
    (measurePreserving_transpose_cond
      (measurePreserving_transpose_zeroWindingFiniteVolume n) hC) i j x y

/-- Conditional centered covariance at every actual full-plane zero-winding
weak cluster point. -/
theorem heightGradientCovariance_zeroWinding_cluster_cond_transpose
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    {C : Set Environment} (hC : MeasurableSet C) (i j : Axis) (x y : Lattice) :
    heightGradientCovariance
        ((π : Measure Environment)[|transposeEnvironment ⁻¹' C]) i j x y =
      heightGradientCovariance ((π : Measure Environment)[|C])
        (axisSwap i) (axisSwap j) (swapPoint x) (swapPoint y) := by
  exact heightGradientCovariance_transpose
    (measurePreserving_transpose_cond
      (measurePreserving_transpose_of_zeroWinding_cluster hlim) hC) i j x y

/-- Full-plane conditional covariance after conditioning on an explicit finite
arrow cylinder. No positive-mass or Gibbs assumption is hidden in the statement. -/
theorem heightGradientCovariance_zeroWinding_cluster_finiteArrow_cond_transpose
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (S : Finset (Axis × Lattice)) (a : Axis × Lattice → ℤ)
    (i j : Axis) (x y : Lattice) :
    heightGradientCovariance
        ((π : Measure Environment)[|transposeEnvironment ⁻¹' finiteArrowEvent S a]) i j x y =
      heightGradientCovariance ((π : Measure Environment)[|finiteArrowEvent S a])
        (axisSwap i) (axisSwap j) (swapPoint x) (swapPoint y) := by
  exact heightGradientCovariance_zeroWinding_cluster_cond_transpose hlim
    (measurableSet_finiteArrowEvent S a) i j x y

/-- Nondegenerate full-plane finite-arrow conditioning package: both laws are
probability measures and their centered gradient covariances transpose exactly. -/
theorem zeroWinding_cluster_finiteArrow_conditional_package
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (S : Finset (Axis × Lattice)) (a : Axis × Lattice → ℤ)
    (hpos : (π : Measure Environment) (finiteArrowEvent S a) ≠ 0)
    (i j : Axis) (x y : Lattice) :
    IsProbabilityMeasure
        ((π : Measure Environment)[|transposeEnvironment ⁻¹' finiteArrowEvent S a]) ∧
      IsProbabilityMeasure ((π : Measure Environment)[|finiteArrowEvent S a]) ∧
      heightGradientCovariance
          ((π : Measure Environment)[|transposeEnvironment ⁻¹' finiteArrowEvent S a]) i j x y =
        heightGradientCovariance ((π : Measure Environment)[|finiteArrowEvent S a])
          (axisSwap i) (axisSwap j) (swapPoint x) (swapPoint y) := by
  have hC := measurableSet_finiteArrowEvent S a
  have hprob := cond_transpose_probability
    (measurePreserving_transpose_of_zeroWinding_cluster hlim) hC hpos
  exact ⟨hprob.1, hprob.2,
    heightGradientCovariance_zeroWinding_cluster_finiteArrow_cond_transpose
      hlim S a i j x y⟩

end
end SquareIce.CelisoSymmetry
