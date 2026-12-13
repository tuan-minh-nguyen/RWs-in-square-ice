import SquareIce.Analysis.Multipliers.StreamGradientEqMul1L2

/-!
# Summed nearest-neighbour differences of the massive stream correctors

This file proves the `p = 2` case of `eq:mul3` for both genuine phase-action
stream correctors. Each gradient convolution commutes with augmented
translation, and `eq:mul1` is applied to the translated input difference.
There is no spatial cutoff and no infinite series in the conclusion; the only
sum is over the four nearest-neighbour directions.

The general-`p` commutation identities and finite-sum reduction are also
proved. The numerical conclusion is only at `L²`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveHeat
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1L2

noncomputable section

/-- Apply one augmented translation simultaneously to all four face components
on the literal `PiLp` face-vector space. -/
noncomputable def phaseFaceTranslateLp (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (a : Lattice) :
    PiLp p (fun _ : Fin 4 => Lp ℂ p (law D)) →L[ℂ]
      PiLp p (fun _ : Fin 4 => Lp ℂ p (law D)) :=
  (PiLp.continuousLinearEquiv p ℂ (fun _ : Fin 4 => Lp ℂ p (law D))).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.piMap fun _ => (translateLp D p a).toContinuousLinearMap).comp
      (PiLp.continuousLinearEquiv p ℂ (fun _ : Fin 4 => Lp ℂ p (law D))).toContinuousLinearMap)

@[simp] lemma phaseFaceTranslateLp_apply (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (a : Lattice)
    (v : PiLp p (fun _ : Fin 4 => Lp ℂ p (law D))) (k : Fin 4) :
    phaseFaceTranslateLp D p a v k = translateLp D p a (v k) := rfl

/-- The operator `T_a - I` on the actual four-face `PiLp` space. -/
noncomputable def phaseFaceDifferenceLp (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (a : Lattice) :
    PiLp p (fun _ : Fin 4 => Lp ℂ p (law D)) →L[ℂ]
      PiLp p (fun _ : Fin 4 => Lp ℂ p (law D)) :=
  phaseFaceTranslateLp D p a - ContinuousLinearMap.id ℂ _

@[simp] lemma phaseFaceDifferenceLp_apply (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (a : Lattice)
    (v : PiLp p (fun _ : Fin 4 => Lp ℂ p (law D))) (k : Fin 4) :
    phaseFaceDifferenceLp D p a v k = translateLp D p a (v k) - v k := by
  simp [phaseFaceDifferenceLp]

/-- The four directed nearest neighbours, corresponding to `U` in the paper. -/
def cardinalDirectionFinset : Finset CardinalDirection :=
  {CardinalDirection.east, CardinalDirection.west,
    CardinalDirection.north, CardinalDirection.south}

@[simp] lemma mem_cardinalDirectionFinset (a : CardinalDirection) :
    a ∈ cardinalDirectionFinset := by
  cases a <;> simp [cardinalDirectionFinset]

/-- Translation of a gradient component of the first genuine corrector is the
same component evaluated at the translated input. -/
theorem translate_phaseComponentLp_streamCorrectorOne
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (a : Lattice) (k : Fin 4) (ψ : Lp ℂ p (law D)) :
    translateLp D p a (phaseComponentLp D p k (streamCorrectorOne D p μ ψ)) =
      phaseComponentLp D p k (streamCorrectorOne D p μ (translateLp D p a ψ)) := by
  change translateLp D p a
      (((phaseComponentLp D p k).comp (streamCorrectorOne D p μ)) ψ) =
    ((phaseComponentLp D p k).comp (streamCorrectorOne D p μ))
      (translateLp D p a ψ)
  rw [phaseComponentLp_comp_streamCorrectorOne D p hμ]
  exact congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L ψ)
    (convolutionOperator_comp_translate_comm D p a
      (summable_streamGradientKernelOne hμ k)).symm

/-- The corresponding commutation identity for the second corrector. -/
theorem translate_phaseComponentLp_streamCorrectorTwo
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (a : Lattice) (k : Fin 4) (ψ : Lp ℂ p (law D)) :
    translateLp D p a (phaseComponentLp D p k (streamCorrectorTwo D p μ ψ)) =
      phaseComponentLp D p k (streamCorrectorTwo D p μ (translateLp D p a ψ)) := by
  change translateLp D p a
      (((phaseComponentLp D p k).comp (streamCorrectorTwo D p μ)) ψ) =
    ((phaseComponentLp D p k).comp (streamCorrectorTwo D p μ))
      (translateLp D p a ψ)
  rw [phaseComponentLp_comp_streamCorrectorTwo D p hμ]
  exact congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L ψ)
    (convolutionOperator_comp_translate_comm D p a
      (summable_streamGradientKernelTwo hμ k)).symm

/-- The translated difference of the first whole face corrector is exactly the
face corrector of the translated input difference. -/
theorem phaseFaceDifference_streamCorrectorOne
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (a : Lattice) (ψ : Lp ℂ p (law D)) :
    phaseFaceDifferenceLp D p a
        (phaseFaceMapLp D p (streamCorrectorOne D p μ ψ)) =
      phaseFaceMapLp D p
        (streamCorrectorOne D p μ (translateLp D p a ψ - ψ)) := by
  apply PiLp.ext
  intro k
  change translateLp D p a (phaseComponentLp D p k (streamCorrectorOne D p μ ψ)) -
      phaseComponentLp D p k (streamCorrectorOne D p μ ψ) =
    phaseComponentLp D p k
      (streamCorrectorOne D p μ (translateLp D p a ψ - ψ))
  rw [map_sub, map_sub, translate_phaseComponentLp_streamCorrectorOne D p hμ]

/-- The same whole-vector difference identity for the second corrector. -/
theorem phaseFaceDifference_streamCorrectorTwo
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (a : Lattice) (ψ : Lp ℂ p (law D)) :
    phaseFaceDifferenceLp D p a
        (phaseFaceMapLp D p (streamCorrectorTwo D p μ ψ)) =
      phaseFaceMapLp D p
        (streamCorrectorTwo D p μ (translateLp D p a ψ - ψ)) := by
  apply PiLp.ext
  intro k
  change translateLp D p a (phaseComponentLp D p k (streamCorrectorTwo D p μ ψ)) -
      phaseComponentLp D p k (streamCorrectorTwo D p μ ψ) =
    phaseComponentLp D p k
      (streamCorrectorTwo D p μ (translateLp D p a ψ - ψ))
  rw [map_sub, map_sub, translate_phaseComponentLp_streamCorrectorTwo D p hμ]

/-- The input nearest-neighbour gradient seminorm used on the right of
`eq:mul3`, with its four terms explicitly summed. -/
noncomputable def nearestNeighbourInputSeminorm (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (ψ : Lp ℂ p (law D)) : ℝ :=
  ∑ a ∈ cardinalDirectionFinset, ‖translateLp D p (directionVector a) ψ - ψ‖

/-- General-`p` finite-sum reduction for the first corrector. Its only analytic
hypothesis is precisely `eq:mul1` with one constant at that exponent. -/
theorem sum_phaseFaceDifference_streamCorrectorOne_le_of_mul1
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (C : ℝ)
    (hmul1 : ∀ v : Lp ℂ p (law D),
      ‖phaseFaceMapLp D p (streamCorrectorOne D p μ v)‖ ≤ C * ‖v‖)
    (ψ : Lp ℂ p (law D)) :
    (∑ a ∈ cardinalDirectionFinset,
      ‖phaseFaceDifferenceLp D p (directionVector a)
        (phaseFaceMapLp D p (streamCorrectorOne D p μ ψ))‖) ≤
      C * nearestNeighbourInputSeminorm D p ψ := by
  unfold nearestNeighbourInputSeminorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _ha
  rw [phaseFaceDifference_streamCorrectorOne D p hμ]
  exact hmul1 _

/-- General-`p` finite-sum reduction for the second corrector. -/
theorem sum_phaseFaceDifference_streamCorrectorTwo_le_of_mul1
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (C : ℝ)
    (hmul1 : ∀ v : Lp ℂ p (law D),
      ‖phaseFaceMapLp D p (streamCorrectorTwo D p μ v)‖ ≤ C * ‖v‖)
    (ψ : Lp ℂ p (law D)) :
    (∑ a ∈ cardinalDirectionFinset,
      ‖phaseFaceDifferenceLp D p (directionVector a)
        (phaseFaceMapLp D p (streamCorrectorTwo D p μ ψ))‖) ≤
      C * nearestNeighbourInputSeminorm D p ψ := by
  unfold nearestNeighbourInputSeminorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _ha
  rw [phaseFaceDifference_streamCorrectorTwo D p hμ]
  exact hmul1 _

/-- One translated face difference of the first corrector already obeys the
mass-uniform `sqrt 5` estimate at `L²`. -/
theorem norm_phaseFaceDifference_streamCorrectorOne_two_le_sqrt_five
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (a : Lattice) (ψ : Lp ℂ 2 (law D)) :
    ‖phaseFaceDifferenceLp D 2 a
      (phaseFaceMapLp D 2 (streamCorrectorOne D 2 μ ψ))‖ ≤
        Real.sqrt 5 * ‖translateLp D 2 a ψ - ψ‖ := by
  rw [phaseFaceDifference_streamCorrectorOne D 2 hμ]
  exact norm_phaseFaceMapLp_streamCorrectorOne_two_le_sqrt_five D hμ _

/-- The corresponding single-direction estimate for the second corrector. -/
theorem norm_phaseFaceDifference_streamCorrectorTwo_two_le_sqrt_five
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (a : Lattice) (ψ : Lp ℂ 2 (law D)) :
    ‖phaseFaceDifferenceLp D 2 a
      (phaseFaceMapLp D 2 (streamCorrectorTwo D 2 μ ψ))‖ ≤
        Real.sqrt 5 * ‖translateLp D 2 a ψ - ψ‖ := by
  rw [phaseFaceDifference_streamCorrectorTwo D 2 hμ]
  exact norm_phaseFaceMapLp_streamCorrectorTwo_two_le_sqrt_five D hμ _

/-- **Actual `L²` `eq:mul3`, first corrector.** The left side is the sum of
four full `PiLp` face-vector norms. The right side is the literal summed
nearest-neighbour input seminorm, with no extra factor four. -/
theorem streamGradientEqMul3OneL2
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ 2 (law D)) :
    (∑ a ∈ cardinalDirectionFinset,
      ‖phaseFaceDifferenceLp D 2 (directionVector a)
        (phaseFaceMapLp D 2 (streamCorrectorOne D 2 μ ψ))‖) ≤
      Real.sqrt 5 * nearestNeighbourInputSeminorm D 2 ψ :=
  sum_phaseFaceDifference_streamCorrectorOne_le_of_mul1 D 2 hμ _
    (norm_phaseFaceMapLp_streamCorrectorOne_two_le_sqrt_five D hμ) ψ

/-- **Actual `L²` `eq:mul3`, second corrector**, with the same mass-uniform
constant and the actual full face-vector norm on every shifted term. -/
theorem streamGradientEqMul3TwoL2
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ 2 (law D)) :
    (∑ a ∈ cardinalDirectionFinset,
      ‖phaseFaceDifferenceLp D 2 (directionVector a)
        (phaseFaceMapLp D 2 (streamCorrectorTwo D 2 μ ψ))‖) ≤
      Real.sqrt 5 * nearestNeighbourInputSeminorm D 2 ψ :=
  sum_phaseFaceDifference_streamCorrectorTwo_le_of_mul1 D 2 hμ _
    (norm_phaseFaceMapLp_streamCorrectorTwo_two_le_sqrt_five D hμ) ψ

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3
