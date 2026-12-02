import SquareIce.TorusLimit.DKKLMHighHeightCircuitTransport
import SquareIce.TorusLimit.DKKLMSmallScaleCircuitLaw
import SquareIce.TorusLimit.DKKLMHighHeightScaling
import SquareIce.TorusLimit.E8PlanarConditionalTransport
import SquareIce.TorusLimit.AdaptiveGeometricConditioning

set_option warningAsError true

/-!
# One normalization for the small- and large-scale circuit estimates

The small-scale theorem is stated with real conditional probabilities, while
its 44-level counterpart is stated with `ENNReal` probabilities on one full
exterior fibre.  This file puts both conclusions on the same normalized
both-zero law, conditioned on the same positive open-circuit reveal, before
taking their minimum.

The high-height counting estimate is still an explicit hypothesis.  Nothing
below proves DCKMO's free-energy estimate, the flat-square height-102 bound,
the low-to-high intermediate circuit construction, or (330)/(331).
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.NormalizedCircuitLaw

open InfiniteVolume GeometricPartialCircuit DKKLMPolarExplored
open SquareIce.PartialCircuitBlocking
open SquareIce.TorusLimit.DKKLMAuxiliary.PlanarCircuitTransport
open SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport
open SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior
open SquareIce.TorusLimit.DKKLMAuxiliary.SmallScaleWitnesses

variable {L : ℕ} [NeZero L]

/-- Convert a real-valued conditional lower bound on a finite PMF to the
`ENNReal` formulation used by the planar-fibre transport.  Positivity of the
conditioning event makes both denominator conventions nondegenerate. -/
theorem ofReal_le_toOuterMeasure_div_of_measureReal_le
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : PMF α) (C P : Set α) {δ : ℝ}
    (hC : 0 < μ.toOuterMeasure C)
    (hδ : δ ≤ μ.toMeasure.real P / μ.toMeasure.real C) :
    ENNReal.ofReal δ ≤ μ.toOuterMeasure P / μ.toOuterMeasure C := by
  have hmeasure (S : Set α) : μ.toMeasure.real S = (μ.toOuterMeasure S).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (Set.toFinite S).measurableSet]
  have hfin : μ.toOuterMeasure P / μ.toOuterMeasure C ≠ ∞ :=
    ENNReal.div_ne_top (CircuitBoundReduction.pmf_toOuterMeasure_ne_top μ P) hC.ne'
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).2
  rw [hmeasure, hmeasure, ← ENNReal.toReal_div] at hδ
  exact hδ

/-- The explicit common constant: the established bounded-scale constant in
`ℝ`, transported without rounding, and the large-scale fibre-count constant. -/
noncomputable def smallLargeCircuitConstant (c : ℝ≥0) (N : ℕ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  min (ENNReal.ofReal (smallScaleCircuitConstant c N)) δ

lemma smallLargeCircuitConstant_pos {c : ℝ≥0} (hc : 1 ≤ c) (N : ℕ)
    {δ : ℝ≥0∞} (hδ : 0 < δ) : 0 < smallLargeCircuitConstant c N δ := by
  exact lt_min (ENNReal.ofReal_pos.mpr (smallScaleCircuitConstant_pos c hc N)) hδ

/-- The 44-level counting bound on one positive-contour exterior fibre gives
exactly the global positive-contour conditional bound.  Exterior support makes
the positive reveal constant on that fibre; the homogeneous Markov identity
then removes the fibre conditioning without changing the normalization. -/
theorem zeroWindingPMF_one_positiveBoundary_negativeCircuit_lower_bound_of_intermediateLevel_counting
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} {γ : List Lattice} (hL : Even L)
    (hD : InteriorInFundamentalSquare D) (G : CircuitBoundaryGeometry D γ)
    (hγ : ExteriorObservationCircuitSupport D γ)
    (a : ZeroWindingEnvironment L × Bool)
    (ha : squareIceAuxiliaryState a ∈ positiveBoundaryPreimage (L := L) γ)
    (seed : Lattice) (r R : ℕ) (δ : ℝ≥0∞)
    (hδ : δ * (Nat.card (PlanarHeightFibre D a) : ℝ≥0∞) ≤
      (Nat.card (intermediateLevelFamilyEvent (D := D) a seed r R) : ℝ≥0∞)) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let Q := positiveBoundaryPreimage (L := L) γ
    let U := negativeCircuitPreimage D seed r R
    δ ≤ p (Q ∩ U) / p Q := by
  let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
  let Q := positiveBoundaryPreimage (L := L) γ
  let U := negativeCircuitPreimage D seed r R
  let F := polarExteriorFibre D (squareIceAuxiliaryState a)
  have hFsub : F ⊆ Q :=
    GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry.polarExteriorFibre_subset_of_isPolarExteriorEvent
      (isPolarExteriorEvent_positiveBoundaryPreimage hL D γ hγ) ha
  have hFpos : 0 < p F := zeroWindingPMF_one_exteriorFibre_pos D a
  have hQF : Q ∩ F = F := Set.inter_eq_right.mpr hFsub
  have hQUF : Q ∩ (U ∩ F) = U ∩ F := by
    apply Set.inter_eq_right.mpr
    exact fun _ h => hFsub h.2
  have hhigh : δ ≤ p (U ∩ F) / p F := by
    exact zeroWindingPMF_one_exteriorFibre_negativeCircuit_lower_bound_of_intermediateLevel_counting
      hL hD a seed r R δ hδ
  have hQpos : 0 < p Q := hFpos.trans_le (measure_mono hFsub)
  have hmarkov := zeroWindingPMF_positiveBoundary_negativeCircuit_exterior_conditional
    hL hD G 1 le_rfl seed r R (squareIceAuxiliaryState a)
  have hlocal : p (Q ∩ (U ∩ F)) / p (Q ∩ F) = p (Q ∩ U) / p Q := by
    apply hmarkov
    rw [hQF]
    exact hFpos
  change δ ≤ p (Q ∩ U) / p Q
  calc
    δ ≤ p (U ∩ F) / p F := hhigh
    _ = p (Q ∩ (U ∩ F)) / p (Q ∩ F) := by rw [hQUF, hQF]
    _ = p (Q ∩ U) / p Q := hlocal

/-- **Common small/large circuit law on the literal both-zero measure.**
For `r ≤ N`, the proof uses only the accepted canonical small-scale event.
For `N < r`, it uses the literal 44-level counting premise on the same
positive-contour fibre.  Both branches conclude with the same annulus
parameters `(r,R)` and the same denominator. -/
theorem smallLargeCircuitConstant_le_zeroWinding_negativeCircuitConditionalProbability
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} {γ : List Lattice} (hL : Even L)
    (hD : InteriorInFundamentalSquare D) (G : CircuitBoundaryGeometry D γ)
    (hγ : ExteriorObservationCircuitSupport D γ)
    (a : ZeroWindingEnvironment L × Bool)
    (ha : squareIceAuxiliaryState a ∈ positiveBoundaryPreimage (L := L) γ)
    (N : ℕ) (δ : ℝ≥0∞)
    (hlarge : ∀ (seed : Lattice) (r R : ℕ), N < r →
      δ * (Nat.card (PlanarHeightFibre D a) : ℝ≥0∞) ≤
        (Nat.card (intermediateLevelFamilyEvent (D := D) a seed r R) : ℝ≥0∞))
    (h : ∃ s ∈ (positiveCircuitReveal hL G.shape).event,
      s ∈ (spinPMF L 1 le_rfl).support)
    (seed : Lattice) {r R : ℕ} (hr : 4 ≤ r)
    (hR : R = smallScaleOuter r)
    (hsupp : ∀ w ∈ smallScaleCircuit seed r, D.Inside w)
    (hfree : ∀ q ∈ circuitSquareIndices (smallScaleCircuit seed r),
      q ∉ (positiveCircuitReveal hL G.shape).edgeSupport)
    (hP : 0 < (zeroWindingPMF L 1 le_rfl).toOuterMeasure
      (includeZeroWinding ⁻¹' e8OpenBoundaryEvent D
        (positiveCircuitReveal hL G.shape).edgeSupport)) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let Q := positiveBoundaryPreimage (L := L) γ
    smallLargeCircuitConstant 1 N δ ≤ p (Q ∩ negativeCircuitPreimage D seed r R) / p Q := by
  let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
  let Q := positiveBoundaryPreimage (L := L) γ
  let U := negativeCircuitPreimage D seed r R
  have hQpos : 0 < p Q := by
    have hFpos : 0 < p (polarExteriorFibre D (squareIceAuxiliaryState a)) :=
      zeroWindingPMF_one_exteriorFibre_pos D a
    have hFsub : polarExteriorFibre D (squareIceAuxiliaryState a) ⊆ Q :=
      GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry.polarExteriorFibre_subset_of_isPolarExteriorEvent
        (isPolarExteriorEvent_positiveBoundaryPreimage hL D γ hγ) ha
    exact hFpos.trans_le (measure_mono hFsub)
  by_cases hrlarge : N < r
  · exact (min_le_right _ _).trans
      (zeroWindingPMF_one_positiveBoundary_negativeCircuit_lower_bound_of_intermediateLevel_counting
        hL hD G hγ a ha seed r R δ (hlarge seed r R hrlarge))
  · have hrN' : r ≤ N := le_of_not_gt hrlarge
    have hsmallreal := smallScaleCircuitConstant_le_zeroWinding_negativeCircuitConditionalProbability
      hL hD (G.isHomogeneousOpenReveal hL) 1 le_rfl h seed hr hrN' hsupp hfree hP
    have hsmall : ENNReal.ofReal (smallScaleCircuitConstant 1 N) ≤ p (Q ∩ U) / p Q := by
      apply ofReal_le_toOuterMeasure_div_of_measureReal_le
          (zeroWindingPMF L 1 le_rfl) Q (Q ∩ U) hQpos
      change smallScaleCircuitConstant 1 N ≤
        (zeroWindingPMF L 1 le_rfl).toMeasure.real
          (Q ∩ negativeCircuitPreimage D seed r R) /
        (zeroWindingPMF L 1 le_rfl).toMeasure.real Q
      dsimp only [Q]
      rw [hR, positiveBoundaryPreimage_eq_e8OpenBoundaryEvent hL G]
      simpa only using hsmallreal
    exact (min_le_left _ _).trans hsmall

end SquareIce.TorusLimit.DKKLMAuxiliary.NormalizedCircuitLaw
