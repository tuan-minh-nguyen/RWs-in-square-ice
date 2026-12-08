import SquareIce.TorusLimit.DKKLMBothZeroSpinRaise
import SquareIce.TorusLimit.ProtectiveFiniteFibre

set_option warningAsError true

/-!
# Native all-plus client on a proper period-32 reveal

The positive outer contour from `ProtectiveFiniteFibre` supplies a nonempty
exact reveal on the actual E8 spin law.  Four vertical even-face sites inside
that contour are outside its spin support.  The all-plus estimate therefore
has a nonempty conditioning event, a nonempty target strip and the actual
positive projected denominator.  It is a finite client, not the open
path-dependent (333) conclusion.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.Client

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open GeometricPartialCircuit ProtectiveFiniteFibre
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise

/-- A four-site vertical even-face strip inside the protective annulus. -/
noncomputable def smallWidthStrip : Finset (Vertex 32) :=
  {vertexMod 32 (16, 16), vertexMod 32 (16, 18),
    vertexMod 32 (16, 20), vertexMod 32 (16, 22)}

lemma smallWidthStrip_card : smallWidthStrip.card = 4 := by
  decide +kernel

/-- The exact supported positive-contour reveal used by the client. -/
noncomputable def outerReveal : EvenSpinReveal 32 :=
  positiveCircuitReveal (by decide) outerDomain_circuitBoundaryGeometry.shape

lemma outerReveal_supported :
    ∃ s ∈ outerReveal.event, s ∈ (spinPMF 32 1 le_rfl).support := by
  let s := toSpinState (includeZeroWinding finiteState)
  have hsR : s ∈ outerReveal.event := by
    have hm := finiteState_mem_positiveBoundary
    rw [positiveBoundaryPreimage_eq_circuitReveal (by decide)
      outerDomain_circuitBoundaryGeometry.shape] at hm
    exact hm
  have hw : stateWeight 1 (includeZeroWinding finiteState) = 1 := by
    simp [stateWeight, includeZeroWinding, finiteState, squareIceAuxiliaryState,
      ofZeroWinding, auxiliaryWeight_one (evenAgreements_union_oddAgreements _) _]
  have hs : s ∈ (spinPMF 32 1 le_rfl).support := by
    rw [PMF.mem_support_iff, spinPMF_apply_toSpinState 32 (by decide), hw]
    exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.coe_ne_top⟩
  exact ⟨s, hsR, hs⟩

lemma smallWidthStrip_notMem_outerReveal :
    ∀ x ∈ smallWidthStrip, x ∉ outerReveal.spinSupport := by
  intro x hx
  simp only [smallWidthStrip, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel

lemma smallWidthStrip_even :
    ∀ x ∈ smallWidthStrip, EvenFace (vertexRep 32 x) := by
  classical
  intro x hx
  simp only [smallWidthStrip, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals
    apply (evenFace_vertexMod_iff (L := 32) (by decide : Even 32)
      (vertexMod_vertexRep 32 _).symm).mp
    norm_num [EvenFace, Int.even_iff]

/-- The contour conditioning is proper on the canonical spin carrier: its
first outer-contour spin is fixed to `true`, unlike the all-false state. -/
theorem outerReveal_event_ne_univ : outerReveal.event ≠ Set.univ := by
  intro he
  let s : SpinState 32 := (fun _ => false, ∅)
  let v : Vertex 32 := vertexMod 32 (28, 16)
  have hv : v ∈ outerReveal.spinSupport := by
    decide +kernel
  have hs : s ∈ outerReveal.event := by
    rw [he]
    exact Set.mem_univ _
  have hval := hs.1 v hv
  have htrue : outerReveal.spinValue v = true := by
    decide +kernel
  rw [htrue] at hval
  exact Bool.noConfusion hval

/-- The exact all-plus lower bound on the genuine reveal-conditioned law. -/
theorem inv_32_pow_four_le_outerReveal_smallWidthStrip_allPlus :
    ((32 * ((1 : ℝ≥0) : ℝ) ^ 4) ^ 4)⁻¹ ≤
      (normalizedProjectedTorusSignedPMF 32 (by decide) 1 le_rfl
        outerReveal outerReveal_supported).toMeasure.real
        (signedPositiveSetEvent smallWidthStrip) := by
  simpa only [smallWidthStrip_card] using
    (inv_mul_le_normalizedProjected_measureReal_positiveSetEvent
      (L := 32) (by decide) 1 le_rfl outerReveal outerReveal_supported
      smallWidthStrip smallWidthStrip_notMem_outerReveal smallWidthStrip_even)

/-- Numerical form of the checked finite all-plus bound. -/
theorem one_div_1048576_le_outerReveal_smallWidthStrip_allPlus :
    (1 : ℝ) / 1048576 ≤
      (normalizedProjectedTorusSignedPMF 32 (by decide) 1 le_rfl
        outerReveal outerReveal_supported).toMeasure.real
        (signedPositiveSetEvent smallWidthStrip) := by
  have hm := inv_32_pow_four_le_outerReveal_smallWidthStrip_allPlus
  norm_num at hm ⊢
  exact hm

/-- The all-plus strip has strictly positive mass; this cannot be an empty
numerator or a zero-denominator assertion. -/
theorem outerReveal_smallWidthStrip_allPlus_pos :
    0 < (normalizedProjectedTorusSignedPMF 32 (by decide) 1 le_rfl
      outerReveal outerReveal_supported).toMeasure.real
      (signedPositiveSetEvent smallWidthStrip) := by
  exact normalizedProjected_positiveSetEvent_pos (L := 32) (by decide) 1 le_rfl
    outerReveal outerReveal_supported smallWidthStrip
    smallWidthStrip_notMem_outerReveal smallWidthStrip_even

/-- The projected normalizer appearing in the exact measure formula is
strictly positive on this client. -/
theorem outerReveal_projectedTotalMass_pos :
    0 < totalMass (projectedTorusSignedJointWeight (by decide : Even 32)
      (1 : ℝ) outerReveal) := by
  exact totalMass_projectedTorusSignedJointWeight_pos 32 (by decide) 1 le_rfl
    outerReveal outerReveal_supported

/-- The outer reveal is the canonical homogeneous positive reveal. -/
theorem outerReveal_homogeneous :
    IsHomogeneousOpenReveal outerDomain outerReveal :=
  outerDomain_circuitBoundaryGeometry.isHomogeneousOpenReveal (by decide : Even 32)

/-- Every vertex of the actual inner diamond is an even face. -/
theorem innerCircuit_evenFaces : innerCircuit.Forall EvenFace := by
  apply List.forall_iff_forall_mem.mpr
  intro u hu
  exact (List.forall_iff_forall_mem.mp innerCircuit_flatOdd.1.1 u hu).1

/-- The actual positive boundary has nonzero mass on the both-zero carrier. -/
theorem outerReveal_zeroWinding_pos :
    0 < (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
      (includeZeroWinding ⁻¹' e8OpenBoundaryEvent outerDomain
        outerReveal.edgeSupport) := by
  let a := finiteState
  let s := toSpinState (includeZeroWinding a)
  have haE8 : includeZeroWinding a ∈ (e8PMF 32 1 le_rfl).support := by
    have hw : stateWeight 1 (includeZeroWinding a) = 1 := by
      simp [stateWeight, includeZeroWinding, a, finiteState, squareIceAuxiliaryState,
        ofZeroWinding, auxiliaryWeight_one (evenAgreements_union_oddAgreements _) _]
    rw [PMF.mem_support_iff, e8PMF_apply, hw]
    exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.coe_ne_top⟩
  have haP : includeZeroWinding a ∈
      e8OpenBoundaryEvent outerDomain outerReveal.edgeSupport := by
    apply (outerReveal_homogeneous.event_iff 1 le_rfl haE8).mpr
    have hm := finiteState_mem_positiveBoundary
    rw [positiveBoundaryPreimage_eq_circuitReveal (by decide)
      outerDomain_circuitBoundaryGeometry.shape] at hm
    exact hm
  have hatom : 0 < zeroWindingPMF 32 1 le_rfl a :=
    lt_of_le_of_ne bot_le (Ne.symm ((PMF.mem_support_iff _ _).mp finiteState_mem_support))
  have hsingle : zeroWindingPMF 32 1 le_rfl a ≤
      (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
        (includeZeroWinding ⁻¹' e8OpenBoundaryEvent outerDomain outerReveal.edgeSupport) := by
    calc
      zeroWindingPMF 32 1 le_rfl a = (zeroWindingPMF 32 1 le_rfl).toOuterMeasure {a} :=
        (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ ≤ _ := measure_mono (Set.singleton_subset_iff.mpr haP)
  exact hatom.trans_le hsingle

/-- Literal both-zero conditional ratio for all-plus spins on the actual
inner diamond.  No open-edge or negative-spin condition is added to it. -/
theorem innerCircuit_allPlus_conditional_lower_bound :
    let U := e8SignedEvent (positiveSpinEvent innerCircuit)
    let P := e8OpenBoundaryEvent outerDomain outerReveal.edgeSupport
    ((32 * ((1 : ℝ≥0) : ℝ) ^ 4) ^
      (selectedEvenSpinSet (L := 32) innerCircuit).card)⁻¹ ≤
      (zeroWindingPMF 32 1 le_rfl).toMeasure.real
        (includeZeroWinding ⁻¹' (P ∩ U)) /
      (zeroWindingPMF 32 1 le_rfl).toMeasure.real
        (includeZeroWinding ⁻¹' P) := by
  exact inv_mul_pow_le_zeroWinding_positiveSpinConditionalProbability
    (L := 32) (D := outerDomain) (R := outerReveal)
    (by decide) outerDomain_interiorMargin outerReveal_homogeneous
    1 le_rfl outerReveal_supported innerCircuit_evenFaces
    innerCircuit_support.1 outerReveal_zeroWinding_pos

/-- The both-zero all-plus conditional ratio is strictly positive as well. -/
theorem innerCircuit_allPlus_conditional_pos :
    let U := e8SignedEvent (positiveSpinEvent innerCircuit)
    let P := e8OpenBoundaryEvent outerDomain outerReveal.edgeSupport
    0 < (zeroWindingPMF 32 1 le_rfl).toMeasure.real
        (includeZeroWinding ⁻¹' (P ∩ U)) /
      (zeroWindingPMF 32 1 le_rfl).toMeasure.real
        (includeZeroWinding ⁻¹' P) := by
  dsimp only
  have hmain := innerCircuit_allPlus_conditional_lower_bound
  dsimp only at hmain
  have hδ : 0 < ((32 * ((1 : ℝ≥0) : ℝ) ^ 4) ^
    (selectedEvenSpinSet (L := 32) innerCircuit).card)⁻¹ := by positivity
  exact hδ.trans_le hmain

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.Client
