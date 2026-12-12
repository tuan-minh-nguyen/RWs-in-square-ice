import SquareIce.DKKLM.FiniteEnergy.ExteriorFiniteEnergy
import SquareIce.TorusLimit.E8WindowAssociation
import SquareIce.TorusLimit.E8WindowCircuitComparison

set_option warningAsError true

/-!
# Both-zero transport of the changing-exterior opening estimate

This module identifies the reveal-conditioned normalized projected mass with
its E8 conditional mass and retains literal both-zero winding when the signed
events are interior. The negative-spin conditioning is not removed.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open GeometricPartialCircuit
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected

variable {L : ℕ} [NeZero L]

private theorem pmf_outer_filter {α : Type*} (p : PMF α) (S T : Set α)
    (h : ∃ x ∈ T, x ∈ p.support) :
    (p.filter T h).toOuterMeasure S = p.toOuterMeasure (S ∩ T) / p.toOuterMeasure T := by
  classical
  rw [PMF.toOuterMeasure_apply]
  calc
    _ = ∑' x, (S ∩ T).indicator p x * (∑' y, T.indicator p y)⁻¹ := by
      apply tsum_congr
      intro x
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [hs, ht]
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply,
        ← PMF.toOuterMeasure_apply, div_eq_mul_inv]

/-- The normalized projected reveal law has the exact E8 conditional mass. -/
theorem normalizedProjected_toOuterMeasure_event_eq_e8
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) {R : EvenSpinReveal L}
    (hR : IsHomogeneousOpenReveal D R)
    (c : ℝ≥0) (hc : 1 ≤ c) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (A : Set (TorusSignedState L)) :
    (normalizedProjectedTorusSignedPMF L hL c hc R h).toOuterMeasure A =
      (e8PMF L c hc).toOuterMeasure
        (e8OpenBoundaryEvent D R.edgeSupport ∩ e8SignedEvent A) /
      (e8PMF L c hc).toOuterMeasure (e8OpenBoundaryEvent D R.edgeSupport) := by
  let p := e8PMF L c hc
  let T := toSpinState ⁻¹' R.event
  have hP : ∀ a ∈ p.support,
      (a ∈ e8OpenBoundaryEvent D R.edgeSupport ↔ toSpinState a ∈ R.event) :=
    fun _ ha => hR.event_iff c hc ha
  have heq (S : Set (State L)) : p.toOuterMeasure (S ∩ T) =
      p.toOuterMeasure (e8OpenBoundaryEvent D R.edgeSupport ∩ S) := by
    apply p.toOuterMeasure_apply_eq_of_inter_support_eq
    ext a
    constructor
    · rintro ⟨⟨hs, ht⟩, ha⟩
      exact ⟨⟨(hP a ha).mpr ht, hs⟩, ha⟩
    · rintro ⟨⟨hp, hs⟩, ha⟩
      exact ⟨⟨hs, (hP a ha).mp hp⟩, ha⟩
  have hd : p.toOuterMeasure T =
      p.toOuterMeasure (e8OpenBoundaryEvent D R.edgeSupport) := by
    simpa only [Set.univ_inter, Set.inter_univ] using heq Set.univ
  rw [← map_filter_reveal_eq_normalizedProjectedTorusSignedPMF L hL c hc R h,
    PMF.toOuterMeasure_map_apply, pmf_outer_filter _ _ _ h]
  simp only [spinPMF, PMF.toOuterMeasure_map_apply, Set.preimage_inter]
  change p.toOuterMeasure (e8SignedEvent A ∩ T) / p.toOuterMeasure T = _
  rw [heq, hd]

/-- Requiring negative spins on a fixed circuit, without any edge opening. -/
def negativeSpinEvent (γ : List Lattice) : Set (TorusSignedState L) :=
  {z | ∀ u ∈ γ, z.1 (vertexMod L u) = false}

omit [NeZero L] in
/-- The unrestricted exterior with no opened edges is exactly the negative-spin
interior event. -/
lemma exteriorOpenEvent_univ_empty_eq_negativeSpinEvent (γ : List Lattice) :
    exteriorOpenEvent (L := L) (negativeCircuitExterior (L := L) Set.univ γ) ∅ =
      negativeSpinEvent (L := L) γ := by
  ext z
  simp [exteriorOpenEvent, negativeCircuitExterior, negativeSpinEvent]

private theorem measureReal_pmf {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (A : Set α) :
    μ.toMeasure.real A = (μ.toOuterMeasure A).toReal := by
  rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    (Set.toFinite _).measurableSet]


private theorem signedSpin_congr {D : PolarDomain L} (hL : Even L)
    {a b : State L}
    (hs : ∀ v : Vertex L, EvenFace (vertexRep L v) →
      v ∈ D.interior ∨ D.boundarySign v ≠ none → torusSpin a.1 v = torusSpin b.1 v)
    {u : Lattice} (hu : EvenFace u) (huD : D.Inside u) :
    (toSignedState (toSpinState a)).1 (vertexMod L u) =
      (toSignedState (toSpinState b)).1 (vertexMod L u) := by
  have hevr : EvenFace (vertexRep L (vertexMod L u)) :=
    (evenFace_vertexMod_iff hL (vertexMod_vertexRep L (vertexMod L u)).symm).mp hu
  change evenSpinRepresentative (torusSpin a.1) (vertexMod L u) =
    evenSpinRepresentative (torusSpin b.1) (vertexMod L u)
  rw [evenSpinRepresentative, evenSpinRepresentative, if_pos hevr, if_pos hevr,
    hs _ hevr (Or.inl huD)]

private theorem signedMinus_congr {D : PolarDomain L} (hL : Even L)
    {a b : State L}
    (hs : ∀ v : Vertex L, EvenFace (vertexRep L v) →
      v ∈ D.interior ∨ D.boundarySign v ≠ none → torusSpin a.1 v = torusSpin b.1 v)
    (he : ∀ q : Vertex L, D.InsideSquare q ∨ D.CrossingSquare q →
      (q ∈ a.2 ↔ q ∈ b.2))
    {q : Vertex L} (hq : D.InsideSquare q ∨ D.CrossingSquare q) :
    (toSignedState (toSpinState a)).2.2 q = (toSignedState (toSpinState b)).2.2 q := by
  classical
  have h := spinEvenEndpoints_inside_or_marked hq
  have h₁ := hs _ (evenFace_spinEvenEndpoints_fst hL q) h.1
  have h₂ := hs _ (evenFace_spinEvenEndpoints_snd hL q) h.2
  change decide (q ∈ spinSignedOpenEdges (torusSpin a.1) a.2 false) =
    decide (q ∈ spinSignedOpenEdges (torusSpin b.1) b.2 false)
  rw [decide_eq_decide]
  have hm (x : State L) : q ∈ spinSignedOpenEdges (torusSpin x.1) x.2 false ↔
      q ∈ x.2 ∧ torusSpin x.1 (spinEvenEndpoints L q).1 = false ∧
        torusSpin x.1 (spinEvenEndpoints L q).2 = false := Finset.mem_filter
  rw [hm a, hm b, he q hq, h₁, h₂]

/-- Negative spins on circuit vertices supported in the polar interior form an
E8-window interior event. -/
theorem isE8WindowInteriorEvent_negativeSpinEvent
    {D : PolarDomain L} (hL : Even L) {γ : List Lattice}
    (hγ : γ.Forall EvenFace) (hsupp : ∀ u ∈ γ, D.Inside u) :
    IsE8WindowInteriorEvent D (e8SignedEvent (negativeSpinEvent γ)) := by
  intro a b _ha _hb hs _he
  change (∀ u ∈ γ, (toSignedState (toSpinState a)).1 (vertexMod L u) = false) ↔
    (∀ u ∈ γ, (toSignedState (toSpinState b)).1 (vertexMod L u) = false)
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  rw [signedSpin_congr hL hs (List.forall_iff_forall_mem.mp hγ u hu) (hsupp u hu)]

/-- A fixed negative signed circuit with full interior observation support is
an E8-window interior event. -/
theorem isE8WindowInteriorEvent_negativeFullOpenCircuitEvent
    {D : PolarDomain L} (hL : Even L) {γ : List Lattice}
    (hsupp : InteriorObservationCircuitSupport D γ) :
    IsE8WindowInteriorEvent D (e8SignedEvent (negativeFullOpenCircuitEvent γ)) := by
  intro a b _ha _hb hs he
  change OpenObservationCircuit (toSignedState (toSpinState a)).1
      (toSignedState (toSpinState a)).2.2 false γ ↔
    OpenObservationCircuit (toSignedState (toSpinState b)).1
      (toSignedState (toSpinState b)).2.2 false γ
  have hspin (x y : State L)
      (hxy : ∀ v : Vertex L, EvenFace (vertexRep L v) →
        v ∈ D.interior ∨ D.boundarySign v ≠ none → torusSpin x.1 v = torusSpin y.1 v)
      (C : ObservationCircuitShape γ) :
      (∀ u ∈ γ, (toSignedState (toSpinState x)).1 (vertexMod L u) = false) ↔
        (∀ u ∈ γ, (toSignedState (toSpinState y)).1 (vertexMod L u) = false) := by
    apply forall_congr'
    intro u
    apply forall_congr'
    intro hu
    rw [signedSpin_congr hL hxy (List.forall_iff_forall_mem.mp C.1 u hu)
      (hsupp.1 u hu)]
  constructor
  · rintro ⟨C, hσ, hindex, hω⟩
    refine ⟨C, (hspin a b hs C).mp hσ, hindex, ?_⟩
    intro u v q hp hq
    rw [← signedMinus_congr hL hs he (Or.inl (hsupp.2 u v q hp hq))]
    exact hω u v q hp hq
  · rintro ⟨C, hσ, hindex, hω⟩
    refine ⟨C, (hspin a b hs C).mpr hσ, hindex, ?_⟩
    intro u v q hp hq
    rw [signedMinus_congr hL hs he (Or.inl (hsupp.2 u v q hp hq))]
    exact hω u v q hp hq

/-- Ratio form of conditioning every preimage on the literal zero-winding event. -/
private theorem zeroWinding_outer_conditional [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) (S T : Set (State L)) :
    (zeroWindingPMF L c hc).toOuterMeasure (includeZeroWinding ⁻¹' S) /
        (zeroWindingPMF L c hc).toOuterMeasure (includeZeroWinding ⁻¹' T) =
      (e8PMF L c hc).toOuterMeasure (S ∩ zeroWindingEvent L) /
        (e8PMF L c hc).toOuterMeasure (T ∩ zeroWindingEvent L) := by
  let μ := (e8PMF L c hc).toOuterMeasure
  let W := zeroWindingEvent L
  have h0 : μ W ≠ 0 := by
    intro hzero
    obtain ⟨a, ha, hsa⟩ := zeroWindingEvent_meets_support L c hc
    exact Set.disjoint_left.mp ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mp hzero) hsa ha
  have ht : μ W ≠ ∞ := CircuitBoundReduction.pmf_toOuterMeasure_ne_top _ _
  rw [zeroWindingPMF_apply_preimage, zeroWindingPMF_apply_preimage]
  change (μ (S ∩ W) / μ W) / (μ (T ∩ W) / μ W) = μ (S ∩ W) / μ (T ∩ W)
  rw [div_eq_mul_inv (μ (S ∩ W)) (μ W), div_eq_mul_inv (μ (T ∩ W)) (μ W)]
  exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr ht)
    (ENNReal.inv_ne_top.mpr h0)

private theorem real_div_div (a b d : ℝ) (hd : d ≠ 0) : (a / d) / (b / d) = a / b := by
  field_simp [hd]


/-- The changing-exterior negative-circuit estimate on the literal both-zero
law. The positive open-boundary reveal is shared throughout. The additional
interior negative-spin conditioning is explicit and is not (331) by itself. -/
theorem pow_card_le_zeroWinding_negativeCircuitConditionalProbability
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R)
    (c : ℝ≥0) (hc : 1 ≤ c) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    {γ : List Lattice} (C : ObservationCircuitShape γ)
    (hsupp : InteriorObservationCircuitSupport D γ)
    (hfree : ∀ q ∈ circuitSquareIndices γ, q ∉ R.edgeSupport)
    (hQ : 0 < (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
      (exteriorOpenEvent (negativeCircuitExterior Set.univ γ) ∅))
    (hWV : 0 < (e8PMF L c hc).toOuterMeasure
      (e8OpenBoundaryEvent D R.edgeSupport ∩
        (e8SignedEvent (negativeSpinEvent γ) ∩ zeroWindingEvent L))) :
    let U := e8SignedEvent (negativeFullOpenCircuitEvent γ)
    let V := e8SignedEvent (negativeSpinEvent γ)
    let P := e8OpenBoundaryEvent D R.edgeSupport
    ((c : ℝ)⁻¹) ^ (circuitSquareIndices (L := L) γ).card ≤
      (zeroWindingPMF L c hc).toMeasure.real
          (includeZeroWinding ⁻¹' (P ∩ (U ∩ V))) /
        (zeroWindingPMF L c hc).toMeasure.real
          (includeZeroWinding ⁻¹' (P ∩ V)) := by
  dsimp only
  have hcore := pow_card_le_normalizedProjected_negativeCircuitConditionalProbability
    hL c hc R h C Set.univ hfree hQ
  rw [exteriorOpenEvent_univ_empty_eq_negativeSpinEvent] at hcore
  have hmass (A : Set (TorusSignedState L)) :
      (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real A =
        ((e8PMF L c hc).toOuterMeasure
          (e8OpenBoundaryEvent D R.edgeSupport ∩ e8SignedEvent A)).toReal /
        ((e8PMF L c hc).toOuterMeasure
          (e8OpenBoundaryEvent D R.edgeSupport)).toReal := by
    rw [measureReal_pmf, normalizedProjected_toOuterMeasure_event_eq_e8
      hL hR c hc h A, ENNReal.toReal_div]
  rw [hmass, hmass] at hcore
  have hP : 0 < (e8PMF L c hc).toOuterMeasure
      (e8OpenBoundaryEvent D R.edgeSupport) :=
    hWV.trans_le (measure_mono Set.inter_subset_left)
  have hPtop : (e8PMF L c hc).toOuterMeasure
      (e8OpenBoundaryEvent D R.edgeSupport) ≠ ∞ :=
    CircuitBoundReduction.pmf_toOuterMeasure_ne_top _ _
  have hd : ((e8PMF L c hc).toOuterMeasure
      (e8OpenBoundaryEvent D R.edgeSupport)).toReal ≠ 0 :=
    (ENNReal.toReal_pos hP.ne' hPtop).ne'
  rw [real_div_div _ _ _ hd] at hcore
  simp only [e8SignedEvent, Set.preimage_inter] at hcore
  have hcond := e8PMF_openBoundary_zeroWinding_conditional_inter
    hL hD c hc R.edgeSupport
    (isE8WindowInteriorEvent_negativeFullOpenCircuitEvent hL hsupp)
    (isE8WindowInteriorEvent_negativeSpinEvent hL C.1 hsupp.1) hWV
  have hcondR := congrArg ENNReal.toReal hcond
  simp only [ENNReal.toReal_div, Set.inter_assoc] at hcondR
  rw [measureReal_pmf, measureReal_pmf, ← ENNReal.toReal_div,
    zeroWinding_outer_conditional, ENNReal.toReal_div]
  simp only [Set.inter_assoc]
  rw [hcondR]
  exact hcore

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior
