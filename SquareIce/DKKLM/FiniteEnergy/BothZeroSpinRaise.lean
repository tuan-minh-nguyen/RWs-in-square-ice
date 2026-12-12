import SquareIce.DKKLM.FiniteEnergy.SpinRaiseFiniteEnergy
import SquareIce.DKKLM.FiniteEnergy.BothZeroSpinLower

set_option warningAsError true

/-!
# Both-zero transport of the all-plus finite-energy estimate

A list of even vertices in the polar interior determines an E8-window
interior event.  Consequently the normalized projected all-plus estimate has
an exact ratio on the literal both-zero-winding law, conditional on the same
positive open boundary.  The list is fixed: no adaptive path or rectangle
recursion is asserted.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open GeometricPartialCircuit
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior

variable {L : ℕ} [NeZero L]

/-- Positive spins at the torus residues of a prescribed list of even faces. -/
def positiveSpinEvent (γ : List Lattice) : Set (TorusSignedState L) :=
  {z | ∀ u ∈ γ, z.1 (vertexMod L u) = true}

/-- The finite torus set selected by a prescribed list of faces. -/
noncomputable def selectedEvenSpinSet (γ : List Lattice) : Finset (Vertex L) := by
  classical
  exact γ.toFinset.image (vertexMod L)

lemma selectedEvenSpinSet_even (hL : Even L) {γ : List Lattice}
    (hγ : γ.Forall EvenFace) :
    ∀ x ∈ selectedEvenSpinSet (L := L) γ, EvenFace (vertexRep L x) := by
  classical
  intro x hx
  simp only [selectedEvenSpinSet, Finset.mem_image, List.mem_toFinset] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  exact (evenFace_vertexMod_iff hL (vertexMod_vertexRep L (vertexMod L u)).symm).mp
    (List.forall_iff_forall_mem.mp hγ u hu)

lemma selectedEvenSpinSet_notMem_spinSupport {D : PolarDomain L}
    {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R)
    {γ : List Lattice} (hsupp : ∀ u ∈ γ, D.Inside u) :
    ∀ x ∈ selectedEvenSpinSet (L := L) γ, x ∉ R.spinSupport := by
  classical
  intro x hx hxR
  simp only [selectedEvenSpinSet, Finset.mem_image, List.mem_toFinset] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  have hb : D.boundarySign (vertexMod L u) ≠ none := (hR.marked _).mp hxR
  exact D.boundary_outside u hb (hsupp u hu)

omit [NeZero L] in
lemma signedPositiveSetEvent_selectedEvenSpinSet (γ : List Lattice) :
    signedPositiveSetEvent (selectedEvenSpinSet (L := L) γ) = positiveSpinEvent γ := by
  classical
  ext z
  change (∀ x ∈ selectedEvenSpinSet (L := L) γ, z.1 x = true) ↔
    ∀ u ∈ γ, z.1 (vertexMod L u) = true
  constructor
  · intro hz u hu
    exact hz (vertexMod L u) (Finset.mem_image.mpr
      ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  · intro hz x hx
    simp only [selectedEvenSpinSet, Finset.mem_image, List.mem_toFinset] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    exact hz u hu

/-- Reading an interior even spin respects the E8-window exterior identity. -/
theorem selectedSignedSpin_congr {D : PolarDomain L} (hL : Even L)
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

/-- Positive spins on even faces in the polar interior form an E8-window
interior event; no opened-edge condition is added. -/
theorem isE8WindowInteriorEvent_positiveSpinEvent {D : PolarDomain L}
    (hL : Even L) {γ : List Lattice} (hγ : γ.Forall EvenFace)
    (hsupp : ∀ u ∈ γ, D.Inside u) :
    IsE8WindowInteriorEvent D (e8SignedEvent (positiveSpinEvent γ)) := by
  intro a b _ha _hb hs _he
  change (∀ u ∈ γ, (toSignedState (toSpinState a)).1 (vertexMod L u) = true) ↔
    (∀ u ∈ γ, (toSignedState (toSpinState b)).1 (vertexMod L u) = true)
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  rw [selectedSignedSpin_congr hL hs (List.forall_iff_forall_mem.mp hγ u hu) (hsupp u hu)]

/-- Real finite-PMF event mass written through its outer measure. -/
theorem measureReal_pmf_positiveSpin {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (A : Set α) :
    μ.toMeasure.real A = (μ.toOuterMeasure A).toReal := by
  rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    (Set.toFinite _).measurableSet]

/-- **Fixed-list all-plus lower bound on the literal both-zero law.**  The
conditioning is only the positive open-boundary reveal; the all-plus event is
in its numerator, not an additional denominator restriction. -/
theorem inv_mul_pow_le_zeroWinding_positiveSpinConditionalProbability
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R)
    (c : ℝ≥0) (hc : 1 ≤ c)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    {γ : List Lattice} (hγ : γ.Forall EvenFace) (hsupp : ∀ u ∈ γ, D.Inside u)
    (hP : 0 < (zeroWindingPMF L c hc).toOuterMeasure
      (includeZeroWinding ⁻¹' e8OpenBoundaryEvent D R.edgeSupport)) :
    let U := e8SignedEvent (positiveSpinEvent γ)
    let P := e8OpenBoundaryEvent D R.edgeSupport
    ((32 * (c : ℝ) ^ 4) ^ (selectedEvenSpinSet (L := L) γ).card)⁻¹ ≤
      (zeroWindingPMF L c hc).toMeasure.real (includeZeroWinding ⁻¹' (P ∩ U)) /
        (zeroWindingPMF L c hc).toMeasure.real (includeZeroWinding ⁻¹' P) := by
  dsimp only
  let U : Set (State L) := e8SignedEvent (positiveSpinEvent (L := L) γ)
  let P : Set (State L) := e8OpenBoundaryEvent D R.edgeSupport
  let S := selectedEvenSpinSet (L := L) γ
  have hSR : ∀ x ∈ S, x ∉ R.spinSupport :=
    selectedEvenSpinSet_notMem_spinSupport hR hsupp
  have hSE : ∀ x ∈ S, EvenFace (vertexRep L x) := selectedEvenSpinSet_even hL hγ
  have hcore := inv_mul_le_normalizedProjected_measureReal_positiveSetEvent
    hL c hc R h S hSR hSE
  have hset : signedPositiveSetEvent S = positiveSpinEvent γ :=
    signedPositiveSetEvent_selectedEvenSpinSet γ
  rw [hset] at hcore
  let μ := e8PMF L c hc
  have hmass : (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
      (positiveSpinEvent γ) = (μ.toOuterMeasure (P ∩ U)).toReal /
        (μ.toOuterMeasure P).toReal := by
    rw [measureReal_pmf_positiveSpin, normalizedProjected_toOuterMeasure_event_eq_e8
      hL hR c hc h, ENNReal.toReal_div]
  rw [hmass] at hcore
  have hU : IsE8WindowInteriorEvent D U :=
    isE8WindowInteriorEvent_positiveSpinEvent hL hγ hsupp
  have hcond := zeroWindingPMF_openBoundary_conditional_eq_e8
    hL hD c hc R.edgeSupport hU hP
  change (zeroWindingPMF L c hc).toOuterMeasure (includeZeroWinding ⁻¹' (P ∩ U)) /
      (zeroWindingPMF L c hc).toOuterMeasure (includeZeroWinding ⁻¹' P) =
    μ.toOuterMeasure (P ∩ U) / μ.toOuterMeasure P at hcond
  rw [measureReal_pmf_positiveSpin, measureReal_pmf_positiveSpin,
    ← ENNReal.toReal_div, hcond,
    ENNReal.toReal_div]
  exact hcore

/-- Division-free form, retaining the positive both-zero conditioning mass. -/
theorem inv_mul_pow_mul_zeroWinding_positiveBoundary_le_positiveSpin
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R)
    (c : ℝ≥0) (hc : 1 ≤ c)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    {γ : List Lattice} (hγ : γ.Forall EvenFace) (hsupp : ∀ u ∈ γ, D.Inside u)
    (hP : 0 < (zeroWindingPMF L c hc).toOuterMeasure
      (includeZeroWinding ⁻¹' e8OpenBoundaryEvent D R.edgeSupport)) :
    let U := e8SignedEvent (positiveSpinEvent γ)
    let P := e8OpenBoundaryEvent D R.edgeSupport
    let δ := ((32 * (c : ℝ) ^ 4) ^ (selectedEvenSpinSet (L := L) γ).card)⁻¹
    δ * (zeroWindingPMF L c hc).toMeasure.real (includeZeroWinding ⁻¹' P) ≤
      (zeroWindingPMF L c hc).toMeasure.real (includeZeroWinding ⁻¹' (P ∩ U)) := by
  dsimp only
  apply (le_div_iff₀
    (CircuitBoundReduction.pmf_measureReal_pos_of_toOuterMeasure_pos _ _ hP)).mp
  exact inv_mul_pow_le_zeroWinding_positiveSpinConditionalProbability
    hL hD hR c hc h hγ hsupp hP

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise
