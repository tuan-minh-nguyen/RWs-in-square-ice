import SquareIce.DKKLM.Circuit.ExteriorCircuit
import SquareIce.TorusLimit.E8PlanarConditionalTransport
import SquareIce.TorusLimit.AdaptiveGeometricConditioning
import SquareIce.DKKLM.Circuit.CrossDomainMarkov
import SquareIce.DKKLM.FiniteEnergy.BothZeroSpinRaise

/-! # Conditioning on the selected positive circuit

The exterior selection gives the homogeneous positive boundary law for a
negative circuit in the real annulus. This is the conditional probability
identity used in DKKLM (299), arXiv:2603.06268v1.
-/

set_option warningAsError true

open scoped BigOperators ENNReal
open SquareIce InfiniteVolume Environment.Torus MeasureTheory Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit

open DKKLMExteriorCircuit SquareIce.PartialCircuitBlocking
open DKKLMAuxiliary.PlanarConditionalTransport DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry
open DKKLMPolarExplored ProjectedSignedLaw
open Lemma18_5Transport SignedOpenFiniteEnergy.SpinRaise

variable {L : ℕ} [NeZero L]

/-- The event that exterior exploration has selected the specified circuit. -/
def selectedPositiveCircuitEvent (x : ℝ × ℝ) (r R : ℝ) (γ : List Lattice) :
    Set (State L) :=
  {a | annulusExteriorCircuit? (gaugeHeight a.1) x r R = some γ}

omit [NeZero L] in
/-- Selection is an exterior event for the corresponding periodic window. -/
theorem isE8WindowExteriorEvent_selectedPositiveCircuitEvent
    {D : PolarDomain L} {h : Lattice → ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h 1 γ) (x : ℝ × ℝ) (r R : ℝ)
    (hInterior : ∀ u, dist (Pick.toReal u) x ≤ R → (D.Inside u ↔
      Pick.toReal u ∈ boundedComplementInterior (agreementCircuitPolygon C))) :
    IsE8WindowExteriorEvent D (selectedPositiveCircuitEvent x r R γ) := by
  have forward {a b : State L}
      (hab : ∀ u, ¬ D.Inside u → gaugeHeight a.1 u = gaugeHeight b.1 u)
      (ha : a ∈ selectedPositiveCircuitEvent x r R γ) :
      b ∈ selectedPositiveCircuitEvent x r R γ := by
    obtain ⟨Ca, hCa⟩ := annulusExteriorCircuit_spec ha
    have he := annulusExteriorCircuit_eq_of_evenSpin_eq_exterior Ca hCa
      (fun u hu hout => congrArg (fun t : ℤ => signPow (t / 2))
        (hab u fun hin => hout ((hInterior u hu).mp hin)))
    exact he.symm.trans ha
  intro a b hab _
  exact ⟨forward hab, forward (fun u hu => (hab u hu).symm)⟩

/-- The periodic domain of a selected contour has its exact planar interior
on fundamental representatives. -/
theorem exists_window_of_annulusExteriorCircuit (hL : Even L)
    {x : ℝ × ℝ} {r R : ℝ}
    (hbox : ∀ u : Lattice, dist (Pick.toReal u) x ≤ R →
      1 ≤ u.1 ∧ u.1 ≤ (L : ℤ) - 2 ∧ 1 ≤ u.2 ∧ u.2 ≤ (L : ℤ) - 2)
    {γ : List Lattice} {h : Lattice → ℤ} (hsel : annulusExteriorCircuit? h x r R = some γ) :
    ∃ (D : PolarDomain L) (C : SignedAgreementCircuit h 1 γ),
      InteriorInFundamentalSquare D ∧ CircuitBoundaryGeometry D γ ∧
      (∀ u, dist (Pick.toReal u) x ≤ R →
        (D.Inside u ↔ Pick.toReal u ∈ boundedComplementInterior (agreementCircuitPolygon C))) ∧
      (∀ w : Vertex L, w ∈ D.interior ↔
        Pick.toReal (vertexRep L w) ∈ boundedComplementInterior (agreementCircuitPolygon C)) := by
  classical
  obtain ⟨C, hC⟩ := annulusExteriorCircuit_spec hsel
  have hlen := C.2.2.2
  let m := γ[0]'(by omega)
  let p := γ[1]'(by omega)
  have hmp : DiagonalAdjacent m p := (List.isChain_iff_getElem.mp C.path.2 0 (by omega)).1
  have hne : p ≠ m := by
    intro e
    rw [e, diagonalAdjacent_iff_coords] at hmp
    omega
  let plus := γ.filter fun u => decide (u ≠ m)
  let minus := [m]
  have hplus : plus ⊆ γ := fun _ hz => (List.mem_filter.mp hz).1
  have hminus : minus ⊆ γ := by
    intro u hu
    have he : u = m := by simpa [minus] using hu
    subst u
    exact List.getElem_mem _
  have hcover (u : Lattice) (hu : u ∈ γ) : u ∈ plus ∨ u ∈ minus := by
    by_cases hu' : u = m
    · exact Or.inr (by simp [minus, hu'])
    · exact Or.inl (by simp [plus, hu, hu'])
  have hp : p ∈ plus := by simp [plus, hne, show p ∈ γ from List.getElem_mem _]
  have hm : m ∈ minus := by simp [minus]
  have hmNotPlus : m ∉ plus := by simp [plus]
  have hγ (u : Lattice) (hu : u ∈ γ) :
      1 ≤ u.1 ∧ u.1 ≤ (L : ℤ) - 2 ∧ 1 ≤ u.2 ∧ u.2 ≤ (L : ℤ) - 2 := by
    apply hbox
    simpa only [Prod.dist_eq, Real.dist_eq] using
      (hC (toReal_mem_agreementCircuitPolygon_boundary_of_mem C hu)).2
  let D := geometricPolarDomainOfCircuitWindow L hL C plus minus
    hplus hminus hcover p m hp hm hmNotPlus hγ
  have hD := circuitBoundaryGeometry_geometricPolarDomainOfCircuitWindow hL C
    hplus hminus hcover p m hp hm hmNotPlus hγ
  refine ⟨D, C, hD.1, hD.2, ?_, fun _ => Iff.rfl⟩
  intro u hu
  have ⟨h₁, h₂, h₃, h₄⟩ := hbox u hu
  have hrep : vertexRep L (vertexMod L u) = u :=
    vertexRep_vertexMod_of_coords L (by omega) (by omega) (by omega) (by omega)
  change Pick.toReal (vertexRep L (vertexMod L u)) ∈
    boundedComplementInterior (agreementCircuitPolygon C) ↔ _
  rw [hrep]

/-- A selected contour in a fundamental-square annulus has the canonical
polygonal domain needed for its homogeneous Markov law. -/
theorem exists_window_of_selectedPositiveCircuitEvent (hL : Even L)
    {x : ℝ × ℝ} {r R : ℝ}
    (hbox : ∀ u : Lattice, dist (Pick.toReal u) x ≤ R →
      1 ≤ u.1 ∧ u.1 ≤ (L : ℤ) - 2 ∧ 1 ≤ u.2 ∧ u.2 ≤ (L : ℤ) - 2)
    {γ : List Lattice} {a : State L} (hsel : a ∈ selectedPositiveCircuitEvent x r R γ) :
    ∃ (D : PolarDomain L) (C : SignedAgreementCircuit (gaugeHeight a.1) 1 γ),
      InteriorInFundamentalSquare D ∧ CircuitBoundaryGeometry D γ ∧
      (∀ u, dist (Pick.toReal u) x ≤ R →
        (D.Inside u ↔ Pick.toReal u ∈ boundedComplementInterior (agreementCircuitPolygon C))) := by
  obtain ⟨D, C, hD, hgeometry, hinside, _⟩ := exists_window_of_annulusExteriorCircuit hL hbox hsel
  exact ⟨D, C, hD, hgeometry, hinside⟩

private def realNegativeCircuitFamilies (D : PolarDomain L) (x : ℝ × ℝ) (r R : ℝ) :
    Set (Finset (Vertex L)) :=
  {K | ∃ (γ : List Lattice) (hγ : 5 ≤ γ.length), ObservationCircuitShape γ ∧
    (signedCircuitPolygon γ hγ).boundary ⊆ realSquareAnnulus x r R ∧
    x ∈ boundedComplementInterior (signedCircuitPolygon γ hγ) ∧
    InteriorObservationCircuitSupport D γ ∧ K = negativeCircuitEdgeFinset γ}

/-- A negative open circuit in the real annulus with all its edges in the
specified interior. -/
def realNegativeInteriorCircuitEvent (D : PolarDomain L) (x : ℝ × ℝ) (r R : ℝ) :
    Set (State L) :=
  e8SignedEvent (negativeOpenFamilyEvent (realNegativeCircuitFamilies D x r R) ∅)

theorem isE8WindowInteriorEvent_realNegativeInteriorCircuitEvent
    (hL : Even L) (D : PolarDomain L) (x : ℝ × ℝ) (r R : ℝ) :
    IsE8WindowInteriorEvent D (realNegativeInteriorCircuitEvent D x r R) := by
  apply isE8WindowInteriorEvent_negativeOpenFamilyEvent hL
  rintro K ⟨γ, hγ, hshape, hann, hroot, hsupp, rfl⟩ q hq _
  obtain ⟨u, v, hp, he⟩ := (mem_negativeCircuitEdgeFinset γ q).mp hq
  exact Or.inl (hsupp.2 u v q hp he)

private theorem realNegativeInteriorCircuitEvent_of_openCircuit
    {D : PolarDomain L} {x : ℝ × ℝ} {r R : ℝ} {γ : List Lattice}
    {a : ZeroWindingState L} (C : actualOpenObservationCircuit a false γ)
    (hγ : 5 ≤ γ.length)
    (hann : (signedCircuitPolygon γ hγ).boundary ⊆ realSquareAnnulus x r R)
    (hx : x ∈ boundedComplementInterior (signedCircuitPolygon γ hγ))
    (hin : ∀ z ∈ γ, D.Inside z) :
    includeZeroWinding a ∈ realNegativeInteriorCircuitEvent D x r R := by
  change includeZeroWinding a ∈ e8SignedEvent
    (negativeOpenFamilyEvent (realNegativeCircuitFamilies D x r R) ∅)
  rw [mem_e8SignedEvent_negativeOpenFamilyEvent_iff]
  simp only [Finset.notMem_empty, false_or]
  refine ⟨negativeCircuitEdgeFinset γ, ⟨γ, hγ, C.1, hann, hx,
    interiorObservationCircuitSupport_iff_inside.mpr hin, rfl⟩, ?_⟩
  intro q hq
  obtain ⟨u, v, hp, he⟩ := (mem_negativeCircuitEdgeFinset γ q).mp hq
  have hqOpen := C.2.2.2 u v q hp he
  change decide (q ∈ spinSignedOpenEdges (torusSpin (includeZeroWinding a).1) a.2 false) = true at hqOpen
  exact of_decide_eq_true hqOpen

/-- The real-annulus event reads exactly the open negative circuits in the
interior, including the geometric enclosure of the centre. -/
theorem realNegativeInteriorCircuitEvent_iff (hL : Even L) (D : PolarDomain L)
    {x : ℝ × ℝ} {r R : ℝ} (a : ZeroWindingState L) :
    includeZeroWinding a ∈ realNegativeInteriorCircuitEvent D x r R ↔
      ∃ (γ : List Lattice) (hγ : 5 ≤ γ.length),
        actualOpenObservationCircuit a false γ ∧
        (signedCircuitPolygon γ hγ).boundary ⊆ realSquareAnnulus x r R ∧
        x ∈ boundedComplementInterior (signedCircuitPolygon γ hγ) ∧
        InteriorObservationCircuitSupport D γ := by
  constructor
  · intro h
    change includeZeroWinding a ∈ e8SignedEvent
      (negativeOpenFamilyEvent (realNegativeCircuitFamilies D x r R) ∅) at h
    rw [mem_e8SignedEvent_negativeOpenFamilyEvent_iff] at h
    simp only [Finset.notMem_empty, false_or] at h
    obtain ⟨K, ⟨γ, hγ, hshape, hann, hx, hin, rfl⟩, hopen⟩ := h
    exact ⟨γ, hγ, actualOpenObservationCircuit_neg_of_edgeFinset hL a hshape hopen, hann, hx, hin⟩
  · rintro ⟨γ, hγ, C, hann, hx, hin⟩
    exact realNegativeInteriorCircuitEvent_of_openCircuit C hγ hann hx hin.1

/-- On the support of the square-ice law, an alternating pair gives an
interior negative open circuit in the selected positive circuit's domain. -/
theorem realNegativeInteriorCircuitEvent_of_selected_and_continuousNestedCircuit
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) {D : PolarDomain L}
    {h : Lattice → ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h 1 γ)
    {x : ℝ × ℝ} {r R : ℝ} (hr : 1 ≤ r) {a : ZeroWindingState L}
    (ha : a ∈ (zeroWindingPMF L 1 le_rfl).support)
    (hsel : includeZeroWinding a ∈ selectedPositiveCircuitEvent x r R γ)
    (hpair : continuousNestedCircuit (gaugeHeight (includeZeroWinding a).1) x r R 1 (-1))
    (hInterior : ∀ u, dist (Pick.toReal u) x ≤ R →
      (D.Inside u ↔ Pick.toReal u ∈ boundedComplementInterior (agreementCircuitPolygon C))) :
    includeZeroWinding a ∈ realNegativeInteriorCircuitEvent D x r R := by
  obtain ⟨α, δ, G, N, hα, _, hδ, hxδ, htrace, _⟩ :=
    annulusExteriorCircuit_some_of_continuousNestedCircuit hr hpair
  have heq : α = γ := Option.some.inj (hα.symm.trans hsel)
  subst α
  have hin (u : Lattice) (hu : u ∈ δ) : D.Inside u := by
    have hb := toReal_mem_agreementCircuitPolygon_boundary_of_mem N hu
    have hR : dist (Pick.toReal u) x ≤ R := by
      simpa only [Prod.dist_eq, Real.dist_eq] using (hδ hb).2
    exact (hInterior u hR).mpr
      (htrace (agreementCircuitPolygon_boundary_subset_pathTrace N hb))
  have hN : SignedAgreementCircuit (twoGaugeHeight a.1) (-1) δ := by
    simpa only [gaugeHeight_includeZeroWinding_eq_twoGaugeHeight] using N
  have hB : a.2 = evenAgreements a.1.1.1 := by
    by_contra hex
    exact ((PMF.mem_support_iff _ _).mp ha) (by simp [zeroWindingPMF_one_apply, hex])
  exact realNegativeInteriorCircuitEvent_of_openCircuit
    (actualOpenObservationCircuit_of_signedAgreementCircuit_of_canonicalEdges hL a false δ hN hB)
    N.2.2.2 hδ hxδ hin

private theorem continuousNestedCircuit_of_selected_and_realNegativeInteriorCircuitEvent
    (hL : Even L) {D : PolarDomain L} {h : Lattice → ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h 1 γ) {x : ℝ × ℝ} {r R : ℝ} {a : ZeroWindingState L}
    (hsel : includeZeroWinding a ∈ selectedPositiveCircuitEvent x r R γ)
    (hneg : includeZeroWinding a ∈ realNegativeInteriorCircuitEvent D x r R)
    (hInterior : ∀ u, dist (Pick.toReal u) x ≤ R →
      (D.Inside u ↔ Pick.toReal u ∈ boundedComplementInterior (agreementCircuitPolygon C))) :
    continuousNestedCircuit (gaugeHeight (includeZeroWinding a).1) x r R 1 (-1) := by
  obtain ⟨G, hG⟩ := annulusExteriorCircuit_spec hsel
  obtain ⟨δ, hδ, N, hann, hx, hin⟩ := (realNegativeInteriorCircuitEvent_iff hL D a).mp hneg
  have hN : SignedAgreementCircuit (gaugeHeight (includeZeroWinding a).1) (-1) δ := by
    rw [gaugeHeight_includeZeroWinding_eq_twoGaugeHeight]
    exact ((actualOpenObservationCircuit_iff hL a false δ).mp N).1
  apply continuousNestedCircuit_of_interiorNegative G hN hG hann hx
  intro u hu
  have hR : dist (Pick.toReal u) x ≤ R := by
    simpa only [Prod.dist_eq, Real.dist_eq] using
      (hann (toReal_mem_agreementCircuitPolygon_boundary_of_mem hN hu)).2
  exact (hInterior u hR).mp (hin.1 u hu)

private theorem selectedPositiveCircuit_mem_positiveBoundary_on_support
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) {x : ℝ × ℝ} {r R : ℝ}
    {γ : List Lattice} {a : ZeroWindingState L}
    (ha : a ∈ (zeroWindingPMF L 1 le_rfl).support)
    (hsel : includeZeroWinding a ∈ selectedPositiveCircuitEvent x r R γ) :
    a ∈ positiveBoundaryPreimage γ := by
  obtain ⟨C, _⟩ := annulusExteriorCircuit_spec hsel
  have hC : SignedAgreementCircuit (twoGaugeHeight a.1) 1 γ := by
    simpa only [gaugeHeight_includeZeroWinding_eq_twoGaugeHeight] using C
  have hB : a.2 = evenAgreements a.1.1.1 := by
    by_contra h
    exact ((PMF.mem_support_iff _ _).mp ha) (by simp [zeroWindingPMF_one_apply, h])
  exact actualOpenObservationCircuit_of_signedAgreementCircuit_of_canonicalEdges hL a true γ hC hB

/-- On the square-ice law, conditional on having selected the positive
circuit, the alternating-pair probability is the interior negative-circuit
probability under the fixed positive boundary. -/
theorem zeroWindingPMF_one_continuousNestedCircuit_conditional_selected
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L} {h : Lattice → ℤ}
    {γ : List Lattice} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (G : CircuitBoundaryGeometry D γ) (C : SignedAgreementCircuit h 1 γ)
    (x : ℝ × ℝ) (r R : ℝ) (hr : 1 ≤ r) (hInterior : ∀ u, dist (Pick.toReal u) x ≤ R →
      (D.Inside u ↔ Pick.toReal u ∈ boundedComplementInterior (agreementCircuitPolygon C)))
    {E : Set (State L)} (hE : IsE8WindowExteriorEvent D E) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let V := includeZeroWinding ⁻¹' (selectedPositiveCircuitEvent x r R γ ∩ E)
    let U := includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent D x r R
    let A : Set (ZeroWindingState L) :=
      {a | continuousNestedCircuit (gaugeHeight (includeZeroWinding a).1) x r R 1 (-1)}
    let Q := positiveBoundaryPreimage (L := L) γ
    0 < p V → p (A ∩ V) / p V = p (Q ∩ U) / p Q := by
  let μ := zeroWindingPMF L 1 le_rfl
  let p := μ.toOuterMeasure
  let V : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' (selectedPositiveCircuitEvent x r R γ ∩ E)
  let U : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent D x r R
  let A : Set (ZeroWindingState L) :=
    {a | continuousNestedCircuit (gaugeHeight (includeZeroWinding a).1) x r R 1 (-1)}
  let Q := positiveBoundaryPreimage (L := L) γ
  change 0 < p V → p (A ∩ V) / p V = p (Q ∩ U) / p Q
  intro hpos
  have hA : p (A ∩ V) = p (U ∩ V) := by
    apply μ.toOuterMeasure_apply_eq_of_inter_support_eq
    ext a
    constructor
    · rintro ⟨⟨ha, hv⟩, hs⟩
      exact ⟨⟨realNegativeInteriorCircuitEvent_of_selected_and_continuousNestedCircuit
        hL C hr hs hv.1 ha hInterior, hv⟩, hs⟩
    · rintro ⟨⟨hu, hv⟩, hs⟩
      exact ⟨⟨continuousNestedCircuit_of_selected_and_realNegativeInteriorCircuitEvent
        hL C hv.1 hu hInterior, hv⟩, hs⟩
  have hrestrict (W : Set (ZeroWindingState L)) : p (Q ∩ (W ∩ V)) = p (W ∩ V) := by
    apply μ.toOuterMeasure_apply_eq_of_inter_support_eq
    ext a
    exact ⟨fun ha => ⟨ha.1.2, ha.2⟩, fun ha =>
      ⟨⟨selectedPositiveCircuit_mem_positiveBoundary_on_support hL ha.2 ha.1.2.1, ha.1⟩, ha.2⟩⟩
  have hQV : p (Q ∩ V) = p V := by simpa only [univ_inter] using hrestrict Set.univ
  have huniv : IsE8WindowInteriorEvent D (Set.univ : Set (State L)) := by
    intro a b _ _ _ _
    rfl
  have he := zeroWindingPMF_openBoundary_exterior_conditional_inter hL hD 1 le_rfl
    (positiveCircuitReveal hL G.shape).edgeSupport
    (isE8WindowInteriorEvent_realNegativeInteriorCircuitEvent hL D x r R) huniv
    ((isE8WindowExteriorEvent_selectedPositiveCircuitEvent C x r R hInterior).inter hE)
  dsimp only at he
  simp only [Set.preimage_inter, Set.univ_inter, Set.inter_univ,
    ← positiveBoundaryPreimage_eq_e8OpenBoundaryEvent hL G] at he
  change 0 < p (Q ∩ V) → p (Q ∩ (U ∩ V)) / p (Q ∩ V) = p (Q ∩ U) / p Q at he
  rw [hrestrict U, hQV] at he
  rw [hA]
  exact he hpos

/-- The finite set of possible outputs of exterior selection on the
both-zero-winding sample space. -/
noncomputable def annulusSelectionValues (L : ℕ) [NeZero L]
    (x : ℝ × ℝ) (r R : ℝ) : Finset (Option (List Lattice)) := by
  classical
  exact Finset.univ.image (fun a : ZeroWindingState L =>
    annulusExteriorCircuit? (gaugeHeight (includeZeroWinding a).1) x r R)

/-- The finite tower identity for the selected positive circuit in DKKLM
(299). We sum each real-annulus conditional probability against the mass of
its selection event. -/
theorem zeroWindingPMF_one_continuousNestedCircuit_mass_eq_selected_sum
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (x : ℝ × ℝ) (r R : ℝ) (hr : 1 ≤ r)
    (D : List Lattice → PolarDomain L) (E : Set (State L))
    (hwindow : ∀ γ, some γ ∈ annulusSelectionValues L x r R →
      ∃ (h : Lattice → ℤ) (C : SignedAgreementCircuit h 1 γ),
        InteriorInFundamentalSquare (D γ) ∧ CircuitBoundaryGeometry (D γ) γ ∧
        IsE8WindowExteriorEvent (D γ) E ∧
        (∀ u, dist (Pick.toReal u) x ≤ R → ((D γ).Inside u ↔
          Pick.toReal u ∈ boundedComplementInterior (agreementCircuitPolygon C)))) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let A : Set (ZeroWindingState L) :=
      {a | continuousNestedCircuit (gaugeHeight (includeZeroWinding a).1) x r R 1 (-1)}
    let V := includeZeroWinding ⁻¹' E
    p (A ∩ V) =
      ∑ i : ↥(annulusSelectionValues L x r R), match i.1 with
      | none => 0
      | some γ =>
        let Q := positiveBoundaryPreimage (L := L) γ
        let U := includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent (D γ) x r R
        (p (Q ∩ U) / p Q) * p (includeZeroWinding ⁻¹' (selectedPositiveCircuitEvent x r R γ ∩ E)) := by
  classical
  let f (a : ZeroWindingState L) := annulusExteriorCircuit? (gaugeHeight (includeZeroWinding a).1) x r R
  let F (i : ↥(annulusSelectionValues L x r R)) : Set (ZeroWindingState L) := {a | f a = i.1}
  have hcover (a : ZeroWindingState L) : ∃ i, a ∈ F i :=
    ⟨⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩, rfl⟩
  have hdisjoint : Pairwise fun i j => Disjoint (F i) (F j) := by
    intro i j hne
    refine disjoint_left.mpr fun a hi hj => ?_
    change f a = i.1 at hi
    change f a = j.1 at hj
    exact hne (Subtype.ext (hi.symm.trans hj))
  dsimp only
  rw [pmf_toOuterMeasure_eq_sum_of_finite_partition _ F hdisjoint hcover]
  apply Finset.sum_congr rfl
  intro i _
  let μ := zeroWindingPMF L 1 le_rfl
  let p := μ.toOuterMeasure
  let A : Set (ZeroWindingState L) :=
    {a | continuousNestedCircuit (gaugeHeight (includeZeroWinding a).1) x r R 1 (-1)}
  let V : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' E
  cases hi : i.1 with
  | none =>
    have hnone : (A ∩ V) ∩ F i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro a ⟨⟨ha, _⟩, hf⟩
      obtain ⟨γ, _, _, _, hγ, _⟩ := annulusExteriorCircuit_some_of_continuousNestedCircuit hr ha
      change f a = i.1 at hf
      have hfalse : (none : Option (List Lattice)) = some γ := hi.symm.trans (hf.symm.trans hγ)
      cases hfalse
    change p ((A ∩ V) ∩ F i) = 0
    rw [hnone, measure_empty]
  | some γ =>
    let Vγ : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' (selectedPositiveCircuitEvent x r R γ ∩ E)
    let Q := positiveBoundaryPreimage (L := L) γ
    let U : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent (D γ) x r R
    have hset : (A ∩ V) ∩ F i = A ∩ Vγ := by
      ext a
      change ((a ∈ A ∧ a ∈ V) ∧ f a = i.1) ↔ a ∈ A ∧ f a = some γ ∧ a ∈ V
      rw [hi]
      exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
    change p ((A ∩ V) ∩ F i) = (p (Q ∩ U) / p Q) * p Vγ
    rw [hset]
    by_cases hpos : 0 < p Vγ
    · obtain ⟨h, C, hD, G, hE, hI⟩ := hwindow γ (hi ▸ i.2)
      have he := zeroWindingPMF_one_continuousNestedCircuit_conditional_selected hL hD G C x r R hr hI hE hpos
      change p (A ∩ Vγ) / p Vγ = p (Q ∩ U) / p Q at he
      rw [← he, ENNReal.div_mul_cancel hpos.ne' (CircuitBoundReduction.pmf_toOuterMeasure_ne_top μ _)]
    · have hz : p Vγ = 0 := (not_lt.mp hpos).antisymm zero_le
      have ha0 : p (A ∩ Vγ) = 0 := le_antisymm ((measure_mono inter_subset_right).trans_eq hz) zero_le
      rw [hz, ha0, mul_zero]

private theorem evenAgreement_edges_on_support [Nonempty (ZeroWindingEnvironment L)]
    {a : ZeroWindingState L} (ha : a ∈ (zeroWindingPMF L 1 le_rfl).support) :
    a.2 = evenAgreements a.1.1.1 := by
  by_contra h
  exact ((PMF.mem_support_iff _ _).mp ha) (by simp [zeroWindingPMF_one_apply, h])

private theorem positiveBoundaryPreimage_iff_positiveSpin_on_support
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    {γ : List Lattice} (hγ : ObservationCircuitShape γ)
    {a : ZeroWindingState L} (ha : a ∈ (zeroWindingPMF L 1 le_rfl).support) :
    a ∈ positiveBoundaryPreimage γ ↔
      includeZeroWinding a ∈ e8SignedEvent (positiveSpinEvent γ) := by
  let R := positiveCircuitReveal (L := L) hL hγ
  have hm (v : Vertex L) : v ∈ R.spinSupport ↔ ∃ u ∈ γ, vertexMod L u = v := by
    classical
    simp [R, positiveCircuitReveal]
  have hp (v : Vertex L) (hv : v ∈ R.spinSupport) :
      (toSignedState (toSpinState (includeZeroWinding a))).1 v =
        torusSpin (includeZeroWinding a).1 v := by
    simp [toSignedState, toSpinState, evenSpinRepresentative, R.spin_even v hv]
  rw [positiveBoundaryPreimage_eq_circuitReveal hL hγ]
  change toSpinState (includeZeroWinding a) ∈ R.event ↔
    ∀ u ∈ γ, (toSignedState (toSpinState (includeZeroWinding a))).1 (vertexMod L u) = true
  constructor
  · intro h u hu
    have hv := (hm (vertexMod L u)).mpr ⟨u, hu, rfl⟩
    exact (hp _ hv).trans (h.1 _ hv)
  · intro h
    have hs (v : Vertex L) (hv : v ∈ R.spinSupport) :
        torusSpin (includeZeroWinding a).1 v = true := by
      obtain ⟨u, hu, rfl⟩ := (hm v).mp hv
      exact (hp _ hv).symm.trans (h u hu)
    refine ⟨hs, fun q hq => decide_eq_true ?_⟩
    have he := R.endpoints_mem q hq
    change q ∈ a.2
    rw [evenAgreement_edges_on_support ha]
    exact (mem_evenAgreements_iff_torusSpin hL (includeZeroWinding a).1 q).mpr
      ((hs _ he.1).trans (hs _ he.2).symm)

private theorem positiveBoundaryPreimage_iff_windowBoundary_on_support
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    {D : PolarDomain L} {γ : List Lattice} (G : CircuitBoundaryGeometry D γ)
    {a : ZeroWindingState L} (ha : a ∈ (zeroWindingPMF L 1 le_rfl).support) :
    a ∈ positiveBoundaryPreimage γ ↔
      includeZeroWinding a ∈ e8OpenBoundaryEvent D ∅ := by
  rw [positiveBoundaryPreimage_eq_e8OpenBoundaryEvent hL G]
  let R := positiveCircuitReveal (L := L) hL G.shape
  let b := includeZeroWinding a
  change b ∈ e8OpenBoundaryEvent D R.edgeSupport ↔ b ∈ e8OpenBoundaryEvent D ∅
  refine ⟨fun h => ⟨h.1, by simp⟩, ?_⟩
  intro h
  refine ⟨h.1, fun q hq => ?_⟩
  change q ∈ a.2
  rw [evenAgreement_edges_on_support ha]
  apply (evenAgreements_iff_gaugeHeight b q).mpr
  have hR := G.isHomogeneousOpenReveal hL
  have he := R.endpoints_mem q hq
  rw [← (hR.representatives q hq).1, ← (hR.representatives q hq).2,
    h.1.1.level_eq _ ((hR.marked _).mp he.1), h.1.1.level_eq _ ((hR.marked _).mp he.2)]

private theorem isE8WindowInteriorEvent_positiveSpinEvent_of_inside_or_marked
    {D : PolarDomain L} (hL : Even L) {γ : List Lattice} (hγ : γ.Forall EvenFace)
    (hγD : ∀ u ∈ γ, D.Inside u ∨ D.boundarySign (vertexMod L u) ≠ none) :
    IsE8WindowInteriorEvent D (e8SignedEvent (positiveSpinEvent γ)) := by
  intro a b _ _ hs _
  change (∀ u ∈ γ, (toSignedState (toSpinState a)).1 (vertexMod L u) = true) ↔
    (∀ u ∈ γ, (toSignedState (toSpinState b)).1 (vertexMod L u) = true)
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  have he := List.forall_iff_forall_mem.mp hγ u hu
  have hev := (evenFace_vertexMod_iff hL (vertexMod_vertexRep L (vertexMod L u)).symm).mp he
  change (evenSpinRepresentative (torusSpin a.1) (vertexMod L u) = true) ↔
    (evenSpinRepresentative (torusSpin b.1) (vertexMod L u) = true)
  simp only [evenSpinRepresentative, if_pos hev, hs _ hev (hγD u hu)]

private theorem zeroWindingPMF_one_positiveBoundaryPreimage_inter_pos
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) {γ δ : List Lattice}
    (hγ : ObservationCircuitShape γ) (hδ : ObservationCircuitShape δ) :
    0 < (zeroWindingPMF L 1 le_rfl).toOuterMeasure
      (positiveBoundaryPreimage γ ∩ positiveBoundaryPreimage δ) := by
  obtain ⟨m, hm⟩ := hL
  rw [← two_mul] at hm
  subst L
  let a := squareIceAuxiliaryState (FiniteComponentFlipDLR.flatOddSample m, false)
  have hf : twoGaugeHeight a.1 = flatOddHeight := by
    change twoGaugeHeight (FiniteComponentFlipDLR.flatOddSample m, false) = _
    rw [twoGaugeHeight_false]
    unfold FiniteComponentFlipDLR.flatOddSample
    rw [zeroWindingHeight_environmentOfHeight]
    rfl
  have hc (zs : List Lattice) (hz : ObservationCircuitShape zs) :
      a ∈ positiveBoundaryPreimage zs := by
    apply actualOpenObservationCircuit_of_signedAgreementCircuit_of_canonicalEdges
      (show Even (2 * m) from ⟨m, two_mul m⟩) a true zs
      _ rfl
    rw [hf]
    have hspin (u : Lattice) (hu : EvenFace u) : evenSpin flatOddHeight u = 1 := by
      simp [evenSpin, flatOddHeight_apply, hu]
    refine ⟨⟨hz.1.imp (fun {_} hu => ⟨hu, hspin _ hu⟩), ?_⟩,
      hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2⟩
    apply hz.2.1.imp
    intro u v he
    exact ⟨he.1, he.2, (hspin u he.2).trans (hspin v (evenFace_of_diagonal he.1 he.2)).symm⟩
  have ha : a ∈ (zeroWindingPMF (2 * m) 1 le_rfl).support := by
    rw [PMF.mem_support_iff, zeroWindingPMF_one_apply]
    rw [if_pos (show a.2 = evenAgreements a.1.1.1 from rfl)]
    exact ENNReal.inv_ne_zero.mpr
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))
  exact pos_iff_ne_zero.mpr fun h => Set.disjoint_left.mp
    ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mp h) ha ⟨hc γ hγ, hc δ hδ⟩

/-- A contour of a polygonal subdomain lies either in the strict interior
or on the marked boundary of the covering domain. -/
theorem contour_inside_or_marked_of_nested_window
    {D B : PolarDomain L} {h : Lattice → ℤ} {γ : List Lattice}
    (G : CircuitBoundaryGeometry D γ) (C : SignedAgreementCircuit h 1 γ)
    (hI : ∀ w : Vertex L, w ∈ D.interior ↔
      Pick.toReal (vertexRep L w) ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hsub : D.interior ⊆ B.interior) :
    ∀ u ∈ γ, B.Inside u ∨ B.boundarySign (vertexMod L u) ≠ none := by
  intro u hu
  obtain ⟨v, _, huv, hv⟩ := exists_oddAdjacent_mem_interior_of_mem_circuit C hu
  obtain ⟨hx, hx', hy, hy'⟩ := coords_of_mem_agreementCircuitInterior C hv G.in_fundamental_square
  have hr : vertexRep L (vertexMod L v) = v :=
    vertexRep_vertexMod_of_coords L (by omega) (by omega) (by omega) (by omega)
  have hvD : D.Inside v := (hI (vertexMod L v)).mpr (hr.symm ▸ hv)
  by_cases h : B.Inside u
  · exact Or.inl h
  · exact Or.inr (B.adjacent_boundary v u (adjacent_symm huv) (hsub hvD) h)

/-- DKKLM Corollary 15.6 for negative circuits in the real annulus on the
both-zero-winding square-ice law. The smaller perimeter may meet the
larger one. -/
theorem zeroWindingPMF_one_realNegativeCircuit_domain_mono
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    {D E : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (hE : InteriorInFundamentalSquare E) {γ δ : List Lattice}
    (G : CircuitBoundaryGeometry D γ) (H : CircuitBoundaryGeometry E δ)
    (hsub : D.interior ⊆ E.interior)
    (hγE : ∀ u ∈ γ, E.Inside u ∨ E.boundarySign (vertexMod L u) ≠ none)
    (x : ℝ × ℝ) (r R : ℝ) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let QD := positiveBoundaryPreimage (L := L) γ
    let QE := positiveBoundaryPreimage (L := L) δ
    let UD := includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent D x r R
    let UE := includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent E x r R
    p (QD ∩ UD) / p QD ≤ p (QE ∩ UE) / p QE := by
  let μ := zeroWindingPMF L 1 le_rfl
  let p := μ.toOuterMeasure
  let QD := positiveBoundaryPreimage (L := L) γ
  let QE := positiveBoundaryPreimage (L := L) δ
  let UD : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent D x r R
  let UE : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent E x r R
  let V : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' e8SignedEvent (positiveSpinEvent γ)
  let P : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' e8OpenBoundaryEvent E ∅
  change p (QD ∩ UD) / p QD ≤ p (QE ∩ UE) / p QE
  have hswap (W : Set (ZeroWindingState L)) :
      p (QE ∩ (W ∩ V)) = p (QD ∩ (W ∩ P)) := by
    apply μ.toOuterMeasure_apply_eq_of_inter_support_eq
    ext a
    constructor
    · rintro ⟨⟨hqe, hw, hv⟩, ha⟩
      exact ⟨⟨(positiveBoundaryPreimage_iff_positiveSpin_on_support hL G.shape ha).mpr hv, hw,
        (positiveBoundaryPreimage_iff_windowBoundary_on_support hL H ha).mp hqe⟩, ha⟩
    · rintro ⟨⟨hqd, hw, hp⟩, ha⟩
      exact ⟨⟨(positiveBoundaryPreimage_iff_windowBoundary_on_support hL H ha).mpr hp, hw,
        (positiveBoundaryPreimage_iff_positiveSpin_on_support hL G.shape ha).mp hqd⟩, ha⟩
  have hswap0 : p (QE ∩ V) = p (QD ∩ P) := by
    simpa only [univ_inter] using hswap Set.univ
  have hpos : 0 < p (QE ∩ V) := by
    have heq : p (QE ∩ V) = p (QE ∩ QD) := by
      apply μ.toOuterMeasure_apply_eq_of_inter_support_eq
      ext a
      constructor
      · rintro ⟨⟨hqe, hv⟩, ha⟩
        exact ⟨⟨hqe, (positiveBoundaryPreimage_iff_positiveSpin_on_support hL G.shape ha).mpr hv⟩, ha⟩
      · rintro ⟨⟨hqe, hqd⟩, ha⟩
        exact ⟨⟨hqe, (positiveBoundaryPreimage_iff_positiveSpin_on_support hL G.shape ha).mp hqd⟩, ha⟩
    rw [heq]
    exact zeroWindingPMF_one_positiveBoundaryPreimage_inter_pos hL H.shape G.shape
  have hExt : IsE8WindowExteriorEvent D (e8OpenBoundaryEvent E ∅) := by
    apply isE8WindowExteriorEvent_e8OpenBoundaryEvent_of_support D E ∅
    · intro v hv hi
      exact E.boundary_outside _ (by simpa only [vertexMod_vertexRep] using hv) (hsub hi)
    · intro q hq hi
      exact (hq.mp (hsub hi.1)) (hsub hi.2)
    · simp
  have huniv : IsE8WindowInteriorEvent D (Set.univ : Set (State L)) := by
    intro a b _ _ _ _
    rfl
  have hMarkov := zeroWindingPMF_openBoundary_exterior_conditional_inter hL hD 1 le_rfl
    (positiveCircuitReveal hL G.shape).edgeSupport
    (isE8WindowInteriorEvent_realNegativeInteriorCircuitEvent hL D x r R) huniv hExt
  simp only [Set.preimage_inter, Set.univ_inter, Set.inter_univ,
    ← positiveBoundaryPreimage_eq_e8OpenBoundaryEvent hL G] at hMarkov
  change (0 < p (QD ∩ P) → p (QD ∩ (UD ∩ P)) / p (QD ∩ P) = p (QD ∩ UD) / p QD) at hMarkov
  have hMark := hMarkov (hswap0 ▸ hpos)
  have hUE : IsE8WindowInteriorEvent E (realNegativeInteriorCircuitEvent D x r R) := by
    apply isE8WindowInteriorEvent_negativeOpenFamilyEvent hL
    rintro K ⟨η, _, _, _, _, hsupp, rfl⟩ q hq _
    obtain ⟨u, v, hp, he⟩ := (mem_negativeCircuitEdgeFinset η q).mp hq
    have hi := hsupp.2 u v q hp he
    exact Or.inl ⟨hsub hi.1, hsub hi.2⟩
  have hInc {s t : TorusSignedState L} (hst : EvenSignedLE s t) (hs : s ∈ positiveSpinEvent γ) :
      t ∈ positiveSpinEvent γ := by
    intro u hu
    have he := List.forall_iff_forall_mem.mp G.shape.1 u hu
    have hev := (evenFace_vertexMod_iff hL (vertexMod_vertexRep L (vertexMod L u)).symm).mp he
    have hle := hst.1 (vertexMod L u) hev
    rw [hs u hu] at hle
    exact le_antisymm le_top hle
  have hfkg := zeroWindingPMF_openBoundary_decreasing_given_increasing hL hE
    (H.isHomogeneousOpenReveal hL) 1 le_rfl
    (negativeOpenFamilyEvent_decreasing (realNegativeCircuitFamilies D x r R) ∅)
    (fun {_ _} hst hs => hInc hst hs) hUE
    (isE8WindowInteriorEvent_positiveSpinEvent_of_inside_or_marked hL G.shape.1 hγE)
  simp only [← positiveBoundaryPreimage_eq_e8OpenBoundaryEvent hL H] at hfkg
  change (0 < p (QE ∩ V) → p (QE ∩ (UD ∩ V)) / p (QE ∩ V) ≤ p (QE ∩ UD) / p QE) at hfkg
  have hf := hfkg hpos
  rw [hswap UD, hswap0, hMark] at hf
  apply hf.trans
  apply ENNReal.div_le_div_right (measure_mono _) _
  rintro a ⟨ha, hneg⟩
  refine ⟨ha, ?_⟩
  obtain ⟨η, hη, C, hAnn, hx, hinside⟩ := (realNegativeInteriorCircuitEvent_iff hL D a).mp hneg
  exact (realNegativeInteriorCircuitEvent_iff hL E a).mpr
    ⟨η, hη, C, hAnn, hx, interiorObservationCircuitSupport_iff_inside.mpr
      (fun u hu => hsub (hinside.1 u hu))⟩

/-- The finite-domain comparison in DKKLM (300). The alternating-pair
probability under the initial exterior observation is bounded by the
negative-circuit probability in a positive window containing the selected
interiors. -/
theorem zeroWindingPMF_one_continuousNestedCircuit_le_covering_negativeCircuit
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (x : ℝ × ℝ) (r R : ℝ) (hr : 1 ≤ r)
    {B : PolarDomain L} (hB : InteriorInFundamentalSquare B)
    {β : List Lattice} (H : CircuitBoundaryGeometry B β)
    (D : List Lattice → PolarDomain L) (E : Set (State L))
    (hwindow : ∀ γ, some γ ∈ annulusSelectionValues L x r R →
      ∃ (h : Lattice → ℤ) (C : SignedAgreementCircuit h 1 γ),
        InteriorInFundamentalSquare (D γ) ∧ CircuitBoundaryGeometry (D γ) γ ∧
        IsE8WindowExteriorEvent (D γ) E ∧
        (∀ u, dist (Pick.toReal u) x ≤ R → ((D γ).Inside u ↔
          Pick.toReal u ∈ boundedComplementInterior (agreementCircuitPolygon C))) ∧
        (D γ).interior ⊆ B.interior ∧
        (∀ w : Vertex L, w ∈ (D γ).interior ↔
          Pick.toReal (vertexRep L w) ∈ boundedComplementInterior (agreementCircuitPolygon C))) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let A : Set (ZeroWindingState L) :=
      {a | continuousNestedCircuit (gaugeHeight (includeZeroWinding a).1) x r R 1 (-1)}
    let V := includeZeroWinding ⁻¹' E
    let Q := positiveBoundaryPreimage (L := L) β
    let U := includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent B x r R
    0 < p V → p (A ∩ V) / p V ≤ p (Q ∩ U) / p Q := by
  classical
  let μ := zeroWindingPMF L 1 le_rfl
  let p := μ.toOuterMeasure
  let A : Set (ZeroWindingState L) :=
    {a | continuousNestedCircuit (gaugeHeight (includeZeroWinding a).1) x r R 1 (-1)}
  let V : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' E
  let Q := positiveBoundaryPreimage (L := L) β
  let U : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent B x r R
  let q := p (Q ∩ U) / p Q
  change 0 < p V → p (A ∩ V) / p V ≤ q
  intro hpos
  let f (a : ZeroWindingState L) := annulusExteriorCircuit? (gaugeHeight (includeZeroWinding a).1) x r R
  let F (i : ↥(annulusSelectionValues L x r R)) : Set (ZeroWindingState L) := {a | f a = i.1}
  have hcover (a : ZeroWindingState L) : ∃ i, a ∈ F i :=
    ⟨⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩, rfl⟩
  have hdisjoint : Pairwise fun i j => Disjoint (F i) (F j) := by
    intro i j hne
    refine disjoint_left.mpr fun a hi hj => ?_
    change f a = i.1 at hi
    change f a = j.1 at hj
    exact hne (Subtype.ext (hi.symm.trans hj))
  have hmass := zeroWindingPMF_one_continuousNestedCircuit_mass_eq_selected_sum hL x r R hr D E
    (fun γ hγ => by
      obtain ⟨h, C, hD, G, hE, hi, _, _⟩ := hwindow γ hγ
      exact ⟨h, C, hD, G, hE, hi⟩)
  apply (ENNReal.div_le_iff_le_mul (Or.inl hpos.ne')
    (Or.inl (CircuitBoundReduction.pmf_toOuterMeasure_ne_top μ _))).mpr
  rw [hmass, pmf_toOuterMeasure_eq_sum_of_finite_partition μ F hdisjoint hcover V, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  cases hi : i.1 with
  | none => exact zero_le
  | some γ =>
    obtain ⟨_, C, hD, G, _, _, hs, hI⟩ := hwindow γ (hi ▸ i.2)
    have hγB := contour_inside_or_marked_of_nested_window G C hI hs
    have heq : V ∩ F i = includeZeroWinding ⁻¹' (selectedPositiveCircuitEvent x r R γ ∩ E) := by
      ext a
      change (a ∈ V ∧ f a = i.1) ↔ f a = some γ ∧ a ∈ V
      rw [hi, and_comm]
    rw [heq]
    exact mul_le_mul_left
      (zeroWindingPMF_one_realNegativeCircuit_domain_mono hL hD hB G H hs hγB x r R) _

/-- The covering contour in the all-positive configuration supplies the
nested windows for the finite-domain comparison. -/
theorem exists_flat_covering_window_negativeCircuit_ge
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    {x : ℝ × ℝ} {r R : ℝ} (hr : 1 ≤ r)
    (hbox : ∀ u : Lattice, dist (Pick.toReal u) x ≤ R →
      1 ≤ u.1 ∧ u.1 ≤ (L : ℤ) - 2 ∧ 1 ≤ u.2 ∧ u.2 ≤ (L : ℤ) - 2)
    (E : Set (State L))
    (hE : ∀ D : PolarDomain L,
      (∀ v ∈ D.interior, dist (Pick.toReal (vertexRep L v)) x ≤ R) →
      IsE8WindowExteriorEvent D E)
    {h : Lattice → ℤ} {γ₀ : List Lattice} (hsel : annulusExteriorCircuit? h x r R = some γ₀) :
    ∃ (β : List Lattice) (B : PolarDomain L),
      annulusExteriorCircuit? flatOddHeight x r R = some β ∧
      InteriorInFundamentalSquare B ∧ CircuitBoundaryGeometry B β ∧
      (∀ v ∈ B.interior, dist (Pick.toReal (vertexRep L v)) x ≤ R) ∧
      let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
      let A : Set (ZeroWindingState L) :=
        {a | continuousNestedCircuit (gaugeHeight (includeZeroWinding a).1) x r R 1 (-1)}
      let V := includeZeroWinding ⁻¹' E
      let Q := positiveBoundaryPreimage (L := L) β
      let U := includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent B x r R
      0 < p V → p (A ∩ V) / p V ≤ p (Q ∩ U) / p Q := by
  classical
  have hg (u : Lattice) (hu : EvenFace u) : evenSpin flatOddHeight u = 1 := by
    simp [evenSpin, flatOddHeight_apply, hu]
  obtain ⟨β, _, hβ, hcover⟩ := exists_annulusExteriorCircuit_cover_of_all_positive hg hsel
  obtain ⟨B, C, hB, H, _, hBrep⟩ := exists_window_of_annulusExteriorCircuit hL hbox hβ
  have hBann : (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r R := by
    obtain ⟨_, hAnn⟩ := annulusExteriorCircuit_spec hβ
    exact hAnn
  have hw (γ : List Lattice) (hγ : some γ ∈ annulusSelectionValues L x r R) :
      ∃ (D : PolarDomain L) (h : Lattice → ℤ) (A : SignedAgreementCircuit h 1 γ),
        InteriorInFundamentalSquare D ∧ CircuitBoundaryGeometry D γ ∧ IsE8WindowExteriorEvent D E ∧
        (∀ u, dist (Pick.toReal u) x ≤ R →
          (D.Inside u ↔ Pick.toReal u ∈ boundedComplementInterior (agreementCircuitPolygon A))) ∧
        D.interior ⊆ B.interior ∧
        (∀ w : Vertex L, w ∈ D.interior ↔
          Pick.toReal (vertexRep L w) ∈ boundedComplementInterior (agreementCircuitPolygon A)) := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hγ
    obtain ⟨D, A, hD, G, hInside, hRep⟩ := exists_window_of_annulusExteriorCircuit hL hbox ha
    obtain ⟨_, hann⟩ := annulusExteriorCircuit_spec ha
    refine ⟨D, _, A, hD, G, hE D ?_, hInside, ?_, hRep⟩
    · intro v hv
      exact dist_le_outer_of_mem_agreementCircuitInterior A hann ((hRep v).mp hv)
    · intro v hv
      exact (hBrep v).mpr (hcover A ha ((hRep v).mp hv))
  let D (γ : List Lattice) : PolarDomain L :=
    if hγ : some γ ∈ annulusSelectionValues L x r R then Classical.choose (hw γ hγ) else B
  refine ⟨β, B, hβ, hB, H, fun v hv => dist_le_outer_of_mem_agreementCircuitInterior C hBann ((hBrep v).mp hv), ?_⟩
  apply zeroWindingPMF_one_continuousNestedCircuit_le_covering_negativeCircuit hL x r R hr hB H D E
  intro γ hγ
  simpa only [D, dif_pos hγ] using Classical.choose_spec (hw γ hγ)

/-- A positive lower bound for the alternating pair under an enclosing
positive boundary transfers to the negative circuit under the flat
covering contour. -/
theorem exists_flat_covering_window_of_alternating_pair_bound
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    {x : ℝ × ℝ} {r R : ℝ} (hr : 1 ≤ r)
    (hbox : ∀ u : Lattice, dist (Pick.toReal u) x ≤ R →
      1 ≤ u.1 ∧ u.1 ≤ (L : ℤ) - 2 ∧ 1 ≤ u.2 ∧ u.2 ≤ (L : ℤ) - 2)
    {M : PolarDomain L} {η : List Lattice} (G : CircuitBoundaryGeometry M η)
    (hM : ∀ v : Vertex L, dist (Pick.toReal (vertexRep L v)) x ≤ R → v ∈ M.interior)
    {c : ℝ≥0∞} (hc : 0 < c) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let A : Set (ZeroWindingState L) :=
      {a | continuousNestedCircuit (gaugeHeight (includeZeroWinding a).1) x r R 1 (-1)}
    let Q := positiveBoundaryPreimage (L := L) η
    c ≤ p (A ∩ Q) / p Q →
    ∃ (β : List Lattice) (B : PolarDomain L),
      annulusExteriorCircuit? flatOddHeight x r R = some β ∧
      InteriorInFundamentalSquare B ∧ CircuitBoundaryGeometry B β ∧
      c ≤ p (positiveBoundaryPreimage β ∩
        includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent B x r R) /
        p (positiveBoundaryPreimage β) := by
  dsimp only
  intro hbound
  let μ := zeroWindingPMF L 1 le_rfl
  let p := μ.toOuterMeasure
  let A : Set (ZeroWindingState L) :=
    {a | continuousNestedCircuit (gaugeHeight (includeZeroWinding a).1) x r R 1 (-1)}
  let Q := positiveBoundaryPreimage (L := L) η
  let E := e8OpenBoundaryEvent M ∅
  let V : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' E
  have hApos : 0 < p (A ∩ Q) := by
    apply pos_iff_ne_zero.mpr
    intro hz
    change c ≤ p (A ∩ Q) / p Q at hbound
    rw [hz, ENNReal.zero_div] at hbound
    exact (not_le_of_gt hc) hbound
  have hA : (A ∩ Q).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro he
    rw [he, measure_empty] at hApos
    exact (lt_irrefl _ hApos)
  obtain ⟨a, ha, _⟩ := hA
  obtain ⟨γ, _, _, _, hsel, _⟩ := annulusExteriorCircuit_some_of_continuousNestedCircuit hr ha
  have hE (D : PolarDomain L)
      (hD : ∀ v ∈ D.interior, dist (Pick.toReal (vertexRep L v)) x ≤ R) :
      IsE8WindowExteriorEvent D E := by
    have hs : D.interior ⊆ M.interior := fun v hv => hM v (hD v hv)
    apply isE8WindowExteriorEvent_e8OpenBoundaryEvent_of_support D M ∅
    · intro v hv hi
      exact M.boundary_outside _ (by simpa only [vertexMod_vertexRep] using hv) (hs hi)
    · intro q hq hi
      exact (hq.mp (hs hi.1)) (hs hi.2)
    · simp
  have hmass (S : Set (ZeroWindingState L)) : p (S ∩ V) = p (S ∩ Q) := by
    apply μ.toOuterMeasure_apply_eq_of_inter_support_eq
    ext b
    constructor
    · rintro ⟨⟨hb, hv⟩, hs⟩
      exact ⟨⟨hb, (positiveBoundaryPreimage_iff_windowBoundary_on_support hL G hs).mpr hv⟩, hs⟩
    · rintro ⟨⟨hb, hq⟩, hs⟩
      exact ⟨⟨hb, (positiveBoundaryPreimage_iff_windowBoundary_on_support hL G hs).mp hq⟩, hs⟩
  have hden : p V = p Q := by simpa only [Set.univ_inter] using hmass Set.univ
  have hV : 0 < p V := hden.symm ▸ hApos.trans_le (measure_mono inter_subset_right)
  obtain ⟨β, B, hβ, hB, H, _, hcompare⟩ := exists_flat_covering_window_negativeCircuit_ge hL hr hbox E hE hsel
  have hle := hcompare hV
  change p (A ∩ V) / p V ≤ _ at hle
  rw [hmass A, hden] at hle
  exact ⟨β, B, hβ, hB, H, hbound.trans hle⟩

end SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit
