import SquareIce.TorusLimit.DKKLMExteriorCircuit
import SquareIce.TorusLimit.E8PlanarConditionalTransport
import SquareIce.TorusLimit.AdaptiveGeometricConditioning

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
  refine ⟨D, C, hD.1, hD.2, ?_⟩
  intro u hu
  have ⟨h₁, h₂, h₃, h₄⟩ := hbox u hu
  have hrep : vertexRep L (vertexMod L u) = u :=
    vertexRep_vertexMod_of_coords L (by omega) (by omega) (by omega) (by omega)
  change Pick.toReal (vertexRep L (vertexMod L u)) ∈
    boundedComplementInterior (agreementCircuitPolygon C) ↔ _
  rw [hrep]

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

end SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit
