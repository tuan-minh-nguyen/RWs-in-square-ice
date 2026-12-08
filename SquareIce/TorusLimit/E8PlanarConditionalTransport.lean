import SquareIce.TorusLimit.E8GeometricCircuitComparison
import SquareIce.TorusLimit.E8PlanarHeightFibre

set_option warningAsError true

/-!
# Conditional planar counting on an actual square-ice exterior fibre

The supplied `zeroWindingPMF_one_exteriorFibre_planar_probability` normalizes
by the whole exterior fibre.  This module gives the further normalization by
the image of any second planar event, and transports events which include
states outside the square-ice support by exact mass preservation.  A new
full-circuit Markov identity gives transport from one positive-mass reference
fibre; an alternative proof aggregates bounds over disjoint exterior fibres.
The planar height/circuit lower bound itself is retained as an explicit
hypothesis: no unconditional proof of DKKLM (331) or of an adaptive decrement
is asserted.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport

open InfiniteVolume ProjectedSignedLaw Lemma18_5Transport
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit
open SquareIce.PartialCircuitBlocking

variable {L : ℕ} [NeZero L]

/-- On a finite probability space, sum the mass over a finite disjoint
partition of the sample space. -/
theorem pmf_toOuterMeasure_eq_sum_of_finite_partition
    {α ι : Type*} [Fintype α] [Fintype ι] (μ : PMF α) (F : ι → Set α)
    (hdisjoint : Pairwise fun i j => Disjoint (F i) (F j))
    (hcover : ∀ a, ∃ i, a ∈ F i) (K : Set α) :
    μ.toOuterMeasure K = ∑ i, μ.toOuterMeasure (K ∩ F i) := by
  classical
  simp only [PMF.toOuterMeasure_apply, tsum_fintype]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  obtain ⟨i, hi⟩ := hcover a
  have hunique (j : ι) (hj : a ∈ F j) : j = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisjoint hne) hj hi
  by_cases haK : a ∈ K
  · rw [Finset.sum_eq_single i]
    · simp [haK, hi]
    · intro j _ hji
      have hj : a ∉ F j := fun haj => hji (hunique j haj)
      simp [haK, hj]
    · intro h
      exact False.elim (h (Finset.mem_univ i))
  · simp [haK]

private theorem le_pmf_conditional_of_finite_partition
    {α ι : Type*} [Fintype α] [Fintype ι] (μ : PMF α) (F : ι → Set α)
    (hdisjoint : Pairwise fun i j => Disjoint (F i) (F j))
    (hcover : ∀ a, ∃ i, a ∈ F i) (C K : Set α) (δ : ℝ≥0∞)
    (hK : 0 < μ.toOuterMeasure K)
    (hbound : ∀ i, δ * μ.toOuterMeasure (K ∩ F i) ≤ μ.toOuterMeasure (C ∩ F i)) :
    δ ≤ μ.toOuterMeasure C / μ.toOuterMeasure K := by
  have hsum : δ * μ.toOuterMeasure K ≤ μ.toOuterMeasure C := by
    rw [pmf_toOuterMeasure_eq_sum_of_finite_partition μ F hdisjoint hcover K,
      pmf_toOuterMeasure_eq_sum_of_finite_partition μ F hdisjoint hcover C,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hbound i
  apply (ENNReal.le_div_iff_mul_le (Or.inl hK.ne')
    (Or.inl (CircuitBoundReduction.pmf_toOuterMeasure_ne_top μ K))).mpr
  exact hsum

private def polarExteriorSetoid (D : PolarDomain L) : Setoid (ZeroWindingState L) where
  r a b := b ∈ polarExteriorFibre D a
  iseqv := {
    refl := fun _ => ⟨fun _ _ => rfl, fun _ _ => Iff.rfl⟩
    symm := fun h => ⟨fun x hx => (h.1 x hx).symm, fun x hx => (h.2 x hx).symm⟩
    trans := fun hab hbc =>
      ⟨fun x hx => (hbc.1 x hx).trans (hab.1 x hx),
        fun x hx => (hbc.2 x hx).trans (hab.2 x hx)⟩ }

/-- Uniform cross-multiplied bounds on all exterior fibres give the global
conditional bound, without summing any fibre more than once. -/
theorem le_zeroWindingPMF_one_conditional_of_exterior_fibre_mul_bounds
    [Nonempty (ZeroWindingEnvironment L)] (D : PolarDomain L)
    (C K : Set (ZeroWindingState L)) (δ : ℝ≥0∞)
    (hK : 0 < (zeroWindingPMF L 1 le_rfl).toOuterMeasure K)
    (hbound : ∀ a : ZeroWindingState L,
      δ * (zeroWindingPMF L 1 le_rfl).toOuterMeasure (K ∩ polarExteriorFibre D a) ≤
        (zeroWindingPMF L 1 le_rfl).toOuterMeasure (C ∩ polarExteriorFibre D a)) :
    δ ≤ (zeroWindingPMF L 1 le_rfl).toOuterMeasure C /
      (zeroWindingPMF L 1 le_rfl).toOuterMeasure K := by
  classical
  let S := polarExteriorSetoid D
  let ι := Quotient S
  let F : ι → Set (ZeroWindingState L) := fun q => polarExteriorFibre D q.out
  let _ : Fintype ι := Fintype.ofFinite ι
  have hdisjoint : Pairwise fun q s : ι => Disjoint (F q) (F s) := by
    intro q s hqs
    rw [Set.disjoint_left]
    intro b hbq hbs
    apply hqs
    rw [← Quotient.out_eq q, ← Quotient.out_eq s]
    apply Quotient.sound
    exact S.trans hbq (S.symm hbs)
  have hcover : ∀ b : ZeroWindingState L, ∃ q : ι, b ∈ F q := by
    intro b
    refine ⟨Quotient.mk S b, ?_⟩
    exact Quotient.exact (Quotient.out_eq (Quotient.mk S b))
  exact le_pmf_conditional_of_finite_partition (zeroWindingPMF L 1 le_rfl)
    F hdisjoint hcover C K δ hK (fun q => hbound q.out)

/-- Ratio bounds are needed only on conditioning fibres of positive mass. -/
theorem le_zeroWindingPMF_one_conditional_of_exterior_fibre_ratio_bounds
    [Nonempty (ZeroWindingEnvironment L)] (D : PolarDomain L)
    (C K : Set (ZeroWindingState L)) (δ : ℝ≥0∞)
    (hK : 0 < (zeroWindingPMF L 1 le_rfl).toOuterMeasure K)
    (hbound : ∀ a : ZeroWindingState L,
      0 < (zeroWindingPMF L 1 le_rfl).toOuterMeasure (K ∩ polarExteriorFibre D a) →
      δ ≤ (zeroWindingPMF L 1 le_rfl).toOuterMeasure (C ∩ polarExteriorFibre D a) /
        (zeroWindingPMF L 1 le_rfl).toOuterMeasure (K ∩ polarExteriorFibre D a)) :
    δ ≤ (zeroWindingPMF L 1 le_rfl).toOuterMeasure C /
      (zeroWindingPMF L 1 le_rfl).toOuterMeasure K := by
  apply le_zeroWindingPMF_one_conditional_of_exterior_fibre_mul_bounds D C K δ hK
  intro a
  by_cases hpos : 0 < (zeroWindingPMF L 1 le_rfl).toOuterMeasure
      (K ∩ polarExteriorFibre D a)
  · exact (ENNReal.le_div_iff_mul_le (Or.inl hpos.ne')
      (Or.inl (CircuitBoundReduction.pmf_toOuterMeasure_ne_top _ _))).mp (hbound a hpos)
  · rw [nonpos_iff_eq_zero.mp (le_of_not_gt hpos), mul_zero]
    exact zero_le

private theorem exists_mem_inter_support_of_toOuterMeasure_pos
    {α : Type*} (μ : PMF α) {S : Set α} (hS : 0 < μ.toOuterMeasure S) :
    ∃ b, b ∈ μ.support ∧ b ∈ S := by
  by_cases hd : Disjoint μ.support S
  · exact (hS.ne' ((PMF.toOuterMeasure_apply_eq_zero_iff μ S).mpr hd)).elim
  · exact Set.not_disjoint_iff.mp hd

private theorem eq_squareIceAuxiliaryState_of_mem_support
    [Nonempty (ZeroWindingEnvironment L)] {b : ZeroWindingState L}
    (hb : b ∈ (zeroWindingPMF L 1 le_rfl).support) :
    b = squareIceAuxiliaryState b.1 := by
  rw [PMF.mem_support_iff, zeroWindingPMF_one_apply] at hb
  by_cases h : b.2 = evenAgreements b.1.1.1
  · exact Prod.ext rfl h
  · rw [if_neg h] at hb
    exact (hb rfl).elim

private theorem polarExteriorFibre_eq_of_mem {D : PolarDomain L} {a b : ZeroWindingState L}
    (hb : b ∈ polarExteriorFibre D a) : polarExteriorFibre D b = polarExteriorFibre D a := by
  let S := polarExteriorSetoid D
  ext c
  exact ⟨fun hc => S.trans hb hc, fun hc => S.trans (S.symm hb) hc⟩

noncomputable def negativeCircuitEdgeFinset (γ : List Lattice) : Finset (Vertex L) := by
  classical
  exact Finset.univ.filter fun q => q ∈ circuitSquares γ

theorem mem_negativeCircuitEdgeFinset (γ : List Lattice) (q : Vertex L) :
    q ∈ negativeCircuitEdgeFinset γ ↔ q ∈ circuitSquares γ := by
  classical
  simp [negativeCircuitEdgeFinset]

private noncomputable def negativeCircuitFamilies (D : PolarDomain L) (seed : Lattice) (r R : ℕ) :
    Set (Finset (Vertex L)) :=
  {K | ∃ γ : List Lattice, ∃ hγ : 5 ≤ γ.length,
    ObservationCircuitShape γ ∧ CircuitInAnnulus seed r R γ ∧
    Pick.toReal seed ∈ boundedComplementInterior (signedCircuitPolygon γ hγ) ∧
    InteriorObservationCircuitSupport D γ ∧ K = negativeCircuitEdgeFinset γ}

private lemma exists_consecutivePair_of_mem {γ : List Lattice} (hlen : 2 ≤ γ.length)
    {z : Lattice} (hz : z ∈ γ) :
    ∃ u v : Lattice, (z = u ∨ z = v) ∧ ConsecutivePair γ u v := by
  obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp hz
  cases post with
  | cons w ws => exact ⟨z, w, Or.inl rfl, pre, ws, rfl⟩
  | nil =>
    cases pre using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton ws w =>
      refine ⟨w, z, Or.inr rfl, ws, [], ?_⟩
      simp

private theorem exists_circuitObservationEdge (hL : Even L) {γ : List Lattice}
    (hγ : ObservationCircuitShape γ) {u v : Lattice}
    (hp : ConsecutivePair γ u v ∨ ConsecutivePair γ v u) :
    ∃ q : Vertex L, ObservationEdge q u v := by
  have hu := hp.elim (fun h => (mem_of_consecutivePair h).1) (fun h => (mem_of_consecutivePair h).2)
  have he := List.forall_iff_forall_mem.mp hγ.1 u hu
  have hd := hp.elim (fun huv => (isChain_relation_of_consecutivePair hγ.2.1 huv).1)
    (fun hvu => diagonalAdjacent_symm (isChain_relation_of_consecutivePair hγ.2.1 hvu).1)
  exact exists_observationEdge_of_diagonalAdjacent hL he hd

/-- Opening all edges of the geometric circuit in the negative configuration
certifies the actual signed open circuit. -/
theorem actualOpenObservationCircuit_neg_of_edgeFinset (hL : Even L)
    (a : ZeroWindingState L) {γ : List Lattice} (hshape : ObservationCircuitShape γ)
    (hopen : ∀ q ∈ negativeCircuitEdgeFinset γ, q ∈ spinSignedOpenEdges
      (torusSpin (includeZeroWinding a).1) a.2 false) :
    actualOpenObservationCircuit a false γ := by
  have hspin (u : Lattice) (hu : u ∈ γ) :
      actualNormalizedSpin a (vertexMod L u) =
        torusSpin (includeZeroWinding a).1 (vertexMod L u) := by
    have he := List.forall_iff_forall_mem.mp hshape.1 u hu
    have hev := (evenFace_vertexMod_iff hL (vertexMod_vertexRep L (vertexMod L u)).symm).mp he
    simp [actualNormalizedSpin, toSpinState, evenSpinRepresentative, hev]
  have hpair (u v : Lattice) (hp : ConsecutivePair γ u v ∨ ConsecutivePair γ v u) :
      actualNormalizedSpin a (vertexMod L u) = false ∧
        actualNormalizedSpin a (vertexMod L v) = false := by
    obtain ⟨q, hq⟩ := exists_circuitObservationEdge hL hshape hp
    have hmem := hopen q ((mem_negativeCircuitEdgeFinset γ q).mpr ⟨u, v, hp, hq⟩)
    have hs := (Finset.mem_filter.mp hmem).2
    have hu := hp.elim (fun h => (mem_of_consecutivePair h).1) (fun h => (mem_of_consecutivePair h).2)
    have hv := hp.elim (fun h => (mem_of_consecutivePair h).2) (fun h => (mem_of_consecutivePair h).1)
    rcases hq with hq | hq
    · rw [hq] at hs
      constructor
      · rw [hspin u hu]
        exact hs.1
      · rw [hspin v hv]
        exact hs.2
    · rw [hq] at hs
      constructor
      · rw [hspin u hu]
        exact hs.2
      · rw [hspin v hv]
        exact hs.1
  refine ⟨hshape, ?_, fun u v hp => exists_circuitObservationEdge hL hshape hp, ?_⟩
  · intro z hz
    have hγ := hshape.2.2.2
    obtain ⟨u, v, hzuv, hp⟩ := exists_consecutivePair_of_mem (by omega) hz
    have h := hpair u v (Or.inl hp)
    exact hzuv.elim (fun hzu => hzu ▸ h.1) (fun hzv => hzv ▸ h.2)
  · intro u v q hp hq
    change decide (q ∈ spinSignedOpenEdges
      (torusSpin (includeZeroWinding a).1) a.2 false) = true
    exact decide_eq_true (hopen q ((mem_negativeCircuitEdgeFinset γ q).mpr ⟨u, v, hp, hq⟩))

private theorem negativeCircuitPreimage_eq_negativeOpenFamily (hL : Even L)
    (D : PolarDomain L) (seed : Lattice) (r R : ℕ) :
    includeZeroWinding ⁻¹' e8SignedEvent
        (negativeOpenFamilyEvent (negativeCircuitFamilies D seed r R) ∅) =
      negativeCircuitPreimage D seed r R := by
  classical
  ext a
  change includeZeroWinding a ∈ e8SignedEvent
      (negativeOpenFamilyEvent (negativeCircuitFamilies D seed r R) ∅) ↔ _
  rw [mem_e8SignedEvent_negativeOpenFamilyEvent_iff]
  simp only [Finset.notMem_empty, false_or]
  change (∃ K ∈ negativeCircuitFamilies D seed r R,
      ∀ q ∈ K, q ∈ spinSignedOpenEdges
        (torusSpin (includeZeroWinding a).1) a.2 false) ↔
    ∃ γ : List Lattice, ∃ hγ : 5 ≤ γ.length,
      actualOpenObservationCircuit a false γ ∧ CircuitInAnnulus seed r R γ ∧
      Pick.toReal seed ∈ boundedComplementInterior (signedCircuitPolygon γ hγ) ∧
      InteriorObservationCircuitSupport D γ
  constructor
  · rintro ⟨K, ⟨γ, hγ, hshape, hann, hroot, hsupp, rfl⟩, hopen⟩
    exact ⟨γ, hγ, actualOpenObservationCircuit_neg_of_edgeFinset hL a hshape hopen,
      hann, hroot, hsupp⟩
  · rintro ⟨γ, hγ, hC, hann, hroot, hsupp⟩
    refine ⟨negativeCircuitEdgeFinset γ,
      ⟨γ, hγ, hC.1, hann, hroot, hsupp, rfl⟩, ?_⟩
    intro q hq
    obtain ⟨u, v, hp, he⟩ := (mem_negativeCircuitEdgeFinset γ q).mp hq
    have ho := hC.2.2.2 u v q hp he
    change decide (q ∈ spinSignedOpenEdges
      (torusSpin (includeZeroWinding a).1) a.2 false) = true at ho
    exact of_decide_eq_true ho

private theorem isE8WindowInteriorEvent_negativeCircuit (hL : Even L)
    (D : PolarDomain L) (seed : Lattice) (r R : ℕ) :
    IsE8WindowInteriorEvent D (e8SignedEvent
      (negativeOpenFamilyEvent (negativeCircuitFamilies D seed r R) ∅)) := by
  apply isE8WindowInteriorEvent_negativeOpenFamilyEvent hL
  rintro K ⟨γ, hγ, hshape, hann, hroot, hsupp, rfl⟩ q hq _
  obtain ⟨u, v, hp, he⟩ := (mem_negativeCircuitEdgeFinset γ q).mp hq
  exact Or.inl (hsupp.2 u v q hp he)

/-- The homogeneous Markov identity for the literal full negative circuit.
It lets (331) be proved from one admissible exterior fibre rather than from
a bound uniform over every exact exterior. -/
theorem zeroWindingPMF_positiveBoundary_negativeCircuit_exterior_conditional
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L} {γ : List Lattice}
    (hL : Even L) (hD : InteriorInFundamentalSquare D) (G : CircuitBoundaryGeometry D γ)
    (c : ℝ≥0) (hc : 1 ≤ c) (seed : Lattice) (r R : ℕ)
    (a : ZeroWindingState L) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let Q := positiveBoundaryPreimage (L := L) γ
    let U := negativeCircuitPreimage D seed r R
    let F := polarExteriorFibre D a
    0 < p (Q ∩ F) → p (Q ∩ (U ∩ F)) / p (Q ∩ F) = p (Q ∩ U) / p Q := by
  have hB : IsE8WindowInteriorEvent D (Set.univ : Set (State L)) := by
    intro x y _ _ _ _
    rfl
  have h := zeroWindingPMF_openBoundary_exterior_conditional_inter hL hD c hc
    (positiveCircuitReveal hL G.shape).edgeSupport
    (isE8WindowInteriorEvent_negativeCircuit hL D seed r R) hB
    (isE8WindowExteriorEvent_fibre D (includeZeroWinding a))
  dsimp only at h ⊢
  simp only [Set.preimage_inter] at h
  rw [preimage_e8WindowExteriorFibre] at h
  simp only [Set.preimage_univ, Set.inter_univ, Set.univ_inter,
    ← positiveBoundaryPreimage_eq_e8OpenBoundaryEvent hL G,
    negativeCircuitPreimage_eq_negativeOpenFamily hL] at h
  exact h

/-- The actual auxiliary state attached to a planar height completion. -/
noncomputable def squareIcePlanarState [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (f : PlanarHeightFibre D a) :
    ZeroWindingState L :=
  (planarHeightFibreEquiv_squareIceAuxiliaryFibre hD a f).1

private theorem squareIcePlanarState_mem_fibre_inter_support
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) (a : ZeroWindingEnvironment L × Bool)
    (f : PlanarHeightFibre D a) :
    squareIcePlanarState hD a f ∈
      polarExteriorFibre D (squareIceAuxiliaryState a) ∩
        (zeroWindingPMF L 1 le_rfl).support :=
  (planarHeightFibreEquiv_squareIceAuxiliaryFibre hD a f).2

private theorem squareIcePlanarState_surjective_on_fibre_inter_support
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) (a : ZeroWindingEnvironment L × Bool)
    {b : ZeroWindingState L}
    (hb : b ∈ polarExteriorFibre D (squareIceAuxiliaryState a) ∩
      (zeroWindingPMF L 1 le_rfl).support) :
    ∃ f : PlanarHeightFibre D a, squareIcePlanarState hD a f = b := by
  let e := planarHeightFibreEquiv_squareIceAuxiliaryFibre hD a
  let f : PlanarHeightFibre D a := e.symm ⟨b, hb⟩
  refine ⟨f, ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)

/-- The image of the preimage under the planar-completion map is exactly the
relevant actual event restricted to the fibre and to the support. -/
theorem squareIcePlanarState_image_preimage [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (C : Set (ZeroWindingState L)) :
    squareIcePlanarState hD a '' (squareIcePlanarState hD a ⁻¹' C) =
      (polarExteriorFibre D (squareIceAuxiliaryState a) ∩
        (zeroWindingPMF L 1 le_rfl).support) ∩ C := by
  ext b
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨squareIcePlanarState_mem_fibre_inter_support hD a f, hf⟩
  · intro hb
    obtain ⟨f, rfl⟩ := squareIcePlanarState_surjective_on_fibre_inter_support hD a hb.1
    exact ⟨f, hb.2, rfl⟩

/-- Restriction to the support does not change any actual PMF mass, so the
preimage of an arbitrary event has exactly the corresponding fibre-event mass. -/
theorem zeroWindingPMF_one_squareIcePlanarState_preimage
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) (a : ZeroWindingEnvironment L × Bool)
    (C : Set (ZeroWindingState L)) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    p (squareIcePlanarState hD a '' (squareIcePlanarState hD a ⁻¹' C)) =
      p (polarExteriorFibre D (squareIceAuxiliaryState a) ∩ C) := by
  let μ := zeroWindingPMF L 1 le_rfl
  let F := polarExteriorFibre D (squareIceAuxiliaryState a)
  dsimp only
  apply μ.toOuterMeasure_apply_eq_of_inter_support_eq
  rw [squareIcePlanarState_image_preimage hD a C]
  ext b
  simp only [Set.mem_inter_iff]
  tauto

/-- Uniform counting probability after conditioning on a second planar event.
The common whole-fibre mass and total cardinality cancel. -/
theorem zeroWindingPMF_one_exteriorFibre_planar_conditional_probability
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) (a : ZeroWindingEnvironment L × Bool)
    (A B : Set (PlanarHeightFibre D a)) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    p (squareIcePlanarState hD a '' A) / p (squareIcePlanarState hD a '' B) =
      (Nat.card A : ℝ≥0∞) / (Nat.card B : ℝ≥0∞) := by
  let e := planarHeightFibreEquiv_squareIceAuxiliaryFibre hD a
  let _ : Finite (PlanarHeightFibre D a) := Finite.of_equiv _ e.symm
  let _ : Nonempty (PlanarHeightFibre D a) :=
    ⟨⟨twoGaugeHeight a, oneLipschitz_twoGaugeHeight a, fun _ _ => rfl⟩⟩
  let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
  let F := polarExteriorFibre D (squareIceAuxiliaryState a)
  let N : ℝ≥0∞ := Nat.card (PlanarHeightFibre D a)
  have hN0 : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast Nat.card_pos.ne'
  have hNt : N ≠ ∞ := ENNReal.natCast_ne_top _
  have hF0 : p F ≠ 0 := (zeroWindingPMF_one_exteriorFibre_pos D a).ne'
  have hFt : p F ≠ ∞ := CircuitBoundReduction.pmf_toOuterMeasure_ne_top _ _
  have hA := zeroWindingPMF_one_exteriorFibre_planar_probability hD a A
  have hB := zeroWindingPMF_one_exteriorFibre_planar_probability hD a B
  change p (squareIcePlanarState hD a '' A) / p F =
    (Nat.card A : ℝ≥0∞) / N at hA
  change p (squareIcePlanarState hD a '' B) / p F =
    (Nat.card B : ℝ≥0∞) / N at hB
  have hnum : p (squareIcePlanarState hD a '' A) =
      ((Nat.card A : ℝ≥0∞) / N) * p F := by
    calc
      p (squareIcePlanarState hD a '' A) =
          (p (squareIcePlanarState hD a '' A) / p F) * p F :=
        (ENNReal.div_mul_cancel hF0 hFt).symm
      _ = ((Nat.card A : ℝ≥0∞) / N) * p F := by rw [hA]
  have hden : p (squareIcePlanarState hD a '' B) =
      ((Nat.card B : ℝ≥0∞) / N) * p F := by
    calc
      p (squareIcePlanarState hD a '' B) =
          (p (squareIcePlanarState hD a '' B) / p F) * p F :=
        (ENNReal.div_mul_cancel hF0 hFt).symm
      _ = ((Nat.card B : ℝ≥0∞) / N) * p F := by rw [hB]
  have hc0 : p F / N ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hF0, hNt⟩
  have hct : p F / N ≠ ∞ := ENNReal.div_ne_top hFt hN0
  dsimp only
  rw [hnum, hden]
  change (((Nat.card A : ℝ≥0∞) / N) * p F) /
      (((Nat.card B : ℝ≥0∞) / N) * p F) = _
  calc
    (((Nat.card A : ℝ≥0∞) / N) * p F) /
        (((Nat.card B : ℝ≥0∞) / N) * p F) =
        ((Nat.card A : ℝ≥0∞) * (p F / N)) /
          ((Nat.card B : ℝ≥0∞) * (p F / N)) := by
            congr 1 <;> simp only [div_eq_mul_inv] <;> ring
    _ = (Nat.card A : ℝ≥0∞) / (Nat.card B : ℝ≥0∞) :=
      ENNReal.mul_div_mul_right _ _ hc0 hct

/-- Exact conditional planar counting for arbitrary actual events, with all
off-support states retained on the right through their (zero) actual masses. -/
theorem zeroWindingPMF_one_exteriorFibre_planar_conditional_preimage_probability
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) (a : ZeroWindingEnvironment L × Bool)
    (C K : Set (ZeroWindingState L)) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let F := polarExteriorFibre D (squareIceAuxiliaryState a)
    let ψ := squareIcePlanarState hD a
    p (F ∩ C) / p (F ∩ K) =
      (Nat.card (ψ ⁻¹' C) : ℝ≥0∞) / (Nat.card (ψ ⁻¹' K) : ℝ≥0∞) := by
  dsimp only
  rw [← zeroWindingPMF_one_squareIcePlanarState_preimage hD a C,
    ← zeroWindingPMF_one_squareIcePlanarState_preimage hD a K]
  exact zeroWindingPMF_one_exteriorFibre_planar_conditional_probability hD a _ _

/-- A planar counting lower bound gives the same lower bound for the literal
both-zero-winding square-ice law on the actual exterior fibre. -/
theorem le_zeroWindingPMF_one_exteriorFibre_conditional_of_planar_bound
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) (a : ZeroWindingEnvironment L × Bool)
    (C K : Set (ZeroWindingState L)) (δ : ℝ≥0∞)
    (hδ : δ ≤ (Nat.card (squareIcePlanarState hD a ⁻¹' C) : ℝ≥0∞) /
      (Nat.card (squareIcePlanarState hD a ⁻¹' K) : ℝ≥0∞)) :
    δ ≤ (zeroWindingPMF L 1 le_rfl).toOuterMeasure
        (polarExteriorFibre D (squareIceAuxiliaryState a) ∩ C) /
      (zeroWindingPMF L 1 le_rfl).toOuterMeasure
        (polarExteriorFibre D (squareIceAuxiliaryState a) ∩ K) := by
  rw [zeroWindingPMF_one_exteriorFibre_planar_conditional_preimage_probability hD a C K]
  exact hδ

/-- The precise positive-contour/negative-circuit conditional probability
on one actual exterior fibre, including the centre-surrounding and interior
support conditions in `negativeCircuitPreimage`. -/
theorem zeroWindingPMF_one_positiveBoundary_negativeCircuit_fibre_planar_probability
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) (a : ZeroWindingEnvironment L × Bool)
    (γ : List Lattice) (seed : Lattice) (r R : ℕ) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let F := polarExteriorFibre D (squareIceAuxiliaryState a)
    let Q := positiveBoundaryPreimage (L := L) γ
    let U := negativeCircuitPreimage D seed r R
    let ψ := squareIcePlanarState hD a
    p (Q ∩ (U ∩ F)) / p (Q ∩ F) =
      (Nat.card (ψ ⁻¹' (Q ∩ U)) : ℝ≥0∞) / (Nat.card (ψ ⁻¹' Q) : ℝ≥0∞) := by
  dsimp only
  have h := zeroWindingPMF_one_exteriorFibre_planar_conditional_preimage_probability
    hD a (positiveBoundaryPreimage γ ∩ negativeCircuitPreimage D seed r R)
      (positiveBoundaryPreimage γ)
  dsimp only at h
  have hnum : polarExteriorFibre D (squareIceAuxiliaryState a) ∩
      (positiveBoundaryPreimage γ ∩ negativeCircuitPreimage D seed r R) =
      positiveBoundaryPreimage γ ∩
        (negativeCircuitPreimage D seed r R ∩ polarExteriorFibre D (squareIceAuxiliaryState a)) := by
    ext b
    simp only [Set.mem_inter_iff]
    tauto
  have hden : polarExteriorFibre D (squareIceAuxiliaryState a) ∩ positiveBoundaryPreimage γ =
      positiveBoundaryPreimage γ ∩ polarExteriorFibre D (squareIceAuxiliaryState a) := by
    ext b
    simp only [Set.mem_inter_iff]
    tauto
  rw [hnum, hden] at h
  exact h

/-- The transport consumer: any uniform positive planar counting lower bound
for the literal contour and centre-surrounding circuit events yields the same
actual both-zero-winding square-ice lower bound on every admissible fibre. -/
theorem le_zeroWindingPMF_one_positiveBoundary_negativeCircuit_fibre_of_planar_bound
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) (a : ZeroWindingEnvironment L × Bool)
    (γ : List Lattice) (δ : ℝ≥0∞)
    (hplanar : ∀ (seed : Lattice) (r R : ℕ),
      δ ≤ (Nat.card (squareIcePlanarState hD a ⁻¹'
          (positiveBoundaryPreimage γ ∩ negativeCircuitPreimage D seed r R)) : ℝ≥0∞) /
        (Nat.card (squareIcePlanarState hD a ⁻¹' positiveBoundaryPreimage γ) : ℝ≥0∞)) :
    ∀ (seed : Lattice) (r R : ℕ),
      δ ≤ (zeroWindingPMF L 1 le_rfl).toOuterMeasure
          (positiveBoundaryPreimage γ ∩
            (negativeCircuitPreimage D seed r R ∩ polarExteriorFibre D (squareIceAuxiliaryState a))) /
        (zeroWindingPMF L 1 le_rfl).toOuterMeasure
          (positiveBoundaryPreimage γ ∩ polarExteriorFibre D (squareIceAuxiliaryState a)) := by
  intro seed r R
  rw [zeroWindingPMF_one_positiveBoundary_negativeCircuit_fibre_planar_probability hD a γ seed r R]
  exact hplanar seed r R

/-- Transport (331) from one positive-mass planar fibre. The full-circuit
Markov identity turns the global positive-contour probability into exactly
the conditional planar-fibre probability. -/
theorem le_zeroWindingPMF_one_positiveBoundary_negativeCircuit_of_single_planar_fibre
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L} {γ : List Lattice}
    (hL : Even L) (hD : InteriorInFundamentalSquare D) (G : CircuitBoundaryGeometry D γ)
    (a : ZeroWindingEnvironment L × Bool) (δ : ℝ≥0∞)
    (hpos : 0 < (zeroWindingPMF L 1 le_rfl).toOuterMeasure
      (positiveBoundaryPreimage γ ∩ polarExteriorFibre D (squareIceAuxiliaryState a)))
    (hplanar : ∀ (seed : Lattice) (r R : ℕ),
      δ ≤ (Nat.card (squareIcePlanarState hD a ⁻¹'
          (positiveBoundaryPreimage γ ∩ negativeCircuitPreimage D seed r R)) : ℝ≥0∞) /
        (Nat.card (squareIcePlanarState hD a ⁻¹' positiveBoundaryPreimage γ) : ℝ≥0∞)) :
    ∀ (seed : Lattice) (r R : ℕ),
      δ ≤ (zeroWindingPMF L 1 le_rfl).toOuterMeasure
          (positiveBoundaryPreimage γ ∩ negativeCircuitPreimage D seed r R) /
        (zeroWindingPMF L 1 le_rfl).toOuterMeasure (positiveBoundaryPreimage γ) := by
  intro seed r R
  rw [← zeroWindingPMF_positiveBoundary_negativeCircuit_exterior_conditional
    hL hD G 1 le_rfl seed r R (squareIceAuxiliaryState a) hpos]
  rw [zeroWindingPMF_one_positiveBoundary_negativeCircuit_fibre_planar_probability hD a γ seed r R]
  exact hplanar seed r R

/-- Transport (331): a uniform bound on every canonical square-ice planar
exterior fibre gives the homogeneous positive-contour lower bound on the
actual normalized both-zero-winding law.  No winding condition is averaged
away: the partition is inside `ZeroWindingState`. -/
theorem le_zeroWindingPMF_one_positiveBoundary_negativeCircuit_of_uniform_planar_bound
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) (γ : List Lattice) (δ : ℝ≥0∞)
    (hQ : 0 < (zeroWindingPMF L 1 le_rfl).toOuterMeasure (positiveBoundaryPreimage γ))
    (hplanar : ∀ (a : ZeroWindingEnvironment L × Bool) (seed : Lattice) (r R : ℕ),
      (squareIcePlanarState hD a ⁻¹' positiveBoundaryPreimage γ).Nonempty →
      δ ≤ (Nat.card (squareIcePlanarState hD a ⁻¹'
          (positiveBoundaryPreimage γ ∩ negativeCircuitPreimage D seed r R)) : ℝ≥0∞) /
        (Nat.card (squareIcePlanarState hD a ⁻¹' positiveBoundaryPreimage γ) : ℝ≥0∞)) :
    ∀ (seed : Lattice) (r R : ℕ),
      δ ≤ (zeroWindingPMF L 1 le_rfl).toOuterMeasure
          (positiveBoundaryPreimage γ ∩ negativeCircuitPreimage D seed r R) /
        (zeroWindingPMF L 1 le_rfl).toOuterMeasure (positiveBoundaryPreimage γ) := by
  intro seed r R
  apply le_zeroWindingPMF_one_conditional_of_exterior_fibre_ratio_bounds D
    (positiveBoundaryPreimage γ ∩ negativeCircuitPreimage D seed r R)
    (positiveBoundaryPreimage γ) δ hQ
  intro a hpos
  obtain ⟨b, hbs, hbQ, hbF⟩ := exists_mem_inter_support_of_toOuterMeasure_pos
    (zeroWindingPMF L 1 le_rfl) hpos
  have hb : b = squareIceAuxiliaryState b.1 := eq_squareIceAuxiliaryState_of_mem_support hbs
  have hF : polarExteriorFibre D (squareIceAuxiliaryState b.1) = polarExteriorFibre D a := by
    rw [← hb]
    exact polarExteriorFibre_eq_of_mem hbF
  have hbSelf : b ∈ polarExteriorFibre D b := ⟨fun _ _ => rfl, fun _ _ => Iff.rfl⟩
  have hbOwn : b ∈ polarExteriorFibre D (squareIceAuxiliaryState b.1) ∩
      (zeroWindingPMF L 1 le_rfl).support := by
    rw [← hb]
    exact ⟨hbSelf, hbs⟩
  obtain ⟨f, hf⟩ := squareIcePlanarState_surjective_on_fibre_inter_support hD b.1 hbOwn
  have hQne : (squareIcePlanarState hD b.1 ⁻¹' positiveBoundaryPreimage γ).Nonempty := by
    refine ⟨f, ?_⟩
    change squareIcePlanarState hD b.1 f ∈ positiveBoundaryPreimage γ
    rw [hf]
    exact hbQ
  have hplanarb := le_zeroWindingPMF_one_exteriorFibre_conditional_of_planar_bound
    hD b.1 (positiveBoundaryPreimage γ ∩ negativeCircuitPreimage D seed r R)
      (positiveBoundaryPreimage γ) δ (hplanar b.1 seed r R hQne)
  rw [hF] at hplanarb
  simpa only [Set.inter_comm, Set.inter_left_comm, Set.inter_assoc] using hplanarb

/-- Single-fibre final consumer of (329)--(331). Only the reference fibre
used for the planar theorem must carry a counting bound; the protective
observation may be a different actual exterior fibre. -/
theorem le_zeroWindingPMF_one_positiveBoundary_partialNegativeCircuit_fibre_of_single_planar_fibre
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L} {γ : List Lattice}
    (hL : Even L) (hD : InteriorInFundamentalSquare D) (G : CircuitBoundaryGeometry D γ)
    (seed : Lattice) (r R : ℕ) (S J : Set (Vertex L))
    (hS : ∀ q ∈ S, D.InsideSquare q ∨ D.CrossingSquare q)
    (hJ : ∀ (q : Vertex L) (u v : Lattice), u ∈ centeredFaceBox seed R →
      v ∈ centeredFaceBox seed R → ObservationEdge q u v → q ∉ J →
        D.InsideSquare q ∨ D.CrossingSquare q)
    (a : ZeroWindingState L) (b : ZeroWindingEnvironment L × Bool) (δ : ℝ≥0∞) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let Q := positiveBoundaryPreimage (L := L) γ
    let V := partialNegativeCircuitPreimage seed r R J
    let B := negativeBoundaryPreimage S
    let F := polarExteriorFibre D a
    let H := polarExteriorFibre D (squareIceAuxiliaryState b)
    0 < p (Q ∩ (B ∩ F)) → 0 < p (Q ∩ H) →
      (∀ (seed : Lattice) (r R : ℕ),
        δ ≤ (Nat.card (squareIcePlanarState hD b ⁻¹' (Q ∩
            negativeCircuitPreimage D seed r R)) : ℝ≥0∞) /
          (Nat.card (squareIcePlanarState hD b ⁻¹' Q) : ℝ≥0∞)) →
      δ ≤ p (Q ∩ ((V ∩ B) ∩ F)) / p (Q ∩ (B ∩ F)) := by
  dsimp only
  intro hpos hposb hplanar
  have hcircuit := le_zeroWindingPMF_one_positiveBoundary_negativeCircuit_of_single_planar_fibre
    hL hD G b δ hposb hplanar seed r R
  exact hcircuit.trans
    (zeroWindingPMF_positiveBoundary_partialNegativeCircuit_fibre_comparison
      hL hD G 1 le_rfl seed r R S J hS hJ a hpos)

/-- Checked final consumer of (329)--(331): a uniform actual planar-counting
bound yields the partial negative circuit lower bound on the prescribed full
exterior fibre, with the forced negative edges and all both-zero constraints
unchanged. -/
theorem le_zeroWindingPMF_one_positiveBoundary_partialNegativeCircuit_fibre_of_uniform_planar_bound
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L} {γ : List Lattice}
    (hL : Even L) (hD : InteriorInFundamentalSquare D) (G : CircuitBoundaryGeometry D γ)
    (seed : Lattice) (r R : ℕ) (S J : Set (Vertex L))
    (hS : ∀ q ∈ S, D.InsideSquare q ∨ D.CrossingSquare q)
    (hJ : ∀ (q : Vertex L) (u v : Lattice), u ∈ centeredFaceBox seed R →
      v ∈ centeredFaceBox seed R → ObservationEdge q u v → q ∉ J →
        D.InsideSquare q ∨ D.CrossingSquare q)
    (a : ZeroWindingState L) (δ : ℝ≥0∞) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let Q := positiveBoundaryPreimage (L := L) γ
    let V := partialNegativeCircuitPreimage seed r R J
    let B := negativeBoundaryPreimage S
    let F := polarExteriorFibre D a
    0 < p (Q ∩ (B ∩ F)) →
      (∀ (b : ZeroWindingEnvironment L × Bool) (seed : Lattice) (r R : ℕ),
        (squareIcePlanarState hD b ⁻¹' Q).Nonempty →
        δ ≤ (Nat.card (squareIcePlanarState hD b ⁻¹' (Q ∩
            negativeCircuitPreimage D seed r R)) : ℝ≥0∞) /
          (Nat.card (squareIcePlanarState hD b ⁻¹' Q) : ℝ≥0∞)) →
      δ ≤ p (Q ∩ ((V ∩ B) ∩ F)) / p (Q ∩ (B ∩ F)) := by
  dsimp only
  intro hpos hplanar
  have hQ : 0 < (zeroWindingPMF L 1 le_rfl).toOuterMeasure (positiveBoundaryPreimage γ) := by
    apply hpos.trans_le
    apply measure_mono
    intro b hb
    exact hb.1
  have hcircuit := le_zeroWindingPMF_one_positiveBoundary_negativeCircuit_of_uniform_planar_bound
    hD γ δ hQ hplanar seed r R
  exact hcircuit.trans
    (zeroWindingPMF_positiveBoundary_partialNegativeCircuit_fibre_comparison
      hL hD G 1 le_rfl seed r R S J hS hJ a hpos)

end SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport
