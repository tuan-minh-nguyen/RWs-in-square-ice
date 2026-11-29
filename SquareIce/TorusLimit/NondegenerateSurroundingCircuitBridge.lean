import SquareIce.TorusLimit.HomogeneousCircuitEstimateObstruction
import SquareIce.TorusLimit.ScarFreeHomogeneousPolar
import SquareIce.TorusLimit.FiniteComponentFlipDLR

/-!
# Centre-surrounding refinement of the annular-circuit event

The support condition `CircuitInAnnulus` does not say that a closed list
surrounds the annulus centre.  This module adds the missing Jordan-interior
condition and connects it to the existing graph-separation API.  It also
constructs an actual supported both-zero-winding negative-circuit witness at
a nondegenerate torus scale for which the support condition holds but the
centre-surrounding condition fails.

This is deterministic geometry, not a circuit probability estimate.  In
particular, no RSW theorem, Corollary 16.6, Lemma 18.6, or Lemma 19.4 is
asserted here.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SurroundingCircuitBridge

open InfiniteVolume DKKLMPolarExplored HomogeneousCircuitObstruction
open SquareIce.PartialCircuitBlocking

/-- A negative agreement circuit supported in the annulus and in the polar
interior, together with the source-required condition that its Jordan bounded
side contains the annulus centre.  The polygon is height- and gauge-independent. -/
def surroundingNegativeAnnularCircuitEvent {L : ℕ} [NeZero L]
    (D : PolarDomain L) (seed : Lattice) (r R : ℕ) : Set (ZeroWindingState L) :=
  {a | ∃ γ : List Lattice, ∃ hγ : 5 ≤ γ.length,
    SignedAgreementCircuit (twoGaugeHeight a.1) (-1) γ ∧
    CircuitInAnnulus seed r R γ ∧ (∀ z ∈ γ, D.Inside z) ∧
    Pick.toReal seed ∈ boundedComplementInterior (signedCircuitPolygon γ hγ)}

/-- The centre-surrounding event refines the previously defined support-only
annular-circuit event, with all interior and both-zero-winding data retained. -/
theorem surroundingNegativeAnnularCircuitEvent_subset {L : ℕ} [NeZero L]
    (D : PolarDomain L) (seed : Lattice) (r R : ℕ) :
    surroundingNegativeAnnularCircuitEvent D seed r R ⊆
      interiorNegativeAnnularCircuitEvent D seed r R := by
  intro a
  rintro ⟨γ, _hγ, C, hann, hinside, _hroot⟩
  exact ⟨γ, C, hann, hinside⟩

/-- Centre-surrounding is a geometric condition on the witness list, so the
refined event remains exactly polar-interior measurable. -/
theorem isPolarInteriorEvent_surroundingNegativeAnnularCircuitEvent
    {L : ℕ} [NeZero L] (D : PolarDomain L) (seed : Lattice) (r R : ℕ) :
    IsPolarInteriorEvent D (surroundingNegativeAnnularCircuitEvent D seed r R) := by
  intro a b hs _he
  constructor
  · rintro ⟨γ, hγ, C, hann, hinside, hroot⟩
    refine ⟨γ, hγ, ?_, hann, hinside, hroot⟩
    exact (signedAgreementCircuit_congr_of_evenSpin
      (fun z hz he => hs z (hinside z hz) he)).mp C
  · rintro ⟨γ, hγ, C, hann, hinside, hroot⟩
    refine ⟨γ, hγ, ?_, hann, hinside, hroot⟩
    exact (signedAgreementCircuit_congr_of_evenSpin
      (fun z hz he => hs z (hinside z hz) he)).mpr C

/-- A centre-surrounding witness supplies the actual graph-separation
certificate used by the wired arm and cut-circuit geometry. -/
theorem circuitSeparates_of_mem_surroundingNegativeAnnularCircuitEvent
    {L : ℕ} [NeZero L] {D : PolarDomain L} {a : ZeroWindingState L}
    {seed : Lattice} {r R : ℕ}
    (ha : a ∈ surroundingNegativeAnnularCircuitEvent D seed r R) :
    ∃ γ : List Lattice, ∃ _C : SignedAgreementCircuit (twoGaugeHeight a.1) (-1) γ,
      CircuitSeparates (twoGaugeHeight a.1) seed γ R := by
  rcases ha with ⟨γ, _hγ, _C, hann, _hinside, hroot⟩
  refine ⟨γ, _C, circuitSeparates_of_mem_boundedComplementInterior _C hann ?_⟩
  exact hroot

/-- Adding two to a height reverses every selected spin.  Hence it sends a
positive signed agreement circuit to a negative one without changing its
list, Jordan polygon, annulus, or interior support. -/
theorem signedAgreementCircuit_add_two_neg {h : Lattice → ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h 1 γ) :
    SignedAgreementCircuit (fun z => h z + 2) (-1) γ := by
  refine ⟨?_, C.2.1, C.2.2.1, C.2.2.2⟩
  refine ⟨List.forall_iff_forall_mem.mpr ?_, C.path.2.imp_of_mem_imp ?_⟩
  · intro z hz
    have hz' := List.forall_iff_forall_mem.mp C.path.1 z hz
    refine ⟨hz'.1, ?_⟩
    rw [evenSpin_add_two, hz'.2]
  · intro u v _hu _hv huv
    refine ⟨huv.1, huv.2.1, ?_⟩
    rw [evenSpin_add_two, evenSpin_add_two, huv.2.2]

/-- A unit circuit well inside the period-32 fundamental window and at
nondegenerate annular scale `r = 4`, `R = 8`. -/
def nondegenerateCircuit : List Lattice := unitSelectedLoop (7, 6)

lemma oddFace_nondegenerateCircuitSeed : OddFace (7, 6) := by
  norm_num [OddFace, Int.odd_iff]

lemma nondegenerateCircuit_flatOdd :
    SignedAgreementCircuit flatOddHeight 1 nondegenerateCircuit := by
  rw [nondegenerateCircuit, flatOddHeight_eq_zeroEvenHeight (7, 6)]
  exact signedAgreementCircuit_unitSelectedLoop oddFace_nondegenerateCircuitSeed true

lemma nondegenerateCircuit_length : 5 ≤ nondegenerateCircuit.length := by
  norm_num [nondegenerateCircuit, unitSelectedLoop]

lemma nondegenerateCircuit_mem_window : ∀ w ∈ nondegenerateCircuit,
    1 ≤ w.1 ∧ w.1 ≤ (32 : ℤ) - 2 ∧ 1 ≤ w.2 ∧ w.2 ≤ (32 : ℤ) - 2 := by
  intro w hw
  norm_num [nondegenerateCircuit, unitSelectedLoop] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma nondegenerateCircuit_annulus :
    CircuitInAnnulus 0 4 8 nondegenerateCircuit := by
  rw [CircuitInAnnulus, List.forall_iff_forall_mem]
  intro z hz
  norm_num [nondegenerateCircuit, unitSelectedLoop] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [mem_centeredFaceBox, latticeRadius]

/-- The periodic interior used below contains every odd face and precisely
the four unit-circuit even-face classes.  Every other even face is boundary. -/
def nondegenerateInterior (u : Vertex 32) : Prop :=
  OddFace (vertexRep 32 u) ∨ vertexRep 32 u ∈ nondegenerateCircuit

lemma not_nondegenerateInterior_zero :
    ¬ nondegenerateInterior (vertexMod 32 (0 : Lattice)) := by
  have hr : vertexRep 32 (vertexMod 32 (0 : Lattice)) = 0 := by
    apply vertexRep_vertexMod_of_coords 32 <;> norm_num
  rw [nondegenerateInterior, hr]
  norm_num [OddFace, Int.odd_iff, nondegenerateCircuit, unitSelectedLoop, Prod.ext_iff]

lemma not_nondegenerateInterior_twoTwo :
    ¬ nondegenerateInterior (vertexMod 32 (2, 2)) := by
  have hr : vertexRep 32 (vertexMod 32 (2, 2)) = (2, 2) := by
    apply vertexRep_vertexMod_of_coords 32 <;> norm_num
  rw [nondegenerateInterior, hr]
  norm_num [OddFace, Int.odd_iff, nondegenerateCircuit, unitSelectedLoop, Prod.ext_iff]

/-- Every face outside the periodic interior is marked; the second
distinguished face is the unique negative-labelled boundary class. -/
noncomputable def nondegenerateBoundarySign (u : Vertex 32) : Option Bool := by
  classical
  exact if nondegenerateInterior u then none
    else if u = vertexMod 32 (2, 2) then some false else some true

/-- A valid large polar domain containing the explicit circuit in its
interior.  Its origin and a second even face carry the two boundary labels. -/
noncomputable def nondegenerateDomain : PolarDomain 32 where
  interior := {u | nondegenerateInterior u}
  boundarySign := nondegenerateBoundarySign
  plusFace := 0
  minusFace := (2, 2)
  plus_sign := by
    classical
    simp [nondegenerateBoundarySign, not_nondegenerateInterior_zero,
      show vertexMod 32 (0 : Lattice) ≠ vertexMod 32 (2, 2) by decide]
  minus_sign := by
    classical
    simp [nondegenerateBoundarySign, not_nondegenerateInterior_twoTwo]
  origin_outside := by
    exact not_nondegenerateInterior_zero
  boundary_outside := by
    classical
    intro x hx hi
    change nondegenerateInterior (vertexMod 32 x) at hi
    simp [nondegenerateBoundarySign, hi] at hx
  boundary_even := by
    classical
    intro x hx
    have hnot : ¬ nondegenerateInterior (vertexMod 32 x) := by
      intro hi
      simp [nondegenerateBoundarySign, hi] at hx
    have he : EvenFace (vertexRep 32 (vertexMod 32 x)) := by
      rcases evenFace_or_oddFace (vertexRep 32 (vertexMod 32 x)) with he | ho
      · exact he
      · exact False.elim (hnot (Or.inl ho))
    have hvm : vertexMod 32 x = vertexMod 32 (vertexRep 32 (vertexMod 32 x)) :=
      (vertexMod_vertexRep 32 _).symm
    exact (OddSpinCompletion.evenFace_iff_of_vertexMod_eq (by decide) hvm).mpr he
  adjacent_boundary := by
    classical
    intro x y _hxy _hx hy
    change ¬ nondegenerateInterior (vertexMod 32 y) at hy
    rw [nondegenerateBoundarySign, if_neg hy]
    split <;> simp

lemma nondegenerateCircuit_inside : ∀ z ∈ nondegenerateCircuit,
    nondegenerateDomain.Inside z := by
  intro z hz
  change nondegenerateInterior (vertexMod 32 z)
  apply Or.inr
  rw [vertexRep_vertexMod_of_mem_window 32 hz nondegenerateCircuit_mem_window]
  exact hz

lemma nondegenerateInterior_nonempty : ∃ u : Vertex 32,
    u ∈ nondegenerateDomain.interior := by
  refine ⟨vertexMod 32 (7, 5), nondegenerateCircuit_inside (7, 5) ?_⟩
  norm_num [nondegenerateCircuit, unitSelectedLoop]

/-- The actual normalized both-zero-winding law has a period-32 flat
representative. -/
noncomputable instance nondegenerateEnvironmentNonempty :
    Nonempty (ZeroWindingEnvironment 32) :=
  ⟨FiniteComponentFlipDLR.flatOddSample 16⟩

/-- The reversed-gauge flat representative, charged by the normalized
both-zero-winding square-ice law. -/
noncomputable def nondegenerateNegativeState : ZeroWindingState 32 :=
  ((FiniteComponentFlipDLR.flatOddSample 16, true),
    evenAgreements (FiniteComponentFlipDLR.flatOddSample 16).1)

lemma twoGaugeHeight_nondegenerateNegativeState :
    twoGaugeHeight nondegenerateNegativeState.1 = fun z => flatOddHeight z + 2 := by
  change twoGaugeHeight (FiniteComponentFlipDLR.flatOddSample 16, true) = _
  rw [twoGaugeHeight_true]
  unfold FiniteComponentFlipDLR.flatOddSample
  rw [zeroWindingHeight_environmentOfHeight]
  rfl

lemma nondegenerateNegativeState_circuit :
    SignedAgreementCircuit (twoGaugeHeight nondegenerateNegativeState.1)
      (-1) nondegenerateCircuit := by
  rw [twoGaugeHeight_nondegenerateNegativeState]
  exact signedAgreementCircuit_add_two_neg nondegenerateCircuit_flatOdd

lemma nondegenerateNegativeState_mem_support :
    nondegenerateNegativeState ∈ (zeroWindingPMF 32 1 le_rfl).support := by
  rw [PMF.mem_support_iff, zeroWindingPMF_one_apply]
  rw [if_pos (show nondegenerateNegativeState.2 =
    evenAgreements nondegenerateNegativeState.1.1.1 from rfl)]
  exact ENNReal.inv_ne_zero.mpr
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))

/-- The explicit circuit does not surround the annulus centre. -/
lemma origin_not_mem_nondegenerateCircuitInterior :
    Pick.toReal (0 : Lattice) ∉ boundedComplementInterior
      (signedCircuitPolygon nondegenerateCircuit nondegenerateCircuit_length) := by
  change Pick.toReal (0 : Lattice) ∉ boundedComplementInterior
    (agreementCircuitPolygon nondegenerateCircuit_flatOdd)
  exact origin_not_mem_agreementCircuitInterior_of_window 32
    nondegenerateCircuit_flatOdd nondegenerateCircuit_mem_window

lemma nondegenerate_scale : 4 ≤ (4 : ℕ) ∧ 4 < 32 / 4 := by
  norm_num

/-- The origin-pinned flat representative on the same torus. -/
noncomputable def nondegeneratePositiveState : ZeroWindingState 32 :=
  ((FiniteComponentFlipDLR.flatOddSample 16, false),
    evenAgreements (FiniteComponentFlipDLR.flatOddSample 16).1)

lemma twoGaugeHeight_nondegeneratePositiveState :
    twoGaugeHeight nondegeneratePositiveState.1 = flatOddHeight := by
  change twoGaugeHeight (FiniteComponentFlipDLR.flatOddSample 16, false) = _
  rw [twoGaugeHeight_false]
  unfold FiniteComponentFlipDLR.flatOddSample
  rw [zeroWindingHeight_environmentOfHeight]
  rfl

lemma nondegeneratePositiveState_mem_support :
    nondegeneratePositiveState ∈ (zeroWindingPMF 32 1 le_rfl).support := by
  rw [PMF.mem_support_iff, zeroWindingPMF_one_apply]
  rw [if_pos (show nondegeneratePositiveState.2 =
    evenAgreements nondegeneratePositiveState.1.1.1 from rfl)]
  exact ENNReal.inv_ne_zero.mpr
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))

lemma nondegeneratePositiveState_boundaryHeight :
    Homogeneous.BoundaryHeight nondegenerateDomain
      (twoGaugeHeight nondegeneratePositiveState.1) := by
  refine ⟨?_, ?_⟩
  · change (4 : ℤ) ∣ twoGaugeHeight nondegeneratePositiveState.1 (0, 0)
    rw [twoGaugeHeight_nondegeneratePositiveState]
    norm_num [flatOddHeight_apply, EvenFace, Int.even_iff]
  · intro x hx
    simp only [twoGaugeHeight_nondegeneratePositiveState, flatOddHeight_apply,
      if_pos (nondegenerateDomain.boundary_even x hx)]
    norm_num [nondegenerateDomain, flatOddHeight_apply, EvenFace, Int.even_iff]

lemma boundary_nondegeneratePositiveState :
    Homogeneous.Boundary nondegenerateDomain nondegeneratePositiveState :=
  ⟨nondegeneratePositiveState_boundaryHeight,
    polarBoundaryEdges_of_zeroWindingPMF_one_ne_zero nondegenerateDomain
      nondegeneratePositiveState
      ((PMF.mem_support_iff _ _).mp nondegeneratePositiveState_mem_support)⟩

/-- The conditioning one-level homogeneous boundary has positive mass on the
explicit nondegenerate domain. -/
theorem zeroWindingPMF_nondegenerateBoundary_pos :
    0 < (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
      {a | Homogeneous.Boundary nondegenerateDomain a} := by
  have hatom : 0 < zeroWindingPMF 32 1 le_rfl nondegeneratePositiveState :=
    lt_of_le_of_ne bot_le (Ne.symm
      ((PMF.mem_support_iff _ _).mp nondegeneratePositiveState_mem_support))
  have hsingle : zeroWindingPMF 32 1 le_rfl nondegeneratePositiveState ≤
      (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
        {a | Homogeneous.Boundary nondegenerateDomain a} := by
    calc
      zeroWindingPMF 32 1 le_rfl nondegeneratePositiveState =
          (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
            {nondegeneratePositiveState} :=
        (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ ≤ _ := measure_mono
        (Set.singleton_subset_iff.mpr boundary_nondegeneratePositiveState)
  exact hatom.trans_le hsingle

lemma nondegenerateNegativeState_mem_supportOnlyEvent :
    nondegenerateNegativeState ∈
      interiorNegativeAnnularCircuitEvent nondegenerateDomain 0 4 8 :=
  ⟨nondegenerateCircuit, nondegenerateNegativeState_circuit,
    nondegenerateCircuit_annulus, nondegenerateCircuit_inside⟩

/-- The old support-only event itself has positive mass on the same explicit
nondegenerate domain. -/
theorem zeroWindingPMF_nondegenerateSupportOnlyEvent_pos :
    0 < (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
      (interiorNegativeAnnularCircuitEvent nondegenerateDomain 0 4 8) := by
  have hatom : 0 < zeroWindingPMF 32 1 le_rfl nondegenerateNegativeState :=
    lt_of_le_of_ne bot_le (Ne.symm
      ((PMF.mem_support_iff _ _).mp nondegenerateNegativeState_mem_support))
  have hsingle : zeroWindingPMF 32 1 le_rfl nondegenerateNegativeState ≤
      (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
        (interiorNegativeAnnularCircuitEvent nondegenerateDomain 0 4 8) := by
    calc
      zeroWindingPMF 32 1 le_rfl nondegenerateNegativeState =
          (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
            {nondegenerateNegativeState} :=
        (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ ≤ _ := measure_mono
        (Set.singleton_subset_iff.mpr nondegenerateNegativeState_mem_supportOnlyEvent)
  exact hatom.trans_le hsingle

lemma nondegenerateCircuit_coord_bounds {w : Lattice}
    (hw : w ∈ nondegenerateCircuit) :
    6 ≤ w.1 ∧ w.1 ≤ 8 ∧ 5 ≤ w.2 ∧ w.2 ≤ 7 := by
  norm_num [nondegenerateCircuit, unitSelectedLoop] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Any vertex of a signed circuit in the explicit domain and annulus lies
in the fundamental plane window.  The annulus bounds rule out every nonzero
period translate; the even-spin condition rules out the odd-interior branch. -/
lemma nondegenerateCircuit_mem_fundamentalWindow_of_annulus_and_inside
    {z : Lattice} (hzA : z ∈ centeredFaceBox 0 8)
    (hzI : nondegenerateDomain.Inside z) (he : EvenFace z) :
    1 ≤ z.1 ∧ z.1 ≤ (32 : ℤ) - 2 ∧ 1 ≤ z.2 ∧ z.2 ≤ (32 : ℤ) - 2 := by
  have hb := (mem_centeredFaceBox).mp hzA
  norm_num at hb
  let w := vertexRep 32 (vertexMod 32 z)
  have hvm : vertexMod 32 z = vertexMod 32 w := (vertexMod_vertexRep 32 _).symm
  have hew : EvenFace w :=
    (OddSpinCompletion.evenFace_iff_of_vertexMod_eq (by decide) hvm).mp he
  have hi : OddFace w ∨ w ∈ nondegenerateCircuit := by
    exact hzI
  have hw : w ∈ nondegenerateCircuit := hi.resolve_left (not_evenFace_of_oddFace · hew)
  have hwb := nondegenerateCircuit_coord_bounds hw
  have hx : z.1 = w.1 + z.1 / 32 * 32 := by
    have h := congrArg Prod.fst (eq_vertexRep_vertexMod_add_periods 32 z)
    simpa [w, Prod.smul_fst, smul_eq_mul] using h
  have hy : z.2 = w.2 + z.2 / 32 * 32 := by
    have h := congrArg Prod.snd (eq_vertexRep_vertexMod_add_periods 32 z)
    simpa [w, Prod.smul_snd, smul_eq_mul] using h
  omega

/-- The actual positive-atom negative state belongs to the old event but to
none of its centre-surrounding refinement.  This is an event-level separation,
not merely a defect of the displayed unit-circuit witness. -/
theorem nondegenerateNegativeState_not_mem_surroundingEvent :
    nondegenerateNegativeState ∉
      surroundingNegativeAnnularCircuitEvent nondegenerateDomain 0 4 8 := by
  rintro ⟨η, _hη, C, hann, hinside, hroot⟩
  apply origin_not_mem_agreementCircuitInterior_of_window 32 C ?_ hroot
  intro w hw
  exact nondegenerateCircuit_mem_fundamentalWindow_of_annulus_and_inside
    (List.forall_iff_forall_mem.mp hann w hw).1 (hinside w hw)
    (evenFace_mem_signedAgreementPath C.path hw)

/-- Consequently the old existential support-only event is actually unequal
to its centre-surrounding refinement on the explicit nondegenerate domain. -/
theorem nondegenerateSupportOnlyEvent_ne_surroundingEvent :
    interiorNegativeAnnularCircuitEvent nondegenerateDomain 0 4 8 ≠
      surroundingNegativeAnnularCircuitEvent nondegenerateDomain 0 4 8 := by
  intro heq
  have hmem := nondegenerateNegativeState_mem_supportOnlyEvent
  rw [heq] at hmem
  exact nondegenerateNegativeState_not_mem_surroundingEvent hmem

/-- Nondegenerate scale alone does not turn a support-only annular witness
into a centre-surrounding witness.  This is an actual supported state on the
both-zero carrier, with `4 ≤ 4 < 32 / 4`; its negative circuit lies in the
required annulus but its bounded Jordan side does not contain the centre. -/
theorem nondegenerateNegativeState_nonSurrounding_witness :
    nondegenerateNegativeState ∈ (zeroWindingPMF 32 1 le_rfl).support ∧
      nondegenerateNegativeState ∈
        interiorNegativeAnnularCircuitEvent nondegenerateDomain 0 4 8 ∧
      Pick.toReal (0 : Lattice) ∉ boundedComplementInterior
        (signedCircuitPolygon nondegenerateCircuit nondegenerateCircuit_length) := by
  exact ⟨nondegenerateNegativeState_mem_support,
    ⟨nondegenerateCircuit, nondegenerateNegativeState_circuit,
      nondegenerateCircuit_annulus, nondegenerateCircuit_inside⟩,
    origin_not_mem_nondegenerateCircuitInterior⟩

end SquareIce.TorusLimit.DKKLMAuxiliary.SurroundingCircuitBridge
