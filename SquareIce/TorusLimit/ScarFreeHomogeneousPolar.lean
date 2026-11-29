import SquareIce.TorusLimit.PartialCircuitExploredObstruction
import SquareIce.TorusLimit.HomogeneousCircuitMarkov
import SquareIce.TorusLimit.AdaptiveStartSideBlocking

/-!
# One-sided homogeneous polar windows from positive signed circuits

The two labels of a `PolarDomain` are geometric bookkeeping.  They need not be
signed paths when the boundary condition used on it is the one-level
`Homogeneous.BoundaryHeight`.  Separating these two roles handles the
scar-free branch of the partial-circuit construction: the complete circuit is
positive, while two disjoint nonempty geometric label sets merely name the
distinguished faces and the marked boundary.

The construction below uses exactly the same strict circuit interior,
fundamental-window and crossing-square geometry as `PolarGeometry`.  It does
not assert association, a positive circuit estimate, or an adaptive decrement.
-/

open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMPolarExplored

open InfiniteVolume DKKLMAuxiliary OrderedRectangleCrossings AdaptiveStartSideBlocking

/-- A polar window whose two geometric labels need not themselves be signed
paths.  The proof is the geometry-only part of
`polarDomainOfSignedCircuitWindow`; positivity or two-signed-arc boundary
height is supplied separately. -/
def geometricPolarDomainOfCircuitWindow (L : ℕ) [NeZero L] (hL : Even L)
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) (plus minus : List Lattice)
    (hplus : plus ⊆ γ) (hminus : minus ⊆ γ)
    (hcover : ∀ z ∈ γ, z ∈ plus ∨ z ∈ minus)
    (p m : Lattice) (hpP : p ∈ plus) (hmM : m ∈ minus)
    (hmNotPlus : m ∉ plus)
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧
      1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2) :
    PolarDomain L := by
  classical
  have hrep (z : Lattice) (hz : z ∈ γ) : vertexRep L (vertexMod L z) = z :=
    vertexRep_vertexMod_of_mem_window L hz hγ
  have hmark {x : Lattice}
      (hs : signedCircuitBoundarySign L plus minus (vertexMod L x) ≠ none) :
      vertexRep L (vertexMod L x) ∈ γ :=
    mem_circuit_of_signedCircuitBoundarySign_ne_none hplus hminus hs
  exact
    { interior := {u | Pick.toReal (vertexRep L u) ∈
          boundedComplementInterior (agreementCircuitPolygon C)}
      boundarySign := signedCircuitBoundarySign L plus minus
      plusFace := p
      minusFace := m
      plus_sign := by
        simp [signedCircuitBoundarySign, hrep p (hplus hpP), hpP]
      minus_sign := by
        simp [signedCircuitBoundarySign, hrep m (hminus hmM), hmM, hmNotPlus]
      origin_outside := by
        have hr : vertexRep L (vertexMod L (0 : Lattice)) = 0 := by
          simp [vertexRep, vertexMod]
        change Pick.toReal (vertexRep L (vertexMod L (0 : Lattice))) ∉
          boundedComplementInterior (agreementCircuitPolygon C)
        rw [hr]
        exact origin_not_mem_agreementCircuitInterior_of_window L C hγ
      boundary_outside := by
        intro x hs hi
        have hz := hmark hs
        exact ((mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon C)
          (agreementCircuitPolygon_isSimple C) _).mp hi).1
          (toReal_mem_agreementCircuitPolygon_boundary_of_mem C hz)
      boundary_even := by
        intro x hs
        have hz := hmark hs
        have hr := evenFace_mem_signedAgreementPath C.path hz
        have hvm : vertexMod L x = vertexMod L (vertexRep L (vertexMod L x)) :=
          (vertexMod_vertexRep L _).symm
        exact (OddSpinCompletion.evenFace_iff_of_vertexMod_eq hL hvm).mpr hr
      adjacent_boundary := by
        intro x y hxy hx hy
        have hrepAdj := adjacent_vertexRep_vertexMod_of_inside L C hxy hx hγ
        have hyγ := mem_circuit_of_adjacent_inside_outside C hrepAdj hx hy
        by_cases hp' : vertexRep L (vertexMod L y) ∈ plus
        · simp [signedCircuitBoundarySign, hp']
        · have hm' : vertexRep L (vertexMod L y) ∈ minus :=
            (hcover _ hyγ).resolve_left hp'
          simp [signedCircuitBoundarySign, hp', hm'] }

/-- Every circuit vertex is a geometric boundary vertex, hence is outside the
strict interior of its own explored window. -/
theorem not_inside_geometricPolarDomainOfCircuitWindow_of_mem
    {L : ℕ} [NeZero L] {hL : Even L}
    {h : Lattice → ℤ} {κ : ℤ} {γ plus minus : List Lattice}
    (C : SignedAgreementCircuit h κ γ)
    (hplus : plus ⊆ γ) (hminus : minus ⊆ γ)
    (hcover : ∀ z ∈ γ, z ∈ plus ∨ z ∈ minus)
    {p m : Lattice} (hpP : p ∈ plus) (hmM : m ∈ minus)
    {hmNotPlus : m ∉ plus}
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧
      1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2)
    {z : Lattice} (hz : z ∈ γ) :
    ¬ (geometricPolarDomainOfCircuitWindow L hL C plus minus hplus hminus hcover
      p m hpP hmM hmNotPlus hγ).Inside z := by
  classical
  apply (geometricPolarDomainOfCircuitWindow L hL C plus minus hplus hminus hcover
    p m hpP hmM hmNotPlus hγ).boundary_outside z
  change signedCircuitBoundarySign L plus minus (vertexMod L z) ≠ none
  have hr : vertexRep L (vertexMod L z) = z :=
    vertexRep_vertexMod_of_mem_window L hz hγ
  rcases hcover z hz with hp | hm
  · simp [signedCircuitBoundarySign, hr, hp]
  · by_cases hp : z ∈ plus
    · simp [signedCircuitBoundarySign, hr, hp]
    · simp [signedCircuitBoundarySign, hr, hp, hm]

/-- The complete revealed-circuit event is exterior measurable for its own
explored window.  This is the measurability used for the adverse explored
event, not an assertion that the next circuit is independent of it. -/
theorem isPolarExteriorEvent_fixedSignedAgreementCircuit_geometricWindow
    {L : ℕ} [NeZero L] {hL : Even L}
    {h : Lattice → ℤ} {κ : ℤ} {γ plus minus : List Lattice}
    (C : SignedAgreementCircuit h κ γ)
    (hplus : plus ⊆ γ) (hminus : minus ⊆ γ)
    (hcover : ∀ z ∈ γ, z ∈ plus ∨ z ∈ minus)
    {p m : Lattice} (hpP : p ∈ plus) (hmM : m ∈ minus)
    {hmNotPlus : m ∉ plus}
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧
      1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2) :
    IsPolarExteriorEvent
      (geometricPolarDomainOfCircuitWindow L hL C plus minus hplus hminus hcover
        p m hpP hmM hmNotPlus hγ)
      (fixedSignedAgreementCircuitEvent κ γ) := by
  apply isPolarExteriorEvent_fixedSignedAgreementCircuit
  intro z hz
  exact not_inside_geometricPolarDomainOfCircuitWindow_of_mem C hplus hminus hcover
    hpP hmM hγ hz

/-- A wholly positive circuit gives the one-level homogeneous boundary height.
No negative signed subarc is required: the geometric `minus` label is only the
polar domain's second distinguished label. -/
theorem boundaryHeight_geometricPolarDomainOfPositiveCircuitWindow
    (L : ℕ) [NeZero L] (hL : Even L)
    (a : ZeroWindingEnvironment L × Bool) {γ plus minus : List Lattice}
    (C : SignedAgreementCircuit (twoGaugeHeight a) 1 γ)
    (hplus : plus ⊆ γ) (hminus : minus ⊆ γ)
    (hcover : ∀ z ∈ γ, z ∈ plus ∨ z ∈ minus)
    {p m : Lattice} (hpP : p ∈ plus) (hmM : m ∈ minus)
    {hmNotPlus : m ∉ plus}
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧
      1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2) :
    Homogeneous.BoundaryHeight
      (geometricPolarDomainOfCircuitWindow L hL C plus minus hplus hminus hcover
        p m hpP hmM hmNotPlus hγ) (twoGaugeHeight a) := by
  apply Homogeneous.boundaryHeight_of_positiveSignedPath _ a C.path (hplus hpP)
  intro x hx
  exact ⟨vertexRep L (vertexMod L x),
    mem_circuit_of_signedCircuitBoundarySign_ne_none hplus hminus hx,
    (vertexMod_vertexRep L _).symm⟩

/-- With genuinely signed arcs the new geometry-only constructor is literally
the existing two-arc constructor.  The old `h0` premise is redundant in the
one-face-margin window and is proved by `origin_not_mem_agreementCircuitInterior_of_window`. -/
theorem geometricPolarDomainOfCircuitWindow_eq_signedCircuitWindow
    (L : ℕ) [NeZero L] (hL : Even L)
    {h : Lattice → ℤ} {κ : ℤ} {γ plus minus : List Lattice}
    (C : SignedAgreementCircuit h κ γ)
    (hp : SignedAgreementPath h 1 plus) (hm : SignedAgreementPath h (-1) minus)
    (hplus : plus ⊆ γ) (hminus : minus ⊆ γ)
    (hcover : ∀ z ∈ γ, z ∈ plus ∨ z ∈ minus)
    {p m : Lattice} (hpP : p ∈ plus) (hmM : m ∈ minus)
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧
      1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2)
    (h0 : Pick.toReal (0 : Lattice) ∉
      boundedComplementInterior (agreementCircuitPolygon C)) :
    geometricPolarDomainOfCircuitWindow L hL C plus minus hplus hminus hcover
        p m hpP hmM
        (List.disjoint_left.mp (disjoint_signedAgreementPath_one_neg_one hp hm) · hmM) hγ =
      polarDomainOfSignedCircuitWindow L hL C plus minus hp hm hplus hminus hcover
        p m hpP hmM hγ h0 := by
  rfl

/-- Every square crossing the geometry-only explored window has its even
 diagonal equal to an unoriented diagonal of the original circuit. -/
theorem circuitDiagonal_evenDiagonal_of_geometricWindowCrossingSquare
    (L : ℕ) [NeZero L] (hL : Even L)
    {h : Lattice → ℤ} {κ : ℤ} {γ plus minus : List Lattice}
    (C : SignedAgreementCircuit h κ γ)
    (hplus : plus ⊆ γ) (hminus : minus ⊆ γ)
    (hcover : ∀ z ∈ γ, z ∈ plus ∨ z ∈ minus)
    {p m : Lattice} (hpP : p ∈ plus) (hmM : m ∈ minus)
    {hmNotPlus : m ∉ plus}
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧
      1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2)
    (z : Vertex L)
    (hz : (geometricPolarDomainOfCircuitWindow L hL C plus minus hplus hminus hcover
      p m hpP hmM hmNotPlus hγ).CrossingSquare z) :
    CircuitDiagonal h γ (evenDiagonal (vertexRep L z)).1
      (evenDiagonal (vertexRep L z)).2 := by
  classical
  let o1 := (oddDiagonal (vertexRep L z)).1
  let o2 := (oddDiagonal (vertexRep L z)).2
  have hc : CrossesCircuit h γ o1 o2 := by
    by_cases h1 : Pick.toReal (vertexRep L (vertexMod L o1)) ∈
        boundedComplementInterior (agreementCircuitPolygon C)
    · have hr := vertexRep_vertexMod_pair_of_diagonal_inside L C
        (diagonal_specification (vertexRep L z)).2.1.1 h1 hγ
        (oddDiagonal_coordinate_bounds L z).1
      have hr1 : vertexRep L (vertexMod L o1) = o1 := hr.1
      have hr2 : vertexRep L (vertexMod L o2) = o2 := hr.2
      have hi1 : Pick.toReal o1 ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
        simpa only [hr1] using h1
      have hn2' := hz.mp h1
      change Pick.toReal (vertexRep L (vertexMod L o2)) ∉
        boundedComplementInterior (agreementCircuitPolygon C) at hn2'
      have hn2 : Pick.toReal o2 ∉ boundedComplementInterior (agreementCircuitPolygon C) := by
        simpa only [hr2] using hn2'
      exact crossesCircuit_of_inside_outside C (diagonal_specification _).2.1.1
        (diagonal_specification _).2.1.2 hi1 hn2
    · have h2 : Pick.toReal (vertexRep L (vertexMod L o2)) ∈
          boundedComplementInterior (agreementCircuitPolygon C) := by
        by_contra hn
        exact h1 (hz.mpr hn)
      have hr := vertexRep_vertexMod_pair_of_diagonal_inside L C
        (diagonalAdjacent_symm (diagonal_specification (vertexRep L z)).2.1.1) h2 hγ
        (oddDiagonal_coordinate_bounds L z).2
      have hr1 : vertexRep L (vertexMod L o2) = o2 := hr.1
      have hr2 : vertexRep L (vertexMod L o1) = o1 := hr.2
      have hi2 : Pick.toReal o2 ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
        simpa only [hr1] using h2
      have hn1 : Pick.toReal o1 ∉ boundedComplementInterior (agreementCircuitPolygon C) := by
        simpa only [hr2] using h1
      have hc' := crossesCircuit_of_inside_outside C
        (diagonalAdjacent_symm (diagonal_specification _).2.1.1)
        (oddFace_of_diagonal (diagonal_specification _).2.1.1
          (diagonal_specification _).2.1.2) hi2 hn1
      exact crossesCircuit_symm hc'
  obtain ⟨u, v, ⟨hagree, hpair⟩, hmid⟩ := hc
  have hmid' : u + v = (evenDiagonal (vertexRep L z)).1 +
      (evenDiagonal (vertexRep L z)).2 := hmid.trans (diagonal_specification _).2.2.symm
  have hpairs := eq_or_swap_of_diagonal_midpoint hagree.1
    (diagonal_specification _).1.1 hagree.2.1 (diagonal_specification _).1.2 hmid'
  rcases hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hagree, hpair⟩
  · refine ⟨agreementDiagonal_symm hagree, ?_⟩
    exact hpair.elim Or.inr Or.inl

/-- The exact crossing-square open-edge rule on the geometry-only window. -/
theorem polarBoundaryEdges_of_geometricWindowCircuitOpens
    (L : ℕ) [NeZero L] (hL : Even L) (a : ZeroWindingState L)
    {κ : ℤ} {γ plus minus : List Lattice}
    (C : SignedAgreementCircuit (twoGaugeHeight a.1) κ γ)
    (hplus : plus ⊆ γ) (hminus : minus ⊆ γ)
    (hcover : ∀ z ∈ γ, z ∈ plus ∨ z ∈ minus)
    {p m : Lattice} (hpP : p ∈ plus) (hmM : m ∈ minus)
    {hmNotPlus : m ∉ plus}
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧
      1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2)
    (hopenPlus : ∀ z : Vertex L,
      CircuitDiagonal (twoGaugeHeight a.1) γ (evenDiagonal (vertexRep L z)).1
        (evenDiagonal (vertexRep L z)).2 →
      (evenDiagonal (vertexRep L z)).1 ∈ plus → z ∈ a.2)
    (hopenMinus : ∀ z : Vertex L,
      CircuitDiagonal (twoGaugeHeight a.1) γ (evenDiagonal (vertexRep L z)).1
        (evenDiagonal (vertexRep L z)).2 →
      (evenDiagonal (vertexRep L z)).1 ∈ minus → z ∈ a.2)
    (hsupport : a.2 ⊆ evenAgreements a.1.1.1) :
    PolarBoundaryEdges
      (geometricPolarDomainOfCircuitWindow L hL C plus minus hplus hminus hcover
        p m hpP hmM hmNotPlus hγ) a := by
  intro z hz
  have hd := circuitDiagonal_evenDiagonal_of_geometricWindowCrossingSquare L hL C
    hplus hminus hcover hpP hmM hγ z hz
  have hopen : z ∈ a.2 := by
    have hmem : (evenDiagonal (vertexRep L z)).1 ∈ γ := by
      rcases hd.2 with hp' | hp'
      · exact (mem_of_consecutivePair hp').1
      · exact (mem_of_consecutivePair hp').2
    exact (hcover _ hmem).elim (hopenPlus z hd) (hopenMinus z hd)
  exact ⟨fun h => hsupport h, fun _ => hopen⟩

/-- Geometric positive labels for the supported scar-free unit circuit.  This
is deliberately not represented as a signed path certificate. -/
def scarFreePlusLabels : List Lattice := [(3, 1)]

/-- The other geometric boundary labels.  Their heights are still positive;
`false` is only the polar domain's second bookkeeping label. -/
def scarFreeMinusLabels : List Lattice := [(4, 2), (3, 3), (2, 2)]

lemma scarFreePlusLabels_subset : scarFreePlusLabels ⊆ scarFreeWindowCircuit := by
  intro z hz
  norm_num [scarFreePlusLabels] at hz
  subst z
  norm_num [scarFreeWindowCircuit, unitSelectedLoop]

lemma scarFreeMinusLabels_subset : scarFreeMinusLabels ⊆ scarFreeWindowCircuit := by
  intro z hz
  norm_num [scarFreeMinusLabels] at hz
  rcases hz with rfl | rfl | rfl <;>
    norm_num [scarFreeWindowCircuit, unitSelectedLoop]

lemma scarFreeLabels_cover : ∀ z ∈ scarFreeWindowCircuit,
    z ∈ scarFreePlusLabels ∨ z ∈ scarFreeMinusLabels := by
  intro z hz
  norm_num [scarFreeWindowCircuit, unitSelectedLoop] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [scarFreePlusLabels, scarFreeMinusLabels]

lemma scarFreePlusLabel_mem : (3, 1) ∈ scarFreePlusLabels := by
  simp [scarFreePlusLabels]

lemma scarFreeMinusLabel_mem : (4, 2) ∈ scarFreeMinusLabels := by
  simp [scarFreeMinusLabels]

lemma scarFreeMinusLabel_not_plus : (4, 2) ∉ scarFreePlusLabels := by
  norm_num [scarFreePlusLabels]

/-- An actual scar-free explored window on the positive-mass period-eight
representative.  Its negative-signed-arc premise is genuinely absent. -/
noncomputable def scarFreeHomogeneousDomain : PolarDomain 8 :=
  geometricPolarDomainOfCircuitWindow 8 (by decide)
    signedAgreementCircuit_scarFreeAuxState scarFreePlusLabels scarFreeMinusLabels
    scarFreePlusLabels_subset scarFreeMinusLabels_subset scarFreeLabels_cover
    (3, 1) (4, 2) scarFreePlusLabel_mem scarFreeMinusLabel_mem
    scarFreeMinusLabel_not_plus (scarFreeWindowCircuit_mem_window 8 rfl)

/-- The complete positive circuit supplies the actual one-level boundary
height on the supported representative. -/
theorem boundaryHeight_scarFreeHomogeneousDomain :
    Homogeneous.BoundaryHeight scarFreeHomogeneousDomain
      (twoGaugeHeight scarFreeAuxState.1) := by
  exact boundaryHeight_geometricPolarDomainOfPositiveCircuitWindow 8 (by decide)
    scarFreeAuxState.1 signedAgreementCircuit_scarFreeAuxState
    scarFreePlusLabels_subset scarFreeMinusLabels_subset scarFreeLabels_cover
    scarFreePlusLabel_mem scarFreeMinusLabel_mem (scarFreeWindowCircuit_mem_window 8 rfl)

/-- The revealed positive circuit is exterior measurable on its actual
scar-free explored window. -/
theorem isPolarExteriorEvent_scarFreeHomogeneousCircuit :
    IsPolarExteriorEvent scarFreeHomogeneousDomain
      (fixedSignedAgreementCircuitEvent 1 scarFreeWindowCircuit) := by
  exact isPolarExteriorEvent_fixedSignedAgreementCircuit_geometricWindow
    signedAgreementCircuit_scarFreeAuxState scarFreePlusLabels_subset
    scarFreeMinusLabels_subset scarFreeLabels_cover scarFreePlusLabel_mem
    scarFreeMinusLabel_mem (scarFreeWindowCircuit_mem_window 8 rfl)

lemma scarFreeAuxState_pmf_one_ne_zero :
    zeroWindingPMF 8 1 le_rfl scarFreeAuxState ≠ 0 :=
  scarFreeAuxState_mem_support

/-- The supported representative satisfies both parts of the actual
homogeneous boundary event.  Square-ice support supplies the canonical
crossing-square edges, rather than an extra open-edge premise. -/
theorem boundary_scarFreeHomogeneousDomain_auxState :
    Homogeneous.Boundary scarFreeHomogeneousDomain scarFreeAuxState :=
  ⟨boundaryHeight_scarFreeHomogeneousDomain,
    polarBoundaryEdges_of_zeroWindingPMF_one_ne_zero scarFreeHomogeneousDomain
      scarFreeAuxState scarFreeAuxState_pmf_one_ne_zero⟩

/-- The actual scar-free homogeneous boundary event has strictly positive
mass.  This is a denominator/nonvacuity result, not a volume-uniform circuit
lower bound. -/
theorem zeroWindingPMF_scarFreeHomogeneousBoundary_pos :
    0 < (zeroWindingPMF 8 1 le_rfl).toOuterMeasure
      {a | Homogeneous.Boundary scarFreeHomogeneousDomain a} := by
  have hatom : 0 < zeroWindingPMF 8 1 le_rfl scarFreeAuxState :=
    lt_of_le_of_ne bot_le (Ne.symm scarFreeAuxState_pmf_one_ne_zero)
  have hsingle : zeroWindingPMF 8 1 le_rfl scarFreeAuxState ≤
      (zeroWindingPMF 8 1 le_rfl).toOuterMeasure
        {a | Homogeneous.Boundary scarFreeHomogeneousDomain a} := by
    calc
      zeroWindingPMF 8 1 le_rfl scarFreeAuxState =
          (zeroWindingPMF 8 1 le_rfl).toOuterMeasure {scarFreeAuxState} :=
        (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ ≤ _ := measure_mono
        (Set.singleton_subset_iff.mpr boundary_scarFreeHomogeneousDomain_auxState)
  exact hatom.trans_le hsingle

/-- The higher of two geometric paths at the actual first highest-start
index of the flat-odd height. -/
def flatOddTopPath : List Lattice := [(1, 23), (2, 24)]

/-- A second path with exactly the same canonical start index, but with a
lower endpoint. -/
def flatOddTopLowPath : List Lattice := [(1, 23), (2, 22)]

theorem flatOddTopPath_signed :
    SignedAgreementPath flatOddHeight 1 flatOddTopPath := by
  norm_num [flatOddTopPath, SignedAgreementPath, AgreementDiagonal,
    flatOddHeight_apply, evenSpin, signPow, DiagonalAdjacent, EvenFace]

theorem flatOddTopLowPath_signed :
    SignedAgreementPath flatOddHeight 1 flatOddTopLowPath := by
  norm_num [flatOddTopLowPath, SignedAgreementPath, AgreementDiagonal,
    flatOddHeight_apply, evenSpin, signPow, DiagonalAdjacent, EvenFace]

theorem flatOddTopPath_crossesFromOnPath :
    CrossesFromOnPath flatOddHeight 0 1 0 1 (1, 23) flatOddTopPath := by
  refine ⟨(2, 24), by norm_num [flatOddTopPath],
    by norm_num [flatOddTopPath], ?_, ?_, ?_, flatOddTopPath_signed⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [flatOddTopPath] at hv
    rcases hv with rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress,
        crossingOrder, crossingStart]

theorem flatOddTopLowPath_crossesFromOnPath :
    CrossesFromOnPath flatOddHeight 0 1 0 1 (1, 23) flatOddTopLowPath := by
  refine ⟨(2, 22), by norm_num [flatOddTopLowPath],
    by norm_num [flatOddTopLowPath], ?_, ?_, ?_, flatOddTopLowPath_signed⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [flatOddTopLowPath] at hv
    rcases hv with rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress,
        crossingOrder, crossingStart]

theorem flatOddTopPath_hasPathCrossingAtStartIndex :
    HasPathCrossingAtStartIndex flatOddHeight 0 1 0 1 1 flatOddTopPath := by
  exact ⟨(1, 23), flatOddTopPath_crossesFromOnPath, by norm_num [crossingOrder]⟩

theorem flatOddTopLowPath_hasPathCrossingAtStartIndex :
    HasPathCrossingAtStartIndex flatOddHeight 0 1 0 1 1 flatOddTopLowPath := by
  exact ⟨(1, 23), flatOddTopLowPath_crossesFromOnPath, by norm_num [crossingOrder]⟩

/-- Forget the selected path but retain its start-index eligibility. -/
theorem hasCrossingAtStartIndex_of_hasPathCrossingAtStartIndex
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {i : ℕ} {path : List Lattice}
    (hp : HasPathCrossingAtStartIndex h x n d sign i path) :
    HasCrossingAtStartIndex h x n d sign i := by
  obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hi⟩ := hp
  exact ⟨z, ⟨path, w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hi⟩

/-- The flat height has no negative crossing at any start index. -/
theorem flatOdd_not_hasNegativeCrossingAtStartIndex (j : ℕ) :
    ¬ HasCrossingAtStartIndex flatOddHeight 0 1 0 (-1) j := by
  rintro ⟨z, ⟨path, w, hhead, hlast, hstart, hend, hsupp, hp⟩, hi⟩
  exact flatOdd_not_negative_signedAgreementPath
    (List.ne_nil_of_mem (List.mem_of_head? hhead)) hp

/-- Start index zero is impossible on the flat height: its prescribed start
vertex is not an even selected face. -/
theorem flatOdd_not_hasPositiveCrossingAtStartIndex_zero :
    ¬ HasCrossingAtStartIndex flatOddHeight 0 1 0 1 0 := by
  rintro ⟨z, hcross, hi⟩
  have hz : z = rectangleStartVertex 0 1 0 0 :=
    eq_rectangleStartVertex_of_crossesFrom hcross hi
  obtain ⟨path, w, hhead, hlast, hstart, hend, hsupp, hp⟩ := hcross
  have he : EvenFace z := evenFace_mem_signedAgreementPath hp (List.mem_of_head? hhead)
  rw [hz] at he
  norm_num [rectangleStartVertex, EvenFace, Int.even_iff] at he

lemma flatOdd_highestStartPrefix_singleton :
    HighestStartPrefixFrom flatOddHeight 0 1 0 1 0 [1] := by
  simp only [HighestStartPrefixFrom]
  refine ⟨by omega, by norm_num [orderedStartBound],
    hasCrossingAtStartIndex_of_hasPathCrossingAtStartIndex
      flatOddTopPath_hasPathCrossingAtStartIndex, ?_, trivial⟩
  intro k hk0 hk1
  have hk : k = 0 := by omega
  subst k
  exact flatOdd_not_hasPositiveCrossingAtStartIndex_zero

lemma flatOdd_noStartAfterPrefix_singleton :
    NoStartAfterPrefix flatOddHeight 0 1 0 1 0 [1] := by
  simp only [NoStartAfterPrefix]
  intro j hj hjb
  exact flatOdd_not_hasNegativeCrossingAtStartIndex j

/-- The actual canonical flat-height history is exactly `[1]`, so the two
path alternatives below concern its one and only start-index entry. -/
theorem flatOdd_highestStartObservation :
    highestStartObservation flatOddHeight 0 1 0 1 = [1] := by
  exact isHighestStartExploration_unique
    (highestStartObservation_spec flatOddHeight 0 1 0 1).2
    ⟨flatOdd_highestStartPrefix_singleton, flatOdd_noStartAfterPrefix_singleton⟩

/-- The canonical highest-start index still does not select a canonical
geometric path.  Hence a below-path explored domain cannot be obtained merely
by unfolding `highestStartObservation`; the geometric highest-path rule is a
separate necessary mathematical input. -/
theorem flatOdd_canonical_start_index_has_two_geometric_paths :
    ∃ p q : List Lattice, p ≠ q ∧
      HasPathCrossingAtStartIndex flatOddHeight 0 1 0 1 1 p ∧
      HasPathCrossingAtStartIndex flatOddHeight 0 1 0 1 1 q := by
  refine ⟨flatOddTopPath, flatOddTopLowPath, ?_,
    flatOddTopPath_hasPathCrossingAtStartIndex,
    flatOddTopLowPath_hasPathCrossingAtStartIndex⟩
  norm_num [flatOddTopPath, flatOddTopLowPath]

end SquareIce.TorusLimit.DKKLMPolarExplored
