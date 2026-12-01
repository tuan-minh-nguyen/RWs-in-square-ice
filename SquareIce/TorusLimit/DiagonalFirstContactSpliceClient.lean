import SquareIce.TorusLimit.DiagonalFirstContactSplice

set_option warningAsError true

/-!
# A non-vacuous first-contact splice on actual signed paths

Two positive signed paths cross a width-six rectangle, diverge immediately
above and below their common start, and meet at `(2,0)`.  The first later
contact is therefore not the shared start.  The generic list data and the
actual fixed-start crossing theorem are both instantiated below.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.FirstContactTest

open Components InfiniteVolume OrderedRectangleCrossings

/-- The upper braided branch, with two later contacts with the lower branch. -/
def upperBraid : List Lattice :=
  [(0, 0), (1, 1), (2, 0), (3, 1), (4, 0), (5, 1), (6, 0)]

/-- The lower braided branch. -/
def lowerBraid : List Lattice :=
  [(0, 0), (1, -1), (2, 0), (3, -1), (4, 0), (5, -1), (6, 0)]

/-- Positive even vertices of the two-branch finite-spin height. -/
def braidVertices : Finset Lattice :=
  {(0, 0), (1, 1), (1, -1), (2, 0), (3, 1),
    (3, -1), (4, 0), (5, 1), (5, -1), (6, 0)}

/-- A normalized one-Lipschitz height whose positive even sign set is exactly
`braidVertices` (apart from the separate fixed-zero convention). -/
noncomputable def braidHeight : Lattice → ℤ := finiteEvenSpinHeight braidVertices

lemma braidHeight_zero : braidHeight 0 = 0 := by
  apply finiteEvenSpinHeight_zero_of_mem
  exact Finset.mem_insert_self 0 _

lemma braidHeight_oneLipschitz : OneLipschitz braidHeight :=
  finiteEvenSpinHeight_oneLipschitz braidVertices

/-- The actual full-plane square-ice environment carrying both braids. -/
noncomputable def braidState : Environment :=
  arrowOfHeight braidHeight braidHeight_oneLipschitz

lemma normalizedHeight_braidState : normalizedHeight braidState = braidHeight := by
  exact (normalizedHeight_unique braidHeight_zero
    (arrowOfHeight_rep braidHeight braidHeight_oneLipschitz)).symm

lemma evenFace_of_mem_braidVertices {z : Lattice} (hz : z ∈ braidVertices) :
    EvenFace z := by
  norm_num [braidVertices] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [EvenFace, Int.even_iff]

lemma signedAgreementPath_braidHeight_of_chain {path : List Lattice}
    (hvertices : ∀ z ∈ path, z ∈ braidVertices)
    (hchain : path.IsChain DiagonalAdjacent) :
    SignedAgreementPath braidHeight 1 path := by
  constructor
  · apply List.forall_iff_forall_mem.mpr
    intro z hz
    exact ⟨evenFace_of_mem_braidVertices (hvertices z hz),
      (evenSpin_eq_one_finiteEvenSpinHeight_iff
        (evenFace_of_mem_braidVertices (hvertices z hz))).mpr (hvertices z hz)⟩
  · apply hchain.imp_of_mem_imp
    intro u v hu hv huv
    refine ⟨huv, evenFace_of_mem_braidVertices (hvertices u hu), ?_⟩
    have hu1 : evenSpin braidHeight u = 1 :=
      (evenSpin_eq_one_finiteEvenSpinHeight_iff
        (evenFace_of_mem_braidVertices (hvertices u hu))).mpr (hvertices u hu)
    have hv1 : evenSpin braidHeight v = 1 :=
      (evenSpin_eq_one_finiteEvenSpinHeight_iff
        (evenFace_of_mem_braidVertices (hvertices v hv))).mpr (hvertices v hv)
    exact hu1.trans hv1.symm

/-- Uniform crossing constructor for the two explicit braids. -/
lemma crossesFromOnPath_braid_of_chain {path : List Lattice}
    (hhead : path.head? = some (0, 0))
    (hlast : path.getLast? = some (6, 0))
    (hvertices : ∀ z ∈ path, z ∈ braidVertices)
    (hchain : path.IsChain DiagonalAdjacent) :
    CrossesFromOnPath braidHeight (-6, 0) 6 0 1 (0, 0) path := by
  unfold CrossesFromOnPath
  refine ⟨(6, 0), hhead, hlast, ?_, ?_, ?_,
    signedAgreementPath_braidHeight_of_chain hvertices hchain⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro z hz
    have hz' := hvertices z hz
    norm_num [braidVertices] at hz'
    rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder,
        crossingStart]

lemma upperBraid_vertices : ∀ z ∈ upperBraid, z ∈ braidVertices := by
  intro z hz
  norm_num [upperBraid, braidVertices] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

lemma lowerBraid_vertices : ∀ z ∈ lowerBraid, z ∈ braidVertices := by
  intro z hz
  norm_num [lowerBraid, braidVertices] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

lemma upperBraid_chain : upperBraid.IsChain DiagonalAdjacent := by
  norm_num [upperBraid, List.isChain_cons_cons, DiagonalAdjacent]

lemma lowerBraid_chain : lowerBraid.IsChain DiagonalAdjacent := by
  norm_num [lowerBraid, List.isChain_cons_cons, DiagonalAdjacent]

lemma upperBraid_crosses :
    CrossesFromOnPath braidHeight (-6, 0) 6 0 1 (0, 0) upperBraid := by
  apply crossesFromOnPath_braid_of_chain
  · norm_num [upperBraid]
  · norm_num [upperBraid]
  · exact upperBraid_vertices
  · exact upperBraid_chain

lemma lowerBraid_crosses :
    CrossesFromOnPath braidHeight (-6, 0) 6 0 1 (0, 0) lowerBraid := by
  apply crossesFromOnPath_braid_of_chain
  · norm_num [lowerBraid]
  · norm_num [lowerBraid]
  · exact lowerBraid_vertices
  · exact lowerBraid_chain

lemma upperBraid_nodup : upperBraid.Nodup := by decide
lemma lowerBraid_nodup : lowerBraid.Nodup := by decide

/-- The first later contact has an explicit non-initial witness. -/
lemma braided_tail_contact :
    ∃ a, a ∈ upperBraid.tail ∧ a ∈ lowerBraid.tail := by
  exact ⟨(2, 0), by norm_num [upperBraid], by norm_num [lowerBraid]⟩

/-- The stronger list data can be obtained for the genuinely braided paths:
the common start does not make the contact split vacuous. -/
theorem braided_firstTailContact_data :
    ∃ pre qpre a psuf qsuf,
      upperBraid = pre ++ a :: psuf ∧ lowerBraid = qpre ++ a :: qsuf ∧
      pre.head? = some (0, 0) ∧ qpre.head? = some (0, 0) ∧
      pre.tail.Disjoint lowerBraid.tail ∧
      pre.Disjoint (a :: qsuf) ∧ (pre ++ a :: qsuf).Nodup ∧
      (pre ++ a :: qsuf).getLast? = lowerBraid.getLast? := by
  exact exists_firstTailContactSplice_data (by norm_num [upperBraid])
    (by norm_num [lowerBraid]) upperBraid_nodup lowerBraid_nodup
    braided_tail_contact

/-- The main actual-crossing theorem applies to the two positive braids and
returns another self-avoiding crossing with the lower donor's endpoint. -/
theorem exists_braided_firstTailContact_crossing :
    ∃ r : List Lattice,
      CrossesFromOnPath braidHeight (-6, 0) 6 0 1 (0, 0) r ∧ r.Nodup ∧
      r.getLast? = lowerBraid.getLast? ∧
      ∀ v ∈ r, v ∈ upperBraid ∨ v ∈ lowerBraid := by
  exact exists_firstTailContactSplice_crossesFromOnPath
    upperBraid_crosses lowerBraid_crosses upperBraid_nodup lowerBraid_nodup
    braided_tail_contact

/-- The exact expected first-contact splice: retain the upper detour, then
continue on the lower branch. -/
def braidedSplice : List Lattice :=
  [(0, 0), (1, 1), (2, 0), (3, -1), (4, 0), (5, -1), (6, 0)]

/-- The expected path is exactly the shared-vertex splice of the displayed
upper prefix and lower suffix. -/
lemma braidedSplice_eq_sharedVertexSplice :
    braidedSplice = sharedVertexSplice [(0, 0), (1, 1)] (2, 0)
      [(3, -1), (4, 0), (5, -1), (6, 0)] := rfl

/-- The retained upper tail has no vertex in the lower tail before the first
contact; in particular the expected split is not the common-start split. -/
lemma braided_firstContact_prefix_disjoint :
    ([(0, 0), (1, 1)] : List Lattice).tail.Disjoint lowerBraid.tail := by
  norm_num [List.disjoint_left, lowerBraid]

/-- The exact expected splice is a positive signed self-avoiding path. -/
theorem braidedSplice_signed_nodup :
    SignedAgreementPath braidHeight 1 braidedSplice ∧ braidedSplice.Nodup := by
  rw [braidedSplice_eq_sharedVertexSplice]
  apply signed_nodup_sharedVertexSplice
    (pre := [(0, 0), (1, 1)]) (qpre := [(0, 0), (1, -1)])
    (psuf := [(3, 1), (4, 0), (5, 1), (6, 0)])
    (qsuf := [(3, -1), (4, 0), (5, -1), (6, 0)]) (a := (2, 0))
  · simpa only [upperBraid, List.cons_append, List.nil_append] using
      signedAgreementPath_braidHeight_of_chain upperBraid_vertices upperBraid_chain
  · simpa only [lowerBraid, List.cons_append, List.nil_append] using
      signedAgreementPath_braidHeight_of_chain lowerBraid_vertices lowerBraid_chain
  · exact upperBraid_nodup
  · exact lowerBraid_nodup
  · norm_num [List.disjoint_left]

/-- Its terminal vertex is the lower donor's terminal vertex. -/
lemma braidedSplice_getLast : braidedSplice.getLast? = lowerBraid.getLast? := by
  norm_num [braidedSplice, lowerBraid]

/-- The braids also have their second contact away from the common terminal
vertex, so the complementary operation applies. -/
lemma braided_dropLast_contact :
    ∃ a, a ∈ upperBraid.dropLast ∧ a ∈ lowerBraid.dropLast := by
  exact ⟨(2, 0), by norm_num [upperBraid, List.dropLast],
    by norm_num [lowerBraid, List.dropLast]⟩

/-- Actual crossing application of the complementary prefix/suffix splice. -/
theorem exists_braided_complementaryContact_crossing :
    ∃ r : List Lattice,
      CrossesFromOnPath braidHeight (-6, 0) 6 0 1 (0, 0) r ∧ r.Nodup ∧
      r.getLast? = lowerBraid.getLast? ∧
      ∀ v ∈ r, v ∈ upperBraid ∨ v ∈ lowerBraid := by
  exact exists_complementaryContactSplice_crossesFromOnPath
    upperBraid_crosses lowerBraid_crosses upperBraid_nodup lowerBraid_nodup
    (by norm_num [upperBraid, lowerBraid]) braided_dropLast_contact

/-- The same non-vacuous splice is read on the normalized height of the actual
square-ice environment. -/
theorem exists_braided_firstTailContact_crossing_normalized :
    ∃ r : List Lattice,
      CrossesFromOnPath (normalizedHeight braidState) (-6, 0) 6 0 1 (0, 0) r ∧
      r.Nodup ∧ r.getLast? = lowerBraid.getLast? ∧
      ∀ v ∈ r, v ∈ upperBraid ∨ v ∈ lowerBraid := by
  rw [normalizedHeight_braidState]
  exact exists_braided_firstTailContact_crossing

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.FirstContactTest
