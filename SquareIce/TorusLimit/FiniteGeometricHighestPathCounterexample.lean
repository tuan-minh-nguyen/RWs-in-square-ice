import SquareIce.TorusLimit.LexicographicHighestPathObstruction

/-!
# A finite geometric highest-path counterexample to path-code order

The late oriented lexicographic rule does not use a planar upper envelope.  We
make that distinction decisive in one actual full-plane square-ice
configuration.  Positivity is prescribed on ten lattice vertices (together
with the separately normalized origin).  Any positive crossing therefore lies
in this finite diagonal graph.  A direct neighbour/`Nodup` argument classifies
all four self-avoiding crossings at the displayed width-two start, including
the continuation of the direct upper chord into the lower endpoint and the
complete elimination of the other possible dead end.

The four paths are the original upper detour, its lower chord, the direct
upper chord, and the latter's lower continuation.  The direct upper chord is a
geometric maximum in the explicit horizontal branch-separation order proved
below.  Yet the original upper detour has smaller oriented code than all three
other paths and is exactly the canonical code-minimal representative.

This proves that the existing path-code selection is not the geometric
highest-path selection on this configuration.  It does not construct a general
DKKLM highest path, a general Jordan-domain exterior theorem, or any
probabilistic estimate, and it does not refute DKKLM's underlying highest-path
geometry or Lemma 19.4.
-/

open SquareIce Environment.Torus MeasureTheory
namespace SquareIce.TorusLimit.DKKLMPolarExplored
open Components InfiniteVolume DKKLMAuxiliary OrderedRectangleCrossings
open AdaptiveStartSideBlocking ExposedStartFibreObstruction

/-- Ten vertices spanning two upper paths and two lower paths. -/
def lexEnvelopeVertices : Finset Lattice :=
  {(2,46), (3,45), (2,44), (3,43), (2,42), (3,41),
    (2,40), (3,39), (4,38), (4,40)}

/-- Diagonal neighbours within the ten-vertex graph. -/
def lexEnvelopeNext (a : Lattice) : Finset Lattice :=
  lexEnvelopeVertices.filter fun b => DiagonalAdjacent a b

/-- The direct upper chord. -/
def lexGeometricTopChordPath : List Lattice :=
  [(2,46), (3,45), (2,44), (3,43), (2,42), (3,41), (4,40)]

/-- Continuation of the direct upper chord to the lower endpoint. -/
def lexGeometricTopChordLowerPath : List Lattice :=
  [(2,46), (3,45), (2,44), (3,43), (2,42), (3,41),
    (4,40), (3,39), (4,38)]

/-- The lower chord after the original upper detour. -/
def lexGeometricLowerChordPath : List Lattice :=
  [(2,46), (3,45), (2,44), (3,43), (2,42), (3,41),
    (2,40), (3,39), (4,38)]

lemma lexEnvelopeNext_246 {b : Lattice} (hb : b ∈ lexEnvelopeNext (2,46)) :
    b = (3,45):= by
  norm_num [lexEnvelopeNext, lexEnvelopeVertices, DiagonalAdjacent] at hb
  rcases hb with ⟨hbmem, hadj⟩
  rcases hbmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hadj
  all_goals norm_num

lemma lexEnvelopeNext_345 {b : Lattice} (hb : b ∈ lexEnvelopeNext (3,45)) :
    b = (2,46) ∨ b = (2,44):= by
  norm_num [lexEnvelopeNext, lexEnvelopeVertices, DiagonalAdjacent] at hb
  rcases hb with ⟨hbmem, hadj⟩
  rcases hbmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hadj
  all_goals norm_num

lemma lexEnvelopeNext_244 {b : Lattice} (hb : b ∈ lexEnvelopeNext (2,44)) :
    b = (3,45) ∨ b = (3,43):= by
  norm_num [lexEnvelopeNext, lexEnvelopeVertices, DiagonalAdjacent] at hb
  rcases hb with ⟨hbmem, hadj⟩
  rcases hbmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hadj
  all_goals norm_num

lemma lexEnvelopeNext_343 {b : Lattice} (hb : b ∈ lexEnvelopeNext (3,43)) :
    b = (2,44) ∨ b = (2,42):= by
  norm_num [lexEnvelopeNext, lexEnvelopeVertices, DiagonalAdjacent] at hb
  rcases hb with ⟨hbmem, hadj⟩
  rcases hbmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hadj
  all_goals norm_num

lemma lexEnvelopeNext_242 {b : Lattice} (hb : b ∈ lexEnvelopeNext (2,42)) :
    b = (3,43) ∨ b = (3,41):= by
  norm_num [lexEnvelopeNext, lexEnvelopeVertices, DiagonalAdjacent] at hb
  rcases hb with ⟨hbmem, hadj⟩
  rcases hbmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hadj
  all_goals norm_num

lemma lexEnvelopeNext_341 {b : Lattice} (hb : b ∈ lexEnvelopeNext (3,41)) :
    b = (2,42) ∨ b = (2,40) ∨ b = (4,40):= by
  norm_num [lexEnvelopeNext, lexEnvelopeVertices, DiagonalAdjacent] at hb
  rcases hb with ⟨hbmem, hadj⟩
  rcases hbmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hadj
  all_goals norm_num

lemma lexEnvelopeNext_240 {b : Lattice} (hb : b ∈ lexEnvelopeNext (2,40)) :
    b = (3,41) ∨ b = (3,39):= by
  norm_num [lexEnvelopeNext, lexEnvelopeVertices, DiagonalAdjacent] at hb
  rcases hb with ⟨hbmem, hadj⟩
  rcases hbmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hadj
  all_goals norm_num

lemma lexEnvelopeNext_339 {b : Lattice} (hb : b ∈ lexEnvelopeNext (3,39)) :
    b = (2,40) ∨ b = (4,38) ∨ b = (4,40):= by
  norm_num [lexEnvelopeNext, lexEnvelopeVertices, DiagonalAdjacent] at hb
  rcases hb with ⟨hbmem, hadj⟩
  rcases hbmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hadj
  all_goals norm_num

lemma lexEnvelopeNext_440 {b : Lattice} (hb : b ∈ lexEnvelopeNext (4,40)) :
    b = (3,41) ∨ b = (3,39):= by
  norm_num [lexEnvelopeNext, lexEnvelopeVertices, DiagonalAdjacent] at hb
  rcases hb with ⟨hbmem, hadj⟩
  rcases hbmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hadj
  all_goals norm_num

lemma lexEnvelopeNext_438 {b : Lattice} (hb : b ∈ lexEnvelopeNext (4,38)) :
    b = (3,39):= by
  norm_num [lexEnvelopeNext, lexEnvelopeVertices, DiagonalAdjacent] at hb
  rcases hb with ⟨hbmem, hadj⟩
  rcases hbmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hadj
  all_goals norm_num

end SquareIce.TorusLimit.DKKLMPolarExplored


namespace SquareIce.TorusLimit.DKKLMPolarExplored

open Components InfiniteVolume

lemma nodup_drop_of_nodup {α : Type*} (l : List α) (i : ℕ) (hl : l.Nodup) :
    (l.drop i).Nodup := by
  induction i generalizing l with
  | zero => simpa using hl
  | succ i ih =>
      cases l with
      | nil => simp
      | cons a l => exact ih l (List.nodup_cons.mp hl).2

lemma third_ne_first_of_nodup {α : Type*} {a b c : α} {rest : List α}
    (hl : (a :: b :: c :: rest).Nodup) : c ≠ a := by
  intro h
  subst c
  exact (List.nodup_cons.mp hl).1 (by simp)

lemma mem_lexEnvelopeNext_of_drop {l : List Lattice} {a b : Lattice} {rest : List Lattice} {i : ℕ}
    (hdrop : l.drop i = a :: b :: rest)
    (hsupp : ∀ v ∈ l, v ∈ lexEnvelopeVertices)
    (hchain : l.IsChain DiagonalAdjacent) :
    b ∈ lexEnvelopeNext a := by
  have hc : (l.drop i).IsChain DiagonalAdjacent := hchain.drop i
  rw [hdrop] at hc
  have hs : ∀ v ∈ l.drop i, v ∈ lexEnvelopeVertices := by
    intro v hv
    exact hsupp v (List.drop_subset i l hv)
  rw [hdrop] at hs
  exact Finset.mem_filter.mpr ⟨hs b (by simp), (List.isChain_cons_cons.mp hc).1⟩

/-- Complete self-avoiding right-crossing catalogue in the ten-vertex graph.
The proof also rules out the dead-end continuation through `(2,40)` after the
upper chord and the vertex `(3,39)`. -/
theorem lexEnvelope_path_cases {path : List Lattice}
    (hhead : path.head? = some (2,46))
    (hend : ∃ y : ℤ, path.getLast? = some (4, y))
    (hsupp : ∀ v ∈ path, v ∈ lexEnvelopeVertices)
    (hchain : path.IsChain DiagonalAdjacent)
    (hnodup : path.Nodup) :
    path = lexGeometricUpperPath ∨ path = lexGeometricLowerChordPath ∨
      path = lexGeometricTopChordPath ∨ path = lexGeometricTopChordLowerPath := by
  obtain ⟨y, hy⟩ := hend
  cases path with
  | nil => simp at hhead
  | cons a rest =>
    have ha : a = (2,46) := by simpa using hhead
    subst a
    cases rest with
    | nil => norm_num at hy
    | cons b rest =>
      have hb : b = (3,45) := lexEnvelopeNext_246
        (mem_lexEnvelopeNext_of_drop (i := 0) rfl hsupp hchain)
      subst b
      cases rest with
      | nil => norm_num at hy
      | cons b rest =>
        rcases lexEnvelopeNext_345 (mem_lexEnvelopeNext_of_drop (i := 1) rfl hsupp hchain) with h | h
        · subst b
          have hsuf := nodup_drop_of_nodup _ 0 hnodup
          norm_num [List.drop] at hsuf
        · subst b
          cases rest with
          | nil => norm_num at hy
          | cons b rest =>
            rcases lexEnvelopeNext_244 (mem_lexEnvelopeNext_of_drop (i := 2) rfl hsupp hchain) with h | h
            · subst b
              have hsuf := nodup_drop_of_nodup _ 1 hnodup
              norm_num [List.drop] at hsuf
            · subst b
              cases rest with
              | nil => norm_num at hy
              | cons b rest =>
                rcases lexEnvelopeNext_343 (mem_lexEnvelopeNext_of_drop (i := 3) rfl hsupp hchain) with h | h
                · subst b
                  have hsuf := nodup_drop_of_nodup _ 2 hnodup
                  norm_num [List.drop] at hsuf
                · subst b
                  cases rest with
                  | nil => norm_num at hy
                  | cons b rest =>
                    rcases lexEnvelopeNext_242 (mem_lexEnvelopeNext_of_drop (i := 4) rfl hsupp hchain) with h | h
                    · subst b
                      have hsuf := nodup_drop_of_nodup _ 3 hnodup
                      norm_num [List.drop] at hsuf
                    · subst b
                      cases rest with
                      | nil => norm_num at hy
                      | cons b rest =>
                        rcases lexEnvelopeNext_341 (mem_lexEnvelopeNext_of_drop (i := 5) rfl hsupp hchain) with h | h | h
                        · subst b
                          have hsuf := nodup_drop_of_nodup _ 4 hnodup
                          norm_num [List.drop] at hsuf
                        · subst b
                          cases rest with
                          | nil => norm_num at hy
                          | cons b rest =>
                            have hb : b = (3,39) := by
                              rcases lexEnvelopeNext_240
                                (mem_lexEnvelopeNext_of_drop (i := 6) rfl hsupp hchain) with h | h
                              · subst b
                                have hsuf := nodup_drop_of_nodup _ 5 hnodup
                                norm_num [List.drop] at hsuf
                              · exact h
                            subst b
                            cases rest with
                            | nil => norm_num at hy
                            | cons b rest =>
                              rcases lexEnvelopeNext_339
                                (mem_lexEnvelopeNext_of_drop (i := 7) rfl hsupp hchain) with h | h | h
                              · subst b
                                have hsuf := nodup_drop_of_nodup _ 6 hnodup
                                norm_num [List.drop] at hsuf
                              · subst b
                                cases rest with
                                | nil => exact Or.inr (Or.inl rfl)
                                | cons b rest =>
                                  have hb : b = (3,39) := lexEnvelopeNext_438
                                    (mem_lexEnvelopeNext_of_drop (i := 8) rfl hsupp hchain)
                                  subst b
                                  have hsuf := nodup_drop_of_nodup _ 7 hnodup
                                  norm_num [List.drop] at hsuf
                              · subst b
                                cases rest with
                                | nil => exact Or.inl rfl
                                | cons b rest =>
                                  rcases lexEnvelopeNext_440
                                    (mem_lexEnvelopeNext_of_drop (i := 8) rfl hsupp hchain) with h | h
                                  · subst b
                                    have hsuf := nodup_drop_of_nodup _ 5 hnodup
                                    norm_num [List.drop] at hsuf
                                  · subst b
                                    have hsuf := nodup_drop_of_nodup _ 7 hnodup
                                    norm_num [List.drop] at hsuf
                        · subst b
                          cases rest with
                          | nil => exact Or.inr (Or.inr (Or.inl rfl))
                          | cons b rest =>
                            rcases lexEnvelopeNext_440
                              (mem_lexEnvelopeNext_of_drop (i := 6) rfl hsupp hchain) with h | h
                            · subst b
                              have hsuf := nodup_drop_of_nodup _ 5 hnodup
                              norm_num [List.drop] at hsuf
                            · subst b
                              cases rest with
                              | nil => norm_num at hy
                              | cons b rest =>
                                rcases lexEnvelopeNext_339
                                  (mem_lexEnvelopeNext_of_drop (i := 7) rfl hsupp hchain) with h | h | h
                                · subst b
                                  cases rest with
                                  | nil => norm_num at hy
                                  | cons b rest =>
                                    rcases lexEnvelopeNext_240
                                      (mem_lexEnvelopeNext_of_drop (i := 8) rfl hsupp hchain) with h | h
                                    · subst b
                                      have hsuf := nodup_drop_of_nodup _ 5 hnodup
                                      norm_num [List.drop] at hsuf
                                    · subst b
                                      have hsuf := nodup_drop_of_nodup _ 7 hnodup
                                      norm_num [List.drop] at hsuf
                                · subst b
                                  cases rest with
                                  | nil => exact Or.inr (Or.inr (Or.inr rfl))
                                  | cons b rest =>
                                    have hb : b = (3,39) := lexEnvelopeNext_438
                                      (mem_lexEnvelopeNext_of_drop (i := 8) rfl hsupp hchain)
                                    subst b
                                    have hsuf := nodup_drop_of_nodup _ 7 hnodup
                                    norm_num [List.drop] at hsuf
                                · subst b
                                  have hsuf := nodup_drop_of_nodup _ 6 hnodup
                                  norm_num [List.drop] at hsuf


open Components InfiniteVolume OrderedRectangleCrossings AdaptiveStartSideBlocking

/-- Any finite prescription of even faces at height zero, with all other even
faces at height two and all odd faces at height one. -/
noncomputable def finiteEvenSpinHeight (S : Finset Lattice) (z : Lattice) : ℤ := by
  classical
  exact if EvenFace z then (if z ∈ S then 0 else 2) else 1

/-- The same parity argument as for `evenSpinHeight`, without a torus or a
modular representative. -/
lemma finiteEvenSpinHeight_oneLipschitz (S : Finset Lattice) :
    OneLipschitz (finiteEvenSpinHeight S) := by
  intro x y hxy
  by_cases hx : EvenFace x
  · have hy : OddFace y := oddFace_of_even_adjacent hxy hx
    have hy' : ¬ EvenFace y := not_evenFace_of_oddFace hy
    simp only [finiteEvenSpinHeight, if_pos hx, if_neg hy']
    by_cases h : x ∈ S <;> simp [h]
  · have hxo : OddFace x := (evenFace_or_oddFace x).resolve_left hx
    have hy : EvenFace y := evenFace_of_odd_adjacent (adjacent_symm hxy) hxo
    simp only [finiteEvenSpinHeight, if_neg hx, if_pos hy]
    by_cases h : y ∈ S <;> simp [h]

lemma finiteEvenSpinHeight_zero_of_mem {S : Finset Lattice} (h0 : (0 : Lattice) ∈ S) :
    finiteEvenSpinHeight S 0 = 0 := by
  classical
  have he : EvenFace (0 : Lattice) := by simp [EvenFace]
  simp only [finiteEvenSpinHeight, if_pos he, if_pos h0]

lemma evenSpin_finiteEvenSpinHeight {S : Finset Lattice} {z : Lattice} (hz : EvenFace z) :
    evenSpin (finiteEvenSpinHeight S) z = if z ∈ S then 1 else -1 := by
  by_cases hs : z ∈ S <;>
    simp [evenSpin, finiteEvenSpinHeight, hz, hs, signPow]

lemma evenSpin_eq_one_finiteEvenSpinHeight_iff {S : Finset Lattice} {z : Lattice}
    (hz : EvenFace z) : evenSpin (finiteEvenSpinHeight S) z = 1 ↔ z ∈ S := by
  rw [evenSpin_finiteEvenSpinHeight hz]
  by_cases hs : z ∈ S <;> simp [hs]

/-- The precise finite-spin height used for the four-path configuration. -/
noncomputable def lexEnvelopeHeight : Lattice → ℤ :=
  finiteEvenSpinHeight (insert 0 lexEnvelopeVertices)

lemma lexEnvelopeHeight_oneLipschitz : OneLipschitz lexEnvelopeHeight :=
  finiteEvenSpinHeight_oneLipschitz (insert 0 lexEnvelopeVertices)

lemma lexEnvelopeHeight_zero : lexEnvelopeHeight 0 = 0 := by
  apply finiteEvenSpinHeight_zero_of_mem
  exact Finset.mem_insert_self 0 lexEnvelopeVertices

/-- Its actual full-plane square-ice arrow environment. -/
noncomputable def lexEnvelopeState : Environment :=
  arrowOfHeight lexEnvelopeHeight lexEnvelopeHeight_oneLipschitz

lemma normalizedHeight_lexEnvelopeState :
    normalizedHeight lexEnvelopeState = lexEnvelopeHeight := by
  exact (normalizedHeight_unique lexEnvelopeHeight_zero
    (arrowOfHeight_rep lexEnvelopeHeight lexEnvelopeHeight_oneLipschitz)).symm

lemma evenFace_of_mem_lexEnvelopeVertices {z : Lattice}
    (hz : z ∈ lexEnvelopeVertices) : EvenFace z := by
  norm_num [lexEnvelopeVertices] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [EvenFace, Int.even_iff]

/-- A geometric diagonal chain supported on the ten vertices is an actual
positive signed-agreement path for the finite-spin height. -/
lemma signedAgreementPath_lexEnvelope_of_chain {path : List Lattice}
    (hsupp : ∀ v ∈ path, v ∈ lexEnvelopeVertices)
    (hchain : path.IsChain DiagonalAdjacent) :
    SignedAgreementPath lexEnvelopeHeight 1 path := by
  have hmem : ∀ v ∈ path, v ∈ insert 0 lexEnvelopeVertices := by
    intro v hv
    exact Finset.mem_insert_of_mem (hsupp v hv)
  constructor
  · apply List.forall_iff_forall_mem.mpr
    intro v hv
    exact ⟨evenFace_of_mem_lexEnvelopeVertices (hsupp v hv),
      (evenSpin_eq_one_finiteEvenSpinHeight_iff
        (evenFace_of_mem_lexEnvelopeVertices (hsupp v hv))).mpr (hmem v hv)⟩
  · apply hchain.imp_of_mem_imp
    intro u v hu hv huv
    refine ⟨huv, evenFace_of_mem_lexEnvelopeVertices (hsupp u hu), ?_⟩
    have hu1 : evenSpin lexEnvelopeHeight u = 1 :=
      (evenSpin_eq_one_finiteEvenSpinHeight_iff
        (evenFace_of_mem_lexEnvelopeVertices (hsupp u hu))).mpr (hmem u hu)
    have hv1 : evenSpin lexEnvelopeHeight v = 1 :=
      (evenSpin_eq_one_finiteEvenSpinHeight_iff
        (evenFace_of_mem_lexEnvelopeVertices (hsupp v hv))).mpr (hmem v hv)
    exact hu1.trans hv1.symm

/-- In the width-two rectangle, every positive agreement path is supported on
exactly the ten graph vertices.  The separately selected origin lies outside
that rectangle. -/
lemma mem_lexEnvelopeVertices_of_positive_path {path : List Lattice}
    (hp : SignedAgreementPath lexEnvelopeHeight 1 path)
    (hsupp : ∀ v ∈ path, integerToPlane v ∈ crossingRectangle 0 2 0) :
    ∀ v ∈ path, v ∈ lexEnvelopeVertices := by
  intro v hv
  have hm := (evenSpin_eq_one_finiteEvenSpinHeight_iff
    (evenFace_mem_signedAgreementPath hp hv)).mp (evenSpin_mem_signedAgreementPath hp hv)
  rcases Finset.mem_insert.mp hm with rfl | hm
  · exfalso
    have hr := (mem_crossingRectangle_iff 0).mp (hsupp 0 hv)
    norm_num [crossingProgress, crossingStart] at hr
  · exact hm

/-- The exhaustive catalogue applies to every actual self-avoiding crossing at
start index two in the finite-spin configuration. -/
theorem lexEnvelope_selfAvoiding_eq_four {path : List Lattice}
    (hp : SelfAvoidingPathCrossingAtStartIndex lexEnvelopeHeight 0 2 0 1 2 path) :
    path = lexGeometricUpperPath ∨ path = lexGeometricLowerChordPath ∨
      path = lexGeometricTopChordPath ∨ path = lexGeometricTopChordLowerPath := by
  obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupport, hsigned⟩, hi⟩ := hp.1
  have hz : z = (2,46) := by
    have hz' := eq_rectangleStartVertex_of_crossesFrom
      (show CrossesFrom (SignedAgreementPath lexEnvelopeHeight) 0 2 0 1 z from
        ⟨path, w, hhead, hlast, hstart, hend, hsupport, hsigned⟩) hi
    norm_num [rectangleStartVertex] at hz'
    exact hz'
  rw [hz] at hhead
  have hw : w.1 = 4 := by
    norm_num [crossingProgress, crossingStart] at hend
    exact hend
  apply lexEnvelope_path_cases hhead
  · refine ⟨w.2, ?_⟩
    have hw' : w = (4,w.2) := Prod.ext hw rfl
    rw [← hw']
    exact hlast
  · exact mem_lexEnvelopeVertices_of_positive_path hsigned hsupport
  · apply hsigned.2.imp_of_mem_imp
    intro u v hu hv huv
    exact huv.1
  · exact hp.2

open Components InfiniteVolume OrderedRectangleCrossings
open AdaptiveStartSideBlocking ExposedStartFibreObstruction

/-- Uniform constructor for the explicit catalogue candidates. -/
lemma selfAvoiding_lexEnvelope_of_chain (endY : ℤ) {path : List Lattice}
    (hhead : path.head? = some (2,46))
    (hlast : path.getLast? = some (4, endY))
    (hsupp : ∀ v ∈ path, integerToPlane v ∈ crossingRectangle 0 2 0)
    (hvertices : ∀ v ∈ path, v ∈ lexEnvelopeVertices)
    (hchain : path.IsChain DiagonalAdjacent)
    (hnodup : path.Nodup) :
    SelfAvoidingPathCrossingAtStartIndex lexEnvelopeHeight 0 2 0 1 2 path := by
  refine ⟨⟨(2,46), ⟨(4,endY), hhead, hlast, ?_, ?_, hsupp,
      signedAgreementPath_lexEnvelope_of_chain hvertices hchain⟩, ?_⟩, hnodup⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingOrder]

lemma lexGeometricUpperPath_envelope_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex lexEnvelopeHeight 0 2 0 1 2
      lexGeometricUpperPath := by
  apply selfAvoiding_lexEnvelope_of_chain 40
  · norm_num [lexGeometricUpperPath]
  · norm_num [lexGeometricUpperPath]
  · intro v hv
    norm_num [lexGeometricUpperPath] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]
  · intro v hv
    norm_num [lexGeometricUpperPath, lexEnvelopeVertices] at hv ⊢
    tauto
  · norm_num [lexGeometricUpperPath, List.isChain_cons_cons, DiagonalAdjacent]
  · decide

lemma lexGeometricLowerChordPath_envelope_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex lexEnvelopeHeight 0 2 0 1 2
      lexGeometricLowerChordPath := by
  apply selfAvoiding_lexEnvelope_of_chain 38
  · norm_num [lexGeometricLowerChordPath]
  · norm_num [lexGeometricLowerChordPath]
  · intro v hv
    norm_num [lexGeometricLowerChordPath] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]
  · intro v hv
    norm_num [lexGeometricLowerChordPath, lexEnvelopeVertices] at hv ⊢
    tauto
  · norm_num [lexGeometricLowerChordPath, List.isChain_cons_cons, DiagonalAdjacent]
  · decide

lemma lexGeometricTopChordPath_envelope_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex lexEnvelopeHeight 0 2 0 1 2
      lexGeometricTopChordPath := by
  apply selfAvoiding_lexEnvelope_of_chain 40
  · norm_num [lexGeometricTopChordPath]
  · norm_num [lexGeometricTopChordPath]
  · intro v hv
    norm_num [lexGeometricTopChordPath] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]
  · intro v hv
    norm_num [lexGeometricTopChordPath, lexEnvelopeVertices] at hv ⊢
    tauto
  · norm_num [lexGeometricTopChordPath, List.isChain_cons_cons, DiagonalAdjacent]
  · decide

lemma lexGeometricTopChordLowerPath_envelope_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex lexEnvelopeHeight 0 2 0 1 2
      lexGeometricTopChordLowerPath := by
  apply selfAvoiding_lexEnvelope_of_chain 38
  · norm_num [lexGeometricTopChordLowerPath]
  · norm_num [lexGeometricTopChordLowerPath]
  · intro v hv
    norm_num [lexGeometricTopChordLowerPath] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]
  · intro v hv
    norm_num [lexGeometricTopChordLowerPath, lexEnvelopeVertices] at hv ⊢
    tauto
  · norm_num [lexGeometricTopChordLowerPath, List.isChain_cons_cons, DiagonalAdjacent]
  · decide

/-- The original upper detour has smaller code than each of the other three
actual paths, including the true upper chord. -/
theorem lexGeometricUpperPath_code_lt_lowerChord :
    PathCodeLT (crossingPathCode 0 0 lexGeometricUpperPath)
      (crossingPathCode 0 0 lexGeometricLowerChordPath) := by
  simp only [crossingPathCode, crossingVertexCode, lexGeometricUpperPath,
    lexGeometricLowerChordPath, crossingProgress, crossingOrder,
    List.map_cons, List.map_nil]
  repeat apply List.Lex.cons
  apply List.Lex.rel
  decide

theorem lexGeometricUpperPath_code_lt_topChord :
    PathCodeLT (crossingPathCode 0 0 lexGeometricUpperPath)
      (crossingPathCode 0 0 lexGeometricTopChordPath) := by
  simp only [crossingPathCode, crossingVertexCode, lexGeometricUpperPath,
    lexGeometricTopChordPath, crossingProgress, crossingOrder,
    List.map_cons, List.map_nil]
  repeat apply List.Lex.cons
  apply List.Lex.rel
  decide

theorem lexGeometricUpperPath_code_lt_topChordLower :
    PathCodeLT (crossingPathCode 0 0 lexGeometricUpperPath)
      (crossingPathCode 0 0 lexGeometricTopChordLowerPath) := by
  simp only [crossingPathCode, crossingVertexCode, lexGeometricUpperPath,
    lexGeometricTopChordLowerPath, crossingProgress, crossingOrder,
    List.map_cons, List.map_nil]
  repeat apply List.Lex.cons
  apply List.Lex.rel
  decide

/-- The oriented code-minimal representative is exactly the original upper
detour, by the exhaustive actual crossing catalogue. -/
theorem lexGeometricUpperPath_eq_canonical_envelope :
    lexGeometricUpperPath = canonicalSelfAvoidingPathAtStartIndex
      lexEnvelopeHeight 0 2 0 1 2
      (eligibleSelfAvoidingBoxPaths_nonempty lexGeometricUpperPath_envelope_selfAvoiding) := by
  apply canonicalSelfAvoidingPathAtStartIndex_unique
  · exact lexGeometricUpperPath_envelope_selfAvoiding
  · intro q hq
    rcases lexEnvelope_selfAvoiding_eq_four hq with rfl | rfl | rfl | rfl
    · exact pathCodeLE_rfl
    · exact pathCodeLE_of_lt lexGeometricUpperPath_code_lt_lowerChord
    · exact pathCodeLE_of_lt lexGeometricUpperPath_code_lt_topChord
    · exact pathCodeLE_of_lt lexGeometricUpperPath_code_lt_topChordLower

/-- A weak horizontal branch-separation order suitable for paths whose right
endpoints may coincide. -/
def WeaklyBelowSeparatedBranch (upper lower : List Lattice) (k : ℕ) (y : ℤ) :
    Prop := 0 < k ∧ upper.take k = lower.take k ∧
  (upper.drop (k - 1)).Forall (fun v => y ≤ v.2) ∧
  (lower.drop k).Forall (fun v => v.2 ≤ y)

/-- Horizontal separation with an additional lower vertex strictly below the
splitting level. -/
def StrictlyDominatedSeparatedBranch (upper lower : List Lattice) (k : ℕ) (y : ℤ) :
    Prop := WeaklyBelowSeparatedBranch upper lower k y ∧
  ∃ v ∈ lower.drop k, v.2 < y

/-- The direct upper chord strictly dominates every other actual crossing in
the complete catalogue in the explicit horizontal branch-separation order. -/
theorem lexGeometricTopChord_is_separated_maximum {path : List Lattice}
    (hp : SelfAvoidingPathCrossingAtStartIndex lexEnvelopeHeight 0 2 0 1 2 path) :
    path = lexGeometricTopChordPath ∨
      StrictlyDominatedSeparatedBranch lexGeometricTopChordPath path 6 40 := by
  rcases lexEnvelope_selfAvoiding_eq_four hp with rfl | rfl | rfl | rfl
  · right
    unfold StrictlyDominatedSeparatedBranch WeaklyBelowSeparatedBranch
    decide
  · right
    unfold StrictlyDominatedSeparatedBranch WeaklyBelowSeparatedBranch
    decide
  · exact Or.inl rfl
  · right
    unfold StrictlyDominatedSeparatedBranch WeaklyBelowSeparatedBranch
    decide

/-- **Finite global counterexample to lex-minimality as highest-path
selection.**  In one actual full-plane square-ice configuration, the canonical
lex-minimal crossing is the original detour, whereas the direct chord is the
geometric separated maximum of all self-avoiding crossings. -/
theorem canonical_lexEnvelope_ne_geometricTopChord :
    canonicalSelfAvoidingPathAtStartIndex lexEnvelopeHeight 0 2 0 1 2
      (eligibleSelfAvoidingBoxPaths_nonempty lexGeometricUpperPath_envelope_selfAvoiding) ≠
      lexGeometricTopChordPath := by
  rw [← lexGeometricUpperPath_eq_canonical_envelope]
  norm_num [lexGeometricUpperPath, lexGeometricTopChordPath]

/-- More directly, the canonical detour itself is strictly dominated by the
direct upper chord. -/
theorem canonical_lexEnvelope_strictly_dominated_by_geometricTopChord :
    StrictlyDominatedSeparatedBranch lexGeometricTopChordPath
      (canonicalSelfAvoidingPathAtStartIndex lexEnvelopeHeight 0 2 0 1 2
        (eligibleSelfAvoidingBoxPaths_nonempty lexGeometricUpperPath_envelope_selfAvoiding))
      6 40 := by
  rw [← lexGeometricUpperPath_eq_canonical_envelope]
  unfold StrictlyDominatedSeparatedBranch WeaklyBelowSeparatedBranch
  decide

end SquareIce.TorusLimit.DKKLMPolarExplored
