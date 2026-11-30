import SquareIce.TorusLimit.DiagonalUpperEnvelope

set_option warningAsError true

/-!
# First later-contact splices of backtracking diagonal crossings

The common initial vertex of two crossings is a vacuous contact.  This file
splits the two tails at the first later vertex of the first path which also
occurs in the second tail.  The retained prefix is then automatically fresh
for the donor suffix.  Unlike an arbitrary shared-vertex splice, no separate
freshness hypothesis is needed.

The main theorem preserves the actual fixed-start crossing predicate,
self-avoidance, the donor's terminal vertex, and rectangle support.  Neither
path is required to be progress-monotone.  This is a local outer-envelope
operation, not by itself a proof that any prescribed domination order holds.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope

open Components InfiniteVolume OrderedRectangleCrossings

/-- Split `p` immediately before its first vertex belonging to `q`.  The
prefix before that vertex is disjoint from the whole of `q`. -/
theorem exists_firstSharedSplit {α : Type*} [DecidableEq α] {p q : List α}
    (hcontact : ∃ a, a ∈ p ∧ a ∈ q) :
    ∃ pre a psuf, p = pre ++ a :: psuf ∧ pre.Disjoint q ∧ a ∈ q := by
  induction p with
  | nil => simp at hcontact
  | cons b p ih =>
      by_cases hb : b ∈ q
      · exact ⟨[], b, p, by simp, by simp, hb⟩
      · have hcontact' : ∃ a, a ∈ p ∧ a ∈ q := by
          obtain ⟨a, ha, haq⟩ := hcontact
          exact ⟨a, (List.mem_cons.mp ha).resolve_left (fun hba => hb (hba ▸ haq)), haq⟩
        obtain ⟨pre, a, psuf, hp, hdis, haq⟩ := ih hcontact'
        refine ⟨b :: pre, a, psuf, by simp [hp], ?_, haq⟩
        exact List.disjoint_cons_left.mpr ⟨hb, hdis⟩

/-- The list geometry of a first later-contact splice.  The two decompositions
are at the same vertex.  The head of each retained prefix is the common head
`z`, the retained prefix is fresh for the donor suffix, and the spliced list
is self-avoiding. -/
theorem exists_firstTailContactSplice_data {α : Type*} [DecidableEq α]
    {p q : List α} {z : α}
    (hphead : p.head? = some z) (hqhead : q.head? = some z)
    (hpnodup : p.Nodup) (hqnodup : q.Nodup)
    (hcontact : ∃ a, a ∈ p.tail ∧ a ∈ q.tail) :
    ∃ pre qpre a psuf qsuf,
      p = pre ++ a :: psuf ∧ q = qpre ++ a :: qsuf ∧
      pre.head? = some z ∧ qpre.head? = some z ∧
      pre.tail.Disjoint q.tail ∧
      pre.Disjoint (a :: qsuf) ∧ (pre ++ a :: qsuf).Nodup ∧
      (pre ++ a :: qsuf).getLast? = q.getLast? := by
  cases p with
  | nil => simp at hphead
  | cons zp pt =>
      cases q with
      | nil => simp at hqhead
      | cons zq qt =>
          simp only [List.head?_cons, Option.some.injEq] at hphead hqhead
          subst zp
          subst zq
          have hcontact' : ∃ a, a ∈ pt ∧ a ∈ qt := by
            simpa only [List.tail_cons] using hcontact
          obtain ⟨pre, a, psuf, hpt, hpredis, haqt⟩ :=
            exists_firstSharedSplit (p := pt) (q := qt) hcontact'
          obtain ⟨qpre, qsuf, hqt⟩ := List.append_of_mem haqt
          have hzqt : z ∉ qt := (List.nodup_cons.mp hqnodup).1
          have hdonor : a :: qsuf ⊆ qt := by
            intro v hv
            rw [hqt]
            exact List.mem_append_right qpre hv
          have hdis : (z :: pre).Disjoint (a :: qsuf) := by
            rw [List.disjoint_left]
            intro v hv
            simp only [List.mem_cons] at hv
            rcases hv with rfl | hv
            · exact fun hvq => hzqt (hdonor hvq)
            · exact fun hvq => List.disjoint_left.mp hpredis hv (hdonor hvq)
          have hpform : z :: pt = (z :: pre) ++ a :: psuf := by
            simp only [List.cons_append, hpt]
          have hqform : z :: qt = (z :: qpre) ++ a :: qsuf := by
            simp only [List.cons_append, hqt]
          have hn := nodup_sharedVertexSplice
            (pre := z :: pre) (qpre := z :: qpre) (psuf := psuf) (qsuf := qsuf)
            (a := a) (by simpa only [hpform] using hpnodup)
            (by simpa only [hqform] using hqnodup) hdis
          have hlast : ((z :: pre) ++ a :: qsuf).getLast? = (z :: qt).getLast? := by
            have hne : a :: qsuf ≠ [] := by simp
            rw [hqform, List.getLast?_append_of_ne_nil (z :: pre) hne,
              List.getLast?_append_of_ne_nil (z :: qpre) hne]
          exact ⟨z :: pre, z :: qpre, a, psuf, qsuf, hpform, hqform,
            by simp, by simp, by simpa only [List.tail_cons] using hpredis,
            hdis, by simpa only [sharedVertexSplice] using hn,
            by simpa only [sharedVertexSplice] using hlast⟩

/-- Signed chains and self-avoidance are preserved by the first later-contact
splice, without any freshness input. -/
theorem signed_nodup_firstTailContactSplice
    {h : Lattice → ℤ} {sign : ℤ} {p q : List Lattice} {z : Lattice}
    (hp : SignedAgreementPath h sign p) (hq : SignedAgreementPath h sign q)
    (hphead : p.head? = some z) (hqhead : q.head? = some z)
    (hpnodup : p.Nodup) (hqnodup : q.Nodup)
    (hcontact : ∃ a, a ∈ p.tail ∧ a ∈ q.tail) :
    ∃ pre qpre a psuf qsuf,
      p = pre ++ a :: psuf ∧ q = qpre ++ a :: qsuf ∧
      SignedAgreementPath h sign (sharedVertexSplice pre a qsuf) ∧
      (sharedVertexSplice pre a qsuf).Nodup ∧
      (sharedVertexSplice pre a qsuf).getLast? = q.getLast? ∧
      pre.head? = some z := by
  obtain ⟨pre, qpre, a, psuf, qsuf, hpform, hqform, hpheadpre, _hqheadpre,
    _hfirst, hdis, _hn, hlast⟩ := exists_firstTailContactSplice_data hphead hqhead
      hpnodup hqnodup hcontact
  have hs := signed_nodup_sharedVertexSplice
    (pre := pre) (qpre := qpre) (psuf := psuf) (qsuf := qsuf) (a := a)
    (by simpa only [hpform] using hp) (by simpa only [hqform] using hq)
    (by simpa only [hpform] using hpnodup) (by simpa only [hqform] using hqnodup)
    hdis
  exact ⟨pre, qpre, a, psuf, qsuf, hpform, hqform, hs.1, hs.2,
    by simpa only [sharedVertexSplice] using hlast, hpheadpre⟩

/-- Reversal preserves signed agreement paths. -/
theorem signedAgreementPath_reverse {h : Lattice → ℤ} {sign : ℤ} {p : List Lattice}
    (hp : SignedAgreementPath h sign p) : SignedAgreementPath h sign p.reverse := by
  constructor
  · apply List.forall_iff_forall_mem.mpr
    intro v hv
    exact List.forall_iff_forall_mem.mp hp.1 v (List.mem_reverse.mp hv)
  · rw [List.isChain_reverse]
    exact hp.2.imp fun _ _ huv => agreementDiagonal_symm huv

/-- **Complementary contact splice for paths with both endpoints common.**
Reverse the paths, apply the first later-contact construction, and reverse
back.  The result retains the first path's suffix and the donor's prefix, and
has both prescribed endpoints.  The contact is required away from the common
terminal vertex, just as the forward construction looks beyond the common
initial vertex. -/
theorem exists_complementaryContactSplice_signed_nodup
    {h : Lattice → ℤ} {sign : ℤ} {p q : List Lattice} {z w : Lattice}
    (hp : SignedAgreementPath h sign p) (hq : SignedAgreementPath h sign q)
    (_hphead : p.head? = some z) (hqhead : q.head? = some z)
    (hplast : p.getLast? = some w) (hqlast : q.getLast? = some w)
    (hpnodup : p.Nodup) (hqnodup : q.Nodup)
    (hcontact : ∃ a, a ∈ p.dropLast ∧ a ∈ q.dropLast) :
    ∃ r : List Lattice, SignedAgreementPath h sign r ∧ r.Nodup ∧
      r.head? = some z ∧ r.getLast? = some w ∧ ∀ v ∈ r, v ∈ p ∨ v ∈ q := by
  have hpheadR : p.reverse.head? = some w := by rw [List.head?_reverse, hplast]
  have hqheadR : q.reverse.head? = some w := by rw [List.head?_reverse, hqlast]
  have hpnodupR : p.reverse.Nodup := List.nodup_reverse.mpr hpnodup
  have hqnodupR : q.reverse.Nodup := List.nodup_reverse.mpr hqnodup
  have hcontactR : ∃ a, a ∈ p.reverse.tail ∧ a ∈ q.reverse.tail := by
    simpa only [List.tail_reverse, List.mem_reverse] using hcontact
  obtain ⟨pre, qpre, a, psuf, qsuf, hpform, hqform, hsigned, hnodup, hlast,
    hprehead⟩ := signed_nodup_firstTailContactSplice (signedAgreementPath_reverse hp)
      (signedAgreementPath_reverse hq) hpheadR hqheadR hpnodupR hqnodupR hcontactR
  simp only [sharedVertexSplice] at hsigned hnodup hlast
  have hheadR : (pre ++ a :: qsuf).head? = some w := by
    cases pre with
    | nil => simp at hprehead
    | cons b t => simpa only [List.cons_append, List.head?_cons] using hprehead
  have hmem : ∀ v ∈ pre ++ a :: qsuf, v ∈ p.reverse ∨ v ∈ q.reverse := by
    intro v hv
    simp only [List.mem_append, List.mem_cons] at hv
    rcases hv with hv | hv | hv
    · exact Or.inl (by rw [hpform]; exact List.mem_append_left _ hv)
    · exact Or.inr (by rw [hqform]; exact List.mem_append_right _ (by simp [hv]))
    · exact Or.inr (by rw [hqform]; exact List.mem_append_right _ (by simp [hv]))
  refine ⟨(pre ++ a :: qsuf).reverse, signedAgreementPath_reverse hsigned,
    List.nodup_reverse.mpr hnodup, ?_, ?_, ?_⟩
  · rw [List.head?_reverse, hlast, List.getLast?_reverse, hqhead]
  · rw [List.getLast?_reverse, hheadR]
  · intro v hv
    have hv' : v ∈ pre ++ a :: qsuf := List.mem_reverse.mp hv
    rcases hmem v hv' with hvp | hvq
    · exact Or.inl (List.mem_reverse.mp hvp)
    · exact Or.inr (List.mem_reverse.mp hvq)

/-- **First later-contact splice of actual crossings.**  The output has the
same fixed start and start-side index data as the inputs, the donor's terminal
vertex, and only input vertices.  In particular it remains in the common
crossing rectangle and is self-avoiding. -/
theorem exists_firstTailContactSplice_crossesFromOnPath
    {h : Lattice → ℤ} {x z : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ}
    {p q : List Lattice}
    (hp : CrossesFromOnPath h x n d sign z p)
    (hq : CrossesFromOnPath h x n d sign z q)
    (hpnodup : p.Nodup) (hqnodup : q.Nodup)
    (hcontact : ∃ a, a ∈ p.tail ∧ a ∈ q.tail) :
    ∃ r : List Lattice, CrossesFromOnPath h x n d sign z r ∧ r.Nodup ∧
      r.getLast? = q.getLast? ∧ ∀ v ∈ r, v ∈ p ∨ v ∈ q := by
  obtain ⟨wp, hphead, hplast, hpstart, hpend, hpsupp, hpsigned⟩ := hp
  obtain ⟨wq, hqhead, hqlast, hqstart, hqend, hqsupp, hqsigned⟩ := hq
  obtain ⟨pre, qpre, a, psuf, qsuf, hpform, hqform, hpheadpre, _hqheadpre,
    _hfirst, hdis, hnodup, hlast⟩ := exists_firstTailContactSplice_data hphead hqhead
      hpnodup hqnodup hcontact
  have hsigned : SignedAgreementPath h sign (pre ++ a :: qsuf) := by
    have hs := signedAgreementPath_sharedVertexSplice
      (pre := pre) (qpre := qpre) (psuf := psuf) (qsuf := qsuf) (a := a)
      (by simpa only [hpform] using hpsigned)
      (by simpa only [hqform] using hqsigned)
    simpa only [sharedVertexSplice] using hs
  have hprene : pre ≠ [] := by
    intro hnil
    subst pre
    simp at hpheadpre
  have hhead : (pre ++ a :: qsuf).head? = some z := by
    cases pre with
    | nil => exact (hprene rfl).elim
    | cons b t => simpa only [List.cons_append, List.head?_cons] using hpheadpre
  have hlast' : (pre ++ a :: qsuf).getLast? = some wq := hlast.trans hqlast
  have hsupp : ∀ v ∈ pre ++ a :: qsuf,
      integerToPlane v ∈ crossingRectangle x n d := by
    intro v hv
    have hvpq : v ∈ p ∨ v ∈ q := by
      simp only [List.mem_append, List.mem_cons] at hv
      rcases hv with hv | hv | hv
      · left
        rw [hpform]
        exact List.mem_append_left _ hv
      · right
        rw [hqform]
        exact List.mem_append_right _ (by simp [hv])
      · right
        rw [hqform]
        exact List.mem_append_right _ (by simp [hv])
    rcases hvpq with hvp | hvq
    · exact hpsupp v hvp
    · exact hqsupp v hvq
  refine ⟨pre ++ a :: qsuf, ⟨wq, hhead, hlast', hpstart, hqend, hsupp, hsigned⟩,
    hnodup, hlast, ?_⟩
  intro v hv
  simp only [List.mem_append, List.mem_cons] at hv
  rcases hv with hv | hv | hv
  · exact Or.inl (by rw [hpform]; exact List.mem_append_left _ hv)
  · exact Or.inr (by rw [hqform]; exact List.mem_append_right _ (by simp [hv]))
  · exact Or.inr (by rw [hqform]; exact List.mem_append_right _ (by simp [hv]))

/-- Actual crossing form of the complementary construction.  Both input
paths have the same terminal vertex, and the result still crosses from the
common initial vertex to that vertex. -/
theorem exists_complementaryContactSplice_crossesFromOnPath
    {h : Lattice → ℤ} {x z : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ}
    {p q : List Lattice}
    (hp : CrossesFromOnPath h x n d sign z p)
    (hq : CrossesFromOnPath h x n d sign z q)
    (hpnodup : p.Nodup) (hqnodup : q.Nodup)
    (hend : p.getLast? = q.getLast?)
    (hcontact : ∃ a, a ∈ p.dropLast ∧ a ∈ q.dropLast) :
    ∃ r : List Lattice, CrossesFromOnPath h x n d sign z r ∧ r.Nodup ∧
      r.getLast? = q.getLast? ∧ ∀ v ∈ r, v ∈ p ∨ v ∈ q := by
  obtain ⟨wp, hphead, hplast, hpstart, _hpend, hpsupp, hpsigned⟩ := hp
  obtain ⟨wq, hqhead, hqlast, _hqstart, hqend, hqsupp, hqsigned⟩ := hq
  have hw : wp = wq := Option.some.inj (hplast.symm.trans (hend.trans hqlast))
  subst wp
  obtain ⟨r, hrsigned, hrnodup, hrhead, hrlast, hrsub⟩ :=
    exists_complementaryContactSplice_signed_nodup hpsigned hqsigned
      hphead hqhead hplast hqlast hpnodup hqnodup hcontact
  refine ⟨r, ⟨wq, hrhead, hrlast, hpstart, hqend, ?_, hrsigned⟩, hrnodup,
    hrlast.trans hqlast.symm, hrsub⟩
  intro v hv
  rcases hrsub v hv with hvp | hvq
  · exact hpsupp v hvp
  · exact hqsupp v hvq

/-- The same construction packaged at the exact self-avoiding fixed-start
index predicate used by the current highest-start exploration files. -/
theorem exists_firstTailContactSplice_selfAvoidingPathCrossingAtStartIndex
    {h : Lattice → ℤ} {x z : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ} {i : ℕ}
    {p q : List Lattice}
    (hp : CrossesFromOnPath h x n d sign z p)
    (hq : CrossesFromOnPath h x n d sign z q)
    (hi : crossingOrder d (z - x) + 24 * (n : ℤ) = (i : ℤ))
    (hpnodup : p.Nodup) (hqnodup : q.Nodup)
    (hcontact : ∃ a, a ∈ p.tail ∧ a ∈ q.tail) :
    ∃ r : List Lattice, SelfAvoidingPathCrossingAtStartIndex h x n d sign i r ∧
      r.getLast? = q.getLast? ∧ ∀ v ∈ r, v ∈ p ∨ v ∈ q := by
  obtain ⟨r, hr, hn, hlast, hsub⟩ := exists_firstTailContactSplice_crossesFromOnPath
    hp hq hpnodup hqnodup hcontact
  exact ⟨r, ⟨⟨z, hr, hi⟩, hn⟩, hlast, hsub⟩

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope
