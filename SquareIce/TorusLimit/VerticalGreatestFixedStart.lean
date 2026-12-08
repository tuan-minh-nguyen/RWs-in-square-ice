import SquareIce.TorusLimit.VerticalHighestBelow

set_option warningAsError true

/-!
# Greatest vertical envelopes at a fixed start

Two same-start signed crossings can be merged by following the first path,
retracing it, and then following the second. The resulting list is still an
actual crossing and may backtrack. Its footprint contains both inputs, even
when their vertical profiles interlace. The finite footprint catalogue
therefore has a greatest element for the positive-below class at every fixed
start. This strengthens maximal selection at that start; it does not merge
different starts, prove below-path history stability, or give a probability
estimate.
-/

open SquareIce Environment.Torus
open Components InfiniteVolume OrderedRectangleCrossings

namespace SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.GreatestFixedStart

/-- Follow `p`, retrace it to its head, and finish along `q`. -/
def roundTripSplice (p q : List Lattice) : List Lattice :=
  p.dropLast ++ p.reverse ++ q.tail

lemma isChain_roundTrip {α : Type*} {R : α → α → Prop}
    (hR : ∀ a b, R a b → R b a) {p : List α} (hp : p.IsChain R) :
    (p.dropLast ++ p.reverse).IsChain R := by
  have hr : p.reverse.IsChain R := by
    rw [List.isChain_reverse]
    exact hp.imp fun a b hab => hR a b hab
  apply hp.dropLast.append hr
  intro x hx y hy
  rw [List.head?_reverse] at hy
  have hpne : p ≠ [] := by
    intro hnil
    subst p
    simp at hy
  have hdne : p.dropLast ≠ [] := by
    intro hnil
    rw [hnil] at hx
    simp at hx
  rw [List.getLast?_eq_some_getLast hdne] at hx
  rw [List.getLast?_eq_some_getLast hpne] at hy
  simp only [Option.mem_some_iff] at hx hy
  subst x
  subst y
  exact hp.rel_getLast_dropLast hdne

lemma signed_roundTrip {h : Lattice → ℤ} {sign : ℤ} {p : List Lattice}
    (hp : SignedAgreementPath h sign p) :
    SignedAgreementPath h sign (p.dropLast ++ p.reverse) := by
  constructor
  · apply List.forall_iff_forall_mem.mpr
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact List.forall_iff_forall_mem.mp hp.1 v (List.mem_of_mem_dropLast hv)
    · exact List.forall_iff_forall_mem.mp hp.1 v (List.mem_reverse.mp hv)
  · exact isChain_roundTrip (fun _ _ => agreementDiagonal_symm) hp.2

lemma head_roundTrip (p : List Lattice) :
    (p.dropLast ++ p.reverse).head? = p.head? := by
  cases p with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b u =>
      rw [List.head?_append_of_ne_nil _ (by simp)]
      simp

lemma last_roundTrip (p : List Lattice) :
    (p.dropLast ++ p.reverse).getLast? = p.head? := by
  cases p with
  | nil => rfl
  | cons a t =>
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_reverse]

lemma mem_roundTrip {p : List Lattice} {v : Lattice} (hv : v ∈ p) :
    v ∈ p.dropLast ++ p.reverse :=
  List.mem_append_right _ (List.mem_reverse.mpr hv)

lemma mem_splice {p q : List Lattice} {z v : Lattice}
    (hphead : p.head? = some z) (hqhead : q.head? = some z) (hv : v ∈ p ∨ v ∈ q) :
    v ∈ roundTripSplice p q := by
  rcases hv with hv | hv
  · exact List.mem_append_left _ (mem_roundTrip hv)
  · have hq : z :: q.tail = q := by
      apply List.cons_head?_tail
      simp [hqhead]
    rw [← hq] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_append_left _ (mem_roundTrip (List.mem_of_head? hphead))
    · exact List.mem_append_right _ hv

lemma mem_splice_left {p q : List Lattice} {v : Lattice} (hv : v ∈ p) :
    v ∈ roundTripSplice p q :=
  List.mem_append_left _ (mem_roundTrip hv)

lemma mem_splice_of_mem {p q : List Lattice} {v : Lattice}
    (hv : v ∈ roundTripSplice p q) : v ∈ p ∨ v ∈ q := by
  rcases List.mem_append.mp hv with hv | hv
  · rcases List.mem_append.mp hv with hv | hv
    · exact Or.inl (List.mem_of_mem_dropLast hv)
    · exact Or.inl (List.mem_reverse.mp hv)
  · exact Or.inr (List.mem_of_mem_tail hv)

/-- The round-trip merge preserves the literal fixed-start crossing predicate. -/
lemma crosses_splice {h : Lattice → ℤ} {x z : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {p q : List Lattice}
    (hp : CrossesFromOnPath h x n d sign z p)
    (hq : CrossesFromOnPath h x n d sign z q) :
    CrossesFromOnPath h x n d sign z (roundTripSplice p q) := by
  obtain ⟨wp, hphead, hplast, hpstart, hpend, hpsupp, hpsigned⟩ := hp
  obtain ⟨wq, hqhead, hqlast, hqstart, hqend, hqsupp, hqsigned⟩ := hq
  have hround := signed_roundTrip hpsigned
  have hschain : (roundTripSplice p q).IsChain (AgreementDiagonal h) := by
    apply hround.2.append hqsigned.2.tail
    intro a ha b hb
    rw [last_roundTrip, hphead] at ha
    simp only [Option.mem_some_iff] at ha
    subst a
    have hqform : z :: q.tail = q := by
      apply List.cons_head?_tail
      simp [hqhead]
    have hqc : (z :: q.tail).IsChain (AgreementDiagonal h) :=
      hqform.symm ▸ hqsigned.2
    exact hqc.rel_head? hb
  have hs : SignedAgreementPath h sign (roundTripSplice p q) := by
    refine ⟨?_, hschain⟩
    apply List.forall_iff_forall_mem.mpr
    intro v hv
    rcases mem_splice_of_mem hv with hv | hv
    · exact List.forall_iff_forall_mem.mp hpsigned.1 v hv
    · exact List.forall_iff_forall_mem.mp hqsigned.1 v hv
  have hpne : p ≠ [] := by
    intro hnil
    subst p
    simp at hphead
  have hqform : z :: q.tail = q := by
    apply List.cons_head?_tail
    simp [hqhead]
  refine ⟨wq, ?_, ?_, hpstart, hqend, ?_, hs⟩
  · change (p.dropLast ++ p.reverse ++ q.tail).head? = some z
    rw [List.head?_append_of_ne_nil _ (by simp [hpne]), head_roundTrip, hphead]
  · change (p.dropLast ++ p.reverse ++ q.tail).getLast? = some wq
    by_cases ht : q.tail = []
    · rw [ht, List.append_nil, last_roundTrip, hphead]
      have hqeq : q = [z] := by
        rw [ht] at hqform
        exact hqform.symm
      subst q
      simpa using hqlast
    · rw [List.getLast?_append_of_ne_nil _ ht]
      cases q with
      | nil => simp at ht
      | cons b t =>
        cases t with
        | nil => simp at ht
        | cons c u => simpa using hqlast
  · intro v hv
    rcases mem_splice_of_mem hv with hv | hv
    · exact hpsupp v hv
    · exact hqsupp v hv

end SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.GreatestFixedStart

open SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow

namespace SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.GreatestFixedStart

/-- Positive east crossings below a fixed negative path, with prescribed start. -/
def PositiveCrossingBelowFrom (h : Lattice → ℤ) (x z : Lattice) (n : ℕ)
    (negative γ : List Lattice) : Prop :=
  CrossesFromOnPath h x n 0 1 z γ ∧ StrictlyBelow γ negative

lemma positiveCrossingBelowFrom_splice {h : Lattice → ℤ} {x z : Lattice} {n : ℕ}
    {negative p q : List Lattice}
    (hp : PositiveCrossingBelowFrom h x z n negative p)
    (hq : PositiveCrossingBelowFrom h x z n negative q) :
    PositiveCrossingBelowFrom h x z n negative (roundTripSplice p q) := by
  obtain ⟨w, hphead, hplast, hpstart, hpend, hpsupp, hpsigned⟩ := hp.1
  obtain ⟨v, hqhead, hqlast, hqstart, hqend, hqsupp, hqsigned⟩ := hq.1
  refine ⟨crosses_splice hp.1 hq.1, ?_⟩
  intro a ha b hb hab
  rcases mem_splice_of_mem ha with ha | ha
  · exact hp.2 a ha b hb hab
  · exact hq.2 a ha b hb hab

lemma verticalDominated_roundTripSplice_left (p q : List Lattice) :
    VerticalDominated p (roundTripSplice p q) := by
  intro v hv
  exact ⟨v, mem_splice_left hv, rfl, le_rfl⟩

lemma verticalDominated_roundTripSplice_right {p q : List Lattice} {z : Lattice}
    (hphead : p.head? = some z) (hqhead : q.head? = some z) :
    VerticalDominated q (roundTripSplice p q) := by
  intro v hv
  exact ⟨v, mem_splice hphead hqhead (Or.inr hv), rfl, le_rfl⟩

lemma finite_image_pathFootprint_from (h : Lattice → ℤ) (x z : Lattice) (n : ℕ)
    (negative : List Lattice) :
    (pathFootprint '' {γ | PositiveCrossingBelowFrom h x z n negative γ}).Finite := by
  apply (finite_image_pathFootprint h x n negative).subset
  rintro s ⟨γ, hγ, rfl⟩
  exact ⟨γ, ⟨z, hγ.1, hγ.2⟩, rfl⟩

/-- At one fixed start, arbitrary backtracking makes the finite vertical-footprint
preorder directed. Hence a maximal footprint is greatest, even when the input
paths are interlaced and their self-avoiding branches cannot be merged. -/
theorem exists_greatest_positiveCrossingBelowFrom (h : Lattice → ℤ) (x z : Lattice)
    (n : ℕ) (negative : List Lattice)
    (hne : ∃ γ, PositiveCrossingBelowFrom h x z n negative γ) :
    ∃ γ, PositiveCrossingBelowFrom h x z n negative γ ∧
      ∀ δ, PositiveCrossingBelowFrom h x z n negative δ → VerticalDominated δ γ := by
  obtain ⟨γ, hγ, hmax⟩ := Set.Finite.exists_maximalFor' pathFootprint
    {γ | PositiveCrossingBelowFrom h x z n negative γ}
    (finite_image_pathFootprint_from h x z n negative) hne
  refine ⟨γ, hγ, ?_⟩
  intro δ hδ
  let ε := roundTripSplice γ δ
  have hε : PositiveCrossingBelowFrom h x z n negative ε :=
    positiveCrossingBelowFrom_splice hγ hδ
  have hγε : VerticalDominated γ ε := verticalDominated_roundTripSplice_left γ δ
  have hεγ : VerticalDominated ε γ := by
    rw [verticalDominated_iff_footprint_le]
    exact hmax hε (verticalDominated_iff_footprint_le.mp hγε)
  apply VerticalDominated.trans _ hεγ
  obtain ⟨w, hγhead, hγlast, hγstart, hγend, hγsupp, hγsigned⟩ := hγ.1
  obtain ⟨v, hδhead, hδlast, hδstart, hδend, hδsupp, hδsigned⟩ := hδ.1
  exact verticalDominated_roundTripSplice_right hγhead hδhead

/-- Greatest fixed-start footprints are unique up to two-sided vertical domination. -/
theorem vertical_dominated_eq_of_greatest {h : Lattice → ℤ} {x z : Lattice} {n : ℕ}
    {negative p q : List Lattice}
    (hp : PositiveCrossingBelowFrom h x z n negative p)
    (hgreatestp : ∀ r, PositiveCrossingBelowFrom h x z n negative r → VerticalDominated r p)
    (hq : PositiveCrossingBelowFrom h x z n negative q)
    (hgreatestq : ∀ r, PositiveCrossingBelowFrom h x z n negative r → VerticalDominated r q) :
    VerticalDominated p q ∧ VerticalDominated q p :=
  ⟨hgreatestq p hp, hgreatestp q hq⟩

end SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.GreatestFixedStart
