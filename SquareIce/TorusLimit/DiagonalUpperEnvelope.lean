import SquareIce.TorusLimit.FiniteGeometricHighestPathCounterexample

set_option warningAsError true

/-!
# Pointwise upper envelopes of progress-monotone signed diagonal traces

For monotone east-going traces, taking the greater height in every progress
column gives another actual signed agreement path.  This is a geometric
pointwise maximum, not a minimum for an arbitrary path code.  The last part
of the file exhibits an actual finite-spin height having a self-avoiding
positive crossing but no positive progress-monotone crossing.  Thus the
monotone envelope theorem is only a base lemma, and is not presented as the
general DKKLM highest-crossing construction.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope

open Components InfiniteVolume OrderedRectangleCrossings

/-- A signed diagonal trace from `z` which advances exactly one unit of
horizontal progress at every step.  The `step` assertion is on the vertical
coordinate; the horizontal increment is already built into the vertices. -/
structure MonotoneSignedTrace (h : Lattice → ℤ) (x z : Lattice) (n : ℕ)
    (sign : ℤ) where
  y : Fin (n + 1) → ℤ
  head : y 0 = z.2
  even : ∀ i : Fin (n + 1), EvenFace (z.1 + (i : ℤ), y i)
  step : ∀ i : Fin n, |y i.succ - y i.castSucc| = 1
  spin : ∀ i : Fin (n + 1), evenSpin h (z.1 + (i : ℤ), y i) = sign
  start_progress : crossingProgress 0 (z - x) = crossingStart n 0
  support : ∀ i : Fin (n + 1),
    integerToPlane (z.1 + (i : ℤ), y i) ∈ crossingRectangle x n 0

namespace MonotoneSignedTrace

variable {h : Lattice → ℤ} {x z : Lattice} {n : ℕ} {sign : ℤ}

/-- The vertex at a progress-column index. -/
def vertex (z : Lattice) (y : Fin (n + 1) → ℤ) (i : Fin (n + 1)) : Lattice :=
  (z.1 + (i : ℤ), y i)

/-- The signed trace represented as the actual list of lattice vertices. -/
def toList (p : MonotoneSignedTrace h x z n sign) : List Lattice :=
  List.ofFn (vertex z p.y)

lemma vertex_injective (z : Lattice) (y : Fin (n + 1) → ℤ) :
    Function.Injective (vertex z y) := by
  intro i j hij
  have hx := congrArg Prod.fst hij
  dsimp only [vertex] at hx
  have : (i : ℤ) = (j : ℤ) := by omega
  exact Fin.ext (by exact_mod_cast this)

/-- The list representative is self-avoiding. -/
theorem toList_nodup (p : MonotoneSignedTrace h x z n sign) :
    p.toList.Nodup := by
  exact List.nodup_ofFn.mpr (vertex_injective z p.y)

private lemma diagonalAdjacent_of_abs_step {u v : Lattice}
    (hx : v.1 = u.1 + 1) (hy : |v.2 - u.2| = 1) : DiagonalAdjacent u v := by
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hy with h | h
  · left
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
  · right; right; left
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

/-- Successive vertices are actual diagonal edges. -/
theorem toList_isChain (p : MonotoneSignedTrace h x z n sign) :
    p.toList.IsChain DiagonalAdjacent := by
  rw [toList, List.isChain_ofFn]
  intro i hi
  let j : Fin n := ⟨i, by omega⟩
  have hs := p.step j
  apply diagonalAdjacent_of_abs_step
  · dsimp only [vertex]
    push_cast
    ring
  · simpa only [vertex, j, Fin.succ_mk, Fin.castSucc_mk] using hs

/-- Every listed vertex has the required even parity and selected sign. -/
theorem toList_forall (p : MonotoneSignedTrace h x z n sign) :
    p.toList.Forall (fun v => EvenFace v ∧ evenSpin h v = sign) := by
  rw [toList, List.forall_iff_forall_mem]
  intro v hv
  rw [List.mem_ofFn'] at hv
  obtain ⟨i, rfl⟩ := hv
  exact ⟨p.even i, p.spin i⟩

/-- The list is an actual signed agreement path, including its edges. -/
theorem toList_signedAgreementPath (p : MonotoneSignedTrace h x z n sign) :
    SignedAgreementPath h sign p.toList := by
  refine ⟨toList_forall p, ?_⟩
  apply p.toList_isChain.imp_of_mem_imp
  intro u v hu hv huv
  have hu' := (List.forall_iff_forall_mem.mp (toList_forall p) u hu)
  have hv' := (List.forall_iff_forall_mem.mp (toList_forall p) v hv)
  exact ⟨huv, hu'.1, hu'.2.trans hv'.2.symm⟩

/-- The first vertex is exactly the prescribed start. -/
theorem toList_head (p : MonotoneSignedTrace h x z n sign) :
    p.toList.head? = some z := by
  have hx : z.1 + ((0 : Fin (n + 1)) : ℤ) = z.1 := by simp
  rw [toList, List.ofFn_succ]
  simp only [List.head?_cons, Option.some.injEq]
  apply Prod.ext
  · exact hx
  · exact p.head

/-- The last vertex is the last entry of the vertex function. -/
theorem toList_getLast (p : MonotoneSignedTrace h x z n sign) :
    p.toList.getLast? = some (vertex z p.y (Fin.last n)) := by
  rw [List.getLast?_eq_some_getLast (by simp [toList])]
  exact congrArg some (by
    apply (List.getLast_ofFn_succ (vertex z p.y)).trans
    rfl)

/-- The last vertex has the required opposite-side progress coordinate. -/
theorem last_progress (p : MonotoneSignedTrace h x z n sign) :
    crossingProgress 0 (vertex z p.y (Fin.last n) - x) =
      crossingStart n 0 + (n : ℤ) := by
  have hs := p.start_progress
  simp [crossingProgress, vertex] at hs ⊢
  omega

/-- Every list vertex lies in the literal crossing rectangle. -/
theorem toList_support (p : MonotoneSignedTrace h x z n sign) :
    ∀ v ∈ p.toList, integerToPlane v ∈ crossingRectangle x n 0 := by
  intro v hv
  rw [toList, List.mem_ofFn'] at hv
  obtain ⟨i, rfl⟩ := hv
  exact p.support i

/-- The trace proves the repository's exact fixed-start crossing predicate. -/
theorem toList_crossesFromOnPath (p : MonotoneSignedTrace h x z n sign) :
    CrossesFromOnPath h x n 0 sign z p.toList := by
  exact ⟨vertex z p.y (Fin.last n), toList_head p, toList_getLast p,
    p.start_progress, last_progress p, toList_support p,
    toList_signedAgreementPath p⟩

/-- The same trace, with its start-side index and self-avoidance certificate. -/
theorem toList_selfAvoidingPathCrossingAtStartIndex
    (p : MonotoneSignedTrace h x z n sign) (i : ℕ)
    (hi : crossingOrder 0 (z - x) + 24 * (n : ℤ) = (i : ℤ)) :
    SelfAvoidingPathCrossingAtStartIndex h x n 0 sign i p.toList :=
  ⟨⟨z, toList_crossesFromOnPath p, hi⟩, toList_nodup p⟩

/-- Pointwise upper envelope of two monotone traces. -/
def upper (p q : MonotoneSignedTrace h x z n sign) :
    MonotoneSignedTrace h x z n sign where
  y := fun i => max (p.y i) (q.y i)
  head := by rw [p.head, q.head, max_self]
  even := by
    intro i
    by_cases hpq : p.y i ≤ q.y i
    · rw [max_eq_right hpq]
      exact q.even i
    · rw [max_eq_left (le_of_not_ge hpq)]
      exact p.even i
  step := by
    intro i
    have hbound := abs_max_sub_max_le_max
      (p.y i.succ) (q.y i.succ) (p.y i.castSucc) (q.y i.castSucc)
    rw [p.step i, q.step i] at hbound
    norm_num at hbound
    have hne : max (p.y i.succ) (q.y i.succ) ≠
        max (p.y i.castSucc) (q.y i.castSucc) := by
      intro heq
      have hp0 := p.even i.castSucc
      have hq0 := q.even i.castSucc
      have hp1 := p.even i.succ
      have hq1 := q.even i.succ
      simp only [EvenFace, Fin.val_succ, Fin.val_castSucc] at hp0 hq0 hp1 hq1
      rcases hp0 with ⟨a, ha⟩
      rcases hq0 with ⟨b, hb⟩
      rcases hp1 with ⟨c, hc⟩
      rcases hq1 with ⟨d, hd⟩
      by_cases h0 : p.y i.castSucc ≤ q.y i.castSucc <;>
        by_cases h1 : p.y i.succ ≤ q.y i.succ
      · rw [max_eq_right h0, max_eq_right h1] at heq
        omega
      · rw [max_eq_right h0, max_eq_left (le_of_not_ge h1)] at heq
        omega
      · rw [max_eq_left (le_of_not_ge h0), max_eq_right h1] at heq
        omega
      · rw [max_eq_left (le_of_not_ge h0),
          max_eq_left (le_of_not_ge h1)] at heq
        omega
    have habs : |max (p.y i.succ) (q.y i.succ) -
        max (p.y i.castSucc) (q.y i.castSucc)| ≠ 0 :=
      abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hnonneg : 0 ≤ |max (p.y i.succ) (q.y i.succ) -
        max (p.y i.castSucc) (q.y i.castSucc)| := abs_nonneg _
    omega
  spin := by
    intro i
    by_cases hpq : p.y i ≤ q.y i
    · rw [max_eq_right hpq]
      exact q.spin i
    · rw [max_eq_left (le_of_not_ge hpq)]
      exact p.spin i
  start_progress := p.start_progress
  support := by
    intro i
    by_cases hpq : p.y i ≤ q.y i
    · rw [max_eq_right hpq]
      exact q.support i
    · rw [max_eq_left (le_of_not_ge hpq)]
      exact p.support i

/-- The upper envelope dominates the first input at every progress column. -/
theorem le_upper_left (p q : MonotoneSignedTrace h x z n sign) (i : Fin (n + 1)) :
    p.y i ≤ (upper p q).y i := le_max_left _ _

/-- The upper envelope dominates the second input at every progress column. -/
theorem le_upper_right (p q : MonotoneSignedTrace h x z n sign) (i : Fin (n + 1)) :
    q.y i ≤ (upper p q).y i := le_max_right _ _

/-- At each column, the envelope has an actual input donor. -/
theorem upper_eq_or (p q : MonotoneSignedTrace h x z n sign) (i : Fin (n + 1)) :
    (upper p q).y i = p.y i ∨ (upper p q).y i = q.y i := by
  by_cases hpq : p.y i ≤ q.y i
  · exact Or.inr (max_eq_right hpq)
  · exact Or.inl (max_eq_left (le_of_not_ge hpq))

/-- The upper envelope is idempotent. -/
theorem upper_self (p : MonotoneSignedTrace h x z n sign) :
    (upper p p).y = p.y := by
  funext i
  exact max_self _

/-- Upper envelope construction is commutative in its height function. -/
theorem upper_comm (p q : MonotoneSignedTrace h x z n sign) :
    (upper p q).y = (upper q p).y := by
  funext i
  exact max_comm _ _

/-- Upper envelope construction is associative in its height function. -/
theorem upper_assoc (p q r : MonotoneSignedTrace h x z n sign) :
    (upper (upper p q) r).y = (upper p (upper q r)).y := by
  funext i
  exact max_assoc _ _ _

/-- A monotone signed trace is determined by its column-height function. -/
@[ext] theorem trace_ext {p q : MonotoneSignedTrace h x z n sign}
    (hy : p.y = q.y) : p = q := by
  cases p
  cases q
  cases hy
  rfl

/-- The initial trace is dominated by a fold of upper envelopes. -/
theorem initial_le_foldl_upper (ps : List (MonotoneSignedTrace h x z n sign))
    (init : MonotoneSignedTrace h x z n sign) (i : Fin (n + 1)) :
    init.y i ≤ (ps.foldl upper init).y i := by
  induction ps generalizing init with
  | nil => exact le_rfl
  | cons q qs ih =>
      rw [List.foldl_cons]
      exact (le_upper_left init q i).trans (ih (upper init q))

/-- Every member of a finite list is dominated by its upper-envelope fold. -/
theorem le_foldl_upper_of_mem {ps : List (MonotoneSignedTrace h x z n sign)}
    {q : MonotoneSignedTrace h x z n sign} (hq : q ∈ ps)
    (init : MonotoneSignedTrace h x z n sign) (i : Fin (n + 1)) :
    q.y i ≤ (ps.foldl upper init).y i := by
  induction ps generalizing init with
  | nil => simp at hq
  | cons r rs ih =>
      rw [List.mem_cons] at hq
      rw [List.foldl_cons]
      rcases hq with rfl | hq
      · exact (le_upper_right init q i).trans (initial_le_foldl_upper rs (upper init q) i)
      · exact ih hq (upper init r)

/-- The rectangle gives uniform integer bounds for every value of every
monotone trace at a fixed start. -/
def boundedY (p : MonotoneSignedTrace h x z n sign) :
    Fin (n + 1) → ↥(Finset.Icc (x.2 - 24 * (n : ℤ)) (x.2 + 24 * (n : ℤ))) := by
  intro i
  refine ⟨p.y i, ?_⟩
  have hs := (mem_crossingRectangle_iff 0).mp (p.support i)
  have ho := hs.2
  simp [crossingOrder] at ho
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Assignment of the bounded column-height function is injective. -/
theorem boundedY_injective : Function.Injective
    (boundedY (h := h) (x := x) (z := z) (n := n) (sign := sign)) := by
  intro p q hpq
  apply trace_ext
  funext i
  have hi := congrFun hpq i
  exact congrArg Subtype.val hi

/-- There are only finitely many monotone signed traces at a fixed start,
because every column value lies in the explicit finite rectangle interval. -/
theorem finiteMonotoneSignedTrace :
    Finite (MonotoneSignedTrace h x z n sign) :=
  Finite.of_injective boundedY boundedY_injective

/-- Upper envelope of the entire finite monotone trace class.  The argument
`p0` only avoids a separate nonemptiness typeclass; the specification below
shows that the result is the unique pointwise maximum and is independent of
this argument. -/
noncomputable def globalUpper (p0 : MonotoneSignedTrace h x z n sign) :
    MonotoneSignedTrace h x z n sign := by
  letI := finiteMonotoneSignedTrace (h := h) (x := x) (z := z) (n := n) (sign := sign)
  letI : Fintype (MonotoneSignedTrace h x z n sign) := Fintype.ofFinite _
  exact Finset.univ.toList.foldl upper p0

/-- The global envelope dominates every monotone signed trace in every column. -/
theorem le_globalUpper (p0 q : MonotoneSignedTrace h x z n sign) (i : Fin (n + 1)) :
    q.y i ≤ (globalUpper p0).y i := by
  let _ := finiteMonotoneSignedTrace (h := h) (x := x) (z := z) (n := n) (sign := sign)
  let _ : Fintype (MonotoneSignedTrace h x z n sign) := Fintype.ofFinite _
  exact le_foldl_upper_of_mem (by simp) p0 i

/-- There is a pointwise greatest actual monotone signed trace whenever one
exists.  No score minimizer or arbitrary linear order is used. -/
theorem exists_greatest_monotoneSignedTrace (p0 : MonotoneSignedTrace h x z n sign) :
    ∃ p : MonotoneSignedTrace h x z n sign,
      ∀ q : MonotoneSignedTrace h x z n sign, ∀ i : Fin (n + 1), q.y i ≤ p.y i :=
  ⟨globalUpper p0, le_globalUpper p0⟩

/-- The global maximum is independent of the element used to start the fold. -/
theorem globalUpper_eq (p0 q0 : MonotoneSignedTrace h x z n sign) :
    globalUpper p0 = globalUpper q0 := by
  apply trace_ext
  funext i
  exact le_antisymm (le_globalUpper q0 (globalUpper p0) i)
    (le_globalUpper p0 (globalUpper q0) i)

/-- The greatest-monotone trace package as an actual self-avoiding crossing. -/
theorem globalUpper_selfAvoiding (p0 : MonotoneSignedTrace h x z n sign) (i : ℕ)
    (hi : crossingOrder 0 (z - x) + 24 * (n : ℤ) = (i : ℤ)) :
    SelfAvoidingPathCrossingAtStartIndex h x n 0 sign i (globalUpper p0).toList :=
  toList_selfAvoidingPathCrossingAtStartIndex (globalUpper p0) i hi

end MonotoneSignedTrace

/-- Join a retained prefix to a donor suffix at their explicitly shared
vertex.  Arbitrary backtracking is allowed in all three remaining pieces. -/
def sharedVertexSplice {α : Type*} (pre : List α) (a : α) (qsuf : List α) : List α :=
  pre ++ a :: qsuf

/-- Chains can be joined at a nonempty shared-vertex overlap. -/
theorem isChain_sharedVertexSplice {α : Type*} {R : α → α → Prop}
    {pre qpre psuf qsuf : List α} {a : α}
    (hp : (pre ++ a :: psuf).IsChain R)
    (hq : (qpre ++ a :: qsuf).IsChain R) :
    (sharedVertexSplice pre a qsuf).IsChain R := by
  have hp' : ((pre ++ [a]) ++ psuf).IsChain R := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp
  have hq' : (qpre ++ ([a] ++ qsuf)).IsChain R := by
    simpa only [List.cons_append, List.nil_append] using hq
  have h := hp'.left_of_append.append_overlap hq'.right_of_append (by simp)
  simpa only [sharedVertexSplice, List.append_assoc, List.cons_append,
    List.nil_append] using h

/-- A spliced path is self-avoiding precisely under the explicit freshness
condition on the retained prefix and donor suffix. -/
theorem nodup_sharedVertexSplice {α : Type*} {pre qpre psuf qsuf : List α} {a : α}
    (hp : (pre ++ a :: psuf).Nodup)
    (hq : (qpre ++ a :: qsuf).Nodup)
    (hdis : pre.Disjoint (a :: qsuf)) :
    (sharedVertexSplice pre a qsuf).Nodup := by
  have hp' : ((pre ++ [a]) ++ psuf).Nodup := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp
  have hq' : (qpre ++ ([a] ++ qsuf)).Nodup := by
    simpa only [List.cons_append, List.nil_append] using hq
  have hpre : pre.Nodup := hp'.of_append_left.of_append_left
  have htail : ([a] ++ qsuf).Nodup := hq'.of_append_right
  exact hpre.append htail hdis

/-- Signed agreement paths are preserved by shared-vertex splicing. -/
theorem signedAgreementPath_sharedVertexSplice
    {h : Lattice → ℤ} {sign : ℤ} {pre qpre psuf qsuf : List Lattice}
    {a : Lattice}
    (hp : SignedAgreementPath h sign (pre ++ a :: psuf))
    (hq : SignedAgreementPath h sign (qpre ++ a :: qsuf)) :
    SignedAgreementPath h sign (sharedVertexSplice pre a qsuf) := by
  refine ⟨?_, isChain_sharedVertexSplice hp.2 hq.2⟩
  apply List.forall_iff_forall_mem.mpr
  intro v hv
  have hpv := List.forall_iff_forall_mem.mp hp.1
  have hqv := List.forall_iff_forall_mem.mp hq.1
  simp only [sharedVertexSplice, List.mem_append, List.mem_cons] at hv
  rcases hv with hv | hva | hv
  · apply hpv v
    simp only [List.mem_append, List.mem_cons]
    exact Or.inl hv
  · apply hqv v
    simp [hva]
  · apply hqv v
    simp only [List.mem_append, List.mem_cons]
    exact Or.inr (Or.inr hv)

/-- Signed self-avoiding paths can be spliced through any verified shared
vertex, with no monotonicity assumption on either input list. -/
theorem signed_nodup_sharedVertexSplice
    {h : Lattice → ℤ} {sign : ℤ} {pre qpre psuf qsuf : List Lattice}
    {a : Lattice}
    (hp : SignedAgreementPath h sign (pre ++ a :: psuf))
    (hq : SignedAgreementPath h sign (qpre ++ a :: qsuf))
    (hpn : (pre ++ a :: psuf).Nodup)
    (hqn : (qpre ++ a :: qsuf).Nodup)
    (hdis : pre.Disjoint (a :: qsuf)) :
    SignedAgreementPath h sign (sharedVertexSplice pre a qsuf) ∧
      (sharedVertexSplice pre a qsuf).Nodup :=
  ⟨signedAgreementPath_sharedVertexSplice hp hq,
    nodup_sharedVertexSplice hpn hqn hdis⟩

open MonotoneSignedTrace

/-- A self-avoiding east crossing whose progress direction backtracks twice. -/
def backtrackingPath : List Lattice :=
  [(0, 0), (1, -1), (2, -2), (1, -3), (0, -4), (1, -5),
    (2, -6), (3, -7), (4, -8), (5, -9), (6, -8)]

/-- The only positive even faces in the finite-spin example. -/
def backtrackingVertices : Finset Lattice := backtrackingPath.toFinset

/-- Zero-normalized one-Lipschitz height with positive even spins precisely
on `backtrackingVertices`. -/
noncomputable def backtrackingHeight : Lattice → ℤ :=
  finiteEvenSpinHeight backtrackingVertices

lemma mem_backtrackingVertices {v : Lattice} (hv : v ∈ backtrackingPath) :
    v ∈ backtrackingVertices := by
  simpa only [backtrackingVertices, List.mem_toFinset] using hv

lemma zero_mem_backtrackingVertices : (0 : Lattice) ∈ backtrackingVertices := by
  decide

lemma backtrackingHeight_zero : backtrackingHeight 0 = 0 := by
  exact finiteEvenSpinHeight_zero_of_mem zero_mem_backtrackingVertices

lemma backtrackingHeight_oneLipschitz : OneLipschitz backtrackingHeight := by
  exact finiteEvenSpinHeight_oneLipschitz backtrackingVertices

/-- The actual full-plane square-ice environment of the finite-spin example. -/
noncomputable def backtrackingState : Environment :=
  arrowOfHeight backtrackingHeight backtrackingHeight_oneLipschitz

lemma normalizedHeight_backtrackingState :
    normalizedHeight backtrackingState = backtrackingHeight := by
  exact (normalizedHeight_unique backtrackingHeight_zero
    (arrowOfHeight_rep backtrackingHeight backtrackingHeight_oneLipschitz)).symm

private lemma backtrackingPath_forall_evenSpin :
    backtrackingPath.Forall (fun v => EvenFace v ∧ evenSpin backtrackingHeight v = 1) := by
  apply List.forall_iff_forall_mem.mpr
  intro v hv
  have he : EvenFace v := by
    norm_num [backtrackingPath] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [EvenFace, Int.even_iff]
  refine ⟨he, ?_⟩
  exact (evenSpin_eq_one_finiteEvenSpinHeight_iff he).mpr (mem_backtrackingVertices hv)

/-- The explicit chain is a positive signed agreement path. -/
theorem backtrackingPath_signed :
    SignedAgreementPath backtrackingHeight 1 backtrackingPath := by
  refine ⟨backtrackingPath_forall_evenSpin, ?_⟩
  have hchain : backtrackingPath.IsChain DiagonalAdjacent := by
    norm_num [backtrackingPath, List.isChain_cons_cons, DiagonalAdjacent]
  apply hchain.imp_of_mem_imp
  intro u v hu hv huv
  have hu' := List.forall_iff_forall_mem.mp backtrackingPath_forall_evenSpin u hu
  have hv' := List.forall_iff_forall_mem.mp backtrackingPath_forall_evenSpin v hv
  exact ⟨huv, hu'.1, hu'.2.trans hv'.2.symm⟩

/-- The backtracking list is an actual self-avoiding width-six crossing in the
finite-spin height.  The centre is `(-6,0)` and the start index is `144`. -/
theorem backtrackingPath_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex backtrackingHeight (-6, 0) 6 0 1 144
      backtrackingPath := by
  refine ⟨⟨(0, 0), ⟨(6, -8), ?_, ?_, ?_, ?_, ?_, backtrackingPath_signed⟩, ?_⟩,
    by decide⟩
  · norm_num [backtrackingPath]
  · norm_num [backtrackingPath]
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [backtrackingPath] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder,
        crossingStart]
  · norm_num [crossingOrder]

/-- The same backtracking crossing is read on the normalized height of the
actual full-plane square-ice environment. -/
theorem backtrackingPath_selfAvoiding_normalized :
    SelfAvoidingPathCrossingAtStartIndex (normalizedHeight backtrackingState)
      (-6, 0) 6 0 1 144 backtrackingPath := by
  rw [normalizedHeight_backtrackingState]
  exact backtrackingPath_selfAvoiding

private lemma mem_column_one {v : Lattice} (hv : v ∈ backtrackingVertices)
    (hx : v.1 = 1) : v.2 = -1 ∨ v.2 = -3 ∨ v.2 = -5 := by
  have hv' : v ∈ backtrackingPath := by
    simpa only [backtrackingVertices, List.mem_toFinset] using hv
  norm_num [backtrackingPath] at hv'
  rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hx <;> norm_num

private lemma mem_column_two {v : Lattice} (hv : v ∈ backtrackingVertices)
    (hx : v.1 = 2) : v.2 = -2 ∨ v.2 = -6 := by
  have hv' : v ∈ backtrackingPath := by
    simpa only [backtrackingVertices, List.mem_toFinset] using hv
  norm_num [backtrackingPath] at hv'
  rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hx <;> norm_num

private lemma mem_column_three {v : Lattice} (hv : v ∈ backtrackingVertices)
    (hx : v.1 = 3) : v.2 = -7 := by
  have hv' : v ∈ backtrackingPath := by
    simpa only [backtrackingVertices, List.mem_toFinset] using hv
  norm_num [backtrackingPath] at hv'
  rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hx; norm_num

private lemma positive_vertex_mem (p : MonotoneSignedTrace backtrackingHeight
    (-6, 0) (0, 0) 6 1) (i : Fin 7) : vertex (0, 0) p.y i ∈ backtrackingVertices := by
  apply (evenSpin_eq_one_finiteEvenSpinHeight_iff (p.even i)).mp
  exact p.spin i

/-- **Backtracking is essential in this actual height.**  There is no positive
progress-monotone signed trace: positivity forces the first three columns to
`(1,-1)` and `(2,-2)`, while the only positive vertex in column three is
`(3,-7)`, five vertical units away. -/
theorem no_positive_monotone_trace_backtrackingHeight :
    IsEmpty (MonotoneSignedTrace backtrackingHeight (-6, 0) (0, 0) 6 1) := by
  constructor
  intro p
  let i0 : Fin 7 := ⟨0, by omega⟩
  let i1 : Fin 7 := ⟨1, by omega⟩
  let i2 : Fin 7 := ⟨2, by omega⟩
  let i3 : Fin 7 := ⟨3, by omega⟩
  have h0 : p.y i0 = 0 := p.head
  have h1 := mem_column_one (positive_vertex_mem p i1) (by simp [vertex, i1])
  have h2 := mem_column_two (positive_vertex_mem p i2) (by simp [vertex, i2])
  have h3 := mem_column_three (positive_vertex_mem p i3) (by simp [vertex, i3])
  change p.y i1 = -1 ∨ p.y i1 = -3 ∨ p.y i1 = -5 at h1
  change p.y i2 = -2 ∨ p.y i2 = -6 at h2
  change p.y i3 = -7 at h3
  have hs0 := p.step (0 : Fin 6)
  have hs1 := p.step (1 : Fin 6)
  have hs2 := p.step (2 : Fin 6)
  change |p.y i1 - p.y i0| = 1 at hs0
  change |p.y i2 - p.y i1| = 1 at hs1
  change |p.y i3 - p.y i2| = 1 at hs2
  have hy1 : p.y i1 = -1 := by
    rcases h1 with h | h | h
    · exact h
    · rw [h0, h] at hs0
      norm_num at hs0
    · rw [h0, h] at hs0
      norm_num at hs0
  rw [hy1] at hs1
  have hy2 : p.y i2 = -2 := by
    rcases h2 with h | h
    · exact h
    · rw [h] at hs1
      norm_num at hs1
  rw [hy2, h3] at hs2
  norm_num at hs2

/-- On the normalized height of the actual environment, the same positive
progress-monotone traces remain impossible. -/
theorem no_positive_monotone_trace_normalized :
    IsEmpty (MonotoneSignedTrace (normalizedHeight backtrackingState)
      (-6, 0) (0, 0) 6 1) := by
  rw [normalizedHeight_backtrackingState]
  exact no_positive_monotone_trace_backtrackingHeight

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope
