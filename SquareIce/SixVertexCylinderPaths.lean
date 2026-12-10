import SquareIce.SixVertexCylinderSwitch
import SquareIce.Probability.DCKMOHighHeightCombinatorics

set_option warningAsError true

/-!
# Directed paths of the six-vertex cylinder

Using the pairing of Duminil-Copin, Karrila, Manolescu and Oulamara,
DOI 10.4171/JEMS/1436, Lemma 4.2, we follow directed paths from the ends
of the cylinder. The paths have distinct edges up to the first exit, and
the excess of upward arrows bounds the number of bottom-to-top paths.
-/

open Function Finset
open SquareIce.Environment.Torus.SixVertexBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace

/-- An end of a cylinder edge, at an interior vertex or at the bottom or top. -/
abbrev CylinderHalfEdge (N m : ℕ) := (Fin m × Fin N × CylinderPort) ⊕ (Fin N ⊕ Fin N)

namespace CylinderHalfEdge

variable {N m k : ℕ}

private def portEquiv : CylinderPort ≃ Fin 4 where
  toFun
    | .west => 0 | .north => 1 | .east => 2 | .south => 3
  invFun i := ![CylinderPort.west, .north, .east, .south] i
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype CylinderPort := Fintype.ofEquiv (Fin 4) portEquiv.symm

/-- The lower end of a vertical edge, indexed by the row of faces it crosses. -/
private def lower (j : Fin (m + 2)) (i : Fin N) : CylinderHalfEdge N (m + 1) :=
  Fin.cases (Sum.inr (Sum.inl i)) (fun r => Sum.inl (r, i, .north)) j

/-- The upper end of a vertical edge, indexed by the row of faces it crosses. -/
private def upper (j : Fin (m + 2)) (i : Fin N) : CylinderHalfEdge N (m + 1) :=
  Fin.lastCases (Sum.inr (Sum.inr i)) (fun r => Sum.inl (r, i, .south)) j

/-- The other end of the same edge. -/
def otherEnd : CylinderHalfEdge N (m + 1) → CylinderHalfEdge N (m + 1)
  | .inl (j, i, .west) => .inl (j, prv i, .east)
  | .inl (j, i, .east) => .inl (j, nxt i, .west)
  | .inl (j, i, .north) => upper j.succ i
  | .inl (j, i, .south) => lower j.castSucc i
  | .inr (.inl i) => .inl (0, i, .south)
  | .inr (.inr i) => .inl (Fin.last m, i, .north)

private theorem otherEnd_lower (j : Fin (m + 2)) (i : Fin N) :
    otherEnd (lower j i) = upper j i := by
  induction j using Fin.cases with
  | zero =>
      change .inl (0, i, .south) = upper (0 : Fin (m + 1)).castSucc i
      rw [upper, Fin.lastCases_castSucc]
  | succ j => rfl

private theorem otherEnd_upper (j : Fin (m + 2)) (i : Fin N) :
    otherEnd (upper j i) = lower j i := by
  induction j using Fin.lastCases with
  | last =>
      rw [upper, Fin.lastCases_last]
      change .inl (Fin.last m, i, .north) = lower (Fin.last m).succ i
      rw [lower, Fin.cases_succ]
  | cast j => simp [upper, otherEnd]

theorem otherEnd_involutive : Function.Involutive (otherEnd (N := N) (m := m)) := by
  intro e
  rcases e with ⟨j, i, p⟩ | (i | i)
  · cases p
    · change (Sum.inl (j, nxt (prv i), CylinderPort.west) : CylinderHalfEdge N (m + 1)) = _
      simp only [nxt, prv, Equiv.apply_symm_apply]
    · exact otherEnd_upper j.succ i
    · change (Sum.inl (j, prv (nxt i), CylinderPort.east) : CylinderHalfEdge N (m + 1)) = _
      simp only [nxt, prv, Equiv.symm_apply_apply]
    · change otherEnd (lower j.castSucc i) = _
      rw [otherEnd_lower, upper, Fin.lastCases_castSucc]
  · rfl
  · change upper (Fin.last (m + 1)) i = _
    simp [upper]

/-- The paired edge at an interior vertex. -/
def pairedPort (ω : CylinderSectorConfig N (m + 1) k)
    (j : Fin (m + 1)) (i : Fin N) : CylinderPort → CylinderPort :=
  CylinderPort.mate (ω.2 j (prv i)) (ω.2 j i)
    (decide (i ∈ (ω.1 j.castSucc).1)) (decide (i ∈ (ω.1 j.succ).1))

/-- Follow the paired turn at an interior vertex and stay at a boundary end. -/
def turn (ω : CylinderSectorConfig N (m + 1) k) :
    CylinderHalfEdge N (m + 1) → CylinderHalfEdge N (m + 1)
  | .inl (j, i, p) => .inl (j, i, pairedPort ω j i p)
  | .inr b => .inr b

theorem turn_involutive (ω : CylinderSectorConfig N (m + 1) k) :
    Function.Involutive (turn ω) := by
  rintro (⟨j, i, p⟩ | b)
  · unfold turn pairedPort
    simpa only using congrArg (fun q => (Sum.inl (j, i, q) : CylinderHalfEdge N (m + 1)))
      (CylinderPort.mate_involutive (ω.2 j (prv i)) (ω.2 j i)
        (decide (i ∈ (ω.1 j.castSucc).1)) (decide (i ∈ (ω.1 j.succ).1)) p)
  · rfl

/-- The arrow points away from this end of the edge. -/
def outgoing (ω : CylinderSectorConfig N (m + 1) k) : CylinderHalfEdge N (m + 1) → Bool
  | .inl (j, i, p) => !CylinderPort.incoming (ω.2 j (prv i)) (ω.2 j i)
    (decide (i ∈ (ω.1 j.castSucc).1)) (decide (i ∈ (ω.1 j.succ).1)) p
  | .inr (.inl i) => decide (i ∈ (ω.1 0).1)
  | .inr (.inr i) => !decide (i ∈ (ω.1 (Fin.last (m + 1))).1)

private theorem outgoing_lower (ω : CylinderSectorConfig N (m + 1) k)
    (j : Fin (m + 2)) (i : Fin N) : outgoing ω (lower j i) = decide (i ∈ (ω.1 j).1) := by
  induction j using Fin.cases
  · rfl
  · simp [lower, outgoing, CylinderPort.incoming]

private theorem outgoing_upper (ω : CylinderSectorConfig N (m + 1) k)
    (j : Fin (m + 2)) (i : Fin N) : outgoing ω (upper j i) = !decide (i ∈ (ω.1 j).1) := by
  induction j using Fin.lastCases <;> simp [upper, outgoing, CylinderPort.incoming]

theorem outgoing_otherEnd (ω : CylinderSectorConfig N (m + 1) k)
    (e : CylinderHalfEdge N (m + 1)) : outgoing ω (otherEnd e) = !outgoing ω e := by
  rcases e with ⟨j, i, p⟩ | (i | i)
  · cases p
    · rfl
    · rw [show otherEnd (.inl (j, i, .north)) = upper j.succ i from rfl, outgoing_upper]
      simp [outgoing, CylinderPort.incoming]
    · simp only [otherEnd, outgoing, CylinderPort.incoming, Bool.not_not, nxt, prv,
        Equiv.symm_apply_apply]
    · exact outgoing_lower ω j.castSucc i |>.trans (by simp [outgoing, CylinderPort.incoming])
  · rfl
  · simp [otherEnd, outgoing, CylinderPort.incoming]

private theorem outgoing_turn {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    (j : Fin (m + 1)) (i : Fin N) (p : CylinderPort) :
    outgoing ω (turn ω (.inl (j, i, p))) = !outgoing ω (.inl (j, i, p)) := by
  simp only [turn, pairedPort, outgoing, Bool.not_not]
  rw [CylinderPort.incoming_mate ((inDegree_eq_two_iff ..).2 (hω j i))]
  simp

/-- Traverse an edge and then follow its paired turn. On the boundary the
turn fixes the end, so iteration can be stopped at the first exit. -/
def follow (ω : CylinderSectorConfig N (m + 1) k) : Equiv.Perm (CylinderHalfEdge N (m + 1)) :=
  (Function.Involutive.toPerm otherEnd otherEnd_involutive).trans (Function.Involutive.toPerm (turn ω) (turn_involutive ω))

private theorem follow_apply (ω : CylinderSectorConfig N (m + 1) k) (e : CylinderHalfEdge N (m + 1)) :
    follow ω e = turn ω (otherEnd e) := rfl

private theorem outgoing_follow {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : outgoing ω e = true) :
    outgoing ω (follow ω e) = !(follow ω e).isRight := by
  rw [follow_apply]
  have ho := outgoing_otherEnd ω e
  rw [he] at ho
  rcases hn : otherEnd e with ⟨j, i, p⟩ | b
  · rw [outgoing_turn hω j i p]
    simp [hn, turn] at ho ⊢
    exact ho
  · simpa [hn, turn] using ho

/-- The starting points of oriented paths are the outgoing boundary ends. -/
def IsStart (ω : CylinderSectorConfig N (m + 1) k) (e : CylinderHalfEdge N (m + 1)) : Prop :=
  e.isRight = true ∧ outgoing ω e = true

private theorem exists_exit_index {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) :
    ∃ n, outgoing ω ((follow ω)^[n] e) = false := by
  by_contra! h
  let d := orderOf (follow ω)
  have hd : 0 < d := orderOf_pos _
  have hreturn : (follow ω)^[d] e = e := by
    change ((follow ω) ^ d) e = e
    rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [hn, Function.iterate_succ_apply'] at hreturn
  have hnout : outgoing ω ((follow ω)^[n] e) = true := Bool.eq_true_of_not_eq_false (h n)
  have ht := outgoing_follow hω hnout
  rw [hreturn, he.1, he.2] at ht
  contradiction

/-- The first step at which this path reaches a boundary end pointing inwards. -/
noncomputable def exitIndex {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) : ℕ :=
  Nat.find (exists_exit_index hω he)

theorem outgoing_iterate_before_exit {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) {n : ℕ} (hn : n < exitIndex hω he) :
    outgoing ω ((follow ω)^[n] e) = true :=
  Bool.eq_true_of_not_eq_false (Nat.find_min (exists_exit_index hω he) hn)

theorem exitIndex_pos {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) : 0 < exitIndex hω he := by
  have h := Nat.find_spec (exists_exit_index hω he)
  change outgoing ω ((follow ω)^[exitIndex hω he] e) = false at h
  by_contra! hz
  rw [show exitIndex hω he = 0 by omega] at h
  simp [he.2] at h

/-- The boundary end reached by an oriented path. -/
noncomputable def exitEnd {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) : CylinderHalfEdge N (m + 1) :=
  (follow ω)^[exitIndex hω he] e

theorem outgoing_exitEnd {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) :
    outgoing ω (exitEnd hω he) = false := Nat.find_spec (exists_exit_index hω he)

theorem exitEnd_isRight {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) : (exitEnd hω he).isRight = true := by
  have hpos := exitIndex_pos hω he
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hstep : exitEnd hω he = follow ω ((follow ω)^[n] e) := by
    rw [exitEnd, hn, Function.iterate_succ_apply']
  have hout : outgoing ω ((follow ω)^[n] e) = true :=
    outgoing_iterate_before_exit hω he (by omega)
  have ht := outgoing_follow hω hout
  rw [← hstep, outgoing_exitEnd] at ht
  exact Bool.eq_true_of_not_eq_false (by intro h; simp [h] at ht)

private theorem not_start_iterate {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) {n : ℕ}
    (hn : 0 < n) (hle : n ≤ exitIndex hω he) : ¬ IsStart ω ((follow ω)^[n] e) := by
  cases n with
  | zero => omega
  | succ n =>
      have ho := outgoing_iterate_before_exit hω he (show n < exitIndex hω he by omega)
      rw [Function.iterate_succ_apply']
      intro hs
      have ht := outgoing_follow hω ho
      rw [hs.1, hs.2] at ht
      contradiction

/-- Distinct paths from the boundary have no common edge, and each such path
has no repeated edge. The outgoing end identifies the traversed edge. -/
theorem iterate_injective_until_exit {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e f : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) (hf : IsStart ω f)
    {i j : ℕ} (hi : i ≤ exitIndex hω he) (hj : j ≤ exitIndex hω hf)
    (h : (follow ω)^[i] e = (follow ω)^[j] f) : e = f ∧ i = j := by
  have hle {a b : CylinderHalfEdge N (m + 1)} {p q : ℕ}
      (ha : IsStart ω a) (hb : IsStart ω b) (hpq : p ≤ q) (hq : q ≤ exitIndex hω hb)
      (heq : (follow ω)^[p] a = (follow ω)^[q] b) : a = b ∧ p = q := by
    have hsplit : p + (q - p) = q := by omega
    rw [← hsplit, Function.iterate_add_apply] at heq
    have hcancel := ((follow ω).injective.iterate p) heq
    by_cases hp : p = q
    · subst q
      exact ⟨by simpa using hcancel, rfl⟩
    · have hnot := not_start_iterate hω hb (n := q - p) (by omega) (by omega)
      exact (hnot (hcancel ▸ ha)).elim
  rcases le_total i j with hij | hji
  · exact hle he hf hij hj h
  · obtain ⟨h₁, h₂⟩ := hle hf he hji hi h.symm
    exact ⟨h₁.symm, h₂.symm⟩

private theorem card_outgoing (ω : CylinderSectorConfig N (m + 1) k) :
    Fintype.card {e : CylinderHalfEdge N (m + 1) // outgoing ω e = true} = N * (2 * m + 3) := by
  let p (e : CylinderHalfEdge N (m + 1)) := outgoing ω e = true
  let flip : Subtype p ≃ {e // ¬ p e} :=
    Equiv.subtypeEquiv (Function.Involutive.toPerm otherEnd otherEnd_involutive) (by
      intro e
      change outgoing ω e = true ↔ ¬ (outgoing ω (otherEnd e) = true)
      rw [outgoing_otherEnd]
      cases outgoing ω e <;> decide)
  have he := Fintype.card_congr flip
  have ht := Fintype.card_congr (Equiv.sumCompl p)
  have hp : Fintype.card CylinderPort = 4 := by simpa using Fintype.card_congr portEquiv
  rw [Fintype.card_sum, ← he] at ht
  simp only [CylinderHalfEdge, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hp] at ht
  change Fintype.card (Subtype p) = _
  nlinarith

/-- The total length of distinct paths from the boundary is bounded by the
number of cylinder edges, hence by twice its number of faces. -/
theorem sum_exitIndex_le {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {ι : Type*} [Fintype ι] (e : ι → CylinderHalfEdge N (m + 1))
    (he : ∀ i, IsStart ω (e i)) (hinj : Function.Injective e) :
    (∑ i, exitIndex hω (he i)) ≤ 2 * (m + 2) * N := by
  let index := Sigma (fun i => Fin (exitIndex hω (he i)))
  let f (i : index) : {e : CylinderHalfEdge N (m + 1) // outgoing ω e = true} :=
    ⟨(follow ω)^[i.2.val] (e i.1), outgoing_iterate_before_exit hω (he i.1) i.2.isLt⟩
  have hf : Function.Injective f := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ heq
    obtain ⟨hi, hj⟩ := iterate_injective_until_exit hω (he i) (he i') j.isLt.le j'.isLt.le
      (congrArg Subtype.val heq)
    have hi' := hinj hi
    subst i'
    exact congrArg (Sigma.mk i) (Fin.ext hj)
  have h := Fintype.card_le_of_injective f hf
  rw [card_outgoing] at h
  change Fintype.card (Σ i, Fin (exitIndex hω (he i))) ≤ _ at h
  simp only [Fintype.card_sigma, Fintype.card_fin] at h
  exact h.trans (by nlinarith)

/-- The boundary endpoints with arrows pointing into the cylinder. -/
abbrev BoundaryStarts (ω : CylinderSectorConfig N (m + 1) k) :=
  ↥(ω.1 0).1 ⊕ ↥((ω.1 (Fin.last (m + 1))).1ᶜ)

/-- The boundary endpoints with arrows pointing out of the cylinder. -/
abbrev BoundaryExits (ω : CylinderSectorConfig N (m + 1) k) :=
  ↥((ω.1 0).1ᶜ) ⊕ ↥(ω.1 (Fin.last (m + 1))).1

/-- The half-edge of a boundary starting point. -/
def startHalfEdge (ω : CylinderSectorConfig N (m + 1) k) :
    BoundaryStarts ω → CylinderHalfEdge N (m + 1)
  | .inl i => .inr (.inl i.val)
  | .inr i => .inr (.inr i.val)

theorem startHalfEdge_isStart (ω : CylinderSectorConfig N (m + 1) k) (b : BoundaryStarts ω) :
    IsStart ω (startHalfEdge ω b) := by
  rcases b with i | i
  · exact ⟨rfl, decide_eq_true i.property⟩
  · refine ⟨rfl, ?_⟩
    change (!decide (i.val ∈ (ω.1 (Fin.last (m + 1))).1)) = true
    simp [Finset.mem_compl.mp i.property]

theorem startHalfEdge_injective (ω : CylinderSectorConfig N (m + 1) k) :
    Function.Injective (startHalfEdge ω) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (Sum.inr.inj h)))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (Sum.inr.inj h)))

/-- The half-edge of a boundary exit. -/
def exitHalfEdge (ω : CylinderSectorConfig N (m + 1) k) :
    BoundaryExits ω → CylinderHalfEdge N (m + 1)
  | .inl i => .inr (.inl i.val)
  | .inr i => .inr (.inr i.val)

private theorem exists_exitHalfEdge {ω : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) (b : BoundaryStarts ω) :
    ∃ c : BoundaryExits ω, exitHalfEdge ω c = exitEnd hω (startHalfEdge_isStart ω b) := by
  have hright := exitEnd_isRight hω (startHalfEdge_isStart ω b)
  have hout := outgoing_exitEnd hω (startHalfEdge_isStart ω b)
  rcases he : exitEnd hω (startHalfEdge_isStart ω b) with v | (i | i)
  · simp [he] at hright
  · exact ⟨.inl ⟨i, by simpa [he, outgoing] using hout⟩, rfl⟩
  · exact ⟨.inr ⟨i, by simpa [he, outgoing] using hout⟩, rfl⟩

/-- The boundary paths pair every starting point with a unique exit. -/
noncomputable def exitMatching {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule) :
    BoundaryStarts ω ≃ BoundaryExits ω := by
  let f (b : BoundaryStarts ω) := Classical.choose (exists_exitHalfEdge hω b)
  have hf : Function.Injective f := by
    intro a b he
    apply startHalfEdge_injective ω
    apply (iterate_injective_until_exit hω (startHalfEdge_isStart ω a)
      (startHalfEdge_isStart ω b) le_rfl le_rfl ?_).1
    change exitEnd hω (startHalfEdge_isStart ω a) = exitEnd hω (startHalfEdge_isStart ω b)
    exact (Classical.choose_spec (exists_exitHalfEdge hω a)).symm.trans
      ((congrArg (exitHalfEdge ω) he).trans (Classical.choose_spec (exists_exitHalfEdge hω b)))
  have hcard : Fintype.card (BoundaryStarts ω) = Fintype.card (BoundaryExits ω) := by
    simp only [BoundaryStarts, BoundaryExits, Fintype.card_sum, Fintype.card_coe,
      Finset.card_compl, Fintype.card_fin, (ω.1 0).2, (ω.1 (Fin.last (m + 1))).2]
    omega
  exact Equiv.ofBijective f ⟨hf, (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩ |>.2⟩

theorem exitHalfEdge_exitMatching {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    (b : BoundaryStarts ω) :
    exitHalfEdge ω (exitMatching hω b) = exitEnd hω (startHalfEdge_isStart ω b) :=
  Classical.choose_spec (exists_exitHalfEdge hω b)

/-- The bottom-to-top paths, indexed by their starting columns. -/
noncomputable def upwardPaths {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule) :
    Finset ↥(ω.1 0).1 :=
  Finset.univ.filter (fun i => (exitMatching hω (.inl i)).isRight)

/-- The top-to-bottom paths, indexed by their starting columns. -/
noncomputable def downwardPaths {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule) :
    Finset ↥((ω.1 (Fin.last (m + 1))).1ᶜ) :=
  Finset.univ.filter (fun i => (exitMatching hω (.inr i)).isLeft)

/-- The excess of upward through paths is exactly the excess of upward arrows
in one row of faces. Paths returning to their entry side cancel. -/
theorem card_upwardPaths_sub_card_downwardPaths {ω : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) :
    ((upwardPaths hω).card : ℤ) - ((downwardPaths hω).card : ℤ) = 2 * k - N := by
  let leftIndicator {α β : Type} (s : α ⊕ β) : ℤ := if s.isLeft then 1 else 0
  have hstart : (∑ b : BoundaryStarts ω, leftIndicator b) = k := by
    rw [Fintype.sum_sum_type]
    simp [leftIndicator, (ω.1 0).2]
  have hexit : (∑ b : BoundaryExits ω, leftIndicator b) = ((N - k : ℕ) : ℤ) := by
    rw [Fintype.sum_sum_type]
    simp [leftIndicator, Finset.card_compl, (ω.1 0).2]
  have hmatch : (∑ b : BoundaryStarts ω, leftIndicator (exitMatching hω b)) =
      ∑ b : BoundaryExits ω, leftIndicator b := (exitMatching hω).sum_comp _
  have hdiff (b : BoundaryStarts ω) : leftIndicator b - leftIndicator (exitMatching hω b) =
      match b with
      | .inl i => if (exitMatching hω (.inl i)).isRight then 1 else 0
      | .inr i => -(if (exitMatching hω (.inr i)).isLeft then 1 else 0) := by
    rcases b with i | i
    · rcases he : exitMatching hω (.inl i) with a | a <;> norm_num [leftIndicator, he]
    · simp [leftIndicator]
  have htotal := Finset.sum_congr (s₁ := Finset.univ) rfl fun b _ => hdiff b
  rw [Finset.sum_sub_distrib, hstart, hmatch, hexit, Fintype.sum_sum_type] at htotal
  simp only [Finset.sum_neg_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at htotal
  change (k : ℤ) - ((N - k : ℕ) : ℤ) =
    ((upwardPaths hω).card : ℤ) + -((downwardPaths hω).card : ℤ) at htotal
  have hk : k ≤ N := by simpa [(ω.1 0).2] using Finset.card_le_univ (ω.1 0).1
  omega

/-- At least the excess of upward arrows belongs to bottom-to-top paths. -/
theorem le_card_upwardPaths {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule) :
    2 * k - N ≤ (upwardPaths hω).card := by
  have := card_upwardPaths_sub_card_downwardPaths hω
  omega

/-- The traversed edges of a path, represented by either end of each edge. -/
def touches {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) (p : CylinderHalfEdge N (m + 1)) : Prop :=
  ∃ n < exitIndex hω he, let q := (follow ω)^[n] e; p = q ∨ p = otherEnd q

private theorem touches_otherEnd {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) (p : CylinderHalfEdge N (m + 1)) :
    touches hω he (otherEnd p) ↔ touches hω he p := by
  have step (p : CylinderHalfEdge N (m + 1)) : touches hω he p → touches hω he (otherEnd p) := by
    rintro ⟨n, hn, h | h⟩
    · exact ⟨n, hn, Or.inr (congrArg otherEnd h)⟩
    · exact ⟨n, hn, Or.inl ((congrArg otherEnd h).trans (otherEnd_involutive _))⟩
  exact ⟨fun h => otherEnd_involutive p ▸ step _ h, step p⟩

private theorem touches_turn {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) (p : CylinderHalfEdge N (m + 1)) :
    touches hω he (turn ω p) ↔ touches hω he p := by
  have step (p : CylinderHalfEdge N (m + 1)) : touches hω he p → touches hω he (turn ω p) := by
    rcases p with v | v
    · rintro ⟨n, hn, h | h⟩
      · cases n with
        | zero => have ht := congrArg Sum.isRight h; simp [he.1] at ht
        | succ n =>
            rw [Function.iterate_succ_apply', follow_apply] at h
            exact ⟨n, by omega, Or.inr ((congrArg (turn ω) h).trans (turn_involutive ω _))⟩
      · have hnext : (follow ω)^[n + 1] e = turn ω (.inl v) := by
          rw [Function.iterate_succ_apply', follow_apply, ← h]
        have hn' : n + 1 < exitIndex hω he := by
          by_contra! hge
          have heq : n + 1 = exitIndex hω he := by omega
          rw [heq, ← exitEnd] at hnext
          have hr := exitEnd_isRight hω he
          rw [hnext] at hr
          obtain ⟨j, i, p⟩ := v
          simp [turn] at hr
        exact ⟨n + 1, hn', Or.inl hnext.symm⟩
    · exact id
  exact ⟨fun h => turn_involutive ω p ▸ step _ h, step p⟩

/-- The actual vertical and horizontal edges traversed before exiting. -/
noncomputable def pathEdges {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) : CylinderEdgeSet N (m + 1) := by
  classical
  exact ⟨fun j => Finset.univ.filter (fun i => touches hω he (lower j i)),
    fun j => Finset.univ.filter (fun i => touches hω he (.inl (j, i, .east)))⟩

theorem selected_pathEdges_iff {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) (j : Fin (m + 1))
    (i : Fin N) (p : CylinderPort) :
    (pathEdges hω he).selected j i p = true ↔ touches hω he (.inl (j, i, p)) := by
  cases p <;> simp only [CylinderEdgeSet.selected]
  all_goals
    refine decide_eq_true_iff.trans ?_
    simp only [pathEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  · exact touches_otherEnd hω he (.inl (j, i, .west))
  · rfl
  · exact touches_otherEnd hω he (.inl (j, i, .south))

/-- Each traversed path is closed under the paired turns at interior vertices,
so reversing the path preserves the ice rule. -/
theorem pathEdges_paired {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) : (pathEdges hω he).Paired ω := by
  intro j i p
  apply Bool.eq_iff_iff.mpr
  rw [selected_pathEdges_iff, selected_pathEdges_iff]
  exact touches_turn hω he (.inl (j, i, p))

/-- A boundary path meets the boundary only at its start and its exit. -/
theorem touches_boundary_iff {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) (b : Fin N ⊕ Fin N) :
    touches hω he (.inr b) ↔ .inr b = e ∨ .inr b = exitEnd hω he := by
  constructor
  · rintro ⟨n, hn, h | h⟩
    · cases n with
      | zero => exact Or.inl h
      | succ n =>
        have hstart : IsStart ω (.inr b) :=
          ⟨rfl, h ▸ outgoing_iterate_before_exit hω he hn⟩
        exact (not_start_iterate hω he (by omega) hn.le (h ▸ hstart)).elim
    · have hnext : (follow ω)^[n + 1] e = .inr b := by
        rw [Function.iterate_succ_apply', follow_apply, ← h]
        rfl
      have hno : outgoing ω ((follow ω)^[n + 1] e) = false := by
        rw [hnext, h, outgoing_otherEnd, outgoing_iterate_before_exit hω he hn]
        rfl
      have hle := Nat.find_min' (exists_exit_index hω he) hno
      change exitIndex hω he ≤ n + 1 at hle
      have heq : exitIndex hω he = n + 1 := by omega
      exact Or.inr (by rw [exitEnd, heq, hnext])
  · rintro (h | h)
    · exact ⟨0, exitIndex_pos hω he, Or.inl h⟩
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (exitIndex_pos hω he).ne'
      have hnext := h
      rw [exitEnd, hn, Function.iterate_succ_apply', follow_apply] at hnext
      have hv := congrArg (turn ω) hnext
      change .inr b = turn ω (turn ω (otherEnd ((follow ω)^[n] e))) at hv
      rw [turn_involutive] at hv
      exact ⟨n, by omega, Or.inr hv⟩

theorem mem_pathEdges_vert_zero_iff {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) (i : Fin N) :
    i ∈ (pathEdges hω he).vert 0 ↔ .inr (.inl i) = e ∨ .inr (.inl i) = exitEnd hω he := by
  simp only [pathEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  exact touches_boundary_iff hω he (.inl i)

theorem mem_pathEdges_vert_last_iff {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) (i : Fin N) :
    i ∈ (pathEdges hω he).vert (Fin.last (m + 1)) ↔
      .inr (.inr i) = e ∨ .inr (.inr i) = exitEnd hω he := by
  simp only [pathEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← touches_otherEnd hω he, otherEnd_lower, upper, Fin.lastCases_last]
  exact touches_boundary_iff hω he (.inr i)

/-- A bottom-to-top path uses exactly its entry edge in the bottom row. -/
theorem pathEdges_vert_zero_of_upward {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    (i : (ω.1 0).1) (hi : i ∈ upwardPaths hω) :
    (pathEdges hω (startHalfEdge_isStart ω (.inl i))).vert 0 = {i.val} := by
  have htop : (exitMatching hω (.inl i)).isRight = true := (Finset.mem_filter.mp hi).2
  ext a
  rw [mem_pathEdges_vert_zero_iff, ← exitHalfEdge_exitMatching]
  rcases h : exitMatching hω (.inl i) with b | b
  · simp [h] at htop
  · simp [startHalfEdge, exitHalfEdge]

/-- Reversing a bottom-to-top path lowers the up-arrow count by one. -/
theorem card_reverseVert_zero_of_upward {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    (i : (ω.1 0).1) (hi : i ∈ upwardPaths hω) :
    ((pathEdges hω (startHalfEdge_isStart ω (.inl i))).reverseVert ω 0).card = k - 1 := by
  have hc := (pathEdges hω (startHalfEdge_isStart ω (.inl i))).card_reverseVert ω 0
  rw [pathEdges_vert_zero_of_upward hω i hi] at hc
  have hempty : {i.val} \ (ω.1 0).1 = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr i.property)
  simp [Finset.singleton_inter_of_mem i.property, hempty] at hc
  omega

/-- All paths joining opposite ends of the cylinder, distinguished by direction. -/
abbrev ThroughPaths {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule) :=
  ↥(upwardPaths hω) ⊕ ↥(downwardPaths hω)

/-- The column of a through path at the bottom of the cylinder. -/
noncomputable def bottomColumn {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule) :
    ThroughPaths hω → Fin N
  | .inl i => i.val.val
  | .inr i => (exitMatching hω (.inr i.val)).elim Subtype.val Subtype.val

private theorem downward_exit_at_bottom {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    (i : downwardPaths hω) : ∃ a, exitMatching hω (.inr i.val) = .inl a := by
  have hi := (Finset.mem_filter.mp i.property).2
  rcases he : exitMatching hω (.inr i.val) with a | a
  · exact ⟨a, rfl⟩
  · simp [he] at hi

private theorem bottomColumn_injective {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule) :
    Function.Injective (bottomColumn hω) := by
  have hdown {i : downwardPaths hω} : bottomColumn hω (.inr i) ∉ (ω.1 0).1 := by
    obtain ⟨a, ha⟩ := downward_exit_at_bottom hω i
    simpa [bottomColumn, ha] using (Finset.mem_compl.mp a.property)
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (Subtype.ext (Subtype.ext h))
  · exact ((hdown (i := b)) (h ▸ a.val.property)).elim
  · exact ((hdown (i := a)) (h.symm ▸ b.val.property)).elim
  · obtain ⟨c, hc⟩ := downward_exit_at_bottom hω a
    obtain ⟨d, hd⟩ := downward_exit_at_bottom hω b
    have he : c.val = d.val := by simpa [bottomColumn, hc, hd] using h
    have he' : exitMatching hω (.inr a.val) = exitMatching hω (.inr b.val) :=
      hc.trans ((congrArg Sum.inl (Subtype.ext he)).trans hd.symm)
    exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj ((exitMatching hω).injective he')))

/-- The contribution of the path to the upward excess. -/
def throughSign {ω : CylinderSectorConfig N (m + 1) k} {hω : ω.IceRule} : ThroughPaths hω → ℤ
  | .inl _ => 1
  | .inr _ => -1

/-- The boundary starting point of a through path. -/
def throughStart {ω : CylinderSectorConfig N (m + 1) k} {hω : ω.IceRule} :
    ThroughPaths hω → BoundaryStarts ω
  | .inl i => .inl i.val
  | .inr i => .inr i.val

private theorem throughStart_injective {ω : CylinderSectorConfig N (m + 1) k} {hω : ω.IceRule} :
    Function.Injective (throughStart (hω := hω)) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))

/-- The number of edges in a through path. -/
noncomputable def throughLength {ω : CylinderSectorConfig N (m + 1) k} {hω : ω.IceRule}
    (p : ThroughPaths hω) : ℕ := exitIndex hω (startHalfEdge_isStart ω (throughStart p))

/-- On the actual tilted cylinder, we can choose two short upward paths whose
bottom interval contains half the excess of upward through paths. The
interval includes the first path and excludes the second path. -/
theorem exists_short_balancing_cylinder_paths {ω : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) {L : ℕ} (hL : 0 < L) (hflux : (2 * k : ℤ) - N = 2 * L) :
    ∃ a b : ThroughPaths hω, a.isLeft = true ∧ b.isLeft = true ∧
      bottomColumn hω a < bottomColumn hω b ∧
      (∑ p : ThroughPaths hω, if bottomColumn hω a ≤ bottomColumn hω p ∧
        bottomColumn hω p < bottomColumn hω b then throughSign p else 0) = L ∧
      L * (throughLength a + throughLength b) ≤ 2 * (m + 2) * N := by
  classical
  let cols := Finset.univ.image (bottomColumn hω)
  let g (p : ThroughPaths hω) : cols :=
    ⟨bottomColumn hω p, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h => bottomColumn_injective hω (congrArg Subtype.val h), ?_⟩
    intro x
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp x.property
    exact ⟨p, Subtype.ext hp⟩
  let e := Equiv.ofBijective g hg
  let f := (cols.orderIsoOfFin rfl).toEquiv.trans e.symm
  have hcol (i : Fin cols.card) : bottomColumn hω (f i) = (cols.orderIsoOfFin rfl i).val :=
    congrArg Subtype.val (e.apply_symm_apply (cols.orderIsoOfFin rfl i))
  have hmono : StrictMono (fun i => bottomColumn hω (f i)) := by
    intro i j hij
    change bottomColumn hω (f i) < bottomColumn hω (f j)
    rw [hcol, hcol]
    exact (cols.orderIsoOfFin rfl).strictMono hij
  let v (i : ℕ) := if hi : i < cols.card then throughSign (f ⟨i, hi⟩) else 0
  have hv (i : Fin cols.card) : v i.val = throughSign (f i) := dif_pos i.isLt
  have hsign (i : ℕ) (hi : i < cols.card) : v i = -1 ∨ v i = 1 := by
    rw [show v i = throughSign (f ⟨i, hi⟩) from dif_pos hi]
    cases f ⟨i, hi⟩ <;> simp [throughSign]
  have htotal : (∑ i ∈ Finset.range cols.card, v i) = (L + L : ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hv]
    rw [f.sum_comp, Fintype.sum_sum_type]
    simp only [throughSign, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_one, mul_neg]
    have := card_upwardPaths_sub_card_downwardPaths hω
    omega
  let path (i : Fin cols.card) : List (CylinderHalfEdge N (m + 1)) :=
    List.ofFn (fun j : Fin (throughLength (f i)) =>
      (follow ω)^[j.val] (startHalfEdge ω (throughStart (f i))))
  have hpath (i : Fin cols.card) : (path i).length = throughLength (f i) := List.length_ofFn
  have hlen : (∑ i, (path i).length) ≤ 2 * (m + 2) * N := by
    simp only [hpath]
    rw [f.sum_comp]
    exact sum_exitIndex_le hω (fun p => startHalfEdge ω (throughStart p))
      (fun p => startHalfEdge_isStart ω (throughStart p))
      ((startHalfEdge_injective ω).comp throughStart_injective)
  obtain ⟨i, j, hij, hvi, hvj, hsum, hbound⟩ :=
    SquareIce.DCKMOHighHeightCombinatorics.exists_short_balancing_pair hL v hsign htotal path hlen
  have hup (i : Fin cols.card) (hi : v i.val = 1) : (f i).isLeft = true := by
    have hs := (hv i).symm.trans hi
    revert hs
    cases f i <;> norm_num [throughSign]
  refine ⟨f i, f j, hup i hvi, hup j hvj, hmono hij, ?_, by simpa only [hpath] using hbound⟩
  let w (n : ℕ) := if i.val ≤ n ∧ n < j.val then v n else 0
  calc
    _ = ∑ q : Fin cols.card, w q.val := by
      rw [← f.sum_comp]
      exact Finset.sum_congr rfl fun q _ => by
        simp only [hmono.le_iff_le, hmono.lt_iff_lt, Fin.le_def, Fin.lt_def, w, hv]
    _ = ∑ n ∈ Finset.Ico i.val j.val, v n := by
      rw [Fin.sum_univ_eq_sum_range w, ← Finset.sum_filter]
      congr 1
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    _ = L := hsum

private def orderedSides {α : Type*} (positive : Bool) (left right : α) : α × α :=
  if positive then (left, right) else (right, left)

private def localSideValues {α : Type*} (l r d u : Bool) (sw nw se ne : α) : CylinderPort → α × α
  | .west => orderedSides l nw sw
  | .east => orderedSides r ne se
  | .south => orderedSides d sw se
  | .north => orderedSides u nw ne

private theorem localSideValues_mate {α : Type*} {l r d u : Bool} (sw nw se ne : α)
    (h : inDegree l r d u = 2)
    (hne : CylinderPort.mate l r d u .west = .north → ne = sw)
    (hnw : CylinderPort.mate l r d u .west = .south → nw = se) (p : CylinderPort) :
    localSideValues l r d u sw nw se ne (CylinderPort.mate l r d u p) =
      localSideValues l r d u sw nw se ne p := by
  cases l <;> cases r <;> cases d <;> cases u <;> cases p <;>
    simp_all [inDegree, CylinderPort.mate, CylinderPort.incoming, CylinderPort.leftTurn,
      CylinderPort.rightTurn, localSideValues, orderedSides]

/-- Values on the faces to the left and right of the oriented edge. -/
def edgeSideValues {α : Type*} (ω : CylinderSectorConfig N (m + 1) k)
    (F : Fin N → Fin (m + 2) → α) : CylinderHalfEdge N (m + 1) → α × α
  | .inl (j, i, p) => localSideValues (ω.2 j (prv i)) (ω.2 j i)
      (decide (i ∈ (ω.1 j.castSucc).1)) (decide (i ∈ (ω.1 j.succ).1))
      (F i j.castSucc) (F i j.succ) (F (nxt i) j.castSucc) (F (nxt i) j.succ) p
  | .inr (.inl i) => orderedSides (decide (i ∈ (ω.1 0).1)) (F i 0) (F (nxt i) 0)
  | .inr (.inr i) => orderedSides (decide (i ∈ (ω.1 (Fin.last (m + 1))).1))
      (F i (Fin.last (m + 1))) (F (nxt i) (Fin.last (m + 1)))

private theorem edgeSideValues_lower {α : Type*} (ω : CylinderSectorConfig N (m + 1) k)
    (F : Fin N → Fin (m + 2) → α) (j : Fin (m + 2)) (i : Fin N) :
    edgeSideValues ω F (lower j i) = orderedSides (decide (i ∈ (ω.1 j).1)) (F i j) (F (nxt i) j) := by
  induction j using Fin.cases <;> rfl

private theorem edgeSideValues_upper {α : Type*} (ω : CylinderSectorConfig N (m + 1) k)
    (F : Fin N → Fin (m + 2) → α) (j : Fin (m + 2)) (i : Fin N) :
    edgeSideValues ω F (upper j i) = orderedSides (decide (i ∈ (ω.1 j).1)) (F i j) (F (nxt i) j) := by
  induction j using Fin.lastCases <;> simp only [upper, Fin.lastCases_last, Fin.lastCases_castSucc,
    edgeSideValues, localSideValues]

theorem edgeSideValues_otherEnd {α : Type*} (ω : CylinderSectorConfig N (m + 1) k)
    (F : Fin N → Fin (m + 2) → α) (e : CylinderHalfEdge N (m + 1)) :
    edgeSideValues ω F (otherEnd e) = edgeSideValues ω F e := by
  rcases e with ⟨j, i, p⟩ | (i | i)
  · cases p
    · simp only [otherEnd, edgeSideValues, localSideValues, nxt, prv, Equiv.apply_symm_apply]
    · exact edgeSideValues_upper ω F j.succ i
    · simp only [otherEnd, edgeSideValues, localSideValues, nxt, prv, Equiv.symm_apply_apply]
    · exact edgeSideValues_lower ω F j.castSucc i
  · rfl
  · rfl

/-- At a turning pair, the two distinct faces on one side of the turn carry
an equal value. The two edges share the face on the other side. -/
def SideValuesAgree {α : Type*} (ω : CylinderSectorConfig N (m + 1) k)
    (F : Fin N → Fin (m + 2) → α) : Prop :=
  ∀ j i, (pairedPort ω j i .west = .north → F (nxt i) j.succ = F i j.castSucc) ∧
    (pairedPort ω j i .west = .south → F i j.succ = F (nxt i) j.castSucc)

theorem edgeSideValues_turn {α : Type*} {ω : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) {F : Fin N → Fin (m + 2) → α} (hF : SideValuesAgree ω F)
    (e : CylinderHalfEdge N (m + 1)) : edgeSideValues ω F (turn ω e) = edgeSideValues ω F e := by
  rcases e with ⟨j, i, p⟩ | b
  · exact localSideValues_mate _ _ _ _ ((inDegree_eq_two_iff ..).2 (hω j i))
      (hF j i).1 (hF j i).2 p
  · rfl

private theorem edgeSideValues_iterate {α : Type*} {ω : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) {F : Fin N → Fin (m + 2) → α} (hF : SideValuesAgree ω F)
    (e : CylinderHalfEdge N (m + 1)) (n : ℕ) :
    edgeSideValues ω F ((follow ω)^[n] e) = edgeSideValues ω F e := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', follow_apply, edgeSideValues_turn hω hF, edgeSideValues_otherEnd]
      exact ih

/-- Two values attached to the sides of a path are preserved from its entry
to each of its edges. -/
theorem edgeSideValues_eq_of_touches {α : Type*} {ω : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) {F : Fin N → Fin (m + 2) → α} (hF : SideValuesAgree ω F)
    {e p : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) (hp : touches hω he p) :
    edgeSideValues ω F p = edgeSideValues ω F e := by
  obtain ⟨n, _, hn | hn⟩ := hp
  · exact hn ▸ edgeSideValues_iterate hω hF e n
  · rw [hn, edgeSideValues_otherEnd, edgeSideValues_iterate hω hF]

/-- The side values at the exit of a boundary path equal those at its entry. -/
theorem edgeSideValues_exitMatching {α : Type*} {ω : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) {F : Fin N → Fin (m + 2) → α} (hF : SideValuesAgree ω F)
    (e : BoundaryStarts ω) :
    edgeSideValues ω F (exitHalfEdge ω (exitMatching hω e)) = edgeSideValues ω F (startHalfEdge ω e) := by
  rw [exitHalfEdge_exitMatching, exitEnd, edgeSideValues_iterate hω hF]

/-- Select an edge using the values on its two sides. -/
noncomputable def sideValueEdges {α : Type*} (ω : CylinderSectorConfig N (m + 1) k)
    (F : Fin N → Fin (m + 2) → α) (P : α × α → Prop) : CylinderEdgeSet N (m + 1) := by
  classical
  exact ⟨fun j => Finset.univ.filter (fun i => P (edgeSideValues ω F (lower j i))),
    fun j => Finset.univ.filter (fun i => P (edgeSideValues ω F (.inl (j, i, .east))))⟩

private theorem selected_sideValueEdges {α : Type*} (ω : CylinderSectorConfig N (m + 1) k)
    (F : Fin N → Fin (m + 2) → α) (P : α × α → Prop) (j : Fin (m + 1))
    (i : Fin N) (p : CylinderPort) : (sideValueEdges ω F P).selected j i p = true ↔
      P (edgeSideValues ω F (.inl (j, i, p))) := by
  cases p <;> simp only [CylinderEdgeSet.selected]
  all_goals
    refine decide_eq_true_iff.trans ?_
    simp only [sideValueEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  · exact Iff.of_eq (congrArg P (edgeSideValues_otherEnd ω F (.inl (j, i, .west))))
  · rfl
  · exact Iff.of_eq (congrArg P (edgeSideValues_otherEnd ω F (.inl (j, i, .south))))

/-- Selecting a boundary path by its side values selects all of its edges. -/
theorem pathEdges_subset_sideValueEdges {α : Type*} {ω : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) {F : Fin N → Fin (m + 2) → α} (hF : SideValuesAgree ω F)
    (P : α × α → Prop) (b : BoundaryStarts ω) (hb : P (edgeSideValues ω F (startHalfEdge ω b))) :
    (∀ j, (pathEdges hω (startHalfEdge_isStart ω b)).vert j ⊆ (sideValueEdges ω F P).vert j) ∧
    (∀ j, (pathEdges hω (startHalfEdge_isStart ω b)).horiz j ⊆ (sideValueEdges ω F P).horiz j) := by
  constructor
  · intro j i hi
    simp only [pathEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simpa only [sideValueEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      edgeSideValues_eq_of_touches hω hF (startHalfEdge_isStart ω b) hi] using hb
  · intro j i hi
    simp only [pathEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simpa only [sideValueEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      edgeSideValues_eq_of_touches hω hF (startHalfEdge_isStart ω b) hi] using hb

/-- Selection by the two side values is preserved by the paired turns. -/
theorem sideValueEdges_paired {α : Type*} {ω : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) {F : Fin N → Fin (m + 2) → α} (hF : SideValuesAgree ω F) (P : α × α → Prop) :
    (sideValueEdges ω F P).Paired ω := by
  intro j i p
  apply Bool.eq_iff_iff.mpr
  rw [selected_sideValueEdges, selected_sideValueEdges]
  exact Iff.of_eq (congrArg P (edgeSideValues_turn hω hF (.inl (j, i, p))))

/-- Right and left side values for selection of a vertical edge. -/
theorem mem_sideValueEdges_vert {α : Type*} (ω : CylinderSectorConfig N (m + 1) k)
    (F : Fin N → Fin (m + 2) → α) (P : α × α → Prop) (j : Fin (m + 2)) (i : Fin N) :
    i ∈ (sideValueEdges ω F P).vert j ↔
      if i ∈ (ω.1 j).1 then P (F i j, F (nxt i) j) else P (F (nxt i) j, F i j) := by
  simp only [sideValueEdges, Finset.mem_filter, Finset.mem_univ, true_and, edgeSideValues_lower]
  by_cases hi : i ∈ (ω.1 j).1 <;> simp [hi, orderedSides]

/-- Right and left side values for selection of a horizontal edge. -/
theorem mem_sideValueEdges_horiz {α : Type*} (ω : CylinderSectorConfig N (m + 1) k)
    (F : Fin N → Fin (m + 2) → α) (P : α × α → Prop) (j : Fin (m + 1)) (i : Fin N) :
    i ∈ (sideValueEdges ω F P).horiz j ↔
      if ω.2 j i then P (F (nxt i) j.succ, F (nxt i) j.castSucc)
      else P (F (nxt i) j.castSucc, F (nxt i) j.succ) := by
  have hm : i ∈ (sideValueEdges ω F P).horiz j ↔ P (edgeSideValues ω F (.inl (j, i, .east))) := by
    simp only [sideValueEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hm]
  simp only [edgeSideValues, localSideValues, orderedSides]
  split <;> simp_all

/-- At the bottom, selection from the two side values uses the right face
in the next column for an up arrow and the current column for a down arrow. -/
theorem mem_sideValueEdges_vert_zero {α : Type*} (ω : CylinderSectorConfig N (m + 1) k)
    (F : Fin N → Fin (m + 2) → α) (P : α × α → Prop) (i : Fin N) :
    i ∈ (sideValueEdges ω F P).vert 0 ↔
      if i ∈ (ω.1 0).1 then P (F i 0, F (nxt i) 0) else P (F (nxt i) 0, F i 0) :=
  mem_sideValueEdges_vert ω F P 0 i

theorem mem_sideValueEdges_bottom_iff {α : Type*} (ω : CylinderSectorConfig N (m + 1) k)
    (F : Fin N → Fin (m + 2) → α) (P : α × α → Prop) (i : Fin N) :
    i ∈ (sideValueEdges ω F P).vert 0 ↔ P (edgeSideValues ω F (.inr (.inl i))) := by
  simp only [sideValueEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private theorem sum_indicator_on_subtype (R S : Finset (Fin N)) :
    (∑ i : S, if i.val ∈ R then (1 : ℤ) else 0) = ((R ∩ S).card : ℤ) := by
  refine (Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => if i ∈ R then (1 : ℤ) else 0)).symm.trans ?_
  rw [← Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter, Finset.inter_comm R S]

/-- The signed number of selected bottom arrows is the signed number of
selected through paths. The two bottom ends of a returning path cancel. -/
theorem signed_bottom_of_sideValueEdges {α : Type*}
    {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {F : Fin N → Fin (m + 2) → α} (hF : SideValuesAgree ω F) (P : α × α → Prop) :
    let R := (sideValueEdges ω F P).vert 0
    ((R ∩ (ω.1 0).1).card : ℤ) - ((R \ (ω.1 0).1).card : ℤ) =
      ∑ p : ThroughPaths hω, if bottomColumn hω p ∈ R then throughSign p else 0 := by
  classical
  let R := (sideValueEdges ω F P).vert 0
  let χ (i : Fin N) : ℤ := if i ∈ R then 1 else 0
  let start : BoundaryStarts ω → ℤ := Sum.elim (fun i => χ i.val) (fun _ => 0)
  let exit : BoundaryExits ω → ℤ := Sum.elim (fun i => χ i.val) (fun _ => 0)
  have hmem (i : Fin N) : i ∈ R ↔ P (edgeSideValues ω F (.inr (.inl i))) :=
    mem_sideValueEdges_bottom_iff ω F P i
  have hstart : (∑ e, start e) = ((R ∩ (ω.1 0).1).card : ℤ) := by
    rw [Fintype.sum_sum_type]
    simpa only [start, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero] using
      sum_indicator_on_subtype R (ω.1 0).1
  have hexit : (∑ e, exit e) = ((R \ (ω.1 0).1).card : ℤ) := by
    rw [Fintype.sum_sum_type]
    simpa only [exit, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero, ← Finset.sdiff_eq_inter_compl] using
      sum_indicator_on_subtype R ((ω.1 0).1ᶜ)
  have hret (i : (ω.1 0).1) (j : ((ω.1 0).1ᶜ : Finset (Fin N)))
      (hm : exitMatching hω (.inl i) = .inl j) : χ i.val = χ j.val := by
    have h := edgeSideValues_exitMatching hω hF (.inl i)
    rw [hm] at h
    change edgeSideValues ω F (.inr (.inl j.val)) = edgeSideValues ω F (.inr (.inl i.val)) at h
    simp only [χ, hmem, h]
  have hup (i : (ω.1 0).1) : start (.inl i) - exit (exitMatching hω (.inl i)) =
      if (exitMatching hω (.inl i)).isRight then χ i.val else 0 := by
    rcases he : exitMatching hω (.inl i) with j | j
    · simp [start, exit, hret i j he]
    · simp [start, exit]
  have hdown (i : ((ω.1 (Fin.last (m + 1))).1ᶜ : Finset (Fin N))) :
      start (.inr i) - exit (exitMatching hω (.inr i)) =
        if (exitMatching hω (.inr i)).isLeft then -(χ ((exitMatching hω (.inr i)).elim Subtype.val Subtype.val))
        else 0 := by
    rcases exitMatching hω (.inr i) with j | j <;> simp [start, exit]
  have hu : (∑ i : ↥(ω.1 0).1, if (exitMatching hω (.inl i)).isRight then χ i.val else 0) =
      ∑ i : upwardPaths hω, χ i.val.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (upwardPaths hω) (fun _ => Iff.rfl) (fun i => χ i.val)
  have hd : (∑ i : ↥((ω.1 (Fin.last (m + 1))).1ᶜ),
      if (exitMatching hω (.inr i)).isLeft then -(χ ((exitMatching hω (.inr i)).elim Subtype.val Subtype.val))
      else 0) = ∑ i : downwardPaths hω, -(χ ((exitMatching hω (.inr i.val)).elim Subtype.val Subtype.val)) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (downwardPaths hω) (fun _ => Iff.rfl)
      (fun i => -(χ ((exitMatching hω (.inr i)).elim Subtype.val Subtype.val)))
  change _ = ∑ p : ThroughPaths hω, _
  calc
    _ = ∑ e : BoundaryStarts ω, (start e - exit (exitMatching hω e)) := by
      rw [Finset.sum_sub_distrib, hstart, (exitMatching hω).sum_comp, hexit]
    _ = _ := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp_rw [hup, hdown, hu, hd]
      apply congrArg₂ (· + ·)
      · exact Finset.sum_congr rfl (fun _ _ => rfl)
      · apply Finset.sum_congr rfl
        intro i _
        change -(if (exitMatching hω (.inr i.val)).elim Subtype.val Subtype.val ∈ R then 1 else 0) =
          if (exitMatching hω (.inr i.val)).elim Subtype.val Subtype.val ∈ R then -1 else 0
        split <;> simp

/-- Two faces share a vertex, allowing equality and the horizontal seam. -/
def meetAtVertex (x y : Fin N × Fin (m + 2)) : Prop :=
  (x.1 = y.1 ∨ nxt x.1 = y.1 ∨ nxt y.1 = x.1) ∧
    x.2.val ≤ y.2.val + 1 ∧ y.2.val ≤ x.2.val + 1

private theorem meetAtVertex_refl (x : Fin N × Fin (m + 2)) : meetAtVertex x x :=
  ⟨Or.inl rfl, Nat.le_succ _, Nat.le_succ _⟩

theorem meetAtVertex_symm {x y : Fin N × Fin (m + 2)} (h : meetAtVertex x y) :
    meetAtVertex y x :=
  ⟨h.1.elim (fun hxy => Or.inl hxy.symm) (fun hxy => Or.inr hxy.symm), h.2.2, h.2.1⟩

private theorem localSideValues_mate_rel {α : Type*} {l r d u : Bool} (R : α → α → Prop)
    (hR : ∀ x, R x x) (hRs : ∀ {x y}, R x y → R y x) (sw nw se ne : α) (h : inDegree l r d u = 2)
    (hne : R ne sw) (hnw : R nw se) (p : CylinderPort) :
    R (localSideValues l r d u sw nw se ne p).1
      (localSideValues l r d u sw nw se ne (CylinderPort.mate l r d u p)).1 := by
  have hsw := hRs hne
  have hse := hRs hnw
  cases l <;> cases r <;> cases d <;> cases u <;> cases p <;>
    simp_all [inDegree, CylinderPort.mate, CylinderPort.incoming, CylinderPort.leftTurn,
      CylinderPort.rightTurn, localSideValues, orderedSides]

/-- The face on the left of the directed edge. -/
def leftCompanion (ω : CylinderSectorConfig N (m + 1) k) (p : CylinderHalfEdge N (m + 1)) :
    Fin N × Fin (m + 2) := (edgeSideValues ω Prod.mk p).1

theorem leftCompanion_bottom (ω : CylinderSectorConfig N (m + 1) k) (i : Fin N) :
    leftCompanion ω (.inr (.inl i)) = (if i ∈ (ω.1 0).1 then i else nxt i, 0) := by
  by_cases hi : i ∈ (ω.1 0).1 <;> simp [leftCompanion, edgeSideValues, orderedSides, hi]

/-- The two left faces of a turn share a vertex. -/
theorem leftCompanion_turn {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    (e : CylinderHalfEdge N (m + 1)) : meetAtVertex (leftCompanion ω e) (leftCompanion ω (turn ω e)) := by
  rcases e with ⟨j, i, p⟩ | b
  · apply localSideValues_mate_rel meetAtVertex meetAtVertex_refl meetAtVertex_symm _ _ _ _
      ((inDegree_eq_two_iff ..).2 (hω j i))
    · refine ⟨Or.inr (Or.inr rfl), by simp, ?_⟩
      change j.val ≤ (j.val + 1) + 1
      omega
    · refine ⟨Or.inr (Or.inl rfl), by simp, ?_⟩
      change j.val ≤ (j.val + 1) + 1
      omega
  · exact meetAtVertex_refl _

private theorem localSideValues_mate_common_face {α : Type*} {l r d u : Bool}
    (sw nw se ne : α) (h : inDegree l r d u = 2) (p : CylinderPort) :
    (localSideValues l r d u sw nw se ne p).1 =
        (localSideValues l r d u sw nw se ne (CylinderPort.mate l r d u p)).1 ∨
    (localSideValues l r d u sw nw se ne p).2 =
        (localSideValues l r d u sw nw se ne (CylinderPort.mate l r d u p)).2 := by
  cases l <;> cases r <;> cases d <;> cases u <;> cases p <;>
    simp_all [inDegree, CylinderPort.mate, CylinderPort.incoming, CylinderPort.leftTurn,
      CylinderPort.rightTurn, localSideValues, orderedSides]

/-- The two edges of a turn share either their left face or their right face. -/
theorem edgeSideFaces_turn_common {ω : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) (e : CylinderHalfEdge N (m + 1)) :
    leftCompanion ω e = leftCompanion ω (turn ω e) ∨
      (edgeSideValues ω Prod.mk e).2 = (edgeSideValues ω Prod.mk (turn ω e)).2 := by
  rcases e with ⟨j, i, p⟩ | b
  · exact localSideValues_mate_common_face _ _ _ _ ((inDegree_eq_two_iff ..).2 (hω j i)) p
  · exact Or.inl rfl

private theorem orderedSides_rel {α : Type*} {R : α → α → Prop}
    (hs : ∀ ⦃a c⦄, R a c → R c a) (b : Bool) {a c : α} (h : R a c) :
    R (orderedSides b a c).1 (orderedSides b a c).2 := by
  cases b
  · exact hs h
  · exact h

/-- The faces on the two sides of a cylinder edge are ordinary neighbours. -/
theorem edgeSideFaces_rel (ω : CylinderSectorConfig N (m + 1) k)
    {R : (Fin N × Fin (m + 2)) → (Fin N × Fin (m + 2)) → Prop}
    (hs : ∀ ⦃a b⦄, R a b → R b a)
    (hh : ∀ i j, R (i, j) (nxt i, j))
    (hv : ∀ i (j : Fin (m + 1)), R (i, j.castSucc) (i, j.succ))
    (e : CylinderHalfEdge N (m + 1)) :
    R (edgeSideValues ω Prod.mk e).1 (edgeSideValues ω Prod.mk e).2 := by
  rcases e with ⟨j, i, p⟩ | (i | i)
  · cases p
    · exact orderedSides_rel hs _ (hs (hv i j))
    · exact orderedSides_rel hs _ (hh i j.succ)
    · exact orderedSides_rel hs _ (hs (hv (nxt i) j))
    · exact orderedSides_rel hs _ (hh i j.castSucc)
  · exact orderedSides_rel hs _ (hh i 0)
  · exact orderedSides_rel hs _ (hh i (Fin.last (m + 1)))

private theorem leftCompanion_otherEnd (ω : CylinderSectorConfig N (m + 1) k)
    (e : CylinderHalfEdge N (m + 1)) : leftCompanion ω (otherEnd e) = leftCompanion ω e :=
  congrArg Prod.fst (edgeSideValues_otherEnd ω Prod.mk e)

private theorem eval_leftCompanion {α : Type*} (ω : CylinderSectorConfig N (m + 1) k)
    (F : Fin N → Fin (m + 2) → α) (e : CylinderHalfEdge N (m + 1)) :
    F (leftCompanion ω e).1 (leftCompanion ω e).2 = (edgeSideValues ω F e).1 := by
  rcases e with ⟨j, i, p⟩ | (i | i)
  · cases p <;> simp only [leftCompanion, edgeSideValues, localSideValues, orderedSides] <;>
      split <;> rfl
  · simp only [leftCompanion, edgeSideValues, orderedSides]
    split <;> rfl
  · simp only [leftCompanion, edgeSideValues, orderedSides]
    split <;> rfl

/-- Evaluation at the right face of an edge. -/
theorem eval_rightSideFace {α : Type*} (ω : CylinderSectorConfig N (m + 1) k)
    (F : Fin N → Fin (m + 2) → α) (e : CylinderHalfEdge N (m + 1)) :
    F (edgeSideValues ω Prod.mk e).2.1 (edgeSideValues ω Prod.mk e).2.2 =
      (edgeSideValues ω F e).2 := by
  rcases e with ⟨j, i, p⟩ | (i | i)
  · cases p <;> simp only [edgeSideValues, localSideValues, orderedSides] <;> split <;> rfl
  · simp only [edgeSideValues, orderedSides]
    split <;> rfl
  · simp only [edgeSideValues, orderedSides]
    split <;> rfl

/-- A constant-height crossing by faces that share vertices consecutively. -/
def HasVerticalLevelCrossing (F : Fin N → Fin (m + 2) → ℤ) (H : ℤ) : Prop :=
  ∃ (n : ℕ) (v : Fin (n + 1) → Fin N × Fin (m + 2)), (v 0).2 = 0 ∧ (v (Fin.last n)).2 = Fin.last (m + 1) ∧
    (∀ i, F (v i).1 (v i).2 = H) ∧ (∀ i : Fin n, meetAtVertex (v i.castSucc) (v i.succ))

private theorem leftCompanion_levelWalk {ω : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) {F : Fin N → Fin (m + 2) → ℤ} (hF : SideValuesAgree ω F)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e)
    {R : (Fin N × Fin (m + 2)) → (Fin N × Fin (m + 2)) → Prop}
    (hturn : ∀ q, edgeSideValues ω F q = edgeSideValues ω F e →
      R (leftCompanion ω q) (leftCompanion ω (turn ω q))) :
    ∃ (n : ℕ) (v : Fin (n + 1) → Fin N × Fin (m + 2)),
      v 0 = leftCompanion ω e ∧ v (Fin.last n) = leftCompanion ω (exitEnd hω he) ∧
      (∀ i, F (v i).1 (v i).2 = (edgeSideValues ω F e).1) ∧
      (∀ i : Fin n, R (v i.castSucc) (v i.succ)) := by
  let n := exitIndex hω he
  let v (i : Fin (n + 1)) := leftCompanion ω ((follow ω)^[i.val] e)
  refine ⟨n, v, rfl, rfl, ?_, ?_⟩
  · intro i
    rw [show v i = leftCompanion ω ((follow ω)^[i.val] e) from rfl,
      eval_leftCompanion ω F ((follow ω)^[i.val] e), edgeSideValues_iterate hω hF]
  · intro i
    change R (leftCompanion ω ((follow ω)^[i.val] e))
      (leftCompanion ω ((follow ω)^[i.val + 1] e))
    rw [Function.iterate_succ_apply', follow_apply, ← leftCompanion_otherEnd ω ((follow ω)^[i.val] e)]
    exact hturn _ ((edgeSideValues_otherEnd ω F _).trans (edgeSideValues_iterate hω hF e i.val))

/-- A symmetric relation established at each turn with the given pair
of side values holds along the bottom-to-top companion walk. -/
theorem exists_throughPath_leftCompanion_levelWalk_of_turn {ω : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) {F : Fin N → Fin (m + 2) → ℤ} (hF : SideValuesAgree ω F)
    (p : ThroughPaths hω)
    {R : (Fin N × Fin (m + 2)) → (Fin N × Fin (m + 2)) → Prop}
    (hs : ∀ ⦃a b⦄, R a b → R b a)
    (hturn : ∀ q, edgeSideValues ω F q =
      edgeSideValues ω F (.inr (.inl (bottomColumn hω p))) →
      R (leftCompanion ω q) (leftCompanion ω (turn ω q))) :
    ∃ (n : ℕ) (v : Fin (n + 1) → Fin N × Fin (m + 2)),
      v 0 = leftCompanion ω (.inr (.inl (bottomColumn hω p))) ∧
      (v (Fin.last n)).2 = Fin.last (m + 1) ∧
      (∀ i, F (v i).1 (v i).2 = (edgeSideValues ω F (.inr (.inl (bottomColumn hω p)))).1) ∧
      (∀ i : Fin n, R (v i.castSucc) (v i.succ)) := by
  have hstartSide : edgeSideValues ω F (startHalfEdge ω (throughStart p)) =
      edgeSideValues ω F (.inr (.inl (bottomColumn hω p))) := by
    rcases p with a | a
    · rfl
    · obtain ⟨b, hb⟩ := downward_exit_at_bottom hω a
      have hval := edgeSideValues_exitMatching hω hF (.inr a.val)
      rw [hb] at hval
      simpa [throughStart, bottomColumn, hb, exitHalfEdge] using hval.symm
  obtain ⟨n, v, hstart, hexit, hlevel, hwalk⟩ :=
    leftCompanion_levelWalk hω hF (startHalfEdge_isStart ω (throughStart p))
      (fun q hq => hturn q (hq.trans hstartSide))
  rw [← exitHalfEdge_exitMatching] at hexit
  rcases p with a | a
  · have htop := (Finset.mem_filter.mp a.property).2
    change v (Fin.last n) = leftCompanion ω (exitHalfEdge ω (exitMatching hω (.inl a.val))) at hexit
    rcases h : exitMatching hω (.inl a.val) with b | b
    · simp [h] at htop
    · rw [h] at hexit
      exact ⟨n, v, hstart, by rw [hexit]; simp [leftCompanion, exitHalfEdge,
        edgeSideValues, orderedSides, b.property], hlevel, hwalk⟩
  · obtain ⟨b, hb⟩ := downward_exit_at_bottom hω a
    change v (Fin.last n) = leftCompanion ω (exitHalfEdge ω (exitMatching hω (.inr a.val))) at hexit
    rw [hb] at hexit
    have hval := edgeSideValues_exitMatching hω hF (.inr a.val)
    rw [hb] at hval
    refine ⟨n, fun i => v i.rev, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [Fin.rev_zero, hexit]
      simp [bottomColumn, hb, exitHalfEdge]
    · dsimp only
      rw [Fin.rev_last, hstart]
      have ha := Finset.mem_compl.mp a.val.property
      simp [throughStart, startHalfEdge, leftCompanion, edgeSideValues, orderedSides, ha]
    · intro i
      rw [hlevel]
      change (edgeSideValues ω F (startHalfEdge ω (.inr a.val))).1 = _
      rw [← hval]
      simp [bottomColumn, hb, exitHalfEdge]
    · intro i
      dsimp only
      rw [Fin.rev_castSucc, Fin.rev_succ]
      exact hs (hwalk i.rev)

/-- The faces to the left of any through path form a constant-value crossing,
read from bottom to top. -/
theorem exists_throughPath_leftCompanion_levelWalk {ω : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) {F : Fin N → Fin (m + 2) → ℤ} (hF : SideValuesAgree ω F)
    (p : ThroughPaths hω) :
    ∃ (n : ℕ) (v : Fin (n + 1) → Fin N × Fin (m + 2)),
      v 0 = leftCompanion ω (.inr (.inl (bottomColumn hω p))) ∧
      (v (Fin.last n)).2 = Fin.last (m + 1) ∧
      (∀ i, F (v i).1 (v i).2 = (edgeSideValues ω F (.inr (.inl (bottomColumn hω p)))).1) ∧
      (∀ i : Fin n, meetAtVertex (v i.castSucc) (v i.succ)) :=
  exists_throughPath_leftCompanion_levelWalk_of_turn hω hF p (R := meetAtVertex) (fun {_ _} h => meetAtVertex_symm h)
    (fun q _ => leftCompanion_turn hω q)

 /-- The faces to the left of an upward path form a vertical crossing at the
value of the face just to the left of the entry edge. -/
theorem exists_leftCompanion_levelCrossing {ω : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) {F : Fin N → Fin (m + 2) → ℤ} (hF : SideValuesAgree ω F) (a : upwardPaths hω) :
    HasVerticalLevelCrossing F (F a.val.val 0) := by
  obtain ⟨n, v, hstart, hexit, hlevel, hwalk⟩ :=
    exists_throughPath_leftCompanion_levelWalk hω hF (.inl a)
  have hstart' : v 0 = (a.val.val, 0) := by
    simpa [bottomColumn, leftCompanion, edgeSideValues, orderedSides, a.val.property] using hstart
  refine ⟨n, v, congrArg Prod.snd hstart', hexit, ?_, hwalk⟩
  intro i
  simpa [bottomColumn, edgeSideValues, orderedSides, a.val.property] using hlevel i

/-- The directed ends of the edges in a boundary path, in order. -/
noncomputable def pathSteps {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) : List (CylinderHalfEdge N (m + 1)) :=
  List.ofFn (fun n : Fin (exitIndex hω he) => (follow ω)^[n.val] e)

private theorem touches_iff_mem_pathSteps {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) (p : CylinderHalfEdge N (m + 1)) :
    touches hω he p ↔ ∃ q ∈ pathSteps hω he, p = q ∨ p = otherEnd q := by
  constructor
  · rintro ⟨n, hn, hp⟩
    exact ⟨(follow ω)^[n] e, List.mem_ofFn.mpr ⟨⟨n, hn⟩, rfl⟩, hp⟩
  · rintro ⟨q, hq, hp⟩
    obtain ⟨n, rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨n.val, n.isLt, hp⟩

private theorem outgoing_of_mem_pathSteps {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) {p : CylinderHalfEdge N (m + 1)}
    (hp : p ∈ pathSteps hω he) : outgoing ω p = true := by
  obtain ⟨n, rfl⟩ := List.mem_ofFn.mp hp
  exact outgoing_iterate_before_exit hω he n.isLt

/-- The ordered directed ends determine the traversed edges and the original
arrows along the path. -/
theorem path_arrows_eq_of_steps_eq {ω ξ : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) (hξ : ξ.IceRule) {e f : CylinderHalfEdge N (m + 1)}
    (he : IsStart ω e) (hf : IsStart ξ f) (h : pathSteps hω he = pathSteps hξ hf) :
    pathEdges hω he = pathEdges hξ hf ∧
    (∀ j i, i ∈ (pathEdges hω he).vert j → (i ∈ (ω.1 j).1 ↔ i ∈ (ξ.1 j).1)) ∧
    (∀ j i, i ∈ (pathEdges hω he).horiz j → ω.2 j i = ξ.2 j i) := by
  have ht (p : CylinderHalfEdge N (m + 1)) : touches hω he p ↔ touches hξ hf p := by
    simp only [touches_iff_mem_pathSteps, h]
  have ho {p : CylinderHalfEdge N (m + 1)} (hp : touches hω he p) : outgoing ω p = outgoing ξ p := by
    obtain ⟨q, hq, hsame⟩ := (touches_iff_mem_pathSteps hω he p).mp hp
    have hqω := outgoing_of_mem_pathSteps hω he hq
    have hqξ := outgoing_of_mem_pathSteps hξ hf (h ▸ hq)
    rcases hsame with h₁ | h₂
    · rw [h₁, hqω, hqξ]
    · rw [h₂, outgoing_otherEnd, outgoing_otherEnd, hqω, hqξ]
  refine ⟨?_, ?_, ?_⟩
  · apply CylinderEdgeSet.ext
    · funext j
      ext i
      simp only [pathEdges, Finset.mem_filter, Finset.mem_univ, true_and, ht]
    · funext j
      ext i
      simp only [pathEdges, Finset.mem_filter, Finset.mem_univ, true_and, ht]
  · intro j i hi
    have h := ho (p := lower j i) (by simpa only [pathEdges, Finset.mem_filter, Finset.mem_univ, true_and] using hi)
    rw [outgoing_lower, outgoing_lower] at h
    exact decide_eq_decide.mp h
  · intro j i hi
    have h := ho (p := .inl (j, i, .east))
      (by simpa only [pathEdges, Finset.mem_filter, Finset.mem_univ, true_and] using hi)
    simpa only [outgoing, CylinderPort.incoming, Bool.not_not] using h

private def turnChoice (ω : CylinderSectorConfig N (m + 1) k) : CylinderHalfEdge N (m + 1) → Bool
  | .inl (j, i, _) => decide (ω.2 j (prv i) ≠ !decide (i ∈ (ω.1 j.succ).1))
  | .inr _ => false

private def turnWith (b : Bool) : CylinderHalfEdge N (m + 1) → CylinderHalfEdge N (m + 1)
  | .inl (j, i, p) => .inl (j, i, if b then p.leftTurn else p.rightTurn)
  | .inr e => .inr e

private theorem turn_eq_turnWith (ω : CylinderSectorConfig N (m + 1) k) (p : CylinderHalfEdge N (m + 1)) :
    turn ω p = turnWith (turnChoice ω p) p := by
  rcases p with ⟨j, i, p⟩ | e
  · simp [turn, pairedPort, CylinderPort.mate, CylinderPort.incoming, turnChoice, turnWith]
  · rfl

/-- One bit per traversed edge records which of the two turns follows it. -/
noncomputable def pathTurns {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) : List Bool :=
  List.ofFn (fun n : Fin (exitIndex hω he) => turnChoice ω (otherEnd ((follow ω)^[n.val] e)))

@[simp] theorem length_pathTurns {ω : CylinderSectorConfig N (m + 1) k} (hω : ω.IceRule)
    {e : CylinderHalfEdge N (m + 1)} (he : IsStart ω e) : (pathTurns hω he).length = exitIndex hω he :=
  List.length_ofFn

/-- Starting at the same edge, the two choices of turn determine every
subsequent directed edge along the path. -/
theorem pathSteps_eq_of_pathTurns_eq {ω ξ : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) (hξ : ξ.IceRule) {e : CylinderHalfEdge N (m + 1)}
    (he : IsStart ω e) (hf : IsStart ξ e) (h : pathTurns hω he = pathTurns hξ hf) :
    pathSteps hω he = pathSteps hξ hf := by
  have hlen := congrArg List.length h
  simp only [length_pathTurns] at hlen
  have hstep (n : ℕ) (hn : n < exitIndex hω he) : (follow ω)^[n] e = (follow ξ)^[n] e := by
    induction n with
    | zero => rfl
    | succ n ih =>
        have hnω : n < exitIndex hω he := by omega
        have hnξ : n < exitIndex hξ hf := by omega
        have hbit := congrArg (fun l : List Bool => l[n]?) h
        simp only [pathTurns, List.getElem?_ofFn, dif_pos hnω, dif_pos hnξ, Option.some.injEq] at hbit
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', follow_apply, follow_apply,
          turn_eq_turnWith, turn_eq_turnWith, hbit, ih hnω]
  unfold pathSteps
  apply List.ext_getElem (by simp only [List.length_ofFn, hlen])
  intro n hn hn'
  simpa only [List.getElem_ofFn] using hstep n (by simpa only [List.length_ofFn] using hn)

/-- A common entry edge and the same turn sequence give the same directed path. -/
theorem pathSteps_eq_of_start_eq_and_pathTurns_eq {ω ξ : CylinderSectorConfig N (m + 1) k}
    (hω : ω.IceRule) (hξ : ξ.IceRule) {e f : CylinderHalfEdge N (m + 1)}
    (he : IsStart ω e) (hf : IsStart ξ f) (hstart : e = f) (h : pathTurns hω he = pathTurns hξ hf) :
    pathSteps hω he = pathSteps hξ hf := by
  subst f
  exact pathSteps_eq_of_pathTurns_eq hω hξ he hf h

end CylinderHalfEdge

end SquareIce.Environment.Torus.SixVertexRowTrace
