import SquareIce.Probability.RaySpinkaCor43ReturnGeometry

/-!
# Essential signs and the literal simple-walk return event

This module identifies the integer height along an actual essential chain with
a twice-scaled simple random walk.  The signs are exactly
`essentialIncrementSign`; there is no new randomness or sign-flip principle.
The `Fin n → Bool` choice vector is read from the same list, so
`walkEndpoint = 0` implies the actual parent-rooted height at source time `n`
is zero.  It can therefore be fed directly to the deterministic first-inside
zero-mod-6 theorem from `RaySpinkaCor43ReturnGeometry`.

The result is only a deterministic law-of-the-configuration identity and an
event inclusion.  Fairness and independence of the signs, and every
probability estimate, remain separate inputs.
-/

open scoped BigOperators
namespace SquareIce.RaySpinka.Cor43

open SquareIce.RaySpinka

noncomputable section

local instance cor43SignPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Boolean signs of the successive parent-to-child essential transitions. -/
def essentialSignSequence {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (parent : EssentialLoopDatum h v) : List (EssentialLoopDatum h v) → List Bool
  | [] => []
  | child :: L => essentialIncrementSign parent child :: essentialSignSequence child L

@[simp] lemma essentialSignSequence_length {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (parent : EssentialLoopDatum h v) (L : List (EssentialLoopDatum h v)) :
    (essentialSignSequence parent L).length = L.length := by
  induction L generalizing parent with
  | nil => rfl
  | cons child L ih => simp [essentialSignSequence, ih]

/-- Displacement of a list of Boolean `±1` steps. -/
def listWalkDisplacement (signs : List Bool) : ℤ :=
  (signs.map walkStep).sum

/-- Read at most `n` Boolean signs as the choice vector used by the existing
uniform simple-walk law. -/
def essentialWalkChoices (signs : List Bool) (n : ℕ) : Fin n → Bool :=
  fun i => signs.getD i.1 false

/-- The finite-choice endpoint is the sum over the same list prefix. -/
lemma walkEndpoint_essentialWalkChoices (signs : List Bool) (n : ℕ)
    (hn : n ≤ signs.length) :
    walkEndpoint (essentialWalkChoices signs n) =
      listWalkDisplacement (signs.take n) := by
  induction n generalizing signs with
  | zero => simp [walkEndpoint, essentialWalkChoices, listWalkDisplacement]
  | succ n ih =>
      cases signs with
      | nil => simp at hn
      | cons b signs =>
          have hn' : n ≤ signs.length := by simpa using hn
          have hi := ih signs hn'
          simp only [List.take_succ_cons, listWalkDisplacement, List.map_cons,
            List.sum_cons]
          rw [walkEndpoint, Fin.sum_univ_succ]
          have hzero : essentialWalkChoices (b :: signs) (n + 1) 0 = b := by
            simp [essentialWalkChoices, List.getD]
          rw [hzero]
          have htail : (fun i : Fin n => walkStep
              (essentialWalkChoices (b :: signs) (n + 1) i.succ)) =
              (fun i : Fin n => walkStep (essentialWalkChoices signs n i)) := by
            funext i
            simp [essentialWalkChoices, List.getD]
          rw [htail]
          change walkStep b + walkEndpoint (essentialWalkChoices signs n) = _
          rw [hi]
          rfl

/-- An exact essential transition increments height by twice its Boolean walk
step. -/
lemma height_eq_add_two_mul_walkStep {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {parent child : EssentialLoopDatum h v} (hstep : EssentialLoopStep parent child) :
    child.height = parent.height + 2 * walkStep (essentialIncrementSign parent child) := by
  have hvalue := essentialIncrementSign_value hstep
  cases hb : essentialIncrementSign parent child <;>
    simp [hb, walkStep] at hvalue ⊢ <;> omega

/-- Exact height at source time `n`: parent height plus twice the displacement
of the first `n` actual essential signs. -/
theorem traceHeight_eq_parent_add_displacement {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {parent : EssentialLoopDatum h v} {L : List (EssentialLoopDatum h v)}
    (hchain : List.IsChain EssentialLoopStep (parent :: L)) (n : ℕ)
    (hn : n ≤ L.length) :
    ((parent :: L)[n]?.map EssentialLoopDatum.height) =
      some (parent.height + 2 *
        listWalkDisplacement ((essentialSignSequence parent L).take n)) := by
  induction L generalizing parent n with
  | nil =>
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero (by simpa using hn)
      subst n
      simp [essentialSignSequence, listWalkDisplacement]
  | cons child L ih =>
      cases n with
      | zero => simp [essentialSignSequence, listWalkDisplacement]
      | succ n =>
          have hparent := (List.isChain_cons_cons.mp hchain).1
          have htail := (List.isChain_cons_cons.mp hchain).2
          have hn' : n ≤ L.length := by simpa using hn
          have hi := ih htail n hn'
          have hstep := height_eq_add_two_mul_walkStep hparent
          simp only [List.getElem?_cons_succ]
          rw [hi]
          simp only [essentialSignSequence, List.take_succ_cons,
            listWalkDisplacement, List.map_cons, List.sum_cons]
          congr 1
          rw [hstep]
          ring

/-- The literal `walkEndpoint = 0` event implies a zero actual height at the
same source index of a parent-zero essential chain. -/
theorem traceHeight_eq_zero_of_walkEndpoint {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {parent : EssentialLoopDatum h v} {L : List (EssentialLoopDatum h v)}
    (hchain : List.IsChain EssentialLoopStep (parent :: L))
    (hparent : parent.height = 0) (n : ℕ) (hn : n ≤ L.length)
    (hzero : walkEndpoint (essentialWalkChoices (essentialSignSequence parent L) n) = 0) :
    ((parent :: L)[n]?.map EssentialLoopDatum.height) = some 0 := by
  rw [traceHeight_eq_parent_add_displacement hchain n hn]
  have hlen : n ≤ (essentialSignSequence parent L).length := by
    rw [essentialSignSequence_length]
    exact hn
  rw [walkEndpoint_essentialWalkChoices _ _ hlen] at hzero
  rw [hparent, hzero]
  norm_num

/-- **First inside zero-mod-6 loop under the literal simple-walk return
event.**  All height signs and the endpoint are computed from the actual
essential chain, so this is directly usable in the Corollary 4.2/4.3
conditional calculations. -/
theorem firstInsideZeroModSixIndex_of_walkReturn {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {parent : EssentialLoopDatum h v} {L : List (EssentialLoopDatum h v)}
    {B : Finset (ℤ × ℤ)} {N' n : ℕ}
    (hn : NestedDomainChain (essentialDomains L))
    (hfirst : firstInsideIndex? B (essentialDomains L) = some N')
    (hchain : List.IsChain EssentialLoopStep (parent :: L))
    (hparent : parent.height = 0)
    (htwo : 2 ≤ insideCount B (essentialDomains L))
    (hn_def : n = zeroHeightWalkLength N')
    (hzero : walkEndpoint (essentialWalkChoices (essentialSignSequence parent L) n) = 0) :
    firstInsideZeroModSixIndex? B L = some (n - 1) := by
  have hcount := insideCount_add_firstInsideIndex hn hfirst
  have hlength : (essentialDomains L).length = L.length := by simp [essentialDomains]
  have hnle : n ≤ L.length := by
    have hn_cases : n = N' + 1 ∨ n = N' + 2 := by
      subst n
      by_cases hN : Even N'
      · exact Or.inr (by simp [zeroHeightWalkLength, hN])
      · exact Or.inl (by simp [zeroHeightWalkLength, hN])
    omega
  exact firstInsideZeroModSixIndex_of_return hn hfirst hchain htwo hn_def
    (traceHeight_eq_zero_of_walkEndpoint hchain hparent n hnle hzero)

end
end SquareIce.RaySpinka.Cor43
