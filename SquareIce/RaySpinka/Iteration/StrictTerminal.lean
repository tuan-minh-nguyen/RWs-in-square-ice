import SquareIce.RaySpinka.Iteration.SourceTerminal

set_option warningAsError true
set_option autoImplicit false

/-!
# Strict child-current bridges for actual stopped-source histories

This module extends the terminal stopped-source bridge to the strict geometric
branch `newPrime ⊆ current ⊂ oldPrime`. The smaller current is the normalized
child of an actual `AdaptiveDeepHistory.Observation` at the terminal retained
current. Its strictness follows from circuit separation, not an inequality
postulate on `DomainData`.

The retained predicate is arbitrary. The final theorem is stated on a sample
of the literal `protectedNonSuccessEvent`; it does not replace that event by
the zero-success exploration predicate. No conditional source-law, common-cap
probability, exterior-factorization, or positive stopping estimate is claimed.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.ProtectedIteration.SourceStrictTerminalBridge

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.ProtectedIteration.ProcessInputs
open SquareIce.RaySpinka.ProtectedIteration.InitialTwoAttempt
open SquareIce.RaySpinka.ProtectedIteration.LaterRecursion
open SquareIce.RaySpinka.ProtectedIteration.LaterKernel
open SquareIce.RaySpinka.Cor43SourceGeometry
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.AdaptiveDeepHistory
open SquareIce.RaySpinka.ProtectedIteration.SourceTerminalBridge
open LoopGeometry

noncomputable section

/-- An actual observation produces a strictly smaller normalized child
current. A vertex of the parent circuit belongs to the parent enclosed domain
but is excluded from the child by the observation's explicit separation data. -/
theorem observation_advance_enclosed_ssubset {v : ℤ × ℤ} {c : InteriorCurrent v}
    (o : Observation c) : o.advance.γ.enclosed ⊂ c.γ.enclosed := by
  change o.δ.enclosed ⊂ c.γ.enclosed
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨o.child_subset, ?_⟩
  intro heq
  let z := c.γ.circuit.head c.γ.circuit_ne
  have hzc : z ∈ c.γ.circuit := List.head_mem c.γ.circuit_ne
  have hzparent : z ∈ c.γ.enclosed := c.γ.circuit_subset z hzc
  have hzchild : z ∈ o.δ.enclosed := by
    rw [heq]
    exact hzparent
  exact o.strict z hzc hzchild

/-- Terminal `DomainData` whose current is the normalized child of an actual
observation at the retained terminal current. The bounded-loss scale and the
new-prime geometry remain explicit inputs. -/
@[reducible] def strictTerminalDomainData {v : ℤ × ℤ} {K a s : ℕ}
    {c : InteriorCurrent v} (H : History c) (o : Observation H.terminalCurrent)
    (newPrime : LoopGeometry v)
    (loss : BoundedLossGeometry v a s H.terminalCurrent.γ.enclosed
      newPrime.enclosed o.advance.γ.enclosed)
    (oldExponent : enclosedDyadicExponent H.terminalCurrent.γ.enclosed v = s)
    (largeTest : K ≤ 2 ^ (s - a)) (one_le_a : 1 ≤ a) (a_le_s : a ≤ s) :
    DomainData v K a s where
  oldPrime := H.terminalCurrent.γ
  newPrime := newPrime
  current := o.advance.γ
  loss := loss
  oldExponent := oldExponent
  largeTest := largeTest
  one_le_a := one_le_a
  a_le_s := a_le_s

/-- The current/old-prime inclusion of `strictTerminalDomainData` is genuinely
strict, while its new-prime/current inclusion is the one in the supplied source
bounded-loss geometry. -/
theorem strictTerminalDomainData_chain {v : ℤ × ℤ} {K a s : ℕ}
    {c : InteriorCurrent v} (H : History c) (o : Observation H.terminalCurrent)
    (newPrime : LoopGeometry v)
    (loss : BoundedLossGeometry v a s H.terminalCurrent.γ.enclosed
      newPrime.enclosed o.advance.γ.enclosed)
    (oldExponent : enclosedDyadicExponent H.terminalCurrent.γ.enclosed v = s)
    (largeTest : K ≤ 2 ^ (s - a)) (one_le_a : 1 ≤ a) (a_le_s : a ≤ s) :
    (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a
      a_le_s).newPrime.enclosed ⊆
        (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a
          a_le_s).current.enclosed ∧
      (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a
        a_le_s).current.enclosed ⊂
        (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a
          a_le_s).oldPrime.enclosed := by
  exact ⟨loss.2.1, observation_advance_enclosed_ssubset o⟩

/-- Domain identification at the terminal retained time, without prescribing
the downstream current. -/
private theorem stoppedSourcePrime_terminal_enclosure {v : ℤ × ℤ}
    {c : InteriorCurrent v} (H : History c) (h : H.fibre) :
    stoppedSourcePrime H H.length h = some H.terminalCurrent.γ.enclosed := by
  obtain ⟨t, ht, hview⟩ := H.exists_sourceSimpleStoppedIterate_view h
    (s := History.startCurrent h) rfl
  rw [stoppedSourcePrime, ht, Option.map_some]
  exact congrArg (fun D : Finset (ℤ × ℤ) => some D)
    (congrArg CurrentView.enclosed hview)

/-- The literal stopped-source domains instantiate `laterDomainBridge` on the
strict child-current data. In particular this theorem is not restricted to a
coincident current and does not choose a zero-success retained predicate. -/
theorem stoppedSource_strictTerminal_laterDomainBridge {v : ℤ × ℤ} {K a s : ℕ}
    {c : InteriorCurrent v} (H : History c) (o : Observation H.terminalCurrent)
    (newPrime : LoopGeometry v)
    (loss : BoundedLossGeometry v a s H.terminalCurrent.γ.enclosed
      newPrime.enclosed o.advance.γ.enclosed)
    (oldExponent : enclosedDyadicExponent H.terminalCurrent.γ.enclosed v = s)
    (largeTest : K ≤ 2 ^ (s - a)) (one_le_a : 1 ≤ a) (a_le_s : a ≤ s)
    (oldSuccess : ℕ → H.fibre → Prop) (C₀ r : ℕ) :
    laterDomainBridge
      (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a a_le_s)
      (stoppedSourcePrime H) oldSuccess C₀ r H.length := by
  intro h _hh
  exact stoppedSourcePrime_terminal_enclosure H h

/-- The spliced process itself has the literal old and middle domains, with the
strict current/old-prime inclusion. The fresh interior uses the actual
observation child's own anchor and zero even level. -/
theorem strictTerminal_laterNestedDomains_of_protectedNonSuccess
    {v : ℤ × ℤ} {K a s : ℕ} {c : InteriorCurrent v}
    (H : History c) (o : Observation H.terminalCurrent) (newPrime : LoopGeometry v)
    (loss : BoundedLossGeometry v a s H.terminalCurrent.γ.enclosed
      newPrime.enclosed o.advance.γ.enclosed)
    (oldExponent : enclosedDyadicExponent H.terminalCurrent.γ.enclosed v = s)
    (largeTest : K ≤ 2 ^ (s - a)) (one_le_a : 1 ≤ a) (a_le_s : a ≤ s)
    (oldSuccess : ℕ → H.fibre → Prop) (beforeDepth C₀ r : ℕ)
    {q : H.fibre × InteriorExtension o.advance.γ o.advance.a 0}
    (hq : q.1 ∈ protectedNonSuccessEvent v (stoppedSourcePrime H) oldSuccess C₀ r
      H.length) :
    laterPrime
        (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a a_le_s)
        o.advance.a zero_even (stoppedSourcePrime H) beforeDepth H.length H.length q =
      some (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a
        a_le_s).oldPrime.enclosed ∧
    laterPrime
        (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a a_le_s)
        o.advance.a zero_even (stoppedSourcePrime H) beforeDepth H.length (H.length + 1) q =
      some (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a
        a_le_s).newPrime.enclosed ∧
      (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a
        a_le_s).newPrime.enclosed ⊆
        (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a
          a_le_s).current.enclosed ∧
      (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a
        a_le_s).current.enclosed ⊂
        (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a
          a_le_s).oldPrime.enclosed := by
  let G := strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a a_le_s
  have hbridge : laterDomainBridge G (stoppedSourcePrime H) oldSuccess C₀ r H.length :=
    stoppedSource_strictTerminal_laterDomainBridge H o newPrime loss oldExponent
      largeTest one_le_a a_le_s oldSuccess C₀ r
  have hnested := later_nestedDomains_of_bridge G o.advance.a zero_even
    (beforeDepth := beforeDepth) hbridge hq
  exact ⟨hnested.1, hnested.2.1, hnested.2.2.1, observation_advance_enclosed_ssubset o⟩

/-- On an arbitrary sample retained by the actual protected non-success event,
the stopped old-prime domain and the strict next-current domain form the source
chain. The hypothesis `hh` is the literal event from `ProcessInputs`, not an
invented history or an `explorationFailure` substitution. -/
theorem strictTerminal_retainedDomainChain_of_protectedNonSuccess
    {v : ℤ × ℤ} {K a s : ℕ} {c : InteriorCurrent v}
    (H : History c) (o : Observation H.terminalCurrent) (newPrime : LoopGeometry v)
    (loss : BoundedLossGeometry v a s H.terminalCurrent.γ.enclosed
      newPrime.enclosed o.advance.γ.enclosed)
    (oldExponent : enclosedDyadicExponent H.terminalCurrent.γ.enclosed v = s)
    (largeTest : K ≤ 2 ^ (s - a)) (one_le_a : 1 ≤ a) (a_le_s : a ≤ s)
    (oldSuccess : ℕ → H.fibre → Prop) (C₀ r : ℕ) {h : H.fibre}
    (hh : h ∈ protectedNonSuccessEvent v (stoppedSourcePrime H) oldSuccess C₀ r
      H.length) :
    stoppedSourcePrime H H.length h =
        some (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a
          a_le_s).oldPrime.enclosed ∧
      (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a
        a_le_s).newPrime.enclosed ⊆
        (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a
          a_le_s).current.enclosed ∧
      (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a
        a_le_s).current.enclosed ⊂
        (strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a
          a_le_s).oldPrime.enclosed := by
  let G := strictTerminalDomainData H o newPrime loss oldExponent largeTest one_le_a a_le_s
  have hbridge : laterDomainBridge G (stoppedSourcePrime H) oldSuccess C₀ r H.length :=
    stoppedSource_strictTerminal_laterDomainBridge H o newPrime loss oldExponent
      largeTest one_le_a a_le_s oldSuccess C₀ r
  exact ⟨hbridge h hh, G.loss.2.1, observation_advance_enclosed_ssubset o⟩

end
end SquareIce.RaySpinka.ProtectedIteration.SourceStrictTerminalBridge
