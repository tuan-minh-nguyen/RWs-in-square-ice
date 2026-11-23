import SquareIce.Probability.RaySpinkaOutermostScale

/-!
# Recursive source-strength outermost essential traces

At every parent this trace uses `completeEssentialChildren`, the finite
(domain-complete) catalogue constructed in `RaySpinkaOutermostScale`.  It
therefore does not reuse a fixed discovered list after the parent changes.
The proved trace specification retains the actual certified circuits, exact
integer heights, inward domains and `±2` transitions.  No probabilistic tail,
positive success probability, or strict scale loss is asserted.
-/

open scoped BigOperators
namespace SquareIce.RaySpinka

noncomputable section

local instance genuineTracePropDecidable1 (p : Prop) : Decidable p := Classical.propDecidable p

open LoopGeometry

variable {v : ℤ × ℤ}

/-- Fuel-bounded recursion using a fresh domain-complete catalogue at every
parent. `none` is the genuine global no-eligible-child stopping case. -/
noncomputable def genuineEssentialTrace {h : ℤ × ℤ → ℤ} :
    ℕ → EssentialLoopDatum h v → List (EssentialLoopDatum h v)
  | 0, _ => []
  | fuel + 1, parent =>
      match hnext : genuineOutermostEssentialGeometry? parent with
      | none => []
      | some γ =>
          let hγ := genuineOutermostEssentialGeometry?_eligible hnext
          let child := EssentialLoopDatum.ofGeometry γ parent hγ
          child :: genuineEssentialTrace fuel child

@[simp] lemma genuineEssentialTrace_zero {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) : genuineEssentialTrace 0 parent = [] := rfl

lemma genuineEssentialTrace_eq_nil_of_none {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {fuel : ℕ}
    (hnone : genuineOutermostEssentialGeometry? parent = none) :
    genuineEssentialTrace (fuel + 1) parent = [] := by
  unfold genuineEssentialTrace
  split <;> simp_all

lemma genuineEssentialTrace_eq_cons {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {fuel : ℕ} {γ : LoopGeometry v}
    (hnext : genuineOutermostEssentialGeometry? parent = some γ) :
    genuineEssentialTrace (fuel + 1) parent =
      EssentialLoopDatum.ofGeometry γ parent
          (genuineOutermostEssentialGeometry?_eligible hnext) ::
        genuineEssentialTrace fuel
          (EssentialLoopDatum.ofGeometry γ parent
            (genuineOutermostEssentialGeometry?_eligible hnext)) := by
  nth_rewrite 1 [genuineEssentialTrace]
  split
  · rename_i hnone
    rw [hnext] at hnone
    contradiction
  · rename_i δ hδ
    have heq : δ = γ := by
      rw [hδ] at hnext
      exact Option.some.inj hnext
    subst δ
    rfl

/-- The visible finite domains of the genuine recursive trace. -/
def genuineDomainTrace {h : ℤ × ℤ → ℤ} (fuel : ℕ)
    (parent : EssentialLoopDatum h v) : List (Finset (ℤ × ℤ)) :=
  essentialDomains (genuineEssentialTrace fuel parent)

/-- The same trace specification as the discovered-family construction:
ordered inward nesting and exact essential transitions. -/
theorem genuineEssentialTrace_spec {h : ℤ × ℤ → ℤ}
    (fuel : ℕ) (parent : EssentialLoopDatum h v) :
    AdaptiveTraceSpec parent (genuineEssentialTrace fuel parent) := by
  induction fuel generalizing parent with
  | zero => exact ⟨trivial, by simp [genuineEssentialTrace], trivial⟩
  | succ fuel ih =>
      cases hnext : genuineOutermostEssentialGeometry? parent with
      | none =>
          rw [genuineEssentialTrace_eq_nil_of_none hnext]
          exact ⟨trivial, by simp, trivial⟩
      | some γ =>
          let hγ := genuineOutermostEssentialGeometry?_eligible hnext
          let child := EssentialLoopDatum.ofGeometry γ parent hγ
          have hstep : EssentialLoopStep parent child :=
            EssentialLoopDatum.ofGeometry_step γ parent hγ
          have htail : genuineEssentialTrace (fuel + 1) parent =
              child :: genuineEssentialTrace fuel child := by
            simpa [child, hγ] using genuineEssentialTrace_eq_cons
              (fuel := fuel) hnext
          rw [htail]
          have hi := ih child
          refine ⟨?_, ?_, hstep⟩
          · refine ⟨?_, hi.1⟩
            intro E hE
            change E ∈ essentialDomains (genuineEssentialTrace fuel child) at hE
            obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hE
            exact hi.2.1 δ hδ
          · intro δ hδ
            simp only [List.mem_cons] at hδ
            rcases hδ with rfl | hδ
            · exact hγ.1
            · exact (hi.2.1 δ hδ).trans hγ.1

lemma genuineDomainTrace_nested {h : ℤ × ℤ → ℤ}
    (fuel : ℕ) (parent : EssentialLoopDatum h v) :
    NestedDomainChain (genuineDomainTrace fuel parent) :=
  (genuineEssentialTrace_spec fuel parent).1

/-- Every consecutive pair in the genuine trace is an actual inward exact
`±2` essential transition. -/
theorem genuineEssentialTrace_isChain {h : ℤ × ℤ → ℤ}
    (fuel : ℕ) (parent : EssentialLoopDatum h v) :
    List.IsChain EssentialLoopStep (parent :: genuineEssentialTrace fuel parent) := by
  induction fuel generalizing parent with
  | zero => simp [genuineEssentialTrace]
  | succ fuel ih =>
      cases hnext : genuineOutermostEssentialGeometry? parent with
      | none => simp [genuineEssentialTrace_eq_nil_of_none hnext]
      | some γ =>
          rw [genuineEssentialTrace_eq_cons hnext]
          apply List.isChain_cons_cons.mpr
          exact ⟨EssentialLoopDatum.ofGeometry_step γ parent
            (genuineOutermostEssentialGeometry?_eligible hnext),
            ih (EssentialLoopDatum.ofGeometry γ parent
              (genuineOutermostEssentialGeometry?_eligible hnext))⟩

/-- Pairwise nesting of all eligible children is the remaining geometric input
behind maximum-enclosed-domain selection.  It is a property of actual
certified geometries and heights, not an extra probability law. -/
def AllEligibleChildrenNested {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) : Prop :=
  ∀ γ δ : LoopGeometry v, EssentialChildGeometry γ parent →
    EssentialChildGeometry δ parent →
      γ.enclosed ⊆ δ.enclosed ∨ δ.enclosed ⊆ γ.enclosed

lemma completeEssentialChildren_nested {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} (hnested : AllEligibleChildrenNested parent) :
    ∀ γ ∈ completeEssentialChildren parent,
      ∀ δ ∈ completeEssentialChildren parent,
        γ.enclosed ⊆ δ.enclosed ∨ δ.enclosed ⊆ γ.enclosed := by
  intro γ hγ δ hδ
  exact hnested γ δ
    (essentialChildGeometry_of_mem_completeEssentialChildren hγ)
    (essentialChildGeometry_of_mem_completeEssentialChildren hδ)

/-- Global maximum property from the geometric nesting input alone. -/
theorem genuineOutermostEssentialGeometry?_subset_of_all_nested
    {h : ℤ × ℤ → ℤ} {parent : EssentialLoopDatum h v}
    (hnested : AllEligibleChildrenNested parent) {γ δ : LoopGeometry v}
    (hγ : genuineOutermostEssentialGeometry? parent = some γ)
    (hδ : EssentialChildGeometry δ parent) : δ.enclosed ⊆ γ.enclosed :=
  genuineOutermostEssentialGeometry?_subset
    (completeEssentialChildren_nested hnested) hγ hδ

/-- A nonempty genuine trace begins with a true essential child whose domain
encloses every eligible certified child domain. -/
theorem genuineEssentialTrace_head_outermost {h : ℤ × ℤ → ℤ}
    {parent child : EssentialLoopDatum h v} {fuel : ℕ}
    {tail : List (EssentialLoopDatum h v)}
    (hnested : AllEligibleChildrenNested parent)
    (htrace : genuineEssentialTrace (fuel + 1) parent = child :: tail) :
    EssentialLoopStep parent child ∧
      ∀ δ : LoopGeometry v, EssentialChildGeometry δ parent →
        δ.enclosed ⊆ child.certificate.enclosed := by
  cases hnext : genuineOutermostEssentialGeometry? parent with
  | none =>
      rw [genuineEssentialTrace_eq_nil_of_none hnext] at htrace
      contradiction
  | some γ =>
      have hγ := genuineOutermostEssentialGeometry?_eligible hnext
      rw [genuineEssentialTrace_eq_cons hnext] at htrace
      simp only [List.cons.injEq] at htrace
      obtain ⟨hchild, _tail⟩ := htrace
      subst child
      exact ⟨EssentialLoopDatum.ofGeometry_step γ parent hγ,
        fun δ hδ => genuineOutermostEssentialGeometry?_subset_of_all_nested
          hnested hnext hδ⟩

/-- Explicit two-step nonempty prefixes have both essential transitions and
non-strict monotonicity.  The strict-scale obstruction in the imported module
explains why this statement is not strengthened from nesting alone. -/
theorem genuineEssentialTrace_two_step_exponent {h : ℤ × ℤ → ℤ}
    {fuel : ℕ} {parent child grandchild : EssentialLoopDatum h v}
    {tail : List (EssentialLoopDatum h v)}
    (htrace : genuineEssentialTrace (fuel + 2) parent =
      child :: grandchild :: tail) :
    EssentialLoopStep parent child ∧ EssentialLoopStep child grandchild ∧
      enclosedDyadicExponent grandchild.certificate.enclosed v ≤
        enclosedDyadicExponent child.certificate.enclosed v := by
  have hc := genuineEssentialTrace_isChain (fuel + 2) parent
  rw [htrace] at hc
  have hfirst := (List.isChain_cons_cons.mp hc).1
  have hrest := (List.isChain_cons_cons.mp hc).2
  have hsecond := (List.isChain_cons_cons.mp hrest).1
  exact ⟨hfirst, hsecond, enclosedDyadicExponent_mono hsecond.2 v⟩

end
end SquareIce.RaySpinka
