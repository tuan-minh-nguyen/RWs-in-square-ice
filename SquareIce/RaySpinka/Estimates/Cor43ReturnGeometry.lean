import SquareIce.RaySpinka.Exploration.GenuineTrace

set_option maxRecDepth 4000

/-!
# The deterministic return argument in Ray--Spinka Corollary 4.3

`RaySpinkaEssentialLoops` identifies the first inside index with the source's
outside-loop count `N'`.  This module adds the height-zero-mod-6 selection.
At the parity-corrected time `N'' = N' + 1 + 1_{N' even}`, at least two
inside loops are available.  If the actual essential height at `N''` is zero,
then its loop is the *first* inside zero-mod-6 loop.

The point is the short window.  If `N'` is odd then `N'' = N'+1`; if `N'` is
even then `N'' = N'+2`, and the only possible earlier inside loop has height
`±2`, by the last essential transition.  Thus no earlier inside loop can have
nonzero height divisible by six.  The proof uses the actual certified loop
heights and `List.IsChain EssentialLoopStep`; it does not assume the desired
first-loop conclusion.

This is the deterministic event inclusion in Corollary 4.3.  It proves no
probability bound, conditional fair-sign law, or loop-count tail estimate.
-/

open scoped BigOperators
namespace SquareIce.RaySpinka.Cor43

open SquareIce.RaySpinka

noncomputable section

local instance cor43PropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The loop predicate in Corollary 4.3: contained in the test box and at an
integer height divisible by six. -/
def InsideZeroModSix {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (B : Finset (ℤ × ℤ)) (γ : EssentialLoopDatum h v) : Prop :=
  γ.certificate.enclosed ⊆ B ∧ γ.height % 6 = 0

/-- The first loop satisfying `InsideZeroModSix`, in outside-to-inside order.
The list index is zero-based; source time `m` corresponds to list index
`m-1` because the parent `L₀` is not in the list. -/
def firstInsideZeroModSixIndex? {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (B : Finset (ℤ × ℤ)) : List (EssentialLoopDatum h v) → Option ℕ
  | [] => none
  | γ :: L => if InsideZeroModSix B γ then some 0 else
      (firstInsideZeroModSixIndex? B L).map Nat.succ

/-- A found index denotes a genuine qualifying loop and no earlier loop
qualifies. -/
theorem firstInsideZeroModSixIndex?_some_spec {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {B : Finset (ℤ × ℤ)} {L : List (EssentialLoopDatum h v)} {i : ℕ}
    (hi : firstInsideZeroModSixIndex? B L = some i) :
    ∃ γ, L[i]? = some γ ∧ InsideZeroModSix B γ ∧
      ∀ j δ, j < i → L[j]? = some δ → ¬ InsideZeroModSix B δ := by
  induction L generalizing i with
  | nil => simp [firstInsideZeroModSixIndex?] at hi
  | cons γ L ih =>
      by_cases hγ : InsideZeroModSix B γ
      · simp [firstInsideZeroModSixIndex?, hγ] at hi
        subst i
        refine ⟨γ, by simp, hγ, ?_⟩
        intro j δ hj
        omega
      · simp [firstInsideZeroModSixIndex?, hγ, Option.map_eq_some_iff] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        obtain ⟨δ, hget, hδ, hbefore⟩ := ih hj
        refine ⟨δ, by simpa using hget, hδ, ?_⟩
        intro k ε hk hgetε
        cases k with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hgetε
            subst ε
            exact hγ
        | succ k =>
            apply hbefore k ε (by omega) (by simpa using hgetε)

/-- Exhibit a found index from its loop and the absence of earlier qualifiers. -/
theorem firstInsideZeroModSixIndex?_eq_some_of_spec {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {B : Finset (ℤ × ℤ)} {L : List (EssentialLoopDatum h v)} {i : ℕ}
    {γ : EssentialLoopDatum h v} (hget : L[i]? = some γ)
    (hγ : InsideZeroModSix B γ)
    (hbefore : ∀ j δ, j < i → L[j]? = some δ → ¬ InsideZeroModSix B δ) :
    firstInsideZeroModSixIndex? B L = some i := by
  induction L generalizing i with
  | nil => simp at hget
  | cons δ L ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst δ
          simp [firstInsideZeroModSixIndex?, hγ]
      | succ i =>
          have hδ : ¬ InsideZeroModSix B δ := by
            intro hδ
            exact hbefore 0 δ (by omega) (by simp) hδ
          simp only [List.getElem?_cons_succ] at hget
          have htail : ∀ j ε, j < i → L[j]? = some ε →
              ¬ InsideZeroModSix B ε := by
            intro j ε hj hgetε
            exact hbefore (j + 1) ε (by omega) (by simpa using hgetε)
          have hi := ih hget htail
          simp [firstInsideZeroModSixIndex?, hδ, hi]

/-- Before the first inside loop, every listed enclosed domain is outside the
box.  This is a direct index form of `firstInsideIndex?_some_spec`. -/
theorem not_subset_of_getElem?_before_firstInsideIndex {X : Type*}
    {B : Finset X} {L : List (Finset X)} {N' j : ℕ} {D : Finset X}
    (hi : firstInsideIndex? B L = some N') (hget : L[j]? = some D)
    (hj : j < N') : ¬ D ⊆ B := by
  obtain ⟨E, _hEget, _hE, hbefore⟩ := firstInsideIndex?_some_spec hi
  apply hbefore D
  have ht : (L.take N')[j]? = some D := by
    simp only [List.getElem?_take, if_pos hj, hget]
  obtain ⟨hjt, hjD⟩ := List.getElem?_eq_some_iff.mp ht
  exact List.mem_iff_getElem.mpr ⟨j, hjt, hjD⟩

/-- In a strongly nested trace, the first inside index and every later index
are inside the test box. -/
theorem subset_of_getElem?_of_firstInsideIndex_le {X : Type*}
    {B : Finset X} {L : List (Finset X)} {N' j : ℕ} {D : Finset X}
    (hn : NestedDomainChain L) (hi : firstInsideIndex? B L = some N')
    (hj : N' ≤ j) (hget : L[j]? = some D) : D ⊆ B := by
  induction L generalizing N' j with
  | nil => simp at hget
  | cons E L ih =>
      by_cases hE : E ⊆ B
      · simp [firstInsideIndex?, hE] at hi
        subst N'
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst D
            exact hE
        | succ j =>
            have hmem : D ∈ L := by
              obtain ⟨hlt, hD⟩ := List.getElem?_eq_some_iff.mp (by simpa using hget)
              exact List.mem_iff_getElem.mpr ⟨j, hlt, hD⟩
            exact (hn.subset_of_mem_tail hmem).trans hE
      · simp [firstInsideIndex?, hE, Option.map_eq_some_iff] at hi
        obtain ⟨N, hN, rfl⟩ := hi
        cases j with
        | zero => omega
        | succ j =>
            exact ih (N' := N) (j := j) hn.tail hN (by omega) (by simpa using hget)

/-- Essential-loop form of the preceding index lemma. -/
theorem enclosed_subset_of_getElem?_of_firstInsideIndex_le
    {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ} {B : Finset (ℤ × ℤ)}
    {L : List (EssentialLoopDatum h v)} {N' j : ℕ}
    {γ : EssentialLoopDatum h v}
    (hn : NestedDomainChain (essentialDomains L))
    (hi : firstInsideIndex? B (essentialDomains L) = some N')
    (hj : N' ≤ j) (hget : L[j]? = some γ) :
    γ.certificate.enclosed ⊆ B := by
  apply subset_of_getElem?_of_firstInsideIndex_le hn hi hj
  simp [essentialDomains, hget]

/-- **Deterministic Corollary 4.3 return geometry.**  Let `N'` be the first
inside index, suppose at least two inside loops occur, and let `n = N''`.
If the actual height of the parent-extended essential chain at source time
`n` is zero, then the first inside zero-mod-6 loop has list index `n-1`.
In particular its height is exactly zero, not merely zero modulo six. -/
theorem firstInsideZeroModSixIndex_of_return {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {parent : EssentialLoopDatum h v} {L : List (EssentialLoopDatum h v)}
    {B : Finset (ℤ × ℤ)} {N' n : ℕ}
    (hn : NestedDomainChain (essentialDomains L))
    (hfirst : firstInsideIndex? B (essentialDomains L) = some N')
    (hchain : List.IsChain EssentialLoopStep (parent :: L))
    (htwo : 2 ≤ insideCount B (essentialDomains L))
    (hn_def : n = zeroHeightWalkLength N')
    (hreturn : ((parent :: L)[n]?.map EssentialLoopDatum.height) = some 0) :
    firstInsideZeroModSixIndex? B L = some (n - 1) := by
  have hcount := insideCount_add_firstInsideIndex hn hfirst
  have hn_cases : n = N' + 1 ∨ n = N' + 2 := by
    subst n
    by_cases hN : Even N'
    · exact Or.inr (by simp [zeroHeightWalkLength, hN])
    · exact Or.inl (by simp [zeroHeightWalkLength, hN])
  have hnpos : 0 < n := by omega
  have hlength : (essentialDomains L).length = L.length := by
    simp [essentialDomains]
  have hnle : n ≤ L.length := by omega
  have hnlt : n - 1 < L.length := by omega
  obtain ⟨γ, hγfull, hγzero⟩ := Option.map_eq_some_iff.mp hreturn
  have hγfull' : (parent :: L)[(n - 1) + 1]? = some γ := by
    simpa [Nat.sub_add_cancel hnpos] using hγfull
  have hget : L[n - 1]? = some γ := by simpa using hγfull'
  have hγinside : γ.certificate.enclosed ⊆ B := by
    apply enclosed_subset_of_getElem?_of_firstInsideIndex_le hn hfirst _ hget
    omega
  have hγ : InsideZeroModSix B γ := by
    exact ⟨hγinside, by rw [hγzero]; norm_num⟩
  apply firstInsideZeroModSixIndex?_eq_some_of_spec hget hγ
  intro j δ hj hgetδ hδ
  by_cases hjN : j < N'
  · have hgetδdomains : (essentialDomains L)[j]? = some δ.certificate.enclosed := by
      simp [essentialDomains, hgetδ]
    exact (not_subset_of_getElem?_before_firstInsideIndex hfirst
      hgetδdomains hjN) hδ.1
  · have hjnext : j + 1 = n - 1 := by
      rcases hn_cases with hn_case | hn_case <;> omega
    obtain ⟨hjlt, hjδ⟩ := List.getElem?_eq_some_iff.mp hgetδ
    obtain ⟨_hnlt', hnγ⟩ := List.getElem?_eq_some_iff.mp hget
    have hprevFull : (parent :: L)[j + 1]? = some δ := by
      simpa using hgetδ
    have hnextFull : (parent :: L)[j + 1 + 1]? = some γ := by
      rw [show j + 1 + 1 = n by omega]
      exact hγfull
    obtain ⟨_hprevlt, hprevEq⟩ := List.getElem?_eq_some_iff.mp hprevFull
    obtain ⟨_hnextlt, hnextEq⟩ := List.getElem?_eq_some_iff.mp hnextFull
    have hrel := List.isChain_iff_getElem.mp hchain (j + 1) (by
      simp only [List.length_cons]
      omega)
    rw [hprevEq, hnextEq] at hrel
    have habs : |δ.height| = 2 := by
      have hstep := hrel.1
      rw [hγzero] at hstep
      simpa using hstep
    have hmod : δ.height % 6 ≠ 0 := by
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 2)).mp habs with htwo | htwo <;>
        omega
    exact hmod hδ.2

/-- Event-inclusion form of the return geometry.  The found loop is explicitly
present at the return index, is inside the box and zero modulo six, and its
integer height is exactly zero. -/
theorem exists_firstInsideZeroModSix_eq_zero_of_return
    {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {parent : EssentialLoopDatum h v} {L : List (EssentialLoopDatum h v)}
    {B : Finset (ℤ × ℤ)} {N' n : ℕ}
    (hn : NestedDomainChain (essentialDomains L))
    (hfirst : firstInsideIndex? B (essentialDomains L) = some N')
    (hchain : List.IsChain EssentialLoopStep (parent :: L))
    (htwo : 2 ≤ insideCount B (essentialDomains L))
    (hn_def : n = zeroHeightWalkLength N')
    (hreturn : ((parent :: L)[n]?.map EssentialLoopDatum.height) = some 0) :
    ∃ γ, firstInsideZeroModSixIndex? B L = some (n - 1) ∧
      L[n - 1]? = some γ ∧ InsideZeroModSix B γ ∧ γ.height = 0 := by
  have hindex := firstInsideZeroModSixIndex_of_return hn hfirst hchain htwo
    hn_def hreturn
  obtain ⟨δ, hgetδ, hδ, _hbefore⟩ := firstInsideZeroModSixIndex?_some_spec hindex
  obtain ⟨γ, hγfull, hγzero⟩ := Option.map_eq_some_iff.mp hreturn
  have hnpos : 0 < n := by
    rw [hn_def]
    exact zeroHeightWalkLength_pos N'
  have hγfull' : (parent :: L)[(n - 1) + 1]? = some γ := by
    simpa [Nat.sub_add_cancel hnpos] using hγfull
  have hgetγ : L[n - 1]? = some γ := by simpa using hγfull'
  have hδγ : δ = γ := Option.some.inj (hgetδ.symm.trans hgetγ)
  subst δ
  exact ⟨γ, hindex, hgetγ, hδ, hγzero⟩

/-- The same return statement for the project's domain-complete recursive
outermost essential trace. -/
theorem genuineEssentialTrace_firstInsideZeroModSixIndex_of_return
    {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ} {fuel N' n : ℕ}
    {parent : EssentialLoopDatum h v} {B : Finset (ℤ × ℤ)}
    (hfirst : firstInsideIndex? B
      (genuineDomainTrace fuel parent) = some N')
    (htwo : 2 ≤ insideCount B (genuineDomainTrace fuel parent))
    (hn_def : n = zeroHeightWalkLength N')
    (hreturn : ((parent :: genuineEssentialTrace fuel parent)[n]?.map
      EssentialLoopDatum.height) = some 0) :
    firstInsideZeroModSixIndex? B (genuineEssentialTrace fuel parent) =
      some (n - 1) := by
  exact firstInsideZeroModSixIndex_of_return
    (genuineDomainTrace_nested fuel parent) hfirst
    (genuineEssentialTrace_isChain fuel parent) htwo hn_def hreturn

end
end SquareIce.RaySpinka.Cor43
