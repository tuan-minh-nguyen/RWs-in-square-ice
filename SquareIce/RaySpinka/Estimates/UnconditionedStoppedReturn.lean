import SquareIce.RaySpinka.Estimates.Cor43SourceGeometry
import SquareIce.RaySpinka.Coupling.InitialLoopPosterior

set_option warningAsError true

/-!
# Unconditioned stopped-law signs and return

The surviving fibres used by the reflection argument are conditional laws.
This module retains their exact weights and disintegrates the unconditioned
`interiorUniformLaw` over the random, parity-corrected return time.  The
projected events survive only to that return time; no signs are invented after
the genuine exploration has stopped.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.UnconditionedStoppedReturn

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.Cor43GenuineProbability
open SquareIce.RaySpinka.Cor43SourceGeometry
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.FiniteAlternating
open LoopGeometry

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

private lemma probability_eq_expect_ite {α : Type*} [Fintype α]
    (μ : PMF α) (S : Set α) :
    Coupling.probability μ S = Coupling.expect μ (fun x => if x ∈ S then 1 else 0) := by
  classical
  unfold Coupling.probability Coupling.expect
  apply Finset.sum_congr rfl
  intro x _hx
  by_cases hx : x ∈ S <;> simp [hx]

/-- Exact expectation disintegration of a finite uniform law over a nonempty
subtype.  The factor is the subtype's unconditioned mass, not one. -/
theorem uniform_expect_subtype {α : Type*} [Fintype α] [Nonempty α]
    (p : α → Prop) [DecidablePred p] [Fintype {x // p x}] [Nonempty {x // p x}]
    (F : {x // p x} → ℝ) :
    Coupling.expect (PMF.uniformOfFintype α)
        (fun x => if hx : p x then F ⟨x, hx⟩ else 0) =
      ((Fintype.card {x // p x} : ℝ) / (Fintype.card α : ℝ)) *
        Coupling.expect (PMF.uniformOfFintype {x // p x}) F := by
  classical
  let S : Finset α := Finset.univ.filter p
  have hmem (x : α) : x ∈ S ↔ p x := by simp [S]
  have hsum : (∑ x : α, if hx : p x then F ⟨x, hx⟩ else 0) =
      ∑ x : {x // p x}, F x := by
    calc
      (∑ x : α, if hx : p x then F ⟨x, hx⟩ else 0) =
          ∑ x ∈ S, if hx : p x then F ⟨x, hx⟩ else 0 := by
            simp only [S, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro x _hx
            by_cases hx : p x <;> simp [hx]
      _ = ∑ x : {x // p x}, if hx : p x.1 then F ⟨x.1, hx⟩ else 0 :=
        Finset.sum_subtype S hmem _
      _ = ∑ x : {x // p x}, F x := by
        apply Finset.sum_congr rfl
        intro x _hx
        simp [x.2]
  have hE : (Fintype.card {x // p x} : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card {x // p x} ≠ 0)
  have hN : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  rw [expect_uniformOfFintype, Fintype.expect_eq_sum_div_card]
  change (∑ x : α, if hx : p x then F ⟨x, hx⟩ else 0) /
      (Fintype.card α : ℝ) = _
  rw [hsum, expect_uniformOfFintype, Fintype.expect_eq_sum_div_card]
  change (∑ x : {x // p x}, F x) / (Fintype.card α : ℝ) =
    ((Fintype.card {x // p x} : ℝ) / (Fintype.card α : ℝ)) *
      ((∑ x : {x // p x}, F x) / (Fintype.card {x // p x} : ℝ))
  field_simp

/-- Probability form of `uniform_expect_subtype`, for the literal preimage of
an event on the subtype. -/
theorem uniform_probability_subtype {α : Type*} [Fintype α] [Nonempty α]
    (p : α → Prop) [DecidablePred p] [Fintype {x // p x}] [Nonempty {x // p x}]
    (A : Set {x // p x}) :
    Coupling.probability (PMF.uniformOfFintype α)
        {x | ∃ hx : p x, (⟨x, hx⟩ : {x // p x}) ∈ A} =
      ((Fintype.card {x // p x} : ℝ) / (Fintype.card α : ℝ)) *
        Coupling.probability (PMF.uniformOfFintype {x // p x}) A := by
  classical
  rw [probability_eq_expect_ite, probability_eq_expect_ite]
  have h := uniform_expect_subtype p (fun x => if x ∈ A then (1 : ℝ) else 0)
  rw [← h]
  apply congrArg (Coupling.expect (PMF.uniformOfFintype α))
  funext x
  by_cases hx : p x
  · by_cases hA : (⟨x, hx⟩ : {x // p x}) ∈ A <;> simp [hx, hA]
  · simp [hx]

/-- Taking an available prefix of the fuel-bounded genuine trace. -/
theorem genuineEssentialTrace_take_of_le {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {m n : ℕ} (hmn : m ≤ n) :
    (genuineEssentialTrace n parent).take m = genuineEssentialTrace m parent := by
  have ht := genuineEssentialTrace_take_add m (n - m) parent
  rw [Nat.add_sub_of_le hmn] at ht
  exact ht

/-- A located first-inside index is unchanged by taking any later prefix. -/
theorem firstInsideIndex?_take {X : Type*} {B : Finset X}
    {L : List (Finset X)} {m j : ℕ}
    (hf : firstInsideIndex? B L = some j) (hjm : j < m) :
    firstInsideIndex? B (L.take m) = some j := by
  induction L generalizing m j with
  | nil => simp [firstInsideIndex?] at hf
  | cons D L ih =>
      by_cases hD : D ⊆ B
      · simp [firstInsideIndex?, hD] at hf
        subst j
        cases m with
        | zero => omega
        | succ m => simp [firstInsideIndex?, hD]
      · simp [firstInsideIndex?, hD, Option.map_eq_some_iff] at hf
        obtain ⟨j', hj', rfl⟩ := hf
        cases m with
        | zero => omega
        | succ m =>
            simp only [List.take_succ_cons, firstInsideIndex?, hD, ↓reduceIte, Option.map_eq_some_iff]
            exact ⟨j', ih hj' (by omega), rfl⟩

/-- The return geometry needs only availability of the corrected return time.
The original `2 ≤ insideCount` hypothesis is one way to prove this inequality,
but is false on the shorter odd-parity prefix itself. -/
theorem exists_firstInsideZeroModSix_eq_zero_of_return_of_length
    {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {parent : EssentialLoopDatum h v} {L : List (EssentialLoopDatum h v)}
    {B : Finset (ℤ × ℤ)} {N' n : ℕ}
    (hn : NestedDomainChain (essentialDomains L))
    (hfirst : firstInsideIndex? B (essentialDomains L) = some N')
    (hchain : List.IsChain EssentialLoopStep (parent :: L))
    (hn_def : n = zeroHeightWalkLength N') (hnle : n ≤ L.length)
    (hreturn : ((parent :: L)[n]?.map EssentialLoopDatum.height) = some 0) :
    ∃ γ, Cor43.firstInsideZeroModSixIndex? B L = some (n - 1) ∧
      L[n - 1]? = some γ ∧ Cor43.InsideZeroModSix B γ ∧ γ.height = 0 := by
  have hn_cases : n = N' + 1 ∨ n = N' + 2 := by
    subst n
    by_cases hN : Even N'
    · exact Or.inr (by simp [zeroHeightWalkLength, hN])
    · exact Or.inl (by simp [zeroHeightWalkLength, hN])
  have hnpos : 0 < n := by omega
  have hnlt : n - 1 < L.length := by omega
  obtain ⟨γ, hγfull, hγzero⟩ := Option.map_eq_some_iff.mp hreturn
  have hγfull' : (parent :: L)[(n - 1) + 1]? = some γ := by
    simpa [Nat.sub_add_cancel hnpos] using hγfull
  have hget : L[n - 1]? = some γ := by simpa using hγfull'
  have hγinside : γ.certificate.enclosed ⊆ B := by
    apply Cor43.enclosed_subset_of_getElem?_of_firstInsideIndex_le hn hfirst _ hget
    omega
  have hγ : Cor43.InsideZeroModSix B γ := by
    exact ⟨hγinside, by rw [hγzero]; norm_num⟩
  have hindex : Cor43.firstInsideZeroModSixIndex? B L = some (n - 1) := by
    apply Cor43.firstInsideZeroModSixIndex?_eq_some_of_spec hget hγ
    intro j δ hj hgetδ hδ
    by_cases hjN : j < N'
    · have hgetδdomains : (essentialDomains L)[j]? = some δ.certificate.enclosed := by
        simp [essentialDomains, hgetδ]
      exact (Cor43.not_subset_of_getElem?_before_firstInsideIndex hfirst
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
  exact ⟨γ, hindex, hget, hγ, hγzero⟩

/-- A found first-inside zero-mod-six loop in an available prefix is also the
first such loop in every later list. -/
theorem firstInsideZeroModSixIndex?_of_take {h : ℤ × ℤ → ℤ}
    {L : List (EssentialLoopDatum h v)} {B : Finset (ℤ × ℤ)} {m i : ℕ}
    (hi : Cor43.firstInsideZeroModSixIndex? B (L.take m) = some i) :
    Cor43.firstInsideZeroModSixIndex? B L = some i := by
  obtain ⟨δ, hget, hδ, hbefore⟩ :=
    Cor43.firstInsideZeroModSixIndex?_some_spec hi
  have him : i < m := by
    by_contra h
    rw [List.getElem?_take, if_neg h] at hget
    contradiction
  have hgetFull : L[i]? = some δ := by
    simpa [List.getElem?_take, him] using hget
  apply Cor43.firstInsideZeroModSixIndex?_eq_some_of_spec hgetFull hδ
  intro j ε hj hgetε
  apply hbefore j ε hj
  simpa [List.getElem?_take, show j < m by omega] using hgetε


/-- Literal preimage of a survival-fibre event in the complete interior. -/
def survivingFibrePreimage (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (A : Set (SurvivingExtension γ a H hH n)) : Set (InteriorExtension γ a H) :=
  {h | ∃ hh : (genuineEssentialTrace n (interiorRoot γ a H hH h)).length = n,
    (⟨h, hh⟩ : SurvivingExtension γ a H hH n) ∈ A}

/-- The conditional survival law is reweighted by its exact unconditioned
mass.  This is the applicability bridge absent from the surviving-fibre
statements. -/
theorem interiorUniformLaw_probability_survivingFibrePreimage
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)]
    [Fintype (SurvivingExtension γ a H hH n)]
    [Nonempty (SurvivingExtension γ a H hH n)]
    (A : Set (SurvivingExtension γ a H hH n)) :
    Coupling.probability (interiorUniformLaw γ a H)
        (survivingFibrePreimage γ a H hH n A) =
      ((Fintype.card (SurvivingExtension γ a H hH n) : ℝ) /
        (Fintype.card (InteriorExtension γ a H) : ℝ)) *
          Coupling.probability (survivingUniformLaw γ a H hH n) A := by
  let _ : Fintype {h : InteriorExtension γ a H //
      (genuineEssentialTrace n (interiorRoot γ a H hH h)).length = n} :=
    inferInstanceAs (Fintype (SurvivingExtension γ a H hH n))
  let _ : Nonempty {h : InteriorExtension γ a H //
      (genuineEssentialTrace n (interiorRoot γ a H hH h)).length = n} :=
    inferInstanceAs (Nonempty (SurvivingExtension γ a H hH n))
  exact uniform_probability_subtype _ A

/-- The history needed at the corrected return time: only the first-inside
index.  In particular, no false `2 ≤ insideCount` condition is imposed on an
odd-parity one-inside-loop prefix. -/
def returnHistoryFibre (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) (j : ℕ) :
    Set (SurvivingExtension γ a 0 h0 (2 * zeroHeightReturnIndex j)) :=
  {h | (stageHistory B γ a 0 h0 (2 * zeroHeightReturnIndex j) h.1).firstInsideIndex? =
    some j}

/-- The same history together with the literal fair-walk return at the
source's parity-corrected random time. -/
def returnSignFibre (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) (j : ℕ) :
    Set (SurvivingExtension γ a 0 h0 (2 * zeroHeightReturnIndex j)) :=
  {h | h ∈ returnHistoryFibre B γ a h0 j ∧
    walkEndpoint (fun i : Fin (2 * zeroHeightReturnIndex j) =>
      stageSignAt γ a 0 h0 (2 * zeroHeightReturnIndex j) h i.1) = 0}

/-- The unconditioned event projecting to a return-time history fibre. -/
def returnHistoryEvent (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) (j : ℕ) :
    Set (InteriorExtension γ a 0) :=
  survivingFibrePreimage γ a 0 h0 (2 * zeroHeightReturnIndex j)
    (returnHistoryFibre B γ a h0 j)

/-- Its return-sign refinement, still on the complete unconditioned interior. -/
def returnSuccessEvent (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) (j : ℕ) :
    Set (InteriorExtension γ a 0) :=
  survivingFibrePreimage γ a 0 h0 (2 * zeroHeightReturnIndex j)
    (returnSignFibre B γ a h0 j)

/-- Conditional fair-sign factorization at the corrected return time. -/
theorem survivingUniformLaw_probability_returnSignFibre
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (j : ℕ)
    (hgeom : StoppedHistoryGeometry γ a ha 0 h0 (2 * zeroHeightReturnIndex j))
    [Fintype (SurvivingExtension γ a 0 h0 (2 * zeroHeightReturnIndex j))]
    [Nonempty (SurvivingExtension γ a 0 h0 (2 * zeroHeightReturnIndex j))] :
    Coupling.probability (survivingUniformLaw γ a 0 h0 (2 * zeroHeightReturnIndex j))
        (returnSignFibre B γ a h0 j) =
      Coupling.probability (survivingUniformLaw γ a 0 h0 (2 * zeroHeightReturnIndex j))
        (returnHistoryFibre B γ a h0 j) * walkReturnProbability (zeroHeightReturnIndex j) := by
  classical
  let μ := survivingUniformLaw γ a 0 h0 (2 * zeroHeightReturnIndex j)
  let G : EssentialHistory B → ℝ := fun hist =>
    if hist.firstInsideIndex? = some j then 1 else 0
  rw [probability_eq_expect_ite]
  calc
    _ = Coupling.expect μ (fun h => G (stageHistory B γ a 0 h0
          (2 * zeroHeightReturnIndex j) h.1) *
        if walkEndpoint (fun i : Fin (2 * zeroHeightReturnIndex j) =>
            stageSignAt γ a 0 h0 (2 * zeroHeightReturnIndex j) h i.1) = 0
          then 1 else 0) := by
      apply congrArg (Coupling.expect μ)
      funext h
      by_cases hr : walkEndpoint (fun i : Fin (2 * zeroHeightReturnIndex j) =>
          stageSignAt γ a 0 h0 (2 * zeroHeightReturnIndex j) h i.1) = 0
      · simp [returnSignFibre, returnHistoryFibre, G, hr]
        rfl
      · simp [returnSignFibre, returnHistoryFibre, G, hr]
    _ = Coupling.expect μ (fun h => G (stageHistory B γ a 0 h0
          (2 * zeroHeightReturnIndex j) h.1)) *
        walkReturnProbability (zeroHeightReturnIndex j) :=
      survivingUniformLaw_history_mul_walkReturn B γ a ha 0 h0
        (zeroHeightReturnIndex j) hgeom G
    _ = Coupling.probability μ (returnHistoryFibre B γ a h0 j) *
        walkReturnProbability (zeroHeightReturnIndex j) := by
      rw [probability_eq_expect_ite]
      apply congrArg (fun X => X * walkReturnProbability (zeroHeightReturnIndex j))
      apply congrArg (Coupling.expect μ)
      funext h
      by_cases hg : firstInsideIndex? B (stageHistory B γ a 0 h0
          (2 * zeroHeightReturnIndex j) h.1).domains = some j <;>
        simp [G, returnHistoryFibre, EssentialHistory.firstInsideIndex?, hg]

/-- Exact-zero first-inside event on the complete interior, with no survival
conditioning at the final fuel. -/
def HasExactZeroFirstInsideOnInterior (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) (n : ℕ)
    (h : InteriorExtension γ a 0) : Prop :=
  ∃ i δ, Cor43.firstInsideZeroModSixIndex? B
      (genuineEssentialTrace n (interiorRoot γ a 0 h0 h)) = some i ∧
    (genuineEssentialTrace n (interiorRoot γ a 0 h0 h))[i]? = some δ ∧ δ.height = 0

/-- A source good history survives to its own corrected return time and
projects to the corresponding return-history event. -/
theorem mem_returnHistoryEvent_of_good
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    {n j : ℕ} {h : InteriorExtension γ a 0}
    (hg : GoodCor43History B j (stageHistory B γ a 0 h0 n h)) :
    h ∈ returnHistoryEvent B γ a h0 j := by
  let root := interiorRoot γ a 0 h0 h
  let L := genuineEssentialTrace n root
  let m := 2 * zeroHeightReturnIndex j
  have hcount : insideCount B (essentialDomains L) + j = L.length := by
    simpa [L, genuineDomainTrace, essentialDomains] using
      (insideCount_add_firstInsideIndex (genuineDomainTrace_nested n root) hg.1)
  have htwo : 2 ≤ insideCount B (essentialDomains L) := by
    simpa [L, stageHistory, genuineDomainTrace] using hg.2
  have hm_cases : m = j + 1 ∨ m = j + 2 := by
    dsimp [m]
    rw [two_mul_zeroHeightReturnIndex]
    by_cases hN : Even j
    · exact Or.inr (by simp [zeroHeightWalkLength, hN])
    · exact Or.inl (by simp [zeroHeightWalkLength, hN])
  have hmL : m ≤ L.length := by
    rcases hm_cases with hm | hm <;> omega
  have htake : L.take m = genuineEssentialTrace m root :=
    genuineEssentialTrace_take_of_le (Nat.le_trans hmL (genuineEssentialTrace_length_le n root))
  have hsurv : (genuineEssentialTrace m root).length = m := by
    rw [← htake, List.length_take_of_le hmL]
  change ∃ hh : (genuineEssentialTrace m root).length = m,
    (⟨h, hh⟩ : SurvivingExtension γ a 0 h0 m) ∈ returnHistoryFibre B γ a h0 j
  refine ⟨hsurv, ?_⟩
  change firstInsideIndex? B (essentialDomains (genuineEssentialTrace m root)) = some j
  have hjm : j < m := by
    have hp := zeroHeightReturnIndex_pos j
    dsimp [m]
    omega
  have hf := firstInsideIndex?_take (L := essentialDomains L) hg.1 hjm
  rw [← htake]
  simpa only [genuineDomainTrace, essentialDomains, List.map_take] using hf

/-- Every projected return-sign success gives the genuine exact-zero
first-inside loop in any later available trace. -/
theorem hasExactZeroFirstInsideOnInterior_of_returnSuccessEvent
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    {n j : ℕ} (hjn : 2 * zeroHeightReturnIndex j ≤ n)
    {h : InteriorExtension γ a 0} (hh : h ∈ returnSuccessEvent B γ a h0 j) :
    HasExactZeroFirstInsideOnInterior B γ a h0 n h := by
  let root := interiorRoot γ a 0 h0 h
  let m := 2 * zeroHeightReturnIndex j
  let L := genuineEssentialTrace n root
  let Lm := genuineEssentialTrace m root
  change ∃ hs : (genuineEssentialTrace m root).length = m,
    (⟨h, hs⟩ : SurvivingExtension γ a 0 h0 m) ∈ returnSignFibre B γ a h0 j at hh
  obtain ⟨hsurv, hfirst, hr⟩ := hh
  have hchain : List.IsChain EssentialLoopStep (root :: Lm) :=
    genuineEssentialTrace_isChain m root
  have hzero : walkEndpoint (Cor43.essentialWalkChoices
      (Cor43.essentialSignSequence root Lm) m) = 0 := hr
  have hreturn : ((root :: Lm)[m]?.map EssentialLoopDatum.height) = some 0 :=
    Cor43.traceHeight_eq_zero_of_walkEndpoint hchain rfl m (by rw [hsurv]) hzero
  obtain ⟨δ, hindex, hget, _hinside, hδ⟩ :=
    exists_firstInsideZeroModSix_eq_zero_of_return_of_length
      (genuineDomainTrace_nested m root) hfirst hchain
      (two_mul_zeroHeightReturnIndex j) (by rw [hsurv]) hreturn
  have htake : L.take m = Lm := genuineEssentialTrace_take_of_le hjn
  have hm : 0 < m := by
    have hp := zeroHeightReturnIndex_pos j
    dsimp [m]
    omega
  refine ⟨m - 1, δ, ?_, ?_, hδ⟩
  · apply firstInsideZeroModSixIndex?_of_take (m := m)
    rw [htake]
    exact hindex
  · have hgetTake : (L.take m)[m - 1]? = some δ := by rw [htake]; exact hget
    rw [List.getElem?_take, if_pos (by omega)] at hgetTake
    exact hgetTake


/-- This fuel-bounded trace really stopped: its last transition cannot be
produced by exhausting the numeric fuel. -/
def IsStoppedTrace {h : ℤ × ℤ → ℤ} (fuel : ℕ)
    (parent : EssentialLoopDatum h v) : Prop :=
  (genuineEssentialTrace fuel parent).length < fuel

/-- If a fuel-bounded trace stopped early, its terminal parent has no eligible
child under the genuine outermost selector. -/
theorem genuineOutermostEssentialGeometry?_none_of_isStoppedTrace
    {h : ℤ × ℤ → ℤ} (fuel : ℕ) (parent : EssentialLoopDatum h v)
    (hs : IsStoppedTrace fuel parent) :
    genuineOutermostEssentialGeometry? (stageParent parent fuel) = none := by
  induction fuel generalizing parent with
  | zero => simp [IsStoppedTrace] at hs
  | succ fuel ih =>
      cases hnext : genuineOutermostEssentialGeometry? parent with
      | none =>
          simpa [IsStoppedTrace, stageParent,
            genuineEssentialTrace_eq_nil_of_none hnext] using hnext
      | some γ =>
          let child := EssentialLoopDatum.ofGeometry γ parent
            (genuineOutermostEssentialGeometry?_eligible hnext)
          have ht : genuineEssentialTrace (fuel + 1) parent =
              child :: genuineEssentialTrace fuel child :=
            genuineEssentialTrace_eq_cons hnext
          have htail : IsStoppedTrace fuel child := by
            rw [IsStoppedTrace, ht, List.length_cons] at hs
            exact Nat.lt_of_succ_lt_succ hs
          have hi := ih child htail
          have hp : stageParent parent (fuel + 1) = stageParent child fuel := by
            unfold stageParent
            rw [ht, List.getLastD_cons]
          rw [hp]
          exact hi

/-- Stopped complete-interior version of the source loop-count event. -/
def StoppedBoundedGoodCor43History (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (n b : ℕ) (h : InteriorExtension γ a 0) : Prop :=
  IsStoppedTrace n (interiorRoot γ a 0 h0 h) ∧
    BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h)

private lemma mem_take_of_getElem?_of_lt {X : Type*} {L : List X}
    {m i : ℕ} {x : X} (hget : L[i]? = some x) (him : i < m) : x ∈ L.take m := by
  have ht : (L.take m)[i]? = some x := by
    rw [List.getElem?_take, if_pos him]
    exact hget
  obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp ht
  exact List.mem_iff_getElem.mpr ⟨i, hi, heq⟩

/-- First-inside indices on a list and any of its prefixes must agree. -/
theorem firstInsideIndex?_eq_of_take {X : Type*} {B : Finset X}
    {L : List (Finset X)} {m i j : ℕ}
    (hf : firstInsideIndex? B L = some j)
    (hp : firstInsideIndex? B (L.take m) = some i) : i = j := by
  obtain ⟨D, hgetD, hD, hbeforeI⟩ := firstInsideIndex?_some_spec hp
  obtain ⟨E, hgetE, hE, hbeforeJ⟩ := firstInsideIndex?_some_spec hf
  have him : i < m := by
    have hi := firstInsideIndex?_some_lt hp
    simp only [List.length_take] at hi
    omega
  have hgetDL : L[i]? = some D := by
    simpa [List.getElem?_take, him] using hgetD
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · exact (hbeforeJ D (mem_take_of_getElem?_of_lt hgetDL hij)) hD
  · have hjim : j < m := by omega
    have hgetET : (L.take m)[j]? = some E := by
      rw [List.getElem?_take, if_pos hjim]
      exact hgetE
    exact (hbeforeI E (mem_take_of_getElem?_of_lt hgetET hji)) hE

/-- Monotonicity of the parity-corrected source return time. -/
theorem zeroHeightWalkLength_mono {i j : ℕ} (hij : i < j) :
    zeroHeightWalkLength i ≤ zeroHeightWalkLength j := by
  unfold zeroHeightWalkLength
  split <;> split <;> omega

/-- Finite probability of a disjoint bounded family as a sum. -/
theorem probability_eq_sum_of_bounded_partition {α : Type*} [Fintype α]
    (μ : PMF α) (S : ℕ → Set α) (U : Set α) (b : ℕ)
    (hmem : ∀ h, h ∈ U ↔ ∃ j ≤ b, h ∈ S j)
    (hdisjoint : ∀ h i j, i ≠ j → h ∈ S i → h ∈ S j → False) :
    Coupling.probability μ U = ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (S j) := by
  classical
  unfold Coupling.probability
  calc
    (∑ h, U.indicator (fun x => (μ x).toReal) h) =
        ∑ h, ∑ j ∈ Finset.range (b + 1), (S j).indicator (fun x => (μ x).toReal) h := by
      apply Finset.sum_congr rfl
      intro h _hh
      by_cases hU : h ∈ U
      · obtain ⟨j, hj, hSj⟩ := (hmem h).mp hU
        rw [Set.indicator_of_mem hU]
        rw [Finset.sum_eq_single j]
        · rw [Set.indicator_of_mem hSj]
        · intro j' hj' hne
          have hnSj : h ∉ S j' := by
            intro hSj'
            exact hdisjoint h j j' (Ne.symm hne) hSj hSj'
          rw [Set.indicator_of_notMem hnSj _]
        · intro hj'
          exfalso
          apply hj'
          exact Finset.mem_range.mpr (by omega)
      · have hnone : ∀ j ∈ Finset.range (b + 1), h ∉ S j := by
          intro j hj hSj
          apply hU
          apply (hmem h).mpr
          exact ⟨j, by have hjb := Finset.mem_range.mp hj; omega, hSj⟩
        rw [Set.indicator_of_notMem hU _]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        rw [Set.indicator_of_notMem (hnone j hj) _]
    _ = ∑ j ∈ Finset.range (b + 1), ∑ h, (S j).indicator (fun x => (μ x).toReal) h :=
      Finset.sum_comm


/-- Good nested-domain statistics persist on every prefix long enough to
contain two inside loops.  No bound on the total number of loops is needed. -/
theorem goodCor43History_domains_take {B : Finset (ℤ × ℤ)}
    {L : List (Finset (ℤ × ℤ))} (hn : NestedDomainChain L) {j n : ℕ}
    (hjn : j + 2 ≤ n)
    (hg : firstInsideIndex? B L = some j ∧ 2 ≤ insideCount B L) :
    firstInsideIndex? B (L.take n) = some j ∧ 2 ≤ insideCount B (L.take n) := by
  have hcount := insideCount_add_firstInsideIndex hn hg.1
  have hfull : j + 2 ≤ L.length := by omega
  have hfirst : firstInsideIndex? B (L.take n) = some j :=
    firstInsideIndex?_take hg.1 (by omega)
  have htakeCount := insideCount_add_firstInsideIndex (hn.take n) hfirst
  have hlen : j + 2 ≤ (L.take n).length := by
    simp only [List.length_take]
    omega
  exact ⟨hfirst, by omega⟩

/-- Once the genuine trace has stopped, increasing fuel changes nothing. -/
theorem genuineEssentialTrace_eq_of_isStoppedTrace_of_le {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {F n : ℕ}
    (hFn : F ≤ n) (hs : IsStoppedTrace F parent) :
    genuineEssentialTrace n parent = genuineEssentialTrace F parent := by
  have htake : (genuineEssentialTrace n parent).take F =
      genuineEssentialTrace F parent := genuineEssentialTrace_take_of_le hFn
  have hnone := genuineOutermostEssentialGeometry?_none_of_isStoppedTrace F parent hs
  have htail : genuineEssentialTrace (n - F) (stageParent parent F) = [] := by
    cases hNF : n - F with
    | zero => rfl
    | succ d => exact genuineEssentialTrace_eq_nil_of_none hnone
  have hdrop := genuineEssentialTrace_drop_eq F (n - F) parent
  rw [Nat.add_sub_of_le hFn, htail] at hdrop
  calc
    genuineEssentialTrace n parent =
        (genuineEssentialTrace n parent).take F ++
          (genuineEssentialTrace n parent).drop F := (List.take_append_drop F _).symm
    _ = genuineEssentialTrace F parent ++ [] := by rw [htake, hdrop]
    _ = genuineEssentialTrace F parent := List.append_nil _

/-- A genuine trace stopped at an arbitrary per-configuration fuel and good at
that fuel remains good on every sufficiently long fuel-bounded trace. -/
def CompleteGoodCor43History (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (j : ℕ) (h : InteriorExtension γ a 0) : Prop :=
  ∃ F, IsStoppedTrace F (interiorRoot γ a 0 h0 h) ∧
    GoodCor43History B j (stageHistory B γ a 0 h0 F h)

/-- The source's global bounded loop-count event on the actual full stopped
trace, with no uniform bound on `M = N+N'`. -/
def CompleteBoundedGoodCor43History (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (b : ℕ) (h : InteriorExtension γ a 0) : Prop :=
  ∃ F, IsStoppedTrace F (interiorRoot γ a 0 h0 h) ∧
    BoundedGoodCor43History B b (stageHistory B γ a 0 h0 F h)

/-- Transfer one complete stopped good history to any observation fuel long
enough for two inside loops. -/
theorem good_stageHistory_of_completeGood
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    {n j : ℕ} (hjn : j + 2 ≤ n) {h : InteriorExtension γ a 0}
    (hh : CompleteGoodCor43History B γ a h0 j h) :
    GoodCor43History B j (stageHistory B γ a 0 h0 n h) := by
  obtain ⟨F, hs, hg⟩ := hh
  by_cases hnF : n ≤ F
  · have htake : (genuineEssentialTrace n (interiorRoot γ a 0 h0 h)) =
        (genuineEssentialTrace F (interiorRoot γ a 0 h0 h)).take n :=
      (genuineEssentialTrace_take_of_le hnF).symm
    change firstInsideIndex? B (essentialDomains
      (genuineEssentialTrace n (interiorRoot γ a 0 h0 h))) = some j ∧
        2 ≤ insideCount B (essentialDomains
          (genuineEssentialTrace n (interiorRoot γ a 0 h0 h)))
    rw [htake]
    simpa only [genuineDomainTrace, essentialDomains, List.map_take] using
      (goodCor43History_domains_take (genuineDomainTrace_nested F
        (interiorRoot γ a 0 h0 h)) hjn hg)
  · have hFn : F ≤ n := by omega
    have heq := genuineEssentialTrace_eq_of_isStoppedTrace_of_le hFn hs
    change firstInsideIndex? B (essentialDomains
      (genuineEssentialTrace n (interiorRoot γ a 0 h0 h))) = some j ∧
        2 ≤ insideCount B (essentialDomains
          (genuineEssentialTrace n (interiorRoot γ a 0 h0 h)))
    rw [heq]
    exact hg

/-- The literal complete stopped source event is contained in the truncated
unconditioned event consumed by the return calculation. -/
theorem boundedGood_stageHistory_of_completeBoundedGood
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    {n b : ℕ} (hbn : b + 2 ≤ n) {h : InteriorExtension γ a 0}
    (hh : CompleteBoundedGoodCor43History B γ a h0 b h) :
    BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h) := by
  obtain ⟨F, hs, j, hjb, hg⟩ := hh
  refine ⟨j, hjb, good_stageHistory_of_completeGood B γ a h0 (j := j)
    (n := n) (by omega) ?_⟩
  exact ⟨F, hs, hg⟩

/-- One projected return-history fibre has the source central-binomial return
factor after exact reweighting to the complete interior law. -/
private theorem probability_returnHistory_mul_le_returnSuccess_of_nonempty
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (j b : ℕ) (hjb : j ≤ b)
    (hgeom : StoppedHistoryGeometry γ a ha 0 h0 (2 * zeroHeightReturnIndex j))
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    [Fintype (SurvivingExtension γ a 0 h0 (2 * zeroHeightReturnIndex j))]
    [Nonempty (SurvivingExtension γ a 0 h0 (2 * zeroHeightReturnIndex j))] :
    (1 / (2 * Real.sqrt (b + 2))) *
        Coupling.probability (interiorUniformLaw γ a 0) (returnHistoryEvent B γ a h0 j) ≤
      Coupling.probability (interiorUniformLaw γ a 0) (returnSuccessEvent B γ a h0 j) := by
  classical
  let μ := interiorUniformLaw γ a 0
  let ν := survivingUniformLaw γ a 0 h0 (2 * zeroHeightReturnIndex j)
  let w : ℝ := (Fintype.card (SurvivingExtension γ a 0 h0
    (2 * zeroHeightReturnIndex j)) : ℝ) / (Fintype.card (InteriorExtension γ a 0) : ℝ)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hhist : Coupling.probability μ (returnHistoryEvent B γ a h0 j) =
      w * Coupling.probability ν (returnHistoryFibre B γ a h0 j) := by
    simpa [μ, ν, w, returnHistoryEvent] using
      (interiorUniformLaw_probability_survivingFibrePreimage γ a 0 h0
        (2 * zeroHeightReturnIndex j) (returnHistoryFibre B γ a h0 j))
  have hsuccess : Coupling.probability μ (returnSuccessEvent B γ a h0 j) =
      w * Coupling.probability ν (returnSignFibre B γ a h0 j) := by
    simpa [μ, ν, w, returnSuccessEvent] using
      (interiorUniformLaw_probability_survivingFibrePreimage γ a 0 h0
        (2 * zeroHeightReturnIndex j) (returnSignFibre B γ a h0 j))
  have hcond := survivingUniformLaw_probability_returnSignFibre
    B γ a ha h0 j hgeom
  have hret := walkReturnProbability_ge_inv_two_sqrt_of_le
    (k := zeroHeightReturnIndex j) (B := zeroHeightWalkLength j)
    (by have hp := zeroHeightReturnIndex_pos j; omega)
    (by have hk := two_mul_zeroHeightReturnIndex j; omega)
  have hlen : zeroHeightWalkLength j ≤ b + 2 := by
    unfold zeroHeightWalkLength
    split <;> omega
  have hsqrt : Real.sqrt (zeroHeightWalkLength j) ≤ Real.sqrt (b + 2) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast hlen
  have hsqrtpos : 0 < Real.sqrt (zeroHeightWalkLength j) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast zeroHeightWalkLength_pos j
  have hfrac : 1 / (2 * Real.sqrt (b + 2)) ≤
      1 / (2 * Real.sqrt (zeroHeightWalkLength j)) := by
    apply one_div_le_one_div_of_le
      (by positivity : (0 : ℝ) < 2 * Real.sqrt (zeroHeightWalkLength j))
    exact mul_le_mul_of_nonneg_left hsqrt (by norm_num)
  have hpnonneg : 0 ≤ Coupling.probability ν (returnHistoryFibre B γ a h0 j) :=
    Coupling.probability_nonneg ν _
  calc
    (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ
        (returnHistoryEvent B γ a h0 j) =
        (1 / (2 * Real.sqrt (b + 2))) *
          (w * Coupling.probability ν (returnHistoryFibre B γ a h0 j)) := by rw [hhist]
    _ = w * ((1 / (2 * Real.sqrt (b + 2))) *
        Coupling.probability ν (returnHistoryFibre B γ a h0 j)) := by ring
    _ ≤ w * Coupling.probability ν (returnSignFibre B γ a h0 j) := by
      apply mul_le_mul_of_nonneg_left _ hw
      calc
        (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability ν
            (returnHistoryFibre B γ a h0 j) =
            Coupling.probability ν (returnHistoryFibre B γ a h0 j) *
              (1 / (2 * Real.sqrt (b + 2))) := by ring
        _ ≤ Coupling.probability ν (returnHistoryFibre B γ a h0 j) *
            (1 / (2 * Real.sqrt (zeroHeightWalkLength j))) :=
          mul_le_mul_of_nonneg_left hfrac hpnonneg
        _ ≤ Coupling.probability ν (returnHistoryFibre B γ a h0 j) *
            walkReturnProbability (zeroHeightReturnIndex j) :=
          mul_le_mul_of_nonneg_left hret hpnonneg
        _ = Coupling.probability ν (returnSignFibre B γ a h0 j) := hcond.symm
    _ = Coupling.probability μ (returnSuccessEvent B γ a h0 j) := hsuccess.symm

/-- An empty corrected-return fibre has zero projected return-history mass.
The right-hand side needs no nonnegativity or normalization hypothesis beyond
the probability axioms on the complete interior law. -/
theorem probability_returnHistory_mul_le_returnSuccess_of_isEmpty
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) (j b : ℕ)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    (hempty : IsEmpty (SurvivingExtension γ a 0 h0
      (2 * zeroHeightReturnIndex j))) :
    (1 / (2 * Real.sqrt (b + 2))) *
        Coupling.probability (interiorUniformLaw γ a 0)
          (returnHistoryEvent B γ a h0 j) ≤
      Coupling.probability (interiorUniformLaw γ a 0)
        (returnSuccessEvent B γ a h0 j) := by
  let _ : Fintype (SurvivingExtension γ a 0 h0
    (2 * zeroHeightReturnIndex j)) :=
    survivingExtensionFintype γ a 0 h0 (2 * zeroHeightReturnIndex j)
  have hhist : returnHistoryEvent B γ a h0 j = ∅ := by
    ext h
    constructor
    · intro hh
      obtain ⟨hs, _hfibre⟩ := hh
      exact (hempty.false ⟨h, hs⟩).elim
    · intro hh
      simp only [Set.mem_empty_iff_false] at hh
  rw [hhist]
  have hzero : Coupling.probability (interiorUniformLaw γ a 0)
      (∅ : Set (InteriorExtension γ a 0)) = 0 := by
    simp [Coupling.probability]
  rw [hzero, mul_zero]
  exact Coupling.probability_nonneg _ _

/-- One projected return-history fibre has the source central-binomial return
factor after exact reweighting, without supposing that the fibre is nonempty.
Reflection geometry is required only in the nonempty case. -/
theorem probability_returnHistory_mul_le_returnSuccess
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (j b : ℕ) (hjb : j ≤ b)
    (hgeom : Nonempty (SurvivingExtension γ a 0 h0
      (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry γ a ha 0 h0 (2 * zeroHeightReturnIndex j))
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)] :
    (1 / (2 * Real.sqrt (b + 2))) *
        Coupling.probability (interiorUniformLaw γ a 0)
          (returnHistoryEvent B γ a h0 j) ≤
      Coupling.probability (interiorUniformLaw γ a 0)
        (returnSuccessEvent B γ a h0 j) := by
  let _ : Fintype (SurvivingExtension γ a 0 h0
    (2 * zeroHeightReturnIndex j)) :=
    survivingExtensionFintype γ a 0 h0 (2 * zeroHeightReturnIndex j)
  cases isEmpty_or_nonempty (SurvivingExtension γ a 0 h0
      (2 * zeroHeightReturnIndex j)) with
  | inl hempty =>
      exact probability_returnHistory_mul_le_returnSuccess_of_isEmpty
        B γ a h0 j b hempty
  | inr hnonempty =>
      let _ : Nonempty (SurvivingExtension γ a 0 h0
        (2 * zeroHeightReturnIndex j)) := hnonempty
      exact probability_returnHistory_mul_le_returnSuccess_of_nonempty
        B γ a ha h0 j b hjb (hgeom hnonempty)

/-- We sum the return estimate over the possible first entrance times.
Empty fibres contribute zero. -/
theorem probability_boundedGood_exactZeroFirstInsideOnInterior_uniform_lower
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (n b : ℕ)
    (hdepth : ∀ j ≤ b, 2 * zeroHeightReturnIndex j ≤ n)
    (hgeom : ∀ j ≤ b, Nonempty (SurvivingExtension γ a 0 h0
      (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry γ a ha 0 h0 (2 * zeroHeightReturnIndex j))
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    (hgood : 1 / 2 ≤ Coupling.probability (interiorUniformLaw γ a 0)
      {h | BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h)}) :
    1 / (4 * Real.sqrt (b + 2)) ≤
      Coupling.probability (interiorUniformLaw γ a 0)
        {h | HasExactZeroFirstInsideOnInterior B γ a h0 n h} := by
  classical
  let μ := interiorUniformLaw γ a 0
  let S : ℕ → Set (InteriorExtension γ a 0) := fun j => returnHistoryEvent B γ a h0 j
  let T : ℕ → Set (InteriorExtension γ a 0) := fun j => returnSuccessEvent B γ a h0 j
  let U : Set (InteriorExtension γ a 0) := {h | ∃ j ≤ b, h ∈ S j}
  let V : Set (InteriorExtension γ a 0) := {h | ∃ j ≤ b, h ∈ T j}
  let G : Set (InteriorExtension γ a 0) :=
    {h | BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h)}
  let Z : Set (InteriorExtension γ a 0) :=
    {h | HasExactZeroFirstInsideOnInterior B γ a h0 n h}
  have hdisjointS (h) (i j : ℕ) (hij : i ≠ j) (hi : h ∈ S i) (hj : h ∈ S j) : False := by
    have hkey : ∀ i' j' : ℕ, i' < j' → h ∈ S i' → h ∈ S j' → False := by
      intro i' j' hlt hi' hj'
      change h ∈ returnHistoryEvent B γ a h0 i' at hi'
      change h ∈ returnHistoryEvent B γ a h0 j' at hj'
      obtain ⟨_, hi'⟩ := hi'
      obtain ⟨_, hj'⟩ := hj'
      let root := interiorRoot γ a 0 h0 h
      let mi := 2 * zeroHeightReturnIndex i'
      let mj := 2 * zeroHeightReturnIndex j'
      let L := genuineEssentialTrace mj root
      change firstInsideIndex? B (essentialDomains
        (genuineEssentialTrace mi root)) = some i' at hi'
      change firstInsideIndex? B (essentialDomains L) = some j' at hj'
      have hm : mi ≤ mj := by
        dsimp [mi, mj]
        rw [two_mul_zeroHeightReturnIndex, two_mul_zeroHeightReturnIndex]
        exact zeroHeightWalkLength_mono hlt
      have htake : L.take mi = genuineEssentialTrace mi root :=
        genuineEssentialTrace_take_of_le hm
      have hp : firstInsideIndex? B ((essentialDomains L).take mi) = some i' := by
        rw [show (essentialDomains L).take mi = essentialDomains (L.take mi) by
          exact List.map_take.symm, htake]
        exact hi'
      have heq : i' = j' := firstInsideIndex?_eq_of_take hj' hp
      exact (Nat.ne_of_lt hlt) heq
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact hkey i j hlt hi hj
    · exact hkey j i hlt hj hi
  have hTS (j : ℕ) : T j ⊆ S j := by
    intro h hh
    change h ∈ returnSuccessEvent B γ a h0 j at hh
    change h ∈ returnHistoryEvent B γ a h0 j
    obtain ⟨hs, hfirst, _hr⟩ := hh
    exact ⟨hs, hfirst⟩
  have hdisjointT (h) (i j : ℕ) (hij : i ≠ j) (hi : h ∈ T i) (hj : h ∈ T j) : False :=
    hdisjointS h i j hij (hTS i hi) (hTS j hj)
  have hsumU : Coupling.probability μ U =
      ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (S j) :=
    probability_eq_sum_of_bounded_partition μ S U b (fun _ => Iff.rfl) hdisjointS
  have hsumV : Coupling.probability μ V =
      ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (T j) :=
    probability_eq_sum_of_bounded_partition μ T V b (fun _ => Iff.rfl) hdisjointT
  have hGU : G ⊆ U := by
    intro h hh
    obtain ⟨j, hjb, hgj⟩ := hh
    exact ⟨j, hjb, mem_returnHistoryEvent_of_good B γ a h0 hgj⟩
  have hVZ : V ⊆ Z := by
    intro h hh
    obtain ⟨j, hjb, hj⟩ := hh
    exact hasExactZeroFirstInsideOnInterior_of_returnSuccessEvent
      B γ a h0 (hdepth j hjb) hj
  have hgood' : 1 / 2 ≤ Coupling.probability μ G := by simpa [G, μ] using hgood
  have hterm (j : ℕ) (hj : j ∈ Finset.range (b + 1)) :
      (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ (S j) ≤
        Coupling.probability μ (T j) := by
    have hjb : j ≤ b := by
      have hlt := Finset.mem_range.mp hj
      omega
    exact probability_returnHistory_mul_le_returnSuccess
      B γ a ha h0 j b hjb (hgeom j hjb)
  have hc : (0 : ℝ) ≤ 1 / (2 * Real.sqrt (b + 2)) := by positivity
  calc
    1 / (4 * Real.sqrt (b + 2)) =
        (1 / (2 * Real.sqrt (b + 2))) * (1 / 2 : ℝ) := by ring
    _ ≤ (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ G :=
      mul_le_mul_of_nonneg_left hgood' hc
    _ ≤ (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ U :=
      mul_le_mul_of_nonneg_left (Coupling.probability_mono hGU) hc
    _ = (1 / (2 * Real.sqrt (b + 2))) *
        ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (S j) := by rw [hsumU]
    _ = ∑ j ∈ Finset.range (b + 1),
        (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ (S j) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (T j) :=
      Finset.sum_le_sum hterm
    _ = Coupling.probability μ V := hsumV.symm
    _ ≤ Coupling.probability μ Z := Coupling.probability_mono hVZ
    _ = Coupling.probability (interiorUniformLaw γ a 0)
        {h | HasExactZeroFirstInsideOnInterior B γ a h0 n h} := rfl

/-- Fixed-fuel stopped form, retained as a corollary of the genuinely weaker
bounded-history theorem. -/
theorem probability_stoppedBoundedGood_exactZeroFirstInsideOnInterior_uniform_lower
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (n b : ℕ)
    (hdepth : ∀ j ≤ b, 2 * zeroHeightReturnIndex j ≤ n)
    (hgeom : ∀ j ≤ b, Nonempty (SurvivingExtension γ a 0 h0
      (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry γ a ha 0 h0 (2 * zeroHeightReturnIndex j))
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    (hgood : 1 / 2 ≤ Coupling.probability (interiorUniformLaw γ a 0)
      {h | StoppedBoundedGoodCor43History B γ a h0 n b h}) :
    1 / (4 * Real.sqrt (b + 2)) ≤
      Coupling.probability (interiorUniformLaw γ a 0)
        {h | HasExactZeroFirstInsideOnInterior B γ a h0 n h} := by
  have hmono : Coupling.probability (interiorUniformLaw γ a 0)
      {h | StoppedBoundedGoodCor43History B γ a h0 n b h} ≤
    Coupling.probability (interiorUniformLaw γ a 0)
      {h | BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h)} := by
    apply Coupling.probability_mono
    intro h hh
    exact hh.2
  apply probability_boundedGood_exactZeroFirstInsideOnInterior_uniform_lower
    B γ a ha h0 n b hdepth hgeom
  exact hgood.trans hmono

/-- Strict positivity of the same unconditioned global-return event. -/
theorem probability_stoppedBoundedGood_exactZeroFirstInsideOnInterior_pos
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (n b : ℕ)
    (hdepth : ∀ j ≤ b, 2 * zeroHeightReturnIndex j ≤ n)
    (hgeom : ∀ j ≤ b, Nonempty (SurvivingExtension γ a 0 h0
      (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry γ a ha 0 h0 (2 * zeroHeightReturnIndex j))
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    (hgood : 1 / 2 ≤ Coupling.probability (interiorUniformLaw γ a 0)
      {h | StoppedBoundedGoodCor43History B γ a h0 n b h}) :
    0 < Coupling.probability (interiorUniformLaw γ a 0)
      {h | HasExactZeroFirstInsideOnInterior B γ a h0 n h} := by
  have hp : 0 < 1 / (4 * Real.sqrt (b + 2)) := by positivity
  exact hp.trans_le
    (probability_stoppedBoundedGood_exactZeroFirstInsideOnInterior_uniform_lower
      B γ a ha h0 n b hdepth hgeom hgood)


/-- Finite real probabilities transport exactly through an identified PMF map. -/
theorem probability_comp_of_map {α β : Type*} [Fintype α] [Fintype β]
    (γ : PMF α) (μ : PMF β) (g : α → β) (hmap : γ.map g = μ) (S : Set β) :
    Coupling.probability γ (g ⁻¹' S) = Coupling.probability μ S := by
  classical
  rw [probability_eq_expect_ite, probability_eq_expect_ite]
  have h := Coupling.expect_comp_of_map γ μ g hmap
    (fun y => if y ∈ S then (1 : ℝ) else 0)
  rw [← h]
  apply congrArg (Coupling.expect γ)
  funext x
  rfl

/-- The initial alternating-boundary-law client.  Both the loop-count input
and the exact-zero conclusion live on the actual `uniformHeight01Law`, via the
proved equivalence with `interiorUniformLaw`; neither is conditioned on a
surviving fibre. -/
theorem probability_initialHeight01_completeBoundedGood_exactZeroFirstInside_uniform_lower
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (hD : FiniteSimplyConnected γ.enclosed)
    (h0 : (0 : ℤ) % 2 = 0) (n b : ℕ) (hbn : b + 2 ≤ n)
    (hdepth : ∀ j ≤ b, 2 * zeroHeightReturnIndex j ≤ n)
    (hgeom : ∀ j ≤ b, Nonempty (SurvivingExtension γ a 0 h0
      (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry γ a ha 0 h0 (2 * zeroHeightReturnIndex j))
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    [Fintype (Height01 γ.enclosed)]
    (hgood : 1 / 2 ≤ Coupling.probability (uniformHeight01Law γ.enclosed hD)
      ((initialInteriorEquiv γ a ha hγ) ⁻¹'
        {h | CompleteBoundedGoodCor43History B γ a h0 b h})) :
    1 / (4 * Real.sqrt (b + 2)) ≤
      Coupling.probability (uniformHeight01Law γ.enclosed hD)
        ((initialInteriorEquiv γ a ha hγ) ⁻¹'
          {h | HasExactZeroFirstInsideOnInterior B γ a h0 n h}) := by
  let e := initialInteriorEquiv γ a ha hγ
  have hmap := uniformHeight01Law_map_initialInteriorEquiv γ a ha hγ hD
  have hprob := probability_comp_of_map (uniformHeight01Law γ.enclosed hD)
    (interiorUniformLaw γ a 0) e hmap
  rw [hprob] at hgood ⊢
  apply probability_boundedGood_exactZeroFirstInsideOnInterior_uniform_lower
    B γ a ha h0 n b hdepth hgeom
  exact hgood.trans (Coupling.probability_mono fun h hh =>
    boundedGood_stageHistory_of_completeBoundedGood B γ a h0 hbn hh)

/-- The source's complete stopped loop-count event, written with its actual
`N = insideCount` and `N' = outsideCount`.  In particular this does not assert
`M ≤ b+2`, fixed-fuel survival, enclosure of the test box, or a scale gate. -/
def CompleteSourceLoopCountEvent (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (b : ℕ) (h : InteriorExtension γ a 0) : Prop :=
  ∃ F, IsStoppedTrace F (interiorRoot γ a 0 h0 h) ∧
    2 ≤ insideCount B (genuineDomainTrace F (interiorRoot γ a 0 h0 h)) ∧
    outsideCount B (genuineDomainTrace F (interiorRoot γ a 0 h0 h)) ≤ b

/-- On a stopped nested trace, `{N ≥ 2, N' ≤ b}` is exactly the complete
bounded good history.  The outside count is the first-inside index; no global
bound on `M = N+N'` is imposed. -/
theorem completeSourceLoopCountEvent_iff_completeBoundedGood
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (b : ℕ) (h : InteriorExtension γ a 0) :
    CompleteSourceLoopCountEvent B γ a h0 b h ↔
      CompleteBoundedGoodCor43History B γ a h0 b h := by
  let root := interiorRoot γ a 0 h0 h
  constructor
  · rintro ⟨F, hs, hN, hN'⟩
    let D := genuineDomainTrace F root
    have hn : NestedDomainChain D := genuineDomainTrace_nested F root
    cases hfirst : firstInsideIndex? B D with
    | none =>
        have hzero : insideCount B D = 0 :=
          insideCount_eq_zero_of_firstInsideIndex_none hfirst
        change 2 ≤ insideCount B D at hN
        omega
    | some j =>
        have hout : outsideCount B D = j := outsideCount_eq_firstInsideIndex hn hfirst
        refine ⟨F, hs, j, ?_, ?_⟩
        · change outsideCount B D ≤ b at hN'
          omega
        · change firstInsideIndex? B D = some j ∧ 2 ≤ insideCount B D
          exact ⟨hfirst, hN⟩
  · rintro ⟨F, hs, j, hjb, hgood⟩
    refine ⟨F, hs, hgood.2, ?_⟩
    have hout := outsideCount_eq_firstInsideIndex
      (genuineDomainTrace_nested F root) hgood.1
    change outsideCount B (genuineDomainTrace F root) ≤ b
    omega

/-- We apply the return estimate at depth `loopCountBound G C + 2`. -/
theorem probability_sourceDomain_unconditioned_stopped_returnDepth_exactZeroFirstInside_uniform_lower
    {K a s : ℕ} (G : DomainData v K a s) (C : ℕ)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (ha : a0.1 ∈ G.current.circuit)
    (h0 : (0 : ℤ) % 2 = 0)
    (hgeom : ∀ j ≤ loopCountBound G C, Nonempty (SurvivingExtension G.current a0 0 h0
      (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry G.current a0 ha 0 h0 (2 * zeroHeightReturnIndex j))
    [Fintype (InteriorExtension G.current a0 0)] [Nonempty (InteriorExtension G.current a0 0)]
    (hgood : 1 / 2 ≤ Coupling.probability (interiorUniformLaw G.current a0 0)
      {h | CompleteSourceLoopCountEvent (testBox G) G.current a0 h0
        (loopCountBound G C) h}) :
    1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
      Coupling.probability (interiorUniformLaw G.current a0 0)
        {h | HasExactZeroFirstInsideOnInterior (testBox G) G.current a0 h0
          (returnDepth G C) h} := by
  have hgoodB : 1 / 2 ≤ Coupling.probability (interiorUniformLaw G.current a0 0)
      {h | BoundedGoodCor43History (testBox G) (loopCountBound G C)
        (stageHistory (testBox G) G.current a0 0 h0 (returnDepth G C) h)} := by
    apply hgood.trans
    apply Coupling.probability_mono
    intro h hh
    exact boundedGood_stageHistory_of_completeBoundedGood (testBox G) G.current a0 h0
      (by unfold returnDepth; omega)
      ((completeSourceLoopCountEvent_iff_completeBoundedGood _ _ _ _ _ h).mp hh)
  apply probability_boundedGood_exactZeroFirstInsideOnInterior_uniform_lower
    (testBox G) G.current a0 ha h0 (returnDepth G C) (loopCountBound G C)
    _ hgeom hgoodB
  intro j hj
  simpa only [two_mul_zeroHeightReturnIndex] using returnDepth_spec G C j hj

/-- The initial alternating-boundary-law client with the source's complete
`N,N'` event.  Both the statistical premise and the conclusion live on the
actual `uniformHeight01Law`; surviving fibres occur only inside the proof. -/
theorem probability_initialHeight01_sourceLoopCount_exactZeroFirstInside_uniform_lower
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (hD : FiniteSimplyConnected γ.enclosed)
    (h0 : (0 : ℤ) % 2 = 0) (n b : ℕ) (hbn : b + 2 ≤ n)
    (hdepth : ∀ j ≤ b, 2 * zeroHeightReturnIndex j ≤ n)
    (hgeom : ∀ j ≤ b, Nonempty (SurvivingExtension γ a 0 h0
      (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry γ a ha 0 h0 (2 * zeroHeightReturnIndex j))
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    [Fintype (Height01 γ.enclosed)]
    (hgood : 1 / 2 ≤ Coupling.probability (uniformHeight01Law γ.enclosed hD)
      ((initialInteriorEquiv γ a ha hγ) ⁻¹'
        {h | CompleteSourceLoopCountEvent B γ a h0 b h})) :
    1 / (4 * Real.sqrt (b + 2)) ≤
      Coupling.probability (uniformHeight01Law γ.enclosed hD)
        ((initialInteriorEquiv γ a ha hγ) ⁻¹'
          {h | HasExactZeroFirstInsideOnInterior B γ a h0 n h}) := by
  apply probability_initialHeight01_completeBoundedGood_exactZeroFirstInside_uniform_lower
    B γ a ha hγ hD h0 n b hbn hdepth hgeom
  apply hgood.trans
  apply Coupling.probability_mono
  intro h hh
  exact (completeSourceLoopCountEvent_iff_completeBoundedGood B γ a h0 b _).mp hh

end

end SquareIce.RaySpinka.UnconditionedStoppedReturn
