import SquareIce.Probability.RaySpinkaRetainedHistorySecondOutsideIn
import SquareIce.Probability.RaySpinkaProtectedProbeGeometry
import SquareIce.Probability.RaySpinkaEquation47StoppedM5
import SquareIce.TorusLimit.CommonLimit.BoxCover

set_option warningAsError true

/-!
# Annular witnesses for the retained Ray--Spinka search

For the searches in Section 4.2 of Ray and Spinka (arXiv:2004.00028),
the scale estimates use levels divisible by six. We connect the two
annular witnesses in the proof of (4.7) to the actual queried histories.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.RetainedHistoryAnnulus

open FiniteAlternating
open SquareIce.RaySpinkaPlanarFKG ExactAbsoluteObservation
open MaximalEvenDomain OrderedMaximalSearch RetainedHistorySecondOutsideIn
open Equation47M5

noncomputable section

private theorem vertexConnected_vertexBox (v : V) (r : ℕ) :
    VertexConnected (vertexBox v r : Set V) := by
  let c : V := (v.1 - (r : ℤ), v.2 - (r : ℤ))
  let A := RaySpinkaFiniteRectangles.Rectangle (2 * (r : ℤ)) (2 * (r : ℤ))
  have hmem (x : V) : x - c ∈ A ↔ x ∈ vertexBox v r := by
    simp only [A, c, RaySpinkaFiniteRectangles.Rectangle, Set.mem_Icc, Prod.le_def,
      Prod.fst_sub, Prod.snd_sub, vertexBox, Finset.mem_product, Finset.mem_Icc]
    omega
  have hmem' (x : V) (hx : x ∈ A) : x + c ∈ vertexBox v r :=
    (hmem (x + c)).mp (by simpa only [add_sub_cancel_right] using hx)
  have hr := RaySpinkaFiniteRectangles.rectangle_isFiniteSimplyConnected
    (X := 2 * (r : ℤ)) (Y := 2 * (r : ℤ)) (by omega) (by omega)
  have connected : (RaySpinkaGeneralHeight.latticeGraph.induce A).Connected := hr.2.1
  refine ⟨⟨v, center_mem_vertexBox v r⟩, ?_⟩
  intro x hx y hy
  have path := connected.preconnected (⟨x - c, (hmem x).mpr hx⟩ : A)
    (⟨y - c, (hmem y).mpr hy⟩ : A)
  rw [SimpleGraph.reachable_iff_reflTransGen] at path
  have lift {u w : A}
      (p : Relation.ReflTransGen (RaySpinkaGeneralHeight.latticeGraph.induce A).Adj u w) :
      Reach (vertexBox v r : Set V) (u.1 + c) (w.1 + c) := by
    induction p with
    | refl => exact .refl
    | @tail b d _ hbd ih =>
      exact ih.tail ⟨(TorusLimit.M7.coloringAdjacent_add c b.1 d.1).mpr hbd,
        hmem' b.1 b.2, hmem' d.1 d.2⟩
  simpa only [sub_add_cancel] using lift path

variable {D : Set Lattice} [Fintype D] {M : ℕ}
variable [SquareIce.RaySpinkaPlanarFKG.Admissible (boundedSignedData (D := D) M)]

/-- Extend a signed completion by zero. We only read it inside the ambient
finite domain. -/
def completionHeight (x : AmbientSigned (D := D) (M := M)) (v : V) : ℤ :=
  by
    classical
    exact if hv : v ∈ D then x.1.1 ⟨v, hv⟩ else 0

omit [Fintype D] [SquareIce.RaySpinkaPlanarFKG.Admissible (boundedSignedData (D := D) M)] in
private theorem evenVertex_of_even_completionHeight
    {F : Finset V} (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    {root : V} (hr : root ∈ F) (he : east root ∈ F)
    (x : AmbientSigned (D := D) (M := M)) {v : V} (hv : v ∈ F)
    (hlevel : Even (completionHeight x v)) :
    EvenVertex v := by
  by_contra hodd
  have hneighbor : ∃ w ∈ F, ColoringAdjacent v w := by
    by_cases hroot : v = root
    · exact ⟨east root, he, Or.inl (congrArg east hroot.symm)⟩
    · rcases (hF.domain.2 v hv root hr).cases_head with h | ⟨w, hw, _⟩
      · exact (hroot h).elim
      · exact ⟨w, hw.2.2, hw.1⟩
  obtain ⟨w, hw, hadj⟩ := hneighbor
  let u : D := ⟨v, hFD v hv⟩
  let z : D := ⟨w, hFD w hw⟩
  have hzw : EvenVertex w := by
    by_contra hn
    exact hodd ((evenVertex_iff_not_of_adjacent hadj).mpr hn)
  have heven := x.1.2.2 z hzw
  have hstep := x.1.2.1 (v := u) (w := z) hadj
  have hev : Even (x.1.1 u) := by
    rw [completionHeight, dif_pos (hFD v hv)] at hlevel
    exact hlevel
  obtain ⟨k, hk⟩ := heven
  obtain ⟨l, hl⟩ := hev
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hstep with hs | hs <;> omega

private theorem radiusBox_east_mem (v : V) (n : ℕ) :
    east v ∈ vertexBox v (2 ^ n) := by
  have hpow : 0 < (2 : ℕ) ^ n := by positivity
  simp only [east, vertexBox, Finset.mem_product, Finset.mem_Icc]
  omega

omit [Fintype D] [SquareIce.RaySpinkaPlanarFKG.Admissible (boundedSignedData (D := D) M)] in
private theorem protectedCandidate_of_modSixEnclosure
    {F : Finset V} (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    {a root : V} (ha : a ∉ F)
    (x : AmbientSigned (D := D) (M := M)) {r : ℕ}
    (γ : CertifiedLevelLoop (completionHeight x) root 6)
    (hprotect : DomainProtects (vertexBox root (2 ^ r)) F γ.enclosed) :
    ∃ E, Admissible F root (fun v => True ∧ completionGood (fun z => (6 : ℤ) ∣ z) x v) E ∧
        DomainProtects (vertexBox root (2 ^ r)) F E := by
  have hin := hprotect.1
  have hγ := hprotect.2.1
  apply exists_admissible_of_protectedEnclosure γ hF ha
    (vertexConnected_vertexBox root _) (center_mem_vertexBox root _) hprotect
  intro v hv
  have hvc := bd_enclosed_subset_circuit γ hv
  have hlev := γ.level v hvc
  have hdvd := Int.dvd_of_emod_eq_zero hlev
  have hEven : Even (completionHeight x v) := by
    obtain ⟨k, hk⟩ := hdvd
    exact ⟨3 * k, by omega⟩
  have hvF := hγ (bd_subset γ.enclosed hv)
  have hpar := evenVertex_of_even_completionHeight hFD hF
    (hγ (hin (center_mem_vertexBox root _))) (hγ (hin (radiusBox_east_mem root r))) x hvF hEven
  refine ⟨hpar, trivial, ?_⟩
  simp only [completionGood, dif_pos (hFD v hvF)]
  apply (dvd_abs _ _).mpr
  simpa only [completionHeight, dif_pos (hFD v hvF)] using hdvd


private theorem dyadicSixLoop_protects {h : V → ℤ}
    {F : Finset V} {root : V} {r R : ℕ}
    (hcap : vertexBox root (2 ^ R) ⊆ F) (hw : DyadicSixLoop h root r R) :
    ∃ γ : CertifiedLevelLoop h root 6, DomainProtects (vertexBox root (2 ^ r)) F γ.enclosed := by
  obtain ⟨γ, hin, hout, hannulus⟩ := hw
  exact ⟨γ, hin, hout.trans hcap, Finset.disjoint_left.mpr (fun v hv hb =>
    (Finset.mem_sdiff.mp (hannulus v (bd_enclosed_subset_circuit γ hb))).2 hv)⟩


private theorem option_protects_of_terminal_outcome
    {F I : Finset V} {root : V} {P good : V → Prop} {ans : Option (Finset V)}
    {S : Finset V}
    (hout : match ans with
      | none => ¬ ∃ E, Admissible F root (fun v => P v ∧ good v) E
      | some E => bd E ⊆ S ∧ Admissible F root (fun v => P v ∧ good v) E ∧
          ∀ G, Admissible F root (fun v => P v ∧ good v) G → G ⊆ E)
    (hw : ∃ E, Admissible F root (fun v => P v ∧ good v) E ∧ DomainProtects I F E) :
    ∃ G, ans = some G ∧ DomainProtects I F G := by
  obtain ⟨E, hE, hprotect⟩ := hw
  cases ans with
  | none => exact (hout ⟨E, hE⟩).elim
  | some G =>
    obtain ⟨_, hG, hmax⟩ := hout
    have hEG := hmax E hE
    refine ⟨G, rfl, hprotect.1.trans hEG, hG.1, Finset.disjoint_left.mpr ?_⟩
    intro v hvI hvG
    rcases query_preserves_interior hEG hvG with h | h
    · exact h (hprotect.1 hvI)
    · exact Finset.disjoint_left.mp hprotect.2.2 hvI h

/-- A modulo-six annular witness in a supported high completion forces the
paired search to stop with a domain enclosing the entire inner box. -/
theorem stoppedFirstSearch_protects_of_modSixEnclosure
    {F : Finset V} (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F)
    (s : OrderedObservationState D M)
    (hstop : nextSite F hFD hF a root ha (fun _ => True)
      (fun z => (6 : ℤ) ∣ z) s = none)
    {y : AmbientSigned (D := D) (M := M)} (hy : y ∈ s.highLaw.support)
    {r : ℕ} (γ : CertifiedLevelLoop (completionHeight y) root 6)
    (hw : DomainProtects (vertexBox root (2 ^ r)) F γ.enclosed) :
    ∃ G, possible F hF a root ha (fun _ => True) (fun z => (6 : ℤ) ∣ z) s = some G ∧
      DomainProtects (vertexBox root (2 ^ r)) F G := by
  exact option_protects_of_terminal_outcome
    (terminal_correct hFD hF a root ha (fun _ => True) (fun z => (6 : ℤ) ∣ z)
      s (completionGood (fun z => (6 : ℤ) ∣ z) y) hstop
      (highGood_of_completion (fun z => (6 : ℤ) ∣ z) s hy))
    (protectedCandidate_of_modSixEnclosure hFD hF ha y γ hw)

/-- A modulo-six annular witness in a supported low completion forces the
low-only continuation to find a domain protecting the inner box. The original
high field is still carried by the same terminal law. -/
theorem lowOnlySecondHistory_protects_of_modSixEnclosure
    {F : Finset V} (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (n : ℕ)
    (s : OrderedObservationState D M)
    (hn : (F \ observedIn F s).card < n)
    {t : OrderedObservationState D M} {x y : AmbientSigned (D := D) (M := M)}
    (ht : (t, x, y) ∈
      (lowOnlySecondHistory hFD hF a root ha (fun _ => True) (fun z => (6 : ℤ) ∣ z) n s).support)
    {r : ℕ} (γ : CertifiedLevelLoop (completionHeight x) root 6)
    (hw : DomainProtects (vertexBox root (2 ^ r)) F γ.enclosed) :
    ∃ G, secondPossible hFD hF a root ha (fun _ => True)
      (fun z => (6 : ℤ) ∣ z) t = some G ∧
      DomainProtects (vertexBox root (2 ^ r)) F G := by
  obtain ⟨hsearch, hx, _⟩ := (lowOnlySecondHistory_support hFD hF a root ha
    (fun _ => True) (fun z => (6 : ℤ) ∣ z) n s).mp ht
  have hstop := lowOnlySecondSearch_terminal hFD hF a root ha (fun _ => True)
    (fun z => (6 : ℤ) ∣ z) n s hn hsearch
  exact option_protects_of_terminal_outcome
    (secondSearch_stopped_outcome hFD hF a root ha (fun _ => True)
      (fun z => (6 : ℤ) ∣ z) t hstop hx)
    (protectedCandidate_of_modSixEnclosure hFD hF ha x γ hw)


/-- If the first search fails, the outer annulus contains no modulo-six
loop around the inner box. -/
theorem not_dyadicSixLoop_of_stoppedFirstSearch_failure
    {F : Finset V} (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (s : OrderedObservationState D M)
    (hstop : nextSite F hFD hF a root ha (fun _ => True)
      (fun z => (6 : ℤ) ∣ z) s = none)
    (hfail : possible F hF a root ha (fun _ => True) (fun z => (6 : ℤ) ∣ z) s = none)
    {y : AmbientSigned (D := D) (M := M)} (hy : y ∈ s.highLaw.support)
    {r R : ℕ} (hcap : vertexBox root (2 ^ R) ⊆ F) :
    ¬ DyadicSixLoop (completionHeight y) root r R := by
  intro hw
  obtain ⟨γ, hγ⟩ := dyadicSixLoop_protects hcap hw
  obtain ⟨G, hG, _⟩ := stoppedFirstSearch_protects_of_modSixEnclosure hFD hF a root ha
    s hstop hy γ hγ
  rw [hfail] at hG
  contradiction

/-- The two-annulus scale-loss implication for the actual stopped first
search followed by the low-only continuation on its selected domain.
It includes second-search failure, using the genuine `none` loss convention. -/
theorem stoppedRetainedLoss_or_no_dyadicSixLoop
    {F G : Finset V} (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (hGD : ∀ v ∈ G, v ∈ D) (hG : FiniteSimplyConnected G) (a root : V)
    (ha : a ∉ F) (haG : a ∉ G) (n : ℕ)
    (s : OrderedObservationState D M) (hn : (G \ observedIn G s).card < n)
    (hstop : nextSite F hFD hF a root ha (fun _ => True)
      (fun z => (6 : ℤ) ∣ z) s = none)
    (hfirst : possible F hF a root ha (fun _ => True)
      (fun z => (6 : ℤ) ∣ z) s = some G)
    {t : OrderedObservationState D M} {x y : AmbientSigned (D := D) (M := M)}
    (ht : (t, x, y) ∈
      (lowOnlySecondHistory hGD hG a root haG (fun _ => True) (fun z => (6 : ℤ) ∣ z) n s).support)
    {k u : ℕ} (hk : enclosedDyadicExponent F root = k)
    (hbox : vertexBox root (2 ^ k) ⊆ F)
    (hloss : 2 * u + 1 ≤ stoppedDyadicLoss (v := root) (some F)
      (secondPossible hGD hG a root haG (fun _ => True) (fun z => (6 : ℤ) ∣ z) t)) :
    2 * u ≤ k ∧
      (¬ DyadicSixLoop (completionHeight y) root (k - u) k ∨
        ¬ DyadicSixLoop (completionHeight x) root (k - 2 * u) (k - u)) := by
  have hy := ((lowOnlySecondHistory_support hGD hG a root haG (fun _ => True)
    (fun z => (6 : ℤ) ∣ z) n s).mp ht).2.2
  have hu : 2 * u ≤ k := by
    cases hnext : secondPossible hGD hG a root haG (fun _ => True)
        (fun z => (6 : ℤ) ∣ z) t with
    | none =>
      rw [hnext, stoppedDyadicLoss, hk] at hloss
      omega
    | some H =>
      rw [hnext, stoppedDyadicLoss, dyadicRadiusDecrement, hk] at hloss
      omega
  refine ⟨hu, ?_⟩
  by_cases hhigh : DyadicSixLoop (completionHeight y) root (k - u) k
  · right
    intro hlow
    obtain ⟨γ, hγ⟩ := dyadicSixLoop_protects hbox hhigh
    obtain ⟨G', hG', hprotect⟩ := stoppedFirstSearch_protects_of_modSixEnclosure
      hFD hF a root ha s hstop hy γ hγ
    have heq : G' = G := Option.some.inj (hG'.symm.trans hfirst)
    subst G'
    obtain ⟨δ, hδ⟩ := dyadicSixLoop_protects hprotect.1 hlow
    obtain ⟨H, hH, hHprotect⟩ := lowOnlySecondHistory_protects_of_modSixEnclosure
      hGD hG a root haG n s hn ht δ hδ
    have hstay := le_enclosedDyadicExponent hHprotect.1
    rw [hH, stoppedDyadicLoss, dyadicRadiusDecrement, hk] at hloss
    omega
  · exact Or.inl hhigh


/-- At the first terminal modulus-six boundary, an exact-zero high field
forces every low completion to be zero there as well. This is the
common-interior success check of Step 3 before the low-only search. -/
theorem common_zero_of_stoppedFirstSearch_modSix_high_zero
    {F G : Finset V} (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (s : OrderedObservationState D M)
    (hstop : nextSite F hFD hF a root ha (fun _ => True)
      (fun z => (6 : ℤ) ∣ z) s = none)
    (hG : possible F hF a root ha (fun _ => True) (fun z => (6 : ℤ) ∣ z) s = some G)
    {x y : AmbientSigned (D := D) (M := M)}
    (hx : x ∈ s.lowLaw.support) (hy : y ∈ s.highLaw.support)
    (hzero : ∀ v : D, v.1 ∈ bd G → y.1.1 v = 0) :
    ∀ v : D, v.1 ∈ bd G → v ∈ s.observed ∧ x.1.1 v = 0 ∧ y.1.1 v = 0 := by
  have hbd := nextSite_none_boundary hFD hF a root ha (fun _ => True)
    (fun z => (6 : ℤ) ∣ z) s hstop hG
  intro v hv
  have ho := ((mem_observedIn v.2).mp (hbd hv)).2
  have hhigh : s.high v = 0 := by
    rw [← highLaw_observation s hy v ho, hzero v hv, abs_zero]
  have hlow := s.ordered v ho
  rw [← lowLaw_observation s hx v ho, hhigh] at hlow
  exact ⟨ho, abs_eq_zero.mp (le_antisymm hlow (abs_nonneg _)), hzero v hv⟩


private theorem exactZero_selector_on_observedCap
    {G : Finset V} (hGD : ∀ v ∈ G, v ∈ D) (hG : FiniteSimplyConnected G)
    (a root : V) (ha : a ∉ G) (hr : root ∈ G)
    (he : ∀ v ∈ bd G, EvenVertex v) (s : OrderedObservationState D M)
    (hbd : bd G ⊆ observedIn G s)
    (hzero : ∀ v : D, v.1 ∈ bd G → s.high v = 0) :
    possible G hG a root ha (fun _ => True) (fun z => z = 0) s = some G ∧
      nextSite G hGD hG a root ha (fun _ => True) (fun z => z = 0) s = none := by
  have hadm : Admissible G root
      (Compatible (fun _ => True) (highGood (fun z => z = 0) s) (observedIn G s)) G := by
    refine ⟨fun _ hv => hv, hr, hG, fun v hv => ⟨he v hv, trivial, fun _ => ?_⟩⟩
    have hvD := hGD v (bd_subset G hv)
    simp only [highGood, dif_pos hvD]
    exact hzero ⟨v, hvD⟩ hv
  have hselect : possible G hG a root ha (fun _ => True) (fun z => z = 0) s = some G := by
    cases hsel : possible G hG a root ha (fun _ => True) (fun z => z = 0) s with
    | none =>
      exact ((largestPossible_none_iff hG ha root (fun _ => True)
        (highGood (fun z => z = 0) s) (observedIn G s)).mp hsel ⟨G, hadm⟩).elim
    | some H =>
      obtain ⟨hH, hmax⟩ := largestPossible_some hG ha hsel
      exact congrArg some (Finset.Subset.antisymm hH.1 (hmax G hadm))
  refine ⟨hselect, ?_⟩
  cases hs : nextSite G hGD hG a root ha (fun _ => True) (fun z => z = 0) s with
  | none => rfl
  | some v =>
    obtain ⟨_, hn, H, hH, hv⟩ :=
      nextSite_some_spec hGD hG a root ha (fun _ => True) (fun z => z = 0) s hs
    rw [hselect] at hH
    cases hH
    exact (hn ((mem_observedIn v.2).mp (hbd hv)).2).elim

/-- A common exact-zero boundary from the first search already supplies the
two stopped selectors and observations on its chosen cap. The common
interior can be sampled immediately at this history. -/
theorem exactZeroSelectedCap_of_stoppedFirstSearch_modSix_high_zero
    {F G : Finset V} (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (hGD : ∀ v ∈ G, v ∈ D) (hGf : FiniteSimplyConnected G) (a root : V)
    (ha : a ∉ F) (haG : a ∉ G) (s : OrderedObservationState D M)
    (hstop : nextSite F hFD hF a root ha (fun _ => True)
      (fun z => (6 : ℤ) ∣ z) s = none)
    (hG : possible F hF a root ha (fun _ => True) (fun z => (6 : ℤ) ∣ z) s = some G)
    {x y : AmbientSigned (D := D) (M := M)}
    (hx : x ∈ s.lowLaw.support) (hy : y ∈ s.highLaw.support)
    (hzero : ∀ v : D, v.1 ∈ bd G → y.1.1 v = 0) :
    (possible G hGf a root haG (fun _ => True) (fun z => z = 0) s = some G ∧
      nextSite G hGD hGf a root haG (fun _ => True) (fun z => z = 0) s = none) ∧
    (secondPossible hGD hGf a root haG (fun _ => True) (fun z => z = 0) s = some G ∧
      secondNextSite hGD hGf a root haG (fun _ => True) (fun z => z = 0) s = none) ∧
    bd G ⊆ observedIn G s := by
  have hsel := (largestPossible_some hF ha hG).1
  have hz := common_zero_of_stoppedFirstSearch_modSix_high_zero hFD hF a root ha
    s hstop hG hx hy hzero
  have hbd : bd G ⊆ observedIn G s := by
    intro v hv
    have hvG := bd_subset G hv
    exact (mem_observedIn (hGD v hvG)).mpr ⟨hvG, (hz ⟨v, hGD v hvG⟩ hv).1⟩
  have he (v : V) (hv : v ∈ bd G) : EvenVertex v := (hsel.2.2.2 v hv).1
  have hhigh (v : D) (hv : v.1 ∈ bd G) : s.high v = 0 := by
    rw [← highLaw_observation s hy v (hz v hv).1, (hz v hv).2.2, abs_zero]
  have hlow (v : D) (hv : v.1 ∈ bd G) : s.low v = 0 := by
    rw [← lowLaw_observation s hx v (hz v hv).1, (hz v hv).2.1, abs_zero]
  refine ⟨exactZero_selector_on_observedCap hGD hGf a root haG hsel.2.1 he s hbd hhigh,
    ?_, hbd⟩
  unfold secondPossible secondNextSite
  exact exactZero_selector_on_observedCap hGD hGf a root haG hsel.2.1 he _ hbd hlow

end

end SquareIce.RaySpinka.RetainedHistoryAnnulus
