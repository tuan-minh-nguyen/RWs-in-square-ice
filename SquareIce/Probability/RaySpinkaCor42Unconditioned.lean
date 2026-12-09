import SquareIce.Probability.RaySpinkaCor42SignWindow
import SquareIce.Probability.RaySpinkaExactProposition41GlobalMass

set_option warningAsError true
set_option autoImplicit false

/-!
# The protected-loop bound on the full interior law

For Ray--Spinka, Corollary 4.2 (arXiv:2004.00028), we test the sign walk on
the first window of protected essential loops. The event selecting this
window is determined by the domains up to the end of the window. We sum
over these disjoint events on the full interior law using their exact
survival-fibre weights.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Cor42Unconditioned

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open SquareIce.RaySpinka.UnconditionedStoppedReturn
open SquareIce.RaySpinka.Cor43GenuineProbability
open SquareIce.RaySpinka.ExactProposition41GlobalMass
open LoopGeometry MaximalEvenDomain

noncomputable section

local instance cor42UnconditionedDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {v : ℤ × ℤ}

private def windowAt (inner outer : Finset (ℤ × ℤ)) (D : List (Finset (ℤ × ℤ)))
    (l m : ℕ) : Prop :=
  l + m ≤ D.length ∧
    ∀ j < m, DomainProtects inner outer (D[l + j]?.getD ∅)

private def firstWindowAt (inner outer : Finset (ℤ × ℤ))
    (D : List (Finset (ℤ × ℤ))) (l m : ℕ) : Prop :=
  windowAt inner outer D l m ∧ ∀ j < l, ¬ windowAt inner outer D j m

private theorem windowAt_take_iff (inner outer : Finset (ℤ × ℤ))
    (D : List (Finset (ℤ × ℤ))) {l m n : ℕ} (hn : l + m ≤ n) :
    windowAt inner outer (D.take n) l m ↔ windowAt inner outer D l m := by
  unfold windowAt
  rw [List.length_take, Nat.le_min, and_iff_right hn]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
  rw [List.getElem?_take, if_pos (by omega)]

private theorem firstWindowAt_take_iff (inner outer : Finset (ℤ × ℤ))
    (D : List (Finset (ℤ × ℤ))) (l m : ℕ) :
    firstWindowAt inner outer (D.take (l + m)) l m ↔
      firstWindowAt inner outer D l m := by
  unfold firstWindowAt
  rw [windowAt_take_iff inner outer D le_rfl]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
  rw [windowAt_take_iff inner outer D (by omega : j + m ≤ l + m)]

private theorem firstWindowAt_unique {inner outer : Finset (ℤ × ℤ)}
    {D : List (Finset (ℤ × ℤ))} {l j m : ℕ}
    (hl : firstWindowAt inner outer D l m) (hj : firstWindowAt inner outer D j m) :
    l = j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact hj.2 l h hl.1
  · exact hl.2 j h hj.1

private theorem exists_firstWindowAt_of_count {h : ℤ × ℤ → ℤ}
    (L : List (EssentialLoopDatum h v)) (hchain : NestedDomainChain (essentialDomains L))
    (inner outer : Finset (ℤ × ℤ)) (m : ℕ)
    (hc : m ≤ annulusContainedCount inner outer L) :
    ∃ l, firstWindowAt inner outer (essentialDomains L) l m := by
  obtain ⟨l, hl, hw⟩ := exists_domainProtects_window_of_annulusContainedCount L
    hchain inner outer m hc
  have hex : ∃ i, windowAt inner outer (essentialDomains L) i m := by
    refine ⟨l, by simpa [essentialDomains] using hl, fun j hj => ?_⟩
    have hlt : l + j < L.length := by omega
    simpa [essentialDomains, List.getElem?_eq_getElem hlt] using hw j hj
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩

private theorem firstWindowAt_of_survivingFibre
    (inner outer : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) {n l m : ℕ}
    (hn : l + m ≤ n) :
    {h : InteriorExtension γ a H |
      firstWindowAt inner outer
        (essentialDomains (genuineEssentialTrace n (interiorRoot γ a H hH h))) l m} =
    survivingFibrePreimage γ a H hH (l + m) {h |
      firstWindowAt inner outer
        (essentialDomains (genuineEssentialTrace (l + m) (interiorRoot γ a H hH h.1))) l m} := by
  ext h
  let L := genuineEssentialTrace n (interiorRoot γ a H hH h)
  let K := genuineEssentialTrace (l + m) (interiorRoot γ a H hH h)
  change firstWindowAt inner outer (essentialDomains L) l m ↔
    ∃ hh : K.length = l + m, firstWindowAt inner outer (essentialDomains K) l m
  have htake : K = L.take (l + m) := (genuineEssentialTrace_take_of_le hn).symm
  have hiff : firstWindowAt inner outer (essentialDomains K) l m ↔
      firstWindowAt inner outer (essentialDomains L) l m := by
    rw [htake, essentialDomains, List.map_take]
    exact firstWindowAt_take_iff _ _ _ _ _
  rw [hiff]
  constructor
  · intro hh
    have hlen := hh.1.1
    simp only [essentialDomains, List.length_map] at hlen
    exact ⟨by rw [htake, List.length_take, Nat.min_eq_left hlen], hh⟩
  · rintro ⟨_, hh⟩
    exact hh

private theorem probability_inter_eq_expect {α : Type*} [Fintype α] (μ : PMF α)
    (P W : Set α) :
    Coupling.probability μ (P ∩ W) =
      Coupling.expect μ (fun h => (if h ∈ P then 1 else 0) * if h ∈ W then 1 else 0) := by
  unfold Coupling.probability Coupling.expect
  apply Finset.sum_congr rfl
  intro h _
  by_cases hp : h ∈ P <;> by_cases hw : h ∈ W <;> simp [hp, hw, Set.indicator]

private theorem probability_eq_expect {α : Type*} [Fintype α] (μ : PMF α) (P : Set α) :
    Coupling.probability μ P =
      Coupling.expect μ (fun h => if h ∈ P then 1 else 0) := by
  unfold Coupling.probability Coupling.expect
  apply Finset.sum_congr rfl
  intro h _
  by_cases hp : h ∈ P <;> simp [hp, Set.indicator]

/-- The probability of having enough essential loops in the annulus but no
protected loop of height divisible by six is geometrically small in the
number of required loops. Here the law is the whole uniform interior,
including samples whose trace terminates before the chosen depth. -/
theorem probability_noProtectedMultipleOfSix_of_count_le
    (inner outer : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n m : ℕ)
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)]
    (hgeom : ∀ l, l + m ≤ n →
      Nonempty (SurvivingExtension γ a H hH (l + m)) →
      StoppedHistoryGeometry γ a ha H hH (l + m)) :
    let L := fun h : InteriorExtension γ a H =>
      genuineEssentialTrace n (interiorRoot γ a H hH h)
    Coupling.probability (interiorUniformLaw γ a H)
      {h | m ≤ annulusContainedCount inner outer (L h) ∧
        ∀ δ ∈ L h, DomainProtects inner outer δ.certificate.enclosed → δ.height % 6 ≠ 0} ≤
      2 / (2 ^ m : ℝ) := by
  classical
  dsimp only
  let α := InteriorExtension γ a H
  let μ := interiorUniformLaw γ a H
  let L (h : α) := genuineEssentialTrace n (interiorRoot γ a H hH h)
  let A (l : ℕ) : Set α := {h | firstWindowAt inner outer (essentialDomains (L h)) l m}
  let B : Set α :=
    {h | ∀ δ ∈ L h, DomainProtects inner outer δ.certificate.enclosed → δ.height % 6 ≠ 0}
  let U : Set α := {h | ∃ l ≤ n, h ∈ A l}
  have hdisjoint (h : α) (i j : ℕ) (hne : i ≠ j) (hi : h ∈ A i) (hj : h ∈ A j) :
      False := hne (firstWindowAt_unique hi hj)
  have hcount (h : α) (hc : m ≤ annulusContainedCount inner outer (L h)) : h ∈ U := by
    obtain ⟨l, hl⟩ := exists_firstWindowAt_of_count (L h)
      (genuineDomainTrace_nested n _) inner outer m hc
    have hlen := hl.1.1
    simp only [essentialDomains, List.length_map] at hlen
    exact ⟨l, (Nat.le_add_right _ _).trans (hlen.trans
      (genuineEssentialTrace_length_le _ _)), hl⟩
  have hpart := probability_eq_sum_of_bounded_partition μ A U n
    (fun _ => Iff.rfl) hdisjoint
  have hpartB := probability_eq_sum_of_bounded_partition μ (fun l => A l ∩ B) (U ∩ B) n
    (fun h => by
      constructor
      · rintro ⟨⟨l, hl, hA⟩, hB⟩
        exact ⟨l, hl, hA, hB⟩
      · rintro ⟨l, hl, hA, hB⟩
        exact ⟨⟨l, hl, hA⟩, hB⟩)
    (fun h i j hne hi hj => hdisjoint h i j hne hi.1 hj.1)
  have hbound (l : ℕ) :
      Coupling.probability μ (A l ∩ B) ≤ Coupling.probability μ (A l) * (2 / (2 ^ m : ℝ)) := by
    by_cases hln : l + m ≤ n
    · let k := l + m
      let S := SurvivingExtension γ a H hH k
      let Lk (h : α) := genuineEssentialTrace k (interiorRoot γ a H hH h)
      let P : Set S := {h | firstWindowAt inner outer (essentialDomains (Lk h.1)) l m}
      let W : Set S := {h | (fun i : Fin (l + m + 0) =>
        stageSignAt γ a H hH (l + m + 0) h i.1) ∈ AvoidThreeZWindow (H / 2) l m 0}
      have htake (h : α) : Lk h = (L h).take k :=
        (genuineEssentialTrace_take_of_le hln).symm
      have hA : A l = survivingFibrePreimage γ a H hH k P :=
        firstWindowAt_of_survivingFibre inner outer γ a H hH hln
      by_cases hS : Nonempty S
      · let _ : Nonempty S := hS
        let _ : Fintype S := survivingExtensionFintype γ a H hH k
        let ν := survivingUniformLaw γ a H hH k
        let w : ℝ := (Fintype.card S : ℝ) / (Fintype.card α : ℝ)
        have hw : 0 ≤ w := by dsimp [w]; positivity
        have hsubset : A l ∩ B ⊆ survivingFibrePreimage γ a H hH k (P ∩ W) := by
          rintro h ⟨hAl, hB⟩
          rw [hA] at hAl
          obtain ⟨hdepth, hP⟩ := hAl
          refine ⟨hdepth, hP, ?_⟩
          apply (stageSignWindow_avoidThreeZ_iff γ a H hH l m 0 ⟨h, hdepth⟩).mpr
          intro j hj
          have hi : l + j < (Lk h).length := by
            change (Lk h).length = l + m at hdepth
            omega
          have hprotect := hP.1.2 j hj
          have hsub : Lk h ⊆ (L h).take k := by
            rw [htake]
            exact List.Subset.refl _
          have hδ : ((Lk h).get ⟨l + j, hi⟩) ∈ L h :=
            List.mem_of_mem_take (hsub (List.get_mem _ _))
          apply hB _ hδ
          simpa [essentialDomains, List.getElem?_eq_getElem hi] using hprotect
        let G (D : EssentialHistory outer) : ℝ :=
          if firstWindowAt inner outer D.domains l m then 1 else 0
        have hcond : Coupling.probability ν (P ∩ W) ≤
            Coupling.probability ν P * (2 / (2 ^ m : ℝ)) := by
          have he := survivingUniformLaw_history_mul_avoidThreeZWindow_le
            outer γ a ha H hH (H / 2) l m 0 (hgeom l hln hS) G
            (fun _ => by dsimp [G]; positivity)
          change Coupling.expect ν (fun h => (if h ∈ P then 1 else 0) *
              if h ∈ W then 1 else 0) ≤
            Coupling.expect ν (fun h => if h ∈ P then 1 else 0) * _ at he
          rw [probability_inter_eq_expect, probability_eq_expect]
          exact he
        calc
          _ ≤ Coupling.probability μ (survivingFibrePreimage γ a H hH k (P ∩ W)) :=
            Coupling.probability_mono hsubset
          _ = w * Coupling.probability ν (P ∩ W) :=
            interiorUniformLaw_probability_survivingFibrePreimage γ a H hH k (P ∩ W)
          _ ≤ w * (Coupling.probability ν P * (2 / (2 ^ m : ℝ))) :=
            mul_le_mul_of_nonneg_left hcond hw
          _ = _ := by
            rw [hA, interiorUniformLaw_probability_survivingFibrePreimage, mul_assoc]
      · have hemp : A l = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro h hh
          rw [hA] at hh
          obtain ⟨hd, _⟩ := hh
          exact hS ⟨⟨h, hd⟩⟩
        simp [hemp, Coupling.probability]
    · have hemp : A l = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro h hh
        have hlen := hh.1.1
        simp only [essentialDomains, List.length_map] at hlen
        exact hln (hlen.trans (genuineEssentialTrace_length_le _ _))
      simp [hemp, Coupling.probability]
  calc
    _ ≤ Coupling.probability μ (U ∩ B) :=
      Coupling.probability_mono fun h hh => ⟨hcount h hh.1, hh.2⟩
    _ ≤ Coupling.probability μ U * (2 / (2 ^ m : ℝ)) := by
      rw [hpartB, hpart, Finset.sum_mul]
      exact Finset.sum_le_sum fun l _ => hbound l
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (Coupling.probability_le_one μ U)

/-- A lower-tail estimate for the contained loop count on the complete
stopped trace gives a protected-loop estimate on the original law. -/
theorem probability_noProtectedMultipleOfSix_of_stopped_count
    (inner outer : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (m : ℕ)
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)]
    (stop : InteriorExtension γ a H → ℕ)
    (hstop : ∀ h, IsStoppedTrace (stop h) (interiorRoot γ a H hH h))
    (hgeom : ∀ l, Nonempty (SurvivingExtension γ a H hH (l + m)) →
      StoppedHistoryGeometry γ a ha H hH (l + m))
    {ε : ℝ}
    (hcount : Coupling.probability (interiorUniformLaw γ a H) {h |
      annulusContainedCount inner outer
        (genuineEssentialTrace (stop h) (interiorRoot γ a H hH h)) < m} ≤ ε) :
    Coupling.probability (interiorUniformLaw γ a H) {h |
      ∀ δ ∈ genuineEssentialTrace (stop h) (interiorRoot γ a H hH h),
        DomainProtects inner outer δ.certificate.enclosed → δ.height % 6 ≠ 0} ≤
      ε + 2 / (2 ^ m : ℝ) := by
  classical
  let α := InteriorExtension γ a H
  let μ := interiorUniformLaw γ a H
  let n := Finset.univ.sup stop
  let L (h : α) := genuineEssentialTrace (stop h) (interiorRoot γ a H hH h)
  let B : Set α := {h |
    ∀ δ ∈ L h, DomainProtects inner outer δ.certificate.enclosed → δ.height % 6 ≠ 0}
  let C : Set α := {h | annulusContainedCount inner outer (L h) < m}
  let A : Set α := {h | m ≤ annulusContainedCount inner outer (L h) ∧ h ∈ B}
  have htrace (h : α) : genuineEssentialTrace n (interiorRoot γ a H hH h) = L h :=
    genuineEssentialTrace_eq_of_isStoppedTrace_of_le (Finset.le_sup (Finset.mem_univ h)) (hstop h)
  have havoid : Coupling.probability μ A ≤ 2 / (2 ^ m : ℝ) := by
    have hb := probability_noProtectedMultipleOfSix_of_count_le inner outer
      γ a ha H hH n m (fun l _ => hgeom l)
    simpa only [htrace, A, B, μ, Set.mem_ofPred_eq] using hb
  have hsub : B ⊆ C ∪ A := by
    intro h hh
    by_cases hc : annulusContainedCount inner outer (L h) < m
    · exact Or.inl hc
    · exact Or.inr ⟨Nat.le_of_not_gt hc, hh⟩
  calc
    _ ≤ Coupling.probability μ (C ∪ A) := Coupling.probability_mono hsub
    _ ≤ Coupling.probability μ C + Coupling.probability μ A :=
      SecondLargeDomain.probability_union_le μ C A
    _ ≤ _ := add_le_add hcount havoid

private def certifiedModSixLoop {h : ℤ × ℤ → ℤ} (δ : EssentialLoopDatum h v)
    (hδ : δ.height % 6 = 0) : CertifiedLevelLoop h v 6 where
  circuit := δ.certificate.circuit
  enclosed := δ.certificate.enclosed
  exterior := δ.certificate.exterior
  target_mem := δ.certificate.target_mem
  circuit_subset := δ.certificate.circuit_subset
  exterior_not_mem := δ.certificate.exterior_not_mem
  exterior_not_circuit := δ.certificate.exterior_not_circuit
  separates := δ.certificate.separates
  level z hz := (congrArg (· % 6) (δ.exact_level z hz)).trans hδ
  circuit_ne := δ.certificate.circuit_ne

/-- The contained-loop tail of Ray--Spinka Proposition 4.1 implies the
protected-loop estimate of Corollary 4.2 for a dyadic annulus in a uniform
interior. The trace and its probability law are the same in both estimates. -/
theorem probability_noProtectedMultipleOfSix_of_exactProposition41
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0)
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)]
    (stop : InteriorExtension γ a H → ℕ)
    (P : ExactSourceProposition41OnStoppedLaw (interiorUniformLaw γ a H)
      (extendedHeight γ) (interiorRoot γ a H hH) stop)
    (b k : ℕ) (hb : 1 ≤ b) (hk : 200 ≤ k)
    (hbox : vertexBox v (2 ^ b * k) ⊆ γ.enclosed)
    (hgeom : ∀ l,
      Nonempty (SurvivingExtension γ a H hH (l + Nat.ceil (P.insidec * b))) →
      StoppedHistoryGeometry γ a ha H hH (l + Nat.ceil (P.insidec * b))) :
    Coupling.probability (interiorUniformLaw γ a H) {h |
      ¬ ∃ δ : CertifiedLevelLoop (extendedHeight γ h) v 6,
        DomainProtects (vertexBox v k) (vertexBox v (2 ^ b * k)) δ.enclosed} ≤
      P.insideC * Real.exp (-P.insidec * b) + 2 / (2 ^ Nat.ceil (P.insidec * b) : ℝ) := by
  refine (Coupling.probability_mono ?_).trans
    (probability_noProtectedMultipleOfSix_of_stopped_count
      (vertexBox v k) (vertexBox v (2 ^ b * k)) γ a ha H hH
      (Nat.ceil (P.insidec * b)) stop P.stop_stopped hgeom ?_)
  · intro h hh δ _ hp hδ
    exact hh ⟨certifiedModSixLoop δ hδ, hp⟩
  · refine (Coupling.probability_mono ?_).trans
      (P.contained (2 ^ b * k) b k hb hk rfl (fun _ => hbox))
    intro h hh
    exact (Nat.lt_ceil.mp hh).le

private theorem nested_domains_pairwise {D : List (Finset (ℤ × ℤ))}
    (hD : NestedDomainChain D) : D.Pairwise (fun E F => F ⊆ E) := by
  induction D with
  | nil => exact List.Pairwise.nil
  | cons E D ih => exact List.Pairwise.cons hD.1 (ih hD.2)

private theorem firstTwoWindowAt_firstInsideIndex {inner outer : Finset (ℤ × ℤ)}
    {D : List (Finset (ℤ × ℤ))} {l : ℕ} (hn : NestedDomainChain D)
    (hwin : firstWindowAt inner outer D l 2) : firstInsideIndex? outer D = some l := by
  have hl : l < D.length := by have := hwin.1.1; omega
  have hp : DomainProtects inner outer D[l] := by
    simpa [List.getElem?_eq_getElem hl] using hwin.1.2 0 (by decide)
  cases hf : firstInsideIndex? outer D with
  | none =>
      exact ((firstInsideIndex?_eq_none_iff outer D).mp hf D[l]
        (List.getElem_mem hl) hp.2.1).elim
  | some j =>
      obtain ⟨E, hE, hEinside, hprev⟩ := firstInsideIndex?_some_spec hf
      have hjle : j ≤ l := by
        by_contra! hlt
        have hlen : l < (D.take j).length := by simp only [List.length_take]; omega
        have hmem : D[l] ∈ D.take j := by
          exact List.mem_iff_getElem.mpr ⟨l, hlen, by simp⟩
        exact hprev _ hmem hp.2.1
      have hlj : l ≤ j := by
        by_contra! hlt
        apply hwin.2 j hlt
        refine ⟨by have := hwin.1.1; omega, fun i hi => ?_⟩
        have ht : j + i < D.length := by omega
        rw [List.getElem?_eq_getElem ht]
        simp only [Option.getD_some]
        obtain ⟨hjn, hej⟩ := List.getElem?_eq_some_iff.mp hE
        have hlu : D[j + i] ⊆ D[j] := by
          rcases Nat.eq_zero_or_pos i with rfl | hip
          · exact Finset.Subset.rfl
          · exact List.pairwise_iff_getElem.mp (nested_domains_pairwise hn)
              j (j + i) hjn ht (by omega)
        have hupper : D[j + i] ⊆ outer := hlu.trans (by rw [hej]; exact hEinside)
        have hsub : D[l] ⊆ D[j + i] := by
          rcases (show j + i ≤ l by omega).eq_or_lt with heq | hlt'
          · subst l
            exact Finset.Subset.rfl
          · exact List.pairwise_iff_getElem.mp (nested_domains_pairwise hn)
              (j + i) l ht hl hlt'
        refine ⟨hp.1.trans hsub, hupper, Finset.disjoint_left.mpr fun w hw hbd => ?_⟩
        rcases query_preserves_interior hsub hbd with hnot | hsmall
        · exact hnot (hp.1 hw)
        · exact Finset.disjoint_left.mp hp.2.2 hw hsmall
      exact congrArg some (Nat.le_antisymm hjle hlj)

private theorem firstTwoWindowAt_eq_outsideCount {inner outer : Finset (ℤ × ℤ)}
    {D : List (Finset (ℤ × ℤ))} {l : ℕ} (hn : NestedDomainChain D)
    (hwin : firstWindowAt inner outer D l 2) : l = outsideCount outer D :=
  (outsideCount_eq_firstInsideIndex hn (firstTwoWindowAt_firstInsideIndex hn hwin)).symm

/-- Two protected loops in the annulus and a bounded count of preceding loops
give a positive probability that an exact-zero boundary encloses the entire
inner box. We use the corrected even return time of Corollary 4.3 in the
first window of two protected loops. -/
theorem probability_firstInsideProtectedExactZero_of_boundedCount
    (inner outer : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (n b : ℕ)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    (hgeom : ∀ l ≤ b, l + 2 ≤ n →
      Nonempty (SurvivingExtension γ a 0 h0 (l + 2)) →
      StoppedHistoryGeometry γ a ha 0 h0 (l + 2)) :
    let L := fun h : InteriorExtension γ a 0 =>
      genuineEssentialTrace n (interiorRoot γ a 0 h0 h)
    (1 / (2 * Real.sqrt (b + 2))) *
      Coupling.probability (interiorUniformLaw γ a 0) {h |
        2 ≤ annulusContainedCount inner outer (L h) ∧
          outsideCount outer (essentialDomains (L h)) ≤ b} ≤
      Coupling.probability (interiorUniformLaw γ a 0) {h |
        ∃ i δ, Cor43.firstInsideZeroModSixIndex? outer (L h) = some i ∧
          (L h)[i]? = some δ ∧ DomainProtects inner outer δ.certificate.enclosed ∧ δ.height = 0} := by
  classical
  dsimp only
  let α := InteriorExtension γ a 0
  let μ := interiorUniformLaw γ a 0
  let L (h : α) := genuineEssentialTrace n (interiorRoot γ a 0 h0 h)
  let A (l : ℕ) : Set α := {h | firstWindowAt inner outer (essentialDomains (L h)) l 2}
  let W (l : ℕ) : Set α := {h |
    walkEndpoint (Cor43.essentialWalkChoices (stageSigns γ a 0 h0 (l + 2) h)
      (2 * zeroHeightReturnIndex l)) = 0}
  let U : Set α := {h | ∃ l ≤ b, h ∈ A l}
  let Z : Set α := {h | ∃ l ≤ b, h ∈ A l ∩ W l}
  let Good : Set α := {h | 2 ≤ annulusContainedCount inner outer (L h) ∧
    outsideCount outer (essentialDomains (L h)) ≤ b}
  let Hit : Set α := {h | ∃ i δ, Cor43.firstInsideZeroModSixIndex? outer (L h) = some i ∧
    (L h)[i]? = some δ ∧ DomainProtects inner outer δ.certificate.enclosed ∧ δ.height = 0}
  let c : ℝ := 1 / (2 * Real.sqrt (b + 2))
  have hGood : Good ⊆ U := by
    rintro h ⟨hcount, hbound⟩
    have hn := genuineDomainTrace_nested n (interiorRoot γ a 0 h0 h)
    obtain ⟨l, hl⟩ := exists_firstWindowAt_of_count (L h) hn inner outer 2 hcount
    exact ⟨l, (firstTwoWindowAt_eq_outsideCount hn hl).le.trans hbound, hl⟩
  have hdisjoint (h : α) (i j : ℕ) (hne : i ≠ j)
      (hi : h ∈ A i) (hj : h ∈ A j) : False :=
    hne (firstWindowAt_unique hi hj)
  have hpart := probability_eq_sum_of_bounded_partition μ A U b
    (fun _ => Iff.rfl) hdisjoint
  have hpartW := probability_eq_sum_of_bounded_partition μ (fun l => A l ∩ W l) Z b
    (fun _ => Iff.rfl) (fun h i j hne hi hj => hdisjoint h i j hne hi.1 hj.1)
  have hlen (l : ℕ) : 2 * zeroHeightReturnIndex l = l + 1 ∨
      2 * zeroHeightReturnIndex l = l + 2 := by
    rw [two_mul_zeroHeightReturnIndex, zeroHeightWalkLength]
    split <;> omega
  have hHit : Z ⊆ Hit := by
    rintro h ⟨l, hlb, hA, hW⟩
    have ht := hA.1.1
    simp only [essentialDomains, List.length_map] at ht
    have hln := ht.trans (genuineEssentialTrace_length_le _ _)
    let root := interiorRoot γ a 0 h0 h
    let K := genuineEssentialTrace (l + 2) root
    have hprefix : K = (L h).take (l + 2) :=
      (genuineEssentialTrace_take_of_le hln).symm
    let j := 2 * zeroHeightReturnIndex l
    have hjlo : l + 1 ≤ j := by rcases hlen l with h | h <;> dsimp [j] <;> omega
    have hjhi : j ≤ l + 2 := by rcases hlen l with h | h <;> dsimp [j] <;> omega
    have hj : j ≤ K.length := by rw [hprefix, List.length_take, Nat.min_eq_left ht]; exact hjhi
    have hzero := Cor43.traceHeight_eq_zero_of_walkEndpoint
      (genuineEssentialTrace_isChain (l + 2) root) rfl j hj hW
    have hfirst : firstInsideIndex? outer (essentialDomains K) = some l := by
      rw [hprefix, essentialDomains, List.map_take]
      exact firstInsideIndex?_take
        (firstTwoWindowAt_firstInsideIndex (genuineDomainTrace_nested n root) hA) (by omega)
    obtain ⟨δ, hfirstZero, hget, _, hδzero⟩ := exists_firstInsideZeroModSix_eq_zero_of_return_of_length
      (genuineDomainTrace_nested (l + 2) root) hfirst
      (genuineEssentialTrace_isChain (l + 2) root) (two_mul_zeroHeightReturnIndex l) hj hzero
    have hfirstZero' : Cor43.firstInsideZeroModSixIndex? outer (L h) = some (j - 1) :=
      firstInsideZeroModSixIndex?_of_take (by rwa [← hprefix])
    have hget' : (L h)[j - 1]? = some δ := by
      change K[j - 1]? = some δ at hget
      rwa [hprefix, List.getElem?_take_of_lt (by omega : j - 1 < l + 2)] at hget
    have hd : (essentialDomains (L h))[l + (j - 1 - l)]? = some δ.certificate.enclosed := by
      rw [show l + (j - 1 - l) = j - 1 by omega]
      simp [essentialDomains, hget']
    refine ⟨j - 1, δ, hfirstZero', hget', ?_, hδzero⟩
    simpa only [hd, Option.getD_some] using hA.1.2 (j - 1 - l) (by omega)
  have hmass (l : ℕ) (hlb : l ≤ b) :
      c * Coupling.probability μ (A l) ≤ Coupling.probability μ (A l ∩ W l) := by
    by_cases hln : l + 2 ≤ n
    · let k := l + 2
      let S := SurvivingExtension γ a 0 h0 k
      let P : Set S := {h | firstWindowAt inner outer
        (essentialDomains (genuineEssentialTrace k (interiorRoot γ a 0 h0 h.1))) l 2}
      let V : Set S := Subtype.val ⁻¹' W l
      have hA : A l = survivingFibrePreimage γ a 0 h0 k P :=
        firstWindowAt_of_survivingFibre inner outer γ a 0 h0 hln
      have hAW : A l ∩ W l = survivingFibrePreimage γ a 0 h0 k (P ∩ V) := by
        rw [hA]
        ext h
        constructor
        · rintro ⟨⟨hd, hp⟩, hw⟩
          exact ⟨hd, hp, hw⟩
        · rintro ⟨hd, hp, hw⟩
          exact ⟨⟨hd, hp⟩, hw⟩
      by_cases hS : Nonempty S
      · let _ : Nonempty S := hS
        let _ : Fintype S := survivingExtensionFintype γ a 0 h0 k
        let ν := survivingUniformLaw γ a 0 h0 k
        let w : ℝ := (Fintype.card S : ℝ) / (Fintype.card α : ℝ)
        have hw : 0 ≤ w := by dsimp [w]; positivity
        let G (D : EssentialHistory outer) : ℝ :=
          if firstWindowAt inner outer D.domains l 2 then 1 else 0
        have hk : 2 * zeroHeightReturnIndex l ≤ k := by
          rcases hlen l with h | h <;> dsimp [k] <;> omega
        have hcond : Coupling.probability ν (P ∩ V) =
            Coupling.probability ν P * walkReturnProbability (zeroHeightReturnIndex l) := by
          have hG (h : S) :
              G (stageHistory outer γ a 0 h0 k h.1) = if h ∈ P then 1 else 0 := rfl
          have hm (h : S) :
              (if walkEndpoint (fun i : Fin (2 * zeroHeightReturnIndex l) =>
                stageSignAt γ a 0 h0 k h i.1) = 0 then (1 : ℝ) else 0) =
                if h ∈ V then 1 else 0 := by
            by_cases hv : h ∈ V
            · have hret : walkEndpoint (fun i : Fin (2 * zeroHeightReturnIndex l) =>
                  stageSignAt γ a 0 h0 k h i.1) = 0 := hv
              rw [if_pos hret, if_pos hv]
            · have hret : walkEndpoint (fun i : Fin (2 * zeroHeightReturnIndex l) =>
                  stageSignAt γ a 0 h0 k h i.1) ≠ 0 := hv
              rw [if_neg hret, if_neg hv]
          have he := survivingUniformLaw_history_mul_prefixWalkReturn
            outer γ a ha 0 h0 k (zeroHeightReturnIndex l) hk (hgeom l hlb hln hS) G
          change Coupling.expect ν _ = Coupling.expect ν _ * _ at he
          simp_rw [hG, hm] at he
          rw [probability_inter_eq_expect, probability_eq_expect]
          exact he
        have hret : c ≤ walkReturnProbability (zeroHeightReturnIndex l) := by
          have hKB : zeroHeightReturnIndex l ≤ b + 2 := by dsimp [k] at hk; omega
          simpa only [c, Nat.cast_add, Nat.cast_ofNat] using
            walkReturnProbability_ge_inv_two_sqrt_of_le (zeroHeightReturnIndex_pos l) hKB
        rw [hAW, hA, interiorUniformLaw_probability_survivingFibrePreimage,
          interiorUniformLaw_probability_survivingFibrePreimage, hcond]
        calc
          _ = w * (Coupling.probability ν P * c) := by dsimp [w]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hret
            (Coupling.probability_nonneg _ _)) hw
      · have he : A l = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro h hh
          obtain ⟨hd, _⟩ := hA ▸ hh
          exact hS ⟨⟨h, hd⟩⟩
        simp [he, Coupling.probability]
    · have he : A l = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro h hh
        have ht := hh.1.1
        simp only [essentialDomains, List.length_map] at ht
        exact hln (ht.trans (genuineEssentialTrace_length_le _ _))
      simp [he, Coupling.probability]
  calc
    _ ≤ c * Coupling.probability μ U :=
      mul_le_mul_of_nonneg_left (Coupling.probability_mono hGood) (by positivity)
    _ ≤ Coupling.probability μ Z := by
      rw [hpartW, hpart, Finset.mul_sum]
      exact Finset.sum_le_sum fun l hl => hmass l (by have := Finset.mem_range.mp hl; omega)
    _ ≤ _ := Coupling.probability_mono hHit


/-- The first protected return also supplies a protected exact-zero loop
when the index of the return is not used. -/
theorem probability_protectedExactZero_of_boundedCount
    (inner outer : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (n b : ℕ)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    (hgeom : ∀ l ≤ b, l + 2 ≤ n →
      Nonempty (SurvivingExtension γ a 0 h0 (l + 2)) →
      StoppedHistoryGeometry γ a ha 0 h0 (l + 2)) :
    let L := fun h : InteriorExtension γ a 0 =>
      genuineEssentialTrace n (interiorRoot γ a 0 h0 h)
    (1 / (2 * Real.sqrt (b + 2))) *
      Coupling.probability (interiorUniformLaw γ a 0) {h |
        2 ≤ annulusContainedCount inner outer (L h) ∧
          outsideCount outer (essentialDomains (L h)) ≤ b} ≤
      Coupling.probability (interiorUniformLaw γ a 0) {h |
        ∃ δ ∈ L h, DomainProtects inner outer δ.certificate.enclosed ∧ δ.height = 0} := by
  dsimp only
  refine (probability_firstInsideProtectedExactZero_of_boundedCount inner outer γ a ha h0 n b hgeom)
    |>.trans (Coupling.probability_mono ?_)
  rintro h ⟨i, δ, _, hget, hp, hz⟩
  obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hget
  exact ⟨δ, List.mem_iff_getElem.mpr ⟨i, hi, heq⟩, hp, hz⟩

end
end SquareIce.RaySpinka.Cor42Unconditioned
