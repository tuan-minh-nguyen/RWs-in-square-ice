import SquareIce.Probability.RaySpinkaGenuineExplorationHistory
import SquareIce.Probability.RaySpinkaCor43SignReturn
import SquareIce.Probability.RaySpinkaHistoryTwoStepSuccess
import SquareIce.Probability.RaySpinkaNestedLoopSplice
import SquareIce.Probability.RaySpinkaWalkHitting

set_option warningAsError true

/-!
# A genuine finite Corollary-4.3 return estimate

This module combines the exact fair-sign product law on a surviving genuine
essential exploration with the already verified central-binomial lower bound
and the deterministic first-inside return geometry.  The probabilistic input
left to the caller is only a lower bound for a loop-count history event.  No
positive probability of a zero circuit or of a successful coupling is assumed.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Cor43GenuineProbability

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open LoopGeometry

noncomputable section

local instance cor43ProbabilityPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {v : ℤ × ℤ}

private lemma probability_eq_expect_ite {α : Type*} [Fintype α]
    (μ : PMF α) (S : Set α) :
    Coupling.probability μ S = Coupling.expect μ (fun x => if x ∈ S then 1 else 0) := by
  classical
  unfold Coupling.probability Coupling.expect
  apply Finset.sum_congr rfl
  intro x _hx
  by_cases hx : x ∈ S <;> simp [hx]

/-- Extend a finite sign vector arbitrarily outside its intended range. -/
def extendSignVector {n : ℕ} (t : Fin n → Bool) (i : ℕ) : Bool :=
  if hi : i < n then t ⟨i, hi⟩ else false

@[simp] lemma extendSignVector_of_lt {n : ℕ} (t : Fin n → Bool) (i : Fin n) :
    extendSignVector t i.1 = t i := by
  simp [extendSignVector, i.2]

/-- Exact joint law of an arbitrary real history observable and one complete
finite sign cylinder.  This is the non-singleton-history strengthening of the
existing sign-cylinder client, directly from the same reflection theorem. -/
theorem survivingUniformLaw_history_mul_signCylinder
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hgeom : StoppedHistoryGeometry γ a ha H hH n)
    [Fintype (SurvivingExtension γ a H hH n)]
    [Nonempty (SurvivingExtension γ a H hH n)]
    (G : EssentialHistory B → ℝ) (t : Fin n → Bool) :
    Coupling.expect (survivingUniformLaw γ a H hH n)
        (fun h => G (stageHistory B γ a H hH n h.1) *
          if ∀ i : Fin n, stageSignAt γ a H hH n h i.1 = t i then 1 else 0) =
      Coupling.expect (survivingUniformLaw γ a H hH n)
        (fun h => G (stageHistory B γ a H hH n h.1)) * (1 / 2 : ℝ) ^ n := by
  classical
  let μ := survivingUniformLaw γ a H hH n
  let S : Set (SurvivingExtension γ a H hH n) :=
    {h | ∀ i : Fin n, stageSignAt γ a H hH n h i.1 = t i}
  let F : ℕ → Bool → ℝ := fun i b => if b = extendSignVector t i then 1 else 0
  have hfactor := survivingUniformLaw_expect_history_signProducts B γ a ha H hH n hgeom G F
  have hleft : Coupling.expect μ (fun h => G (stageHistory B γ a H hH n h.1) *
      if h ∈ S then 1 else 0) =
      Coupling.expect μ (fun h => G (stageHistory B γ a H hH n h.1) *
        rangeSignProduct γ a H hH n n F h) := by
    apply congrArg (Coupling.expect μ)
    funext h
    by_cases hh : h ∈ S
    · have hp : ∀ i ∈ Finset.range n, stageSignAt γ a H hH n h i =
          extendSignVector t i := by
        intro i hi
        have hin : i < n := Finset.mem_range.mp hi
        rw [show extendSignVector t i = t ⟨i, hin⟩ by
          simp [extendSignVector, hin]]
        exact hh ⟨i, hin⟩
      have hp1 : rangeSignProduct γ a H hH n n F h = 1 := by
        unfold rangeSignProduct
        apply Finset.prod_eq_one
        intro i hi
        simp [F, hp i hi]
      simp [S, hh, hp1]
    · have hp : ¬ ∀ i ∈ Finset.range n, stageSignAt γ a H hH n h i =
          extendSignVector t i := by
        intro hp
        apply hh
        intro i
        rw [← extendSignVector_of_lt t i]
        exact hp i.1 (Finset.mem_range.mpr i.2)
      push Not at hp
      obtain ⟨i, hi, hne⟩ := hp
      have hp0 : rangeSignProduct γ a H hH n n F h = 0 := by
        unfold rangeSignProduct
        exact Finset.prod_eq_zero hi (by simp [F, hne])
      simp [S, hh, hp0]
  have havg (i : ℕ) (hi : i ∈ Finset.range n) : boolFairAverage (F i) = (1 / 2 : ℝ) := by
    cases ht : extendSignVector t i <;> simp [boolFairAverage, F, ht]
  have hright : Coupling.expect μ (fun h => G (stageHistory B γ a H hH n h.1)) *
      ∏ i ∈ Finset.range n, boolFairAverage (F i) =
        Coupling.expect μ (fun h => G (stageHistory B γ a H hH n h.1)) *
          (1 / 2 : ℝ) ^ n := by
    rw [Finset.prod_congr rfl havg]
    simp
  exact hleft.trans (hfactor.trans hright)

/-- Prefix form of the joint sign-cylinder law on one surviving fibre.  Signs
outside the prefix are not conditioned and contribute factor one. -/
theorem survivingUniformLaw_history_mul_prefixSignCylinder
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n m : ℕ) (hmn : m ≤ n)
    (hgeom : StoppedHistoryGeometry γ a ha H hH n)
    [Fintype (SurvivingExtension γ a H hH n)]
    [Nonempty (SurvivingExtension γ a H hH n)]
    (G : EssentialHistory B → ℝ) (t : Fin m → Bool) :
    Coupling.expect (survivingUniformLaw γ a H hH n)
        (fun h => G (stageHistory B γ a H hH n h.1) *
          if ∀ i : Fin m, stageSignAt γ a H hH n h i.1 = t i then 1 else 0) =
      Coupling.expect (survivingUniformLaw γ a H hH n)
        (fun h => G (stageHistory B γ a H hH n h.1)) * (1 / 2 : ℝ) ^ m := by
  classical
  let μ := survivingUniformLaw γ a H hH n
  let S : Set (SurvivingExtension γ a H hH n) :=
    {h | ∀ i : Fin m, stageSignAt γ a H hH n h i.1 = t i}
  let F : ℕ → Bool → ℝ := fun i b =>
    if hi : i < m then (if b = extendSignVector t i then 1 else 0) else 1
  have hfactor := survivingUniformLaw_expect_history_signProducts B γ a ha H hH n hgeom G F
  have hleft : Coupling.expect μ (fun h => G (stageHistory B γ a H hH n h.1) *
      if h ∈ S then 1 else 0) =
      Coupling.expect μ (fun h => G (stageHistory B γ a H hH n h.1) *
        rangeSignProduct γ a H hH n n F h) := by
    apply congrArg (Coupling.expect μ)
    funext h
    by_cases hh : h ∈ S
    · have hp : ∀ i ∈ Finset.range m, stageSignAt γ a H hH n h i =
          extendSignVector t i := by
        intro i hi
        have him : i < m := Finset.mem_range.mp hi
        rw [show extendSignVector t i = t ⟨i, him⟩ by
          simp [extendSignVector, him]]
        exact hh ⟨i, him⟩
      have hp1 : rangeSignProduct γ a H hH n n F h = 1 := by
        unfold rangeSignProduct
        apply Finset.prod_eq_one
        intro i hi
        by_cases him : i < m
        · have hi' : i ∈ Finset.range m := Finset.mem_range.mpr him
          simp [F, him, hp i hi']
        · simp [F, him]
      simp [S, hh, hp1]
    · have hp : ¬ ∀ i ∈ Finset.range m, stageSignAt γ a H hH n h i =
          extendSignVector t i := by
        intro hp
        apply hh
        intro i
        rw [← extendSignVector_of_lt t i]
        exact hp i.1 (Finset.mem_range.mpr i.2)
      push Not at hp
      obtain ⟨i, hi, hne⟩ := hp
      have him : i < m := Finset.mem_range.mp hi
      have hp0 : rangeSignProduct γ a H hH n n F h = 0 := by
        unfold rangeSignProduct
        apply Finset.prod_eq_zero (Finset.mem_range.mpr (lt_of_lt_of_le him hmn))
        simp [F, him, hne]
      simp [S, hh, hp0]
  have havg (i : ℕ) : boolFairAverage (F i) = if i < m then (1 / 2 : ℝ) else 1 := by
    by_cases him : i < m
    · cases ht : extendSignVector t i <;> simp [boolFairAverage, F, him, ht]
    · simp [boolFairAverage, F, him]
  have hprod : (∏ i ∈ Finset.range n, if i < m then (1 / 2 : ℝ) else 1) =
      (1 / 2 : ℝ) ^ m := by
    have hsub : (∏ i ∈ Finset.range m, if i < m then (1 / 2 : ℝ) else 1) =
        (∏ i ∈ Finset.range n, if i < m then (1 / 2 : ℝ) else 1) := by
      apply Finset.prod_subset (by
        intro i hi
        simp only [Finset.mem_range] at hi ⊢
        omega)
      intro i hi him
      simp only [Finset.mem_range] at hi him
      simp [him]
    rw [← hsub]
    calc
      (∏ i ∈ Finset.range m, if i < m then (1 / 2 : ℝ) else 1) =
          ∏ _i ∈ Finset.range m, (1 / 2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [Finset.mem_range.mp hi]
      _ = (1 / 2 : ℝ) ^ m := by simp
  have hright : Coupling.expect μ (fun h => G (stageHistory B γ a H hH n h.1)) *
      ∏ i ∈ Finset.range n, boolFairAverage (F i) =
        Coupling.expect μ (fun h => G (stageHistory B γ a H hH n h.1)) *
          (1 / 2 : ℝ) ^ m := by
    rw [Finset.prod_congr rfl (fun i _hi => havg i), hprod]
  exact hleft.trans (hfactor.trans hright)

private lemma sum_signCylinder_ite {n : ℕ} (s : Fin n → Bool)
    (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    (∑ t ∈ Finset.univ.filter P,
      if ∀ i : Fin n, s i = t i then (1 : ℝ) else 0) = if P s then 1 else 0 := by
  classical
  by_cases hs : P s
  · rw [if_pos hs]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ht hts
      have hne : ¬ ∀ i : Fin n, s i = t i := by
        intro hst
        apply hts
        exact (funext hst).symm
      simp [hne]
    · intro hns
      exfalso
      apply hns
      simp [hs]
  · rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro t ht
    have htP : P t := (Finset.mem_filter.mp ht).2
    have hne : ¬ ∀ i : Fin n, s i = t i := by
      intro hst
      have heq : s = t := funext hst
      subst t
      exact hs htP
    simp [hne]

/-- Decompose an indicator of a finite sign event into its individual sign
cylinders while retaining the weight of the original observation. -/
lemma expect_ite_eq_sum_signCylinder {α : Type*} [Fintype α]
    (μ : PMF α) (G : α → ℝ) {n : ℕ} (s : α → Fin n → Bool)
    (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    Coupling.expect μ (fun h => G h * if P (s h) then 1 else 0) =
      ∑ t ∈ Finset.univ.filter P, Coupling.expect μ
        (fun h => G h * if ∀ i : Fin n, s h i = t i then 1 else 0) := by
  classical
  unfold Coupling.expect
  calc
    (∑ h, (μ h).toReal * (G h * if P (s h) then 1 else 0)) =
        ∑ h, (μ h).toReal * (G h * ∑ t ∈ Finset.univ.filter P,
          if ∀ i : Fin n, s h i = t i then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro h _hh
      rw [sum_signCylinder_ite]
    _ = ∑ h, ∑ t ∈ Finset.univ.filter P, (μ h).toReal *
          (G h * if ∀ i : Fin n, s h i = t i then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro h _hh
      rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ t ∈ Finset.univ.filter P, ∑ h, (μ h).toReal *
          (G h * if ∀ i : Fin n, s h i = t i then (1 : ℝ) else 0) :=
      Finset.sum_comm

private lemma centralBinom_mul_half_pow (k : ℕ) :
    (Nat.centralBinom k : ℝ) * (1 / 2 : ℝ) ^ (2 * k) = walkReturnProbability k := by
  rw [walkReturnProbability_eq, pow_mul]
  norm_num [div_pow, div_eq_mul_inv]

/-- Exact history-weighted return law at an even time.  All returning sign
vectors are summed; no return event is inserted into the hypotheses. -/
theorem survivingUniformLaw_history_mul_walkReturn
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (k : ℕ)
    (hgeom : StoppedHistoryGeometry γ a ha H hH (2 * k))
    [Fintype (SurvivingExtension γ a H hH (2 * k))]
    [Nonempty (SurvivingExtension γ a H hH (2 * k))]
    (G : EssentialHistory B → ℝ) :
    Coupling.expect (survivingUniformLaw γ a H hH (2 * k))
        (fun h => G (stageHistory B γ a H hH (2 * k) h.1) *
          if walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a H hH (2 * k) h i.1) = 0
            then 1 else 0) =
      Coupling.expect (survivingUniformLaw γ a H hH (2 * k))
        (fun h => G (stageHistory B γ a H hH (2 * k) h.1)) * walkReturnProbability k := by
  classical
  let μ := survivingUniformLaw γ a H hH (2 * k)
  let signs : SurvivingExtension γ a H hH (2 * k) → Fin (2 * k) → Bool :=
    fun h i => stageSignAt γ a H hH (2 * k) h i.1
  let P : (Fin (2 * k) → Bool) → Prop := fun t => walkEndpoint t = 0
  let S : Finset (Fin (2 * k) → Bool) := Finset.univ.filter P
  have hpartition := expect_ite_eq_sum_signCylinder μ
    (fun h => G (stageHistory B γ a H hH (2 * k) h.1)) signs P
  have hmem : ∀ t : Fin (2 * k) → Bool, t ∈ S ↔ t ∈ walkReturnEvent k := by
    intro t
    simp [S, P, walkReturnEvent]
  have hcard : S.card = Nat.centralBinom k := by
    calc
      S.card = @Fintype.card (walkReturnEvent k) (Fintype.ofFinset S hmem) :=
        (Fintype.card_ofFinset S hmem).symm
      _ = @Fintype.card (walkReturnEvent k) (walkReturnEventFintype k) :=
        @Fintype.card_congr (walkReturnEvent k) (walkReturnEvent k)
          (Fintype.ofFinset S hmem) (walkReturnEventFintype k) (Equiv.refl _)
      _ = Nat.centralBinom k := card_walkReturnEvent k
  calc
    (Coupling.expect μ (fun h => G (stageHistory B γ a H hH (2 * k) h.1) *
        if walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a H hH (2 * k) h i.1) = 0
          then 1 else 0)) =
        ∑ t ∈ S, Coupling.expect μ (fun h => G (stageHistory B γ a H hH (2 * k) h.1) *
          if ∀ i : Fin (2 * k), signs h i = t i then 1 else 0) := hpartition
    _ = ∑ _t ∈ S, Coupling.expect μ (fun h => G (stageHistory B γ a H hH (2 * k) h.1)) *
          (1 / 2 : ℝ) ^ (2 * k) := by
      apply Finset.sum_congr rfl
      intro t _ht
      exact survivingUniformLaw_history_mul_signCylinder B γ a ha H hH (2 * k) hgeom G t
    _ = (S.card : ℝ) * (Coupling.expect μ
          (fun h => G (stageHistory B γ a H hH (2 * k) h.1)) * (1 / 2 : ℝ) ^ (2 * k)) := by
      simp [nsmul_eq_mul]
    _ = Coupling.expect μ (fun h => G (stageHistory B γ a H hH (2 * k) h.1)) *
          ((Nat.centralBinom k : ℝ) * (1 / 2 : ℝ) ^ (2 * k)) := by
      rw [hcard]
      ring
    _ = Coupling.expect μ (fun h => G (stageHistory B γ a H hH (2 * k) h.1)) *
          walkReturnProbability k := by
      rw [centralBinom_mul_half_pow]

/-- Exact history-weighted law for a return in a prefix of the genuine sign
exploration. -/
theorem survivingUniformLaw_history_mul_prefixWalkReturn
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hkn : 2 * k ≤ n)
    (hgeom : StoppedHistoryGeometry γ a ha H hH n)
    [Fintype (SurvivingExtension γ a H hH n)]
    [Nonempty (SurvivingExtension γ a H hH n)]
    (G : EssentialHistory B → ℝ) :
    Coupling.expect (survivingUniformLaw γ a H hH n)
        (fun h => G (stageHistory B γ a H hH n h.1) *
          if walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a H hH n h i.1) = 0
            then 1 else 0) =
      Coupling.expect (survivingUniformLaw γ a H hH n)
        (fun h => G (stageHistory B γ a H hH n h.1)) * walkReturnProbability k := by
  classical
  let μ := survivingUniformLaw γ a H hH n
  let signs : SurvivingExtension γ a H hH n → Fin (2 * k) → Bool :=
    fun h i => stageSignAt γ a H hH n h i.1
  let P : (Fin (2 * k) → Bool) → Prop := fun t => walkEndpoint t = 0
  let S : Finset (Fin (2 * k) → Bool) := Finset.univ.filter P
  have hpartition := expect_ite_eq_sum_signCylinder μ
    (fun h => G (stageHistory B γ a H hH n h.1)) signs P
  have hmem : ∀ t : Fin (2 * k) → Bool, t ∈ S ↔ t ∈ walkReturnEvent k := by
    intro t
    simp [S, P, walkReturnEvent]
  have hcard : S.card = Nat.centralBinom k := by
    calc
      S.card = @Fintype.card (walkReturnEvent k) (Fintype.ofFinset S hmem) :=
        (Fintype.card_ofFinset S hmem).symm
      _ = @Fintype.card (walkReturnEvent k) (walkReturnEventFintype k) :=
        @Fintype.card_congr (walkReturnEvent k) (walkReturnEvent k)
          (Fintype.ofFinset S hmem) (walkReturnEventFintype k) (Equiv.refl _)
      _ = Nat.centralBinom k := card_walkReturnEvent k
  calc
    (Coupling.expect μ (fun h => G (stageHistory B γ a H hH n h.1) *
        if walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a H hH n h i.1) = 0
          then 1 else 0)) =
        ∑ t ∈ S, Coupling.expect μ (fun h => G (stageHistory B γ a H hH n h.1) *
          if ∀ i : Fin (2 * k), signs h i = t i then 1 else 0) := hpartition
    _ = ∑ _t ∈ S, Coupling.expect μ (fun h => G (stageHistory B γ a H hH n h.1)) *
          (1 / 2 : ℝ) ^ (2 * k) := by
      apply Finset.sum_congr rfl
      intro t _ht
      exact survivingUniformLaw_history_mul_prefixSignCylinder
        B γ a ha H hH n (2 * k) hkn hgeom G t
    _ = (S.card : ℝ) * (Coupling.expect μ
          (fun h => G (stageHistory B γ a H hH n h.1)) * (1 / 2 : ℝ) ^ (2 * k)) := by
      simp [nsmul_eq_mul]
    _ = Coupling.expect μ (fun h => G (stageHistory B γ a H hH n h.1)) *
          ((Nat.centralBinom k : ℝ) * (1 / 2 : ℝ) ^ (2 * k)) := by
      rw [hcard]
      ring
    _ = Coupling.expect μ (fun h => G (stageHistory B γ a H hH n h.1)) *
          walkReturnProbability k := by
      rw [centralBinom_mul_half_pow]

/-- The loop-count history used in the proof of Ray--Spinka Corollary 4.3.
The first inside index is exactly `N'` and at least two inside loops survive. -/
def GoodCor43History (B : Finset (ℤ × ℤ)) (N' : ℕ) (hist : EssentialHistory B) : Prop :=
  hist.firstInsideIndex? = some N' ∧ 2 ≤ insideCount B hist.domains

/-- A genuine first inside zero-mod-six loop exists in the surviving trace,
and its exact integer height is zero (not merely its colour or residue). -/
def HasExactZeroFirstInside (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) (n : ℕ)
    (h : SurvivingExtension γ a 0 h0 n) : Prop :=
  ∃ i δ, Cor43.firstInsideZeroModSixIndex? B
      (genuineEssentialTrace n (interiorRoot γ a 0 h0 h.1)) = some i ∧
    (genuineEssentialTrace n (interiorRoot γ a 0 h0 h.1))[i]? = some δ ∧
      δ.height = 0

private lemma exactZeroFirstInside_of_good_of_walkReturn
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (N' k : ℕ) (hk : 2 * k = zeroHeightWalkLength N')
    (h : SurvivingExtension γ a 0 h0 (2 * k))
    (hg : GoodCor43History B N' (stageHistory B γ a 0 h0 (2 * k) h.1))
    (hr : walkEndpoint
      (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 (2 * k) h i.1) = 0) :
    HasExactZeroFirstInside B γ a h0 (2 * k) h := by
  let root := interiorRoot γ a 0 h0 h.1
  let L := genuineEssentialTrace (2 * k) root
  have hlen : 2 * k ≤ L.length := by
    exact Nat.le_of_eq h.2.symm
  have hchain : List.IsChain EssentialLoopStep (root :: L) :=
    genuineEssentialTrace_isChain (2 * k) root
  have hzero : walkEndpoint (Cor43.essentialWalkChoices
      (Cor43.essentialSignSequence root L) (2 * k)) = 0 := by
    exact hr
  have hreturn : ((root :: L)[2 * k]?.map EssentialLoopDatum.height) = some 0 :=
    Cor43.traceHeight_eq_zero_of_walkEndpoint hchain rfl (2 * k) hlen hzero
  have hfirst : firstInsideIndex? B (essentialDomains L) = some N' := hg.1
  have htwo : 2 ≤ insideCount B (essentialDomains L) := hg.2
  obtain ⟨δ, hindex, hget, _hinside, hδ⟩ :=
    Cor43.exists_firstInsideZeroModSix_eq_zero_of_return
      (genuineDomainTrace_nested (2 * k) root) hfirst hchain htwo hk hreturn
  exact ⟨2 * k - 1, δ, hindex, hget, hδ⟩

private lemma probability_good_mul_walkReturn
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (N' k : ℕ)
    (hgeom : StoppedHistoryGeometry γ a ha 0 h0 (2 * k))
    [Fintype (SurvivingExtension γ a 0 h0 (2 * k))]
    [Nonempty (SurvivingExtension γ a 0 h0 (2 * k))] :
    Coupling.probability (survivingUniformLaw γ a 0 h0 (2 * k))
      {h | GoodCor43History B N' (stageHistory B γ a 0 h0 (2 * k) h.1) ∧
        walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 (2 * k) h i.1) = 0} =
      Coupling.probability (survivingUniformLaw γ a 0 h0 (2 * k))
        {h | GoodCor43History B N' (stageHistory B γ a 0 h0 (2 * k) h.1)} *
          walkReturnProbability k := by
  classical
  let μ := survivingUniformLaw γ a 0 h0 (2 * k)
  let G : EssentialHistory B → ℝ := fun hist => if GoodCor43History B N' hist then 1 else 0
  rw [probability_eq_expect_ite]
  calc
    _ = Coupling.expect μ (fun h => G (stageHistory B γ a 0 h0 (2 * k) h.1) *
        if walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 (2 * k) h i.1) = 0
          then 1 else 0) := by
      apply congrArg (Coupling.expect μ)
      funext h
      by_cases hg : GoodCor43History B N' (stageHistory B γ a 0 h0 (2 * k) h.1) <;>
        by_cases hr : walkEndpoint
          (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 (2 * k) h i.1) = 0 <;>
          simp [G, hg, hr]
    _ = Coupling.expect μ (fun h => G (stageHistory B γ a 0 h0 (2 * k) h.1)) *
        walkReturnProbability k :=
      survivingUniformLaw_history_mul_walkReturn B γ a ha 0 h0 k hgeom G
    _ = Coupling.probability μ
        {h | GoodCor43History B N' (stageHistory B γ a 0 h0 (2 * k) h.1)} *
          walkReturnProbability k := by
      rw [probability_eq_expect_ite]
      apply congrArg (fun X => X * walkReturnProbability k)
      apply congrArg (Coupling.expect μ)
      funext h
      by_cases hg : GoodCor43History B N' (stageHistory B γ a 0 h0 (2 * k) h.1) <;>
        simp [G, hg]

/-- **Finite genuine Corollary-4.3 return estimate.**  On the exact surviving
interior fibre, conditional on the source loop-count history having mass at
least `1/2`, a genuine first inside circuit of exact height zero has joint mass
at least `1 / (4 * sqrt (zeroHeightWalkLength N'))`.  The proof uses only the
fair-sign law and the explicit central-binomial return estimate; no circuit
positivity hypothesis occurs. -/
theorem probability_good_exactZeroFirstInside_lower
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (N' k : ℕ) (hk : 2 * k = zeroHeightWalkLength N')
    (hgeom : StoppedHistoryGeometry γ a ha 0 h0 (2 * k))
    [Fintype (SurvivingExtension γ a 0 h0 (2 * k))]
    [Nonempty (SurvivingExtension γ a 0 h0 (2 * k))]
    (hgood : 1 / 2 ≤ Coupling.probability (survivingUniformLaw γ a 0 h0 (2 * k))
      {h | GoodCor43History B N' (stageHistory B γ a 0 h0 (2 * k) h.1)}) :
    1 / (4 * Real.sqrt (zeroHeightWalkLength N')) ≤
      Coupling.probability (survivingUniformLaw γ a 0 h0 (2 * k))
        {h | GoodCor43History B N' (stageHistory B γ a 0 h0 (2 * k) h.1) ∧
          HasExactZeroFirstInside B γ a h0 (2 * k) h} := by
  let μ := survivingUniformLaw γ a 0 h0 (2 * k)
  have hreturn := probability_good_mul_walkReturn B γ a ha h0 N' k hgeom
  have hret := walkReturnProbability_ge_inv_two_sqrt_of_le
    (k := k) (B := zeroHeightWalkLength N')
    (by have hpos := zeroHeightWalkLength_pos N'
        rw [← hk] at hpos
        omega)
    (by rw [← hk]; omega)
  have hmono : Coupling.probability μ
      {h | GoodCor43History B N' (stageHistory B γ a 0 h0 (2 * k) h.1) ∧
        walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 (2 * k) h i.1) = 0} ≤
      Coupling.probability μ
      {h | GoodCor43History B N' (stageHistory B γ a 0 h0 (2 * k) h.1) ∧
        HasExactZeroFirstInside B γ a h0 (2 * k) h} := by
    apply Coupling.probability_mono
    intro h hh
    exact ⟨hh.1, exactZeroFirstInside_of_good_of_walkReturn B γ a h0 N' k hk h hh.1 hh.2⟩
  calc
    1 / (4 * Real.sqrt (zeroHeightWalkLength N')) =
        (1 / 2 : ℝ) * (1 / (2 * Real.sqrt (zeroHeightWalkLength N'))) := by ring
    _ ≤ (1 / 2 : ℝ) * walkReturnProbability k :=
      mul_le_mul_of_nonneg_left hret (by norm_num)
    _ ≤ Coupling.probability μ
        {h | GoodCor43History B N' (stageHistory B γ a 0 h0 (2 * k) h.1)} *
          walkReturnProbability k :=
      mul_le_mul_of_nonneg_right hgood (ENNReal.toReal_nonneg)
    _ = Coupling.probability μ
        {h | GoodCor43History B N' (stageHistory B γ a 0 h0 (2 * k) h.1) ∧
          walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 (2 * k) h i.1) = 0} :=
      hreturn.symm
    _ ≤ _ := hmono

/-- The same lower bound is strictly positive whenever the loop-count history
has the source's `1/2` lower bound. -/
theorem probability_good_exactZeroFirstInside_pos
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (N' k : ℕ) (hk : 2 * k = zeroHeightWalkLength N')
    (hgeom : StoppedHistoryGeometry γ a ha 0 h0 (2 * k))
    [Fintype (SurvivingExtension γ a 0 h0 (2 * k))]
    [Nonempty (SurvivingExtension γ a 0 h0 (2 * k))]
    (hgood : 1 / 2 ≤ Coupling.probability (survivingUniformLaw γ a 0 h0 (2 * k))
      {h | GoodCor43History B N' (stageHistory B γ a 0 h0 (2 * k) h.1)}) :
    0 < Coupling.probability (survivingUniformLaw γ a 0 h0 (2 * k))
      {h | GoodCor43History B N' (stageHistory B γ a 0 h0 (2 * k) h.1) ∧
        HasExactZeroFirstInside B γ a h0 (2 * k) h} := by
  have hpos := zeroHeightWalkLength_pos N'
  have hsqrt : 0 < Real.sqrt (zeroHeightWalkLength N') := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast hpos
  exact (show 0 < 1 / (4 * Real.sqrt (zeroHeightWalkLength N')) by positivity).trans_le
    (probability_good_exactZeroFirstInside_lower B γ a ha h0 N' k hk hgeom hgood)

/-- Uniform form under the controlled-loops bound `N' ≤ b`.  Since
`zeroHeightWalkLength N' ≤ N' + 2`, the return constant can be chosen
independently of the actual nonzero remaining scale. -/
theorem probability_good_exactZeroFirstInside_uniform_lower
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (N' k b : ℕ) (hk : 2 * k = zeroHeightWalkLength N')
    (hN'b : N' ≤ b) (hgeom : StoppedHistoryGeometry γ a ha 0 h0 (2 * k))
    [Fintype (SurvivingExtension γ a 0 h0 (2 * k))]
    [Nonempty (SurvivingExtension γ a 0 h0 (2 * k))]
    (hgood : 1 / 2 ≤ Coupling.probability (survivingUniformLaw γ a 0 h0 (2 * k))
      {h | GoodCor43History B N' (stageHistory B γ a 0 h0 (2 * k) h.1)}) :
    1 / (4 * Real.sqrt (b + 2)) ≤
      Coupling.probability (survivingUniformLaw γ a 0 h0 (2 * k))
        {h | GoodCor43History B N' (stageHistory B γ a 0 h0 (2 * k) h.1) ∧
          HasExactZeroFirstInside B γ a h0 (2 * k) h} := by
  have hlen : zeroHeightWalkLength N' ≤ b + 2 := by
    have hcase := zeroHeightWalkLength_le_add_two N'
    omega
  have hsqrt : Real.sqrt (zeroHeightWalkLength N') ≤ Real.sqrt (b + 2) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast hlen
  have hpos := zeroHeightWalkLength_pos N'
  have hfrac : 1 / (4 * Real.sqrt (b + 2)) ≤
      1 / (4 * Real.sqrt (zeroHeightWalkLength N')) := by
    apply one_div_le_one_div_of_le
      (by positivity : (0 : ℝ) < 4 * Real.sqrt (zeroHeightWalkLength N'))
    exact mul_le_mul_of_nonneg_left hsqrt (by norm_num)
  exact hfrac.trans
    (probability_good_exactZeroFirstInside_lower B γ a ha h0 N' k hk hgeom hgood)

private lemma exactZeroFirstInside_of_good_of_prefixWalkReturn
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (n N' k : ℕ) (hk : 2 * k = zeroHeightWalkLength N') (hkn : 2 * k ≤ n)
    (h : SurvivingExtension γ a 0 h0 n)
    (hg : GoodCor43History B N' (stageHistory B γ a 0 h0 n h.1))
    (hr : walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 n h i.1) = 0) :
    HasExactZeroFirstInside B γ a h0 n h := by
  let root := interiorRoot γ a 0 h0 h.1
  let L := genuineEssentialTrace n root
  have hsurv : L.length = n := h.2
  have hlen : 2 * k ≤ L.length := by omega
  have hchain : List.IsChain EssentialLoopStep (root :: L) :=
    genuineEssentialTrace_isChain n root
  have hzero : walkEndpoint (Cor43.essentialWalkChoices
      (Cor43.essentialSignSequence root L) (2 * k)) = 0 := hr
  have hreturn : ((root :: L)[2 * k]?.map EssentialLoopDatum.height) = some 0 :=
    Cor43.traceHeight_eq_zero_of_walkEndpoint hchain rfl (2 * k) hlen hzero
  obtain ⟨δ, hindex, hget, _hinside, hδ⟩ :=
    Cor43.exists_firstInsideZeroModSix_eq_zero_of_return
      (genuineDomainTrace_nested n root) hg.1 hchain hg.2 hk hreturn
  exact ⟨2 * k - 1, δ, hindex, hget, hδ⟩

private lemma probability_good_mul_prefixWalkReturn
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (n N' k : ℕ) (hkn : 2 * k ≤ n)
    (hgeom : StoppedHistoryGeometry γ a ha 0 h0 n)
    [Fintype (SurvivingExtension γ a 0 h0 n)]
    [Nonempty (SurvivingExtension γ a 0 h0 n)] :
    Coupling.probability (survivingUniformLaw γ a 0 h0 n)
      {h | GoodCor43History B N' (stageHistory B γ a 0 h0 n h.1) ∧
        walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 n h i.1) = 0} =
      Coupling.probability (survivingUniformLaw γ a 0 h0 n)
        {h | GoodCor43History B N' (stageHistory B γ a 0 h0 n h.1)} *
          walkReturnProbability k := by
  classical
  let μ := survivingUniformLaw γ a 0 h0 n
  let G : EssentialHistory B → ℝ := fun hist => if GoodCor43History B N' hist then 1 else 0
  rw [probability_eq_expect_ite]
  calc
    _ = Coupling.expect μ (fun h => G (stageHistory B γ a 0 h0 n h.1) *
        if walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 n h i.1) = 0
          then 1 else 0) := by
      apply congrArg (Coupling.expect μ)
      funext h
      by_cases hg : GoodCor43History B N' (stageHistory B γ a 0 h0 n h.1) <;>
        by_cases hr : walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 n h i.1) = 0 <;>
        simp [G, hg, hr]
    _ = Coupling.expect μ (fun h => G (stageHistory B γ a 0 h0 n h.1)) *
        walkReturnProbability k :=
      survivingUniformLaw_history_mul_prefixWalkReturn B γ a ha 0 h0 n k hkn hgeom G
    _ = Coupling.probability μ
        {h | GoodCor43History B N' (stageHistory B γ a 0 h0 n h.1)} *
          walkReturnProbability k := by
      rw [probability_eq_expect_ite]
      apply congrArg (fun X => X * walkReturnProbability k)
      apply congrArg (Coupling.expect μ)
      funext h
      by_cases hg : GoodCor43History B N' (stageHistory B γ a 0 h0 n h.1) <;> simp [G, hg]

/-- Fixed-index product estimate on a longer surviving fibre.  No positive
lower bound for the probability of the fixed-index history is assumed. -/
theorem probability_good_exactZeroFirstInside_mul_lower
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (n N' k : ℕ)
    (hk : 2 * k = zeroHeightWalkLength N') (hkn : 2 * k ≤ n)
    (hgeom : StoppedHistoryGeometry γ a ha 0 h0 n)
    [Fintype (SurvivingExtension γ a 0 h0 n)]
    [Nonempty (SurvivingExtension γ a 0 h0 n)] :
    Coupling.probability (survivingUniformLaw γ a 0 h0 n)
        {h | GoodCor43History B N' (stageHistory B γ a 0 h0 n h.1)} /
        (2 * Real.sqrt (zeroHeightWalkLength N')) ≤
      Coupling.probability (survivingUniformLaw γ a 0 h0 n)
        {h | GoodCor43History B N' (stageHistory B γ a 0 h0 n h.1) ∧
          HasExactZeroFirstInside B γ a h0 n h} := by
  let μ := survivingUniformLaw γ a 0 h0 n
  have hreturn := probability_good_mul_prefixWalkReturn B γ a ha h0 n N' k hkn hgeom
  have hret := walkReturnProbability_ge_inv_two_sqrt_of_le
    (k := k) (B := zeroHeightWalkLength N')
    (by have hpos := zeroHeightWalkLength_pos N'
        rw [← hk] at hpos
        omega)
    (by rw [← hk]; omega)
  have hnonneg : 0 ≤ Coupling.probability μ
      {h | GoodCor43History B N' (stageHistory B γ a 0 h0 n h.1)} :=
    Coupling.probability_nonneg μ _
  have hmono : Coupling.probability μ
      {h | GoodCor43History B N' (stageHistory B γ a 0 h0 n h.1) ∧
        walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 n h i.1) = 0} ≤
      Coupling.probability μ
      {h | GoodCor43History B N' (stageHistory B γ a 0 h0 n h.1) ∧
        HasExactZeroFirstInside B γ a h0 n h} := by
    apply Coupling.probability_mono
    intro h hh
    exact ⟨hh.1, exactZeroFirstInside_of_good_of_prefixWalkReturn
      B γ a h0 n N' k hk hkn h hh.1 hh.2⟩
  calc
    Coupling.probability μ {h | GoodCor43History B N' (stageHistory B γ a 0 h0 n h.1)} /
        (2 * Real.sqrt (zeroHeightWalkLength N')) =
      Coupling.probability μ {h | GoodCor43History B N' (stageHistory B γ a 0 h0 n h.1)} *
        (1 / (2 * Real.sqrt (zeroHeightWalkLength N'))) := by ring
    _ ≤ Coupling.probability μ {h | GoodCor43History B N' (stageHistory B γ a 0 h0 n h.1)} *
        walkReturnProbability k := mul_le_mul_of_nonneg_left hret hnonneg
    _ = Coupling.probability μ
        {h | GoodCor43History B N' (stageHistory B γ a 0 h0 n h.1) ∧
          walkEndpoint (fun i : Fin (2 * k) => stageSignAt γ a 0 h0 n h i.1) = 0} :=
      hreturn.symm
    _ ≤ _ := hmono

/-- The global source loop-count event: some first-inside index at most `b`,
with at least two inside loops surviving. -/
def BoundedGoodCor43History (B : Finset (ℤ × ℤ)) (b : ℕ)
    (hist : EssentialHistory B) : Prop :=
  ∃ N', N' ≤ b ∧ GoodCor43History B N' hist

private lemma probability_eq_sum_of_bounded_partition {α : Type*} [Fintype α]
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

/-- **Global Ray--Spinka loop-count input to the Corollary-4.3 return
bound.**  The `depth` condition says that every corrected return window below
`b` is available on one surviving fibre.  The source's `1/2` estimate is used
only for the union of bounded loop-count histories, not separately for every
exact first-inside index. -/
theorem probability_boundedGood_exactZeroFirstInside_uniform_lower
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (n b : ℕ)
    (hdepth : ∀ j ≤ b, zeroHeightWalkLength j ≤ n)
    (hgeom : StoppedHistoryGeometry γ a ha 0 h0 n)
    [Fintype (SurvivingExtension γ a 0 h0 n)]
    [Nonempty (SurvivingExtension γ a 0 h0 n)]
    (hgood : 1 / 2 ≤ Coupling.probability (survivingUniformLaw γ a 0 h0 n)
      {h | BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h.1)}) :
    1 / (4 * Real.sqrt (b + 2)) ≤
      Coupling.probability (survivingUniformLaw γ a 0 h0 n)
        {h | BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h.1) ∧
          HasExactZeroFirstInside B γ a h0 n h} := by
  classical
  let μ := survivingUniformLaw γ a 0 h0 n
  let U : Set (SurvivingExtension γ a 0 h0 n) :=
    {h | BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h.1)}
  let S : ℕ → Set (SurvivingExtension γ a 0 h0 n) := fun j =>
    {h | GoodCor43History B j (stageHistory B γ a 0 h0 n h.1)}
  let Z : Set (SurvivingExtension γ a 0 h0 n) := {h | HasExactZeroFirstInside B γ a h0 n h}
  let UZ : Set (SurvivingExtension γ a 0 h0 n) :=
    {h | BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h.1) ∧
      HasExactZeroFirstInside B γ a h0 n h}
  let SZ : ℕ → Set (SurvivingExtension γ a 0 h0 n) := fun j =>
    {h | GoodCor43History B j (stageHistory B γ a 0 h0 n h.1) ∧
      HasExactZeroFirstInside B γ a h0 n h}
  have hdisjoint (h) (i j : ℕ) (hij : i ≠ j) (hi : h ∈ S i) (hj : h ∈ S j) : False := by
    apply hij
    exact Option.some.inj (hi.1.symm.trans hj.1)
  have hmem (h) : h ∈ U ↔ ∃ j ≤ b, h ∈ S j := by
    rfl
  have hsumGood : Coupling.probability μ U =
      ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (S j) :=
    probability_eq_sum_of_bounded_partition μ S U b hmem hdisjoint
  have hmemZ (h) : h ∈ UZ ↔ ∃ j ≤ b, h ∈ SZ j := by
    constructor
    · intro hh
      obtain ⟨j, hjb, hgj⟩ := hh.1
      exact ⟨j, hjb, hgj, hh.2⟩
    · rintro ⟨j, hjb, hgj, hz⟩
      exact ⟨⟨j, hjb, hgj⟩, hz⟩
  have hdisjointZ (h) (i j : ℕ) (hij : i ≠ j) (hi : h ∈ SZ i) (hj : h ∈ SZ j) : False := by
    apply hij
    exact Option.some.inj (hi.1.1.symm.trans hj.1.1)
  have hsumSuccess : Coupling.probability μ UZ =
      ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (SZ j) :=
    probability_eq_sum_of_bounded_partition μ SZ UZ b hmemZ hdisjointZ
  have hterm (j : ℕ) (hj : j ∈ Finset.range (b + 1)) :
      (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ (S j) ≤
        Coupling.probability μ (SZ j) := by
    have hjb : j ≤ b := by
      have hlt := Finset.mem_range.mp hj
      omega
    have hbase := probability_good_exactZeroFirstInside_mul_lower
      B γ a ha h0 n j (zeroHeightReturnIndex j)
      (two_mul_zeroHeightReturnIndex j) (by
        simpa only [two_mul_zeroHeightReturnIndex] using hdepth j hjb) hgeom
    have hlen : zeroHeightWalkLength j ≤ b + 2 := by
      have htwo := zeroHeightWalkLength_le_add_two j
      omega
    have hsqrt : Real.sqrt (zeroHeightWalkLength j) ≤ Real.sqrt (b + 2) := by
      apply Real.sqrt_le_sqrt
      exact_mod_cast hlen
    have hpos := zeroHeightWalkLength_pos j
    have hfrac : 1 / (2 * Real.sqrt (b + 2)) ≤
        1 / (2 * Real.sqrt (zeroHeightWalkLength j)) := by
      apply one_div_le_one_div_of_le
        (by positivity : (0 : ℝ) < 2 * Real.sqrt (zeroHeightWalkLength j))
      exact mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    have hnonneg : 0 ≤ Coupling.probability μ (S j) := Coupling.probability_nonneg μ _
    calc
      (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ (S j) =
          Coupling.probability μ (S j) * (1 / (2 * Real.sqrt (b + 2))) := by ring
      _ ≤ Coupling.probability μ (S j) *
          (1 / (2 * Real.sqrt (zeroHeightWalkLength j))) :=
        mul_le_mul_of_nonneg_left hfrac hnonneg
      _ = Coupling.probability μ (S j) /
          (2 * Real.sqrt (zeroHeightWalkLength j)) := by ring
      _ ≤ Coupling.probability μ (SZ j) := hbase
  have hc : (0 : ℝ) ≤ 1 / (2 * Real.sqrt (b + 2)) := by positivity
  calc
    1 / (4 * Real.sqrt (b + 2)) =
        (1 / 2 : ℝ) * (1 / (2 * Real.sqrt (b + 2))) := by ring
    _ ≤ Coupling.probability μ U * (1 / (2 * Real.sqrt (b + 2))) :=
      mul_le_mul_of_nonneg_right hgood hc
    _ = (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ U := by ring
    _ = (1 / (2 * Real.sqrt (b + 2))) *
        ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (S j) := by rw [hsumGood]
    _ = ∑ j ∈ Finset.range (b + 1),
        (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ (S j) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (b + 1), Coupling.probability μ (SZ j) :=
      Finset.sum_le_sum hterm
    _ = Coupling.probability μ UZ := hsumSuccess.symm

/-- Positive global form, again using the loop-count estimate only on the
union of bounded histories. -/
theorem probability_boundedGood_exactZeroFirstInside_pos
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0) (n b : ℕ)
    (hdepth : ∀ j ≤ b, zeroHeightWalkLength j ≤ n)
    (hgeom : StoppedHistoryGeometry γ a ha 0 h0 n)
    [Fintype (SurvivingExtension γ a 0 h0 n)]
    [Nonempty (SurvivingExtension γ a 0 h0 n)]
    (hgood : 1 / 2 ≤ Coupling.probability (survivingUniformLaw γ a 0 h0 n)
      {h | BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h.1)}) :
    0 < Coupling.probability (survivingUniformLaw γ a 0 h0 n)
      {h | BoundedGoodCor43History B b (stageHistory B γ a 0 h0 n h.1) ∧
        HasExactZeroFirstInside B γ a h0 n h} := by
  have hpos : 0 < 1 / (4 * Real.sqrt (b + 2)) := by positivity
  exact hpos.trans_le
    (probability_boundedGood_exactZeroFirstInside_uniform_lower
      B γ a ha h0 n b hdepth hgeom hgood)

/-- Recertify a genuine exact-zero essential datum as a level-zero-mod-six
circuit.  The separating circuit and its enclosed domain are unchanged. -/
def essentialZeroModSixCertificate {h : ℤ × ℤ → ℤ} (δ : EssentialLoopDatum h v)
    (hδ : δ.height = 0) : CertifiedLevelLoop h v 6 where
  circuit := δ.certificate.circuit
  enclosed := δ.certificate.enclosed
  exterior := δ.certificate.exterior
  target_mem := δ.certificate.target_mem
  circuit_subset := δ.certificate.circuit_subset
  exterior_not_mem := δ.certificate.exterior_not_mem
  exterior_not_circuit := δ.certificate.exterior_not_circuit
  separates := δ.certificate.separates
  level z hz := by
    rw [δ.exact_level z hz, hδ]
    norm_num
  circuit_ne := δ.certificate.circuit_ne

@[simp] lemma essentialZeroModSixCertificate_circuit {h : ℤ × ℤ → ℤ}
    (δ : EssentialLoopDatum h v) (hδ : δ.height = 0) :
    (essentialZeroModSixCertificate δ hδ).circuit = δ.certificate.circuit := rfl

@[simp] lemma essentialZeroModSixCertificate_enclosed {h : ℤ × ℤ → ℤ}
    (δ : EssentialLoopDatum h v) (hδ : δ.height = 0) :
    (essentialZeroModSixCertificate δ hδ).enclosed = δ.certificate.enclosed := rfl

/-- Successful adaptive state carried by a chosen exact-zero essential loop. -/
def essentialZeroAdaptiveState {h : ℤ × ℤ → ℤ} (δ : EssentialLoopDatum h v) :
    AdaptiveLoopState v where
  unprimed := δ.certificate.enclosed
  prime := some δ.certificate.enclosed
  prime_subset D hD := by
    simp only [Option.some.injEq] at hD
    subst D
    exact Finset.Subset.rfl
  succeeded := true

/-- The selected exact-zero circuit is common to the dominated height. -/
theorem commonZeroHeightLoop_essentialZero_of_abs_le {h h' : ℤ × ℤ → ℤ}
    (δ : EssentialLoopDatum h v) (hδ : δ.height = 0)
    (hdom : ∀ z ∈ δ.certificate.circuit, |h' z| ≤ |h z|) :
    CommonZeroHeightLoop (essentialZeroAdaptiveState δ) h h' := by
  let γ := essentialZeroModSixCertificate δ hδ
  let C : Finset (CertifiedLevelLoop h v 6) := {γ}
  have hC : C.Nonempty := Finset.singleton_nonempty γ
  have houter : outermostEnclosedLoop C hC = γ := by
    have hm := outermostEnclosedLoop_mem C hC
    simpa [C] using hm
  apply HistoryTwoStepSuccess.commonZeroHeightLoop_of_abs_le C hC
  · dsimp only
    rw [houter]
    exact ⟨rfl, rfl, rfl⟩
  · intro z hz
    rw [houter] at hz
    change z ∈ δ.certificate.circuit at hz
    exact (δ.exact_level z hz).trans hδ
  · intro z hz
    rw [houter] at hz
    change z ∈ δ.certificate.circuit at hz
    exact hdom z hz

/-- **Copy-to-coupling consumer.**  From a genuine first-inside exact-zero
circuit and the source's absolute-height domination on the current root
interior, obtain the literal successful common-zero-loop state.  Its common
interior splice agrees in height and colour at the exploration target.  No
containment of an arbitrary observation box is asserted. -/
theorem exists_commonZeroHeightPair_target_of_exactZeroFirstInside
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) (n : ℕ)
    (h : SurvivingExtension γ a 0 h0 n)
    (hs : HasExactZeroFirstInside B γ a h0 n h)
    (h' : ℤ × ℤ → ℤ)
    (hdom : ∀ z ∈ γ.enclosed, |h' z| ≤ |extendedHeight γ h.1 z|) :
    ∃ new : AdaptiveLoopState v, v ∈ new.unprimed ∧
      CommonZeroHeightLoop new (extendedHeight γ h.1) h' ∧
      (commonZeroHeightPair new (extendedHeight γ h.1) h').1 v =
        (commonZeroHeightPair new (extendedHeight γ h.1) h').2 v ∧
      (((commonZeroHeightPair new (extendedHeight γ h.1) h').1 v : ℤ) : ZMod 3) =
        (((commonZeroHeightPair new (extendedHeight γ h.1) h').2 v : ℤ) : ZMod 3) := by
  obtain ⟨i, δ, _hindex, hget, hδ⟩ := hs
  have hδmem : δ ∈ genuineEssentialTrace n (interiorRoot γ a 0 h0 h.1) := by
    obtain ⟨hi, hδeq⟩ := List.getElem?_eq_some_iff.mp hget
    exact List.mem_iff_getElem.mpr ⟨i, hi, hδeq⟩
  have hsub : δ.certificate.enclosed ⊆ γ.enclosed :=
    (genuineEssentialTrace_spec n (interiorRoot γ a 0 h0 h.1)).2.1 δ hδmem
  have hdom' : ∀ z ∈ δ.certificate.circuit,
      |h' z| ≤ |extendedHeight γ h.1 z| := by
    intro z hz
    exact hdom z (hsub (δ.certificate.circuit_subset z hz))
  have hcommon := commonZeroHeightLoop_essentialZero_of_abs_le δ hδ hdom'
  refine ⟨essentialZeroAdaptiveState δ, δ.certificate.target_mem, hcommon,
    commonZeroHeightPair_target hcommon, ?_⟩
  rw [commonZeroHeightPair_target hcommon]

end

end SquareIce.RaySpinka.Cor43GenuineProbability
