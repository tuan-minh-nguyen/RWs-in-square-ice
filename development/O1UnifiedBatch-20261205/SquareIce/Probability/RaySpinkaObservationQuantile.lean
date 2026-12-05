import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith

set_option warningAsError true
set_option maxHeartbeats 1600000

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka.ExactAbsoluteObservation
noncomputable section
private local instance (p : Prop) : Decidable p := Classical.propDecidable p

private def cum {α : Type*} [Fintype α] [LinearOrder α] (p : α → ℝ) (i : α) : ℝ :=
  ∑ k, if k ≤ i then p k else 0

private def pre {α : Type*} [Fintype α] [LinearOrder α] (p : α → ℝ) (i : α) : ℝ :=
  ∑ k, if k < i then p k else 0

private def w {α β : Type*} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (p : α → ℝ) (q : β → ℝ) (i : α) (j : β) : ℝ :=
  max 0 (min (cum p i) (cum q j) - max (pre p i) (pre q j))

private lemma pre_le_cum {α : Type*} [Fintype α] [LinearOrder α]
    {p : α → ℝ} (hp : 0 ≤ p) (i : α) : pre p i ≤ cum p i := by
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k < i
  · simp [hk, hk.le]
  · simp only [hk, ↓reduceIte]
    split
    · exact hp k
    · exact le_rfl

private lemma cum_sub_pre {α : Type*} [Fintype α] [LinearOrder α]
    (p : α → ℝ) (i : α) : cum p i - pre p i = p i := by
  unfold cum pre
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    by_cases hbi : b ≤ i
    · have hlt : b < i := lt_of_le_of_ne hbi hb
      simp [hbi, hlt]
    · have hib : i ≤ b := le_of_not_ge hbi
      simp [hbi, not_lt.mpr hib]
  · simp

private lemma pre_nonneg {α : Type*} [Fintype α] [LinearOrder α]
    {p : α → ℝ} (hp : 0 ≤ p) (i : α) : 0 ≤ pre p i := by
  apply Finset.sum_nonneg
  intro k _
  split
  · exact hp k
  · exact le_rfl

private lemma cum_nonneg {α : Type*} [Fintype α] [LinearOrder α]
    {p : α → ℝ} (hp : 0 ≤ p) (i : α) : 0 ≤ cum p i := by
  apply Finset.sum_nonneg
  intro k _
  split
  · exact hp k
  · exact le_rfl

private lemma cum_le_one {α : Type*} [Fintype α] [LinearOrder α]
    {p : α → ℝ} (hp : 0 ≤ p) (hsum : ∑ k, p k = 1) (i : α) : cum p i ≤ 1 := by
  rw [← hsum]
  apply Finset.sum_le_sum
  intro k _
  split
  · exact le_rfl
  · exact hp k

private lemma overlap_identity {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    max 0 (min b d - max a c) = max 0 (min b d - a) - max 0 (min b c - a) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

private lemma w_nonneg {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] (p : α → ℝ) (q : β → ℝ) (i : α) (j : β) :
    0 ≤ w p q i j := le_max_left _ _

/-- The one fixed row has the prescribed mass by a telescoping overlap sum. -/
private lemma sum_w_row {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] {p : α → ℝ} {q : β → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpsum : ∑ k, p k = 1) (hqsum : ∑ k, q k = 1)
    (i : α) : ∑ j : β, w p q i j = p i := by
  let n := Fintype.card β
  let eu : (↥(Finset.univ : Finset β)) ≃o β := {
    toFun := fun x => x.1
    invFun := fun x => ⟨x, Finset.mem_univ x⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := by intros; rfl }
  let e : Fin n ≃o β := (Finset.orderIsoOfFin Finset.univ (by simp [n])).trans eu
  let Q : ℕ → ℝ := fun r => ∑ k : Fin n, if k.1 < r then q (e k) else 0
  let T : ℝ → ℝ := fun t => max 0 (min (cum p i) t - pre p i)
  have hcum (j : Fin n) : cum q (e j) = Q (j.1 + 1) := by
    unfold cum Q
    calc
      (∑ k, if k ≤ e j then q k else 0) =
          ∑ k : Fin n, if e k ≤ e j then q (e k) else 0 := by
        symm
        apply Fintype.sum_equiv e.toEquiv
        intro k
        rfl
      _ = Q (j.1 + 1) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k ≤ j
        · have hle : e k ≤ e j := e.le_iff_le.mpr hk
          have hlt : k.1 < j.1 + 1 := by omega
          simp [hle, hlt]
        · have hnle : ¬ e k ≤ e j := fun h => hk (e.le_iff_le.mp h)
          have hnlt : ¬ k.1 < j.1 + 1 := by omega
          simp [hnle, hnlt]
  have hpre (j : Fin n) : pre q (e j) = Q j.1 := by
    unfold pre Q
    calc
      (∑ k, if k < e j then q k else 0) =
          ∑ k : Fin n, if e k < e j then q (e k) else 0 := by
        symm
        apply Fintype.sum_equiv e.toEquiv
        intro k
        rfl
      _ = Q j.1 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k < j
        · have hlt : e k < e j := e.lt_iff_lt.mpr hk
          have hlt' : k.1 < j.1 := hk
          simp [hlt, hlt']
        · have hnlt : ¬ e k < e j := fun h => hk (e.lt_iff_lt.mp h)
          have hnlt' : ¬ k.1 < j.1 := hk
          simp [hnlt, hnlt']
  have hstep (j : Fin n) : w p q i (e j) = T (Q (j.1 + 1)) - T (Q j.1) := by
    unfold w T
    rw [hcum, hpre]
    have hQ : Q j.1 ≤ Q (j.1 + 1) := by
      rw [← hpre j, ← hcum j]
      exact pre_le_cum hq (e j)
    exact overlap_identity (pre_le_cum hp i) hQ
  calc
    (∑ j : β, w p q i j) = ∑ j : Fin n, w p q i (e j) := by
      symm
      apply Fintype.sum_equiv e.toEquiv
      intro j
      rfl
    _ = ∑ j : Fin n, (T (Q (j.1 + 1)) - T (Q j.1)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hstep j
    _ = ∑ r ∈ Finset.range n, (T (Q (r + 1)) - T (Q r)) := by
      exact Fin.sum_univ_eq_sum_range (fun r => T (Q (r + 1)) - T (Q r)) n
    _ = T (Q n) - T (Q 0) := Finset.sum_range_sub (fun r => T (Q r)) n
    _ = p i := by
      have hQn : Q n = 1 := by
        unfold Q
        calc
          _ = ∑ k : Fin n, q (e k) := by
            apply Finset.sum_congr rfl
            intro k _
            simp [k.2]
          _ = ∑ k : β, q k := e.toEquiv.sum_comp q
          _ = 1 := hqsum
      have hQ0 : Q 0 = 0 := by simp [Q]
      rw [hQn, hQ0]
      have hle : cum p i ≤ 1 := cum_le_one hp hpsum i
      have hnonneg : 0 ≤ cum p i := cum_nonneg hp i
      have hpre0 : 0 ≤ pre p i := pre_nonneg hp i
      have hpc : pre p i ≤ cum p i := pre_le_cum hp i
      simp only [T]
      rw [min_eq_left hle, min_eq_right hnonneg]
      rw [max_eq_right (by linarith : 0 ≤ cum p i - pre p i)]
      rw [max_eq_left (by linarith : 0 - pre p i ≤ 0)]
      simpa using cum_sub_pre p i


noncomputable section
private local instance (p : Prop) : Decidable p := Classical.propDecidable p

private lemma w_comm {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] (p : α → ℝ) (q : β → ℝ) (i : α) (j : β) :
    w p q i j = w q p j i := by
  unfold w
  rw [min_comm (cum p i) (cum q j), max_comm (pre p i) (pre q j)]

private lemma sum_w_col {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] {p : α → ℝ} {q : β → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpsum : ∑ k, p k = 1) (hqsum : ∑ k, q k = 1)
    (j : β) : ∑ i : α, w p q i j = q j := by
  calc
    _ = ∑ i : α, w q p j i := by
      apply Finset.sum_congr rfl
      intro i _
      exact w_comm p q i j
    _ = q j := sum_w_row hq hp hqsum hpsum j

private lemma sum_w {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] {p : α → ℝ} {q : β → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpsum : ∑ k, p k = 1) (hqsum : ∑ k, q k = 1) :
    ∑ z : α × β, w p q z.1 z.2 = 1 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : α, p i := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_w_row hp hq hpsum hqsum i
    _ = 1 := hpsum

private def valueCdf {α : Type*} [Fintype α] (a : α → ℤ) (p : α → ℝ) (z : ℤ) : ℝ :=
  ∑ i, if a i ≤ z then p i else 0

private lemma ordered_w_of_cdf {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] (a : α → ℤ) (b : β → ℤ)
    (ha : StrictMono a) (hb : StrictMono b) {p : α → ℝ} {q : β → ℝ}
    (hp : 0 ≤ p)
    (hcdf : ∀ z, valueCdf b q z ≤ valueCdf a p z)
    (i : α) (j : β) (hij : w p q i j ≠ 0) : a i ≤ b j := by
  by_contra hn
  have hba : b j < a i := lt_of_not_ge hn
  have hqp : cum q j ≤ pre p i := by
    have hpre : valueCdf a p (b j) ≤ pre p i := by
      unfold valueCdf pre
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : a k ≤ b j
      · have hki : k < i := ha.lt_iff_lt.mp (lt_of_le_of_lt hk hba)
        simp [hk, hki]
      · simp only [hk, ↓reduceIte]
        split
        · exact hp k
        · exact le_rfl
    have hcq : cum q j = valueCdf b q (b j) := by
      unfold cum valueCdf
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k ≤ j
      · have hv : b k ≤ b j := hb.le_iff_le.mpr hk
        simp [hk, hv]
      · have hv : ¬ b k ≤ b j := fun h => hk (hb.le_iff_le.mp h)
        simp [hk, hv]
    calc
      cum q j = valueCdf b q (b j) := hcq
      _ ≤ valueCdf a p (b j) := hcdf _
      _ ≤ pre p i := hpre
  have hmin : min (cum p i) (cum q j) ≤ max (pre p i) (pre q j) := by
    exact (min_le_right _ _).trans (hqp.trans (le_max_left _ _))
  apply hij
  unfold w
  exact max_eq_left (sub_nonpos.mpr hmin)

/-- The explicit finite quantile coupling for integer-valued one-site laws. -/
private theorem exists_integer_quantile_coupling {α β : Type*}
    [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (a : α → ℤ) (b : β → ℤ) (ha : StrictMono a) (hb : StrictMono b)
    (p : α → ℝ) (q : β → ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpsum : ∑ i, p i = 1) (hqsum : ∑ i, q i = 1)
    (hcdf : ∀ z, valueCdf b q z ≤ valueCdf a p z) :
    ∃ c : α × β → ℝ, (∀ z, 0 ≤ c z) ∧ (∑ z, c z = 1) ∧
      (∀ i, ∑ j, c (i, j) = p i) ∧ (∀ j, ∑ i, c (i, j) = q j) ∧
      (∀ i j, c (i, j) ≠ 0 → a i ≤ b j) := by
  refine ⟨fun z => w p q z.1 z.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact w_nonneg p q z.1 z.2
  · exact sum_w hp hq hpsum hqsum
  · intro i
    exact sum_w_row hp hq hpsum hqsum i
  · intro j
    exact sum_w_col hp hq hpsum hqsum j
  · exact ordered_w_of_cdf a b ha hb hp hcdf



/-- Public PMF form of the finite integer quantile coupling. The private
quantile proof above is unchanged. -/
theorem exists_ordered_observationPMF {A : Type*} [Fintype A] [LinearOrder A]
    (val : A → ℤ) (hv : StrictMono val) (μ ν : PMF A)
    (hcdf : ∀ z : ℤ,
      (∑ i, if val i ≤ z then (ν i).toReal else 0) ≤
      ∑ i, if val i ≤ z then (μ i).toReal else 0) :
    ∃ p : PMF (A × A), p.map Prod.fst = μ ∧ p.map Prod.snd = ν ∧
      ∀ z ∈ p.support, val z.1 ≤ val z.2 := by
  have total (q : PMF A) : ∑ i, (q i).toReal = 1 := by
    have hq : ∑ i, q i = 1 := by
      simpa only [tsum_fintype] using q.tsum_coe
    rw [← ENNReal.toReal_sum (fun i _ => q.apply_ne_top i), hq, ENNReal.toReal_one]
  obtain ⟨c, hc0, hc1, hrow, hcol, horder⟩ := exists_integer_quantile_coupling
    val val hv hv (fun i => (μ i).toReal) (fun i => (ν i).toReal)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (total μ) (total ν) hcdf
  let p := PMF.ofFintype (fun z => ENNReal.ofReal (c z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hc0 z), hc1, ENNReal.ofReal_one])
  refine ⟨p, ?_, ?_, ?_⟩
  · apply PMF.ext
    intro a
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    change (∑ i : A, ∑ j : A, if a = i then ENNReal.ofReal (c (i,j)) else 0) = μ a
    calc
      _ = ∑ i : A, if a = i then ∑ j : A, ENNReal.ofReal (c (i,j)) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : a = i <;> simp [h]
      _ = ∑ j : A, ENNReal.ofReal (c (a,j)) := by simp
      _ = μ a := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hc0 (a,j)), hrow]
        exact ENNReal.ofReal_toReal (μ.apply_ne_top a)
  · apply PMF.ext
    intro a
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
    change (∑ j : A, ∑ i : A, if a = j then ENNReal.ofReal (c (i,j)) else 0) = ν a
    calc
      _ = ∑ j : A, if a = j then ∑ i : A, ENNReal.ofReal (c (i,j)) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : a = j <;> simp [h]
      _ = ∑ i : A, ENNReal.ofReal (c (i,a)) := by simp
      _ = ν a := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hc0 (i,a)), hcol]
        exact ENNReal.ofReal_toReal (ν.apply_ne_top a)
  · intro z hz
    apply horder z.1 z.2
    intro h
    exact (p.mem_support_iff z).mp hz (by change ENNReal.ofReal (c z) = 0; simp [h])


end
end
end SquareIce.RaySpinka.ExactAbsoluteObservation
