import Mathlib.Combinatorics.Pigeonhole
import SquareIce.Components.ContinuousArmHighThresholdTransfer
import Mathlib.Order.Interval.Finset.Fin
import SquareIce.Probability.DKKLMAnnulusAlternatingSubpaths
import SquareIce.Probability.DKKLMContinuousSignedRectangle
import SquareIce.Probability.DKKLMSquareAnnulusOrder

set_option autoImplicit false
set_option warningAsError true

/-! # Four rectangles in a doubled square annulus

We stop each arm on an intermediate square with an integral centre and
radius. The cyclic order of the arms is preserved, so the paths reaching
any one of its sides form a consecutive part of the alternating family.
This is the geometric reduction used in DKKLM, arXiv:2603.06268v1, (339).
-/

open Set
open scoped unitInterval
open SquareIce.TorusLimit.DKKLMAuxiliary.RadialCellCrossing

namespace SquareIce.DoublingAnnulus
open OrderedRectangleCrossings SeparatedAnnulusGrid

private theorem exists_stripSubpath {p q : ℝ × ℝ} (γ : Path p q)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hp : f p < a) (hab : a < b) (hq : f q = b)
    (hunique : ∀ z ∈ range γ, f z = b → z = q) :
    ∃ (p' : ℝ × ℝ) (δ : Path p' q), f p' = a ∧ range δ ⊆ range γ ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, f (δ.extend t) ∈ Ioo a b := by
  let F (t : ℝ) := f (γ.extend t)
  have hF : Continuous F := hf.comp γ.continuous_extend
  have hzero : F 0 < a := by simpa [F] using hp
  have hone : F 1 = b := by simpa [F] using hq
  obtain ⟨v, hv, hvb, hbefore⟩ :=
    exists_firstHit hF.continuousOn (by norm_num) (hzero.trans hab) hone.ge
  obtain ⟨u, hu, hua, hafter⟩ := exists_lastLower hF.continuousOn hv.1 hzero.le
    (hab.trans_eq hvb.symm)
  have huv : u < v := lt_of_le_of_ne hu.2 (fun h => hab.ne (hua.symm.trans (h ▸ hvb)))
  have hend : γ.extend v = q := by
    apply hunique _ _ hvb
    rw [← γ.extend_range]
    exact mem_range_self v
  let g (t : ℝ) := γ.extend (u + (v - u) * t)
  have hg : Continuous g := γ.continuous_extend.comp (by fun_prop)
  let δ : Path (γ.extend u) q := Path.ofLine hg.continuousOn (by simp [g])
    (by simpa [g] using hend)
  refine ⟨_, δ, hua, ?_, ?_⟩
  · rintro z ⟨t, rfl⟩
    rw [← γ.extend_range]
    exact mem_range_self (u + (v - u) * (t : ℝ))
  · intro t ht
    rw [δ.extend_extends' ⟨t, Ioo_subset_Icc_self ht⟩]
    change F (u + (v - u) * t) ∈ Ioo a b
    have h₁ : u < u + (v - u) * t :=
      lt_add_of_pos_right _ (mul_pos (sub_pos.mpr huv) ht.1)
    have h₂ : u + (v - u) * t < v := by
      linarith [mul_lt_mul_of_pos_left ht.2 (sub_pos.mpr huv)]
    exact ⟨hafter _ ⟨h₁, h₂.le⟩, hbefore _ ⟨hu.1.trans h₁.le, h₂⟩⟩

private noncomputable def boundarySide (b u : ℝ) : Fin 4 :=
  if u ≤ 2 * b then 0 else if u ≤ 4 * b then 1 else if u ≤ 6 * b then 2 else 3

private theorem monotone_boundarySide (b : ℝ) : Monotone (boundarySide b) := by
  intro u v huv
  unfold boundarySide
  split_ifs <;> first | decide | linarith

/-- Directions in the order bottom, right, top, left. -/
def direction (j : Fin 4) : Fin 4 := ![1, 0, 3, 2] j

private def outwardSign (j : Fin 4) : ℝ :=
  if j.val < 2 then 1 else -1

private def orderSign (j : Fin 4) : ℝ :=
  if j = 1 ∨ j = 2 then -1 else 1

private def sideProgress (j : Fin 4) (y z : ℝ × ℝ) : ℝ :=
  outwardSign j * (realCrossingProgress (direction j) z - realCrossingProgress (direction j) y)

private theorem continuous_sideProgress (j : Fin 4) (y : ℝ × ℝ) :
    Continuous (sideProgress j y) := by
  unfold sideProgress realCrossingProgress
  split <;> fun_prop

private theorem sideProgress_le_squareDistance (j : Fin 4) (y z : ℝ × ℝ) :
    sideProgress j y z ≤ squareDistance y z := by
  have hx₁ := (le_abs_self (z.1 - y.1)).trans
    (le_max_left |z.1 - y.1| |z.2 - y.2|)
  have hx₂ := (neg_le_abs (z.1 - y.1)).trans
    (le_max_left |z.1 - y.1| |z.2 - y.2|)
  have hy₁ := (le_abs_self (z.2 - y.2)).trans
    (le_max_right |z.1 - y.1| |z.2 - y.2|)
  have hy₂ := (neg_le_abs (z.2 - y.2)).trans
    (le_max_right |z.1 - y.1| |z.2 - y.2|)
  fin_cases j
  · simpa (disch := decide) [sideProgress, outwardSign, direction, realCrossingProgress,
      squareDistance, neg_sub_neg, neg_sub, add_comm] using hy₂
  · simpa (disch := decide) [sideProgress, outwardSign, direction, realCrossingProgress,
      squareDistance] using hx₁
  · simpa (disch := decide) [sideProgress, outwardSign, direction, realCrossingProgress,
      squareDistance, neg_sub_neg, neg_sub, add_comm] using hy₁
  · simpa (disch := decide) [sideProgress, outwardSign, direction, realCrossingProgress,
      squareDistance, neg_sub] using hx₂

private theorem realCrossingOrder_mem_Icc (d : Fin 4) {y z : ℝ × ℝ} {b : ℝ}
    (hz : squareDistance y z ≤ b) :
    realCrossingOrder d z ∈ Icc (realCrossingOrder d y - b) (realCrossingOrder d y + b) := by
  have hx := abs_le.mp ((le_max_left |z.1 - y.1| |z.2 - y.2|).trans hz)
  have hy := abs_le.mp ((le_max_right |z.1 - y.1| |z.2 - y.2|).trans hz)
  by_cases h : d = 0 ∨ d = 2 <;> simp only [realCrossingOrder, h, if_true, if_false]
  all_goals exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private theorem boundarySide_specs {y z : ℝ × ℝ} {b : ℝ}
    (hb : 0 < b) (hz : squareDistance y z = b) :
    let u := squareBoundaryArclength y b z
    let j := boundarySide b u
    sideProgress j y z = b ∧
      orderSign j * (realCrossingOrder (direction j) z - realCrossingOrder (direction j) y) =
        u - (2 * j.val + 1) * b := by
  dsimp only
  rcases squareBoundaryArclength_cases hz with h | h | h | h
  · obtain ⟨hh, hu, _, h₁⟩ := h
    rw [boundarySide, if_pos h₁]
    simp (disch := decide) [sideProgress, outwardSign, orderSign, direction,
      realCrossingProgress, realCrossingOrder]
    constructor <;> linarith
  · obtain ⟨hh, hu, h₁, h₂⟩ := h
    rw [boundarySide, if_neg h₁.not_ge, if_pos h₂]
    simp (disch := decide) [sideProgress, outwardSign, orderSign, direction,
      realCrossingProgress, realCrossingOrder]
    constructor <;> linarith
  · obtain ⟨hh, hu, h₂, h₃⟩ := h
    have h₁ : 2 * b < squareBoundaryArclength y b z := by linarith
    rw [boundarySide, if_neg h₁.not_ge, if_neg h₂.not_ge, if_pos h₃]
    simp (disch := decide) [sideProgress, outwardSign, orderSign, direction,
      realCrossingProgress, realCrossingOrder]
    constructor <;> linarith
  · obtain ⟨hh, hu, h₃, _⟩ := h
    have h₁ : 2 * b < squareBoundaryArclength y b z := by linarith
    have h₂ : 4 * b < squareBoundaryArclength y b z := by linarith
    rw [boundarySide, if_neg h₁.not_ge, if_neg h₂.not_ge, if_neg h₃.not_ge]
    simp (disch := decide) [sideProgress, outwardSign, orderSign, direction,
      realCrossingProgress, realCrossingOrder]
    constructor <;> linarith


/-- The lower progress value of the strip beside side `j` of the square
of radius `b`, starting at outward distance `a` from the centre. -/
private def rectangleStart (c : ℤ × ℤ) (a b : ℤ) (j : Fin 4) : ℤ :=
  crossingProgress (direction j) c + if j.val < 2 then a else -b

/-- The lower transverse value of the rectangle, with one unit of
enlargement to retain the lattice edges of the continuous paths. -/
private def rectangleLower (c : ℤ × ℤ) (b : ℤ) (j : Fin 4) : ℤ :=
  crossingOrder (direction j) c - b - 1

private theorem hasOrderedCrossingsInRectangle_of_either_endpoint_order
    {height : ℤ × ℤ → ℤ} {k : ℕ} {a b sign : ℤ} {l u : ℝ} (d : Fin 4) (hab : a ≤ b)
    {p q : Fin (2 * k) → ℝ × ℝ} (γ : ∀ i, Path (p i) (q i))
    (hp : ∀ i, realCrossingProgress d (p i) = (a : ℝ))
    (hq : ∀ i, realCrossingProgress d (q i) = (b : ℝ))
    (horder : (StrictMono (fun i => realCrossingOrder d (q i)) ∨
        StrictMono (fun i => realCrossingOrder d (p i))) ∨
      StrictAnti (fun i => realCrossingOrder d (q i)) ∨
        StrictAnti (fun i => realCrossingOrder d (p i)))
    (hside : ∀ i t, t ∈ Ioo (0 : ℝ) 1 →
      realCrossingProgress d ((γ i).extend t) ∈ Ioo (a : ℝ) (b : ℝ) ∧
        realCrossingOrder d ((γ i).extend t) ∈ Icc l u)
    (hsigned : ∀ i, range (γ i) ⊆ latticeEdgeTrace (signedContinuousAgreementEdges height
      (if i.val % 2 = 0 then sign else -sign)))
    (hdisj : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j)))) :
    ∃ sign' : ℤ, (sign' = sign ∨ sign' = -sign) ∧
      HasOrderedCrossingsInRectangle height d (a : ℝ) (l - 1) ((b : ℝ) - a)
        (u + 1 - (l - 1)) sign' (2 * k) := by
  rcases horder with hmono | hanti
  · exact ⟨sign, Or.inl rfl,
      hasOrderedCrossingsInRectangle_of_continuous d hab γ hp hq hmono hside hsigned hdisj⟩
  refine ⟨-sign, Or.inr rfl, hasOrderedCrossingsInRectangle_of_continuous d hab
    (fun i => γ (Fin.rev i)) (fun i => hp _) (fun i => hq _) ?_ (fun i => hside _) ?_
    (fun i j hij => hdisj (Fin.rev_injective.ne hij))⟩
  · rcases hanti with h | h
    · left
      exact fun _ _ hij => h (Fin.rev_lt_rev.mpr hij)
    · right
      exact fun _ _ hij => h (Fin.rev_lt_rev.mpr hij)
  · intro i
    have hpar : (Fin.rev i).val % 2 = 0 ↔ i.val % 2 ≠ 0 := by
      have hi := i.isLt
      change (2 * k - (i.val + 1)) % 2 = 0 ↔ _
      omega
    simpa only [hpar, ite_not, neg_neg] using hsigned (Fin.rev i)

private theorem hasOrderedCrossingsInRectangle_of_first_side_hits
    {height : ℤ × ℤ → ℤ} {k : ℕ} {c : ℤ × ℤ} {a b sign : ℤ}
    (hab : a < b) (hb : 0 < b) (j : Fin 4)
    {p q : Fin (2 * k) → ℝ × ℝ} (γ : ∀ i, Path (p i) (q i))
    (hp : ∀ i, squareDistance (Pick.toReal c) (p i) < a)
    (hq : ∀ i, squareDistance (Pick.toReal c) (q i) = b)
    (hside : ∀ i, boundarySide b (squareBoundaryArclength (Pick.toReal c) b (q i)) = j)
    (horder : StrictMono (fun i => squareBoundaryArclength (Pick.toReal c) b (q i)))
    (hγ : ∀ i, range (γ i) \ {q i} ⊆ {z | squareDistance (Pick.toReal c) z < b})
    (hsigned : ∀ i, range (γ i) ⊆ latticeEdgeTrace (signedContinuousAgreementEdges height
      (if i.val % 2 = 0 then sign else -sign)))
    (hdisj : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j)))) :
    ∃ sign' : ℤ, (sign' = sign ∨ sign' = -sign) ∧
      HasOrderedCrossingsInRectangle height (direction j) (rectangleStart c a b j)
        (rectangleLower c b j) ((b : ℝ) - a) (2 * ((b : ℝ) + 1)) sign' (2 * k) := by
  let y := Pick.toReal c
  let d := direction j
  let P := realCrossingProgress d
  let T := realCrossingOrder d
  let f := sideProgress j y
  have hba : (a : ℝ) < b := by exact_mod_cast hab
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hspec (i : Fin (2 * k)) := boundarySide_specs hb' (hq i)
  simp only [hside] at hspec
  have hclip (i : Fin (2 * k)) := exists_stripSubpath (γ i) (continuous_sideProgress j y)
    ((sideProgress_le_squareDistance j y (p i)).trans_lt (hp i)) hba (hspec i).1
    (by
      intro z hz h
      by_contra hne
      have hsmall := hγ i ⟨hz, hne⟩
      exact (not_lt_of_ge ((sideProgress_le_squareDistance j y z).trans' h.ge)) hsmall)
  choose v δ hv hsub hmid using hclip
  have habs (i : Fin (2 * k)) (t : ℝ) :
      T ((δ i).extend t) ∈ Icc (T y - b) (T y + b) := by
    apply realCrossingOrder_mem_Icc
    by_cases heq : (δ i).extend t = q i
    · rw [heq, hq]
    · have hrange : (δ i).extend t ∈ range (δ i) := by
        rw [← (δ i).extend_range]
        exact mem_range_self t
      exact (hγ i ⟨hsub i hrange, heq⟩).le
  have hδsigned i := (hsub i).trans (hsigned i)
  have hδdisj : Pairwise (fun i j => Disjoint (range (δ i)) (range (δ j))) :=
    fun i j hij => (hdisj hij).mono (hsub i) (hsub j)
  have hT : StrictMono (fun i => T (q i)) ∨ StrictAnti (fun i => T (q i)) := by
    by_cases h : j = 1 ∨ j = 2
    · right
      intro i₁ i₂ hi
      have h₁ := (hspec i₁).2
      have h₂ := (hspec i₂).2
      change orderSign j * (T (q i₁) - T y) = _ at h₁
      change orderSign j * (T (q i₂) - T y) = _ at h₂
      simp only [orderSign, if_pos h, neg_one_mul] at h₁ h₂
      exact (by linarith [horder hi] : T (q i₂) < T (q i₁))
    · left
      intro i₁ i₂ hi
      have h₁ := (hspec i₁).2
      have h₂ := (hspec i₂).2
      change orderSign j * (T (q i₁) - T y) = _ at h₁
      change orderSign j * (T (q i₂) - T y) = _ at h₂
      simp only [orderSign, if_neg h, one_mul] at h₁ h₂
      exact (by linarith [horder hi] : T (q i₁) < T (q i₂))
  have hP : P y = (crossingProgress d c : ℝ) := realCrossingProgress_toReal d c
  let A := rectangleStart c a b j
  let B := A + (b - a)
  have hAB : A ≤ B := by dsimp only [B]; omega
  have hwidth : (B : ℝ) - A = (b : ℝ) - a := by simp [B, Int.cast_add, Int.cast_sub]
  have hlower : T y - b - 1 = (rectangleLower c b j : ℝ) := by
    simp only [T, y, realCrossingOrder_toReal, rectangleLower, d, Int.cast_sub, Int.cast_one]
  have hlength : T y + b + 1 - (T y - b - 1) = 2 * ((b : ℝ) + 1) := by ring
  suffices h : ∃ sign' : ℤ, (sign' = sign ∨ sign' = -sign) ∧
      HasOrderedCrossingsInRectangle height d (A : ℝ) (T y - b - 1)
        ((B : ℝ) - A) (T y + b + 1 - (T y - b - 1)) sign' (2 * k) by
    rw [hwidth, hlength, hlower] at h
    exact h
  by_cases hj : j.val < 2
  · have hf (z : ℝ × ℝ) : f z = P z - P y := by
      simp only [f, sideProgress, outwardSign, if_pos hj, one_mul, P, d]
    have hA : (A : ℝ) = P y + a := by
      simp only [A, rectangleStart, d, if_pos hj, Int.cast_add, hP]
    have hB : (B : ℝ) = P y + b := by push_cast [B]; linarith
    refine hasOrderedCrossingsInRectangle_of_either_endpoint_order d hAB δ ?_ ?_ ?_ ?_
      hδsigned hδdisj
    · intro i
      linarith [hv i, hf (v i)]
    · intro i
      linarith [(hspec i).1, hf (q i)]
    · exact hT.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
    · intro i t ht
      have ht' := hmid i t ht
      change f _ ∈ Ioo (a : ℝ) (b : ℝ) at ht'
      rw [hf] at ht'
      exact ⟨⟨by linarith [ht'.1], by linarith [ht'.2]⟩, habs i t⟩
  · have hf (z : ℝ × ℝ) : f z = P y - P z := by
      simp only [f, sideProgress, outwardSign, if_neg hj, neg_one_mul, neg_sub, P, d]
    have hA : (A : ℝ) = P y - b := by
      simp only [A, rectangleStart, d, if_neg hj, Int.cast_add, Int.cast_neg, hP, sub_eq_add_neg]
    have hB : (B : ℝ) = P y - a := by push_cast [B]; linarith
    have hψ (i : Fin (2 * k)) : range (δ i).symm = range (δ i) := (δ i).symm_range
    refine hasOrderedCrossingsInRectangle_of_either_endpoint_order d hAB
      (fun i => (δ i).symm) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      linarith [(hspec i).1, hf (q i)]
    · intro i
      linarith [hv i, hf (v i)]
    · exact hT.elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h))
    · intro i t ht
      rw [Path.extend_symm_apply]
      have ht' := hmid i (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      change f _ ∈ Ioo (a : ℝ) (b : ℝ) at ht'
      rw [hf] at ht'
      exact ⟨⟨by linarith [ht'.2], by linarith [ht'.1]⟩, habs i (1 - t)⟩
    · intro i
      rw [hψ i]
      exact hδsigned i
    · intro i₁ i₂ hi
      rw [hψ i₁, hψ i₂]
      exact hδdisj hi


private theorem exists_consecutive_fiber {n m : ℕ} (tag : Fin n → Fin 4)
    (htag : Monotone tag) (hm : 0 < m) (hmn : 4 * m ≤ n) :
    ∃ (j : Fin 4) (lo : ℕ), ∃ h : lo + m ≤ n,
      ∀ i : Fin m, tag ⟨lo + i.val, by have hi := i.isLt; omega⟩ = j := by
  classical
  obtain ⟨j, hj⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := tag) (n := m)
    (by simpa using hmn)
  let S := Finset.univ.filter (fun i => tag i = j)
  have hS : 0 < S.card := hm.trans_le hj
  have hne := Finset.card_pos.mp hS
  let lo := S.min' hne
  let hi := S.max' hne
  have hlo := S.min'_mem hne
  have hhi := S.max'_mem hne
  have hlo' : tag lo = j := (Finset.mem_filter.mp hlo).2
  have hhi' : tag hi = j := (Finset.mem_filter.mp hhi).2
  have hinterval : S = Finset.Icc lo hi := by
    ext i
    rw [Finset.mem_Icc]
    exact ⟨fun hiS => ⟨S.min'_le i hiS, S.le_max' i hiS⟩, fun ⟨hl, hh⟩ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm
        ((htag hh).trans_eq hhi') (hlo'.symm.trans_le (htag hl))⟩⟩
  have hcard : m ≤ hi.val + 1 - lo.val := by
    change m ≤ S.card at hj
    rwa [hinterval, Fin.card_Icc] at hj
  have hhiN := hi.isLt
  refine ⟨j, lo.val, by omega, ?_⟩
  intro i
  have hiM := i.isLt
  let u : Fin n := ⟨lo.val + i.val, by omega⟩
  have hu : u ∈ S := by
    rw [hinterval, Finset.mem_Icc]
    change lo.val ≤ lo.val + i.val ∧ lo.val + i.val ≤ hi.val
    omega
  exact (Finset.mem_filter.mp hu).2

private theorem exists_ordered_lattice_crossings_of_armEvent
    {height : ℤ × ℤ → ℤ} {x : ℝ × ℝ} {r R : ℝ} {c : ℤ × ℤ} {a b : ℤ}
    (hr : 0 < r) (hab : a < b)
    (ha : r + dist (Pick.toReal c) x < (a : ℝ))
    (hb : (b : ℝ) + dist (Pick.toReal c) x ≤ R)
    {k n : ℕ} (hk : 0 < k) (hkn : 4 * (2 * k) ≤ 2 * n)
    (harm : continuousAgreementArmEvent height x r R n) :
    ∃ (j : Fin 4) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
      HasOrderedCrossingsInRectangle height (direction j) (rectangleStart c a b j)
        (rectangleLower c b j) ((b : ℝ) - a) (2 * ((b : ℝ) + 1)) sign (2 * k) := by
  obtain ⟨p, q, γ, first, horder, hdisj, hγ⟩ := harm
  let y := Pick.toReal c
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hb' : 0 < b := by
    exact_mod_cast (show (0 : ℝ) < b by linarith [dist_nonneg (x := y) (y := x)])
  have hp (i : Fin (2 * n)) : squareDistance y (p i) < a := by
    rw [squareDistance_eq_dist]
    have ht := dist_triangle (p i) x y
    rw [dist_comm x y, ← squareDistance_eq_dist x (p i), (hγ i).1] at ht
    exact ht.trans_lt ha
  have hq (i : Fin (2 * n)) : (b : ℝ) ≤ squareDistance y (q i) := by
    rw [squareDistance_eq_dist]
    have ht := dist_triangle (q i) y x
    rw [← squareDistance_eq_dist x (q i), (hγ i).2.1] at ht
    linarith
  have hclip (i : Fin (2 * n)) := exists_subpath_to_first_outer_hit (γ i)
    ((hp i).trans hab') (hq i)
  choose q' δ hq' hfirst hsub using hclip
  have hd : Pairwise (fun i j => Disjoint (range (δ i)) (range (δ j))) :=
    fun i j hij => (hdisj hij).mono (hsub i) (hsub j)
  have hδ (i : Fin (2 * n)) (z : ℝ × ℝ) (hz : z ∈ range (δ i)) :
      r ≤ dist z x ∧ dist z y ≤ (b : ℝ) := by
    constructor
    · rw [← squareDistance_eq_dist]
      by_cases hs : z = p i
      · rw [hs, (hγ i).1]
      · exact ((hγ i).2.2.1 ⟨hsub i hz, hs⟩).1.le
    · rw [← squareDistance_eq_dist]
      by_cases he : z = q' i
      · rw [he, hq']
      · exact (hfirst i ⟨hz, he⟩).le
  have hstart (i : Fin (2 * n)) : squareBoundaryArclength x r (p i) / r ∈ Ico 0 8 := by
    obtain ⟨hl, hu⟩ := squareBoundaryArclength_mem_Ico hr (hγ i).1
    exact ⟨div_nonneg hl hr.le, (div_lt_iff₀ hr).mpr hu⟩
  have hcyclicStart : CyclicallyOrdered
      (fun i => (↑(squareBoundaryArclength x r (p i) / r) : AddCircle (8 : ℝ))) := by
    refine ⟨_, fun _ => rfl, fun i j hij => (div_lt_div_iff_of_pos_right hr).mpr (horder hij), ?_⟩
    intro i j
    linarith [(hstart i).2, (hstart j).1]
  have hnested : dist y x < (b : ℝ) - r := by linarith
  have hcyclicEnd := (cyclicallyOrdered_iff_of_disjoint_nestedSquare_paths hr hnested δ
    (fun i => (hγ i).1) hq' hδ hd).mp hcyclicStart
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb'
  let arc (i : Fin (2 * n)) := squareBoundaryArclength y b (q' i)
  have hend (i : Fin (2 * n)) : arc i / (b : ℝ) ∈ Ico 0 8 := by
    obtain ⟨hl, hu⟩ := squareBoundaryArclength_mem_Ico hbpos (hq' i)
    exact ⟨div_nonneg hl hbpos.le, (div_lt_iff₀ hbpos).mpr hu⟩
  have hn : 0 < 2 * n := by omega
  obtain ⟨rot, hrot⟩ := CyclicallyOrdered.exists_strictMono_rotate (by norm_num) hn hend hcyclicEnd
  have hrot' : StrictMono (fun i => arc (i + rot)) :=
    fun _ _ hij => (div_lt_div_iff_of_pos_right hbpos).mp (hrot hij)
  let tag (i : Fin (2 * n)) := boundarySide (b : ℝ) (arc (i + rot))
  obtain ⟨j, lo, hlo, hside⟩ := exists_consecutive_fiber tag
    ((monotone_boundarySide _).comp hrot'.monotone) (by omega : 0 < 2 * k) hkn
  let idx := cyclicArmBlock (show k ≤ n by omega) (lo + rot.val)
  have idx_eq (i : Fin (2 * k)) :
      idx i = (⟨lo + i.val, by have hi := i.isLt; omega⟩ : Fin (2 * n)) + rot := by
    apply Fin.ext
    change ((i.val + (lo + rot.val)) % (2 * n)) = (lo + i.val + rot.val) % (2 * n)
    rw [Nat.add_left_comm i.val lo, Nat.add_assoc]
  let first' := if (lo + rot.val) % 2 = 0 then first else !first
  let sign : ℤ := if first' then 1 else -1
  have hsign : sign = 1 ∨ sign = -1 := by dsimp only [sign]; split <;> simp
  have hδsign (i : Fin (2 * k)) : range (δ (idx i)) ⊆ latticeEdgeTrace
      (signedContinuousAgreementEdges height (if i.val % 2 = 0 then sign else -sign)) := by
    have hparity : (idx i).val % 2 = (i.val + (lo + rot.val)) % 2 :=
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 n)
    have heq : ((idx i).val % 2 = 0 ↔ first = true) ↔
        (i.val % 2 = 0 ↔ first' = true) := by
      rw [hparity]
      by_cases hoff : (lo + rot.val) % 2 = 0
      · have h : (i.val + (lo + rot.val)) % 2 = i.val % 2 := by omega
        simp only [first', if_pos hoff, h]
      · have h : (i.val + (lo + rot.val)) % 2 = 0 ↔ i.val % 2 ≠ 0 := by omega
        rw [h]
        cases first <;> simp [first', hoff]
    have hp := (hγ (idx i)).2.2.2
    simp only [heq] at hp
    apply (hsub (idx i)).trans
    cases hfirst' : first' <;> by_cases hi : i.val % 2 = 0 <;>
      simpa [sign, hfirst', hi] using hp
  obtain ⟨sign', hsign', hrect⟩ := hasOrderedCrossingsInRectangle_of_first_side_hits hab hb' j
    (fun i => δ (idx i)) (fun i => hp _) (fun i => hq' _) (fun i => by
      change boundarySide (b : ℝ) (arc (idx i)) = j
      rw [idx_eq]
      exact hside i)
    (fun i₁ i₂ hi => by
      change arc (idx i₁) < arc (idx i₂)
      rw [idx_eq, idx_eq]
      apply hrot'
      change lo + i₁.val < lo + i₂.val
      exact Nat.add_lt_add_left hi _)
    (fun i => hfirst _) hδsign (fun i j hij => hd (idx.injective.ne hij))
  refine ⟨j, sign', ?_, hrect⟩
  rcases hsign with hs | hs <;> rcases hsign' with hs' | hs' <;> simp [hs', hs]


/-- The width of each comparison rectangle, measured in lattice steps. -/
noncomputable def rectangleWidth (r : ℝ) : ℕ := ⌊r / 14⌋₊

private noncomputable def innerRadius (r : ℝ) : ℤ := ⌈5 * r / 4⌉

private noncomputable def integerCentre (x : ℝ × ℝ) : ℤ × ℤ := (⌊x.1⌋, ⌊x.2⌋)

private theorem dist_integerCentre_lt_one (x : ℝ × ℝ) :
    dist (Pick.toReal (integerCentre x)) x < 1 := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
  change |(⌊x.1⌋ : ℝ) - x.1| < 1 ∧ |(⌊x.2⌋ : ℝ) - x.2| < 1
  exact ⟨abs_lt.mpr ⟨by linarith [Int.lt_floor_add_one x.1], by linarith [Int.floor_le x.1]⟩,
    abs_lt.mpr ⟨by linarith [Int.lt_floor_add_one x.2], by linarith [Int.floor_le x.2]⟩⟩

private theorem rectangle_radii_bounds {r : ℝ} (hr : 100 ≤ r) :
    let n := rectangleWidth r
    let a := innerRadius r
    let b := a + (n : ℤ)
    0 < n ∧ r + 2 < (a : ℝ) ∧ (b : ℝ) + 2 ≤ 2 * r ∧
      (b : ℝ) + 1 ≤ 24 * (n : ℝ) ∧ 24 * (n : ℝ) + 1 ≤ 2 * r := by
  let n := rectangleWidth r
  let a := innerRadius r
  have hr₀ : 0 ≤ r / 14 := by linarith
  have hn₁ : (n : ℝ) ≤ r / 14 := Nat.floor_le hr₀
  have hn₂ : r / 14 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha₁ : 5 * r / 4 ≤ (a : ℝ) := Int.le_ceil _
  have ha₂ : (a : ℝ) < 5 * r / 4 + 1 := Int.ceil_lt_add_one _
  change 0 < n ∧ r + 2 < (a : ℝ) ∧ _ ∧ _ ∧ _
  push_cast
  exact ⟨by exact_mod_cast (show (0 : ℝ) < n by linarith), by linarith,
    by linarith, by linarith, by linarith⟩

theorem rectangleWidth_pos {r : ℝ} (hr : 100 ≤ r) : 0 < rectangleWidth r :=
  (rectangle_radii_bounds hr).1

private def comparisonLower (c : ℤ × ℤ) (n : ℕ) (j : Fin 4) : ℤ :=
  crossingOrder (direction j) c - 24 * (n : ℤ)

/-- The aspect-48 rectangles enclosing the four strips. Their transverse
midpoints lie on the axes through the rounded centre of the annulus. -/
noncomputable def rectangleCentre (x : ℝ × ℝ) (r : ℝ) (j : Fin 4) : ℤ × ℤ :=
  let c := integerCentre x
  let a := innerRadius r
  let n := rectangleWidth r
  rectangleComparisonCenter (direction j) (rectangleStart c a (a + n) j)
    (comparisonLower c n j) n

/-- If a doubled annulus has at least `8 * (k + 1)` in the signed count,
at least one of its four fixed rectangles has `2 * k` ordered crossings
starting with the positive sign. One additional pair allows for either
initial sign on the selected side. -/
theorem exists_rectangularCrossings_of_continuousSignedK
    (height : ℤ × ℤ → ℤ) (x : ℝ × ℝ) {r : ℝ} (hr : 100 ≤ r)
    (hshift : r + 1 ≤ 2 * r - 1) (s t : ℤ) (k : ℕ)
    (hK : 8 * (k + 1) ≤ continuousSignedK height x r (2 * r) hshift s t) :
    ∃ j : Fin 4,
      HasOrderedCrossings height (rectangleCentre x r j) (rectangleWidth r) (direction j)
        1 (2 * k) := by
  let c := integerCentre x
  let a := innerRadius r
  let n := rectangleWidth r
  let b := a + (n : ℤ)
  obtain ⟨hn, ha, hb, hlength, _⟩ := rectangle_radii_bounds hr
  have hab : a < b := by
    have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
    dsimp only [b]
    omega
  have hdist : dist (Pick.toReal c) x < 1 := dist_integerCentre_lt_one x
  have hleft : r + 1 + dist (Pick.toReal c) x < (a : ℝ) := by linarith
  have hright : (b : ℝ) + dist (Pick.toReal c) x ≤ 2 * r - 1 := by linarith
  have hthreshold : 2 ≤ 8 * (k + 1) := by omega
  have hpairs := (two_le_threshold_continuousSignedK_iff height x hshift s t hthreshold).mp hK
  have harm := (continuousAgreementArmEvent_iff_le height x hshift (4 * (k + 1))).mpr
    (by omega)
  obtain ⟨j, sign, hsign, hrect⟩ := exists_ordered_lattice_crossings_of_armEvent
    (show 0 < r + 1 by linarith) hab hleft hright (show 0 < k + 1 by omega)
    (show 4 * (2 * (k + 1)) ≤ 2 * (4 * (k + 1)) by omega) harm
  let d := direction j
  let l := comparisonLower c n j
  have hw : (b : ℝ) - a = n := by simp [b, Int.cast_add]
  have hl : (l : ℝ) ≤ (rectangleLower c b j : ℝ) := by
    simp only [l, comparisonLower, rectangleLower, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
    linarith
  have hu : (rectangleLower c b j : ℝ) + 2 * ((b : ℝ) + 1) ≤ (l : ℝ) + 48 * (n : ℝ) := by
    simp only [l, comparisonLower, rectangleLower, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
    linarith
  rw [hw] at hrect
  have hpad : HasOrderedCrossingsInRectangle height d (rectangleStart c a b j)
      l n (48 * (n : ℝ)) sign (2 * (k + 1)) := by
    obtain ⟨z, hz, hpath⟩ := hrect
    refine ⟨z, hz, fun i => ?_⟩
    obtain ⟨π, v, hstart, hend, hp, hq, hmem, hs⟩ := hpath i
    exact ⟨π, v, hstart, hend, hp, hq,
      fun w hw => ⟨(hmem w hw).1, ⟨hl.trans (hmem w hw).2.1, (hmem w hw).2.2.trans hu⟩⟩, hs⟩
  have hcompare := hasOrderedCrossings_of_realRectangle (show (0 : ℝ) ≤ n by positivity)
    le_rfl hpad
  rw [Nat.floor_natCast] at hcompare
  refine ⟨j, ?_⟩
  rcases hsign with hpos | hneg
  · rw [hpos] at hcompare
    exact hcompare.prefix (by omega)
  · rw [hneg] at hcompare
    have hnext : HasOrderedCrossings height _ n d (-1) (2 * k + 1) :=
      hcompare.prefix (by omega)
    have h := hnext.dropFirst
    rw [neg_neg] at h
    exact h


private theorem rectangleCentre_axes (x : ℝ × ℝ) (r : ℝ) (j : Fin 4) :
    let c := integerCentre x
    let a := innerRadius r
    let n := rectangleWidth r
    let d := direction j
    crossingProgress d (rectangleCentre x r j) =
      rectangleStart c a (a + n) j - crossingStart n d ∧
    crossingOrder d (rectangleCentre x r j) = crossingOrder d c := by
  simp only [rectangleCentre, rectangleComparisonCenter, Int.floor_intCast,
    Int.ceil_intCast, Nat.floor_natCast]
  by_cases h : direction j = 0 ∨ direction j = 2 <;>
    simp [crossingProgress, crossingOrder, comparisonLower, h]

private theorem real_crossing_progress_and_order
    {X : ℤ × ℤ} {n : ℕ} (d : Fin 4) {z : ℝ × ℝ} (hz : z ∈ crossingRectangle X n d) :
    ((crossingStart n d : ℤ) : ℝ) ≤ realCrossingProgress d z - (crossingProgress d X : ℝ) ∧
      realCrossingProgress d z - (crossingProgress d X : ℝ) ≤ (crossingStart n d : ℝ) + n ∧
      |realCrossingOrder d z - (crossingOrder d X : ℝ)| ≤ 24 * (n : ℝ) := by
  fin_cases d <;>
    simp (disch := decide) [crossingRectangle, crossingRectangleE, mem_translatedRectangle] at hz <;>
    simp (disch := decide) only [crossingStart, realCrossingProgress, realCrossingOrder,
      crossingProgress, crossingOrder, Int.cast_neg, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, abs_le, if_pos, if_neg] <;>
    refine ⟨by linarith [hz.1.1, hz.2.2], by linarith [hz.1.2, hz.2.1],
      by linarith [hz.1.1, hz.2.2], by linarith [hz.1.2, hz.2.1]⟩

private theorem dist_le_of_mem_real_crossingRectangle (x : ℝ × ℝ) {r : ℝ} (hr : 100 ≤ r)
    (j : Fin 4) {z : ℝ × ℝ}
    (hz : z ∈ crossingRectangle (rectangleCentre x r j) (rectangleWidth r) (direction j)) :
    dist z x ≤ 24 * (rectangleWidth r : ℝ) + 1 := by
  let c := integerCentre x
  let a := innerRadius r
  let n := rectangleWidth r
  let b := a + (n : ℤ)
  let d := direction j
  let X := rectangleCentre x r j
  obtain ⟨_, ha, _, hb, _⟩ := rectangle_radii_bounds hr
  have ha₀ : 0 ≤ (a : ℝ) := by linarith
  have hb' : (b : ℝ) = (a : ℝ) + (n : ℝ) := by simp [b]
  obtain ⟨hx₁, hx₂⟩ := rectangleCentre_axes x r j
  have hx₁' : (crossingProgress d X : ℝ) = (rectangleStart c a b j : ℝ) -
      (crossingStart n d : ℝ) := by exact_mod_cast hx₁
  have hx₂' : (crossingOrder d X : ℝ) = (crossingOrder d c : ℝ) := by exact_mod_cast hx₂
  obtain ⟨hp₁, hp₂, ht⟩ := real_crossing_progress_and_order d hz
  rw [hx₁'] at hp₁ hp₂
  rw [hx₂'] at ht
  have hp : |realCrossingProgress d z - (crossingProgress d c : ℝ)| ≤ 24 * (n : ℝ) := by
    change |realCrossingProgress (direction j) z -
      (crossingProgress (direction j) c : ℝ)| ≤ _
    rw [abs_le]
    by_cases hj : j.val < 2
    · simp only [d, rectangleStart, if_pos hj, Int.cast_add] at hp₁ hp₂
      exact ⟨by linarith, by linarith⟩
    · simp only [d, rectangleStart, if_neg hj, Int.cast_add, Int.cast_neg] at hp₁ hp₂
      exact ⟨by linarith, by linarith⟩
  have hdist : dist z (Pick.toReal c) ≤ 24 * (n : ℝ) := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
    change |z.1 - (c.1 : ℝ)| ≤ _ ∧ |z.2 - (c.2 : ℝ)| ≤ _
    by_cases hd : d = 0 ∨ d = 2
    · exact ⟨by simpa only [realCrossingProgress, crossingProgress, if_pos hd] using hp,
        by simpa only [realCrossingOrder, crossingOrder, if_pos hd, Int.cast_neg, neg_sub_neg,
          abs_sub_comm (c.2 : ℝ) z.2] using ht⟩
    · exact ⟨by simpa only [realCrossingOrder, crossingOrder, if_neg hd] using ht,
        by simpa only [realCrossingProgress, crossingProgress, if_neg hd, Int.cast_neg,
          neg_sub_neg, abs_sub_comm (c.2 : ℝ) z.2] using hp⟩
  exact (dist_triangle _ (Pick.toReal c) _).trans
    (add_le_add hdist (dist_integerCentre_lt_one x).le)

/-- The comparison rectangles and the closed neighbourhood of radius
one rectangle width lie inside the outer square. -/
theorem dist_le_of_within_crossingRectangle_margin (x : ℝ × ℝ) {r : ℝ} (hr : 100 ≤ r)
    (j : Fin 4) {z p : ℝ × ℝ}
    (hp : p ∈ crossingRectangle (rectangleCentre x r j) (rectangleWidth r) (direction j))
    (hz : dist z p ≤ (rectangleWidth r : ℝ)) :
    dist z x ≤ 2 * r := by
  have hw : (rectangleWidth r : ℝ) ≤ r / 14 := Nat.floor_le (by linarith)
  linarith [dist_triangle z p x, dist_le_of_mem_real_crossingRectangle x hr j hp]

/-- The full comparison rectangle lies inside the outer square. -/
theorem dist_le_of_mem_crossingRectangle (x : ℝ × ℝ) {r : ℝ} (hr : 100 ≤ r)
    (j : Fin 4) {z : ℤ × ℤ}
    (hz : Components.integerToPlane z ∈
      crossingRectangle (rectangleCentre x r j) (rectangleWidth r) (direction j)) :
    dist (Pick.toReal z) x ≤ 2 * r := by
  apply dist_le_of_within_crossingRectangle_margin x hr j hz
  change dist (Pick.toReal z) (Pick.toReal z) ≤ _
  rw [dist_self]
  positivity

end SquareIce.DoublingAnnulus
