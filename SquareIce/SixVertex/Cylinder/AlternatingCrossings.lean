import SquareIce.SixVertex.Cylinder.IntermediateLevels
import SquareIce.SixVertex.Cylinder.ClusterCrossings
import Mathlib.Order.Fin.Tuple

/-!
# Alternating level crossings with prescribed bottom starts

We locate a crossing at the next level in each of the two bottom intervals
adjacent to the final crossing. Reflecting outside the closed sublevel
components of prescribed bottom faces preserves the earlier crossings.
We record the set of bottom faces used for each reflection. Its number of
possible values depends only on the width, so it contributes a factor
independent of the height in the counting estimate.

We follow the crossing family of Duminil-Copin, Karrila, Manolescu and
Oulamara, DOI 10.4171/JEMS/1436, Proposition 4.1. In the last step we fix
all bottom starts and put their levels in cyclic order starting with zero.
-/

set_option autoImplicit false
set_option warningAsError true

open Finset
open SquareIce.Environment.Torus.SixVertexBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace

open CylinderHalfEdge
open scoped Classical

noncomputable section
variable {N m k : ℕ}

private def bottomFaces (R : Finset (Fin (N + 1))) : Finset (Fin (N + 1) × Fin (m + 2)) :=
  R.image fun i => (i, 0)

private def bottomClusterReflection (q : ℤ) (R : Finset (Fin (N + 1)))
    (f : Fin (N + 1) → Fin (m + 2) → ℤ) : Fin (N + 1) → Fin (m + 2) → ℤ :=
  cylinderClusterReflection f (q - 1) (bottomFaces R) f

private def bottomSeeds (q : ℤ) (f : Fin (N + 1) → Fin (m + 2) → ℤ) : Finset (Fin (N + 1)) :=
  univ.filter fun i => f i 0 ≤ q - 1

private theorem bottomClusterReflection_data (hhalf : 2 * k = N + 1)
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (q : ℤ) (hq : 0 ≤ q) :
    let R := bottomSeeds q f
    let g := bottomClusterReflection q R f
    g ∈ cylinderHeightFinset N (m + 1) k 0 ∧
      bottomClusterReflection q R g = f ∧
      (∀ r H, H < q - 1 → HasRootedVerticalLevelCrossing f r H →
        HasRootedVerticalLevelCrossing g r H) ∧
      (∀ r H, q ≤ H → HasRootedVerticalLevelCrossing f r H →
        HasRootedVerticalLevelCrossing g r (2 * q - H)) := by
  let R := bottomSeeds q f
  let S := bottomFaces (m := m) R
  let g := bottomClusterReflection q R f
  obtain ⟨hf0, hunit⟩ := (mem_cylinderHeightFinset_iff hhalf 0).mp hf
  have hS : ∀ u ∈ S, f u.1 u.2 ≤ q - 1 := by
    intro u hu
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp hr).2
  have hroot : (0, 0) ∈ cylinderClosedLowerCluster f (q - 1) S ∨ q - 1 + 1 = 0 := by
    by_cases hq0 : q = 0
    · exact Or.inr (by omega)
    · have hlow : f 0 0 ≤ q - 1 := by omega
      have hseed : (0, 0) ∈ S := Finset.mem_image.mpr
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow⟩, rfl⟩
      exact Or.inl (cylinderLowerCluster_subset_closed f (q - 1) S
        (cylinderLowerCluster_root hseed hlow))
  have href : g ∈ cylinderClusterRevelation N (m + 1) k f (q - 1) S :=
    cylinderClusterReflection_mem_of_root_or_zero hhalf hf (q - 1) S hS hroot
      (Finset.mem_filter.mpr ⟨hf, rfl, fun _ _ => rfl⟩)
  have ⟨hg, heq, _⟩ := Finset.mem_filter.mp href
  have hclosed : cylinderClosedLowerCluster g (q - 1) S =
      cylinderClosedLowerCluster f (q - 1) S := by
    unfold cylinderClosedLowerCluster
    rw [heq]
  refine ⟨hg, ?_, ?_, ?_⟩
  · change cylinderClusterReflection g (q - 1) S g = f
    have hsame : cylinderClusterReflection g (q - 1) S g =
        cylinderClusterReflection f (q - 1) S g := by
      funext i j
      simp only [cylinderClusterReflection, hclosed]
    rw [hsame]
    exact cylinderClusterReflection_involutive f (q - 1) S f
  · intro r H hH hr
    have hlow : f r 0 ≤ q - 1 := by rw [hr.height_bottom]; omega
    have hseed : (r, 0) ∈ S := Finset.mem_image.mpr
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow⟩, rfl⟩
    exact rootedVerticalLevelCrossing_of_cluster_revelation hunit (by omega) S r hseed href hr
  · intro r H hH hr
    obtain ⟨n, v, hstart, hexit, hlevel, hwalk⟩ := hr
    refine ⟨n, v, hstart, hexit, ?_, hwalk⟩
    intro i
    change cylinderClusterReflection f (q - 1) S f (v i).1 (v i).2 = 2 * q - H
    by_cases hv : v i ∈ cylinderClosedLowerCluster f (q - 1) S
    · have hbound := cylinderClosedLowerCluster_height_le hunit (q - 1) S hv
      rw [hlevel i] at hbound
      simp only [cylinderClusterReflection, if_pos hv, hlevel i]
      omega
    · simp only [cylinderClusterReflection, if_neg hv, hlevel i]
      omega

private theorem neg_mem_cylinderHeightFinset (hhalf : 2 * k = N + 1)
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} (hf : f ∈ cylinderHeightFinset N (m + 1) k 0) :
    (fun i j => -f i j) ∈ cylinderHeightFinset N (m + 1) k 0 := by
  obtain ⟨hzero, hstep⟩ := (mem_cylinderHeightFinset_iff hhalf 0).mp hf
  refine (mem_cylinderHeightFinset_iff hhalf 0).mpr ⟨by simp only [hzero, neg_zero], ?_, ?_⟩
  · intro i j
    change |-f (nxt i) j - -f i j| = 1
    rw [show -f (nxt i) j - -f i j = -(f (nxt i) j - f i j) by ring, abs_neg]
    exact hstep.1 i j
  · intro i j
    change |-f i j.succ - -f i j.castSucc| = 1
    rw [show -f i j.succ - -f i j.castSucc = -(f i j.succ - f i j.castSucc) by ring, abs_neg]
    exact hstep.2 i j

private theorem HasRootedVerticalLevelCrossing.neg
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} {r : Fin (N + 1)} {H : ℤ}
    (h : HasRootedVerticalLevelCrossing f r H) :
    HasRootedVerticalLevelCrossing (fun i j => -f i j) r (-H) := by
  obtain ⟨n, v, hstart, hexit, hlevel, hwalk⟩ := h
  exact ⟨n, v, hstart, hexit, fun i => congrArg Neg.neg (hlevel i), hwalk⟩

private theorem strictMono_snoc {l : ℕ} {s : Fin l → ℤ} {y : ℤ}
    (hs : StrictMono s) (hy : ∀ i, s i < y) : StrictMono (Fin.snoc s y) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last => exact ((not_lt_of_ge (Fin.le_last j)) hij).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hy i
    | cast j => simpa only [Fin.snoc_castSucc] using hs (Fin.castSucc_lt_castSucc_iff.mp hij)

private def alternatingLevel (K : ℤ) (j i : ℕ) : ℤ :=
  if (j + i) % 2 = 0 then 0 else K

private def alternatingExtraHeight (K : ℤ) (n j : ℕ) : ℤ :=
  if j % 2 = 0 then ((n : ℤ) - j) * K else -(((n : ℤ) - j - 1) * K)

/-- The ordered bottom starts of the (2j+1) alternating crossings and the
additional crossing in the remaining bottom interval. -/
def HasCylinderAlternatingPrefix (f : Fin (N + 1) → Fin (m + 2) → ℤ) (K : ℤ)
    (n j : ℕ) : Prop :=
  ∃ (s : Fin (2 * j + 1) → ℤ) (e : ℤ), StrictMono s ∧ s (Fin.last (2 * j)) < e ∧
    e < s 0 + (N + 1 : ℕ) ∧
    (∀ i, HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) (s i))
      (alternatingLevel K j i.val)) ∧
    HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) e) (alternatingExtraHeight K n j)

private theorem alternatingLevel_last (K : ℤ) (j : ℕ) :
    alternatingLevel K j (2 * j) = alternatingLevel K j 0 := by
  unfold alternatingLevel
  simp only [add_zero]
  rw [show (j + 2 * j) % 2 = j % 2 by omega]

private theorem alternatingPrefix_extend {g : Fin (N + 1) → Fin (m + 2) → ℤ}
    {K : ℤ} {n j : ℕ} {s : Fin (2 * j + 1) → ℤ} {e x y : ℤ}
    (hs : StrictMono s) (hx : x < s 0) (hy : s (Fin.last (2 * j)) < y) (hye : y < e)
    (hex : e < x + (N + 1 : ℕ))
    (hcross : ∀ i, HasRootedVerticalLevelCrossing g (cylinderColumn (N + 1) (s i))
      (alternatingLevel K j i.val))
    (hl : HasRootedVerticalLevelCrossing g (cylinderColumn (N + 1) x) (alternatingLevel K (j + 1) 0))
    (hr : HasRootedVerticalLevelCrossing g (cylinderColumn (N + 1) y) (alternatingLevel K (j + 1) 0))
    (he : HasRootedVerticalLevelCrossing g (cylinderColumn (N + 1) e)
      (alternatingExtraHeight K n (j + 1))) :
    HasCylinderAlternatingPrefix g K n (j + 1) := by
  let u : Fin (2 * (j + 1) + 1) → ℤ := Fin.cons x (Fin.snoc s y)
  have huy : ∀ i, s i < y := fun i => (hs.monotone (Fin.le_last i)).trans_lt hy
  have hu : StrictMono u := by
    apply Fin.strictMono_cons.mpr
    refine ⟨?_, strictMono_snoc hs huy⟩
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hx.trans (huy 0)
    | cast i =>
      simpa only [Fin.snoc_castSucc] using hx.trans_le (hs.monotone (Fin.zero_le i))
  have hlast : u (Fin.last (2 * (j + 1))) = y := by
    rw [show Fin.last (2 * (j + 1)) = (Fin.last (2 * j + 1)).succ by rfl]
    exact @Fin.snoc_last (2 * j + 1) (fun _ => ℤ) y s
  refine ⟨u, e, hu, by rwa [hlast], ?_, ?_, he⟩
  · simpa only [u, Fin.cons_zero] using hex
  · intro i
    induction i using Fin.cases with
    | zero => simpa only [u, Fin.cons_zero, Fin.val_zero] using hl
    | succ i =>
      simp only [u, Fin.cons_succ]
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.val_succ, Fin.val_last]
        change HasRootedVerticalLevelCrossing g (cylinderColumn (N + 1) y)
          (alternatingLevel K (j + 1) (2 * (j + 1)))
        rw [alternatingLevel_last]
        exact hr
      | cast i =>
        simp only [Fin.snoc_castSucc, Fin.val_succ, Fin.val_castSucc]
        rw [show alternatingLevel K (j + 1) (i.val + 1) = alternatingLevel K j i.val by
          unfold alternatingLevel
          rw [show (j + 1 + (i.val + 1)) % 2 = (j + i.val) % 2 by omega]]
        exact hcross i

private theorem exists_outerLevelCrossings (hhalf : 2 * k = N + 1)
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    {a b e A H q : ℤ} (hbe : b < e) (hea : e < a + (N + 1 : ℕ))
    (hA : A < q - 1) (hH : q < H)
    (ha : HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) a) A)
    (hb : HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) b) A)
    (he : HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) e) H) :
    ∃ x y : ℤ, x < a ∧ b < y ∧ y < e ∧ e < x + (N + 1 : ℕ) ∧
      HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) x) q ∧
      HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) y) q := by
  obtain ⟨y, hby, hye, hy⟩ := exists_intermediate_rootedVerticalLevelCrossing_of_mem
    hhalf hf (q - 1) hbe (Or.inl ⟨hA, by omega⟩) hb he
  have ha' : HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) (a + (N + 1 : ℕ))) A := by
    rwa [cylinderColumn_period]
  obtain ⟨z, hez, hza, hz⟩ := exists_intermediate_rootedVerticalLevelCrossing_of_mem
    hhalf hf (q - 1) hea (Or.inr ⟨hA, by omega⟩) he ha'
  let x := z - (N + 1 : ℕ)
  have hperiod : cylinderColumn (N + 1) x = cylinderColumn (N + 1) z := by
    rw [← cylinderColumn_period (N := N + 1) x,
      show x + (N + 1 : ℕ) = z by dsimp [x]; ring]
  rw [← hperiod, show q - 1 + 1 = q by omega] at hz
  rw [show q - 1 + 1 = q by omega] at hy
  exact ⟨x, y, by dsimp [x]; omega, hby, hye, by dsimp [x]; omega, hz, hy⟩

private def prefixReflection (K : ℤ) (j : ℕ) (R : Finset (Fin (N + 1)))
    (f : Fin (N + 1) → Fin (m + 2) → ℤ) : Fin (N + 1) → Fin (m + 2) → ℤ :=
  if j % 2 = 0 then bottomClusterReflection K R f
  else fun i l => -bottomClusterReflection 0 R (fun i l => -f i l) i l

private theorem exists_reflection_of_alternatingPrefix (hhalf : 2 * k = N + 1)
    (K : ℤ) (hK : 2 ≤ K) (n j : ℕ) (hjn : j + 1 < n)
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (hA : HasCylinderAlternatingPrefix f K n j) :
    ∃ R : Finset (Fin (N + 1)),
      let g := prefixReflection K j R f
      g ∈ cylinderHeightFinset N (m + 1) k 0 ∧
        prefixReflection K j R g = f ∧ HasCylinderAlternatingPrefix g K n (j + 1) := by
  obtain ⟨s, e, hs, hse, hes, hcross, he⟩ := hA
  by_cases hj : j % 2 = 0
  · let R := bottomSeeds K f
    let g := bottomClusterReflection K R f
    have hE : alternatingExtraHeight K n j = ((n : ℤ) - j) * K := by
      simp only [alternatingExtraHeight, if_pos hj]
    have hE' : alternatingExtraHeight K n (j + 1) = 2 * K - ((n : ℤ) - j) * K := by
      simp only [alternatingExtraHeight, if_neg (show (j + 1) % 2 ≠ 0 by omega)]
      push_cast
      ring
    have hL : alternatingLevel K j 0 = 0 := by simp [alternatingLevel, hj]
    have hL' : alternatingLevel K (j + 1) 0 = K := by
      simp [alternatingLevel, show (j + 1) % 2 ≠ 0 by omega]
    have hlarge : K < ((n : ℤ) - j) * K := by
      have h := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ (n : ℤ) - j by omega)
        (show 0 ≤ K by omega)
      omega
    obtain ⟨x, y, hxs, hsy, hye, hex, hleft, hright⟩ := exists_outerLevelCrossings
      hhalf hf hse hes (show (0 : ℤ) < K - 1 by omega) hlarge
      (hL ▸ hcross 0) (by simpa only [Fin.val_last, alternatingLevel_last, hL] using hcross (Fin.last (2 * j)))
      (hE ▸ he)
    obtain ⟨hg, hginv, hlow, hhigh⟩ := bottomClusterReflection_data hhalf hf K (by omega)
    refine ⟨R, ?_⟩
    simp only [prefixReflection, if_pos hj]
    refine ⟨hg, hginv, alternatingPrefix_extend hs hxs hsy hye hex ?_ ?_ ?_ ?_⟩
    · intro i
      have hi := hcross i
      by_cases h : (j + i.val) % 2 = 0
      · simp only [alternatingLevel, if_pos h] at hi ⊢
        exact hlow _ 0 (by omega) hi
      · simp only [alternatingLevel, if_neg h] at hi ⊢
        simpa only [two_mul, add_sub_cancel_right] using hhigh _ K le_rfl hi
    · rw [hL']
      simpa only [two_mul, add_sub_cancel_right] using hhigh _ K le_rfl hleft
    · rw [hL']
      simpa only [two_mul, add_sub_cancel_right] using hhigh _ K le_rfl hright
    · rw [hE']
      exact hhigh _ _ hlarge.le (hE ▸ he)
  · let u (i : Fin (N + 1)) (l : Fin (m + 2)) := -f i l
    let R := bottomSeeds 0 u
    let v := bottomClusterReflection 0 R u
    let g (i : Fin (N + 1)) (l : Fin (m + 2)) := -v i l
    have hu : u ∈ cylinderHeightFinset N (m + 1) k 0 := neg_mem_cylinderHeightFinset hhalf hf
    have hE : alternatingExtraHeight K n j = -(((n : ℤ) - j - 1) * K) := by
      simp only [alternatingExtraHeight, if_neg hj]
    have hE' : alternatingExtraHeight K n (j + 1) = ((n : ℤ) - j - 1) * K := by
      simp only [alternatingExtraHeight, if_pos (show (j + 1) % 2 = 0 by omega),
        Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    have hL : alternatingLevel K j 0 = K := by simp [alternatingLevel, hj]
    have hL' : alternatingLevel K (j + 1) 0 = 0 := by
      simp [alternatingLevel, show (j + 1) % 2 = 0 by omega]
    have hlarge : 0 < ((n : ℤ) - j - 1) * K :=
      mul_pos (by omega) (by omega)
    have hleft : HasRootedVerticalLevelCrossing u (cylinderColumn (N + 1) (s 0)) (-K) :=
      (hL ▸ hcross 0).neg
    have hright : HasRootedVerticalLevelCrossing u (cylinderColumn (N + 1) (s (Fin.last (2 * j)))) (-K) := by
      simpa only [Fin.val_last, alternatingLevel_last, hL] using (hcross (Fin.last (2 * j))).neg
    have he' : HasRootedVerticalLevelCrossing u (cylinderColumn (N + 1) e) (((n : ℤ) - j - 1) * K) := by
      simpa only [hE, neg_neg] using he.neg
    obtain ⟨x, y, hxs, hsy, hye, hex, hleft', hright'⟩ := exists_outerLevelCrossings
      hhalf hu hse hes (show -K < 0 - 1 by omega) hlarge hleft hright he'
    obtain ⟨hv, hvinv, hlow, hhigh⟩ := bottomClusterReflection_data hhalf hu 0 le_rfl
    have hg : g ∈ cylinderHeightFinset N (m + 1) k 0 := neg_mem_cylinderHeightFinset hhalf hv
    have hgv : (fun i l => -g i l) = v := by funext i l; exact neg_neg _
    have hginv : prefixReflection K j R g = f := by
      simp only [prefixReflection, if_neg hj, hgv]
      change (fun i l => -bottomClusterReflection 0 R v i l) = f
      rw [hvinv]
      funext i l
      exact neg_neg _
    refine ⟨R, ?_⟩
    have hgf : prefixReflection K j R f = g := if_neg hj
    rw [hgf]
    refine ⟨hg, hginv, alternatingPrefix_extend hs hxs hsy hye hex ?_ ?_ ?_ ?_⟩
    · intro i
      have hi := hcross i
      by_cases h : (j + i.val) % 2 = 0
      · simp only [alternatingLevel, if_pos h] at hi ⊢
        have hi' : HasRootedVerticalLevelCrossing u (cylinderColumn (N + 1) (s i)) 0 := by
          simpa only [neg_zero] using hi.neg
        simpa only [mul_zero, zero_mul, sub_zero, neg_zero] using (hhigh _ 0 le_rfl hi').neg
      · simp only [alternatingLevel, if_neg h] at hi ⊢
        simpa only [neg_neg] using (hlow _ (-K) (by omega) hi.neg).neg
    · rw [hL']
      simpa only [mul_zero, sub_zero, neg_zero] using (hhigh _ 0 le_rfl hleft').neg
    · rw [hL']
      simpa only [mul_zero, sub_zero, neg_zero] using (hhigh _ 0 le_rfl hright').neg
    · rw [hE']
      simpa only [mul_zero, zero_sub, neg_neg] using (hhigh _ _ hlarge.le he').neg

/-- One alternating-crossing step at fixed cylinder width. The recorded
subset of bottom starting faces has at most two to the width possible values. -/
theorem card_cylinderAlternatingPrefix_le_succ (hhalf : 2 * k = N + 1)
    (K : ℤ) (hK : 2 ≤ K) (n j : ℕ) (hjn : j + 1 < n) :
    Nat.card {f : cylinderHeightFinset N (m + 1) k 0 // HasCylinderAlternatingPrefix f.1 K n j} ≤
      2 ^ (N + 1) * Nat.card
        {f : cylinderHeightFinset N (m + 1) k 0 // HasCylinderAlternatingPrefix f.1 K n (j + 1)} := by
  let A := {f : cylinderHeightFinset N (m + 1) k 0 // HasCylinderAlternatingPrefix f.1 K n j}
  let B := {f : cylinderHeightFinset N (m + 1) k 0 // HasCylinderAlternatingPrefix f.1 K n (j + 1)}
  choose R hR using fun f : A => exists_reflection_of_alternatingPrefix hhalf K hK n j hjn f.1.2 f.2
  let T (f : A) : Finset (Fin (N + 1)) × B :=
    (R f, ⟨⟨prefixReflection K j (R f) f.1.1, (hR f).1⟩, (hR f).2.2⟩)
  have hinj : Function.Injective T := by
    intro f g he
    have hseed := congrArg Prod.fst he
    have hval := congrArg (fun p : Finset (Fin (N + 1)) × B => p.2.1.1) he
    change R f = R g at hseed
    change prefixReflection K j (R f) f.1.1 = prefixReflection K j (R g) g.1.1 at hval
    rw [← hseed] at hval
    have hback := congrArg (prefixReflection K j (R f)) hval
    have hgback := (hR g).2.1
    rw [← hseed] at hgback
    exact Subtype.ext (Subtype.ext ((hR f).2.1.symm.trans (hback.trans hgback)))
  have h := Nat.card_le_card_of_injective T hinj
  rw [Nat.card_prod] at h
  have hcard : Nat.card (Finset (Fin (N + 1))) = 2 ^ (N + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
  rw [hcard] at h
  exact h


/-- The alternating crossings starting at the prescribed bottom faces in
their cyclic order, with alternating heights zero and `K`. -/
def HasCylinderAlternatingCrossingsAt (f : Fin (N + 1) → Fin (m + 2) → ℤ)
    (K : ℤ) (n : ℕ) (S : Fin (2 * n) → Fin (N + 1)) : Prop :=
  ∃ s : Fin (2 * n) → ℤ, StrictMono s ∧ (∀ i j, s i < s j + (N + 1 : ℕ)) ∧
    (∀ i, S i = cylinderColumn (N + 1) (s i)) ∧
    ∀ i, HasRootedVerticalLevelCrossing f (S i) (if i.val % 2 = 0 then 0 else K)

theorem exists_alternatingCrossingsAt_of_finalPrefix
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} {K : ℤ} {r : ℕ}
    (h : HasCylinderAlternatingPrefix f K (r + 1) r) :
    ∃ S : Fin (2 * (r + 1)) → Fin (N + 1), HasCylinderAlternatingCrossingsAt f K (r + 1) S := by
  obtain ⟨s, e, hs, hse, hes, hcross, he⟩ := h
  let u : Fin (2 * (r + 1)) → ℤ := Fin.snoc s e
  have hu : StrictMono u := strictMono_snoc hs fun i => (hs.monotone (Fin.le_last i)).trans_lt hse
  have hul : u (Fin.last (2 * r + 1)) = e := @Fin.snoc_last (2 * r + 1) (fun _ => ℤ) e s
  have hu0 : u 0 = s 0 := @Fin.snoc_apply_zero (2 * r + 1) (fun _ => ℤ) e s _
  have hwidth (i j : Fin (2 * (r + 1))) : u i < u j + (N + 1 : ℕ) := by
    have hi := hu.monotone (Fin.le_last i)
    have hj := hu.monotone (Fin.zero_le j)
    change u i ≤ u (Fin.last (2 * r + 1)) at hi
    rw [hul] at hi
    rw [hu0] at hj
    omega
  have hc (i : Fin (2 * (r + 1))) :
      HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) (u i))
        (alternatingLevel K r i.val) := by
    induction i using Fin.lastCases with
    | cast i => simpa only [u, Fin.snoc_castSucc, Fin.val_castSucc] using hcross i
    | last =>
      change HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) (u (Fin.last (2 * r + 1))))
        (alternatingLevel K r (2 * r + 1))
      rw [hul]
      have hval : alternatingExtraHeight K (r + 1) r = alternatingLevel K r (2 * r + 1) := by
        have hcast : ((r + 1 : ℕ) : ℤ) - (r : ℤ) = 1 := by omega
        have hmod : (r + (2 * r + 1)) % 2 = 0 ↔ r % 2 ≠ 0 := by omega
        unfold alternatingExtraHeight alternatingLevel
        rw [hcast]
        by_cases hr : r % 2 = 0
        · simp [hr, show (r + (2 * r + 1)) % 2 ≠ 0 by omega]
        · simp [hr, hmod.mpr hr]
      exact hval ▸ he
  by_cases hr : r % 2 = 0
  · refine ⟨fun i => cylinderColumn (N + 1) (u i), u, hu, hwidth, fun _ => rfl, ?_⟩
    intro i
    simpa only [alternatingLevel, show (r + i.val) % 2 = i.val % 2 by omega] using hc i
  · let v : Fin (2 * (r + 1)) → ℤ :=
      Fin.snoc (fun i : Fin (2 * r + 1) => u i.succ) (u 0 + (N + 1 : ℕ))
    have hvc (i : Fin (2 * r + 1)) : v i.castSucc = u i.succ :=
      @Fin.snoc_castSucc (2 * r + 1) (fun _ => ℤ) (u 0 + (N + 1 : ℕ)) _ i
    have hvl : v (Fin.last (2 * r + 1)) = u 0 + (N + 1 : ℕ) :=
      @Fin.snoc_last (2 * r + 1) (fun _ => ℤ) (u 0 + (N + 1 : ℕ)) _
    have hv : StrictMono v := strictMono_snoc (hu.comp Fin.strictMono_succ)
      fun i => hwidth i.succ 0
    refine ⟨fun i => cylinderColumn (N + 1) (v i), v, hv, ?_, fun _ => rfl, ?_⟩
    · intro i j
      induction i using Fin.lastCases with
      | last =>
        change v (Fin.last (2 * r + 1)) < v j + (N + 1 : ℕ)
        rw [hvl]
        induction j using Fin.lastCases with
        | last =>
          change _ < v (Fin.last (2 * r + 1)) + (N + 1 : ℕ)
          rw [hvl]
          omega
        | cast j =>
          rw [hvc]
          have h0 := hu (Fin.succ_pos j)
          omega
      | cast i =>
        rw [hvc]
        induction j using Fin.lastCases with
        | last =>
          change _ < v (Fin.last (2 * r + 1)) + (N + 1 : ℕ)
          rw [hvl]
          have h := hwidth i.succ 0
          omega
        | cast j => rw [hvc]; exact hwidth i.succ j.succ
    · intro i
      induction i using Fin.lastCases with
      | last =>
        change HasRootedVerticalLevelCrossing f (cylinderColumn (N + 1) (v (Fin.last (2 * r + 1))))
          (if (2 * r + 1) % 2 = 0 then 0 else K)
        rw [hvl, cylinderColumn_period, if_neg (show (2 * r + 1) % 2 ≠ 0 by omega)]
        simpa only [alternatingLevel, Fin.val_zero, add_zero, if_neg hr] using hc 0
      | cast i =>
        dsimp only
        rw [hvc]
        simpa only [alternatingLevel, Fin.val_castSucc, Fin.val_succ,
          show (r + (i.val + 1)) % 2 = i.val % 2 by omega] using hc i.succ

private theorem alternatingPrefix_zero_of_rootedLevels
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} {K : ℕ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    (h : HasRootedSeparatedVerticalLevels f (n * K)) :
    HasCylinderAlternatingPrefix f (K : ℤ) n 0 := by
  obtain ⟨z, v, hstart, hexit, hlevel, hwalk⟩ := h.2
  let r := (v 0).1
  have hbeg : v 0 = (r, 0) := Prod.ext rfl hstart
  have hhigh : HasRootedVerticalLevelCrossing f r (↑(n * K) : ℤ) :=
    ⟨z, v, hbeg, hexit, hlevel, hwalk⟩
  have hpos : (0 : ℤ) < (↑(n * K) : ℤ) := by exact_mod_cast Nat.mul_pos hn hK
  have hr : (r.val : ℤ) > 0 := by
    by_contra! hnon
    have hval : r.val = 0 := by omega
    have hr0 : r = 0 := Fin.ext (by simpa only [Fin.val_zero] using hval)
    have hzero := h.1.height_bottom
    have he := hhigh.height_bottom
    rw [hr0, hzero] at he
    omega
  have he : (r.val : ℤ) < (N + 1 : ℕ) := by exact_mod_cast r.isLt
  refine ⟨fun _ => 0, r.val, ?_, hr, by simpa only [zero_add] using he, ?_, ?_⟩
  · intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at hij
    omega
  · intro i
    have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
    subst i
    have hc : cylinderColumn (N + 1) 0 = (0 : Fin (N + 1)) := by
      simpa only [Fin.val_zero, Nat.cast_zero] using cylinderColumn_cast (0 : Fin (N + 1))
    simpa only [hc, alternatingLevel, Fin.val_zero, add_zero, Nat.zero_mod, if_true] using h.1
  · rw [cylinderColumn_cast]
    simpa only [alternatingExtraHeight, Nat.zero_mod, if_true, Nat.cast_zero, sub_zero,
      Nat.cast_mul] using hhigh

private theorem card_cylinderAlternatingPrefix_iterate (hhalf : 2 * k = N + 1)
    (K : ℤ) (hK : 2 ≤ K) (r j : ℕ) (hj : j ≤ r) :
    Nat.card {f : cylinderHeightFinset N (m + 1) k 0 // HasCylinderAlternatingPrefix f.1 K (r + 1) 0} ≤
      (2 ^ (N + 1)) ^ j * Nat.card
        {f : cylinderHeightFinset N (m + 1) k 0 // HasCylinderAlternatingPrefix f.1 K (r + 1) j} := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := card_cylinderAlternatingPrefix_le_succ (m := m) hhalf K hK (r + 1) j (by omega)
    have h := h1.trans (Nat.mul_le_mul_left ((2 ^ (N + 1)) ^ j) h2)
    rwa [← mul_assoc, ← pow_succ] at h

private theorem exists_max_alternatingCrossingsAt (r : ℕ) (K : ℤ) :
    ∃ S : Fin (2 * (r + 1)) → Fin (N + 1),
      Nat.card {f : cylinderHeightFinset N (m + 1) k 0 //
        HasCylinderAlternatingPrefix f.1 K (r + 1) r} ≤
      (N + 1) ^ (2 * (r + 1)) * Nat.card {f : cylinderHeightFinset N (m + 1) k 0 //
        HasCylinderAlternatingCrossingsAt f.1 K (r + 1) S} := by
  let A := {f : cylinderHeightFinset N (m + 1) k 0 // HasCylinderAlternatingPrefix f.1 K (r + 1) r}
  let I := Fin (2 * (r + 1)) → Fin (N + 1)
  let B (S : I) := {f : cylinderHeightFinset N (m + 1) k 0 //
    HasCylinderAlternatingCrossingsAt f.1 K (r + 1) S}
  let : Fintype I := inferInstanceAs (Fintype (Fin (2 * (r + 1)) → Fin (N + 1)))
  let instB (S : I) : Fintype (B S) := Fintype.ofFinite _
  let : Fintype A := Fintype.ofFinite _
  have hI : (univ : Finset I).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨S, _, hmax⟩ := Finset.exists_max_image univ (fun S : I => Fintype.card (B S)) hI
  choose ι hι using fun f : A => exists_alternatingCrossingsAt_of_finalPrefix f.2
  let T (f : A) : Σ S : I, B S := ⟨ι f, ⟨f.1, hι f⟩⟩
  have hT : Function.Injective T := fun f g h =>
    Subtype.ext (congrArg (fun p : Σ S : I, B S => p.2.1) h)
  have h := Fintype.card_le_of_injective T hT
  rw [Fintype.card_sigma] at h
  have hsum : (∑ S' : I, Fintype.card (B S')) ≤ ∑ _ : I, Fintype.card (B S) :=
    Finset.sum_le_sum fun S' _ => hmax S' (Finset.mem_univ S')
  have htotal := h.trans hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htotal
  have hcard : Fintype.card I = (N + 1) ^ (2 * (r + 1)) := by
    change Fintype.card (Fin (2 * (r + 1)) → Fin (N + 1)) = _
    rw [Fintype.card_pi_const, Fintype.card_fin]
  rw [hcard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at htotal
  exact ⟨S, htotal⟩

/-- For the same balanced cylinder ensemble, the rooted two-level event
is bounded by the best prescribed-start alternating event with a factor
depending only on the width and the number of crossings. -/
theorem exists_card_cylinderAlternatingCrossingsAt_lower (hhalf : 2 * k = N + 1)
    (K r : ℕ) (hK : 2 ≤ K) :
    ∃ S : Fin (2 * (r + 1)) → Fin (N + 1),
      Nat.card {f : cylinderHeightFinset N (m + 1) k 0 //
        HasRootedSeparatedVerticalLevels f.1 ((r + 1) * K)} ≤
      ((2 ^ (N + 1)) ^ r * (N + 1) ^ (2 * (r + 1))) *
        Nat.card {f : cylinderHeightFinset N (m + 1) k 0 //
          HasCylinderAlternatingCrossingsAt f.1 (K : ℤ) (r + 1) S} := by
  obtain ⟨S, hS⟩ := exists_max_alternatingCrossingsAt (N := N) (m := m) (k := k) r (K : ℤ)
  have hi := card_cylinderAlternatingPrefix_iterate (m := m) hhalf (K : ℤ)
    (by exact_mod_cast hK) r r le_rfl
  let T (f : {f : cylinderHeightFinset N (m + 1) k 0 //
      HasRootedSeparatedVerticalLevels f.1 ((r + 1) * K)}) :
      {f : cylinderHeightFinset N (m + 1) k 0 // HasCylinderAlternatingPrefix f.1 (K : ℤ) (r + 1) 0} :=
    ⟨f.1, alternatingPrefix_zero_of_rootedLevels (by omega) (by omega) f.2⟩
  have hT : Function.Injective T := by
    intro a b h
    exact Subtype.ext (congrArg (fun f : {f : cylinderHeightFinset N (m + 1) k 0 //
      HasCylinderAlternatingPrefix f.1 (K : ℤ) (r + 1) 0} => f.1) h)
  refine ⟨S, (Nat.card_le_card_of_injective T hT).trans (hi.trans ?_)⟩
  simpa only [← mul_assoc] using Nat.mul_le_mul_left ((2 ^ (N + 1)) ^ r) hS


theorem HasCylinderAlternatingCrossingsAt.starts_injective
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} {K : ℤ} {n : ℕ} {S : Fin (2 * n) → Fin (N + 1)}
    (hS : HasCylinderAlternatingCrossingsAt f K n S) : Function.Injective S := by
  obtain ⟨s, hs, hwidth, hcol, _⟩ := hS
  intro i j he
  have hcol' := (hcol i).symm.trans (he.trans (hcol j))
  have hcast : (s i : ZMod (N + 1)) = (s j : ZMod (N + 1)) :=
    (ZMod.finEquiv (N + 1)).symm.injective hcol'
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (s i) (s j) (N + 1)).mp hcast
  apply hs.injective
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hemod := Int.emod_eq_zero_of_dvd hd
    rw [Int.emod_eq_of_lt (by omega) (by have h := hwidth j i; omega)] at hemod
    omega
  · have hemod := Int.emod_eq_zero_of_dvd (dvd_neg.mpr hd)
    rw [Int.emod_eq_of_lt (by omega) (by have h := hwidth i j; omega)] at hemod
    omega

theorem exists_card_cylinderAlternatingCrossingsAt_lower_config (hhalf : 2 * k = N + 1)
    (K r : ℕ) (hK : 2 ≤ K) :
    ∃ S : Fin (2 * (r + 1)) → Fin (N + 1),
      Nat.card {ω : CylinderSectorConfig (N + 1) (m + 1) k //
        ω.IceRule ∧ HasRootedSeparatedVerticalLevels ω.heightFunction ((r + 1) * K)} ≤
      ((2 ^ (N + 1)) ^ r * (N + 1) ^ (2 * (r + 1))) *
        Nat.card {ω : CylinderSectorConfig (N + 1) (m + 1) k //
          ω.IceRule ∧ HasCylinderAlternatingCrossingsAt ω.heightFunction (K : ℤ) (r + 1) S} := by
  obtain ⟨S, hS⟩ := exists_card_cylinderAlternatingCrossingsAt_lower (m := m) hhalf K r hK
  have h1 := Nat.card_congr (cylinderHeightEventEquiv (m := m + 1) hhalf
    (fun f => HasRootedSeparatedVerticalLevels f ((r + 1) * K)))
  have h2 := Nat.card_congr (cylinderHeightEventEquiv (m := m + 1) hhalf
    (fun f => HasCylinderAlternatingCrossingsAt f (K : ℤ) (r + 1) S))
  rw [← h1, ← h2] at hS
  exact ⟨S, hS⟩


end
end SquareIce.Environment.Torus.SixVertexRowTrace
