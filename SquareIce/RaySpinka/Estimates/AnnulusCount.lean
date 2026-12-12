import SquareIce.RaySpinka.Estimates.EnclosingBoundaries

set_option autoImplicit false
set_option warningAsError true

/-!
# Essential boundaries intersecting a dyadic annulus

We assume the bound in Ray–Spinka, Proposition 4.1, (4.1), for the first $n$
maximal essential boundaries. We need only the case where all these
boundaries intersect the annulus.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero
open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel MaximalEvenDomain Coupling EvenDomainPadding

variable {E D : Finset Lattice} {k a n q : ℕ} {L : ℤ}

/-- We count the first $n$ successive maximal boundaries, requiring each
one to enclose the box of radius $k+1$ and meet the annulus of radii
$k$ and $2^a k$. -/
def IntersectsAnnulus (k a : ℕ) (y : Height01 E) : ℕ → Finset Lattice → ℤ → Prop
  | 0, _, _ => True
  | n + 1, D, L => ∃ J K, Next y D L J K ∧ vertexBox 0 (k + 1) ⊆ J ∧
      (∃ z ∈ bd J, z ∈ vertexBox 0 (2 ^ a * k) ∧ z ∉ vertexBox 0 k) ∧
      IntersectsAnnulus k a y n J K

private theorem boundary_meets {r R : ℕ} (hkr : k < r) (hin : vertexBox 0 r ⊆ D)
    (hout : ¬ vertexBox 0 R ⊆ D) :
    ∃ v ∈ bd D, v ∈ vertexBox 0 R ∧ v ∉ vertexBox 0 k := by
  classical
  let S := vertexBox 0 R \ D
  let dist := fun z : Lattice => z.1.natAbs + z.2.natAbs
  have hS : S.Nonempty := by
    obtain ⟨w, hw, hn⟩ := Finset.not_subset.mp hout
    exact ⟨w, Finset.mem_sdiff.mpr ⟨hw, hn⟩⟩
  obtain ⟨⟨x, y⟩, hw, hm⟩ := Finset.exists_min_image S dist hS
  obtain ⟨ho, hd⟩ := Finset.mem_sdiff.mp hw
  have hi : (x, y) ∉ vertexBox 0 r := fun h => hd (hin h)
  have hp : ∃ v : Lattice, ColoringAdjacent v (x, y) ∧ v ∈ vertexBox 0 R ∧
      v ∉ vertexBox 0 k ∧ dist v < dist (x, y) := by
    simp only [dist, vertexBox, Finset.mem_product, Finset.mem_Icc,
      Prod.fst_zero, Prod.snd_zero] at ho hi ⊢
    rcases lt_trichotomy x 0 with hx | hx | hx
    · exact ⟨(x + 1, y), Or.inr (Or.inl rfl), by dsimp; omega⟩
    · by_cases hy : y < 0
      · exact ⟨(x, y + 1), Or.inr (Or.inr (Or.inr rfl)), by dsimp; omega⟩
      · exact ⟨(x, y - 1), Or.inr (Or.inr (Or.inl (by simp [north]))), by dsimp; omega⟩
    · exact ⟨(x - 1, y), Or.inl (by simp [east]), by dsimp; omega⟩
  obtain ⟨v, he, hv, hv', hdist⟩ := hp
  have hvD : v ∈ D := by
    by_contra hn
    exact hdist.not_ge (hm v (Finset.mem_sdiff.mpr ⟨hv, hn⟩))
  exact ⟨v, mem_bd_iff.mpr ⟨hvD, _, hd, he⟩, hv, hv'⟩

/-- If the last domain contains the larger inner box, then all previous
boundaries intersect the annulus. -/
private theorem meets {y : Height01 E} (hkr : k < 2 ^ q)
    (hout : ¬ vertexBox 0 (2 ^ a * k) ⊆ D) (h : HasEssentialBoundaries q y n D L) :
    vertexBox 0 (2 ^ q) ⊆ D ∧ IntersectsAnnulus k a y n D L := by
  induction n generalizing D L with
  | zero => exact ⟨h, trivial⟩
  | succ n ih =>
    obtain ⟨J, K, s, hnext⟩ := h
    have hg := s.level
    have hJ : ¬ vertexBox 0 (2 ^ a * k) ⊆ J := fun he => hout (he.trans hg.1)
    obtain ⟨hi, ht⟩ := ih hJ hnext
    exact ⟨hi.trans hg.1, J, K, s,
      (vertexBox_subset_vertexBox 0 hkr).trans hi, boundary_meets hkr hi hJ, ht⟩

private theorem quarter {c : ℝ} (hc : 0 < c) (hk : 200 ≤ k) (ha : 1 ≤ a)
    (hna : 2 * (a : ℝ) ≤ n) (hn : Real.log 4 / (c * Real.log 2) ≤ n) :
    Real.exp (-c * n * Real.log (min ((n : ℝ) / a) (k : ℝ))) ≤ 1 / 4 := by
  have ha₀ : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hmin : 2 ≤ min ((n : ℝ) / a) (k : ℝ) :=
    le_min ((le_div_iff₀ ha₀).mpr hna) (by exact_mod_cast (show 2 ≤ k by omega))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv := (div_le_iff₀ (mul_pos hc hlog)).mp hn
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hmin)
    (mul_nonneg hc.le (Nat.cast_nonneg n))
  calc
    _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith only [hu, hv])
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]

/-- For a fixed width $3u+2$ we choose a single $M$ for all $q\ge 9$.
We apply the upper bound (4.1) with $k=2^{q-1}$ and $n=3(M+1)$. -/
theorem exists_quarter {C c : ℝ} (hc : 0 < c)
    (htail : ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D →
      ∀ k a n : ℕ, 200 ≤ k → 1 ≤ a → C * a ≤ (n : ℝ) →
      vertexBox 0 (k + 1) ⊆ D → ¬ vertexBox 0 (2 ^ a * k) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D))
        {y | IntersectsAnnulus k a y n D 0} ≤
        Real.exp (-c * n * Real.log (min ((n : ℝ) / a) (k : ℝ)))) (u : ℕ) :
    ∃ q₀ M : ℕ, ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D → ∀ q ≥ q₀, vertexBox 0 (2 ^ (q + u)) ⊆ D →
      ¬ vertexBox 0 (2 ^ (q + 3 * u + 1)) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D))
        {y | HasEssentialBoundaries q y (3 * (M + 1)) D 0} ≤ 1 / 4 := by
  let a := 3 * u + 2
  obtain ⟨M, hM⟩ := exists_nat_gt
    (max (max (C * a) (2 * (a : ℝ))) (Real.log 4 / (c * Real.log 2)))
  let n := 3 * (M + 1)
  have hl := hM.le.trans (show (M : ℝ) ≤ n by exact_mod_cast (show M ≤ n by unfold n; omega))
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hl
  obtain ⟨hC, hn⟩ := max_le_iff.mp h₁
  refine ⟨9, M, ?_⟩
  intro D _ _ hD he q hq hi ho
  let k : ℕ := 2 ^ (q - 1)
  have hk : 200 ≤ k := (by decide : 200 ≤ (2 : ℕ) ^ 8).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have ha : 1 ≤ a := by unfold a; omega
  have hr : k < 2 ^ q := Nat.pow_lt_pow_right (by decide) (by omega)
  have hout : ¬ vertexBox 0 (2 ^ a * k) ⊆ D := by
    unfold k
    rw [← pow_add, show a + (q - 1) = q + 3 * u + 1 by unfold a; omega]
    exact ho
  refine (probability_mono ?_).trans ((htail D hD he k a n hk ha hC
    ((vertexBox_subset_vertexBox 0 (hr.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right q u)))).trans hi) hout).trans (quarter hc hk ha hn h₂))
  exact fun y hy => (meets hr hout hy).2

end SquareIce.RaySpinka.SelectedZero
