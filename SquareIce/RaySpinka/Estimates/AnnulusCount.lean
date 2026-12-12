import SquareIce.RaySpinka.Geometry.OutermostDiagonal

set_option autoImplicit false
set_option warningAsError true

/-!
# Essential boundaries intersecting a dyadic annulus

We compare the successive maximal domains with the outermost simple
diagonal level loops in Ray–Spinka, Proposition 4.1, (4.1).
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero
open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel MaximalEvenDomain Coupling EvenDomainPadding

variable {E D : Finset Lattice} {k a n q : ℕ} {L : ℤ}

open DiagonalLoop

private theorem contains_box {y : Height01 E} (h : HasEssentialBoundaries q y n D L) :
    vertexBox 0 (2 ^ q) ⊆ D := by
  induction n generalizing D L with
  | zero => exact h
  | succ n ih =>
    obtain ⟨B, K, s, hnext⟩ := h
    exact (ih hnext).trans s.level.1

/-- The next domain cannot cross the extracted loop. At a first
intersection its boundary height would equal the preceding height. -/
private theorem next_inside {y : Height01 E} {B F : Finset Lattice} {K H : ℤ}
    {γ : DiagonalLoop} (s : Next y D L B K) (t : Next y B K F H)
    (ho : 0 ∈ γ.enclosed) (hs : ∀ z ∈ γ.walk.support, corner z ∈ bd B) :
    F ⊆ γ.enclosed := by
  intro v hv
  by_contra hn
  obtain ⟨w, hw, hF⟩ := hit_boundary t.level.2.2.1.domain t.level.2.1 hv ho hn
  obtain ⟨z, hz, rfl⟩ := γ.boundary hw
  have hb := hs z hz
  obtain ⟨_, u, hu, e⟩ := mem_bd_iff.mp hb
  have hf : corner z ∈ bd F := mem_bd_iff.mpr ⟨hF, u, fun h => hu (t.level.1 h), e⟩
  have heq := (t.level.2.2.2 _ hf).2.symm.trans (s.level.2.2.2 _ hb).2
  have hj := t.jump
  rw [heq, sub_self, abs_zero] at hj
  contradiction

/-- We keep the previous loop enclosure $A$ inside its maximal domain
$D$. At each step the next maximal domain is still contained in $A$. -/
private theorem meets {y : Height01 E} {A : Finset Lattice} (hkr : k < 2 ^ q)
    (hout : ¬ vertexBox 0 (2 ^ a * k) ⊆ D) (h : HasEssentialBoundaries q y n D L)
    (had : A ⊆ D) (hcap : ∀ B K, Next y D L B K → B ⊆ A) :
    CountAtLeast (Intersects k (2 ^ a * k)) y n A L := by
  induction n generalizing D A L with
  | zero => exact .zero
  | succ n ih =>
    obtain ⟨B, K, s, hnext⟩ := h
    have hi := (vertexBox_subset_vertexBox 0 hkr).trans (contains_box hnext)
    obtain ⟨γ, ho, hγ, hs⟩ := DiagonalLoop.exists_outermost s (hcap _ _ s) had
      ((vertexBox_subset_vertexBox 0 (show 1 ≤ k + 1 by omega)).trans hi)
    refine .take ho ?_ (ih (fun he => hout (he.trans s.level.1)) hnext hγ
      (fun _ _ t => next_inside s t ho.1.origin hs))
    obtain ⟨w, hw, hn⟩ := Finset.not_subset.mp hout
    obtain ⟨v, hv, hv'⟩ := hit_boundary (box_connected _) (center_mem_vertexBox 0 _) hw
      ho.1.origin (fun h => hn (s.level.1 (hγ h)))
    obtain ⟨z, hz, rfl⟩ := γ.boundary hv
    exact ⟨z, hz, hv', outside_inner_box (hs z hz) hi⟩

/-- When the last domain encloses the larger inner box, the first $n$
outermost simple loops all intersect the annulus. -/
theorem essentialIntersections_of_boundaries {y : Height01 E} (hkr : k < 2 ^ q)
    (hout : ¬ vertexBox 0 (2 ^ a * k) ⊆ D) (h : HasEssentialBoundaries q y n D L) :
    CountAtLeast (Intersects k (2 ^ a * k)) y n D L :=
  meets hkr hout h (Finset.Subset.refl _) (fun _ _ s => s.level.1)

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
        {y | CountAtLeast (Intersects k (2 ^ a * k)) y n D 0} ≤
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
  exact fun y hy => essentialIntersections_of_boundaries hr hout hy

end SquareIce.RaySpinka.SelectedZero
