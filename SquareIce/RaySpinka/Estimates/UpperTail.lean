import SquareIce.RaySpinka.Estimates.UpperSteps
import SquareIce.RaySpinka.Estimates.CloseLoop
import SquareIce.RaySpinka.Estimates.EssentialRestart
import SquareIce.RaySpinka.Estimates.EssentialSteps

set_option autoImplicit false
set_option warningAsError true

/-!
# Upper bound for essential loops reaching outside a box

We prove the upper estimate of Ray–Spinka, Proposition 4.1, on domains
missing part of the outer box. We follow their argument with close
pairs of loops, measuring the decrease of the largest centred box in
the current domain. At a small decrease we apply the crossing estimate
about a fixed exterior point. At a larger decrease we move down at
least one radius in a deterministic sequence of radii.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero
open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel MaximalEvenDomain EvenDomainPadding Coupling DiagonalLoop

variable {D E A F : Finset Lattice} {k n r j M : ℕ} {K L : ℤ} {x : Height01 D} {y : Height01 E}

theorem Reaches.shift (s : Reaches k x n A L)
    (h : ∀ v ∈ A, extendHeight E y v = K + extendHeight D x v)
    (hk : Even K) : Reaches k y n A (K + L) := by
  induction n generalizing A L with
  | zero => trivial
  | succ n ih =>
    obtain ⟨F, H, t, ⟨γ, ho, hg, hs⟩, ht⟩ := s
    exact ⟨F, K + H, shift_next h hk t, ⟨γ, shift_eligible h hk ho, hg, hs⟩,
      ih ht (fun v hv => h v (t.level.1 hv))⟩

/-- We determine this event from the selected domain and the exterior.
In particular the boundary loop can be specified without its height. -/
private def close (D : Finset Lattice) (k R : ℕ) (F : Finset Lattice) (_ : ℤ) : Prop :=
  vertexBox 0 (R + 1) ⊆ F ∧
    ∃ γ : DiagonalLoop, γ.enclosed ⊆ D ∧ 0 ∈ γ.enclosed ∧ 0 ∉ γ.walk.support ∧
      ¬ γ.enclosed ⊆ vertexBox 0 k ∧ ∀ z ∈ γ.walk.support, corner z ∈ bd F

private theorem close_longLoop {R b : ℕ} {z : Lattice} (hz : z ∈ vertexBox 0 (R + b + 1))
    (hz' : z ∉ D) (hb : 100 ≤ b) (hgap : 2 * (2 ^ r * (2 * b)) < max k R)
    (s : Next x D 0 F K) (h : close D k R F K) : LongLoop x z (2 * b) r := by
  obtain ⟨hi, γ, hsub, ho, ht, hk, hs⟩ := h
  have he : Eligible x D 0 γ K :=
    ⟨hsub, ho, ht, s.even, s.jump, fun t h => (s.level.2.2.2 _ (hs t h)).2⟩
  exact longLoop_of_close he hz hz' (enclosed_of_box ho hs hi) hk hgap hb

private theorem restart_reaches [Fintype (Height01 D)] [Nonempty (Height01 D)]
    (A : Finset Lattice → ℤ → Prop) {b : ℝ} (hb : 0 ≤ b)
    (hq : ∀ (F : Finset Lattice) [Fintype (Height01 F)] [Nonempty (Height01 F)] (K : ℤ),
      F ⊆ D → FiniteSimplyConnected F → EvenBoundary F → A F K →
      probability (PMF.uniformOfFintype (Height01 F)) {y | Reaches k y n F 0} ≤ b) :
    probability (PMF.uniformOfFintype (Height01 D))
      {x | ∃ F K, Next x D 0 F K ∧ A F K ∧ Reaches k x n F K} ≤
      b * probability (PMF.uniformOfFintype (Height01 D))
        {x | ∃ F K, Next x D 0 F K ∧ A F K} := by
  refine probability_restart_le A (fun x F K => Reaches k x n F K)
    (fun F y => Reaches k y n F 0) hb hq ?_
  intro x F K s _ hx y hy
  have hz (v) (hv : v ∈ F) : extendHeight F y v = -K + extendHeight D x v := by
    rw [hy v hv, neg_add_cancel_left]
  simpa only [neg_add_cancel] using hx.shift hz s.even.neg

private theorem terminal [Fintype (Height01 D)] [Nonempty (Height01 D)]
    (he : EvenBoundary D) (hm : ¬ vertexBox 0 (M + 1) ⊆ D) {a : ℝ} (ha : 0 ≤ a) :
    probability (PMF.uniformOfFintype (Height01 D)) {x | Reaches k x n D 0} ≤
      Real.exp a ^ (2 * M) * (3 * Real.exp (-a)) ^ n := by
  by_cases hn : n ≤ 2 * M
  · apply (probability_le_one _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr ha) hn) (by positivity))
    rw [← mul_pow, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    exact one_le_pow₀ (by norm_num)
  · have hempty : {x : Height01 D | Reaches k x n D 0} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      apply hn
      apply Reaches.le_of_missing hx hm
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      rw [extendHeight, dif_pos w.2]
      exact height_boundary_zero he x w hw
    rw [hempty]
    simp only [probability, Set.indicator_empty, Finset.sum_const_zero]
    positivity

/-- In $n$ steps, there are at most $j$ decreases to a smaller
prescribed box and at most $2M$ steps after we reach the smallest box. -/
theorem reaches_bound {d : ℝ} (hd : 0 < d)
    (hloop : ∀ (F : Finset Lattice) [Fintype (Height01 F)] [Nonempty (Height01 F)],
      FiniteSimplyConnected F → EvenBoundary F → ∀ (z : Lattice) (b r : ℕ),
      100 ≤ b → 1 ≤ r →
      probability (PMF.uniformOfFintype (Height01 F)) {x | LongLoop x z b r} ≤
        2 * Real.exp (-d * r))
    (hr : 1 ≤ r) {R : ℕ → ℕ} (hR : R 0 = M)
    (hgap : ∀ i, ∃ b : ℕ, 100 ≤ b ∧ R (i + 1) ≤ R i + b ∧
      2 * (2 ^ r * (2 * b)) < max k (R i))
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    (hD : FiniteSimplyConnected D) (he : EvenBoundary D)
    (hm : ¬ vertexBox 0 (R j + 1) ⊆ D) :
    probability (PMF.uniformOfFintype (Height01 D)) {x | Reaches k x n D 0} ≤
      Real.exp (d * r) ^ (j + 2 * M) * (3 * Real.exp (-d * r)) ^ n := by
  induction n generalizing D j with
  | zero =>
    rw [pow_zero, mul_one]
    exact (probability_le_one _ _).trans (one_le_pow₀ (Real.one_le_exp_iff.mpr (by positivity)))
  | succ n ih =>
    cases j with
    | zero =>
      rw [hR] at hm
      rw [zero_add, neg_mul]
      exact terminal he hm (by positivity)
    | succ j =>
      let p := PMF.uniformOfFintype (Height01 D)
      let A := close D k (R j)
      let B := fun (F : Finset Lattice) (_ : ℤ) => ¬ vertexBox 0 (R j + 1) ⊆ F
      let T := fun (P : Finset Lattice → ℤ → Prop) =>
        {x : Height01 D | ∃ F K, Next x D 0 F K ∧ P F K ∧ Reaches k x n F K}
      obtain ⟨b, hb, hb', hg⟩ := hgap j
      obtain ⟨z, hz, hz'⟩ := Finset.not_subset.mp hm
      have hzm := vertexBox_subset_vertexBox 0 (Nat.succ_le_succ hb') hz
      have hc : probability p {x | ∃ F K, Next x D 0 F K ∧ A F K} ≤
          2 * Real.exp (-d * r) := by
        refine le_trans (probability_mono ?_) (hloop D hD he z (2 * b) r (by omega) hr)
        rintro x ⟨F, K, s, ha⟩
        exact close_longLoop hzm hz' hb hg s ha
      apply le_trans (probability_pair p (T := T A) (U := T B) ?_)
      · have h₁ := restart_reaches (D := D) (n := n) (k := k) A (by positivity)
          (fun F _ _ _ hsub hf hef _ => ih (j := j + 1) hf hef (fun h => hm (h.trans hsub)))
        have h₂ := restart_reaches (D := D) (n := n) (k := k) B (by positivity)
          (fun F _ _ _ _ hf hef ha => ih (j := j) hf hef ha)
        apply le_trans (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
          (h₂.trans (mul_le_of_le_one_right (by positivity) (probability_le_one _ _))))
        rw [show j + 1 + 2 * M = (j + 2 * M) + 1 by omega, pow_succ _ (j + 2 * M), pow_succ _ n,
          neg_mul, Real.exp_neg]
        apply le_of_eq
        field_simp
        ring
      · rintro x ⟨F, K, s, ⟨γ, ho, hk, hs⟩, ht⟩
        by_cases hi : vertexBox 0 (R j + 1) ⊆ F
        · exact Or.inl ⟨F, K, s, ⟨hi, γ, ho.sub, ho.origin, ho.strict, hk, hs⟩, ht⟩
        · exact Or.inr ⟨F, K, s, hi, ht⟩

end SquareIce.RaySpinka.SelectedZero
