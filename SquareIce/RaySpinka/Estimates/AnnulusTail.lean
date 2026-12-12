import SquareIce.RaySpinka.Estimates.FirstBelow
import SquareIce.RaySpinka.Estimates.EssentialSteps
import SquareIce.RaySpinka.Estimates.EssentialRestart
import SquareIce.RaySpinka.Estimates.AnnulusExponents

set_option autoImplicit false
set_option warningAsError true

/-!
# Lower tail for essential loops contained in an annulus

We follow Step 3 of the proof of Ray–Spinka, Proposition 4.1, (4.2).
At each fixed scale we restart the exploration at the first domain
missing part of the next larger box. We apply the upper bound (4.1)
to an annulus of width two dyadic scales, and sum over the possible
entrance scales.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero
open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel EvenDomainPadding Coupling DiagonalLoop

variable {D : Finset Lattice} {C c B d : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hd : 0 < d)
    (htail : ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D →
      ∀ k a n : ℕ, 200 ≤ k → 1 ≤ a → C * a ≤ (n : ℝ) →
      vertexBox 0 (k + 1) ⊆ D → ¬ vertexBox 0 (2 ^ a * k) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D))
        {y | CountAtLeast (Intersects k (2 ^ a * k)) y n D 0} ≤
        Real.exp (-c * n * Real.log (min ((n : ℝ) / a) (k : ℝ))))
    (henc : ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D → ∀ q u n : ℕ, 200 ≤ 2 ^ q →
      vertexBox 0 (2 ^ (q + u)) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D))
        {y | ¬ HasEssentialBoundaries q y n D 0} ≤ B ^ n * Real.exp (-d * u))

private def badAfter (s t m n : ℕ) (x : Height01 D) (F : Finset Lattice) (K : ℤ) : Prop :=
  ¬ HasEssentialBoundaries t x (m + n) F K ∨
    CountAtLeast (Intersects (2 ^ (s - 1)) (2 ^ (s + 1))) x m F K

include hc htail henc in
/-- In the stopping domain we estimate the two exceptional events under
the uniform height law with boundary height zero. -/
private theorem fresh_bound [Fintype (Height01 D)] [Nonempty (Height01 D)]
    (hD : FiniteSimplyConnected D) (he : EvenBoundary D) {s t m : ℕ} (n : ℕ)
    (ht : 200 ≤ (2 : ℕ) ^ t) (hts : t < s) (hm : C * 2 ≤ m) (hm' : 4 ≤ m)
    (hi : vertexBox 0 (2 ^ s) ⊆ D) (ho : ¬ vertexBox 0 (2 ^ (s + 1)) ⊆ D) :
    probability (PMF.uniformOfFintype (Height01 D)) {y | badAfter s t m n y D 0} ≤
      B ^ (m + n) * Real.exp (-d * ((s - t : ℕ) : ℝ)) +
        Real.exp (-c * m * Real.log 2) := by
  let k := (2 : ℕ) ^ (s - 1)
  have hk : 200 ≤ k := ht.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hks : k + 1 ≤ 2 ^ s := Nat.pow_lt_pow_right (by decide) (by omega)
  have hp : 2 ^ 2 * k = 2 ^ (s + 1) := by
    unfold k
    rw [← pow_add, show 2 + (s - 1) = s + 1 by omega]
  have hx := htail D hD he k 2 m hk (by decide) (by simpa using hm)
    ((vertexBox_subset_vertexBox _ hks).trans hi) (by rwa [hp])
  rw [hp] at hx
  have hmin : 2 ≤ min ((m : ℝ) / (2 : ℕ)) (k : ℝ) := by
    push_cast
    have hv : (4 : ℝ) ≤ m := by exact_mod_cast hm'
    exact le_min (by linarith only [hv]) (by exact_mod_cast (show 2 ≤ k by omega))
  have hlog := Real.log_le_log (by norm_num) hmin
  have hprob := henc D hD he t (s - t) (m + n) ht
    (by rwa [Nat.add_sub_of_le hts.le])
  refine (probability_pair _ ?_).trans (add_le_add hprob (hx.trans (Real.exp_le_exp.mpr ?_)))
  · exact fun _ h => h
  · exact mul_le_mul_of_nonpos_left hlog (by
      rw [neg_mul]
      exact neg_nonpos.mpr (by positivity))

private def badEntrance (s t m n : ℕ) : Set (Height01 D) :=
  {x | ∃ F K, FirstBelow x s F K ∧
    (vertexBox 0 (2 ^ s) ⊆ F ∧ ¬ vertexBox 0 (2 ^ (s + 1)) ⊆ F) ∧ badAfter s t m n x F K}

include hc hB htail henc in
/-- We may test a deterministic scale before summing over all scales.
We shift the boundary height back to zero in both exceptional events. -/
private theorem entrance_bound [Fintype (Height01 D)] [Nonempty (Height01 D)]
    (hD : FiniteSimplyConnected D) (he : EvenBoundary D) (h0 : (0 : Lattice) ∈ D)
    {s t m : ℕ} (n : ℕ) (ht : 200 ≤ (2 : ℕ) ^ t) (hts : t < s)
    (hm : C * 2 ≤ m) (hm' : 4 ≤ m) :
    probability (PMF.uniformOfFintype (Height01 D)) (badEntrance s t m n) ≤
      B ^ (m + n) * Real.exp (-d * ((s - t : ℕ) : ℝ)) +
        Real.exp (-c * m * Real.log 2) := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  refine le_trans (probability_restart_le_of_selection (fun x => FirstBelow x s)
    (fun h => h.admissible hD he h0) (fun h g => h.unique g) (fun h g => h.stable g)
    (fun F _ => vertexBox 0 (2 ^ s) ⊆ F ∧ ¬ vertexBox 0 (2 ^ (s + 1)) ⊆ F)
    (badAfter s t m n) (fun F y => badAfter s t m n y F 0) ?_ ?_ ?_)
    (mul_le_of_le_one_right (by positivity) (probability_le_one _ _))
  · positivity
  · exact fun F _ _ _ _ hF heF ha =>
      fresh_bound hc htail henc hF heF n ht hts hm hm' ha.1 ha.2
  · rintro x F K h _ (hx | hx) y hy
    · exact Or.inl (shift_failure hy h.even hx)
    · have hz (v) (hv : v ∈ F) : extendHeight F y v = -K + extendHeight D x v := by
        rw [hy v hv, neg_add_cancel_left]
      exact Or.inr (by simpa only [neg_add_cancel] using shift_count hz h.even.neg hx)

include hc hB hd htail henc in
/-- The dyadic lower tail (4.2) for essential loops contained in the
annulus, from (4.1) and the bound for successive enclosing boundaries. -/
theorem annulus_lower :
    ∃ A e : ℝ, 0 < A ∧ 0 < e ∧
      ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
        FiniteSimplyConnected D → EvenBoundary D → ∀ q u : ℕ, 200 ≤ 2 ^ q → 1 ≤ u →
        vertexBox 0 (2 ^ (q + u)) ⊆ D →
        probability (PMF.uniformOfFintype (Height01 D))
          {y | ¬ CountAtLeast (Contained (2 ^ q) (2 ^ (q + u))) y
            (⌊e * (u : ℝ)⌋₊ + 1) D 0} ≤ A * Real.exp (-e * u) := by
  obtain ⟨m, A, e, hA, he, hrate⟩ := annulus_exponents (C := C) hc hB hd
  have hA₀ := zero_lt_one.trans_le hA
  have hden : 0 < 1 - Real.exp (-e) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos he))
  refine ⟨Real.exp (4 * e) + A * (1 - Real.exp (-e))⁻¹, e, by positivity, he, ?_⟩
  intro D _ _ hD heD q u hq _ hbox
  rw [add_mul]
  by_cases hu : 4 ≤ u
  · let s (j : ℕ) := q + u / 2 + j
    let t (r : ℕ) := if r ≤ q + u then q + 1 else q + u / 2
    let n := ⌊e * (u : ℝ)⌋₊ + 1
    let T (j : ℕ) : Set (Height01 D) := badEntrance (s j) (t (s j)) (m (s j - q)) n
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [mul_right_comm A]
    refine probability_geometric_cover T ?_ (by positivity) he ?_
    · intro x hx
      obtain ⟨r, hr, F, K, h, hb, ht⟩ := bad_count_entry m hu hbox hx
      refine ⟨r - (q + u / 2), ?_⟩
      unfold T
      rw [show s (r - (q + u / 2)) = r from Nat.add_sub_of_le hr]
      exact ⟨F, K, h, ⟨hb, h.missing⟩, ht⟩
    · intro j
      let r := s j
      have hr : r = q + u / 2 + j := rfl
      have ht : q ≤ t r ∧ t r < r ∧ r - q ≤ 2 * (r - t r) := by
        unfold t
        split <;> omega
      have hk : 200 ≤ (2 : ℕ) ^ t r :=
        hq.trans (Nat.pow_le_pow_right (by decide) ht.1)
      obtain ⟨hm, hm', h⟩ := hrate u (r - q) (r - t r) hu (by omega) ht.2.2
      rw [show r - q - u / 2 = j by omega] at h
      exact (entrance_bound hc hB htail henc hD heD (hbox (center_mem_vertexBox _ _))
        n hk ht.2.1 hm hm').trans h
  · have hu' : (u : ℝ) ≤ 4 := by exact_mod_cast (show u ≤ 4 by omega)
    refine (probability_le_one _ _).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left hu' he.le]

/-- For width at least two, we round the inner radius up to the next
power of two. For width one, we bound the probability by one. -/
theorem annulus_lower_all {A e : ℝ} (hA : 0 < A) (he : 0 < e)
    (hlower : ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D → ∀ q u : ℕ, 200 ≤ 2 ^ q → 1 ≤ u →
      vertexBox 0 (2 ^ (q + u)) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D))
        {y | ¬ CountAtLeast (Contained (2 ^ q) (2 ^ (q + u))) y
          (⌊e * (u : ℝ)⌋₊ + 1) D 0} ≤ A * Real.exp (-e * u)) :
    ∃ B d : ℝ, 0 < B ∧ 0 < d ∧
      ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
        FiniteSimplyConnected D → EvenBoundary D → ∀ k a : ℕ, 200 ≤ k → 1 ≤ a →
        vertexBox 0 (2 ^ a * k) ⊆ D →
        probability (PMF.uniformOfFintype (Height01 D))
          {y | ¬ CountAtLeast (Contained k (2 ^ a * k)) y
            (⌊d * (a : ℝ)⌋₊ + 1) D 0} ≤ B * Real.exp (-d * a) := by
  refine ⟨A + Real.exp e, e / 2, by positivity, by positivity, ?_⟩
  intro D _ _ hD heD k a hk ha hb
  rw [add_mul]
  by_cases ha' : a = 1
  · subst a
    refine (probability_le_one _ _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [← Real.exp_add, Real.one_le_exp_iff, Nat.cast_one]
    linarith
  let q := Nat.log 2 k + 1
  have hi : k ≤ 2 ^ q := (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) k).le
  have ho : 2 ^ (q + (a - 1)) ≤ 2 ^ a * k := by
    rw [show q + (a - 1) = a + Nat.log 2 k by unfold q; omega, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have h := hlower D hD heD q (a - 1) (hk.trans hi) (by omega)
    ((vertexBox_subset_vertexBox 0 ho).trans hb)
  have hle : e / 2 * a ≤ e * ((a - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub ha, Nat.cast_one]
    have h2 : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
    linarith only [mul_le_mul_of_nonneg_left h2 he.le]
  refine (probability_mono ?_).trans (h.trans (le_add_of_le_of_nonneg ?_ (by positivity)))
  · intro y hy hcount
    apply hy
    refine hcount.mono (Nat.succ_le_succ (Nat.floor_mono hle)) ?_
    intro γ hγ z hz
    exact ⟨vertexBox_subset_vertexBox 0 ho (hγ z hz).1,
      fun h => (hγ z hz).2 (vertexBox_subset_vertexBox 0 hi h)⟩
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hle])) hA.le

end SquareIce.RaySpinka.SelectedZero
