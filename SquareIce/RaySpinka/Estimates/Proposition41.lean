import SquareIce.RaySpinka.Estimates.AnnulusTail
import SquareIce.RaySpinka.Estimates.EnclosingTail
import SquareIce.RaySpinka.Estimates.UpperExponents
import SquareIce.RaySpinka.Estimates.UpperTail

set_option autoImplicit false
set_option warningAsError true

/-!
# Ray–Spinka, Proposition 4.1

We count the essential level loops after the initial domain boundary.
In the upper bound we allow one additional loop for this boundary,
whether it intersects the annulus or not.
We assume the dyadic case of Corollary 4.8 and the single-path case of
Lemma 4.9. We allow any finite simply connected domain with even
internal boundary in (4.1). In (4.2) we require that the outer box
lies in the domain.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero
open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight EvenDomainPadding Coupling DiagonalLoop

/-- Ray–Spinka, Corollary 4.8, at dyadic radii. -/
def SurroundingLoopEstimate : Prop :=
  ∃ d : ℝ, 0 < d ∧
    ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D → ∀ q u : ℕ, 200 ≤ 2 ^ q → 1 ≤ u →
      vertexBox 0 (2 ^ (q + u)) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D)) {y | ¬ Surrounds q y} ≤ Real.exp (-d * u)

/-- Ray–Spinka, Lemma 4.9, for a single diagonal path crossing all
$r$ successive annuli at height two. The centre can lie outside $D$. -/
def HeightTwoCrossingEstimate : Prop :=
  ∃ d : ℝ, 0 < d ∧
    ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D → ∀ (z : Lattice) (b r : ℕ),
      100 ≤ b → 1 ≤ r →
      probability (PMF.uniformOfFintype (Height01 D)) {y | CrossesAtTwo y z b r} ≤
        Real.exp (-d * r)

/-- Upper tail (4.1). We restart when the next dyadic box beyond the
outer radius first fails to lie in the domain. We allow one loop for the
initial boundary and one for the first entrance. -/
theorem annulus_upper (hc : HeightTwoCrossingEstimate) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
        FiniteSimplyConnected D → EvenBoundary D →
        ∀ k a n : ℕ, 200 ≤ k → 1 ≤ a → C * a ≤ (n : ℝ) →
        probability (PMF.uniformOfFintype (Height01 D))
          {y | CountAtLeast (Intersects k (2 ^ a * k)) y (n - 1) D 0} ≤
          Real.exp (-c * n * Real.log (min ((n : ℝ) / a) (k : ℝ))) := by
  obtain ⟨d, hd, hcross⟩ := hc
  obtain ⟨C, c, M, hC, hc, _, hrates⟩ := upper_exponents_entry hd
  refine ⟨C, c, hC, hc, ?_⟩
  intro D _ _ hD he k a n hk ha hn
  obtain ⟨r, J, R, hn', hr, hM, hJ, hgap, hrate⟩ := hrates k a n hk ha hn
  let T := 2 ^ a * k
  let s := Nat.log 2 T
  have ht : T < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have ht' : 2 ^ (s + 1) ≤ R J + 1 := by
    have h : 2 ^ s ≤ T := Nat.pow_log_le_self _ (by unfold T; positivity)
    rw [pow_succ]
    rw [pow_succ, mul_right_comm] at hJ
    exact (Nat.mul_le_mul_right 2 h).trans (hJ.trans (Nat.le_succ _))
  have hadd (x : Height01 D) (h : CountAtLeast (Intersects k T) x (n - 1) D 0) :
      CountAtLeast (Intersects k T) x (n - 2 + 1) D 0 := by rwa [show n - 2 + 1 = n - 1 by omega]
  by_cases h0 : (0 : Lattice) ∈ D
  · refine le_trans ?_ hrate
    refine le_trans (probability_mono ?_) ((probability_restart_le_of_selection
      (D := D) (fun x => FirstBelow x s) (fun h => h.admissible hD he h0)
      (fun h g => h.unique g) (fun h g => h.stable g)
      (fun F _ => ¬ vertexBox 0 (2 ^ (s + 1)) ⊆ F)
      (fun x F K => Reaches k x (n - 2) F K) (fun F y => Reaches k y (n - 2) F 0)
      ?_ ?_ ?_).trans (mul_le_of_le_one_right (by positivity) (probability_le_one _ _)))
    · intro x hx
      obtain ⟨F, K, hf, hy⟩ := reaches_at_entry hD he ht (hadd x hx)
      exact ⟨F, K, hf, hf.missing, hy⟩
    · positivity
    · intro F _ _ _ _ hf hef hm
      refine reaches_bound hd ?_ hr hM hgap hf hef
        (fun h => hm ((vertexBox_subset_vertexBox 0 ht').trans h))
      intro G _ _ hg heg z b i hb hi
      exact (probability_longLoop_le heg z b i).trans
        (mul_le_mul_of_nonneg_left (hcross G hg heg z b i hb hi) (by norm_num))
    · intro x F K hf _ hx y hy
      have hz (v) (hv : v ∈ F) : extendHeight F y v = -K + extendHeight D x v := by
        rw [hy v hv, neg_add_cancel_left]
      simpa only [neg_add_cancel] using hx.shift hz hf.even.neg
  · have hempty : {x : Height01 D | CountAtLeast (Intersects k T) x (n - 1) D 0} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨F, _, t, _⟩ := reaches_of_count hD he (hadd x hx)
      exact h0 (t.level.1 t.level.2.1)
    rw [hempty]
    simp [probability, (Real.exp_pos _).le]

/-- Both conclusions with the same constants, for all integer inner
radii $k ≥ 200$ and all positive dyadic widths $a$. -/
theorem proposition41 (hs : SurroundingLoopEstimate) (hx : HeightTwoCrossingEstimate) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
        FiniteSimplyConnected D → EvenBoundary D → ∀ k a : ℕ, 200 ≤ k → 1 ≤ a →
        (∀ n : ℕ, C * a ≤ (n : ℝ) →
          probability (PMF.uniformOfFintype (Height01 D))
            {y | CountAtLeast (Intersects k (2 ^ a * k)) y (n - 1) D 0} ≤
            Real.exp (-c * n * Real.log (min ((n : ℝ) / a) (k : ℝ)))) ∧
        (vertexBox 0 (2 ^ a * k) ⊆ D →
          probability (PMF.uniformOfFintype (Height01 D))
            {y | ¬ CountAtLeast (Contained k (2 ^ a * k)) y (⌊c * (a : ℝ)⌋₊ + 1) D 0} ≤
            C * Real.exp (-c * a)) := by
  obtain ⟨d, hd, hsur⟩ := hs
  obtain ⟨B, b, hB, hb, henc⟩ := enclosing_tail hd (by
    intro D _ _ hD he q u hq hbox
    cases u with
    | zero =>
      simpa using probability_le_one (PMF.uniformOfFintype (Height01 D))
        {y | ¬ HasEssentialBoundaries q y 1 D 0}
    | succ u =>
      refine le_trans (probability_mono ?_) (hsur D hD he q (u + 1) hq (Nat.succ_pos _) hbox)
      exact fun _ h g => h (Surrounds.first g hD he))
  obtain ⟨C, c, _, hc, hu⟩ := annulus_upper hx
  obtain ⟨A, e, hA, he, hl⟩ := annulus_lower (C := C) hc hB hb
    (by
      intro D _ _ hD he k a n hk ha hn _ _
      refine le_trans (probability_mono ?_) (hu D hD he k a n hk ha hn)
      exact fun _ h => CountAtLeast.mono h (Nat.sub_le _ _) (fun _ g => g)) henc
  obtain ⟨L, f, hL, hf, hlo⟩ := annulus_lower_all hA he hl
  let U := max (max C L) 1
  let g := min c f
  have hC : C ≤ U := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL' : L ≤ U := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨U, g, hL.trans_le hL', lt_min hc hf, ?_⟩
  intro D _ _ hD heD k a hk ha
  constructor
  · intro n hn
    have hna : (a : ℝ) ≤ n := (le_mul_of_one_le_left (Nat.cast_nonneg a)
      (show 1 ≤ U from le_max_right _ _)).trans hn
    have hlog : 0 ≤ Real.log (min ((n : ℝ) / a) (k : ℝ)) := Real.log_nonneg
      (le_min ((one_le_div (by positivity : 0 < (a : ℝ))).mpr hna)
        (by exact_mod_cast (show 1 ≤ k by omega)))
    refine (hu D hD heD k a n hk ha ((mul_le_mul_of_nonneg_right hC
      (Nat.cast_nonneg a)).trans hn)).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg n)) hlog
  · intro hbox
    have hga := mul_le_mul_of_nonneg_right (show g ≤ f from min_le_right _ _) (Nat.cast_nonneg a)
    refine le_trans (probability_mono ?_) ((hlo D hD heD k a hk ha hbox).trans
      (mul_le_mul hL' (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (hL.trans_le hL').le))
    · intro y h t
      exact h (CountAtLeast.mono t (Nat.succ_le_succ (Nat.floor_mono hga)) (fun _ h => h))
    · simpa only [neg_mul] using neg_le_neg hga

end SquareIce.RaySpinka.SelectedZero
