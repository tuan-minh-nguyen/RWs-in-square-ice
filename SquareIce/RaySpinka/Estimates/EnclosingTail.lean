import Mathlib.Data.Finset.Functor
import SquareIce.RaySpinka.Estimates.EssentialSteps
import SquareIce.RaySpinka.Estimates.EssentialRestart

set_option autoImplicit false
set_option warningAsError true

/-!
# Successive essential boundaries around a fixed box

We prove Step 1 of the lower bound in Ray–Spinka, Proposition 4.1.
We sum over the decrease in dyadic radius at the first step. On each
selected domain the uniform law after subtracting the boundary level
permits the same estimate for the remaining steps.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero
open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel MaximalEvenDomain EvenDomainPadding Coupling
open scoped Classical

private def decrease (q u i : ℕ) (F : Finset Lattice) (_ : ℤ) : Prop :=
  i ≤ u ∧ vertexBox 0 (2 ^ (q + (u - i))) ⊆ F ∧
    (0 < i → ¬ vertexBox 0 (2 ^ (q + (u - (i - 1)))) ⊆ F)

variable {c : ℝ} (hc : 0 < c)
    (hstep : ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D → ∀ q u : ℕ, 200 ≤ 2 ^ q →
      vertexBox 0 (2 ^ (q + u)) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D))
        {y | ¬ HasEssentialBoundaries q y 1 D 0} ≤ Real.exp (-c * u))

include hc hstep

private theorem decrease_bound {D : Finset Lattice} [Fintype (Height01 D)]
    [Nonempty (Height01 D)] (hD : FiniteSimplyConnected D) (he : EvenBoundary D)
    {q u : ℕ} (hq : 200 ≤ 2 ^ q) (hb : vertexBox 0 (2 ^ (q + u)) ⊆ D) (i : ℕ) :
    probability (PMF.uniformOfFintype (Height01 D))
      {x | ∃ F K, Next x D 0 F K ∧ decrease q u i F K} ≤ Real.exp (c - c * i) := by
  by_cases h : i ≤ u
  · by_cases hi : 0 < i
    · let r := q + (u - (i - 1))
      have hr : 200 ≤ 2 ^ r := hq.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
      have hbox : vertexBox 0 (2 ^ (r + (i - 1))) ⊆ D := by
        rwa [show r + (i - 1) = q + u by unfold r; omega]
      apply le_trans _ ((hstep D hD he r (i - 1) hr hbox).trans (le_of_eq ?_))
      · apply probability_mono
        rintro x ⟨F, K, s, ha⟩ ⟨G, L, t, hg⟩
        exact ha.2.2 hi ((s.unique t).1.symm ▸ (show vertexBox 0 (2 ^ r) ⊆ G from hg))
      · rw [Nat.cast_sub hi, Nat.cast_one]
        congr 1
        ring
    · rw [show i = 0 by omega, Nat.cast_zero, mul_zero, sub_zero]
      exact (probability_le_one _ _).trans (Real.one_le_exp_iff.mpr hc.le)
  · simp [decrease, h, probability, (Real.exp_pos _).le]

/-- The probability that fewer than $n$ successive boundaries enclose
the smaller box is at most $B^n e^{-du}$, uniformly in the domain. -/
theorem enclosing_tail :
    ∃ B d : ℝ, 1 ≤ B ∧ 0 < d ∧
      ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
        FiniteSimplyConnected D → EvenBoundary D → ∀ q u n : ℕ, 200 ≤ 2 ^ q →
        vertexBox 0 (2 ^ (q + u)) ⊆ D →
        probability (PMF.uniformOfFintype (Height01 D))
          {y | ¬ HasEssentialBoundaries q y n D 0} ≤ B ^ n * Real.exp (-d * u) := by
  let d := c / 2
  have hd : 0 < d := by unfold d; positivity
  have hpos : 0 < 1 - Real.exp (-d) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  let B := 1 + Real.exp c * (1 - Real.exp (-d))⁻¹
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_one hB
  refine ⟨B, d, hB, hd, ?_⟩
  intro D _ _ hD he q u n hq hb
  induction n generalizing D u with
  | zero =>
    have hqD := (vertexBox_subset_vertexBox 0
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right q u))).trans hb
    simp [HasEssentialBoundaries, hqD, probability, (Real.exp_pos _).le]
  | succ n ih =>
    let p := PMF.uniformOfFintype (Height01 D)
    let T (i : ℕ) := {x : Height01 D | ∃ F K, Next x D 0 F K ∧ decrease q u i F K ∧
      ¬ HasEssentialBoundaries q x n F K}
    apply le_trans (probability_pair p (T := {x | ¬ HasEssentialBoundaries q x 1 D 0})
      (U := {x | ∃ i, x ∈ T i}) ?_)
    · have ht (i : ℕ) : probability p (T i) ≤
          B ^ n * Real.exp (-d * u) * Real.exp c * Real.exp (-d * i) := by
        apply le_trans (probability_restart_le (D := D) (decrease q u i)
          (fun x F K => ¬ HasEssentialBoundaries q x n F K)
          (fun F y => ¬ HasEssentialBoundaries q y n F 0)
          (b := B ^ n * Real.exp (-d * (u - i : ℕ))) (by positivity)
          (fun F _ _ _ _ hf hef ha => ih F hf hef _ ha.2.1)
          (fun _ _ _ s _ hx _ hh => shift_failure hh s.even hx))
        apply le_trans (mul_le_mul_of_nonneg_left
          (decrease_bound hc hstep hD he hq hb i) (by positivity))
        rw [mul_assoc, ← Real.exp_add, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hu : (u : ℝ) ≤ ↑(u - i) + (i : ℝ) := by
          exact_mod_cast (show u ≤ u - i + i by omega)
        apply Real.exp_le_exp.mpr
        unfold d
        nlinarith only [mul_le_mul_of_nonneg_left hu hc.le]
      have hfirst : Real.exp (-c * u) ≤ B ^ n * Real.exp (-d * u) := by
        apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hB))
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold d; linarith) (by positivity))
      apply le_trans (add_le_add ((hstep D hD he q u hq hb).trans hfirst)
        (probability_geometric_cover T (fun _ hx => hx) (by positivity) hd ht))
      rw [pow_succ]
      unfold B
      exact le_of_eq (by ring)
    · intro x hx
      apply or_iff_not_imp_left.mpr
      intro hn
      obtain ⟨F, K, s, hF⟩ := not_not.mp hn
      have hw : vertexBox 0 (2 ^ (q + (u - u))) ⊆ F := by
        simpa only [Nat.sub_self, Nat.add_zero] using (show vertexBox 0 (2 ^ q) ⊆ F from hF)
      have H : ∃ i, vertexBox 0 (2 ^ (q + (u - i))) ⊆ F := ⟨u, hw⟩
      refine ⟨Nat.find H, F, K, s, ⟨Nat.find_min' H hw, Nat.find_spec H, ?_⟩,
        fun h => hx ⟨F, K, s, h⟩⟩
      intro hi
      exact Nat.find_min H (by omega)

end SquareIce.RaySpinka.SelectedZero
