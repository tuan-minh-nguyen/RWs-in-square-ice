import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import SquareIce.Probability.Estimates.Rademacher

/-!
# Finite component bands and their moments

This module formalizes the algebraic/probabilistic part of the cutoff-height
band-moment argument. A finite type `ι` indexes the components which can
contribute at a fixed point, `ρ i` is a component radius, and `a i` is its
component potential at that point. For each frozen geometry the component
signs are the uniform Boolean product of `Rademacher.lean`.

The only outer probability law used below is the uniform law on a nonempty
finite type `Ω`. Thus `𝔼 ω, 𝔼 ε, ...` is the exact joint uniform average on
`Ω × (ι → Bool)`. No geometric tail estimate is asserted: bounds on outer
moments of dyadic energies are explicit hypotheses of the assembly theorem.
-/

open scoped BigOperators Nat
open Finset

namespace SquareIce
namespace BandMoments

open ComponentSigns

variable {Ω ι : Type*}

/-- Components in a finite support whose radii belong to `I`. -/
noncomputable def selected (s : Finset ι) (ρ : ι → ℝ) (I : Set ℝ) : Finset ι := by
  classical
  exact s.filter (fun i ↦ ρ i ∈ I)

@[simp] lemma mem_selected {s : Finset ι} {ρ : ι → ℝ} {I : Set ℝ} {i : ι} :
    i ∈ selected s ρ I ↔ i ∈ s ∧ ρ i ∈ I := by
  classical
  simp [selected]

/-- The signed field obtained by retaining one finite radius band. -/
noncomputable def field (s : Finset ι) (ρ : ι → ℝ) (I : Set ℝ)
    (a : ι → ℝ) (ε : ι → Bool) : ℝ :=
  ComponentSigns.band (selected s ρ I) a ε

/-- Frozen-geometry coefficient energy of a finite radius band. -/
noncomputable def energy (s : Finset ι) (ρ : ι → ℝ) (I : Set ℝ) (a : ι → ℝ) : ℝ :=
  ComponentSigns.energy (selected s ρ I) a

lemma energy_nonneg' (s : Finset ι) (ρ : ι → ℝ) (I : Set ℝ) (a : ι → ℝ) :
    0 ≤ energy s ρ I a := by
  classical
  exact ComponentSigns.energy_nonneg _ _

/-- Conditional centering is exact for every frozen finite geometry. -/
theorem expect_field_zero [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (ρ : ι → ℝ) (I : Set ℝ) (a : ι → ℝ) :
    (𝔼 ε : ι → Bool, field s ρ I a ε) = 0 := by
  classical
  exact ComponentSigns.expect_band_zero _ _

/-- Conditional second moment is exactly the coefficient energy. -/
theorem expect_field_sq [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (ρ : ι → ℝ) (I : Set ℝ) (a : ι → ℝ) :
    (𝔼 ε : ι → Bool, (field s ρ I a ε) ^ 2) = energy s ρ I a := by
  classical
  exact ComponentSigns.expect_band_sq _ _

/-- Conditional Khintchine estimate with the sharp Gaussian even-moment
constant `(2p-1)!!`. -/
theorem expect_field_pow_two_mul_le [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (ρ : ι → ℝ) (I : Set ℝ) (a : ι → ℝ) (p : ℕ) :
    (𝔼 ε : ι → Bool, (field s ρ I a ε) ^ (2 * p)) ≤
      (oddDF p : ℝ) * (energy s ρ I a) ^ p := by
  classical
  exact ComponentSigns.expect_band_pow_two_mul_le _ _ _

lemma abs_pow_two_mul (x : ℝ) (p : ℕ) : |x| ^ (2 * p) = x ^ (2 * p) := by
  rw [← abs_pow]
  exact abs_of_nonneg (Even.pow_nonneg ⟨p, by omega⟩ x)

/-- The same conditional estimate in the absolute-value notation of
`prop:band.moments`. -/
theorem expect_abs_field_pow_two_mul_le [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (ρ : ι → ℝ) (I : Set ℝ) (a : ι → ℝ) (p : ℕ) :
    (𝔼 ε : ι → Bool, |field s ρ I a ε| ^ (2 * p)) ≤
      (oddDF p : ℝ) * (energy s ρ I a) ^ p := by
  simp_rw [abs_pow_two_mul]
  exact expect_field_pow_two_mul_le s ρ I a p

/-- Disjoint bands have exactly zero conditional cross-moment. -/
theorem expect_field_mul_of_disjoint [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (ρ : ι → ℝ) {I J : Set ℝ} (hIJ : Disjoint I J)
    (a : ι → ℝ) :
    (𝔼 ε : ι → Bool, field s ρ I a ε * field s ρ J a ε) = 0 := by
  classical
  apply ComponentSigns.expect_disjoint_bands_mul
  rw [Finset.disjoint_left]
  intro i hiI hiJ
  have hiI' := (mem_selected.mp hiI).2
  have hiJ' := (mem_selected.mp hiJ).2
  exact Set.disjoint_left.mp hIJ hiI' hiJ'

/-- The exceptional first dyadic interval is closed at both ends; all later
intervals are open on the left and closed on the right. -/
def dyadicInterval (j : ℕ) : Set ℝ :=
  if j = 0 then Set.Icc 1 2 else Set.Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))

/-- The paper's band `(R,L]`. -/
def bandInterval (R L : ℝ) : Set ℝ := Set.Ioc R L

/-- The cutoff interval `[1,L]`. -/
def cutoffInterval (L : ℝ) : Set ℝ := Set.Icc 1 L

@[simp] lemma mem_dyadicInterval_zero {r : ℝ} :
    r ∈ dyadicInterval 0 ↔ 1 ≤ r ∧ r ≤ 2 := by
  simp [dyadicInterval]

lemma mem_dyadicInterval_of_ne_zero {j : ℕ} (hj : j ≠ 0) {r : ℝ} :
    r ∈ dyadicInterval j ↔ (2 : ℝ) ^ j < r ∧ r ≤ (2 : ℝ) ^ (j + 1) := by
  simp [dyadicInterval, hj]

/-- Subtracting cutoffs retains exactly `(R,L]`, including at the endpoints. -/
lemma selected_cutoff_sdiff [DecidableEq ι] (s : Finset ι) (ρ : ι → ℝ) {R L : ℝ}
    (hR : 1 ≤ R) :
    selected s ρ (cutoffInterval L) \ selected s ρ (cutoffInterval R) =
      selected s ρ (bandInterval R L) := by
  classical
  ext i
  simp only [Finset.mem_sdiff, mem_selected]
  constructor
  · rintro ⟨⟨his, h1L, hrL⟩, hiR⟩
    refine ⟨his, ?_, hrL⟩
    by_contra hir
    have hi : i ∈ selected s ρ (cutoffInterval R) :=
      mem_selected.mpr ⟨his, h1L, le_of_not_gt hir⟩
    exact hiR (mem_selected.mp hi)
  · rintro ⟨his, hRr, hrL⟩
    refine ⟨⟨his, (hR.trans_lt hRr).le, hrL⟩, ?_⟩
    intro hiRmem
    exact (not_le_of_gt hRr) hiRmem.2.2

/-- Exact cutoff subtraction identity `h_{≤L}-h_{≤R}=ψ_{R,L}` for the
finite signed fields. -/
theorem field_cutoff_sub [DecidableEq ι] (s : Finset ι) (ρ : ι → ℝ)
    (a : ι → ℝ) (ε : ι → Bool) {R L : ℝ} (hR : 1 ≤ R) (hRL : R ≤ L) :
    field s ρ (cutoffInterval L) a ε - field s ρ (cutoffInterval R) a ε =
      field s ρ (bandInterval R L) a ε := by
  classical
  unfold field
  rw [← selected_cutoff_sdiff s ρ hR]
  apply ComponentSigns.band_sdiff
  intro i hi
  have hi' := mem_selected.mp hi
  apply mem_selected.mpr
  exact ⟨hi'.1, hi'.2.1, hi'.2.2.trans hRL⟩

/-- If `|a i| ≤ 2`, a dyadic energy is at most four times its number of
contributing components. -/
lemma energy_le_four_mul_card (s : Finset ι) (ρ : ι → ℝ) (I : Set ℝ)
    (a : ι → ℝ) (ha : ∀ i, |a i| ≤ 2) :
    energy s ρ I a ≤ 4 * (selected s ρ I).card := by
  classical
  unfold energy ComponentSigns.energy
  calc
    (∑ i ∈ selected s ρ I, a i ^ 2) ≤ ∑ _i ∈ selected s ρ I, (4 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hlow : -2 ≤ a i := neg_le_of_abs_le (ha i)
      have hhigh : a i ≤ 2 := le_of_abs_le (ha i)
      nlinarith [sq_nonneg (a i)]
    _ = 4 * (selected s ρ I).card := by simp [mul_comm]

/-- Same-scale count control, in the exact finite form needed for the
`S_j ≤ 4N_{2^j}` reduction. -/
lemma energy_le_four_mul_count (s : Finset ι) (ρ : ι → ℝ) (I : Set ℝ)
    (a : ι → ℝ) (ha : ∀ i, |a i| ≤ 2) (N : ℕ)
    (hN : (selected s ρ I).card ≤ N) :
    energy s ρ I a ≤ 4 * (N : ℝ) := by
  apply (energy_le_four_mul_card s ρ I a ha).trans
  gcongr

end BandMoments
end SquareIce

namespace SquareIce
namespace BandMoments

/-- A finite search bound for dyadic intervals which can meet `[1,L]`. -/
noncomputable def indexBound (L : ℝ) : ℕ := Nat.clog 2 ⌈L⌉₊

lemma indexBound_pos {L : ℝ} (hL : 1 < L) : 0 < indexBound L := by
  apply Nat.clog_pos Nat.one_lt_two
  apply Nat.lt_ceil.mpr
  exact_mod_cast hL

/-- A real radius at least one belongs to exactly one of the dyadic intervals;
we only need the existential covering direction here. -/
lemma exists_mem_dyadicInterval {r : ℝ} (hr : 1 ≤ r) :
    ∃ j, r ∈ dyadicInterval j := by
  by_cases hr2 : r ≤ 2
  · exact ⟨0, mem_dyadicInterval_zero.mpr ⟨hr, hr2⟩⟩
  have hr2' : 2 < r := lt_of_not_ge hr2
  let n : ℕ := ⌈r⌉₊
  let k : ℕ := Nat.clog 2 n
  have hn : 1 < n := by
    apply Nat.lt_ceil.mpr
    norm_num
    linarith
  have hk : 0 < k := Nat.clog_pos Nat.one_lt_two hn
  have hk2 : 2 ≤ k := by
    by_contra hknot
    have hk1 : k = 1 := by omega
    have hpow := Nat.le_pow_clog Nat.one_lt_two n
    change n ≤ 2 ^ k at hpow
    rw [hk1] at hpow
    norm_num at hpow
    have hrle : r ≤ 2 := (Nat.le_ceil r).trans (by exact_mod_cast hpow)
    linarith
  have hj : k - 1 ≠ 0 := by omega
  refine ⟨k - 1, (mem_dyadicInterval_of_ne_zero hj).mpr ⟨?_, ?_⟩⟩
  · have hpNat : 2 ^ (k - 1) < n := by
      simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self Nat.one_lt_two hn
    have hp := Nat.lt_ceil.mp hpNat
    exact_mod_cast hp
  · have huNat : n ≤ 2 ^ k := Nat.le_pow_clog Nat.one_lt_two n
    have hu : r ≤ (2 : ℝ) ^ k := (Nat.le_ceil r).trans (by exact_mod_cast huNat)
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hu

/-- The exact finite set of dyadic indices whose intervals meet `(R,L]`.
The range bound makes finiteness definitional rather than an external input. -/
noncomputable def bandIndices (R L : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (indexBound L)).filter (fun j ↦
    ∃ r, r ∈ dyadicInterval j ∧ r ∈ bandInterval R L)

@[simp] lemma mem_bandIndices {R L : ℝ} {j : ℕ} :
    j ∈ bandIndices R L ↔ j < indexBound L ∧
      ∃ r, r ∈ dyadicInterval j ∧ r ∈ bandInterval R L := by
  classical
  simp [bandIndices]

lemma indexBound_of_mem_bandIndices {L : ℝ} {j : ℕ} {r : ℝ}
    (hL : 1 < L) (hj : r ∈ dyadicInterval j) (hrL : r ≤ L) : j < indexBound L := by
  by_cases hj0 : j = 0
  · subst j
    exact indexBound_pos hL
  · apply (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr
    apply Nat.lt_ceil.mpr
    have hp : (2 : ℝ) ^ j < L :=
      ((mem_dyadicInterval_of_ne_zero hj0).mp hj).1.trans_le hrL
    exact_mod_cast hp

/-- Every component radius in `(R,L]` contributes to one of the constructed
finite dyadic indices. -/
lemma exists_mem_bandIndices {R L r : ℝ} (hR : 1 ≤ R)
    (hr : r ∈ bandInterval R L) :
    ∃ j, j ∈ bandIndices R L ∧ r ∈ dyadicInterval j := by
  obtain ⟨j, hj⟩ := exists_mem_dyadicInterval (hR.trans_lt hr.1).le
  have hL : 1 < L := (hR.trans_lt hr.1).trans_le hr.2
  exact ⟨j, mem_bandIndices.mpr ⟨indexBound_of_mem_bandIndices hL hj hr.2,
    ⟨r, hj, hr⟩⟩, hj⟩

open Classical in
/-- Rewrite coefficient energy as a sum with zero terms outside the band. -/
lemma energy_eq_sum_indicator (s : Finset ι) (ρ : ι → ℝ) (I : Set ℝ)
    (a : ι → ℝ) :
    energy s ρ I a = ∑ i ∈ s, if ρ i ∈ I then a i ^ 2 else 0 := by
  classical
  simp [energy, ComponentSigns.energy, selected, Finset.sum_filter]

/-- Deterministic dyadic energy domination. The sum on the right may count a
component more than once unless the intervals are disjoint; ours are disjoint,
but no disjointness is needed for the inequality. -/
theorem energy_band_le_sum_dyadic [DecidableEq ι] (s : Finset ι) (ρ : ι → ℝ)
    (a : ι → ℝ) {R L : ℝ} (hR : 1 ≤ R) :
    energy s ρ (bandInterval R L) a ≤
      ∑ j ∈ bandIndices R L, energy s ρ (dyadicInterval j) a := by
  classical
  simp_rw [energy_eq_sum_indicator]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hiI : ρ i ∈ bandInterval R L
  · obtain ⟨j, hj, hjd⟩ := exists_mem_bandIndices hR hiI
    calc
      (if ρ i ∈ bandInterval R L then a i ^ 2 else 0) = a i ^ 2 := by simp [hiI]
      _ = (if ρ i ∈ dyadicInterval j then a i ^ 2 else 0) := by simp [hjd]
      _ ≤ ∑ k ∈ bandIndices R L,
          if ρ i ∈ dyadicInterval k then a i ^ 2 else 0 := by
        exact Finset.single_le_sum
          (f := fun k ↦ if ρ i ∈ dyadicInterval k then a i ^ 2 else 0)
          (fun k hk ↦ by positivity) hj
  · simp only [hiI, if_false]
    apply Finset.sum_nonneg
    intro j hj
    positivity

end BandMoments

end SquareIce


namespace SquareIce
namespace BandMoments

/-- The paper's `J(R,L)`, with the ceiling taken as a natural number. -/
noncomputable def bandJ (R L : ℝ) : ℕ :=
  2 + ⌈Real.logb 2 (L / R)⌉₊

lemma radius_lt_two_pow_succ_of_mem_bandIndices {R L : ℝ} {j : ℕ}
    (hj : j ∈ bandIndices R L) : R < (2 : ℝ) ^ (j + 1) := by
  obtain ⟨r, hrd, hr⟩ := (mem_bandIndices.mp hj).2
  by_cases hj0 : j = 0
  · subst j
    have hr2 := (mem_dyadicInterval_zero.mp hrd).2
    norm_num
    exact hr.1.trans_le hr2
  · exact hr.1.trans_le ((mem_dyadicInterval_of_ne_zero hj0).mp hrd).2

lemma two_pow_lt_of_mem_bandIndices {R L : ℝ} {j : ℕ} (hR : 1 ≤ R)
    (hj : j ∈ bandIndices R L) : (2 : ℝ) ^ j < L := by
  obtain ⟨r, hrd, hr⟩ := (mem_bandIndices.mp hj).2
  by_cases hj0 : j = 0
  · subst j
    norm_num
    exact (hR.trans_lt hr.1).trans_le hr.2
  · exact ((mem_dyadicInterval_of_ne_zero hj0).mp hrd).1.trans_le hr.2

/-- Logarithmic bound on the distance from any intersecting index to the
least intersecting index. -/
lemma mem_bandIndices_le_min_add_ceil {R L : ℝ} (hR : 1 ≤ R) {j : ℕ}
    (hj : j ∈ bandIndices R L) (hA : (bandIndices R L).Nonempty) :
    j ≤ (bandIndices R L).min' hA + ⌈Real.logb 2 (L / R)⌉₊ := by
  classical
  let A := bandIndices R L
  let m := A.min' hA
  have hm : m ∈ A := A.min'_mem hA
  have hmj : m ≤ j := A.min'_le j hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmj
  by_cases hd : d = 0
  · simp [m, A, hd]
  have hmLower : R < (2 : ℝ) ^ (m + 1) :=
    radius_lt_two_pow_succ_of_mem_bandIndices hm
  have hjUpper : (2 : ℝ) ^ (m + d) < L :=
    two_pow_lt_of_mem_bandIndices hR hj
  have hRpos : 0 < R := by linarith
  have hApos : 0 < (2 : ℝ) ^ (m + 1) := by positivity
  have hBpos : 0 < (2 : ℝ) ^ (d - 1) := by positivity
  have hexp : m + d = (m + 1) + (d - 1) := by omega
  have hmul : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (d - 1) < L := by
    rw [← pow_add, ← hexp]
    exact hjUpper
  have hRB : R * (2 : ℝ) ^ (d - 1) < (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (d - 1) := by
    exact mul_lt_mul_of_pos_right hmLower hBpos
  have hRL : R * (2 : ℝ) ^ (d - 1) < L := hRB.trans hmul
  have hratio : (2 : ℝ) ^ (d - 1) < L / R := by
    apply (lt_div_iff₀ hRpos).mpr
    nlinarith
  have hlog := Real.logb_lt_logb (b := 2) (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ (d - 1)) hratio
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have hdpos : 1 ≤ d := by omega
  rw [Nat.cast_sub hdpos, Nat.cast_one] at hlog
  have hqceil : Real.logb 2 (L / R) ≤
      (⌈Real.logb 2 (L / R)⌉₊ : ℝ) := Nat.le_ceil _
  have hdlt : (d : ℝ) < (⌈Real.logb 2 (L / R)⌉₊ : ℝ) + 1 := by
    linarith
  have hdle : d ≤ ⌈Real.logb 2 (L / R)⌉₊ := by
    have : d < ⌈Real.logb 2 (L / R)⌉₊ + 1 := by exact_mod_cast hdlt
    omega
  exact Nat.add_le_add_left hdle m

/-- Stronger than the paper's stated count: at most `K+1` dyadic intervals
meet `(R,L]`, where `K=ceil(log₂(L/R))`. -/
theorem card_bandIndices_le_succ_ceil {R L : ℝ} (hR : 1 ≤ R) :
    (bandIndices R L).card ≤ 1 + ⌈Real.logb 2 (L / R)⌉₊ := by
  classical
  by_cases hA : (bandIndices R L).Nonempty
  · let A := bandIndices R L
    let m := A.min' hA
    have hsub : A ⊆ Finset.Icc m (m + ⌈Real.logb 2 (L / R)⌉₊) := by
      intro j hj
      simp only [Finset.mem_Icc]
      exact ⟨A.min'_le j hj, mem_bandIndices_le_min_add_ceil hR hj hA⟩
    calc
      A.card ≤ (Finset.Icc m (m + ⌈Real.logb 2 (L / R)⌉₊)).card :=
        Finset.card_le_card hsub
      _ = 1 + ⌈Real.logb 2 (L / R)⌉₊ := by
        simp only [Nat.card_Icc]
        omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp

/-- The exact index-cardinality bound used in `prop:band.moments`. -/
theorem card_bandIndices_le_bandJ {R L : ℝ} (hR : 1 ≤ R) :
    (bandIndices R L).card ≤ bandJ R L := by
  unfold bandJ
  have h := card_bandIndices_le_succ_ceil (R := R) (L := L) hR
  omega

end BandMoments
end SquareIce


namespace SquareIce
namespace BandMoments

/-- The logarithmic cutoff count in the proof of `prop:band.moments`. -/
noncomputable def cutoffJ (L : ℝ) : ℕ :=
  2 + ⌈Real.logb 2 L⌉₊

/-- Finite dyadic index set meeting the cutoff interval `[1,L]`. The extra
one in the range is necessary at `L=1`. -/
noncomputable def cutoffIndices (L : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (indexBound L + 1)).filter (fun j ↦
    ∃ r, r ∈ dyadicInterval j ∧ r ∈ cutoffInterval L)

@[simp] lemma mem_cutoffIndices {L : ℝ} {j : ℕ} :
    j ∈ cutoffIndices L ↔ j < indexBound L + 1 ∧
      ∃ r, r ∈ dyadicInterval j ∧ r ∈ cutoffInterval L := by
  classical
  simp [cutoffIndices]

lemma exists_mem_cutoffIndices {L r : ℝ} (hr : r ∈ cutoffInterval L) :
    ∃ j, j ∈ cutoffIndices L ∧ r ∈ dyadicInterval j := by
  obtain ⟨j, hj⟩ := exists_mem_dyadicInterval hr.1
  have hjbound : j < indexBound L + 1 := by
    by_cases hj0 : j = 0
    · omega
    · have hji : j < indexBound L := by
        apply (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr
        apply Nat.lt_ceil.mpr
        have hp : (2 : ℝ) ^ j < L :=
          ((mem_dyadicInterval_of_ne_zero hj0).mp hj).1.trans_le hr.2
        exact_mod_cast hp
      omega
  exact ⟨j, mem_cutoffIndices.mpr ⟨hjbound, ⟨r, hj, hr⟩⟩, hj⟩

lemma two_pow_le_of_mem_cutoffIndices {L : ℝ} {j : ℕ}
    (hj : j ∈ cutoffIndices L) : (2 : ℝ) ^ j ≤ L := by
  obtain ⟨r, hrd, hr⟩ := (mem_cutoffIndices.mp hj).2
  by_cases hj0 : j = 0
  · subst j
    norm_num
    exact hr.1.trans hr.2
  · exact ((mem_dyadicInterval_of_ne_zero hj0).mp hrd).1.le.trans hr.2

lemma mem_cutoffIndices_le_ceil {L : ℝ} (hL : 1 ≤ L) {j : ℕ}
    (hj : j ∈ cutoffIndices L) : j ≤ ⌈Real.logb 2 L⌉₊ := by
  have hp := two_pow_le_of_mem_cutoffIndices hj
  have hlog := (Real.logb_le_logb (b := 2) (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ j) (by linarith : (0 : ℝ) < L)).mpr hp
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have hceil : (j : ℝ) ≤ (⌈Real.logb 2 L⌉₊ : ℝ) := hlog.trans (Nat.le_ceil _)
  exact_mod_cast hceil

/-- At most `ceil(log₂ L)+1` dyadic intervals meet `[1,L]`. -/
theorem card_cutoffIndices_le_succ_ceil {L : ℝ} (hL : 1 ≤ L) :
    (cutoffIndices L).card ≤ 1 + ⌈Real.logb 2 L⌉₊ := by
  classical
  have hsub : cutoffIndices L ⊆ Finset.Icc 0 ⌈Real.logb 2 L⌉₊ := by
    intro j hj
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, mem_cutoffIndices_le_ceil hL hj⟩
  calc
    (cutoffIndices L).card ≤ (Finset.Icc 0 ⌈Real.logb 2 L⌉₊).card :=
      Finset.card_le_card hsub
    _ = 1 + ⌈Real.logb 2 L⌉₊ := by simp only [Nat.card_Icc]; omega

/-- The exact cutoff-index bound used in the paper's proof. -/
theorem card_cutoffIndices_le_cutoffJ {L : ℝ} (hL : 1 ≤ L) :
    (cutoffIndices L).card ≤ cutoffJ L := by
  unfold cutoffJ
  have h := card_cutoffIndices_le_succ_ceil hL
  omega

/-- Deterministic dyadic energy domination for the cutoff. -/
theorem energy_cutoff_le_sum_dyadic [DecidableEq ι] (s : Finset ι) (ρ : ι → ℝ)
    (a : ι → ℝ) (L : ℝ) :
    energy s ρ (cutoffInterval L) a ≤
      ∑ j ∈ cutoffIndices L, energy s ρ (dyadicInterval j) a := by
  classical
  simp_rw [energy_eq_sum_indicator]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hiI : ρ i ∈ cutoffInterval L
  · obtain ⟨j, hj, hjd⟩ := exists_mem_cutoffIndices hiI
    calc
      (if ρ i ∈ cutoffInterval L then a i ^ 2 else 0) = a i ^ 2 := by simp [hiI]
      _ = (if ρ i ∈ dyadicInterval j then a i ^ 2 else 0) := by simp [hjd]
      _ ≤ ∑ k ∈ cutoffIndices L,
          if ρ i ∈ dyadicInterval k then a i ^ 2 else 0 := by
        exact Finset.single_le_sum
          (f := fun k ↦ if ρ i ∈ dyadicInterval k then a i ^ 2 else 0)
          (fun k hk ↦ by positivity) hj
  · simp only [hiI, if_false]
    apply Finset.sum_nonneg
    intro j hj
    positivity

end BandMoments
end SquareIce


namespace SquareIce
namespace BandMoments

open ComponentSigns

/-- **Finite outer moment assembly.** The outer law is uniform on the nonempty
finite type `Ω`; conditional on each `ω`, the signs are independent fair Boolean
signs. The hypothesis `hdyadic` is the exact remaining geometric/tail input,
not a proved assertion about square ice. -/
theorem joint_moment_le_of_dyadic_energy_cover
    [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    (s : Ω → Finset ι) (ρ : Ω → ι → ℝ) (a : Ω → ι → ℝ)
    (I : Set ℝ) (J : Finset ℕ) (p : ℕ) (hp : 1 ≤ p) (C : ℝ)
    (hcover : ∀ ω, energy (s ω) (ρ ω) I (a ω) ≤
      ∑ j ∈ J, energy (s ω) (ρ ω) (dyadicInterval j) (a ω))
    (_hC : 0 ≤ C)
    (hdyadic : ∀ j, (𝔼 ω : Ω,
      (energy (s ω) (ρ ω) (dyadicInterval j) (a ω)) ^ p) ≤ C) :
    (𝔼 ω : Ω, 𝔼 ε : ι → Bool,
      |field (s ω) (ρ ω) I (a ω) ε| ^ (2 * p)) ≤
        (oddDF p : ℝ) * C * (J.card : ℝ) ^ p := by
  classical
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hodd : (0 : ℝ) ≤ (oddDF (q + 1) : ℝ) := by positivity
  have hcard : (0 : ℝ) ≤ (J.card : ℝ) ^ q := by positivity
  have hcond (ω : Ω) :
      (𝔼 ε : ι → Bool,
        |field (s ω) (ρ ω) I (a ω) ε| ^ (2 * (q + 1))) ≤
        ((oddDF (q + 1) : ℝ) * (J.card : ℝ) ^ q) *
          ∑ j ∈ J, (energy (s ω) (ρ ω) (dyadicInterval j) (a ω)) ^ (q + 1) := by
    calc
      (𝔼 ε : ι → Bool,
        |field (s ω) (ρ ω) I (a ω) ε| ^ (2 * (q + 1))) ≤
          (oddDF (q + 1) : ℝ) *
            (energy (s ω) (ρ ω) I (a ω)) ^ (q + 1) :=
        expect_abs_field_pow_two_mul_le _ _ _ _ _
      _ ≤ (oddDF (q + 1) : ℝ) *
          (∑ j ∈ J, energy (s ω) (ρ ω) (dyadicInterval j) (a ω)) ^ (q + 1) := by
        apply mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (energy_nonneg' _ _ _ _) (hcover ω) (q + 1)) hodd
      _ ≤ ((oddDF (q + 1) : ℝ) * (J.card : ℝ) ^ q) *
          ∑ j ∈ J, (energy (s ω) (ρ ω) (dyadicInterval j) (a ω)) ^ (q + 1) := by
        have hpow := pow_sum_le_card_mul_sum_pow
          (s := J) (f := fun j ↦ energy (s ω) (ρ ω) (dyadicInterval j) (a ω))
          (fun j hj ↦ energy_nonneg' _ _ _ _) q
        nlinarith
  calc
    (𝔼 ω : Ω, 𝔼 ε : ι → Bool,
      |field (s ω) (ρ ω) I (a ω) ε| ^ (2 * (q + 1))) ≤
        𝔼 ω : Ω, ((oddDF (q + 1) : ℝ) * (J.card : ℝ) ^ q) *
          ∑ j ∈ J, (energy (s ω) (ρ ω) (dyadicInterval j) (a ω)) ^ (q + 1) := by
      exact Finset.expect_le_expect (fun ω hω ↦ hcond ω)
    _ = ((oddDF (q + 1) : ℝ) * (J.card : ℝ) ^ q) *
        ∑ j ∈ J, 𝔼 ω : Ω,
          (energy (s ω) (ρ ω) (dyadicInterval j) (a ω)) ^ (q + 1) := by
      rw [← Finset.mul_expect, Finset.expect_sum_comm]
    _ ≤ ((oddDF (q + 1) : ℝ) * (J.card : ℝ) ^ q) *
        ∑ _j ∈ J, C := by
      apply mul_le_mul_of_nonneg_left
      · exact Finset.sum_le_sum (fun j hj ↦ hdyadic j)
      · positivity
    _ = (oddDF (q + 1) : ℝ) * C * (J.card : ℝ) ^ (q + 1) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [pow_succ]
      nlinarith

/-- Finite version of the full band point-moment estimate. Its only external
probabilistic input is the displayed uniform bound on dyadic energy moments. -/
theorem band_point_moment_le
    [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    (s : Ω → Finset ι) (ρ : Ω → ι → ℝ) (a : Ω → ι → ℝ)
    {R L : ℝ} (hR : 1 ≤ R) (p : ℕ) (hp : 1 ≤ p) (C : ℝ) (hC : 0 ≤ C)
    (hdyadic : ∀ j, (𝔼 ω : Ω,
      (energy (s ω) (ρ ω) (dyadicInterval j) (a ω)) ^ p) ≤ C) :
    (𝔼 ω : Ω, 𝔼 ε : ι → Bool,
      |field (s ω) (ρ ω) (bandInterval R L) (a ω) ε| ^ (2 * p)) ≤
        (oddDF p : ℝ) * C * (bandJ R L : ℝ) ^ p := by
  have hjoint := joint_moment_le_of_dyadic_energy_cover s ρ a
    (bandInterval R L) (bandIndices R L) p hp C
    (fun ω ↦ energy_band_le_sum_dyadic (s ω) (ρ ω) (a ω) hR) hC hdyadic
  calc
    (𝔼 ω : Ω, 𝔼 ε : ι → Bool,
      |field (s ω) (ρ ω) (bandInterval R L) (a ω) ε| ^ (2 * p)) ≤
        (oddDF p : ℝ) * C * ((bandIndices R L).card : ℝ) ^ p := hjoint
    _ ≤ (oddDF p : ℝ) * C * (bandJ R L : ℝ) ^ p := by
      apply mul_le_mul_of_nonneg_left
      · apply pow_le_pow_left₀
        · positivity
        · exact_mod_cast card_bandIndices_le_bandJ (R := R) (L := L) hR
      · positivity

/-- Finite version of the cutoff point-moment estimate, retaining the paper's
base-two logarithm and ceiling before final constant absorption. -/
theorem cutoff_point_moment_le
    [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    (s : Ω → Finset ι) (ρ : Ω → ι → ℝ) (a : Ω → ι → ℝ)
    {L : ℝ} (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p) (C : ℝ) (hC : 0 ≤ C)
    (hdyadic : ∀ j, (𝔼 ω : Ω,
      (energy (s ω) (ρ ω) (dyadicInterval j) (a ω)) ^ p) ≤ C) :
    (𝔼 ω : Ω, 𝔼 ε : ι → Bool,
      |field (s ω) (ρ ω) (cutoffInterval L) (a ω) ε| ^ (2 * p)) ≤
        (oddDF p : ℝ) * C * (cutoffJ L : ℝ) ^ p := by
  have hjoint := joint_moment_le_of_dyadic_energy_cover s ρ a
    (cutoffInterval L) (cutoffIndices L) p hp C
    (fun ω ↦ energy_cutoff_le_sum_dyadic (s ω) (ρ ω) (a ω) L) hC hdyadic
  calc
    (𝔼 ω : Ω, 𝔼 ε : ι → Bool,
      |field (s ω) (ρ ω) (cutoffInterval L) (a ω) ε| ^ (2 * p)) ≤
        (oddDF p : ℝ) * C * ((cutoffIndices L).card : ℝ) ^ p := hjoint
    _ ≤ (oddDF p : ℝ) * C * (cutoffJ L : ℝ) ^ p := by
      apply mul_le_mul_of_nonneg_left
      · apply pow_le_pow_left₀
        · positivity
        · exact_mod_cast card_cutoffIndices_le_cutoffJ hL
      · positivity

end BandMoments
end SquareIce


namespace SquareIce
namespace BandMoments

open ComponentSigns

/-- An explicit universal conversion factor from the base-two ceiling count
to the natural-logarithm scale `1 + log(2+L)`. -/
noncomputable def cutoffLogFactor : ℝ := 3 * (1 + (Real.log 2)⁻¹)

lemma one_add_logb_le_natural {L : ℝ} (hL : 1 ≤ L) :
    1 + Real.logb 2 L ≤
      (1 + (Real.log 2)⁻¹) * (1 + Real.log (2 + L)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 < L := by linarith
  have hln : Real.log L ≤ Real.log (2 + L) :=
    Real.log_le_log hL0 (by linarith)
  have hq : Real.logb 2 L ≤ (Real.log 2)⁻¹ * Real.log (2 + L) := by
    rw [Real.logb]
    calc
      Real.log L / Real.log 2 ≤ Real.log (2 + L) / Real.log 2 :=
        div_le_div_of_nonneg_right hln hlog2.le
      _ = (Real.log 2)⁻¹ * Real.log (2 + L) := by ring
  have hlognonneg : 0 ≤ Real.log (2 + L) := Real.log_nonneg (by linarith)
  have hB : 1 ≤ 1 + Real.log (2 + L) := by linarith
  have hq' : Real.logb 2 L ≤
      (Real.log 2)⁻¹ * (1 + Real.log (2 + L)) := by
    exact hq.trans (mul_le_mul_of_nonneg_left (by linarith)
      (inv_nonneg.mpr hlog2.le))
  calc
    1 + Real.logb 2 L ≤
        (1 + Real.log (2 + L)) +
          (Real.log 2)⁻¹ * (1 + Real.log (2 + L)) :=
      add_le_add hB hq'
    _ = (1 + (Real.log 2)⁻¹) * (1 + Real.log (2 + L)) := by ring

/-- Explicit logarithm/ceiling comparison for every `L ≥ 1`. -/
theorem cutoffJ_le_factor_mul {L : ℝ} (hL : 1 ≤ L) :
    (cutoffJ L : ℝ) ≤ cutoffLogFactor * (1 + Real.log (2 + L)) := by
  have hq : 0 ≤ Real.logb 2 L :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hL
  have hceil : (⌈Real.logb 2 L⌉₊ : ℝ) ≤ Real.logb 2 L + 1 :=
    (Nat.ceil_lt_add_one hq).le
  have hbase := one_add_logb_le_natural hL
  calc
    (cutoffJ L : ℝ) = 2 + (⌈Real.logb 2 L⌉₊ : ℝ) := by
      norm_num [cutoffJ]
    _ ≤ 3 * (1 + Real.logb 2 L) := by nlinarith
    _ ≤ 3 * ((1 + (Real.log 2)⁻¹) * (1 + Real.log (2 + L))) :=
      mul_le_mul_of_nonneg_left hbase (by norm_num)
    _ = cutoffLogFactor * (1 + Real.log (2 + L)) := by
      simp only [cutoffLogFactor, mul_assoc]

/-- The complete finite cutoff estimate in the paper's
`(1+log(2+L))^p` normalization, with an explicit constant. -/
theorem cutoff_point_moment_le_natural_log
    [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    (s : Ω → Finset ι) (ρ : Ω → ι → ℝ) (a : Ω → ι → ℝ)
    {L : ℝ} (hL : 1 ≤ L) (p : ℕ) (hp : 1 ≤ p) (C : ℝ) (hC : 0 ≤ C)
    (hdyadic : ∀ j, (𝔼 ω : Ω,
      (energy (s ω) (ρ ω) (dyadicInterval j) (a ω)) ^ p) ≤ C) :
    (𝔼 ω : Ω, 𝔼 ε : ι → Bool,
      |field (s ω) (ρ ω) (cutoffInterval L) (a ω) ε| ^ (2 * p)) ≤
        ((oddDF p : ℝ) * C * cutoffLogFactor ^ p) *
          (1 + Real.log (2 + L)) ^ p := by
  calc
    (𝔼 ω : Ω, 𝔼 ε : ι → Bool,
      |field (s ω) (ρ ω) (cutoffInterval L) (a ω) ε| ^ (2 * p)) ≤
        (oddDF p : ℝ) * C * (cutoffJ L : ℝ) ^ p :=
      cutoff_point_moment_le s ρ a hL p hp C hC hdyadic
    _ ≤ (oddDF p : ℝ) * C *
        (cutoffLogFactor * (1 + Real.log (2 + L))) ^ p := by
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_left₀ (by positivity) (cutoffJ_le_factor_mul hL) p
      · positivity
    _ = ((oddDF p : ℝ) * C * cutoffLogFactor ^ p) *
        (1 + Real.log (2 + L)) ^ p := by
      rw [mul_pow]
      ring

/-- Reduce the external dyadic-energy moment bound to a same-scale count
moment bound. This theorem proves the algebraic reduction only; uniform tail
or moment estimates for `N` remain the caller's input. -/
theorem dyadic_energy_expect_pow_le_count
    [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    (s : Ω → Finset ι) (ρ : Ω → ι → ℝ) (a : Ω → ι → ℝ)
    (N : Ω → ℕ → ℕ) (ha : ∀ ω i, |a ω i| ≤ 2)
    (hN : ∀ ω j, (selected (s ω) (ρ ω) (dyadicInterval j)).card ≤ N ω j)
    (j p : ℕ) :
    (𝔼 ω : Ω, (energy (s ω) (ρ ω) (dyadicInterval j) (a ω)) ^ p) ≤
      (4 : ℝ) ^ p * (𝔼 ω : Ω, (N ω j : ℝ) ^ p) := by
  calc
    (𝔼 ω : Ω, (energy (s ω) (ρ ω) (dyadicInterval j) (a ω)) ^ p) ≤
        𝔼 ω : Ω, (4 * (N ω j : ℝ)) ^ p := by
      apply Finset.expect_le_expect
      intro ω hω
      exact pow_le_pow_left₀ (energy_nonneg' _ _ _ _)
        (energy_le_four_mul_count (s ω) (ρ ω) (dyadicInterval j) (a ω)
          (ha ω) (N ω j) (hN ω j)) p
    _ = 𝔼 ω : Ω, (4 : ℝ) ^ p * (N ω j : ℝ) ^ p := by
      apply Finset.expect_congr rfl
      intro ω hω
      rw [mul_pow]
    _ = (4 : ℝ) ^ p * (𝔼 ω : Ω, (N ω j : ℝ) ^ p) := by
      rw [Finset.mul_expect]

end BandMoments
end SquareIce
