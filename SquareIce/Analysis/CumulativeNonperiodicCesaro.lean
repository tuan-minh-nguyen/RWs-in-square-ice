import SquareIce.Analysis.CumulativePhysicalCovarianceRange

set_option pp.fullNames true

/-!
# Direct nonperiodic Cesàro zero mode of cumulative physical cutoffs

This file proves a direct box-Cesàro estimate on the actual augmented
full-plane translation action.  It uses finite covariance range, not a periodic
resolution.  No nonperiodic spectral measure, reversible resolvent formula, or
small-mass response bound is asserted.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter
open Classical

namespace SquareIce.Analysis.CumulativeNonperiodicCesaro

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalCovarianceRange
open SquareIce.Analysis.AugmentedCutoffSpectral

noncomputable section

/-- A finite-range covariance bound for an unnormalized finite sum.  Only the
indices separated by fewer than `R` contribute, and their difference lies in an
integer interval of cardinality at most `2*R+1`. -/
theorem norm_sum_sq_le_of_covarianceRange
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ℤ → E) (n R : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hnorm : ∀ a ∈ Finset.range n, ‖v (a : ℤ)‖ ≤ B)
    (hzero : ∀ a b : ℕ, a ∈ Finset.range n → b ∈ Finset.range n →
      R ≤ ((a : ℤ) - (b : ℤ)).natAbs → re ⟪v (a : ℤ), v (b : ℤ)⟫_ℂ = 0) :
    ‖∑ a ∈ Finset.range n, v (a : ℤ)‖ ^ 2 ≤
      (n : ℝ) * (2 * R + 1 : ℕ) * B ^ 2 := by
  let s := Finset.range n
  let near (a : ℕ) := s.filter fun (b : ℕ) => ((a : ℤ) - (b : ℤ)).natAbs < R
  have hpair (a b : ℕ) (ha : a ∈ s) (hb : b ∈ s) :
      re ⟪v (a : ℤ), v (b : ℤ)⟫_ℂ ≤ B ^ 2 := by
    calc
      re ⟪v (a : ℤ), v (b : ℤ)⟫_ℂ ≤ |re ⟪v (a : ℤ), v (b : ℤ)⟫_ℂ| :=
        le_abs_self _
      _ ≤ ‖⟪v (a : ℤ), v (b : ℤ)⟫_ℂ‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖v (a : ℤ)‖ * ‖v (b : ℤ)‖ := norm_inner_le_norm _ _
      _ ≤ B * B := mul_le_mul (hnorm a ha) (hnorm b hb) (norm_nonneg _) hB
      _ = B ^ 2 := by ring
  have hcard (a : ℕ) : (near a).card ≤ 2 * R + 1 := by
    have hmaps : Set.MapsTo (fun b : ℕ => (a : ℤ) - (b : ℤ)) (near a : Set ℕ)
        (Finset.Icc (-(R : ℤ)) (R : ℤ) : Set ℤ) := by
      intro b hb
      have hb' := (Finset.mem_filter.mp hb).2
      have hbAbs : |(a : ℤ) - (b : ℤ)| < (R : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hb'
      rw [abs_lt] at hbAbs
      exact Finset.mem_Icc.mpr ⟨hbAbs.1.le, hbAbs.2.le⟩
    have hinj : Set.InjOn (fun b : ℕ => (a : ℤ) - (b : ℤ)) (near a : Set ℕ) := by
      intro b₁ _ b₂ _ heq
      have heq' : (b₁ : ℤ) = (b₂ : ℤ) := by linarith
      exact_mod_cast heq'
    calc
      (near a).card ≤ (Finset.Icc (-(R : ℤ)) (R : ℤ)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
      _ = 2 * R + 1 := by simp; omega
  have hrow (a : ℕ) (ha : a ∈ s) :
      (∑ b ∈ s, re ⟪v (a : ℤ), v (b : ℤ)⟫_ℂ) ≤
        (2 * R + 1 : ℕ) * B ^ 2 := by
    have hfar : (∑ b ∈ s.filter (fun (b : ℕ) => ¬((a : ℤ) - (b : ℤ)).natAbs < R),
        re ⟪v (a : ℤ), v (b : ℤ)⟫_ℂ) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      have hb' := Finset.mem_filter.mp hb
      exact hzero a b ha hb'.1 (le_of_not_gt hb'.2)
    calc
      (∑ b ∈ s, re ⟪v (a : ℤ), v (b : ℤ)⟫_ℂ) =
          (∑ b ∈ near a, re ⟪v (a : ℤ), v (b : ℤ)⟫_ℂ) +
            ∑ b ∈ s.filter (fun (b : ℕ) => ¬((a : ℤ) - (b : ℤ)).natAbs < R),
              re ⟪v (a : ℤ), v (b : ℤ)⟫_ℂ := by
            symm
            exact Finset.sum_filter_add_sum_filter_not s _ _
      _ = ∑ b ∈ near a, re ⟪v (a : ℤ), v (b : ℤ)⟫_ℂ := by rw [hfar, add_zero]
      _ ≤ (near a).card • B ^ 2 := by
        apply Finset.sum_le_card_nsmul
        intro b hb
        exact hpair a b ha (Finset.mem_filter.mp hb).1
      _ ≤ (2 * R + 1) • B ^ 2 := by
        exact nsmul_le_nsmul_left (sq_nonneg B) (hcard a)
      _ = (2 * R + 1 : ℕ) * B ^ 2 := by rw [nsmul_eq_mul]
  calc
    ‖∑ a ∈ s, v (a : ℤ)‖ ^ 2 =
        ∑ a ∈ s, ∑ b ∈ s, re ⟪v (a : ℤ), v (b : ℤ)⟫_ℂ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      simp only [sum_inner, inner_sum, map_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _a ∈ s, (2 * R + 1 : ℕ) * B ^ 2 := by
      exact Finset.sum_le_sum hrow
    _ = (n : ℝ) * (2 * R + 1 : ℕ) * B ^ 2 := by
      simp only [s, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

/-- The horizontal Cesàro average at a fixed second lattice coordinate. -/
noncomputable def horizontalCesaroAverage (D : StationaryModel) (V : H D)
    (n : ℕ) (b : ℤ) : H D :=
  ((n : ℂ)⁻¹) • ∑ a ∈ Finset.range n,
    PhaseAugmented.translateLp D 2 ((a : ℤ), b) V

/-- The normalized average over the literal square `[0,n)×[0,n)` in `ℤ²`,
written as an average of horizontal averages. -/
noncomputable def boxCesaroAverage (D : StationaryModel) (V : H D) (n : ℕ) : H D :=
  ((n : ℂ)⁻¹) • ∑ b ∈ Finset.range n,
    horizontalCesaroAverage D V n (b : ℤ)

/-- The nested form is exactly the ordinary inverse-`n²` box sum; no periodic
identification of lattice points has taken place. -/
theorem boxCesaroAverage_eq_normalized_boxSum (D : StationaryModel)
    (V : H D) (n : ℕ) :
    boxCesaroAverage D V n =
      (((n : ℂ) * (n : ℂ))⁻¹) • ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range n,
        PhaseAugmented.translateLp D 2 ((a : ℤ), (b : ℤ)) V := by
  simp only [boxCesaroAverage, horizontalCesaroAverage, Finset.smul_sum,
    smul_smul, mul_inv]

/-- The unnormalized horizontal sum obeys the finite-covariance-range pair
bound at the physical cutoff radius `2^N`. -/
theorem horizontalCesaroAverage_norm_sq_le (D : StationaryModel)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N n : ℕ) (b : ℤ) (hn : 0 < n) :
    ‖horizontalCesaroAverage D (cumulativeObservable D hfinite N) n b‖ ^ 2 ≤
      (((2 * 2 ^ N + 1 : ℕ) : ℝ) / n) *
        ‖cumulativeObservable D hfinite N‖ ^ 2 := by
  let V := cumulativeObservable D hfinite N
  let U : ℤ → H D := fun a => PhaseAugmented.translateLp D 2 (a, b) V
  have hnorm (a : ℕ) (_ha : a ∈ Finset.range n) : ‖U (a : ℤ)‖ ≤ ‖V‖ := by
    exact (PhaseAugmented.norm_translateLp D 2 ((a : ℤ), b) V).le
  have hzero (a c : ℕ) (_ha : a ∈ Finset.range n) (_hc : c ∈ Finset.range n)
      (hfar : 2 ^ N ≤ ((a : ℤ) - (c : ℤ)).natAbs) :
      re ⟪U (a : ℤ), U (c : ℤ)⟫_ℂ = 0 := by
    have hfar' : (2 : ℝ) ^ N ≤
        Components.lInfinityDist ((a : ℤ), b) ((c : ℤ), b) := by
      have hfarR : ((2 ^ N : ℕ) : ℝ) ≤
          ((((a : ℤ) - (c : ℤ)).natAbs : ℕ) : ℝ) := by exact_mod_cast hfar
      simpa [Components.lInfinityDist, Int.natCast_natAbs] using hfarR
    have hz := inner_translate_cumulative_eq_zero_of_lInfinityDist
      S hfinite N hfar'
    change re ⟪PhaseAugmented.translateLp D 2 ((a : ℤ), b) V,
      PhaseAugmented.translateLp D 2 ((c : ℤ), b) V⟫_ℂ = 0
    rw [hz]
    rfl
  have hsum := norm_sum_sq_le_of_covarianceRange U n (2 ^ N) ‖V‖
    (norm_nonneg _) hnorm hzero
  change ‖((n : ℂ)⁻¹) • ∑ a ∈ Finset.range n, U (a : ℤ)‖ ^ 2 ≤ _
  rw [norm_smul, mul_pow]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hninv : ‖(n : ℂ)⁻¹‖ = (n : ℝ)⁻¹ := by simp
  rw [hninv]
  calc
    ((n : ℝ)⁻¹) ^ 2 * ‖∑ a ∈ Finset.range n, U (a : ℤ)‖ ^ 2 ≤
        ((n : ℝ)⁻¹) ^ 2 *
          ((n : ℝ) * (2 * 2 ^ N + 1 : ℕ) * ‖V‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = (((2 * 2 ^ N + 1 : ℕ) : ℝ) / n) * ‖V‖ ^ 2 := by
      field_simp [ne_of_gt hn]

/-- Every horizontal average has a uniform norm bound at a fixed cutoff. -/
theorem horizontalCesaroAverage_norm_le (D : StationaryModel)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N n : ℕ) (b : ℤ) (hn : 0 < n) :
    ‖horizontalCesaroAverage D (cumulativeObservable D hfinite N) n b‖ ≤
      Real.sqrt (((2 * 2 ^ N + 1 : ℕ) : ℝ) / n) *
        ‖cumulativeObservable D hfinite N‖ := by
  have hsquare := horizontalCesaroAverage_norm_sq_le D S hfinite N n b hn
  have hnonneg : 0 ≤ (((2 * 2 ^ N + 1 : ℕ) : ℝ) / n) := by positivity
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hnonneg]
  exact hsquare

/-- **Explicit nonperiodic box-window bound.**  The right side is independent
of the second coordinate and retains the entire cumulative second moment. -/
theorem boxCesaroAverage_norm_le (D : StationaryModel)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) {n : ℕ} (hn : 0 < n) :
    ‖boxCesaroAverage D (cumulativeObservable D hfinite N) n‖ ≤
      Real.sqrt (((2 * 2 ^ N + 1 : ℕ) : ℝ) / n) *
        ‖cumulativeObservable D hfinite N‖ := by
  let V := cumulativeObservable D hfinite N
  let X := Real.sqrt (((2 * 2 ^ N + 1 : ℕ) : ℝ) / n) * ‖V‖
  change ‖((n : ℂ)⁻¹) • ∑ b ∈ Finset.range n,
    horizontalCesaroAverage D V n (b : ℤ)‖ ≤ X
  rw [norm_smul]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hninv : ‖(n : ℂ)⁻¹‖ = (n : ℝ)⁻¹ := by simp
  rw [hninv]
  calc
    (n : ℝ)⁻¹ * ‖∑ b ∈ Finset.range n,
        horizontalCesaroAverage D V n (b : ℤ)‖ ≤
        (n : ℝ)⁻¹ * ∑ b ∈ Finset.range n,
          ‖horizontalCesaroAverage D V n (b : ℤ)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (n : ℝ)⁻¹ * ∑ _b ∈ Finset.range n, X := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact Finset.sum_le_sum fun b _ => horizontalCesaroAverage_norm_le
        D S hfinite N n (b : ℤ) hn
    _ = X := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [ne_of_gt hn]

/-- At every fixed finite physical cutoff, the direct nonperiodic box-Cesàro
zero-mode average tends to zero.  No compatible periodic law is assumed. -/
theorem tendsto_boxCesaroAverage (D : StationaryModel)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) :
    Tendsto (fun n : ℕ => boxCesaroAverage D (cumulativeObservable D hfinite N) n)
      atTop (𝓝 0) := by
  apply squeeze_zero_norm' (f := fun n : ℕ =>
    boxCesaroAverage D (cumulativeObservable D hfinite N) n)
    (a := fun n : ℕ => Real.sqrt (((2 * 2 ^ N + 1 : ℕ) : ℝ) / n) *
      ‖cumulativeObservable D hfinite N‖)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact boxCesaroAverage_norm_le D S hfinite N hn
  · have hdiv : Tendsto (fun n : ℕ => (((2 * 2 ^ N + 1 : ℕ) : ℝ) / n))
        atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hdiv
    have hlim := hsqrt.mul_const ‖cumulativeObservable D hfinite N‖
    simpa using hlim

/-- **Nonperiodic zero-atom elimination.**  A genuinely spatially invariant
cumulative one-copy observable is zero.  This is the zero-frequency statement
on the original translation action, not on a finite quotient. -/
theorem cumulativeObservable_eq_zero_of_translationInvariant (D : StationaryModel)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ)
    (hinv : ∀ z : Lattice, PhaseAugmented.translateLp D 2 z
      (cumulativeObservable D hfinite N) = cumulativeObservable D hfinite N) :
    cumulativeObservable D hfinite N = 0 := by
  let V := cumulativeObservable D hfinite N
  change ∀ z : Lattice, PhaseAugmented.translateLp D 2 z V = V at hinv
  have heq (n : ℕ) (hn : 0 < n) : boxCesaroAverage D V n = V := by
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    simp only [boxCesaroAverage, horizontalCesaroAverage]
    simp_rw [hinv]
    simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hnC]
  have hzero := tendsto_boxCesaroAverage D S hfinite N
  have hconst : Tendsto (fun n : ℕ => boxCesaroAverage D V n) atTop (𝓝 V) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (heq n hn).symm
  exact tendsto_nhds_unique hconst hzero

/-- Evaluated level-zero, sixteen-point-window instance. -/
theorem boxCesaroAverage_levelZero_sixteen_norm_le (D : StationaryModel)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    ‖boxCesaroAverage D (cumulativeObservable D hfinite 0) 16‖ ≤
      Real.sqrt (3 / 16 : ℝ) * ‖cumulativeObservable D hfinite 0‖ := by
  simpa using boxCesaroAverage_norm_le D S hfinite 0 (by norm_num : 0 < 16)

end

end SquareIce.Analysis.CumulativeNonperiodicCesaro

#print axioms SquareIce.Analysis.CumulativeNonperiodicCesaro.norm_sum_sq_le_of_covarianceRange
#print axioms SquareIce.Analysis.CumulativeNonperiodicCesaro.horizontalCesaroAverage
#print axioms SquareIce.Analysis.CumulativeNonperiodicCesaro.boxCesaroAverage
#print axioms SquareIce.Analysis.CumulativeNonperiodicCesaro.boxCesaroAverage_eq_normalized_boxSum
#print axioms SquareIce.Analysis.CumulativeNonperiodicCesaro.horizontalCesaroAverage_norm_sq_le
#print axioms SquareIce.Analysis.CumulativeNonperiodicCesaro.horizontalCesaroAverage_norm_le
#print axioms SquareIce.Analysis.CumulativeNonperiodicCesaro.boxCesaroAverage_norm_le
#print axioms SquareIce.Analysis.CumulativeNonperiodicCesaro.tendsto_boxCesaroAverage
#print axioms SquareIce.Analysis.CumulativeNonperiodicCesaro.cumulativeObservable_eq_zero_of_translationInvariant
#print axioms SquareIce.Analysis.CumulativeNonperiodicCesaro.boxCesaroAverage_levelZero_sixteen_norm_le
