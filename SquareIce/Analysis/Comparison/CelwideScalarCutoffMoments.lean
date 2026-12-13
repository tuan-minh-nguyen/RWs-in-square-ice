import SquareIce.Analysis.Comparison.CelwideScalarTrial

/-!
# Cutoff-gradient estimates for the scalar comparison trial fields

This module adds the inverse-width first-difference estimate for the explicit
plateau cutoff and substitutes it into the exact full-lattice product rules.
It deliberately makes no uniform second-difference claim for the kinked ramp.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory

namespace SquareIce.Analysis.O3CelwideScalarCutoffMoments

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2StationaryComparison
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.Analysis.O3CelwideScalarTrial

noncomputable section

/-- First differences of the ramp retain the inverse-width scale. -/
lemma abs_plateauRamp_succ_sub_le {a d : ℕ} (ha : 0 < a) :
    |plateauRamp a (d + 1) - plateauRamp a d| ≤ (1 : ℝ) / a := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hnat : (d + 1 - 2 : ℕ) = d - 2 ∨ (d + 1 - 2 : ℕ) = (d - 2) + 1 := by omega
  have hc : |(((d + 1 - 2 : ℕ) : ℝ) - ((d - 2 : ℕ) : ℝ))| ≤ 1 := by
    rcases hnat with h | h
    · rw [h, sub_self, abs_zero]
      exact zero_le_one
    · rw [h, Nat.cast_add, Nat.cast_one]
      simp
  have hdiff : |(((d + 1 - 2 : ℕ) : ℝ) / a - ((d - 2 : ℕ) : ℝ) / a)| ≤
      (1 : ℝ) / a := by
    rw [← sub_div, abs_div, abs_of_pos haR]
    exact div_le_div_of_nonneg_right hc haR.le
  calc
    _ ≤ |(((d + 1 - 2 : ℕ) : ℝ) / a - ((d - 2 : ℕ) : ℝ) / a)| := by
      have hm := abs_min_sub_min_le_max (1 : ℝ) (((d + 1 - 2 : ℕ) : ℝ) / a)
        1 (((d - 2 : ℕ) : ℝ) / a)
      have heq : max |(1 : ℝ) - 1|
          |(((d + 1 - 2 : ℕ) : ℝ) / a - ((d - 2 : ℕ) : ℝ) / a)| =
          |(((d + 1 - 2 : ℕ) : ℝ) / a - ((d - 2 : ℕ) : ℝ) / a)| := by
        rw [sub_self, abs_zero]
        exact max_eq_right (abs_nonneg _)
      rw [heq] at hm
      exact hm
    _ ≤ _ := hdiff

lemma abs_plateauRamp_sub_le_of_adjacent {a d e : ℕ} (ha : 0 < a)
    (hde : d ≤ e + 1) (hed : e ≤ d + 1) :
    |plateauRamp a d - plateauRamp a e| ≤ (1 : ℝ) / a := by
  by_cases h : d = e
  · subst e; simp
  by_cases hd : d = e + 1
  · subst d
    exact abs_plateauRamp_succ_sub_le ha
  have he : e = d + 1 := by omega
  subst e
  rw [abs_sub_comm]
  exact abs_plateauRamp_succ_sub_le ha

lemma abs_axisPlateauCutoff_succ_sub_le_nat {L a i : ℕ} (ha : 0 < a)
    (hi : i < L) :
    |axisPlateauCutoff L a (i + 1) - axisPlateauCutoff L a i| ≤ (1 : ℝ) / a := by
  have hi0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
  have hi1 : (0 : ℤ) ≤ ((i + 1 : ℕ) : ℤ) := Int.natCast_nonneg (i + 1)
  have hiL : (i : ℤ) ≤ (L : ℤ) := by exact_mod_cast hi.le
  have hi1L : ((i + 1 : ℕ) : ℤ) ≤ (L : ℤ) := by exact_mod_cast hi
  unfold axisPlateauCutoff
  rw [if_pos ⟨hi1, hi1L⟩, if_pos ⟨hi0, hiL⟩]
  change |plateauRamp a (min (i + 1) (L - (i + 1))) -
    plateauRamp a (min i (L - i))| ≤ (1 : ℝ) / a
  apply abs_plateauRamp_sub_le_of_adjacent ha <;> omega


lemma abs_axisPlateauCutoff_succ_sub_le (L a : ℕ) {z : ℤ} (ha : 0 < a) :
    |axisPlateauCutoff L a (z + 1) - axisPlateauCutoff L a z| ≤ (1 : ℝ) / a := by
  by_cases hcur : 0 ≤ z ∧ z ≤ (L : ℤ)
  · by_cases hnext : 0 ≤ z + 1 ∧ z + 1 ≤ (L : ℤ)
    · have hi : z.toNat < L := by omega
      have hn := abs_axisPlateauCutoff_succ_sub_le_nat (L := L) (a := a)
        (i := z.toNat) ha hi
      have hz : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg hcur.1).symm
      have hz1 : z + 1 = ((z.toNat + 1 : ℕ) : ℤ) := by omega
      rw [hz1]
      conv_lhs => rw [hz]
      exact hn
    · have hz : z = (L : ℤ) := by omega
      subst z
      simp [axisPlateauCutoff, plateauRamp_eq_zero_of_le_two]
  · by_cases hnext : 0 ≤ z + 1 ∧ z + 1 ≤ (L : ℤ)
    · have hz : z = -1 := by omega
      subst z
      simp [axisPlateauCutoff, plateauRamp_eq_zero_of_le_two]
    · rw [show axisPlateauCutoff L a (z + 1) = 0 from if_neg hnext,
        show axisPlateauCutoff L a z = 0 from if_neg hcur, sub_self, abs_zero]
      positivity

/-- The first full-lattice gradient estimate for the actual cutoff. -/
lemma abs_latticePlateauCutoff_forwardDifference_le (U : Rect) {a : ℕ}
    (ha : 0 < a) (i : Fin 2) (z : Lattice) :
    |forwardDifference i (latticePlateauCutoff U a) z| ≤ (1 : ℝ) / a := by
  have haR : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
  fin_cases i
  · have hx := abs_axisPlateauCutoff_succ_sub_le U.m a (z := z.1) ha
    have hy0 := axisPlateauCutoff_nonneg U.n a z.2
    have hy1 := axisPlateauCutoff_le_one U.n a z.2
    have hy : |axisPlateauCutoff U.n a z.2| ≤ 1 := by
      rw [abs_of_nonneg hy0]; exact hy1
    change |latticePlateauCutoff U a (z + (1, 0)) - latticePlateauCutoff U a z| ≤ _
    simp only [latticePlateauCutoff, Prod.fst_add, Prod.snd_add]
    calc
      _ = |axisPlateauCutoff U.m a (z.1 + 1) - axisPlateauCutoff U.m a z.1| *
          |axisPlateauCutoff U.n a z.2| := by
        rw [show axisPlateauCutoff U.m a (z.1 + 1) * axisPlateauCutoff U.n a (z.2 + 0) -
            axisPlateauCutoff U.m a z.1 * axisPlateauCutoff U.n a z.2 =
          (axisPlateauCutoff U.m a (z.1 + 1) - axisPlateauCutoff U.m a z.1) *
            axisPlateauCutoff U.n a z.2 by simp; ring, abs_mul]
      _ ≤ (1 / (a : ℝ)) * 1 :=
        mul_le_mul hx hy (abs_nonneg _) haR
      _ = _ := by ring
  · have hy := abs_axisPlateauCutoff_succ_sub_le U.n a (z := z.2) ha
    have hx0 := axisPlateauCutoff_nonneg U.m a z.1
    have hx1 := axisPlateauCutoff_le_one U.m a z.1
    have hx : |axisPlateauCutoff U.m a z.1| ≤ 1 := by
      rw [abs_of_nonneg hx0]; exact hx1
    change |latticePlateauCutoff U a (z + (0, 1)) - latticePlateauCutoff U a z| ≤ _
    simp only [latticePlateauCutoff, Prod.fst_add, Prod.snd_add]
    calc
      _ = |axisPlateauCutoff U.m a z.1| *
          |axisPlateauCutoff U.n a (z.2 + 1) - axisPlateauCutoff U.n a z.2| := by
        rw [show axisPlateauCutoff U.m a (z.1 + 0) * axisPlateauCutoff U.n a (z.2 + 1) -
            axisPlateauCutoff U.m a z.1 * axisPlateauCutoff U.n a z.2 =
          axisPlateauCutoff U.m a z.1 *
            (axisPlateauCutoff U.n a (z.2 + 1) - axisPlateauCutoff U.n a z.2) by
          simp; ring, abs_mul]
      _ ≤ 1 * (1 / (a : ℝ)) :=
        mul_le_mul hx hy (abs_nonneg _) (by norm_num)
      _ = _ := by ring

/-- The same estimate on the literal positive edges of `Rect`. -/
lemma abs_gradient_latticePlateauCutoff_le (U : Rect) {a : ℕ} (ha : 0 < a)
    (e : Edge U) :
    |gradient U (restrictVertex U (latticePlateauCutoff U a)) e| ≤ (1 : ℝ) / a := by
  cases e with
  | inl e =>
      have h := abs_latticePlateauCutoff_forwardDifference_le U ha 0
        (e.1.val, e.2.val)
      have hs : (e.1.succ.val : ℤ) = e.1.val + 1 := by simp
      have hc : (e.1.castSucc.val : ℤ) = e.1.val := rfl
      simpa only [gradient_h, restrictVertex, forwardDifference, step_zero,
        Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Nat.cast_add, Nat.cast_one,
        hs, hc, add_zero] using h
  | inr e =>
      have h := abs_latticePlateauCutoff_forwardDifference_le U ha 1
        (e.1.val, e.2.val)
      have hs : (e.2.succ.val : ℤ) = e.2.val + 1 := by simp
      have hc : (e.2.castSucc.val : ℤ) = e.2.val := rfl
      simpa only [gradient_v, restrictVertex, forwardDifference, step_one,
        Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Nat.cast_add, Nat.cast_one,
        hs, hc, add_zero] using h

/-- The exact first-gradient product-rule field associated with the spatial
realization of an `Lp` potential. -/
def cutoffForwardGradientLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (D : StationaryModel) (χ : Lattice → ℝ) (u : Lp ℂ p (law D))
    (i : Fin 2) (z : Lattice) : Lp ℂ p (law D) :=
  (χ (z + step i)) • spatialLp D (differenceLp D p (step i) u) z +
    (χ (z + step i) - χ z) • spatialLp D u z

/-- Product-rule and resolvent estimates for the cutoff gradient of `v(q)`.
The potential contribution retains the full inverse-cutoff-width factor. -/
theorem norm_cutoffForwardGradient_comparisonV_le {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (q : Fin 2 → ℝ) {a : ℝ} (ha : 0 < a) (χ : Lattice → ℝ)
    (hχ : ∀ z, |χ z| ≤ 1)
    (hdχ : ∀ i z, |χ (z + step i) - χ z| ≤ 1 / a)
    (z : Lattice) (i : Fin 2) :
    ‖cutoffForwardGradientLp D χ
      (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)) i z‖ ≤
      (‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant p +
        (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ / a) * ‖ψ‖ *
          (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖) := by
  let Cg := ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
    streamGradientMassUniformConstant p
  let Cv := (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹
  have hCg : 0 ≤ Cg := by
    exact mul_nonneg (norm_nonneg _) (streamGradientMassUniformConstant_nonneg p)
  have hCv : 0 ≤ Cv := by dsimp [Cv]; positivity
  have hq : 0 ≤ ‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖ := by positivity
  have hg := norm_spatial_gradient_comparisonV_le (p := p) hp D hμ ψ q z i
  rw [spatialLp_forwardDifference] at hg
  have hv := norm_spatial_comparisonV_le D hμ ψ q z
  calc
    _ ≤ ‖χ (z + step i) • spatialLp D (differenceLp D p (step i)
          (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ))) z‖ +
        ‖(χ (z + step i) - χ z) • spatialLp D
          (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)) z‖ :=
      norm_add_le _ _
    _ = |χ (z + step i)| *
          ‖spatialLp D (differenceLp D p (step i)
            (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ))) z‖ +
        |χ (z + step i) - χ z| *
          ‖spatialLp D (comparisonV D p μ ψ (q 0 : ℂ) (q 1 : ℂ)) z‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * (Cg * ‖ψ‖ * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖)) +
        (1 / a) * (Cv * ‖ψ‖ * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖)) := by
      apply add_le_add
      · exact mul_le_mul (hχ _) hg (norm_nonneg _) (by norm_num)
      · exact mul_le_mul (hdχ i z) hv (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [Cg, Cv]; ring

/-- The corresponding two-resolvent bound for a backward curl row of `w(p)`. -/
theorem norm_cutoffBackwardCurl_comparisonW_le {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D))
    (v : Fin 2 → ℝ) {a : ℝ} (ha : 0 < a) (χ : Lattice → ℝ)
    (hχ : ∀ z, |χ z| ≤ 1) (i : Fin 2)
    (hdχ : ∀ z, |χ z - χ (z - step i)| ≤ 1 / a)
    (z : Lattice) :
    ‖χ z • spatialLp D (differenceLp D p (-step i)
        (comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ))) z +
      (χ z - χ (z - step i)) • spatialLp D
        (comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ)) (z - step i)‖ ≤
      ((4 + ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
          streamGradientMassUniformConstant p) +
        8 * Real.sqrt (Real.pi / μ) / a) * ‖ψ‖ *
          (‖(v 0 : ℂ)‖ + ‖(v 1 : ℂ)‖) := by
  let Cw := 4 + ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
    streamGradientMassUniformConstant p
  let Cv := 8 * Real.sqrt (Real.pi / μ)
  have hCw : 0 ≤ Cw := by
    apply add_nonneg (by norm_num)
    exact mul_nonneg (norm_nonneg _) (streamGradientMassUniformConstant_nonneg p)
  have hCv : 0 ≤ Cv := by dsimp [Cv]; positivity
  have hq : 0 ≤ ‖(v 0 : ℂ)‖ + ‖(v 1 : ℂ)‖ := by positivity
  have hg := norm_spatial_backwardDifference_comparisonW_le (p := p) hp D hμ ψ v z i
  have hv := norm_spatial_comparisonW_le D hμ ψ v (z - step i)
  calc
    _ ≤ ‖χ z • spatialLp D (differenceLp D p (-step i)
          (comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ))) z‖ +
        ‖(χ z - χ (z - step i)) • spatialLp D
          (comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ)) (z - step i)‖ :=
      norm_add_le _ _
    _ = |χ z| * ‖spatialLp D (differenceLp D p (-step i)
          (comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ))) z‖ +
        |χ z - χ (z - step i)| * ‖spatialLp D
          (comparisonW D p μ ψ (v 0 : ℂ) (v 1 : ℂ)) (z - step i)‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * (Cw * ‖ψ‖ * (‖(v 0 : ℂ)‖ + ‖(v 1 : ℂ)‖)) +
        (1 / a) * (Cv * ‖ψ‖ * (‖(v 0 : ℂ)‖ + ‖(v 1 : ℂ)‖)) := by
      apply add_le_add
      · exact mul_le_mul (hχ _) hg (norm_nonneg _) (by norm_num)
      · exact mul_le_mul (hdχ z) hv (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [Cw, Cv]; ring

end

end SquareIce.Analysis.O3CelwideScalarCutoffMoments
