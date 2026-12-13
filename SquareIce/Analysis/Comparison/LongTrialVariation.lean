import SquareIce.Analysis.Comparison.LongTrialMoments
import SquareIce.Analysis.Comparison.LongRegularization

/-! # Variation of the two scalar trials between parallel edges -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.Components SquareIce.TorusLimit
open SquareIce.InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open PhaseAugmented.FinitePVector O2StationaryComparison
open ComponentBandBridge.CompatibleO1.CoherentConsumer
open NonperiodicWalkEnergy O2AveragingWeights O2ActualBandLowFrequency O2DyadicSummation
open O3CelwideScalarTrial O3CelwideSmoothCutoff O3CelwideScalarCutoffMoments
open O3WideCorrectorNativeBoundaryTransport O3WideCorrectorMacroMoments

noncomputable section

private theorem norm_int_sub_le_of_step {E : Type*} [NormedAddCommGroup E]
    (f : ℤ → E) {B : ℝ} (h : ∀ i, ‖f (i + 1) - f i‖ ≤ B) (m n : ℤ) :
    ‖f m - f n‖ ≤ (|(m - n : ℤ)| : ℝ) * B := by
  have aux (i j : ℤ) (hij : i ≤ j) :
      ‖f i - f j‖ ≤ (|(i - j : ℤ)| : ℝ) * B := by
    let g (k : ℕ) := f (i + k)
    have hd : ∀ k : ℕ, dist (g k) (g (k + 1)) ≤ B := by
      intro k
      rw [dist_comm, dist_eq_norm]
      simpa only [g, Nat.cast_add, Nat.cast_one, add_assoc] using h (i + k)
    have ht := dist_le_range_sum_of_dist_le (f := g) (d := fun _ => B)
      (j - i).toNat (fun {k} _ => hd k)
    simp only [g, Nat.cast_zero, add_zero, Int.toNat_of_nonneg (sub_nonneg.mpr hij),
      add_sub_cancel, dist_eq_norm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
    rw [Int.cast_sub, abs_sub_comm, ← Int.cast_sub, abs_of_nonneg (by exact_mod_cast (sub_nonneg.mpr hij))]
    simpa only [← Int.cast_natCast (R := ℝ) (j - i).toNat, Int.toNat_of_nonneg (sub_nonneg.mpr hij)]
      using ht
  rcases le_total m n with hm | hn
  · exact aux m n hm
  · rw [norm_sub_rev, Int.cast_sub, abs_sub_comm, ← Int.cast_sub]
    exact aux n m hn

private theorem norm_lattice_sub_le_of_step {E : Type*} [NormedAddCommGroup E]
    (f : Lattice → E) {B A : ℝ} (hB : 0 ≤ B)
    (h : ∀ i z, ‖f (z + step i) - f z‖ ≤ B)
    {x y : Lattice} (hxy : lInfinityDist x y ≤ A) :
    ‖f x - f y‖ ≤ 2 * A * B := by
  have hx := norm_int_sub_le_of_step (fun i => f (i, x.2)) (B := B)
    (fun i => by simpa only [step_zero, Prod.mk_add_mk, add_zero] using h 0 (i, x.2)) x.1 y.1
  have hy := norm_int_sub_le_of_step (fun j => f (y.1, j)) (B := B)
    (fun j => by simpa only [step_one, Prod.mk_add_mk, add_zero] using h 1 (y.1, j)) x.2 y.2
  have h₁ := hx.trans (mul_le_mul_of_nonneg_right (max_le_iff.mp hxy).1 hB)
  have h₂ := hy.trans (mul_le_mul_of_nonneg_right (max_le_iff.mp hxy).2 hB)
  exact (norm_sub_le_norm_sub_add_norm_sub (f x) (f (y.1, x.2)) (f y)).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem smoothPaddedAxisCutoff_neg_one (L a : ℕ) :
    smoothPaddedAxisCutoff L a (-1) = 0 := by
  unfold smoothPaddedAxisCutoff smoothAxis
  suffices axisWindowSum a (paddedAxisPlateauCutoff L a a) (-1) = 0 by rw [this, zero_div]
  unfold axisWindowSum
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := Finset.mem_range.mp hk
  let y : ℤ := -1 + (k : ℤ) - a
  change paddedAxisPlateauCutoff L a a y = 0
  by_cases hy : 0 ≤ y ∧ y ≤ (L : ℤ)
  · apply paddedAxisPlateauCutoff_eq_zero_of_near hy
    dsimp [y]
    omega
  · exact if_neg hy

/-- The finite curl agrees with the full-lattice curl, including edges
on the lower and left sides of the rectangle. -/
theorem smoothCutoffCurl_apply (U : Rect) (a : ℕ) (v : Lattice → ℝ) (e : Edge U) :
    smoothCutoffCurl U a v e =
      backwardCurl (fun z => latticeSmoothCutoff U a z * v z) (edgeBase e) (edgeDirection e) := by
  have hz (L : ℕ) : smoothPaddedAxisCutoff L a 0 = 0 := by
    simpa using (smoothPaddedAxisCutoff_eq_zero_of_near_nat (L := L) (a := a) (i := 0)
      (Nat.zero_le _) (by omega))
  cases e with
  | inl e =>
    simp only [smoothCutoffCurl, finiteBackwardCurl, extendVertices, restrictCutoffPotential,
      restrictVertex, backwardCurl, edgeBase, edgeDirection, Matrix.cons_val_zero, step_one,
      Prod.mk_sub_mk, sub_zero]
    rw [dif_pos (Nat.lt_succ_of_lt e.1.isLt), dif_pos e.2.isLt,
      dif_pos (Nat.lt_succ_of_lt e.1.isLt), dif_pos (by have := e.2.isLt; omega)]
    by_cases he : 0 < e.2.val
    · rw [Int.natCast_sub he, Nat.cast_one]
    · simp [show e.2.val = 0 by omega, latticeSmoothCutoff, hz, smoothPaddedAxisCutoff_neg_one]
  | inr e =>
    simp only [smoothCutoffCurl, finiteBackwardCurl, extendVertices, restrictCutoffPotential,
      restrictVertex, backwardCurl, edgeBase, edgeDirection, Matrix.cons_val_one, Matrix.cons_val_zero,
      step_zero, Prod.mk_sub_mk, sub_zero]
    rw [dif_pos (by have := e.1.isLt; omega), dif_pos (Nat.lt_succ_of_lt e.2.isLt),
      dif_pos e.1.isLt, dif_pos (Nat.lt_succ_of_lt e.2.isLt)]
    by_cases he : 0 < e.1.val
    · rw [Int.natCast_sub he, Nat.cast_one]
    · simp [show e.1.val = 0 by omega, latticeSmoothCutoff, hz, smoothPaddedAxisCutoff_neg_one]

/-- The massive curl potential has the same representative in all the
moment spaces in which the input is defined. -/
theorem ae_comparisonW_first_of_ae_eq {D : StationaryModel}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {u : Lp ℂ p (law D)} {v : Lp ℂ q (law D)}
    (h : (u : Ω → ℂ) =ᵐ[law D] (v : Ω → ℂ))
    {μ : ℝ} (hμ : 0 < μ) :
    (comparisonW D p μ u 1 0 : Ω → ℂ) =ᵐ[law D] (comparisonW D q μ v 1 0 : Ω → ℂ) := by
  simp only [comparisonW, one_smul, zero_smul, add_zero]
  apply O2ExponentCompatibility.convolution_ae_eq_of_input_ae_eq D p q (summable_complexWalkKernel hμ)
  have ht (z : Lattice) : (translateLp D p z u : Ω → ℂ) =ᵐ[law D] (translateLp D q z v : Ω → ℂ) := by
    filter_upwards [coeFn_translateLp D p z u, coeFn_translateLp D q z v,
      ae_comp (measurePreserving_augTranslate D z) h] with ω h₁ h₂ hω
    exact h₁.trans (hω.trans h₂.symm)
  filter_upwards [Lp.coeFn_sub (translateLp D p (step 0) u) (translateLp D p (-step 0) u),
    Lp.coeFn_sub (translateLp D q (step 0) v) (translateLp D q (-step 0) v),
    ht (step 0), ht (-step 0)] with ω h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, h₃, h₄]

private theorem forwardDifference_variation {D : StationaryModel} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {u : phaseH D} {v : Lp ℂ p (law D)}
    (h : (u : Ω → ℂ) =ᵐ[law D] (v : Ω → ℂ))
    (χ : Lattice → ℝ) {B A : ℝ} (hB : 0 ≤ B)
    (hd : ∀ i j z, ‖cutoffSecondDifferenceLp D χ v i j z‖ ≤ B)
    (i : Fin 2) {x y : Lattice} (hxy : lInfinityDist x y ≤ A) :
    let f (ω : Ω) (z : Lattice) := forwardDifference i (fun w => χ w * spatialReal D u w ω) z
    MemLp (fun ω => f ω x - f ω y) p (law D) ∧
      (eLpNorm (fun ω => f ω x - f ω y) p (law D)).toReal ≤ 2 * A * B := by
  intro f
  let F (z : Lattice) := χ (z + step i) • spatialLp D v (z + step i) - χ z • spatialLp D v z
  have hs (j : Fin 2) (z : Lattice) : ‖F (z + step j) - F z‖ ≤ B := by
    have he : F (z + step j) - F z = cutoffSecondDifferenceLp D χ v i j z := by
      rw [cutoffSecondDifferenceLp_eq_product]
      dsimp only [F]
      rw [show z + step j + step i = z + step i + step j by abel]
      abel
    rw [he]
    exact hd i j z
  have ht (z : Lattice) : (fun ω => (spatialLp D v z ω).re) =ᵐ[law D] spatialReal D u z := by
    filter_upwards [MemLp.coeFn_toLp (memLp_spatial D v z),
      ae_comp (measurePreserving_augTranslate D z) h] with ω hz hω
    exact congrArg Complex.re (hz.trans hω.symm)
  have hf (z : Lattice) : (fun ω => (F z ω).re) =ᵐ[law D] fun ω => f ω z := by
    filter_upwards [Lp.coeFn_sub (χ (z + step i) • spatialLp D v (z + step i))
      (χ z • spatialLp D v z), Lp.coeFn_smul (χ (z + step i)) (spatialLp D v (z + step i)),
      Lp.coeFn_smul (χ z) (spatialLp D v z), ht (z + step i), ht z] with ω hω h₁ h₂ h₃ h₄
    simp only [F, f, forwardDifference, hω, Pi.sub_apply, h₁, h₂, Pi.smul_apply,
      Complex.sub_re, Complex.smul_re, smul_eq_mul, h₃, h₄]
  have he : (fun ω => ((F x - F y : Lp ℂ p (law D)) ω).re) =ᵐ[law D] fun ω => f ω x - f ω y := by
    filter_upwards [Lp.coeFn_sub (F x) (F y), hf x, hf y] with ω hω h₁ h₂
    rw [hω, Pi.sub_apply, Complex.sub_re, h₁, h₂]
  refine ⟨(Lp.memLp (F x - F y)).re.ae_eq he, ?_⟩
  rw [← eLpNorm_congr_ae he]
  apply le_trans _ (norm_lattice_sub_le_of_step F hB hs hxy)
  rw [Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
  apply eLpNorm_mono_enorm
  intro ω
  simpa only [enorm_le_iff_norm_le, Real.norm_eq_abs] using
    Complex.abs_re_le_norm ((F x - F y : Lp ℂ p (law D)) ω)

private theorem smoothCutoff_variation {D : StationaryModel} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {u w : phaseH D} {v t : Lp ℂ p (law D)}
    (hu : (u : Ω → ℂ) =ᵐ[law D] (v : Ω → ℂ))
    (hw : (w : Ω → ℂ) =ᵐ[law D] (t : Ω → ℂ))
    (U : Rect) (b : ℕ) {B A : ℝ} (hB : 0 ≤ B)
    (hd : ∀ i j z, ‖cutoffSecondDifferenceLp D (latticeSmoothCutoff U b) v i j z‖ ≤ B)
    (hd' : ∀ i j z, ‖cutoffSecondDifferenceLp D (latticeSmoothCutoff U b) t i j z‖ ≤ B)
    {e e' : Edge U} (hdir : edgeDirection e = edgeDirection e')
    (hedge : lInfinityDist (edgeBase e) (edgeBase e') ≤ A) :
    let f (ω : Ω) := smoothCutoffGradient U b (fun z => spatialReal D u z ω)
    let j (ω : Ω) := smoothCutoffCurl U b (fun z => spatialReal D w z ω)
    MemLp (fun ω => f ω e - f ω e') p (law D) ∧
      (eLpNorm (fun ω => f ω e - f ω e') p (law D)).toReal ≤ 2 * A * B ∧
    MemLp (fun ω => j ω e - j ω e') p (law D) ∧
      (eLpNorm (fun ω => j ω e - j ω e') p (law D)).toReal ≤ 2 * A * B := by
  intro f j
  have hf := forwardDifference_variation hu _ hB hd (edgeDirection e') hedge
  refine ⟨?_, ?_, ?_⟩
  · simp only [f, smoothCutoffGradient_apply, hdir]
    exact hf.1
  · simp only [f, smoothCutoffGradient_apply, hdir]
    exact hf.2
  have hz (i : Fin 2) : lInfinityDist (edgeBase e - step i) (edgeBase e' - step i) ≤ A := by
    rwa [lInfinityDist_eq_dist, dist_sub_right, ← lInfinityDist_eq_dist]
  simp only [j, smoothCutoffCurl_apply, hdir]
  rcases (show edgeDirection e' = 0 ∨ edgeDirection e' = 1 by omega) with h | h
  · simpa only [h, backwardCurl, Matrix.cons_val_zero, forwardDifference, sub_add_cancel] using
      forwardDifference_variation hw _ hB hd' 1 (hz 1)
  · have hrev : lInfinityDist (edgeBase e' - step 0) (edgeBase e - step 0) ≤ A := by
      rw [lInfinityDist_eq_dist, dist_comm, ← lInfinityDist_eq_dist]
      exact hz 0
    have hs (a b c d : ℝ) : a - b - (c - d) = d - c - (b - a) := by ring
    simp only [h, backwardCurl, Matrix.cons_val_one]
    have h₁ := forwardDifference_variation hw _ hB hd' 0 hrev
    simp only [forwardDifference, sub_add_cancel] at h₁
    convert h₁ using 2 <;> congr 2 <;> funext ω <;> apply hs

private theorem cutoff_second_bound
    {c C J G X Y R H b μ : ℝ} (hG : 0 ≤ G) (hJ : 0 ≤ J) (hJ' : J ≤ 4 + G)
    (hc : c = 2 * (4 + G) + 8 * Real.sqrt Real.pi)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hX' : X ≤ C * H) (hY' : Y ≤ C * R)
    (hb : 0 < b) (hμ : 0 < μ) :
    J * Y + 2 / b * (J * X) + 1 / b ^ 2 * (8 * Real.sqrt Real.pi * (Real.sqrt μ)⁻¹ * X)
      ≤ c * C * (R + (1 / b + (Real.sqrt μ)⁻¹ / b ^ 2) * H) := by
  have hjc : 2 * J ≤ c := by rw [hc]; linarith only [hJ', Real.sqrt_nonneg Real.pi]
  have hjc' : J ≤ c := by linarith only [hjc, hJ]
  have hc' : 8 * Real.sqrt Real.pi ≤ c := by rw [hc]; linarith only [hG]
  have hc₀ : 0 ≤ c := hJ.trans hjc'
  calc
    _ = J * Y + 1 / b * ((2 * J) * X) + (Real.sqrt μ)⁻¹ / b ^ 2 * (8 * Real.sqrt Real.pi * X) := by ring
    _ ≤ c * (C * R) + 1 / b * (c * (C * H)) + (Real.sqrt μ)⁻¹ / b ^ 2 * (c * (C * H)) :=
      add_le_add (add_le_add (mul_le_mul hjc' hY' hY hc₀)
        (mul_le_mul_of_nonneg_left (mul_le_mul hjc hX' hX hc₀) (by positivity)))
        (mul_le_mul_of_nonneg_left (mul_le_mul hc' hX' hX hc₀) (by positivity))
    _ = _ := by ring

private theorem cutoff_second_moment_bounds
    {D : StationaryModel} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    {μ : ℝ} (hμ : 0 < μ) (u : Lp ℂ p (law D)) (U : Rect) {b : ℕ} (hb : 0 < b)
    {C R H : ℝ} (hu : ‖u‖ ≤ C * H)
    (hd : ∀ i, ‖translateLp D p (-step i) u - u‖ ≤ C * R) :
    let c := 2 * (4 + ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant p) +
      8 * Real.sqrt Real.pi
    let B := c * C * (R + (1 / (b : ℝ) + (Real.sqrt μ)⁻¹ / (b : ℝ) ^ 2) * H)
    (∀ i j z, ‖cutoffSecondDifferenceLp D (latticeSmoothCutoff U b)
      (comparisonV D p μ u 1 0) i j z‖ ≤ B) ∧
    (∀ i j z, ‖cutoffSecondDifferenceLp D (latticeSmoothCutoff U b)
      (comparisonW D p μ u 1 0) i j z‖ ≤ B) := by
  intro c B
  let G := ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant p
  have hG : 0 ≤ G := mul_nonneg (norm_nonneg _) (streamGradientMassUniformConstant_nonneg _)
  have h₀ : 0 < (b : ℝ) := by exact_mod_cast hb
  have hdiff (j : Fin 2) : ‖differenceLp D p (step j) u‖ ≤ C * R := by
    have he : translateLp D p (step j) (translateLp D p (-step j) u - u) =
        -differenceLp D p (step j) u := by
      simp only [differenceLp_apply, map_sub, ← translateLp_add, neg_add_cancel, translateLp_zero]
      abel
    rw [← norm_neg, ← he, norm_translateLp]
    exact hd j
  constructor
  · intro i j z
    have ht := norm_smooth_cutoffSecondDifference_comparisonV_le hp D hμ u ![1, 0] U hb i j z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, Complex.ofReal_zero,
      norm_one, norm_zero, add_zero, mul_one] at ht
    exact ht.trans (cutoff_second_bound hG hG (by linarith) (c := c) rfl
      (norm_nonneg _) (norm_nonneg _) hu (hdiff j) h₀ hμ)
  · intro i j z
    have ht := norm_smooth_cutoffSecondDifference_comparisonW_le hp D hμ u ![1, 0] U hb i j z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, Complex.ofReal_zero,
      norm_one, norm_zero, add_zero, mul_one, Real.sqrt_div Real.pi_pos.le,
      div_eq_mul_inv (Real.sqrt Real.pi), ← mul_assoc 8 (Real.sqrt Real.pi)] at ht
    exact ht.trans (cutoff_second_bound hG (by positivity) le_rfl (c := c) rfl
      (norm_nonneg _) (norm_nonneg _) hu (hdiff j) h₀ hμ)


private theorem planar_cutoffTrial_variation
    {D : StationaryModel} {q : ℝ≥0∞} [Fact (1 ≤ q)] {p : ℝ≥0} (hp : 1 < p)
    (hq : q = (p : ℝ≥0∞)) {μ : ℝ} (hμ : 0 < μ)
    (u : phaseH D) (uₚ : Lp ℂ q (law D)) (he : (u : Ω → ℂ) =ᵐ[law D] (uₚ : Ω → ℂ))
    (U : Rect) {b : ℕ} (hb : 0 < b)
    {C R H : ℝ} (hC : 0 < C) (hR : 0 ≤ R) (hH : 0 ≤ H) (hu : ‖uₚ‖ ≤ C * H)
    (hd : ∀ i, ‖translateLp D q (-step i) uₚ - uₚ‖ ≤ C * R)
    {e e' : Edge U} (hdir : edgeDirection e = edgeDirection e')
    {A : ℝ} (hedge : lInfinityDist (edgeBase e) (edgeBase e') ≤ A) :
    let c := 2 * (4 + ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant p) +
      8 * Real.sqrt Real.pi
    let B := (2 * (c * C)) * A * (R + (1 / (b : ℝ) + (Real.sqrt μ)⁻¹ / (b : ℝ) ^ 2) * H)
    let v := comparisonV D 2 μ u 1 0
    let w := comparisonW D 2 μ u 1 0
    let f (ω : Ω) := smoothCutoffGradient U b (fun z => spatialReal D v z ω)
    let j (ω : Ω) := smoothCutoffCurl U b (fun z => spatialReal D w z ω)
    MemLp (fun ω => f ω e - f ω e') q (law D) ∧
      (eLpNorm (fun ω => f ω e - f ω e') q (law D)).toReal ≤ B ∧
    MemLp (fun ω => j ω e - j ω e') q (law D) ∧
      (eLpNorm (fun ω => j ω e - j ω e') q (law D)).toReal ≤ B := by
  subst q
  intro c B v w f j
  have hc : 0 ≤ c := by
    have := streamGradientMassUniformConstant_nonneg p
    dsimp [c]
    positivity
  let T := c * C * (R + (1 / (b : ℝ) + (Real.sqrt μ)⁻¹ / (b : ℝ) ^ 2) * H)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨hv, hw⟩ := cutoff_second_moment_bounds hp hμ uₚ U hb hu hd
  have h := smoothCutoff_variation (ae_comparisonV_first_of_ae_eq he hμ)
    (ae_comparisonW_first_of_ae_eq he hμ) U b hT hv hw hdir hedge
  rw [show B = 2 * A * T by dsimp only [B, T]; ring]
  exact h

/-- For the two trial fields on the square, the change between parallel
edges at distance at most $A$ is bounded in each even moment space.
Both fields are constructed from the original second-moment resolvent. -/
theorem exists_planar_cutoffTrial_variation
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : TorusLimit.O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (p a : ℕ) [Fact (1 ≤ ((2 * p : ℕ) : ℝ≥0∞))] (hp : 0 < p)
    (ha : 1 ≤ a) (hpower : 8 * (p : ℝ) ≤ (a : ℝ) * S.beta) :
    ∃ C > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ m ≥ n,
      ∀ {μ : ℝ}, 0 < μ → ∀ (U : Rect) {b : ℕ}, 0 < b →
      ∀ {e e' : Edge U}, edgeDirection e = edgeDirection e' →
      ∀ {A : ℝ}, lInfinityDist (edgeBase e) (edgeBase e') ≤ A →
        let q := ((2 * p : ℕ) : ℝ≥0∞)
        let B := C * A * (dyadicRate a n + (1 / (b : ℝ) + (Real.sqrt μ)⁻¹ / (b : ℝ) ^ 2) *
          Real.sqrt (2 + ((m - n : ℕ) : ℝ)))
        let u := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
          weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
        let v := comparisonV D 2 μ u 1 0
        let w := comparisonW D 2 μ u 1 0
        let f (ω : Ω) := smoothCutoffGradient U b (fun z => spatialReal D v z ω)
        let j (ω : Ω) := smoothCutoffCurl U b (fun z => spatialReal D w z ω)
        MemLp (fun ω => f ω e - f ω e') q (law D) ∧
          (eLpNorm (fun ω => f ω e - f ω e') q (law D)).toReal ≤ B ∧
        MemLp (fun ω => j ω e - j ω e') q (law D) ∧
          (eLpNorm (fun ω => j ω e - j ω e') q (law D)).toReal ≤ B := by
  obtain ⟨C, hC, N, hN, hnorm⟩ :=
    exists_planarAveragesLp_norm_and_difference_bounds S E hcross hS p a hp ha hpower
  let r := ((2 * p : ℕ) : ℝ≥0)
  have hr : 1 < r := by dsimp [r]; exact_mod_cast (show 1 < 2 * p by omega)
  let c := 2 * (4 + ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant r) +
    8 * Real.sqrt Real.pi
  have hc : 0 < c := by
    have := streamGradientMassUniformConstant_nonneg r
    dsimp [c]
    positivity
  refine ⟨2 * (c * C), by positivity, N, hN, ?_⟩
  intro n hn m hnm μ hμ U b hb e e' he A hA q B u v w f j
  have hq : q = (r : ℝ≥0∞) := (ENNReal.coe_natCast _).symm
  obtain ⟨_, hu, hd⟩ := hnorm n hn m hnm
  exact planar_cutoffTrial_variation hr hq hμ u (averagedPlanarIntervalLp D q a n m)
    (coeFn_averagedPlanarIntervalLp D q a n m).symm U hb hC (dyadicRate_nonneg a n)
    (Real.sqrt_nonneg _) hu hd he hA

open Real

/-- At distance at most two old cell sides, the preceding variation
factor is bounded by the requested inverse power of the coefficient. -/
theorem long_trial_variation_factor_le
    {a x B d n m q : ℕ} {r s L b K : ℝ}
    (hs : 1 ≤ s) (hr : 0 < r) (hL : 0 < L) (hb : 0 < b) (hK : 0 < K)
    (hx : 2 * a + q + 1 ≤ x) (hd : 2 * B ≤ d) (hnm : n ≤ m)
    (hn : (n : ℝ) + 1 ≤ K * s ^ 2) (hR : r * s ^ x ≤ 10 * (2 : ℝ) ^ n)
    (hρ : (2 : ℝ) ^ m ≤ L / s ^ d)
    (hh : sqrt (2 + ((m - n : ℕ) : ℝ)) ≤ K * s) :
    let μ := L⁻¹ ^ 2 * s ^ (4 * B)
    (b⁻¹) ^ 2 * μ⁻¹ ≤ 144 →
      (2 * r) * (dyadicRate a n + (1 / b + (sqrt μ)⁻¹ / b ^ 2) *
        sqrt (2 + ((m - n : ℕ) : ℝ))) ≤ 2 * (10 * K ^ a + 1560 * K) / s ^ q := by
  intro μ hI
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hbw : (sqrt μ)⁻¹ / b ≤ 12 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [div_pow, inv_pow, sq_sqrt hμ.le, div_eq_mul_inv, mul_comm, ← inv_pow]
    exact hI.trans_eq (by norm_num)
  have hw : L / b ≤ 12 * s ^ (2 * B) := by
    have he : sqrt μ = L⁻¹ * s ^ (2 * B) := by
      dsimp only [μ]
      rw [show 4 * B = 2 * B * 2 by omega, pow_mul, ← mul_pow, sqrt_sq (by positivity)]
    rw [he, mul_inv_rev, inv_inv, ← div_eq_inv_mul, div_right_comm] at hbw
    exact (div_le_iff₀ (by positivity : 0 < s ^ (2 * B))).1 hbw
  have hlength : r * s ^ (q + 1) * s ^ (2 * B) ≤ 10 * L := by
    calc
      _ ≤ r * s ^ x * s ^ d := by gcongr; omega
      _ ≤ 10 * (2 : ℝ) ^ m * s ^ d := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hR.trans (by gcongr; norm_num)
      _ ≤ 10 * L := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).1 hρ) (by norm_num)
  have hrb : r / b ≤ 120 / s ^ (q + 1) := by
    have hw' := (div_le_iff₀ hb).1 hw
    have hprod : r * s ^ (q + 1) * s ^ (2 * B) ≤ 120 * b * s ^ (2 * B) :=
      hlength.trans ((mul_le_mul_of_nonneg_left hw' (by norm_num : (0 : ℝ) ≤ 10)).trans_eq (by ring))
    exact (div_le_div_iff₀ hb (by positivity)).2 (le_of_mul_le_mul_right hprod (by positivity))
  have hcore : r * dyadicRate a n ≤ 10 * K ^ a / s ^ q := by
    rw [dyadicRate, one_div, inv_pow, ← div_eq_mul_inv, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ r * (K * s ^ 2) ^ a * s ^ q := by gcongr
      _ = K ^ a * (r * s ^ (2 * a + q)) := by rw [pow_add, pow_mul, mul_pow]; ring
      _ ≤ K ^ a * (10 * (2 : ℝ) ^ n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans _ hR
        gcongr
        omega
      _ = _ := by ring
  have hcut : r * ((1 / b + (sqrt μ)⁻¹ / b ^ 2) * sqrt (2 + ((m - n : ℕ) : ℝ))) ≤
      1560 * K / s ^ q := by
    calc
      _ = r / b * (1 + (sqrt μ)⁻¹ / b) * sqrt (2 + ((m - n : ℕ) : ℝ)) := by ring
      _ ≤ 120 / s ^ (q + 1) * (1 + 12) * (K * s) := by gcongr
      _ = _ := by rw [pow_succ]; field_simp; ring
  rw [mul_assoc, mul_add r]
  exact (mul_le_mul_of_nonneg_left (add_le_add hcore hcut) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
