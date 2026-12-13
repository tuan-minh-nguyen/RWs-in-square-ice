import SquareIce.Analysis.Comparison.LongTrialVariation
import SquareIce.Analysis.Comparison.LongCorrectorInsertion

/-! # Variation inside an intermediate square -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory
open scoped ENNReal NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.FiniteCell.Grid
open SquareIce.Components
open SquareIce.Analysis.O3WideCorrectorMacroMoments
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem lpNorm_sub_weighted_mean_le {ι : Type*} [Fintype ι]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {B L : ℝ} (hL : 0 < L)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hwL : ∑ i, w i = L)
    (x : α → ℝ) (y : ι → α → ℝ)
    (h : ∀ i, MemLp (fun ω => x ω - y i ω) p μ ∧
      (eLpNorm (fun ω => x ω - y i ω) p μ).toReal ≤ B) :
    let Z := fun ω => x ω - L⁻¹ * ∑ i, w i * y i ω
    MemLp Z p μ ∧ lpNorm Z p μ ≤ B := by
  intro Z
  let G := fun i => (L⁻¹ * w i) • (fun ω => x ω - y i ω)
  have hG (i : ι) (_ : i ∈ Finset.univ) : MemLp (G i) p μ := (h i).1.const_smul _
  have hZ : Z = ∑ i, G i := by
    funext ω
    simp only [Z, G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hwL, inv_mul_cancel₀ hL.ne', one_mul]
    simp only [mul_assoc, Finset.mul_sum]
  rw [hZ]
  refine ⟨memLp_finsetSum' _ hG, (lpNorm_sum_le hG hp).trans ?_⟩
  calc
    _ ≤ ∑ i, L⁻¹ * w i * B := by
      apply Finset.sum_le_sum
      intro i _
      have hw' := mul_nonneg (inv_nonneg.mpr hL.le) (hw i)
      rw [show G i = _ from rfl, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs,
        abs_of_nonneg hw', ← toReal_eLpNorm (h i).1.aestronglyMeasurable]
      exact mul_le_mul_of_nonneg_left (h i).2 hw'
    _ = B := by rw [← Finset.sum_mul, ← Finset.mul_sum, hwL, inv_mul_cancel₀ hL.ne', one_mul]

theorem lpNorm_pow_integral {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} (hk : 0 < k) {f : α → E} (hf : MemLp f (k : ℝ≥0∞) μ) :
    lpNorm f (k : ℝ≥0∞) μ ^ k = ∫ ω, ‖f ω‖ ^ k ∂μ := by
  rw [← toReal_eLpNorm hf.aestronglyMeasurable, ← Lp.norm_toLp f hf,
    SquareIce.Analysis.norm_Lp_pow_eq_integral hk]
  exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun x => ‖x‖ ^ k))

/-- Uniform moment estimates on all edges control the same moment of the
weighted cell norm, independently of the side lengths. -/
theorem lpNorm_edgeField_le_of_edges (U : Rect) (F : α → EdgeField U)
    {p : ℕ} (hp : 0 < p) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ e, MemLp (fun ω => F ω e) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
      lpNorm (fun ω => F ω e) ((2 * p : ℕ) : ℝ≥0∞) μ ≤ B) :
    MemLp F ((2 * p : ℕ) : ℝ≥0∞) μ ∧ lpNorm F ((2 * p : ℕ) : ℝ≥0∞) μ ≤ 2 * B := by
  have hA := area_pos U
  have h₂ : 0 < 2 * p := by omega
  let w := fun e => ((area U)⁻¹ / 2) * edgeWeight U e
  have hw (e : Edge U) : 0 ≤ w e := mul_nonneg (by positivity) (edgeWeight_pos U _).le
  have hsum : ∑ e, w e = 1 := by
    dsimp only [w]
    rw [← Finset.mul_sum, Fintype.sum_sum_type]
    simp only [edgeWeight, hWeight_sum, vWeight_sum]
    field_simp
    ring
  let Y := fun ω => ∑ e, w e * ‖F ω e‖ ^ (2 * p)
  have hY (e : Edge U) (_ : e ∈ Finset.univ) :
      Integrable (fun ω => w e * ‖F ω e‖ ^ (2 * p)) μ :=
    ((h e).1.integrable_norm_pow h₂.ne').const_mul _
  have hY' : Integrable Y μ := integrable_finsetSum _ hY
  have hpoint (ω : α) : ‖F ω‖ ^ (2 * p) ≤ (2 : ℝ) ^ p * Y ω := by
    have he : ‖F ω‖ ^ 2 = 2 * ∑ e, w e * ‖F ω e‖ ^ 2 := by
      rw [norm_sq_eq_unnormalizedEnergy, unnormalizedEnergy, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [Real.norm_eq_abs, sq_abs]
      dsimp only [w]
      ring
    rw [pow_mul, he, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Y, ← pow_mul, smul_eq_mul] using
      (convexOn_pow (𝕜 := ℝ) p).map_sum_le (w := w) (p := fun e => ‖F ω e‖ ^ 2)
        (t := Finset.univ) (fun i _ => hw i) hsum (fun i _ => Set.mem_Ici.mpr (sq_nonneg _))
  have hm := aestronglyMeasurable_edgeField_of_coordinates U F
    (fun e => (h e).1.aestronglyMeasurable)
  have hi : Integrable (fun ω => ‖F ω‖ ^ (2 * p)) μ :=
    (hY'.const_mul ((2 : ℝ) ^ p)).mono' (hm.norm.pow _)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖F ω‖ ^ (2 * p))]
        exact hpoint ω)
  have hm' : MemLp F ((2 * p : ℕ) : ℝ≥0∞) μ := by
    rw [← integrable_norm_rpow_iff hm (by exact_mod_cast h₂.ne') (ENNReal.natCast_ne_top _)]
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using hi
  refine ⟨hm', (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) h₂.ne').mp ?_⟩
  rw [lpNorm_pow_integral h₂ hm', mul_pow]
  apply (integral_mono hi (hY'.const_mul ((2 : ℝ) ^ p)) hpoint).trans
  rw [integral_const_mul]
  apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) _ (integral_nonneg fun ω =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by positivity)) (by positivity)
  dsimp only [Y]
  rw [integral_finsetSum _ hY]
  calc
    _ ≤ ∑ e, w e * B ^ (2 * p) := by
      apply Finset.sum_le_sum
      intro e _
      rw [integral_const_mul, ← lpNorm_pow_integral h₂ (h e).1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg (h e).2 _) (hw e)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]


/-- A scalar observable close in moment norm to the values on all parallel
edges is equally close to their weighted mean. -/
theorem lpNorm_sub_datumMean_apply_le {p : ℝ≥0∞} (hp : 1 ≤ p) {B : ℝ}
    (U : Rect) (X : α → ℝ) (F : α → EdgeField U) (i : Fin 2)
    (h : ∀ e : Edge U, i = edgeDirection e →
      MemLp (fun ω => X ω - F ω e) p μ ∧ (eLpNorm (fun ω => X ω - F ω e) p μ).toReal ≤ B) :
    let Z := fun ω => X ω - datumMean U (F ω) i
    MemLp Z p μ ∧ lpNorm Z p μ ≤ B := by
  fin_cases i
  · exact lpNorm_sub_weighted_mean_le hp (area_pos U) (fun e : HEdge U => coordWeight U.n e.2)
      (fun _ => (coordWeight_pos _).le) (hWeight_sum U) X (fun e ω => F ω (.inl e))
      (fun e => h (.inl e) rfl)
  · exact lpNorm_sub_weighted_mean_le hp (area_pos U) (fun e : VEdge U => coordWeight U.m e.1)
      (fun _ => (coordWeight_pos _).le) (vWeight_sum U) X (fun e ω => F ω (.inr e))
      (fun e => h (.inr e) rfl)

private theorem tileIndex_offset_le {W N r : ℕ} (q : Fin (W * N)) {i j : ℕ}
    (hi : i ≤ r) (hj : j ≤ N * r) :
    |(((q.val * r + i : ℕ) : ℤ) - (((finProdFinEquiv.symm q).1.val * (N * r) + j : ℕ) : ℤ) : ℝ)| ≤
      ((N * r : ℕ) : ℝ) := by
  let a := (finProdFinEquiv.symm q).1.val
  let b := (finProdFinEquiv.symm q).2.val
  have hq : q.val = b + N * a := congrArg Fin.val (finProdFinEquiv.apply_symm_apply q).symm
  have hb : b < N := (finProdFinEquiv.symm q).2.isLt
  have hi' : b * r + i ≤ N * r :=
    (Nat.add_le_add_left hi _).trans ((Nat.succ_mul b r) ▸ Nat.mul_le_mul_right r hb)
  have ht : q.val * r + i = a * (N * r) + (b * r + i) := by rw [hq]; ring
  rw [ht]
  change |(((a * (N * r) + (b * r + i) : ℕ) : ℤ) - ((a * (N * r) + j : ℕ) : ℤ) : ℝ)| ≤ _
  have hi₀ : ((b * r + i : ℕ) : ℝ) ≤ ((N * r : ℕ) : ℝ) := by exact_mod_cast hi'
  have hj₀ : (j : ℝ) ≤ ((N * r : ℕ) : ℝ) := by exact_mod_cast hj
  rw [Int.cast_natCast, Int.cast_natCast]
  simp only [Nat.cast_add, add_sub_add_left_eq_sub, abs_le] at hi₀ hj₀ ⊢
  constructor <;> linarith only [hi₀, hj₀, Nat.cast_nonneg (α := ℝ) i,
    Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) (b * r)]

theorem lInfinityDist_tileEdge_enclosingTile_le {W N r : ℕ} (hW : 0 < W)
    (hN : 0 < N) (hr : 0 < r) (q : Fin (W * N) × Fin (W * N))
    (e : Edge (smallSquare r hr)) (e' : Edge (smallSquare (N * r) (Nat.mul_pos hN hr))) :
    lInfinityDist (edgeBase (tileEdge (W * N) r (Nat.mul_pos hW hN) hr q e))
      (edgeBase (tileEdge W (N * r) hW (Nat.mul_pos hN hr) (enclosingTile q) e')) ≤
        ((N * r : ℕ) : ℝ) := by
  cases e <;> cases e' <;> apply max_le
  all_goals
    simp only [tileEdge, edgeBase, tileIndex, tileVertexIndex, enclosingTile, Int.cast_sub]
    apply tileIndex_offset_le
    all_goals
      simp only [smallSquare, partitionSquare] at *
      omega

theorem cast_edgeField_apply {U V : Rect} (h : U = V) (F : EdgeField U) (e : Edge V) :
    (h ▸ F : EdgeField V) e = F (h.symm ▸ e) := by subst V; rfl

theorem edgeBase_cast {U V : Rect} (h : U = V) (e : Edge U) :
    edgeBase (h ▸ e : Edge V) = edgeBase e := by subst V; rfl

theorem edgeDirection_cast {U V : Rect} (h : U = V) (e : Edge U) :
    edgeDirection (h ▸ e : Edge V) = edgeDirection e := by subst V; rfl

/-- On each fine tile, the variation relative to the mean over its entire
enclosing square is bounded independently of the number of tiles. -/
theorem lpNorm_sub_blockMean_le {p : ℕ} (hp : 0 < p) {B : ℝ} (hB : 0 ≤ B)
    {W N r : ℕ} (hW : 0 < W) (hN : 0 < N) (hr : 0 < r)
    (F : α → EdgeField (largeSquare (W * N) r (Nat.mul_pos hW hN) hr))
    (q : Fin (W * N) × Fin (W * N))
    (h : ∀ e e', edgeDirection e = edgeDirection e' →
      lInfinityDist (edgeBase e) (edgeBase e') ≤ ((N * r : ℕ) : ℝ) →
      MemLp (fun ω => F ω e - F ω e') ((2 * p : ℕ) : ℝ≥0∞) μ ∧
        (eLpNorm (fun ω => F ω e - F ω e') ((2 * p : ℕ) : ℝ≥0∞) μ).toReal ≤ B) :
    let Q := smallSquare r hr
    let X := fun ω => restrictTileEdge (W * N) r (Nat.mul_pos hW hN) hr q (F ω) -
      datumConstant Q (WithLp.fst (blockMeanDatum W N r hW hN hr (F ω) (F ω) (enclosingTile q)))
    MemLp X ((2 * p : ℕ) : ℝ≥0∞) μ ∧ lpNorm X ((2 * p : ℕ) : ℝ≥0∞) μ ≤ 2 * B := by
  intro Q X
  have hEq : largeSquare (W * N) r (Nat.mul_pos hW hN) hr =
      largeSquare W (N * r) hW (Nat.mul_pos hN hr) := by
    simp only [largeSquare, partitionSquare, Nat.mul_assoc]
  let T := smallSquare (N * r) (Nat.mul_pos hN hr)
  let G := fun ω => restrictTileEdge W (N * r) hW (Nat.mul_pos hN hr) (enclosingTile q) (hEq ▸ F ω)
  apply lpNorm_edgeField_le_of_edges Q X hp hB
  intro e
  let E := tileEdge (W * N) r (Nat.mul_pos hW hN) hr q e
  have hdir : edgeDirection E = edgeDirection e := by cases e <;> rfl
  have hX (ω : α) : X ω e = F ω E - datumMean T (G ω) (edgeDirection E) := by
    rw [hdir]
    cases e <;> rfl
  simp_rw [hX]
  apply lpNorm_sub_datumMean_apply_le (by exact_mod_cast (show 1 ≤ 2 * p by omega)) T _ G
  intro e' he'
  let E' := tileEdge W (N * r) hW (Nat.mul_pos hN hr) (enclosingTile q) e'
  have hG (ω : α) : G ω e' = F ω (hEq.symm ▸ E') := cast_edgeField_apply hEq (F ω) E'
  simp_rw [hG]
  apply h
  · rw [edgeDirection_cast, he']
    cases e' <;> rfl
  · rw [edgeBase_cast]
    exact lInfinityDist_tileEdge_enclosingTile_le hW hN hr q e e'


open SquareIce.Analysis.RealPlanarRadiusSpectral SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.O2DyadicSummation
open PhaseAugmented.StreamResolvent O2StationaryComparison
open SquareIce.TorusLimit ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.NonperiodicWalkEnergy SquareIce.Analysis.O2AveragingWeights
open SquareIce.Analysis.O2ActualBandLowFrequency

private theorem scaled_trial_sub_le {p : ℝ≥0∞} {f g : α → ℝ} {B : ℝ}
    (h : MemLp (fun ω => f ω - g ω) p μ ∧ (eLpNorm (fun ω => f ω - g ω) p μ).toReal ≤ B)
    {t : ℝ} (ht : |t| ≤ 1) :
    let Y := fun ω => t * f ω - t * g ω
    MemLp Y p μ ∧ (eLpNorm Y p μ).toReal ≤ B := by
  intro Y
  have he : Y = t • (fun ω => f ω - g ω) := by funext ω; exact (mul_sub _ _ _).symm
  have hm : MemLp Y p μ := he.symm ▸ h.1.const_smul t
  refine ⟨hm, ?_⟩
  rw [toReal_eLpNorm hm.1, he, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs,
    ← toReal_eLpNorm h.1.1]
  exact (mul_le_of_le_one_left ENNReal.toReal_nonneg ht).trans h.2

/-- The two nonconstant trials on all fine tiles, centred at their means
over the enclosing intermediate square. The edge estimate also holds
at distances up to twice the side of that square plus one. -/
theorem exists_planar_trial_sub_blockMean_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (p a : ℕ) [Fact (1 ≤ ((2 * p : ℕ) : ℝ≥0∞))] (hp : 0 < p)
    (ha : 1 ≤ a) (hpower : 8 * (p : ℝ) ≤ (a : ℝ) * S.beta)
    {K : ℝ} (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ m ≥ n,
      ∀ {W N r : ℕ} (hW : 0 < W) (hN : 0 < N) (hr : 0 < r),
      ∀ {x B d q b : ℕ} {s L : ℝ}, 1 ≤ s → 0 < L → 0 < b →
      2 * a + q + 1 ≤ x → 2 * B ≤ d →
      let R := ((N * r : ℕ) : ℝ)
      let μ := L⁻¹ ^ 2 * s ^ (4 * B)
      2 ≤ R → (n : ℝ) + 1 ≤ K * s ^ 2 → R * s ^ x ≤ 10 * (2 : ℝ) ^ n →
      (2 : ℝ) ^ m ≤ L / s ^ d → Real.sqrt (2 + ((m - n : ℕ) : ℝ)) ≤ K * s →
      ((b : ℝ)⁻¹) ^ 2 * μ⁻¹ ≤ 144 →
      let U := largeSquare (W * N) r (Nat.mul_pos hW hN) hr
      let Q := smallSquare r hr
      let t := (Real.sqrt s)⁻¹
      let u := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
        weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
      let v := comparisonV D 2 μ u 1 0
      let w := comparisonW D 2 μ u 1 0
      let F (ω : Ω) := t • (s⁻¹ • smoothCutoffGradient U b (fun z => spatialReal D v z ω))
      let J (ω : Ω) := t • smoothCutoffCurl U b (fun z => spatialReal D w z ω)
      let k := ((2 * p : ℕ) : ℝ≥0∞)
      ∀ G : Ω → EdgeField U, G = F ∨ G = J →
      (∀ e e' : Edge U, edgeDirection e = edgeDirection e' →
        lInfinityDist (edgeBase e) (edgeBase e') ≤ 2 * R + 1 →
        MemLp (fun ω => G ω e - G ω e') k (law D) ∧
          lpNorm (fun ω => G ω e - G ω e') k (law D) ≤ C / s ^ q) ∧
      ∀ i : Fin (W * N) × Fin (W * N),
        let X := fun ω => restrictTileEdge (W * N) r (Nat.mul_pos hW hN) hr i (G ω) -
          datumConstant Q (WithLp.fst (blockMeanDatum W N r hW hN hr (G ω) (G ω) (enclosingTile i)))
        MemLp X k (law D) ∧ lpNorm X k (law D) ≤ 2 * (C / s ^ q) := by
  obtain ⟨C, hC, n₀, hn₀, hvar⟩ := exists_planar_cutoffTrial_variation S E hcross hS p a hp ha hpower
  let C' := (2 * C) * (2 * (10 * K ^ a + 1560 * K))
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨C', hC', n₀, hn₀, ?_⟩
  intro n hn m hnm W N r hW hN hr x B d q b s L hs hL hb hx hd R μ hR hn' hscale hρ hh hI
    U Q t u v w F J k G hG
  have hs₀ := zero_lt_one.trans_le hs
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have ht : |t| ≤ 1 := by
    rw [abs_of_nonneg (by dsimp [t]; positivity : 0 ≤ t)]
    exact inv_le_one_of_one_le₀ ((Real.le_sqrt (by norm_num) hs₀.le).2 (by simpa using hs))
  have hsi : |s⁻¹| ≤ 1 := by rw [abs_of_nonneg (by positivity : 0 ≤ s⁻¹)]; exact inv_le_one_of_one_le₀ hs
  have hbound := long_trial_variation_factor_le hs (by linarith only [hR] : 0 < R) hL
    (by exact_mod_cast hb : 0 < (b : ℝ)) hK hx hd hnm hn' hscale hρ hh hI
  have hbound' := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ 2 * C)
  rw [← mul_assoc (2 * C) (2 * R), show 2 * C * (2 * R) = C * (4 * R) by ring,
    ← mul_div_assoc] at hbound'
  have hsub (e e' : Edge U) (he : edgeDirection e = edgeDirection e')
      (hxy : lInfinityDist (edgeBase e) (edgeBase e') ≤ 2 * R + 1) :
      MemLp (fun ω => G ω e - G ω e') k (law D) ∧
        (eLpNorm (fun ω => G ω e - G ω e') k (law D)).toReal ≤ C' / s ^ q := by
    obtain ⟨hf, hfb, hj, hjb⟩ := hvar n hn m hnm hμ U hb he
      (hxy.trans (show 2 * R + 1 ≤ 4 * R by linarith only [hR]))
    rcases hG with rfl | rfl
    · simp only [F, edgeField_smul_apply]
      exact scaled_trial_sub_le (scaled_trial_sub_le ⟨hf, hfb.trans hbound'⟩ hsi) ht
    · simp only [J, edgeField_smul_apply]
      exact scaled_trial_sub_le ⟨hj, hjb.trans hbound'⟩ ht
  constructor
  · intro e e' he hxy
    have h := hsub e e' he hxy
    rw [← toReal_eLpNorm h.1.1]
    exact h
  · intro i
    exact lpNorm_sub_blockMean_le hp (by positivity) hW hN hr G i
      (fun e e' he hxy => hsub e e' he (hxy.trans (show R ≤ 2 * R + 1 by linarith only [hR])))

end
end SquareIce.FiniteCell.ShortInterval
