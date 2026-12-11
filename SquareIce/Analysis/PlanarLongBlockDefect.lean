import SquareIce.Analysis.PlanarLongBlockFlux
import SquareIce.Analysis.PlanarLongInsertionExpectation

/-! # Moment estimates for the data and the defect after insertion -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

open MeasureTheory Set
open scoped ENNReal NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.Components SquareIce.TorusLimit
open SquareIce.Analysis.O3WideCorrectorMacroMoments
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem lpNorm_four_of_eight [IsProbabilityMeasure μ] {X : α → ℝ} {B : ℝ}
    (h : MemLp X 8 μ ∧ lpNorm X 8 μ ≤ B) :
    MemLp X 4 μ ∧ lpNorm X 4 μ ≤ B := by
  have hle : (4 : ℝ≥0∞) ≤ 8 := by norm_num
  refine ⟨h.1.mono_exponent hle, le_trans ?_ h.2⟩
  rw [← toReal_eLpNorm h.1.1, ← toReal_eLpNorm h.1.1]
  exact ENNReal.toReal_mono h.1.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hle h.1.1)

private theorem lpNorm_datumMean_le (U : Rect) {F : α → EdgeField U} (hF : MemLp F 4 μ) :
    let p := fun ω => datumMean U (F ω)
    MemLp p 4 μ ∧ lpNorm p 4 μ ≤ lpNorm F 4 μ := by
  intro p
  refine ⟨hF.continuousLinearMap_comp (LinearMap.toContinuousLinearMap (datumMean U)), ?_⟩
  rw [← lpNorm_norm hF.1]
  apply lpNorm_mono_real hF.norm
  intro ω
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := sq_nonneg ‖datumConstant U (datumMean U (F ω)) - F ω‖
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (datumConstant U _),
    datum_constant_inner, datum_mean_constant, datum_constant_inner,
    real_inner_self_eq_norm_sq] at h
  change ‖datumMean U (F ω)‖ ^ 2 ≤ ‖F ω‖ ^ 2
  linarith only [h]

private theorem memLp_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} {f : α → E} (hf : MemLp f p μ) (T : E →ₗ[ℝ] F) :
    MemLp (fun ω => T (f ω)) p μ :=
  hf.continuousLinearMap_comp (LinearMap.toContinuousLinearMap T)

private theorem lpNorm_normalizedMean_le (U : Rect)
    {F H : α → EdgeField U} (hF : MemLp F 4 μ) (hH : MemLp H 4 μ)
    {s : ℝ} (hs : 0 ≤ s) :
    let P := fun ω => pair (datumMean U (F ω)) (datumMean U (H ω))
    let Z := fun ω => normalizedTileDatum s (P ω)
    MemLp P 4 μ ∧ MemLp Z 4 μ ∧
      lpNorm Z 4 μ ≤ Real.sqrt s * lpNorm F 4 μ + (Real.sqrt s)⁻¹ * lpNorm H 4 μ := by
  intro P Z
  let p := fun ω => datumMean U (F ω)
  let q := fun ω => datumMean U (H ω)
  have hp := lpNorm_datumMean_le U hF
  have hq := lpNorm_datumMean_le U hH
  have hm : AEStronglyMeasurable P μ :=
    (WithLp.prod_continuous_toLp 2 _ _).comp_aestronglyMeasurable (hp.1.1.prodMk hq.1.1)
  have hP : MemLp P 4 μ := by
    refine (hp.1.norm.add hq.1.norm).mono' hm (ae_of_all _ fun ω => ?_)
    change ‖pair (p ω) (q ω)‖ ≤ ‖p ω‖ + ‖q ω‖
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_pair_sq]
    nlinarith only [mul_nonneg (norm_nonneg (p ω)) (norm_nonneg (q ω))]
  have hZ : MemLp Z 4 μ :=
    (memLp_linear hP (datumDiagonalScale (Real.sqrt s))).continuousLinearMap_comp
      (datum2Basis.reindex (finSumFinEquiv (m := 2) (n := 2))).repr.toContinuousLinearEquiv.toContinuousLinearMap
  let X := Real.sqrt s • (fun ω => ‖p ω‖)
  let Y := (Real.sqrt s)⁻¹ • (fun ω => ‖q ω‖)
  have hX : MemLp X 4 μ := hp.1.norm.const_smul _
  have hY : MemLp Y 4 μ := hq.1.norm.const_smul _
  refine ⟨hP, hZ, (lpNorm_mono_real (hX.add hY) ?_).trans ((lpNorm_add_le hX (by norm_num)).trans ?_)⟩
  · intro ω
    change ‖normalizedTileDatum s (P ω)‖ ≤ Real.sqrt s * ‖p ω‖ + (Real.sqrt s)⁻¹ * ‖q ω‖
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_normalizedTileDatum_sq hs,
      add_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hs]
    change s * ‖p ω‖ ^ 2 + s⁻¹ * ‖q ω‖ ^ 2 ≤ _
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  · dsimp only [X, Y]
    rw [lpNorm_const_smul, lpNorm_const_smul, coe_nnnorm, coe_nnnorm, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity),
      lpNorm_norm hp.1.1, lpNorm_norm hq.1.1]
    exact add_le_add (mul_le_mul_of_nonneg_left hp.2 (by positivity))
      (mul_le_mul_of_nonneg_left hq.2 (by positivity))

/-- The normalized data on all intermediate squares have uniformly bounded
fourth moments at the natural primal and dual scales. -/
theorem lpNorm_normalizedBlockMeanDatum_le [IsProbabilityMeasure μ]
    {W N r : ℕ} (hW : 0 < W) (hN : 0 < N) (hr : 0 < r)
    {s A B : ℝ} (hs : 0 < s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (F J : α → EdgeField (largeSquare (W * N) r (Nat.mul_pos hW hN) hr))
    (g : α → Face (largeSquare (W * N) r (Nat.mul_pos hW hN) hr) → ℝ)
    (hF : ∀ e, MemLp (fun ω => F ω e) 8 μ ∧ lpNorm (fun ω => F ω e) 8 μ ≤ B / Real.sqrt s)
    (hJ : ∀ e, MemLp (fun ω => J ω e) 4 μ ∧ lpNorm (fun ω => J ω e) 4 μ ≤ B * Real.sqrt s)
    (hg : ∀ z, MemLp (fun ω => g ω z) 8 μ ∧ lpNorm (fun ω => g ω z) 8 μ ≤ A * s)
    (j : Fin W × Fin W) :
    let U := largeSquare (W * N) r (Nat.mul_pos hW hN) hr
    let H := fun ω => J ω - streamOperator U (g ω) (F ω)
    let P := fun ω => blockMeanDatum W N r hW hN hr (F ω) (H ω) j
    let Z := fun ω => normalizedTileDatum s (P ω)
    MemLp P 4 μ ∧ MemLp Z 4 μ ∧ lpNorm Z 4 μ ≤ (4 + 8 * A) * B := by
  intro U H P Z
  have hEq : U = largeSquare W (N * r) hW (Nat.mul_pos hN hr) := by
    simp only [U, largeSquare, partitionSquare, Nat.mul_assoc]
  let V := smallSquare (N * r) (Nat.mul_pos hN hr)
  let G (ω : α) := restrictTileEdge W (N * r) hW (Nat.mul_pos hN hr) j (hEq ▸ F ω)
  let Y (ω : α) := restrictTileEdge W (N * r) hW (Nat.mul_pos hN hr) j (hEq ▸ H ω)
  let E (e : Edge V) : Edge U := hEq.symm ▸ tileEdge W (N * r) hW (Nat.mul_pos hN hr) j e
  have hG : MemLp G 4 μ ∧ lpNorm G 4 μ ≤ 2 * (B / Real.sqrt s) := by
    apply lpNorm_edgeField_le_of_edges V G (p := 2) (by decide) (by positivity)
    intro e
    have he (ω : α) : G ω e = F ω (E e) := cast_edgeField_apply hEq _ _
    simp_rw [he]
    exact lpNorm_four_of_eight (hF _)
  have hY : MemLp Y 4 μ ∧ lpNorm Y 4 μ ≤
      2 * (B * Real.sqrt s + 4 * ((A * s) * (B / Real.sqrt s))) := by
    apply lpNorm_edgeField_le_of_edges V Y (p := 2) (by decide) (by positivity)
    intro e
    have he (ω : α) : Y ω e = J ω (E e) - streamOperator U (g ω) (F ω) (E e) :=
      cast_edgeField_apply hEq _ _
    simp_rw [he]
    have hk := lpNorm_streamOperator_edge_four_le U g F (by positivity) (by positivity) hg hF (E e)
    refine ⟨(hJ _).1.sub hk.1, ?_⟩
    exact (lpNorm_sub_le (hJ _).1 (by norm_num)).trans (add_le_add (hJ _).2 hk.2)
  obtain ⟨hp, hz, h⟩ := lpNorm_normalizedMean_le V hG.1 hY.1 hs.le
  refine ⟨hp, hz, h.trans ?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left hG.2 (Real.sqrt_nonneg s))
    (mul_le_mul_of_nonneg_left hY.2 (by positivity))).trans_eq ?_
  have hs' := Real.sqrt_pos.mpr hs
  field_simp
  rw [Real.sq_sqrt hs.le]
  ring


private theorem flux_variation_scales_le {A C B s : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B) (hs : 1 ≤ s) :
    2 * (B * s⁻¹ ^ 5 + 4 * (C * s⁻¹ ^ 100 * B + A * s * (B * s⁻¹ ^ 8))) ≤
      (2 * (1 + 4 * (C + A))) * B * s⁻¹ ^ 5 := by
  have hs₀ := zero_lt_one.trans_le hs
  have hsi : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have he : A * s * (B * s⁻¹ ^ 8) = A * B * s⁻¹ ^ 7 := by field_simp
  rw [he]
  calc
    _ ≤ 2 * (B * s⁻¹ ^ 5 + 4 * (C * s⁻¹ ^ 5 * B + A * B * s⁻¹ ^ 5)) := by
      have h₁ := pow_le_pow_of_le_one (inv_nonneg.mpr hs₀.le) hsi (by decide : 5 ≤ 100)
      have h₂ := pow_le_pow_of_le_one (inv_nonneg.mpr hs₀.le) hsi (by decide : 5 ≤ 7)
      gcongr
    _ = _ := by ring

private theorem insertion_variation_scales_le {D K V B s x y z : ℝ}
    (hD : 0 ≤ D) (hs : 1 ≤ s)
    (hx₀ : 0 ≤ x) (hy₀ : 0 ≤ y) (hz₀ : 0 ≤ z)
    (hx : x ≤ 2 * (B * s⁻¹ ^ 8)) (hy : y ≤ K * B * s⁻¹ ^ 5) (hz : z ≤ V * B) :
    D * (s ^ 6 * x ^ 2 + y ^ 2 + s⁻¹ ^ 199 * z ^ 2) ≤
      D * (4 + K ^ 2 + V ^ 2) * B ^ 2 * s⁻¹ ^ 10 := by
  have hs₀ := zero_lt_one.trans_le hs
  have hi := pow_le_pow_of_le_one (inv_nonneg.mpr hs₀.le) (inv_le_one_of_one_le₀ hs)
    (by decide : 10 ≤ 199)
  calc
    _ ≤ D * (s ^ 6 * (2 * (B * s⁻¹ ^ 8)) ^ 2 + (K * B * s⁻¹ ^ 5) ^ 2 +
        s⁻¹ ^ 10 * (V * B) ^ 2) := by gcongr
    _ = _ := by field_simp; ring

/-- At the long-comparison scales the fourth moment of each normalized
block datum is uniformly bounded. The expected area-weighted defect
is at most a constant times the inverse tenth power of the coefficient. -/
theorem exists_planar_block_moment_and_insertionDefect_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {C₀ C₁ C₂ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {W N r : ℕ} (hW : 0 < W) (hN : 0 < N) (hr : 0 < r)
      {R L : ℝ}, 1 ≤ R → ∀ (hRL : R ≤ L) {M : ℕ}
      (hM : L - 2 ≤ (M : ℝ) + 1) {ν s a : ℝ} (hν : 1 ≤ ν), ν ≤ s →
      4 ≤ (r : ℝ) → ((N * r + 2 : ℕ) : ℝ) ≤ R / 16 →
      1 + Real.log (2 + L) ≤ C₀ * s ^ 2 →
      (BandMoments.bandJ R L : ℝ) ≤ C₁ * s ^ 2 →
      9 + Real.logb 2 (2 + ((N * r + 2 : ℕ) : ℝ) ^ 2) ≤ C₂ * s ^ 2 →
      ((N * r + 2 : ℕ) : ℝ) / R ≤ 10 * s ^ (-a) → 1648 ≤ a * S.beta →
      ∀ {B : ℝ}, 0 ≤ B →
      ∀ (F J : Ω → EdgeField (largeSquare (W * N) r (Nat.mul_pos hW hN) hr)),
      (∀ e, MemLp (fun ω => F ω e) 8 (law D) ∧
        lpNorm (fun ω => F ω e) 8 (law D) ≤ B / Real.sqrt s) →
      (∀ e, MemLp (fun ω => J ω e) 4 (law D) ∧
        lpNorm (fun ω => J ω e) 4 (law D) ≤ B * Real.sqrt s) →
      (∀ e e', edgeDirection e = edgeDirection e' →
        lInfinityDist (edgeBase e) (edgeBase e') ≤ 2 * ((N * r : ℕ) : ℝ) + 1 →
        MemLp (fun ω => F ω e - F ω e') 4 (law D) ∧
          (eLpNorm (fun ω => F ω e - F ω e') 4 (law D)).toReal ≤ B * s⁻¹ ^ 8) →
      (∀ e e', edgeDirection e = edgeDirection e' →
        lInfinityDist (edgeBase e) (edgeBase e') ≤ ((N * r : ℕ) : ℝ) →
        MemLp (fun ω => J ω e - J ω e') 2 (law D) ∧
          (eLpNorm (fun ω => J ω e - J ω e') 2 (law D)).toReal ≤ B * s⁻¹ ^ 5) →
      let U := largeSquare (W * N) r (Nat.mul_pos hW hN) hr
      let Q := smallSquare r hr
      let T := planarChangedCellTileData (Nat.mul_pos hW hN) hr 0 hRL hM
      let Y := fun ω => J ω - streamOperator U ((T ω).newField - (T ω).oldField) (F ω)
      let P := fun ω => blockMeanDatum W N r hW hN hr (F ω) (Y ω)
      let Z := fun j ω => normalizedTileDatum s (P ω j)
      let hν₀ := zero_lt_one.trans_le hν
      (∀ j, MemLp (fun ω => P ω j) 2 (law D)) ∧
      (∀ j, MemLp (Z j) 4 (law D)) ∧ (∀ j, lpNorm (Z j) 4 (law D) ≤ C * B) ∧
      (∫ ω, ∑ q, tileMass (W * N) r (Nat.mul_pos hW hN) hr *
        insertionDefectEnergy Q ν hν₀ ((T ω).oldTile q) ((T ω).increment q)
          (P ω (enclosingTile q)) (restrictTileEdge (W * N) r (Nat.mul_pos hW hN) hr q (F ω))
          (restrictTileEdge (W * N) r (Nat.mul_pos hW hN) hr q (J ω)) ∂law D) ≤
        C * B ^ 2 * s⁻¹ ^ 10 := by
  obtain ⟨A, hA, hψ⟩ := exists_lpNorm_planar_increment_eight_le E hcross hS hf hC₁
  obtain ⟨C, hC, hosc⟩ := exists_lpNorm_planar_block_oscillation_le S E hcross hS hf hC₁ hC₂
  obtain ⟨D₁, hD₁, hd⟩ := exists_integral_planar_insertionDefectEnergy_le_of_scales
    S E hcross hS hf hC₀ hC₁ hC₂
  let K := 2 * (1 + 4 * (C + A))
  let V := 4 + 8 * A
  let D₂ := D₁ * (4 + K ^ 2 + V ^ 2)
  have hV : 0 < V := by dsimp [V]; positivity
  refine ⟨max V D₂, hV.trans_le (le_max_left _ _), ?_⟩
  intro W N r hW hN hr R L hR hRL M hM ν s a hν hνs hr₄ hbR hlog hJ hcard hratio hβ
    B hB F J hF hJ₀ hF' hJ' U Q T Y P Z hν₀
  have hs := hν.trans hνs
  have hs₀ := zero_lt_one.trans_le hs
  let hn := Nat.mul_pos hW hN
  let ψ := fun ω => (T ω).newField - (T ω).oldField
  have hg (z : Face U) : MemLp (fun ω => ψ ω z) 8 (law D) ∧
      lpNorm (fun ω => ψ ω z) 8 (law D) ≤ A * s := hψ hn hr hR hRL hM hs hJ z
  have hZ (j : Fin W × Fin W) := lpNorm_normalizedBlockMeanDatum_le hW hN hr hs₀
    hA.le hB F J ψ hF hJ₀ hg j
  have hP (j : Fin W × Fin W) : MemLp (fun ω => P ω j) 2 (law D) :=
    (hZ j).1.mono_exponent (by norm_num)
  refine ⟨hP, fun j => (hZ j).2.1, fun j => (hZ j).2.2.trans
    (mul_le_mul_of_nonneg_right (le_max_left V D₂) hB), ?_⟩
  have hrb : (r : ℝ) ≤ ((N * r + 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_add_right_of_le (Nat.le_mul_of_pos_left r hN) : r ≤ N * r + 2)
  have hcard' : 9 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ C₂ * s ^ 2 := by
    refine le_trans ?_ hcard
    apply add_le_add_right
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    gcongr
  have hratio' : (r : ℝ) / R ≤ 10 * s ^ (-a) :=
    (div_le_div_of_nonneg_right hrb (zero_le_one.trans hR)).trans hratio
  have hF₄ (e : Edge U) := lpNorm_four_of_eight (hF e)
  have hF₄' (e : Edge U) : MemLp (fun ω => F ω e) 4 (law D) ∧
      lpNorm (fun ω => F ω e) 4 (law D) ≤ B := by
    refine ⟨(hF₄ e).1, (hF₄ e).2.trans (div_le_self hB ?_)⟩
    exact Real.one_le_sqrt.mpr hs
  have hFm : MemLp F 4 (law D) :=
    (lpNorm_edgeField_le_of_edges U F (p := 2) (by decide) hB hF₄').1
  have hJm : MemLp J 4 (law D) :=
    (lpNorm_edgeField_le_of_edges U J (p := 2) (by decide) (by positivity) hJ₀).1
  let f := fun q ω => restrictTileEdge (W * N) r hn hr q (F ω)
  let j := fun q ω => restrictTileEdge (W * N) r hn hr q (J ω)
  let p := fun (q : Fin (W * N) × Fin (W * N)) ω => P ω (enclosingTile q)
  let G := fun q ω => insertionDefectEnergy Q ν hν₀ ((T ω).oldTile q)
    ((T ω).increment q) (p q ω) (f q ω) (j q ω)
  have hi (q) : Integrable (G q) (law D) := integrable_planar_insertionDefectEnergy hRL hM ν hν₀
    (P := fun ω q => p q ω) (fun q => hP (enclosingTile q))
    (hFm.mono_exponent (by norm_num)) (hJm.mono_exponent (by norm_num)) q
  have hb (q : Fin (W * N) × Fin (W * N)) : (∫ ω, G q ω ∂law D) ≤ D₂ * B ^ 2 * s⁻¹ ^ 10 := by
    let c := fun ω => (T ω).shearCentre q
    let z₀ := tileFace (W * N) r hn hr q (⟨0, hr⟩, ⟨0, hr⟩)
    have hc : MemLp c 4 (law D) ∧ lpNorm c 4 (law D) ≤ A * s :=
      lpNorm_four_of_eight (hg z₀)
    have hX := lpNorm_sub_blockMean_le (p := 2) (μ := law D)
      (by decide) (B := B * s⁻¹ ^ 8) (by positivity) hW hN hr F q
      (fun e e' he hdist => hF' e e' he (by linarith only [hdist, Nat.cast_nonneg (α := ℝ) (N * r)]))
    have hY := lpNorm_sub_blockMean_flux_le hW hN hr F J ψ c q
      (δ := C * s⁻¹ ^ 100) (B := B) (ε := B * s⁻¹ ^ 8) (η := B * s⁻¹ ^ 5)
      (by positivity) hB (by positivity) (by positivity) hc
      (hosc hn hr hR hRL hM hs (hr₄.trans hrb) hbR hJ
        (by linarith only [hcard]) hratio (by linarith only [hβ]) q)
      hF₄' hF' hJ'
    refine (hd hn hr hR hRL hM hν hνs hr₄ (hrb.trans hbR) hlog hJ hcard' hratio' hβ q
      (p q) (f q) (j q) hX.1 hY.1 (hZ (enclosingTile q)).2.1).trans ?_
    exact insertion_variation_scales_le hD₁.le hs lpNorm_nonneg lpNorm_nonneg
      lpNorm_nonneg hX.2 (hY.2.trans (flux_variation_scales_le hA.le hC.le hB hs))
      (hZ (enclosingTile q)).2.2
  let w := tileMass (W * N) r hn hr
  have hw : 0 ≤ w := tileMass_nonneg _ _ _ _
  change (∫ ω, ∑ q, w * G q ω ∂law D) ≤ _
  rw [integral_finsetSum _ (fun q _ => (hi q).const_mul w)]
  calc
    _ ≤ ∑ _q : Fin (W * N) × Fin (W * N), w * (D₂ * B ^ 2 * s⁻¹ ^ 10) := by
      apply Finset.sum_le_sum
      intro q _
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hb q) hw
    _ = D₂ * B ^ 2 * s⁻¹ ^ 10 := by
      rw [← Finset.sum_mul, show (∑ _q : Fin (W * N) × Fin (W * N), w) = 1 from
        Grid.sum_tileMass _ _ _ _, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (by positivity)

end
end SquareIce.FiniteCell.ShortInterval
