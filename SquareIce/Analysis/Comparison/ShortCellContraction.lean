import SquareIce.Analysis.Comparison.ShortCellEnergy

/-! # The fixed-cutoff contraction for the short planar comparison -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal
open MeasureTheory Set
open Filter
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge SaturatedActualPhase
open SquareIce.TorusLimit SquareIce.Components SquareIce.RaySpinka

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem lpNorm_two_eq_sqrt_integral_norm_sq
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf, Real.sqrt_eq_rpow]
  norm_num

private theorem raw_cell_quadratic_le_four_of_matrix
    (U : Rect) (g : Face U → ℝ) {ν s t : ℝ} (hν : 0 < ν) (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹)
    (h : ((4 : Mat) - normalizedCellMatrix4 U g ν hν t).PosSemidef) (X : Datum2) :
    inner ℝ X (SquareIce.CelisoDuality.cellCoarse U g ν hν X) ≤
      4 * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2) := by
  let Y := datumDiagonalScale t⁻¹ X
  let y := datum2Coordinates Y
  let b := datum2Basis.reindex (finSumFinEquiv (m := 2) (n := 2))
  have hy : (EuclideanSpace.equiv (Fin 4) ℝ).symm y = b.repr Y := by ext i; rfl
  have hq := quadratic_le_of_posSemidef_sub h y
  rw [show y = datum2Coordinates Y from rfl, normalizedCellMatrix4_quadratic,
    normalizedCellCoarse_inner_self] at hq
  have hXY : datumDiagonalScale t Y = X := by
    apply pair_ext <;> simp [Y, datumDiagonalScale, smul_smul, ht]
  rw [hXY] at hq
  have hright : star y ⬝ᵥ ((4 : Mat) *ᵥ y) = 4 * ‖Y‖ ^ 2 := by
    calc
      _ = 4 * (star y ⬝ᵥ y) := by simp
      _ = 4 * ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm y‖ ^ 2 := by rw [← dotProduct_self_eq_norm_sq_euc4]; rfl
      _ = _ := by rw [hy, b.repr.norm_map]
  rw [hright] at hq
  have hti : (t⁻¹) ^ 2 = s := by rw [inv_pow, hts, inv_inv]
  have hY : ‖Y‖ ^ 2 = s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2 := by
    change ‖pair (t⁻¹ • WithLp.fst X) ((t⁻¹)⁻¹ • WithLp.snd X)‖ ^ 2 = _
    rw [inv_inv, norm_pair_sq, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hti, hts]
  simpa only [hY] using hq

/-- The fine cells in the nested contraction are exactly the translated
cells from the simultaneous good event. -/
theorem planar_nested_restrict_matrix_le_four
    {N M k r : ℕ} (hN : 0 < N) (hM : 0 < M) (hk : 0 < k) (hr : 0 < r)
    {R L : ℝ} (hRL : R ≤ L) {K : ℕ} (hK : L - 2 ≤ (K : ℝ) + 1)
    {ν s t d Hcap : ℝ} (hν : 0 < ν) (hs : 0 < s) (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1 / 4) (hscale : Hcap / s + Hcap ^ 2 / s ^ 2 ≤ 1 / 1000) :
    let P := N * M
    let hP := Nat.mul_pos hN hM
    let _ : NeZero P := ⟨hP.ne'⟩
    let Z (j : Fin P × Fin P) := planarChangedCellTileData hk hr
      ((((j.1.val : ℤ) * (k*r : ℕ)), ((j.2.val : ℤ) * (k*r : ℕ)))) hRL hK
    let H (ω : Ω) := (planarChangedCellTileData (Nat.mul_pos hP hk) hr 0 hRL hK ω).cutoffHeight
    let hkr := Nat.mul_pos hk hr
    let hMkr := Nat.mul_pos hM hkr
    let V := smallSquare (k*r) hkr
    let U := largeSquare N (M*(k*r)) hN hMkr
    let g := cellData (Iic (L - 2)) K (Iic_subset_Iic.mpr hK) U 0
    ∀ {ω : Ω}, ω ∈ CelnewGoodEvent.celnewGoodEvent (s := s) Z H ν hν t
      (CelnewGoodEvent.celnewMeanMatrix d) Hcap →
      ∀ (q : Fin N × Fin N) (j : Fin M × Fin M),
        ((4 : Mat) - normalizedCellMatrix4 V
          (restrictTileFace M (k*r) hM hkr j
            (restrictTileFace N (M*(k*r)) hN hMkr q (g.toFun ω))) ν hν t).PosSemidef := by
  intro P hP _ Z H hkr hMkr V U g ω hω q j
  let _ : NeZero (N * M) := ⟨hP.ne'⟩
  let i : Fin (N * M) × Fin (N * M) := (tileIndex q.1 j.1, tileIndex q.2 j.2)
  have h' := planar_nested_goodEvent_matrix_le_four (P := N*M) hk hr 0 hRL hK hν hs ht hts hd hd₁ hscale (ω := ω)
  dsimp only at h'
  simp only [zero_add] at h'
  have hmat := h' hω i
  let I := Iic (L - 2)
  let hI : I ⊆ Iic ((K : ℝ) + 1) := Iic_subset_Iic.mpr hK
  let x : Lattice := (((q.1.val : ℤ) * (M*(k*r) : ℕ)), ((q.2.val : ℤ) * (M*(k*r) : ℕ)))
  let y : Lattice := (((j.1.val : ℤ) * (k*r : ℕ)), ((j.2.val : ℤ) * (k*r : ℕ)))
  let z : Lattice := (((i.1.val : ℤ) * (k*r : ℕ)), ((i.2.val : ℤ) * (k*r : ℕ)))
  have hz : z = y + x := by
    apply Prod.ext <;> simp [z, y, x, i, tileIndex, Nat.cast_add, Nat.cast_mul] <;> ring
  have hU : restrictTileFace N (M*(k*r)) hN hMkr q (g.toFun ω) =
      (cellData I K hI (largeSquare M (k*r) hM hkr) 0).toFun (augTranslate x ω) :=
    restrictTile_cellData_eq I K hI N (M*(k*r)) hN hMkr q ω
  have hV : restrictTileFace M (k*r) hM hkr j
      ((cellData I K hI (largeSquare M (k*r) hM hkr) 0).toFun (augTranslate x ω)) =
        (cellData I K hI V 0).toFun (augTranslate y (augTranslate x ω)) :=
    restrictTile_cellData_eq I K hI M (k*r) hM hkr j (augTranslate x ω)
  rw [hU, hV, ← augTranslate_add, ← hz]
  rw [show (cellData I K hI V 0).toFun (augTranslate z ω) =
      (planarChangedCellTileData hk hr z hRL hK ω).newField by
    rw [planarChangedCellTileData_eq_augTranslate hk hr z hRL hK]; rfl]
  exact hmat

/-- The radius-cutoff client of the one-scale contraction. The second-moment
bounds are required only at the origin. Stationarity gives them on every
translated intermediate cell. -/
theorem exists_planar_fixedCutoff_energy_contraction :
    ∃ (b₀ : ℕ) (C θ : ℝ), 1 ≤ b₀ ∧ 0 < C ∧ 0 < θ ∧ θ < 1 ∧
    ∀ (D : StationaryModel) (L : ℝ) (K : ℕ) (hK : L - 2 ≤ (K : ℝ) + 1)
      (N M k r : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k) (hr : 0 < r)
      (ν : ℝ) (hν : 0 < ν) (s : ℝ), ν ≤ s →
      3 ^ b₀ ≤ N → C * s / ν ≤ (M : ℝ) → r ∣ M * k →
      ∀ (ε H : ℝ), 0 ≤ ε → 0 ≤ H →
      let U := largeSquare N (M*k) hN (Nat.mul_pos hM hk)
      let Q := smallSquare (M*k) (Nat.mul_pos hM hk)
      let V := smallSquare k hk
      let g (W : Rect) := cellData (Iic (L - 2)) K (Iic_subset_Iic.mpr hK) W 0
      let t := (Real.sqrt s)⁻¹
      ∀ (G : Set Ω), MeasurableSet G →
      (∀ ω ∈ G, ∀ (q : Fin N × Fin N) (j : Fin M × Fin M),
        ((4 : Mat) - normalizedCellMatrix4 V
          (restrictTileFace M k hM hk j (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q ((g U).toFun ω)))
          ν hν t).PosSemidef) →
      (∀ W ∈ ({Q, U} : Set Rect), lpNorm (fun ω => normalizedCellMatrix4 W ((g W).toFun ω) ν hν t - 1) 2 (law D) ≤ ε) →
      (∫ ω, cellHeightMaximum U ((g U).toFun ω) ^ 2 ∂law D) ≤ H ^ 2 →
      ∀ p : EuclideanSpace ℝ (Fin 2),
      let energy (W : Rect) := ∫ ω, dualCellEnergy W ((g W).toFun ω) ν hν
        (datumDiagonalScale t (pair p p)) ∂law D
      energy U ≤ θ * energy (smallSquare r hr) + C * ε ^ 2 * ‖p‖ ^ 2 +
        C * (2 + ε) * ‖p‖ ^ 2 * ((N : ℝ)⁻¹ * (1 + ν⁻¹ * H) + Real.sqrt ((law D).real Gᶜ)) := by
  obtain ⟨b₀, C, θ, hb₀, hC, hθ, hθ₁, hcon⟩ := exists_radius_fixedCutoff_contraction (by norm_num : (0 : ℝ) < 4)
  refine ⟨b₀, C, θ, hb₀, hC, hθ, hθ₁, ?_⟩
  intro D L K hK N M k r hN hM hk hr ν hν s hs hNbig hMbig hdiv ε H hε hH U Q V g t
    G hG hgood hnorm hheight p energy
  let _ : MeasurableSpace Mat := borel Mat
  let _ : BorelSpace Mat := ⟨rfl⟩
  let _ : MeasurableSpace (Datum2 →L[ℝ] Datum2) := borel _
  let _ : BorelSpace (Datum2 →L[ℝ] Datum2) := ⟨rfl⟩
  let hMk := Nat.mul_pos hM hk
  let I := Iic (L - 2)
  let hI : I ⊆ Iic ((K : ℝ) + 1) := Iic_subset_Iic.mpr hK
  have hs₀ := hν.trans_le hs
  have ht : t ≠ 0 := inv_ne_zero (Real.sqrt_pos_of_pos hs₀).ne'
  have hts : t ^ 2 = s⁻¹ := by
    dsimp only [t]
    rw [inv_pow, Real.sq_sqrt hs₀.le]
  have hnormalized (W : Rect) (hW : W ∈ ({Q, U} : Set Rect)) :
      (∫ ω, ‖normalizedCellCoarse W ((g W).toFun ω) ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ ε ^ 2 := by
    simp_rw [norm_normalizedCellCoarse_sub_id_eq_matrix]
    have h := hnorm W hW
    rw [lpNorm_two_eq_sqrt_integral_norm_sq ((g W).memLp_comp (μ := law D) 2
      (fun f => normalizedCellMatrix4 W f ν hν t - 1)).aestronglyMeasurable] at h
    exact (Real.sqrt_le_iff).mp h |>.2
  have herror (q : Fin N × Fin N) :
      (∫ ω, ‖normalizedCellCoarse Q (restrictTileFace N (M*k) hN hMk q ((g U).toFun ω)) ν hν t -
        ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ ε ^ 2 := by
    let z : Lattice := (((q.1.val : ℤ) * (M*k : ℕ)), ((q.2.val : ℤ) * (M*k : ℕ)))
    have he (ω : Ω) : restrictTileFace N (M*k) hN hMk q ((g U).toFun ω) =
        (g Q).toFun (augTranslate z ω) := restrictTile_cellData_eq I K hI N (M*k) hN hMk q ω
    simp_rw [he]
    exact (MeasurePreserving.integral_comp' (f := augTranslateEquiv z) (measurePreserving_augTranslate D z)
      (fun ω => ‖normalizedCellCoarse Q ((g Q).toFun ω) ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2)).trans_le
      (hnormalized Q (by simp))
  have hcontraction := hcon D (Iic (L - 2)) K (Iic_subset_Iic.mpr hK) N M k
    hN hM hk ν hν s hs hNbig hMbig ε p G hG
  dsimp only [g, U, V] at hgood
  dsimp only [g, U, Q, t, hMk] at herror
  specialize hcontraction (fun ω hω q j X =>
    raw_cell_quadratic_le_four_of_matrix (smallSquare k hk) _ hν ht hts (hgood ω hω q j) X) herror
  let A (ω : Ω) := normalizedCellCoarse U ((g U).toFun ω) ν hν t
  have hMnorm : Real.sqrt (∫ ω, ‖A ω‖ ^ 2 ∂law D) ≤ ε + 1 := by
    let J := ContinuousLinearMap.id ℝ Datum2
    have hA : MemLp A 2 (law D) := (g U).memLp_comp 2 (fun f => normalizedCellCoarse U f ν hν t)
    have hD : MemLp (A - fun _ => J) 2 (law D) := hA.sub (memLp_const J)
    have hAeq : A = (A - fun _ => J) + fun _ => J := by
      funext ω
      exact (sub_add_cancel (A ω) J).symm
    rw [← lpNorm_two_eq_sqrt_integral_norm_sq hA.aestronglyMeasurable]
    conv_lhs => rw [hAeq]
    apply (lpNorm_add_le hD (by norm_num : 1 ≤ (2 : ℝ≥0∞))).trans
    have hU := hnormalized U (by simp)
    have hB : lpNorm (A - fun _ => J) 2 (law D) ≤ ε := by
      rw [lpNorm_two_eq_sqrt_integral_norm_sq hD.aestronglyMeasurable]
      exact (Real.sqrt_le_iff).2 ⟨hε, hU⟩
    simpa [J] using add_le_add_right hB 1
  have hHnorm : Real.sqrt (∫ ω, cellHeightMaximum U ((g U).toFun ω) ^ 2 ∂law D) ≤ H :=
    (Real.sqrt_le_iff).2 ⟨hH, hheight⟩
  have htiled : energy Q ≤ energy (smallSquare r hr) := by
    obtain ⟨j, hj⟩ := hdiv
    have hq : M * k = j * r := hj.trans (Nat.mul_comm _ _)
    have hj₀ : 0 < j := by by_contra! h; simp [Nat.eq_zero_of_not_pos (not_lt.mpr h)] at hq; omega
    have hh := integral_dualCellEnergy_le_of_tiling D I K hI j r hj₀ hr ν hν (datumDiagonalScale t (pair p p))
    have he : Q = largeSquare j r hj₀ hr := by
      dsimp only [Q, smallSquare, largeSquare]
      congr
    change energy (largeSquare j r hj₀ hr) ≤ energy (smallSquare r hr) at hh
    rw [he]
    exact hh
  have hratio : (((M*k : ℕ) : ℝ) / ((N*(M*k) : ℕ) : ℝ)) = (N : ℝ)⁻¹ := by
    rw [show ((N*(M*k) : ℕ) : ℝ) = (N : ℝ) * ((M*k : ℕ) : ℝ) by exact Nat.cast_mul _ _]
    have hmk : ((M*k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hMk.ne'
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  dsimp only at hcontraction
  rw [hratio] at hcontraction
  change energy U ≤ θ * energy Q + C * ε ^ 2 * ‖p‖ ^ 2 + _ at hcontraction
  refine hcontraction.trans ?_
  have hMnorm' : 1 + Real.sqrt (∫ ω, ‖A ω‖ ^ 2 ∂law D) ≤ 2 + ε := by linarith only [hMnorm]
  gcongr

private theorem log_pow_le {s : ℝ} (hs : 1 ≤ s) {k : ℕ} (hk : k ≠ 0) :
    Real.log s ^ k ≤ (k : ℝ) ^ k * s := by
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have h := Real.log_le_rpow_div (zero_le_one.trans hs : 0 ≤ s) (inv_pos.mpr hk₀)
  calc
    _ ≤ (s ^ (k : ℝ)⁻¹ / (k : ℝ)⁻¹) ^ k := pow_le_pow_left₀ (Real.log_nonneg hs) h k
    _ = _ := by
      rw [div_inv_eq_mul, mul_pow, ← Real.rpow_natCast (s ^ (k : ℝ)⁻¹),
        ← Real.rpow_mul (zero_le_one.trans hs : 0 ≤ s), inv_mul_cancel₀ hk₀.ne', Real.rpow_one, mul_comm]

/-- The two conclusions of the short comparison follow from the initial
energy, the new second moments and the simultaneous probability bound. -/
theorem exists_planar_short_comparison_of_bounds {A : ℝ} (hA : 0 < A) :
    ∃ (b₀ : ℕ) (C d₀ S θ₁ : ℝ), 1 ≤ b₀ ∧ 0 < C ∧ 0 < d₀ ∧ d₀ ≤ 1 / 4 ∧
      Real.exp 1 ≤ S ∧ 0 < θ₁ ∧ θ₁ < 1 ∧
    ∀ (D : StationaryModel) (L : ℝ) (K : ℕ) (hK : L - 2 ≤ (K : ℝ) + 1)
      (N M k r : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k) (hr : 0 < r),
      ∀ {ν s d a b : ℝ} (hν : 1 ≤ ν), ν ≤ s → S ≤ s → 0 ≤ d → d ≤ d₀ →
      3 ^ b₀ ≤ N → C * s / ν ≤ (M : ℝ) → r ∣ M * k → s ^ 20 / 9 ≤ (N : ℝ) →
      let U := largeSquare N (M*k) hN (Nat.mul_pos hM hk)
      let Q := smallSquare (M*k) (Nat.mul_pos hM hk)
      let V := smallSquare k hk
      let g (W : Rect) := cellData (Iic (L - 2)) K (Iic_subset_Iic.mpr hK) W 0
      let hν₀ : 0 < ν := by linarith
      let t := (Real.sqrt s)⁻¹
      ∀ (G : Set Ω), MeasurableSet G → (law D).real Gᶜ ≤ A * s⁻¹ ^ 12 →
      (∀ ω ∈ G, ∀ (q : Fin N × Fin N) (j : Fin M × Fin M),
        ((4 : Mat) - normalizedCellMatrix4 V
          (restrictTileFace M k hM hk j (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q ((g U).toFun ω)))
          ν hν₀ t).PosSemidef) →
      (∀ W ∈ ({Q, U} : Set Rect), lpNorm (fun ω => normalizedCellMatrix4 W ((g W).toFun ω) ν hν₀ t - 1) 2 (law D) ≤
        A * (d + (Real.log s) ^ 2 / s)) →
      (∫ ω, cellHeightMaximum U ((g U).toFun ω) ^ 2 ∂law D) ≤ (A * s ^ 3) ^ 2 →
      (∀ p : EuclideanSpace ℝ (Fin 2),
        (∫ ω, dualCellEnergy (smallSquare r hr) ((g (smallSquare r hr)).toFun ω) ν hν₀
          (datumDiagonalScale t (pair p p)) ∂law D) ≤ (d / 2 + A * (Real.log s / s)) * ‖p‖ ^ 2) →
      (fun i j => ∫ ω, normalizedCellMatrix4 U ((g U).toFun ω) ν hν₀ t i j ∂law D) = Matrix.diagonal ![a, a, b, b] →
      2 * (a * b - 1) ≤ θ₁ * d + C * (Real.log s / s) ∧
        |s / b - s| ≤ C * (s * d + (Real.log s) ^ 2) := by
  obtain ⟨b₀, C₀, θ, hb₀, hC₀, hθ, hθ₁, hcon⟩ := exists_planar_fixedCutoff_energy_contraction
  let Ce := A + 54 * C₀ * A ^ 2 + C₀ * (2 + 5 * A) * (10 * (1 + A))
  have hCe : 0 < Ce := by dsimp only [Ce]; positivity
  obtain ⟨d₁, hd₁, S₁, _, halg⟩ := short_comparison_of_symmetric_energy hθ.le hθ₁ hA.le hCe.le
  let C := max C₀ (max (4 * Ce) (2 * A))
  let d₀ := min d₁ (1 / 4)
  let S := max S₁ (Real.exp 1)
  refine ⟨b₀, C, d₀, S, (1 + θ) / 2, hb₀, hC₀.trans_le (le_max_left _ _),
    lt_min hd₁ (by norm_num), min_le_right _ _, le_max_right _ _, by linarith only [hθ], by linarith only [hθ₁], ?_⟩
  intro D L K hK N M k r hN hM hk hr ν s d a b hν hνs hS hd hd₀ hNbig hMbig hdiv hNpow
    U Q V g hν₀ t G hG hprob hgood hnorm hheight hinit hmean
  have hs₀ := hν₀.trans_le hνs
  have hs₁ := hν.trans hνs
  have hlog : 1 ≤ Real.log s := (Real.le_log_iff_exp_le hs₀).2 ((le_max_right _ _).trans hS)
  have ht : t ≠ 0 := inv_ne_zero (Real.sqrt_pos_of_pos hs₀).ne'
  let ε := A * (d + (Real.log s) ^ 2 / s)
  let H := A * s ^ 3
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hm : C₀ * s / ν ≤ (M : ℝ) := (by
    gcongr; exact le_max_left _ _ : C₀ * s / ν ≤ C * s / ν).trans hMbig
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hp : ‖p‖ ^ 2 = 1 := by simp [p]
  have hex := hcon D L K hK N M k r hN hM hk hr ν hν₀ s hνs hNbig hm hdiv ε H hε hH
    G hG hgood hnorm hheight p
  have hfin := integral_normalized_dualCellEnergy_eq_of_mean (μ := law D) (g U) hν₀ ht hmean p
  have hb : |b - 1| ≤ ε := by
    have hb := abs_mean_normalized_flux_sub_one_le (μ := law D) (g U) hν₀ (t := t)
    dsimp only at hb
    have he := congrFun (congrFun hmean (2 : Fin 4)) (2 : Fin 4)
    norm_num [Matrix.diagonal_apply_eq] at he
    exact (he ▸ hb).trans (hnorm U (by simp))
  have hNinv : (N : ℝ)⁻¹ ≤ 9 * s⁻¹ ^ 5 := by
    have hpow : s ^ (5 : ℕ) ≤ s ^ (20 : ℕ) := pow_le_pow_right₀ hs₁ (by decide)
    have he : s ^ 5 / 9 ≤ (N : ℝ) := (div_le_div_of_nonneg_right hpow (by norm_num)).trans hNpow
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    have ht := (inv_le_inv₀ hn (by positivity : 0 < s ^ 5 / 9)).mpr he
    rw [inv_div, div_eq_mul_inv, ← inv_pow] at ht
    exact ht
  have hinv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs₁
  have hνi := inv_le_one_of_one_le₀ hν
  have hbound : (N : ℝ)⁻¹ * (1 + ν⁻¹ * H) ≤ 9 * (1 + A) * s⁻¹ ^ 2 := by
    have hH' : 1 + ν⁻¹ * H ≤ (1 + A) * s ^ 3 := by
      dsimp only [H]
      have h₃ : 1 ≤ s ^ 3 := one_le_pow₀ hs₁
      calc
        _ ≤ 1 + 1 * (A * s ^ 3) := by gcongr
        _ ≤ _ := by linarith only [h₃]
    refine (mul_le_mul hNinv hH' (by positivity) (by positivity)).trans_eq ?_
    field_simp [hs₀.ne']
  have htail : Real.sqrt ((law D).real Gᶜ) ≤ (1 + A) * s⁻¹ ^ 2 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, hprob.trans ?_⟩
    rw [mul_pow, ← pow_mul]
    have ha : A ≤ (1 + A) ^ 2 := by linarith only [hA.le, sq_nonneg A]
    exact mul_le_mul ha (pow_le_pow_of_le_one (by positivity) hinv (by decide : 2 * 2 ≤ 12))
      (by positivity) (by positivity)
  have hεmax : ε ≤ 5 * A := by
    have hl : Real.log s ^ 2 / s ≤ 4 := by
      have h := log_pow_le hs₁ (k := 2) (by decide)
      norm_num at h
      exact (div_le_iff₀ hs₀).2 h
    have hd₄ := hd₀.trans (min_le_right _ _)
    dsimp only [ε]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hd₄ hl) hA.le, hA.le]
  have hεsq : ε ^ 2 ≤ (54 * A ^ 2) * (d ^ 2 + Real.log s / s) := by
    have hlog3 : Real.log s ^ 3 ≤ 27 * s := by
      have h := log_pow_le hs₁ (k := 3) (by decide)
      norm_num at h
      exact h
    have hf : (Real.log s ^ 2 / s) ^ 2 ≤ 27 * (Real.log s / s) := by
      have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hs₀).2 hlog3)
        (show 0 ≤ Real.log s / s by positivity)
      exact (show (Real.log s ^ 2 / s) ^ 2 = (Real.log s ^ 3 / s) * (Real.log s / s) by ring).le.trans h
    have h₀ : (d + Real.log s ^ 2 / s) ^ 2 ≤ 2 * (d ^ 2 + (Real.log s ^ 2 / s) ^ 2) :=
      add_sq_le
    rw [show ε = A * (d + Real.log s ^ 2 / s) from rfl, mul_pow]
    refine (mul_le_mul_of_nonneg_left h₀ (sq_nonneg A)).trans ?_
    have h := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2 * A ^ 2 by positivity)
    linarith only [h, mul_nonneg (sq_nonneg A) (sq_nonneg d)]
  have hrem : (N : ℝ)⁻¹ * (1 + ν⁻¹ * H) + Real.sqrt ((law D).real Gᶜ) ≤
      (10 * (1 + A)) * (Real.log s / s) := by
    have hsinv : s⁻¹ ^ 2 ≤ Real.log s / s := by
      rw [pow_two, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hinv.trans hlog) (by positivity)
    exact (add_le_add hbound htail).trans ((by ring : _ = 10 * (1 + A) * s⁻¹ ^ 2).le.trans
      (mul_le_mul_of_nonneg_left hsinv (by positivity)))
  dsimp only at hex
  rw [hfin, hp] at hex
  simp only [mul_one] at hex
  have hi := hinit p
  rw [hp] at hi
  simp only [mul_one] at hi
  have hbal : a + b - 2 ≤ θ / 2 * d + Ce * (d ^ 2 + Real.log s / s) := by
    refine hex.trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hi hθ.le
    have h₂ := mul_le_mul_of_nonneg_left hεsq hC₀.le
    have h₃ := mul_le_mul (add_le_add_right hεmax 2) hrem
      (by positivity : 0 ≤ (N : ℝ)⁻¹ * (1 + ν⁻¹ * H) + Real.sqrt ((law D).real Gᶜ)) (by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₃ hC₀.le
    have h₅ := mul_le_mul_of_nonneg_right hθ₁.le (show 0 ≤ A * (Real.log s / s) by positivity)
    have h₆ : 0 ≤ (A + C₀ * (2 + 5 * A) * (10 * (1 + A))) * d ^ 2 := by positivity
    dsimp only [Ce]
    linarith only [h₁, h₂, h₄, h₅, h₆]
  obtain ⟨hd', hs'⟩ := halg ((le_max_left _ _).trans hS) hd (hd₀.trans (min_le_left _ _)) hb hbal
  have hCd : 4 * Ce ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCs : 2 * A ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · exact hd'.trans (add_le_add_right (mul_le_mul_of_nonneg_right hCd (by positivity)) _)
  · exact hs'.trans (mul_le_mul_of_nonneg_right hCs (by positivity))

/-- Short comparison for a nested family satisfying the scale inequalities.
The initial and final diagonal mean matrices are stated in the old
normalization. The probability and energy estimates use the actual cutoffs. -/
theorem exists_planar_short_comparison_of_scales
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (hmix : ConditionalLocalMixing D)
    {C₀ C₁ C₂ C₃ C₄ K₀ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hC₃ : 0 < C₃) (hC₄ : 0 < C₄) (hK₀ : 0 ≤ K₀) :
    ∃ (b₀ : ℕ) (C d₀ s₀ θ₁ : ℝ),
      1 ≤ b₀ ∧ 0 < C ∧ 0 < d₀ ∧ Real.exp 1 ≤ s₀ ∧ 0 < θ₁ ∧ θ₁ < 1 ∧
      let η := planarCellAveragingExponent D hmix
      ∀ (N M k r : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k) (hr : 0 < r),
      Odd N → Odd M → Odd k → Odd r →
      ∀ {R L : ℝ}, 1 ≤ R → ∀ (hRL : R ≤ L) {K K' : ℕ}
      (hK : R - 2 ≤ (K : ℝ) + 1) (hK' : L - 2 ≤ (K' : ℝ) + 1)
      {ν s x y d a b : ℝ} (hν : 1 ≤ ν), ν ≤ s → s₀ ≤ s → 0 ≤ d → d ≤ d₀ →
      3 ^ b₀ ≤ N → C * s / ν ≤ (M : ℝ) → s ^ 20 / 9 ≤ (N : ℝ) →
      1 + Real.log (2 + R) ≤ C₀ * s ^ 2 →
      4 ≤ (r : ℝ) → (r : ℝ) ≤ R / 16 →
      (BandMoments.bandJ R L : ℝ) ≤ C₁ * Real.log s →
      9 + Real.logb 2 (2 + ((N * M * k : ℕ) : ℝ) ^ 2) ≤ C₂ * Real.log s →
      17 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ C₃ * s ^ 2 →
      1 + Real.log (2 + L) ≤ C₄ * s ^ 2 →
      2 + Real.logb 2 (2 + ((N * (M * (k*r)) : ℕ) : ℝ) ^ 2) ≤ C₄ * s ^ 2 →
      (r : ℝ) / R ≤ 10 * s ^ (-x) → 3296 ≤ x * S.beta →
      4 * (r + K + 3) ≤ k * r → ((r + K + 3 : ℕ) : ℝ) / r ≤ 10 * s ^ y →
      s ^ (max (y + 808 / η) (808 / 4)) ≤ (k : ℝ) →
      ((N * M : ℕ) : ℝ) ^ 2 ≤ K₀ * s ^ 46 →
      let Q := smallSquare r hr
      let U := smallSquare (N * (M * (k*r))) (by positivity)
      let hν₀ : 0 < ν := by linarith
      let t := (Real.sqrt s)⁻¹
      (fun i j => ∫ ω, normalizedCellMatrix4 Q
        ((cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q 0).toFun ω) ν hν₀ t i j ∂law D) =
        CelnewGoodEvent.celnewMeanMatrix d →
      (fun i j => ∫ ω, normalizedCellMatrix4 U
        ((cellData (Iic (L - 2)) K' (Iic_subset_Iic.mpr hK') U 0).toFun ω) ν hν₀ t i j ∂law D) =
        Matrix.diagonal ![a, a, b, b] →
      2 * (a * b - 1) ≤ θ₁ * d + C * (Real.log s / s) ∧
        |s / b - s| ≤ C * (s * d + (Real.log s) ^ 2) := by
  obtain ⟨Cₘ, hCₘ, hmom⟩ :=
    exists_lpNorm_planarChangedCell_sub_one_le_of_scales S E hcross hS hf hmix hC₀ hC₁ hC₂ hC₃
  obtain ⟨CH, Cg, hCH, hCg, hgood⟩ :=
    exists_measureReal_planarChangedCell_good_compl_le S E hcross hS hf hmix hC₀ hC₁ hC₂ hC₃ hC₂.le hK₀
  obtain ⟨Ci, hCi, hinitial⟩ := exists_integral_planar_initial_energy_le_of_scales S E hcross hS hf hC₀ hC₁ hC₃
  obtain ⟨Ah, Bh, hAh, hBh, hmomh⟩ := RealPlanarRadiusCutoff.exists_planarBand_and_cutoff_factorial_bounds D E hcross hS hf
  have hBh' : 0 < Bh := zero_lt_one.trans_le hBh
  have hconst : 0 ≤ (1 + Ah) * (16 * Bh * C₄) * C₄ ^ 2 := by positivity
  let A := 1 + Cₘ + Cg + Ci + (1 + Ah) * (16 * Bh * C₄) * C₄ ^ 2
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hCₘ, hCg, hCi, hconst]
  obtain ⟨b₀, C, d₀, s₁, θ, hb₀, hC, hd₀, hd₄, hs₁, hθ, hθ₁, hfinal⟩ :=
    exists_planar_short_comparison_of_bounds (zero_lt_one.trans_le hA)
  have hsmall := (isLittleO_log_rpow_rpow_atTop (s := 1) 3 (by norm_num)).def
    (show 0 < (2000 * CH)⁻¹ by positivity)
  obtain ⟨s₂, hs₂⟩ := eventually_atTop.1 hsmall
  let s₀ := max s₁ (max s₂ (Real.exp (58 / Real.log 2)))
  refine ⟨b₀, C, d₀, s₀, θ, hb₀, hC, hd₀,
    hs₁.trans (le_max_left _ _), hθ, hθ₁, ?_⟩
  intro η N M k r hN hM hk hr hNo hMo hko hro R L hR hRL K K' hK hK' ν s x y d a b hν hνs hs₀ hd hd'
    hN₀ hM₀ hNpow hRlog hr₄ hrR hJ hlogs hrlog hLlog hUlog hratio hβ hsize hobs hpow hcount Q U hν₀ t hold hnew
  let P := N * M
  let hP := Nat.mul_pos hN hM
  let hPk := Nat.mul_pos hP hk
  let hMk := Nat.mul_pos hM hk
  let hkr := Nat.mul_pos hk hr
  let I := Iic (L - 2)
  let hI : I ⊆ Iic ((K' : ℝ) + 1) := Iic_subset_Iic.mpr hK'
  have hs := hs₁.trans ((le_max_left _ _).trans hs₀)
  have hsp : 0 < s := hν₀.trans_le hνs
  have hsone := hν.trans hνs
  have hlog : 1 ≤ Real.log s := (Real.le_log_iff_exp_le hsp).2 hs
  have ht : t ≠ 0 := inv_ne_zero (Real.sqrt_pos_of_pos hsp).ne'
  have hts : t ^ 2 = s⁻¹ := by dsimp only [t]; rw [inv_pow, Real.sq_sqrt hsp.le]
  have hdq := hd'.trans hd₄
  have hwidth : 58 ≤ Real.log 2 * Real.log s := by
    have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have he : Real.exp (58 / Real.log 2) ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs₀
    rw [mul_comm]
    exact (div_le_iff₀ h₂).1 ((Real.le_log_iff_exp_le hsp).2 he)
  have hcap : (CH * Real.log s ^ 3) / s + (CH * Real.log s ^ 3) ^ 2 / s ^ 2 ≤ 1 / 1000 := by
    have hh := hs₂ s (((le_max_left _ _).trans (le_max_right _ _)).trans hs₀)
    have h3 : Real.log s ^ (3 : ℝ) = Real.log s ^ (3 : ℕ) := Real.rpow_natCast _ 3
    have hnonneg : 0 ≤ Real.log s ^ (3 : ℕ) := pow_nonneg (zero_le_one.trans hlog) _
    simp only [Real.rpow_one, h3, Real.norm_eq_abs, abs_of_pos hsp, abs_of_nonneg hnonneg] at hh
    have hbound : CH * Real.log s ^ 3 / s ≤ 1 / 2000 := by
      apply (div_le_iff₀ hsp).2
      calc
        _ ≤ CH * ((2000 * CH)⁻¹ * s) := mul_le_mul_of_nonneg_left hh hCH.le
        _ = _ := by field_simp [hCH.ne']
    have hnon : 0 ≤ CH * Real.log s ^ 3 / s := by positivity
    rw [← div_pow]
    linarith only [hbound, pow_le_pow_left₀ hnon hbound 2]
  have hgrid {j : ℕ} (hj : j ≤ N * M * k) :
      9 + Real.logb 2 (2 + (j : ℝ) ^ 2) ≤ C₂ * Real.log s := by
    have h : Real.logb 2 (2 + (j : ℝ) ^ 2) ≤ Real.logb 2 (2 + ((N*M*k : ℕ) : ℝ) ^ 2) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      exact add_le_add_right (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hj) 2) 2
    exact (add_le_add_right h 9).trans (by simpa only [add_comm] using hlogs)
  have hgk : k ≤ N * M * k := Nat.le_mul_of_pos_left _ hP
  have hgMk : M*k ≤ N * M * k := by simpa [Nat.mul_assoc] using Nat.le_mul_of_pos_left (M*k) hN
  have hpw {j : ℕ} (hj : k ≤ j) :
      s ^ (max (y + 808 / η) (808 / 4)) ≤ (j : ℝ) :=
    hpow.trans (Nat.cast_le.mpr hj)
  have hsz {j : ℕ} (hj : k ≤ j) : 4 * (r + K + 3) ≤ j * r :=
    hsize.trans (Nat.mul_le_mul_right r hj)
  let _ : NeZero P := ⟨hP.ne'⟩
  let z (i : Fin P × Fin P) : Lattice := (((i.1.val : ℤ) * (k*r : ℕ)), ((i.2.val : ℤ) * (k*r : ℕ)))
  let Z (i : Fin P × Fin P) := planarChangedCellTileData hk hr (z i) hRL hK'
  let H (ω : Ω) := (planarChangedCellTileData hPk hr 0 hRL hK' ω).cutoffHeight
  let G := CelnewGoodEvent.celnewGoodEvent (s := s) Z H ν hν₀ t (CelnewGoodEvent.celnewMeanMatrix d) (CH * Real.log s ^ 3)
  have hcard : (Fintype.card (Fin P × Fin P) : ℝ) ≤ K₀ * s ^ 46 := by
    simpa only [Fintype.card_prod, Fintype.card_fin, ← pow_two, Nat.cast_pow, P] using hcount
  have hLgrid : Real.logb 2 (2 + ((P*k : ℕ) : ℝ) ^ 2) ≤ C₂ * Real.log s := by linarith only [hlogs]
  obtain ⟨hG, hGp⟩ := hgood z 0 k (P*k) r hk hPk hr hko hro hR hRL hK' hK hν hνs hs hts hd hdq
    hRlog hr₄ hrR hJ (hgrid hgk) hrlog hLgrid hratio hβ hsize hobs hpow hcard hwidth hold
  have hGm (ω : Ω) (hω : ω ∈ G) :=
    planar_nested_restrict_matrix_le_four hN hM hk hr hRL hK' hν₀ hsp ht hts hd hdq hcap (ω := ω) hω
  have hCmom : Cₘ ≤ A := by dsimp only [A]; linarith only [hCₘ, hCg, hCi, hconst]
  have hCprob : Cg ≤ A := by dsimp only [A]; linarith only [hCₘ, hCg, hCi, hconst]
  have hCinit : Ci ≤ A := by dsimp only [A]; linarith only [hCₘ, hCg, hCi, hconst]
  have hAll (j : ℕ) (hj : 0 < j) (hjo : Odd j) (hjk : k ≤ j) (hjP : j ≤ P*k) :
      let W := largeSquare j r hj hr
      lpNorm (fun ω => normalizedCellMatrix4 W ((cellData I K' hI W 0).toFun ω) ν hν₀ t - 1) 2 (law D) ≤
        A * (d + Real.log s ^ 2 / s) := by
    have hh := hmom j r hj hr 0 hjo hro hR hRL hK' hK hν hνs hs hts hd hdq hRlog hr₄ hrR hJ
      (hgrid hjP) hrlog hratio hβ (hsz hjk) hobs (hpw hjk) hold
    refine hh.trans ?_
    calc
      _ ≤ d / 2 + A * (Real.log s ^ 2 / s) := by gcongr
      _ ≤ _ := by linarith only [mul_nonneg (show 0 ≤ A - 1 / 2 by linarith only [hA]) hd]
  let Vmid := smallSquare (M * (k*r)) (Nat.mul_pos hM hkr)
  have hv : Vmid = largeSquare (M*k) r hMk hr := by
    dsimp only [Vmid, smallSquare, largeSquare]
    congr 1
    exact (Nat.mul_assoc M k r).symm
  have hu : U = largeSquare (P*k) r hPk hr := by dsimp only [U, P, smallSquare, largeSquare]; congr 1; ring
  have hJmid : k ≤ M*k := Nat.le_mul_of_pos_left _ hM
  have hm2 (W : Rect) (hW : W ∈ ({Vmid, U} : Set Rect)) :
      lpNorm (fun ω => normalizedCellMatrix4 W ((cellData I K' hI W 0).toFun ω) ν hν₀ t - 1) 2 (law D) ≤
        A * (d + Real.log s ^ 2 / s) := by
    simp only [mem_insert_iff, mem_singleton_iff] at hW
    rcases hW with rfl | rfl
    · rw [hv]
      exact hAll (M*k) hMk (hMo.mul hko) hJmid hgMk
    · rw [hu]
      exact hAll (P*k) hPk ((hNo.mul hMo).mul hko) hgk le_rfl
  have hcumul (p : ℕ) (hp : 1 ≤ p) (w : Lattice) :
      (∫ ω, |RealPlanarRadiusCutoff.cylinder (Iic L) (candidates K' w) w ω| ^ (2*p) ∂D.π) ≤
        Ah * (Bh * (1 + Real.log (2 + L))) ^ p * ((2*p).factorial : ℝ) :=
    (hmomh p hp).2 L (hR.trans hRL) K' hK' w
  have hLlog₀ : 0 < 1 + Real.log (2 + L) := by
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (Real.log_nonneg (by linarith only [hR.trans hRL] : 1 ≤ 2 + L))
  have hHm := integral_planarCellHeightMaximum_sq_le D U 0 hK' hAh.le
    (B := Bh * (1 + Real.log (2 + L))) (by positivity) (fun w p hp => hcumul p hp w)
  dsimp only at hHm
  have heu : (Fintype.card (Face U) : ℝ) = ((N * (M * (k*r)) : ℕ) : ℝ) ^ 2 := by
    simp [U, Face, Fintype.card_prod, pow_two, partitionSquare]
  rw [heu] at hHm
  have hheight : (∫ ω, cellHeightMaximum U ((cellData I K' hI U 0).toFun ω) ^ 2 ∂law D) ≤ (A * s ^ 3) ^ 2 := by
    have hl : 0 ≤ 2 + Real.logb 2 (2 + ((N * (M * (k*r)) : ℕ) : ℝ) ^ 2) := by
      exact add_nonneg (by norm_num) (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        (le_add_of_le_of_nonneg (by norm_num) (sq_nonneg _)))
    have hcoef : (1 + Ah) * (16 * Bh * C₄) * C₄ ^ 2 ≤ A ^ 2 := by
      refine le_trans ?_ (le_self_pow₀ hA (by decide : 2 ≠ 0))
      dsimp only [A]; linarith only [hCₘ, hCg, hCi]
    refine hHm.trans ?_
    calc
      _ ≤ (1 + Ah) * (16 * (Bh * (C₄ * s ^ 2))) * (C₄ * s ^ 2) ^ 2 := by gcongr
      _ = ((1 + Ah) * (16 * Bh * C₄) * C₄ ^ 2) * s ^ 6 := by ring
      _ ≤ A ^ 2 * s ^ 6 := by gcongr
      _ = _ := by ring
  have hstart (p : EuclideanSpace ℝ (Fin 2)) := hinitial hr hR hRL hK' hK hν hνs hs hts hRlog hr₄ hrR hJ hrlog hratio hβ hold p
  refine hfinal D L K' hK' N M (k*r) r hN hM hkr hr hν hνs ((le_max_left _ _).trans hs₀) hd hd'
    hN₀ hM₀ ⟨M*k, by ring⟩ hNpow G hG (hGp.trans (mul_le_mul_of_nonneg_right hCprob (by positivity)))
    hGm hm2 hheight ?_ hnew
  intro p
  exact (hstart p).trans (by gcongr)


end
end SquareIce.FiniteCell.ShortInterval
