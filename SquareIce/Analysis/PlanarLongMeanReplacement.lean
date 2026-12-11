import SquareIce.Analysis.PlanarLongOldCellAveraging
import SquareIce.Analysis.PlanarLongCorrectorInsertion
import SquareIce.Analysis.PlanarShortCellEnergy
import SquareIce.Analysis.CellScaleIteration

/-! # Replacement of the old planar matrices on translated squares -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Set InnerProductSpace
open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal

namespace SquareIce.FiniteCell.ShortInterval

open SquareIce.CellGrid.Rect SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.FiniteCell.Grid SquareIce.TorusLimit SquareIce.RaySpinka
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

noncomputable section

private theorem lpNorm_two_le_of_fourth
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {A : α → F} (hA : MemLp A 4 μ) {C : ℝ} (hC : 0 ≤ C)
    (h : (∫ ω, ‖A ω‖ ^ 4 ∂μ) ≤ C ^ 4) :
    lpNorm A 2 μ ≤ C := by
  calc
    _ ≤ lpNorm A 4 μ := by
      rw [← toReal_eLpNorm hA.aestronglyMeasurable, ← toReal_eLpNorm hA.aestronglyMeasurable]
      exact ENNReal.toReal_mono hA.eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hA.aestronglyMeasurable)
    _ = (∫ ω, ‖A ω‖ ^ 4 ∂μ) ^ ((4 : ℝ)⁻¹) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hA.aestronglyMeasurable]
      norm_num
    _ ≤ (C ^ 4) ^ ((4 : ℝ)⁻¹) :=
      Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h (by norm_num)
    _ = C := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC]
      norm_num

/-- On each translated intermediate square the old matrices can be replaced
by their unconditional mean against any random data whose variation is small
in fourth moment. No independence between the data and the old matrices
is required. -/
theorem exists_integral_planarOldQuadratic_sub_mean_le_of_scales
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (hmix : ConditionalLocalMixing D) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      let η := planarCellAveragingExponent D hmix
      ∀ (N r : ℕ) (hN : 0 < N) (hr : 0 < r), Odd N → Odd r →
      ∀ (x : Lattice) {R L : ℝ}, 1 ≤ R → ∀ (hRL : R ≤ L) {M K : ℕ}
      (hM : L - 2 ≤ (M : ℝ) + 1) (hK : R - 2 ≤ (K : ℝ) + 1)
      {ν s t a : ℝ} (hν : 1 ≤ ν), ν ≤ s → t ^ 2 = s⁻¹ →
      1 + Real.log (2 + R) ≤ C₀ * s ^ 2 →
      4 * (r + K + 3) ≤ N * r →
      ((r + K + 3 : ℕ) : ℝ) / r ≤ 10 * s ^ a →
      s ^ (max (a + 808 / η) (808 / 4)) ≤ (N : ℝ) →
      let hν₀ : 0 < ν := zero_lt_one.trans_le hν
      let Q := smallSquare r hr
      let B (ω : Ω) := normalizedCellMatrix4 Q
        ((cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q 0).toFun ω) ν hν₀ t
      let mean : Mat := fun i j => ∫ ω, B ω i j ∂law D
      let A (q : Fin N × Fin N) (ω : Ω) :=
        Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
          ((planarChangedCellTileData hN hr x hRL hM ω).oldMatrix ν hν₀ t q - mean)
      ‖mean‖ ≤ 2 →
      ∀ (z : Ω → EuclideanSpace ℝ (Fin 4)) (Z : (Fin N × Fin N) → Ω → EuclideanSpace ℝ (Fin 4))
      {M₄ ε : ℝ}, 0 ≤ M₄ → 0 ≤ ε →
      MemLp z 4 (law D) → lpNorm z 4 (law D) ≤ M₄ →
      (∀ q, MemLp (Z q) 4 (law D)) → (∀ q, lpNorm (Z q) 4 (law D) ≤ M₄) →
      (∀ q, lpNorm (Z q - z) 4 (law D) ≤ ε) →
      |∫ ω, ∑ q, tileMass N r hN hr * inner ℝ (Z q ω) (A q ω (Z q ω)) ∂law D| ≤
        C * (s⁻¹ ^ 100 * M₄ ^ 2 + s * M₄ * ε) := by
  obtain ⟨C₁, hC₁, h₁⟩ :=
    exists_integral_planarChangedCell_oldAverage_fourth_le_of_scales D E hcross S hf hmix hC₀
  obtain ⟨C₂, hC₂, h₂⟩ := exists_uniform_planarCellMatrix4_norm_pow_le D E hcross S hf 3 hC₀
  let C := max (max 1 C₁) (2 * (max 1 C₂ + 2))
  have hC : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro η N r hN hr hn hro x R L hR hRL M K hM hK ν s t a hν hνs hts hlog
    hsize hsmall hlarge hν₀ Q B mean A hmean z Z M₄ ε hM₄ hε hz hzM hZ hZM hclose
  have hs : 1 ≤ s := hν.trans hνs
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  let w := tileMass N r hN hr
  have hw : 0 ≤ w := tileMass_nonneg N r hN hr
  have hsum : (∑ _q : Fin N × Fin N, w) = 1 := sum_tileMass N r hN hr
  let U := largeSquare N r hN hr
  let G := cellData (Iic (R - 2)) M (Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hM)) U x
  let T := planarChangedCellTileData hN hr x hRL hM
  let X (q : Fin N × Fin N) (ω : Ω) :=
    Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) ((T ω).oldMatrix ν hν₀ t q)
  have hX (q : Fin N × Fin N) : MemLp (X q) 4 (law D) :=
    G.memLp_comp 4 (fun g => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
      (normalizedCellMatrix4 Q (restrictTileFace N r hN hr q g) ν hν₀ t))
  have hA (q : Fin N × Fin N) : MemLp (A q) 2 (law D) :=
    G.memLp_comp 2 (fun g => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
      (normalizedCellMatrix4 Q (restrictTileFace N r hN hr q g) ν hν₀ t - mean))
  have hAC (q : Fin N × Fin N) : lpNorm (A q) 2 (law D) ≤ (max 1 C₂ + 2) * s := by
    have hx : (∫ ω, ‖X q ω‖ ^ 4 ∂law D) ≤ C₂ * s ^ 4 := by
      simp only [X, Matrix.l2_opNorm_toEuclideanCLM]
      refine (integral_planarChangedCellTileData_eq_origin hN hr D x hRL hM
        (fun V => ‖V.oldMatrix ν hν₀ t q‖ ^ 4)).trans_le ?_
      simp_rw [ChangedCellTileData.oldMatrix, planarChangedCell_oldTile_eq hN hr hRL hM hK]
      let F := cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q (tilePosition r q)
      let Y (ω : Ω) := ‖normalizedCellMatrix4 Q (F.toFun ω) ν hν₀ t‖ ^ 4
      have hi : Integrable Y (law D) :=
        F.integrable_comp (fun g => ‖normalizedCellMatrix4 Q g ν hν₀ t‖ ^ 4)
      change (∫ ω, Y ω ∂law D) ≤ _
      rw [integral_prod_symm _ hi]
      calc
        _ ≤ ∫ _ : Phase, C₂ * s ^ 4 ∂phaseLaw :=
          integral_mono hi.integral_prod_right (integrable_const _) (fun σ =>
            h₂ Q (tilePosition r q) σ hR hK hν hνs hts hlog)
        _ = _ := by simp
    have hx' : lpNorm (X q) 2 (law D) ≤ max 1 C₂ * s := by
      apply lpNorm_two_le_of_fourth (hX q) (by positivity)
      rw [mul_pow]
      exact hx.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by norm_num))) (by positivity))
    let c (_ : Ω) := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) mean
    have he : A q = X q - c := by
      funext ω
      simp only [A, X, T, c, Pi.sub_apply, map_sub]
    rw [he]
    have hX₂ : MemLp (X q) 2 (law D) := (hX q).mono_exponent (by norm_num)
    have hc : lpNorm c 2 (law D) = ‖mean‖ := by
      rw [show c = (fun _ : Ω => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) mean) from rfl,
        lpNorm_const (by norm_num) (by exact NeZero.ne _)]
      simp only [Matrix.l2_opNorm_toEuclideanCLM, probReal_univ, Real.one_rpow, mul_one]
    refine (lpNorm_sub_le hX₂ (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    rw [hc, add_mul]
    exact add_le_add hx' (hmean.trans (by linarith only [hs]))
  let Abar (ω : Ω) := ∑ q : Fin N × Fin N, w • A q ω
  have hAbar : MemLp Abar 4 (law D) :=
    G.memLp_comp 4 (fun g => ∑ q : Fin N × Fin N, w • Matrix.toEuclideanCLM
      (n := Fin 4) (𝕜 := ℝ) (normalizedCellMatrix4 Q (restrictTileFace N r hN hr q g) ν hν₀ t - mean))
  have he (ω : Ω) : Abar ω =
      Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) ((T ω).oldAverage ν hν₀ t - mean) := by
    let P := (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
    let Bq := (T ω).oldMatrix ν hν₀ t
    change (∑ q, w • P (Bq q - mean)) = P ((∑ q, w • Bq q) - mean)
    simp only [← map_smul, ← map_sum, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      hsum, one_smul]
  have hab : lpNorm Abar 2 (law D) ≤ max 1 C₁ * s⁻¹ ^ 100 := by
    apply lpNorm_two_le_of_fourth hAbar (by positivity)
    simp_rw [he, Matrix.l2_opNorm_toEuclideanCLM]
    refine (integral_planarChangedCellTileData_eq_origin hN hr D x hRL hM
      (fun V => ‖V.oldAverage ν hν₀ t - mean‖ ^ 4)).trans_le ?_
    refine (h₁ N r hN hr hn hro hR hRL hM hK hν hνs hts hlog hsize hsmall hlarge hmean).trans ?_
    rw [mul_pow, ← pow_mul, show 100 * 4 = 400 by decide]
    exact mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by norm_num))) (by positivity)
  refine (abs_integral_averaged_quadratic_le Finset.univ (fun _ => w) (fun _ _ => hw) hsum
    A z Z (by positivity) hM₄ hε hz hzM (fun q _ => hZ q) (fun q _ => hZM q)
    (fun q _ => hclose q) (fun q _ => hA q) (fun q _ => hAC q) hab).trans ?_
  rw [mul_add]
  apply add_le_add
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [← mul_assoc, mul_assoc (2 * _), mul_assoc (2 * _) (s * _)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The same error bound holds after summation over the intermediate squares.
The comparison datum may be different on each such square. -/
theorem exists_integral_planarOldQuadratic_nested_sub_mean_le
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (hmix : ConditionalLocalMixing D) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      let η := planarCellAveragingExponent D hmix
      ∀ (P N r : ℕ) (hP : 0 < P) (hN : 0 < N) (hr : 0 < r), Odd N → Odd r →
      ∀ (x : Lattice) {R L : ℝ}, 1 ≤ R → ∀ (hRL : R ≤ L) {M K : ℕ}
      (hM : L - 2 ≤ (M : ℝ) + 1) (hK : R - 2 ≤ (K : ℝ) + 1)
      {ν s t a : ℝ} (hν : 1 ≤ ν), ν ≤ s → t ^ 2 = s⁻¹ →
      1 + Real.log (2 + R) ≤ C₀ * s ^ 2 →
      4 * (r + K + 3) ≤ N * r →
      ((r + K + 3 : ℕ) : ℝ) / r ≤ 10 * s ^ a →
      s ^ (max (a + 808 / η) (808 / 4)) ≤ (N : ℝ) →
      let hν₀ : 0 < ν := zero_lt_one.trans_le hν
      let Q := smallSquare r hr
      let B (ω : Ω) := normalizedCellMatrix4 Q
        ((cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q 0).toFun ω) ν hν₀ t
      let mean : Mat := fun i j => ∫ ω, B ω i j ∂law D
      let hPN := Nat.mul_pos hP hN
      let A (q : Fin (P * N) × Fin (P * N)) (ω : Ω) :=
        Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
          ((planarChangedCellTileData hPN hr x hRL hM ω).oldMatrix ν hν₀ t q - mean)
      ‖mean‖ ≤ 2 →
      ∀ (z : (Fin P × Fin P) → Ω → EuclideanSpace ℝ (Fin 4))
      (Z : (Fin (P * N) × Fin (P * N)) → Ω → EuclideanSpace ℝ (Fin 4))
      {M₄ ε : ℝ}, 0 ≤ M₄ → 0 ≤ ε →
      (∀ j, MemLp (z j) 4 (law D)) → (∀ j, lpNorm (z j) 4 (law D) ≤ M₄) →
      (∀ q, MemLp (Z q) 4 (law D)) → (∀ q, lpNorm (Z q) 4 (law D) ≤ M₄) →
      (∀ j q, lpNorm (Z (tileFace P N hP hN j q) - z j) 4 (law D) ≤ ε) →
      |∫ ω, ∑ q, tileMass (P * N) r hPN hr * inner ℝ (Z q ω) (A q ω (Z q ω)) ∂law D| ≤
        C * (s⁻¹ ^ 100 * M₄ ^ 2 + s * M₄ * ε) := by
  obtain ⟨C, hC, h⟩ :=
    exists_integral_planarOldQuadratic_sub_mean_le_of_scales D E hcross S hf hmix hC₀
  refine ⟨C, hC, ?_⟩
  intro η P N r hP hN hr hn hro x R L hR hRL M K hM hK ν s t a hν hνs hts hlog
    hsize hsmall hlarge hν₀ Q B mean hPN A hmean z Z M₄ ε hM₄ hε hz hzM hZ hZM hclose
  let w := tileMass N r hN hr
  let W := tileMass P (N * r) hP (Nat.mul_pos hN hr)
  let e := C * (s⁻¹ ^ 100 * M₄ ^ 2 + s * M₄ * ε)
  have hw : 0 ≤ W := tileMass_nonneg P (N * r) hP (Nat.mul_pos hN hr)
  have hsum : (∑ _j : Fin P × Fin P, W) = 1 := sum_tileMass P (N * r) hP (Nat.mul_pos hN hr)
  have hmass : tileMass (P * N) r hPN hr = W * w := by
    have hp : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
    have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [W, w, tileMass, area, smallSquare, largeSquare, partitionSquare, Nat.cast_mul]
    field_simp
  let y (j : Fin P × Fin P) : Lattice :=
    x + (((j.1.val : ℤ) * (N * r : ℕ)), ((j.2.val : ℤ) * (N * r : ℕ)))
  let T := planarChangedCellTileData hPN hr x hRL hM
  let T' (j : Fin P × Fin P) := planarChangedCellTileData hN hr (y j) hRL hM
  let i := tileFace P N hP hN
  have hface (j : Fin P × Fin P) (q : Fin N × Fin N) (ω : Ω) :
      (T' j ω).oldTile q = (T ω).oldTile (i j q) := by
    funext f
    have he : tileFacePosition hN hr (y j) q f = tileFacePosition hPN hr x (i j q) f := by
      simp only [y, i, tileFacePosition, tileFace, tileIndex, Nat.cast_mul, Nat.cast_add]
      ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
    change phaseValue (Iic (R - 2)) M ω.2 (tileFacePosition hN hr (y j) q f) ω.1 =
      phaseValue (Iic (R - 2)) M ω.2 (tileFacePosition hPN hr x (i j q) f) ω.1
    rw [he]
  let F (q : Fin (P * N) × Fin (P * N)) (ω : Ω) := inner ℝ (Z q ω) (A q ω (Z q ω))
  let f (j : Fin P × Fin P) (ω : Ω) := ∑ q, w * F (i j q) ω
  have hbound (j : Fin P × Fin P) : |∫ ω, f j ω ∂law D| ≤ e := by
    have hj := h N r hN hr hn hro (y j) hR hRL hM hK hν hνs hts hlog
      hsize hsmall hlarge hmean (z j) (fun q => Z (i j q)) hM₄ hε (hz j) (hzM j)
      (fun q => hZ _) (fun q => hZM _) (hclose j)
    simp only [ChangedCellTileData.oldMatrix] at hj
    simp_rw [show ∀ q ω, (planarChangedCellTileData hN hr (y j) hRL hM ω).oldTile q =
      (T ω).oldTile (i j q) from hface j] at hj
    exact hj
  let G := cellData (Iic (R - 2)) M (Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hM))
    (largeSquare (P * N) r hPN hr) x
  have hA (q : Fin (P * N) × Fin (P * N)) : MemLp (A q) 2 (law D) :=
    G.memLp_comp 2 (fun g => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
      (normalizedCellMatrix4 Q (restrictTileFace (P * N) r hPN hr q g) ν hν₀ t - mean))
  have hFi (q : Fin (P * N) × Fin (P * N)) : Integrable (F q) (law D) :=
    (integral_inner_operator_bound (hA q) (hZ q) (hZ q)).1
  have hfi (j : Fin P × Fin P) : Integrable (f j) (law D) :=
    integrable_finsetSum _ fun q _ => (hFi (i j q)).const_mul w
  have he (ω : Ω) :
      (∑ q, tileMass (P * N) r hPN hr * F q ω) = ∑ j, W * f j ω := by
    refine (sum_tileFace P N hP hN (fun q => tileMass (P * N) r hPN hr * F q ω)).symm.trans ?_
    simp only [hmass, f, i, Finset.mul_sum, mul_assoc]
  change |∫ ω, ∑ q, tileMass (P * N) r hPN hr * F q ω ∂law D| ≤ e
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => (hfi j).const_mul W)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin P × Fin P, W * e := by
      apply Finset.sum_le_sum
      intro j _
      rw [integral_const_mul, abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (hbound j) hw
    _ = e := by rw [← Finset.sum_mul, hsum, one_mul]

/-- A triadic intermediate square large enough for spatial averaging, and a
dyadic lower radius for the comparison on that square. The discarded interval
has logarithmic length at most a constant times the logarithm of the coefficient. -/
theorem exists_long_planar_averaging_scales
    (x : ℕ) (hx : 1 ≤ x) {η M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∃ (B : ℕ) (C M : ℝ), 0 < C ∧ 0 < M ∧
      ∀ (k k' n l : ℕ) (s : ℝ), 160 ≤ s →
        let r : ℕ := 3 ^ k
        let L : ℕ := 3 ^ k'
        let R : ℝ := 2 ^ n
        let R' : ℝ := 2 ^ l
        let h := Real.log (R' / R)
        s ^ x / 10 ≤ R / r → R / r ≤ 10 * s ^ x →
        R' / L < 2 * s ^ x → M * Real.log s ≤ h →
        ∃ i j n₁ : ℕ, k' = k + i + j ∧ n ≤ n₁ ∧ n₁ ≤ l ∧
          let N : ℕ := 3 ^ i
          let P : ℕ := 3 ^ j
          let R₁ : ℝ := 2 ^ n₁
          let K := ⌈R⌉₊
          let a := (x : ℝ) + 1
          L = P * N * r ∧
          s ^ B ≤ (N : ℝ) ∧ (N : ℝ) ≤ 3 * s ^ B ∧
          4 * (r + K + 3) ≤ N * r ∧
          ((r + K + 3 : ℕ) : ℝ) / r ≤ 10 * s ^ a ∧
          s ^ (max (a + 808 / η) (808 / 4)) ≤ (N : ℝ) ∧
          s ^ x ≤ R₁ / (N * r : ℕ) ∧ R₁ / (N * r : ℕ) < 2 * s ^ x ∧
          Real.log (R₁ / R) ≤ C * Real.log s ∧
          h / 2 ≤ Real.log (R' / R₁) ∧ M₀ * Real.log s ≤ Real.log (R' / R₁) := by
  let a := (x : ℝ) + 1
  obtain ⟨B, hB⟩ := exists_nat_gt (max (a + 1) (max (a + 808 / η) (808 / 4)))
  let C := (B : ℝ) + 1
  let M := 2 * (C + M₀)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨B, C, M, hC, by dsimp only [M]; positivity, ?_⟩
  intro k k' n l s hs160 r L R R' h hlo hhi htop hlen
  have hs : 1 ≤ s := by linarith
  have hs₀ := zero_lt_one.trans_le hs
  have hlog : 0 < Real.log s := Real.log_pos (by linarith)
  have hsx : s ≤ s ^ x := le_self_pow₀ hs (by omega)
  have hr : 1 ≤ (r : ℝ) := by
    dsimp only [r]
    exact_mod_cast one_le_pow₀ (n := k) (by decide : 1 ≤ (3 : ℕ))
  have hr₀ := zero_lt_one.trans_le hr
  have hL : 0 < (L : ℝ) := by positivity
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR₀ := zero_lt_one.trans_le hR
  have hR' : 0 < R' := by positivity
  have hlo' := (le_div_iff₀ hr₀).1 hlo
  have hhi' := (div_le_iff₀ hr₀).1 hhi
  have htop' := (div_lt_iff₀ hL).1 htop
  have hrR : (r : ℝ) ≤ R := by
    refine (le_mul_of_one_le_left hr₀.le ?_).trans hlo'
    linarith only [hs160, hsx]
  obtain ⟨b, hb, hb'⟩ := exists_nat_pow_near (one_le_pow₀ hs (n := B)) (by norm_num : (1 : ℝ) < 3)
  let i := b + 1
  let N : ℕ := 3 ^ i
  have hN : s ^ B ≤ (N : ℝ) := by simpa only [N, i, Nat.cast_pow, Nat.cast_ofNat] using hb'.le
  have hN' : (N : ℝ) ≤ 3 * s ^ B := by
    rw [show (N : ℝ) = 3 ^ (b + 1) by simp only [N, i, Nat.cast_pow, Nat.cast_ofNat], pow_succ']
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  have hmix : s ^ (max (a + 808 / η) (808 / 4)) ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hs ((le_max_right _ _).trans hB.le)).trans
      (by simpa only [Real.rpow_natCast] using hN)
  have hN₀ : 0 < (N : ℝ) := by positivity
  have hNr : 0 < ((N * r : ℕ) : ℝ) := by positivity
  let K := ⌈R⌉₊
  have hD : ((r + K + 3 : ℕ) : ℝ) ≤ 6 * R := by
    push_cast
    dsimp only [K]
    linarith only [Nat.ceil_lt_add_one hR₀.le, hrR, hR]
  have hobs : ((r + K + 3 : ℕ) : ℝ) / r ≤ 10 * s ^ a := by
    calc
      _ ≤ 6 * (R / r) := by rw [← mul_div_assoc]; gcongr
      _ ≤ 6 * (10 * s ^ x) := by gcongr
      _ ≤ 10 * s ^ a := by
        dsimp only [a]
        rw [Real.rpow_add hs₀, Real.rpow_one, Real.rpow_natCast]
        nlinarith only [mul_le_mul_of_nonneg_left (show 6 ≤ s by linarith) (pow_nonneg hs₀.le x)]
  have hsize : 4 * (r + K + 3) ≤ N * r := by
    have h40 : 40 * s ^ a ≤ (N : ℝ) := by
      calc
        _ = s ^ a * 40 := mul_comm _ _
        _ ≤ s ^ a * s := mul_le_mul_of_nonneg_left (by linarith only [hs160]) (Real.rpow_nonneg hs₀.le a)
        _ = s ^ (a + 1) := by rw [Real.rpow_add hs₀ a 1, Real.rpow_one]
        _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hs ((le_max_left _ _).trans hB.le)).trans
          (by simpa only [Real.rpow_natCast] using hN)
    exact_mod_cast (show (4 : ℝ) * ((r + K + 3 : ℕ) : ℝ) ≤ (N : ℝ) * r by
      have hh := (div_le_iff₀ hr₀).1 hobs
      have hk := mul_le_mul_of_nonneg_right h40 hr₀.le
      nlinarith only [hh, hk])
  have hN10 : 10 ≤ (N : ℝ) := by
    have hB' : 0 < (B : ℝ) := lt_of_lt_of_le (by dsimp only [a]; positivity)
      ((le_max_left _ _).trans hB.le)
    have hb₀ : 0 < B := Nat.cast_pos.mp hB'
    exact (show 10 ≤ s by linarith).trans ((le_self_pow₀ hs hb₀.ne').trans hN)
  have hlogC : Real.log (60 * s ^ B) ≤ C * Real.log s := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h60 := Real.log_le_log (by norm_num : (0 : ℝ) < 60) (by linarith only [hs160] : 60 ≤ s)
    dsimp only [C]
    linarith only [h60]
  have hhalf : C * Real.log s ≤ h / 2 ∧ M₀ * Real.log s ≤ h / 2 := by
    unfold M at hlen
    constructor <;> nlinarith only [hlen, mul_nonneg hM₀.le hlog.le, mul_nonneg hC.le hlog.le]
  have hwide : 60 * s ^ B ≤ R' / R := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).1
    refine hlogC.trans (hhalf.1.trans ?_)
    linarith only [hhalf.1, mul_nonneg hC.le hlog.le]
  have hk : k + i ≤ k' := by
    have hlen' := (le_div_iff₀ hR₀).1 hwide
    have hNrL : (N : ℝ) * r ≤ L := by
      apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * s ^ x)).1
      calc
        _ ≤ 2 * s ^ x * ((3 * s ^ B) * r) := by gcongr
        _ = (60 * s ^ B) * (s ^ x / 10 * r) := by ring
        _ ≤ (60 * s ^ B) * R := mul_le_mul_of_nonneg_left hlo' (by positivity)
        _ ≤ _ := hlen'.trans htop'.le
    apply (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1
    rw [pow_add, mul_comm]
    simpa only [N, r, L, Nat.cast_pow, Nat.cast_ofNat] using hNrL
  let j := k' - (k + i)
  have hj : k' = k + i + j := by dsimp only [j]; omega
  obtain ⟨n₁, hn₁, hn₁'⟩ := ScaleIteration.exists_dyadic_cutoff (k + i) x hs
  let R₁ : ℝ := 2 ^ n₁
  have hR₁ : 0 < R₁ := by positivity
  have hNr' : ((N * r : ℕ) : ℝ) = 3 ^ (k + i) := by
    simp only [N, r, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_comm]
  rw [← hNr'] at hn₁ hn₁'
  have hRR₁ : R ≤ R₁ := by
    refine hhi'.trans (le_trans ?_ ((le_div_iff₀ hNr).1 hn₁))
    rw [Nat.cast_mul, mul_comm (10 : ℝ), mul_assoc (s ^ x) (10 : ℝ)]
    gcongr
  have hratio : R₁ / R ≤ 60 * s ^ B := by
    apply (div_le_iff₀ hR₀).2
    calc
      _ ≤ 2 * s ^ x * ((N * r : ℕ) : ℝ) := ((div_lt_iff₀ hNr).1 hn₁').le
      _ ≤ 2 * s ^ x * ((3 * s ^ B) * r) := by rw [Nat.cast_mul]; gcongr
      _ = (60 * s ^ B) * (s ^ x / 10 * r) := by ring
      _ ≤ _ := by gcongr
  have hlow := (Real.log_le_log (by positivity) hratio).trans hlogC
  have hR₁R' := (div_le_div_iff_of_pos_right hR₀).1 (hratio.trans hwide)
  have hadd : h = Real.log (R₁ / R) + Real.log (R' / R₁) := by
    dsimp only [h]
    rw [Real.log_div hR'.ne' hR₀.ne', Real.log_div hR₁.ne' hR₀.ne', Real.log_div hR'.ne' hR₁.ne']
    ring
  refine ⟨i, j, n₁, hj, (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hRR₁,
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hR₁R', ?_, hN, hN', hsize,
    hobs, hmix, hn₁, hn₁', hlow, ?_, ?_⟩
  · dsimp only [L, N, r]
    rw [hj, pow_add, pow_add]
    ring
  · linarith only [hadd, hlow, hhalf.1]
  · linarith only [hadd, hlow, hhalf.1, hhalf.2]

/-- For data constant on the intermediate squares the error from the old
matrices is of order $s^{-100}$ times the square of the fourth moment norm.
The new lower radius preserves at least half the logarithmic length. -/
theorem exists_long_planar_mean_replacement
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (hmix : ConditionalLocalMixing D) (x : ℕ) (hx : 1 ≤ x)
    {C₁ M₀ : ℝ} (hC₁ : 0 < C₁) (hM₀ : 0 < M₀) :
    ∃ (B : ℕ) (C M : ℝ), 0 < C ∧ 0 < M ∧
      ∀ (k k' n l : ℕ) {ν s d : ℝ} (hν : 1 ≤ ν), ν ≤ s → 160 ≤ s → 0 ≤ d → d ≤ 1 / 4 →
        let r : ℕ := 3 ^ k
        let L : ℕ := 3 ^ k'
        let R : ℝ := 2 ^ n
        let R' : ℝ := 2 ^ l
        let h := Real.log (R' / R)
        1 + Real.log R ≤ C₁ * s ^ 2 →
        s ^ x / 10 ≤ R / r → R / r ≤ 10 * s ^ x →
        R' / L < 2 * s ^ x → M * Real.log s ≤ h →
        let hr : 0 < r := by positivity
        let Q := smallSquare r hr
        let hν₀ : 0 < ν := zero_lt_one.trans_le hν
        let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) Q 0
        (fun i j => ∫ ω, rawCellMatrix4 Q (g.toFun ω) ν hν₀ i j ∂law D) =
          Matrix.diagonal ![s * (1 + d / 2), s * (1 + d / 2), s⁻¹, s⁻¹] →
        ∃ i j n₁ : ℕ, k' = k + i + j ∧ n ≤ n₁ ∧ n₁ ≤ l ∧
          let N : ℕ := 3 ^ i
          let P : ℕ := 3 ^ j
          let R₁ : ℝ := 2 ^ n₁
          L = P * N * r ∧
          s ^ B ≤ (N : ℝ) ∧ (N : ℝ) ≤ 3 * s ^ B ∧
          s ^ x ≤ R₁ / (N * r : ℕ) ∧ R₁ / (N * r : ℕ) < 2 * s ^ x ∧
          Real.log (R₁ / R) ≤ C * Real.log s ∧
          h / 2 ≤ Real.log (R' / R₁) ∧ M₀ * Real.log s ≤ Real.log (R' / R₁) ∧
          ∀ (y : Lattice) {T : ℝ} (hRT : R ≤ T) {K : ℕ}
          (hK : T - 2 ≤ (K : ℝ) + 1),
          let hPN : 0 < P * N := by positivity
          let G := planarChangedCellTileData hPN hr y hRT hK
          let A (q : Fin (P * N) × Fin (P * N)) (ω : Ω) :=
            Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
              ((G ω).oldMatrix ν hν₀ (Real.sqrt s)⁻¹ q - CelnewGoodEvent.celnewMeanMatrix d)
          ∀ (z : (Fin P × Fin P) → Ω → EuclideanSpace ℝ (Fin 4)) {M₄ : ℝ}, 0 ≤ M₄ →
          (∀ j, MemLp (z j) 4 (law D)) → (∀ j, lpNorm (z j) 4 (law D) ≤ M₄) →
          let Z := fun q : Fin (P * N) × Fin (P * N) => z (enclosingTile q)
          |∫ ω, ∑ q, tileMass (P * N) r hPN hr * inner ℝ (Z q ω) (A q ω (Z q ω)) ∂law D| ≤
            C * s⁻¹ ^ 100 * M₄ ^ 2 := by
  let η := planarCellAveragingExponent D hmix
  obtain ⟨B, C, M, hC, hM, hsc⟩ := exists_long_planar_averaging_scales x hx (η := η) hM₀
  have h₃ := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  obtain ⟨A₀, hA₀, hA⟩ := exists_integral_planarOldQuadratic_nested_sub_mean_le D E hcross S hf hmix
    (C₀ := C₁ + Real.log 3) (by positivity)
  refine ⟨B, max C A₀, M, hC.trans_le (le_max_left _ _), hM, ?_⟩
  intro k k' n l ν s d hν hνs hs₁₆₀ hd hd' r L R R' h hlog hlo hhi htop hlen hr Q hν₀ g hold
  have hs := hν.trans hνs
  have hs₀ := zero_lt_one.trans_le hs
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR₀ := zero_lt_one.trans_le hR
  have hlogR : 1 + Real.log (2 + R) ≤ (C₁ + Real.log 3) * s ^ 2 := by
    have h' := Real.log_le_log (by positivity : 0 < 2 + R) (show 2 + R ≤ 3 * R by linarith)
    rw [Real.log_mul (by norm_num) hR₀.ne'] at h'
    nlinarith only [h', hlog, mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hs) h₃.le]
  obtain ⟨i, j, n₁, hk, hn₁, hn₁', hL, hN, hN', hsize, hobs, hmix', hR₁, hR₁', hlow, hwide, hwide'⟩ :=
    hsc k k' n l s hs₁₆₀ hlo hhi htop hlen
  refine ⟨i, j, n₁, hk, hn₁, hn₁', hL, hN, hN', hR₁, hR₁',
    hlow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg hs)), hwide, hwide', ?_⟩
  intro y T hRT K hK hPN G A z M₄ hM₄ hz hzM Z
  let N : ℕ := 3 ^ i
  let P : ℕ := 3 ^ j
  let t := (Real.sqrt s)⁻¹
  have hP : 0 < P := by positivity
  have hN₀ : 0 < N := by positivity
  have hOdd : Odd (3 : ℕ) := by decide
  have hts : t ^ 2 = s⁻¹ := by dsimp only [t]; rw [inv_pow, Real.sq_sqrt hs₀.le]
  have hti : (t⁻¹) ^ 2 = s := by rw [inv_pow, hts, inv_inv]
  have holdn := normalizedCellMatrix4_mean_eq_of_raw (μ := law D) g (t := t) hν₀ hold
  rw [hts, hti, ← mul_assoc, inv_mul_cancel₀ hs₀.ne', one_mul, mul_inv_cancel₀ hs₀.ne'] at holdn
  let mean := CelnewGoodEvent.celnewMeanMatrix d
  have hmean : ‖mean‖ ≤ 2 := by
    calc
      ‖mean‖ = ‖(mean - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖mean - 1‖ + ‖(1 : Mat)‖ := norm_add_le _ _
      _ ≤ 2 := by
        rw [norm_one]
        linarith [CelnewGoodEvent.celnewMeanMatrix_norm_sub_one_le hd]
  have hmean' : ‖(show Mat from fun a b => ∫ ω, normalizedCellMatrix4 Q (g.toFun ω) ν hν₀ t a b
      ∂law D)‖ ≤ 2 := by rw [holdn]; exact hmean
  have hclose (j : Fin P × Fin P) (q : Fin N × Fin N) :
      lpNorm (Z (tileFace P N hP hN₀ j q) - z j) 4 (law D) ≤ 0 := by
    simp only [Z, enclosingTile_tileFace hP hN₀, sub_self, lpNorm_zero, le_refl]
  have hb := hA P N r hP hN₀ hr (hOdd.pow) (hOdd.pow) y hR hRT hK
    (by linarith [Nat.le_ceil R] : R - 2 ≤ (⌈R⌉₊ : ℝ) + 1) hν hνs hts hlogR hsize hobs hmix'
    hmean' z Z hM₄ (le_refl 0) hz hzM (fun q => hz _) (fun q => hzM _) hclose
  dsimp only at hb
  change |∫ ω, ∑ q, tileMass (P * N) r hPN hr * inner ℝ (Z q ω)
    (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) ((G ω).oldMatrix ν hν₀ t q -
      (show Mat from fun a b => ∫ v, normalizedCellMatrix4 Q (g.toFun v) ν hν₀ t a b ∂law D)) (Z q ω)) ∂law D| ≤
      A₀ * (s⁻¹ ^ 100 * M₄ ^ 2 + s * M₄ * 0) at hb
  rw [holdn, mul_zero, add_zero, ← mul_assoc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (sq_nonneg _))

end
end SquareIce.FiniteCell.ShortInterval
