import SquareIce.Analysis.Comparison.WideCorrectorGluing
import SquareIce.Analysis.FiniteCell.CellQuadraticAveraging
import SquareIce.Analysis.Comparison.ShortCellAveraging

/-! # Weighted corrector insertion for the long radius comparison -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume StationaryCellTrial
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem twice_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ε : ℝ} (hε : 0 < ε) (x y : H) :
    2 * inner ℝ x y ≤ ε * ‖x‖ ^ 2 + ε⁻¹ * ‖y‖ ^ 2 := by
  apply (mul_le_mul_iff_right₀ hε).mp
  rw [mul_add, ← mul_assoc ε ε⁻¹, mul_inv_cancel₀ hε.ne']
  nlinarith only [sq_nonneg (ε * ‖x‖ - ‖y‖), mul_le_mul_of_nonneg_left
    (real_inner_le_norm x y) hε.le]

/-- The two cross terms can be estimated with any positive loss in
the coefficient of the old cell energy. -/
theorem insertedCompetitor_energy_le (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : Face U → ℝ) (P : Datum2) (F J : EdgeField U) {ε : ℝ} (hε : 0 < ε) :
    streamEnergy ν (streamOperator U (fun x => g x + ψ x))
        (pair (insertedPrimal U ν hν g P F) (insertedDual U ν hν g ψ P J)) ≤
      (1 + ε) * inner ℝ P (CelisoDuality.cellCoarse U g ν hν P) +
      (1 + ε⁻¹) * insertionDefectEnergy U ν hν g ψ P F J := by
  let G := localGradient U ν hν g P
  let R := localFlux U ν hν g P - streamOperator U g G
  let X := macroPrimalDefect U P F
  let Y := macroResidualDefect U g ψ P F J - projectedCorrectorDefect U ν hν g ψ P
  have h₁ := mul_le_mul_of_nonneg_left (twice_inner_le hε G X) hν.le
  have h₂ := mul_le_mul_of_nonneg_left (twice_inner_le hε R Y) (inv_nonneg.mpr hν.le)
  have h := coarseOperator_energy ν hν (streamOperator U g)
    (datumConstant U) (potZero U) (solZero U) P
  change inner ℝ P (CelisoDuality.cellCoarse U g ν hν P) =
    ν * ‖G‖ ^ 2 + ν⁻¹ * ‖R‖ ^ 2 at h
  rw [streamEnergy_insertedCompetitor_eq_old_add_defects, h]
  change _ + 2 * ν * inner ℝ G X + 2 * ν⁻¹ * inner ℝ R Y +
    (ν * ‖X‖ ^ 2 + ν⁻¹ * ‖Y‖ ^ 2) ≤
      _ + (1 + ε⁻¹) * (ν * ‖X‖ ^ 2 + ν⁻¹ * ‖Y‖ ^ 2)
  linarith only [h₁, h₂]

/-- The normalized four-vector attached to physical data on a tile. -/
def normalizedTileDatum (s : ℝ) (P : Datum2) : Euc4 :=
  (datum2Basis.reindex (finSumFinEquiv (m := 2) (n := 2))).repr
    (datumDiagonalScale (Real.sqrt s) P)

theorem norm_normalizedTileDatum_sq {s : ℝ} (hs : 0 ≤ s) (P : Datum2) :
    ‖normalizedTileDatum s P‖ ^ 2 =
      s * ‖WithLp.fst P‖ ^ 2 + s⁻¹ * ‖WithLp.snd P‖ ^ 2 := by
  rw [normalizedTileDatum, LinearIsometryEquiv.norm_map]
  change ‖pair (Real.sqrt s • WithLp.fst P) ((Real.sqrt s)⁻¹ • WithLp.snd P)‖ ^ 2 = _
  rw [norm_pair_sq, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, inv_pow, Real.sq_sqrt hs]

private theorem normalizedTileDatum_quadratic (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 0 < s) (P : Datum2) :
    let Z := normalizedTileDatum s P
    inner ℝ Z (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
      (normalizedCellMatrix4 U g ν hν (Real.sqrt s)⁻¹) Z) =
    inner ℝ P (CelisoDuality.cellCoarse U g ν hν P) := by
  intro Z
  have hZ : Z.ofLp = datum2Coordinates (datumDiagonalScale (Real.sqrt s) P) := by
    funext i
    simp [Z, normalizedTileDatum, datum2Coordinates]
  have hi : datumDiagonalScale (Real.sqrt s)⁻¹ (datumDiagonalScale (Real.sqrt s) P) = P := by
    apply pair_ext <;> simp [smul_smul, (Real.sqrt_pos.mpr hs).ne']
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm,
    hZ, normalizedCellMatrix4_quadratic, normalizedCellCoarse_inner_self, hi]

private theorem old_quadratic_le_centered (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 0 < s) (P : Datum2) (B : Mat) :
    let Z := normalizedTileDatum s P
    inner ℝ P (CelisoDuality.cellCoarse U g ν hν P) ≤
      ‖B‖ * ‖Z‖ ^ 2 + inner ℝ Z (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
        (normalizedCellMatrix4 U g ν hν (Real.sqrt s)⁻¹ - B) Z) := by
  intro Z
  let T := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) B
  have h₀ : inner ℝ Z (T Z) ≤ ‖B‖ * ‖Z‖ ^ 2 := by
    calc
      _ ≤ ‖Z‖ * ‖T Z‖ := real_inner_le_norm _ _
      _ ≤ ‖Z‖ * (‖T‖ * ‖Z‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ = _ := by rw [show ‖T‖ = ‖B‖ from Matrix.l2_opNorm_toEuclideanCLM _]; ring
  rw [map_sub, sub_apply, inner_sub_right,
    ← normalizedTileDatum_quadratic U g ν hν hs P]
  linarith only [h₀]


variable {N r : ℕ} {hN : 0 < N} {hr : 0 < r}

/-- A trial with arbitrary old cell data. The centred matrix contribution
is kept with its sign for averaging over an intermediate square. -/
theorem normalizedCellMatrix4_le_inserted
    (D : ChangedCellTileData N r hN hr) (ν : ℝ) (hν : 0 < ν)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (B : Mat)
    (P : Fin N × Fin N → Datum2) (i : Fin 4)
    (F J : EdgeField (largeSquare N r hN hr)) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    let w := tileMass N r hN hr
    let t := (Real.sqrt s)⁻¹
    let X := datumDiagonalScale t (datum2Basis (finSumFinEquiv.symm i))
    let Z := fun q => normalizedTileDatum s (P q)
    let A := fun q => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (D.oldMatrix ν hν t q - B)
    macroPrimalDefect U X F ∈ potZero U →
    macroDualDefect U X J ∈ solZero U →
    normalizedCellMatrix4 U D.newField ν hν t i i ≤
      (1 + ε) * (‖B‖ * (∑ q, w * ‖Z q‖ ^ 2) +
        ∑ q, w * inner ℝ (Z q) (A q (Z q))) +
      (1 + ε⁻¹) * ∑ q, w * insertionDefectEnergy Q ν hν (D.oldTile q)
        (D.increment q) (P q) (restrictTileEdge N r hN hr q F) (restrictTileEdge N r hN hr q J) := by
  intro U Q w t X Z A hF hJ
  let ψ := D.newField - D.oldField
  have he : (fun x => D.oldField x + ψ x) = D.newField := by
    funext x
    simp [ψ]
  have h := cellCoarse_le_sum_tile_insertedCompetitorEnergy N r hN hr
    D.oldField ψ P X F J ν hν hF hJ
  rw [he] at h
  change inner ℝ (datum2Basis (finSumFinEquiv.symm i))
    (normalizedCellCoarse U D.newField ν hν t (datum2Basis (finSumFinEquiv.symm i))) ≤ _
  rw [normalizedCellCoarse_inner_self]
  refine h.trans ?_
  have hw : 0 ≤ w := tileMass_nonneg _ _ _ _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  let E := insertionDefectEnergy Q ν hν (D.oldTile q) (D.increment q) (P q)
    (restrictTileEdge N r hN hr q F) (restrictTileEdge N r hN hr q J)
  have hold := old_quadratic_le_centered Q (D.oldTile q) ν hν hs (P q) B
  change _ ≤ ‖B‖ * ‖Z q‖ ^ 2 + inner ℝ (Z q) (A q (Z q)) at hold
  have hen := insertedCompetitor_energy_le Q ν hν (D.oldTile q) (D.increment q) (P q)
    (restrictTileEdge N r hN hr q F) (restrictTileEdge N r hN hr q J) hε
  refine (mul_le_mul_of_nonneg_left (hen.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hold
      (by positivity : 0 ≤ 1 + ε)) ((1 + ε⁻¹) * E))) hw).trans_eq ?_
  dsimp only [E]
  ring

private theorem norm_datumMean_sq_le (U : Rect) (F : EdgeField U) :
    ‖datumMean U F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  have h := sq_nonneg ‖datumConstant U (datumMean U F) - F‖
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (datumConstant U _),
    datum_constant_inner, datum_mean_constant, datum_constant_inner,
    real_inner_self_eq_norm_sq] at h
  linarith only [h]

/-- Averaging the residual of the global stream on each tile keeps the
comparison with the scalar energy exact, including on shared edges. -/
def tileMeanDatum (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (F R : EdgeField (largeSquare N r hN hr)) (q : Fin N × Fin N) : Datum2 :=
  pair (datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q F))
    (datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q R))

theorem sum_norm_normalizedTileDatum_sq_le (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {s : ℝ} (hs : 0 ≤ s) (F R : EdgeField (largeSquare N r hN hr)) :
    (∑ q, tileMass N r hN hr *
      ‖normalizedTileDatum s (tileMeanDatum N r hN hr F R q)‖ ^ 2) ≤
        s * ‖F‖ ^ 2 + s⁻¹ * ‖R‖ ^ 2 := by
  rw [← sum_tileNormSq N r hN hr F, ← sum_tileNormSq N r hN hr R, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  rw [norm_normalizedTileDatum_sq hs]
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (norm_datumMean_sq_le _ (restrictTileEdge N r hN hr q F)) hs)
    (mul_le_mul_of_nonneg_left (norm_datumMean_sq_le _ (restrictTileEdge N r hN hr q R))
      (inv_nonneg.mpr hs))
  refine (mul_le_mul_of_nonneg_left h (tileMass_nonneg N r hN hr)).trans_eq ?_
  ring


/-- Index of the intermediate square containing a given fine tile. -/
def enclosingTile {P N : ℕ} (q : Fin (P * N) × Fin (P * N)) : Fin P × Fin P :=
  ((finProdFinEquiv.symm q.1).1, (finProdFinEquiv.symm q.2).1)

@[simp] theorem enclosingTile_tileFace {P N : ℕ} (hP : 0 < P) (hN : 0 < N)
    (j : Fin P × Fin P) (q : Fin N × Fin N) :
    enclosingTile (tileFace P N hP hN j q) = j := by
  have h (a : Fin P) (i : Fin N) : tileIndex a i = finProdFinEquiv (a, i) := by
    apply Fin.ext
    change a.val * N + i.val = i.val + N * a.val
    ring
  simp [enclosingTile, tileFace, h]

/-- Repeating each datum on all the fine tiles of an intermediate square
preserves its area-weighted average. -/
theorem sum_tileMass_enclosingTile (P N r : ℕ) (hP : 0 < P) (hN : 0 < N)
    (hr : 0 < r) (f : (Fin P × Fin P) → ℝ) :
    (∑ q : Fin (P * N) × Fin (P * N),
        tileMass (P * N) r (Nat.mul_pos hP hN) hr * f (enclosingTile q)) =
    ∑ j, tileMass P (N * r) hP (Nat.mul_pos hN hr) * f j := by
  let w := tileMass N r hN hr
  let W := tileMass P (N * r) hP (Nat.mul_pos hN hr)
  have hmass : tileMass (P * N) r (Nat.mul_pos hP hN) hr = W * w := by
    have hp : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [W, w, tileMass, area, smallSquare, largeSquare, partitionSquare, Nat.cast_mul]
    field_simp
  refine (sum_tileFace P N hP hN (fun q => tileMass (P * N) r (Nat.mul_pos hP hN) hr *
    f (enclosingTile q))).symm.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  have hsum : (∑ _q : Face (smallSquare N hN), w) = 1 := Grid.sum_tileMass N r hN hr
  calc
    _ = ∑ _q : Face (smallSquare N hN), W * w * f j := by
      apply Finset.sum_congr rfl
      intro q _
      rw [hmass, enclosingTile_tileFace hP hN j q]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]

/-- Tile data from the two global fields, averaged on intermediate squares. -/
def blockMeanDatum (P N r : ℕ) (hP : 0 < P) (hN : 0 < N) (hr : 0 < r)
    (F R : EdgeField (largeSquare (P * N) r (Nat.mul_pos hP hN) hr)) :
    Fin P × Fin P → Datum2 :=
  let e : largeSquare (P * N) r (Nat.mul_pos hP hN) hr =
      largeSquare P (N * r) hP (Nat.mul_pos hN hr) := by
    simp only [largeSquare, partitionSquare, Nat.mul_assoc]
  tileMeanDatum P (N * r) hP (Nat.mul_pos hN hr) (e ▸ F) (e ▸ R)

/-- A single datum on each intermediate square suffices for the scalar
energy estimate. The local flux datum averages the global residual. -/
theorem sum_norm_blockMeanDatum_sq_le (P N r : ℕ) (hP : 0 < P) (hN : 0 < N)
    (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s)
    (F R : EdgeField (largeSquare (P * N) r (Nat.mul_pos hP hN) hr)) :
    let p := blockMeanDatum P N r hP hN hr F R
    (∑ q : Fin (P * N) × Fin (P * N), tileMass (P * N) r (Nat.mul_pos hP hN) hr *
        ‖normalizedTileDatum s (p (enclosingTile q))‖ ^ 2) ≤
      s * ‖F‖ ^ 2 + s⁻¹ * ‖R‖ ^ 2 := by
  intro p
  have e : largeSquare (P * N) r (Nat.mul_pos hP hN) hr =
      largeSquare P (N * r) hP (Nat.mul_pos hN hr) := by
    simp only [largeSquare, partitionSquare, Nat.mul_assoc]
  have he {U V : Rect} (h : U = V) (G : EdgeField U) : ‖(h ▸ G : EdgeField V)‖ = ‖G‖ := by
    subst V
    rfl
  refine (sum_tileMass_enclosingTile P N r hP hN hr
    (fun j => ‖normalizedTileDatum s (p j)‖ ^ 2)).trans_le ?_
  have h := sum_norm_normalizedTileDatum_sq_le P (N * r) hP (Nat.mul_pos hN hr)
    hs (e ▸ F) (e ▸ R)
  rw [he e F, he e R] at h
  exact h


private theorem norm_four_terms_sq_le {H : Type*} [NormedAddCommGroup H]
    (x y z w : H) :
    ‖x - y - z - w‖ ^ 2 ≤ 4 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  have h : ‖x - y - z - w‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ :=
    (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
      (add_le_add_left (norm_sub_le _ _) _)) _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith only [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖z‖ - ‖w‖),
    sq_nonneg (‖x‖ + ‖y‖ - (‖z‖ + ‖w‖))]

/-- Bound the entire local insertion defect by deviations from the
prescribed constant fields and the oscillation of the new stream increment.
The bound works for the same datum on several adjacent fine tiles. -/
theorem insertionDefectEnergy_le_oscillation (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : Face U → ℝ) (P : Datum2) (F J : EdgeField U)
    {s : ℝ} (hs : 0 < s) (c : ℝ) {δ : ℝ} (hδ : ∀ x, |ψ x - c| ≤ δ) :
    let p := datumConstant U (WithLp.fst P)
    let q := datumConstant U (WithLp.snd P)
    let H := cellHeightMaximum U (fun x => g x + ψ x)
    let B := normalizedCellMatrix4 U g ν hν (Real.sqrt s)⁻¹
    let Z := normalizedTileDatum s P
    insertionDefectEnergy U ν hν g ψ P F J ≤
      (ν + 16 * ν⁻¹ * H ^ 2) * ‖F - p‖ ^ 2 +
      4 * ν⁻¹ * ‖J - q - streamOperator U (fun _ => c) p‖ ^ 2 +
      16 * (ν⁻¹) ^ 2 * δ ^ 2 * ‖B‖ * ‖Z‖ ^ 2 := by
  intro p q H B Z
  let u := oldCorrectorGradient U ν hν g P
  let K := streamOperator U (fun x => g x + ψ x)
  let C := streamOperator U (fun _ => c)
  let T := streamOperator U (fun x => ψ x - c)
  let Y := J - q - C p
  let X := F - p
  let L := (pot U).starProjection
  have hu : u ∈ potZero U := oldCorrectorGradient_mem_potZero U ν hν g P
  have hc : C u ∈ solZero U := (streamOperator_const_map_potZero U c) ⟨u, hu, rfl⟩
  have hz : L (C u) = 0 := (Submodule.starProjection_apply_eq_zero_iff (pot U)).2 hc
  have hadd : T + C = streamOperator U ψ := by
    dsimp only [T, C]
    rw [← streamOperator_add]
    simp
  have hD : projectedCorrectorDefect U ν hν g ψ P = L (T u) := by
    change L (streamOperator U ψ u) = _
    rw [← hadd, LinearMap.add_apply, map_add, hz, add_zero]
  have hR : macroResidualDefect U g ψ P F J = Y - K X - T p := by
    change J - streamOperator U ψ F - q - streamOperator U g X = _
    dsimp only [Y, K, X]
    rw [streamOperator_add, ← hadd]
    simp only [LinearMap.add_apply, map_sub]
    abel
  have hx : ‖K X‖ ≤ 2 * H * ‖X‖ := streamOperator_norm_apply_le _ _ _
    (abs_le_cellHeightMaximum _ _)
  have hp : ‖T p‖ ≤ 2 * δ * ‖p‖ := streamOperator_norm_apply_le _ _ _ hδ
  have hT : ‖L (T u)‖ ≤ 2 * δ * ‖u‖ :=
    ((pot U).norm_starProjection_apply_le _).trans (streamOperator_norm_apply_le _ _ _ hδ)
  have hdef : ‖Y - K X - T p - L (T u)‖ ^ 2 ≤
      4 * (‖Y‖ ^ 2 + (2 * H * ‖X‖) ^ 2 + (2 * δ * ‖p‖) ^ 2 + (2 * δ * ‖u‖) ^ 2) := by
    refine (norm_four_terms_sq_le _ _ _ _).trans ?_
    gcongr
  have horth : inner ℝ p u = 0 := by
    rw [show p = datumConstant U (WithLp.fst P) from rfl,
      datum_constant_inner, datum_mean_potZero U u hu, inner_zero_right]
  have hG : ‖localGradient U ν hν g P‖ ^ 2 = ‖p‖ ^ 2 + ‖u‖ ^ 2 := by
    have hh : localGradient U ν hν g P = p + u := by
      dsimp only [p, u, oldCorrectorGradient]
      abel
    rw [hh, norm_add_sq_real, horth]
    ring
  have hE : ‖p‖ ^ 2 + ‖u‖ ^ 2 ≤ ν⁻¹ * (‖B‖ * ‖Z‖ ^ 2) := by
    rw [← hG, ← div_eq_inv_mul, le_div_iff₀ hν, mul_comm]
    have he := coarseOperator_energy ν hν (streamOperator U g)
      (datumConstant U) (potZero U) (solZero U) P
    change inner ℝ P (CelisoDuality.cellCoarse U g ν hν P) =
      ν * ‖localGradient U ν hν g P‖ ^ 2 + ν⁻¹ *
        ‖localFlux U ν hν g P - streamOperator U g (localGradient U ν hν g P)‖ ^ 2 at he
    have he' := normalizedTileDatum_quadratic U g ν hν hs P
    let A := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) B
    calc
      _ ≤ inner ℝ P (CelisoDuality.cellCoarse U g ν hν P) := by
        rw [he]
        exact le_add_of_nonneg_right (by positivity)
      _ = inner ℝ Z (A Z) := he'.symm
      _ ≤ ‖Z‖ * ‖A Z‖ := real_inner_le_norm _ _
      _ ≤ ‖Z‖ * (‖A‖ * ‖Z‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ = _ := by rw [show ‖A‖ = ‖B‖ from Matrix.l2_opNorm_toEuclideanCLM _]; ring
  rw [insertionDefectEnergy, hR, hD]
  change ν * ‖X‖ ^ 2 + ν⁻¹ * ‖Y - K X - T p - L (T u)‖ ^ 2 ≤
    (ν + 16 * ν⁻¹ * H ^ 2) * ‖X‖ ^ 2 + 4 * ν⁻¹ * ‖Y‖ ^ 2 +
    16 * (ν⁻¹) ^ 2 * δ ^ 2 * ‖B‖ * ‖Z‖ ^ 2
  linarith only [mul_le_mul_of_nonneg_left hdef (inv_nonneg.mpr hν.le),
    mul_le_mul_of_nonneg_left hE (show 0 ≤ 16 * ν⁻¹ * δ ^ 2 by positivity)]

open MeasureTheory Set PhaseAugmented SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open scoped ENNReal

private theorem integral_product_le_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {X Y : α → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun ω => X ω * Y ω) μ ∧
      (∫ ω, X ω * Y ω ∂μ) ≤ lpNorm X 2 μ * lpNorm Y 2 μ := by
  let _ : ENNReal.HolderTriple 2 2 1 := holderSame (p := 2) (q := 1) (by norm_num) (by norm_num)
  have hi : Integrable (X * Y) μ := hX.integrable_mul hY
  refine ⟨hi, ?_⟩
  change (∫ ω, (X * Y) ω ∂μ) ≤ _
  refine (integral_mono hi hi.norm (fun _ => le_abs_self _)).trans ?_
  rw [← lpNorm_one_eq_integral_norm hi.aestronglyMeasurable]
  exact lpNorm_mul_le hX hY

private theorem lpNorm_square_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} [ENNReal.HolderTriple p p q] {X : α → ℝ} (hX : MemLp X p μ) :
    MemLp (fun ω => X ω ^ 2) q μ ∧ lpNorm (fun ω => X ω ^ 2) q μ ≤ lpNorm X p μ ^ 2 := by
  simp only [pow_two]
  exact ⟨hX.mul' hX, lpNorm_mul_le hX hX⟩

/-- The local insertion estimate under the planar law. Only moments of
the trial fields and the finite cutoff data enter the bound. -/
theorem integral_planar_insertionDefectEnergy_le
    (D : StationaryModel) {R L : ℝ} (hRL : R ≤ L) {M : ℕ}
    (hM : L - 2 ≤ (M : ℝ) + 1) {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s)
    (z : Lattice) (q : Fin N × Fin N)
    (P : Ω → Datum2) (F J : Ω → EdgeField (smallSquare r hr)) :
    let Q := smallSquare r hr
    let T := planarChangedCellTileData hN hr z hRL hM
    let p := fun ω => datumConstant Q (WithLp.fst (P ω))
    let X := fun ω => F ω - p ω
    let Y := fun ω => J ω - datumConstant Q (WithLp.snd (P ω)) -
      streamOperator Q (fun _ => (T ω).shearCentre q) (p ω)
    let H := fun ω => cellHeightMaximum Q ((T ω).newTile q)
    let δ := fun ω => (T ω).oscillation q
    let B := fun ω => ‖(T ω).oldMatrix ν hν (Real.sqrt s)⁻¹ q‖
    let Z := fun ω => normalizedTileDatum s (P ω)
    MemLp X 4 (law D) → MemLp Y 2 (law D) → MemLp Z 4 (law D) →
    (∫ ω, insertionDefectEnergy Q ν hν ((T ω).oldTile q) ((T ω).increment q)
        (P ω) (F ω) (J ω) ∂law D) ≤
      (ν + 16 * ν⁻¹ * lpNorm H 4 (law D) ^ 2) * lpNorm X 4 (law D) ^ 2 +
      4 * ν⁻¹ * lpNorm Y 2 (law D) ^ 2 +
      16 * (ν⁻¹) ^ 2 * lpNorm δ 8 (law D) ^ 2 * lpNorm B 4 (law D) * lpNorm Z 4 (law D) ^ 2 := by
  intro Q T p X Y H δ B Z hX hY hZ
  let _ : ENNReal.HolderTriple 8 8 4 := holderSame (p := 8) (q := 4) (by norm_num) (by norm_num)
  let _ : ENNReal.HolderTriple 4 4 2 := holderSame (p := 4) (q := 2) (by norm_num) (by norm_num)
  let μ := law D
  let f := fun ω => δ ω ^ 2 * B ω
  have hδ : MemLp δ 8 μ := memLp_planarChangedCell_oscillation hN hr D z q hRL hM 8
  have hH : MemLp H 4 μ := (planarChangedCellObservable hN hr z hRL hM
    (fun V => cellHeightMaximum Q (V.newTile q))).memLp_comp 4 id
  have hB : MemLp B 4 μ :=
    (cellData (Iic (R - 2)) M (Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hM))
      (largeSquare N r hN hr) z).memLp_comp 4 (fun g =>
        ‖normalizedCellMatrix4 Q (restrictTileFace N r hN hr q g) ν hν (Real.sqrt s)⁻¹‖)
  have hδ₂ := lpNorm_square_le (q := 4) hδ
  have hH₂ := lpNorm_square_le (q := 2) hH
  have hX₂ := lpNorm_square_le (q := 2) hX.norm
  have hZ₂ := lpNorm_square_le (q := 2) hZ.norm
  have hf : MemLp f 2 μ := hB.mul' hδ₂.1
  have hf' : lpNorm f 2 μ ≤ lpNorm δ 8 μ ^ 2 * lpNorm B 4 μ := by
    refine (lpNorm_mul_le hδ₂.1 hB).trans ?_
    exact mul_le_mul_of_nonneg_right hδ₂.2 lpNorm_nonneg
  have hHX := integral_product_le_two hH₂.1 hX₂.1
  have hfZ := integral_product_le_two hf hZ₂.1
  have hX₀ : MemLp X 2 μ := hX.mono_exponent (by norm_num)
  have hX₁ := integral_product_le_two hX₀.norm hX₀.norm
  have hY₁ := integral_product_le_two hY.norm hY.norm
  have hX₄ : lpNorm X 2 μ ≤ lpNorm X 4 μ := by
    rw [← toReal_eLpNorm hX₀.aestronglyMeasurable, ← toReal_eLpNorm hX.aestronglyMeasurable]
    exact ENNReal.toReal_mono hX.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hX.aestronglyMeasurable)
  have h₀ := hX₁.2
  have h₁ := hHX.2.trans (mul_le_mul hH₂.2 hX₂.2 lpNorm_nonneg (sq_nonneg _))
  have h₂ := hY₁.2
  have h₃ := hfZ.2.trans (mul_le_mul hf' hZ₂.2 lpNorm_nonneg
    (mul_nonneg (sq_nonneg _) lpNorm_nonneg))
  rw [lpNorm_norm hX₀.aestronglyMeasurable, ← pow_two] at h₀
  rw [lpNorm_norm hX.aestronglyMeasurable] at h₁
  rw [lpNorm_norm hY.aestronglyMeasurable, ← pow_two] at h₂
  rw [lpNorm_norm hZ.aestronglyMeasurable] at h₃
  have h₀' := h₀.trans (pow_le_pow_left₀ lpNorm_nonneg hX₄ 2)
  let A := fun ω => ν * (‖X ω‖ * ‖X ω‖)
  let E := fun ω => 16 * ν⁻¹ * (H ω ^ 2 * ‖X ω‖ ^ 2)
  let G := fun ω => 4 * ν⁻¹ * (‖Y ω‖ * ‖Y ω‖)
  let I := fun ω => 16 * (ν⁻¹) ^ 2 * (f ω * ‖Z ω‖ ^ 2)
  have hA : Integrable A μ := hX₁.1.const_mul _
  have hE : Integrable E μ := hHX.1.const_mul _
  have hG : Integrable G μ := hY₁.1.const_mul _
  have hI : Integrable I μ := hfZ.1.const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => by
    dsimp only [insertionDefectEnergy]; positivity)
    (((hA.add hE).add hG).add hI) (ae_of_all _ fun ω => ?_)).trans ?_
  · have ht := insertionDefectEnergy_le_oscillation Q ν hν ((T ω).oldTile q)
      ((T ω).increment q) (P ω) (F ω) (J ω) hs ((T ω).shearCentre q)
      ((T ω).abs_increment_sub_centre_le_oscillation q)
    dsimp only at ht
    rw [(T ω).oldTile_add_increment] at ht
    refine ht.trans_eq ?_
    dsimp only [A, E, G, I, f, Pi.add_apply, X, Y, Z, B, δ, H, p, ChangedCellTileData.oldMatrix]
    ring
  · rw [integral_add' ((hA.add hE).add hG) hI, integral_add' (hA.add hE) hG,
      integral_add' hA hE]
    dsimp only [A, E, G, I]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    refine (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left h₀' hν.le)
      (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 16 * ν⁻¹)))
      (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4 * ν⁻¹)))
      (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 16 * (ν⁻¹) ^ 2))).trans_eq ?_
    dsimp only [μ]
    ring


private theorem lpNorm_le_of_moment {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {k : ℕ} (hk : 0 < k) {B : ℝ} (hB : 0 ≤ B)
    (hf : AEStronglyMeasurable f μ) (h : (∫ x, ‖f x‖ ^ k ∂μ) ≤ B ^ k) :
    lpNorm f (k : ℝ≥0∞) μ ≤ B := by
  have hne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hk.ne') (by simp) hf]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  calc
    _ ≤ (B ^ k) ^ (k : ℝ)⁻¹ := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h
      (by positivity)
    _ = B := by rw [← Real.rpow_natCast, ← Real.rpow_mul hB, mul_inv_cancel₀ hne, Real.rpow_one]

/-- Uniform bound for the expected insertion defect at the long-comparison
scales. The oscillation is taken on a single old tile. -/
theorem exists_integral_planar_insertionDefectEnergy_le_of_scales
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {C₀ C₁ C₂ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
      {R L : ℝ}, 1 ≤ R → ∀ (hRL : R ≤ L) {M : ℕ}
      (hM : L - 2 ≤ (M : ℝ) + 1) {ν s a : ℝ} (hν : 1 ≤ ν), ν ≤ s →
      4 ≤ (r : ℝ) → (r : ℝ) ≤ R / 16 →
      1 + Real.log (2 + L) ≤ C₀ * s ^ 2 →
      (BandMoments.bandJ R L : ℝ) ≤ C₁ * s ^ 2 →
      9 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ C₂ * s ^ 2 →
      (r : ℝ) / R ≤ 10 * s ^ (-a) → 1648 ≤ a * S.beta →
      ∀ (q : Fin N × Fin N) (P : Ω → Datum2) (F J : Ω → EdgeField (smallSquare r hr)),
      let Q := smallSquare r hr
      let T := planarChangedCellTileData hN hr 0 hRL hM
      let p := fun ω => datumConstant Q (WithLp.fst (P ω))
      let X := fun ω => F ω - p ω
      let Y := fun ω => J ω - datumConstant Q (WithLp.snd (P ω)) -
        streamOperator Q (fun _ => (T ω).shearCentre q) (p ω)
      let Z := fun ω => normalizedTileDatum s (P ω)
      let hν₀ := zero_lt_one.trans_le hν
      MemLp X 4 (law D) → MemLp Y 2 (law D) → MemLp Z 4 (law D) →
      (∫ ω, insertionDefectEnergy Q ν hν₀ ((T ω).oldTile q) ((T ω).increment q)
          (P ω) (F ω) (J ω) ∂law D) ≤
        C * (s ^ 6 * lpNorm X 4 (law D) ^ 2 + lpNorm Y 2 (law D) ^ 2 +
          s⁻¹ ^ 199 * lpNorm Z 4 (law D) ^ 2) := by
  obtain ⟨A, B, hA, hB, h⟩ :=
    RealPlanarRadiusCutoff.exists_planarBand_and_cutoff_factorial_bounds D E hcross hS hf
  obtain ⟨C₃, hC₃, h₃⟩ := exists_uniform_planarCellMatrix4_norm_pow_le D E hcross hS hf 3 hC₀.le
  obtain ⟨C₄, hC₄, h₄⟩ :=
    exists_integral_planarChangedCell_oscillation_pow_le_of_quadratic_scales
      S E hcross hS hf 8 (by decide) hC₁ hC₂
  let C₅ := (1 + A) * (16 * (B * C₀)) ^ 2 * C₂ ^ 4
  have hB₀ := zero_lt_one.trans_le hB
  have hC₅ : 0 < C₅ := by dsimp only [C₅]; positivity
  let K := max (max 1 C₃) (max C₄ C₅)
  have hK : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK₀ := zero_lt_one.trans_le hK
  let C := 5 + 16 * K ^ 2 + 16 * K ^ 3
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro N r hN hr R L hR hRL M hM ν s a hν hνs hr₄ hrR hlog hJ hcard hratio hβ
    q P F J Q T p X Y Z hν₀ hX hY hZ
  have hs := hν.trans hνs
  have hs₀ := zero_lt_one.trans_le hs
  have hL := hR.trans hRL
  let t := (Real.sqrt s)⁻¹
  let δ := fun ω => (T ω).oscillation q
  let H := fun ω => cellHeightMaximum Q ((T ω).newTile q)
  let M₀ := fun ω => ‖(T ω).oldMatrix ν hν₀ t q‖
  have hδ : lpNorm δ 8 (law D) ≤ K * s⁻¹ ^ 100 := by
    apply lpNorm_le_of_moment (k := 8) (by decide) (by positivity)
      (memLp_planarChangedCell_oscillation hN hr D 0 q hRL hM 8).aestronglyMeasurable
    simp only [Real.norm_eq_abs, show (8 : ℕ) = 2 * 4 from rfl, BandMoments.abs_pow_two_mul]
    have hδ₈ := h₄ hN hr 0 q hR hRL hM hs hr₄ hrR
      hJ (by norm_num; exact hcard) hratio (by norm_num; exact hβ)
    refine hδ₈.trans ?_
    rw [mul_pow, ← pow_mul]
    have hk : C₄ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (hk.trans (le_self_pow₀ hK (by decide))) (by positivity)
  have hM₀ : lpNorm M₀ 4 (law D) ≤ K * s := by
    let hM' := (sub_le_sub_right hRL 2).trans hM
    let G := cellData (Iic (R - 2)) M (Iic_subset_Iic.mpr hM') Q (tilePosition r q)
    let W (ω : Ω) := ‖normalizedCellMatrix4 Q (G.toFun ω) ν hν₀ t‖ ^ 4
    have he : M₀ = fun ω => ‖normalizedCellMatrix4 Q (G.toFun ω) ν hν₀ t‖ := by
      funext ω
      dsimp only [M₀, T, ChangedCellTileData.oldMatrix]
      rw [planarChangedCell_oldTile_eq hN hr hRL hM hM']
      rfl
    rw [he]
    apply lpNorm_le_of_moment (k := 4) (by decide) (by positivity)
      (G.memLp_comp (μ := law D) 4 (fun g => ‖normalizedCellMatrix4 Q g ν hν₀ t‖)).aestronglyMeasurable
    simp only [norm_norm]
    have hi : Integrable W (law D) := G.integrable_comp
      (fun g => ‖normalizedCellMatrix4 Q g ν hν₀ t‖ ^ 4)
    have hts : t ^ 2 = s⁻¹ := by rw [show t = (Real.sqrt s)⁻¹ from rfl, inv_pow, Real.sq_sqrt hs₀.le]
    have hlog' : 1 + Real.log (2 + R) ≤ C₀ * s ^ 2 :=
      (add_le_add_right (Real.log_le_log (by linarith) (add_le_add_right hRL 2)) 1).trans hlog
    change (∫ ω, W ω ∂law D) ≤ _
    rw [integral_prod_symm _ hi]
    calc
      _ ≤ ∫ _ : Phase, C₃ * s ^ 4 ∂phaseLaw :=
        integral_mono hi.integral_prod_right (integrable_const _) (fun σ =>
          h₃ Q (tilePosition r q) σ hR hM' hν hνs hts hlog')
      _ = C₃ * s ^ 4 := by simp
      _ ≤ _ := by
        rw [mul_pow]
        have hk : C₃ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right (hk.trans (le_self_pow₀ hK (by decide))) (by positivity)
  have hH : lpNorm H 4 (law D) ≤ K * s ^ 3 := by
    let G := cellData (Iic (L - 2)) M (Iic_subset_Iic.mpr hM) Q (tilePosition r q)
    have he : H = fun ω => cellHeightMaximum Q (G.toFun ω) := by
      funext ω
      exact congrArg (cellHeightMaximum Q)
        (planarChangedCell_oldTile_eq hN hr (le_refl L) hM hM ω q)
    rw [he]
    apply lpNorm_le_of_moment (k := 4) (by decide) (by positivity)
      (G.memLp_comp (μ := law D) 4 (cellHeightMaximum Q)).aestronglyMeasurable
    have hj : 0 < 1 + Real.log (2 + L) :=
      add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by linarith))
    have hh := integral_planarCellHeightMaximum_pow_le D Q (tilePosition r q)
      (p := 2) (by decide) hM hA.le (mul_pos hB₀ hj) (fun x k hk => (h k hk).2 L hL M hM x)
    have hsize : Fintype.card (Face Q) = r * r := by
      change Fintype.card (Fin r × Fin r) = _
      simp
    dsimp only at hh
    rw [hsize, Nat.cast_mul, ← pow_two (r : ℝ)] at hh
    simp only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, BandMoments.abs_pow_two_mul]
    refine hh.trans ?_
    have he' : ((2 : ℕ) : ℝ) + 1 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ C₂ * s ^ 2 := by
      push_cast
      linarith only [hcard]
    have hcard₀ : 0 ≤ Real.logb 2 (2 + (r : ℝ) ^ 2) :=
      Real.logb_nonneg (by norm_num) (by nlinarith only [sq_nonneg (r : ℝ)])
    calc
      _ ≤ (1 + A) * (16 * (B * (C₀ * s ^ 2))) ^ 2 * (C₂ * s ^ 2) ^ (2 * 2 : ℕ) := by
        gcongr
      _ = C₅ * (s ^ 3) ^ 4 := by dsimp only [C₅]; ring
      _ ≤ _ := by
        rw [mul_pow]
        have hk : C₅ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right (hk.trans (le_self_pow₀ hK (by decide))) (by positivity)
  have hνi := inv_le_one_of_one_le₀ hν
  have hX' : ν + 16 * ν⁻¹ * lpNorm H 4 (law D) ^ 2 ≤ C * s ^ 6 := by
    calc
      _ ≤ s ^ 6 + 16 * 1 * (K * s ^ 3) ^ 2 := by
        gcongr <;> first | exact lpNorm_nonneg | exact hνs.trans (le_self_pow₀ hs (by decide : 6 ≠ 0))
      _ = (1 + 16 * K ^ 2) * s ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [pow_nonneg hK₀.le 3])
        (by positivity)
  have hY' : 4 * ν⁻¹ ≤ C := by
    dsimp only [C]
    linarith only [hνi, sq_nonneg K, pow_nonneg hK₀.le 3]
  have hZ' : 16 * (ν⁻¹) ^ 2 * lpNorm δ 8 (law D) ^ 2 * lpNorm M₀ 4 (law D) ≤
      C * s⁻¹ ^ 199 := by
    calc
      _ ≤ 16 * (1 : ℝ) ^ 2 * (K * s⁻¹ ^ 100) ^ 2 * (K * s) := by
        gcongr <;> exact lpNorm_nonneg
      _ = 16 * K ^ 3 * s⁻¹ ^ 199 := by
        calc
          _ = 16 * K ^ 3 * s⁻¹ ^ 199 * (s⁻¹ * s) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hs₀.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [sq_nonneg K])
        (by positivity)
  have hb := integral_planar_insertionDefectEnergy_le (hN := hN) (hr := hr) D hRL hM
    hν₀ hs₀ 0 q P F J hX hY hZ
  refine hb.trans ?_
  rw [mul_add C, mul_add C, ← mul_assoc C, ← mul_assoc C]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hX' (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hY' (sq_nonneg _))) (mul_le_mul_of_nonneg_right hZ' (sq_nonneg _))

end
end SquareIce.FiniteCell.ShortInterval
