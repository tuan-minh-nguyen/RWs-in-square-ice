import SquareIce.Analysis.Comparison.LongCorrectorInsertion
import SquareIce.Analysis.Comparison.LongScalarScales

/-! # Expected energy after insertion of the old cell correctors -/

set_option autoImplicit false
set_option maxHeartbeats 450000

open MeasureTheory Set InnerProductSpace
open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume StationaryCellTrial PhaseAugmented
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
  {μ : Measure α} [IsFiniteMeasure μ]

/- Once the two finite cutoff fields are fixed, the old correctors are
linear in the data. The data themselves may depend on the entire environment. -/
omit [IsFiniteMeasure μ] in
private theorem memLp_finite_choice {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    (A : FiniteRangeMap α β) (f : β → α → E)
    (hf : ∀ b, MemLp (f b) p μ) : MemLp (fun ω => f (A.toFun ω) ω) p μ := by
  classical
  let I := A.finite_range.toFinset
  let g (b : β) := (A.toFun ⁻¹' {b}).indicator (f b)
  have h : MemLp (fun ω => ∑ b ∈ I, g b ω) p μ := by
    apply memLp_finsetSum
    intro b _
    exact (hf b).indicator (A.measurable_toFun (measurableSet_singleton b))
  refine (memLp_congr_ae (f := fun ω => ∑ b ∈ I, g b ω) (ae_of_all _ fun ω => ?_)).mp h
  change (∑ b ∈ I, g b ω) = f (A.toFun ω) ω
  rw [Finset.sum_eq_single (A.toFun ω)]
  · simp [g]
  · intro b _ hb
    simp [g, Ne.symm hb]
  · intro hn
    exact (hn (A.finite_range.mem_toFinset.mpr ⟨ω, rfl⟩)).elim

omit [IsFiniteMeasure μ] in
private theorem integrable_finite_choice (A : FiniteRangeMap α β) (f : β → α → ℝ)
    (hf : ∀ b, Integrable (f b) μ) : Integrable (fun ω => f (A.toFun ω) ω) μ :=
  memLp_one_iff_integrable.mp (memLp_finite_choice A f fun b => memLp_one_iff_integrable.mpr (hf b))

omit [IsFiniteMeasure μ] in
private theorem memLp_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} {f : α → E} (hf : MemLp f p μ) (T : E →ₗ[ℝ] F) :
    MemLp (fun ω => T (f ω)) p μ :=
  hf.continuousLinearMap_comp (LinearMap.toContinuousLinearMap T)

omit [IsFiniteMeasure μ] in
theorem memLp_normalizedTileDatum (s : ℝ) {p : ℝ≥0∞} {P : α → Datum2} (hP : MemLp P p μ) :
    MemLp (fun ω => normalizedTileDatum s (P ω)) p μ :=
  (memLp_linear hP (datumDiagonalScale (Real.sqrt s))).continuousLinearMap_comp
    (datum2Basis.reindex (finSumFinEquiv (m := 2) (n := 2))).repr.toContinuousLinearEquiv.toContinuousLinearMap

variable {N r : ℕ} {hN : 0 < N} {hr : 0 < r}

omit [IsFiniteMeasure μ] in
private theorem memLp_tile_restriction {p : ℝ≥0∞}
    {F : α → EdgeField (largeSquare N r hN hr)} (hF : MemLp F p μ) (q : Fin N × Fin N) :
    MemLp (fun ω => restrictTileEdge N r hN hr q (F ω)) p μ := by
  let T : EdgeField (largeSquare N r hN hr) →ₗ[ℝ] EdgeField (smallSquare r hr) :=
    { toFun := restrictTileEdge N r hN hr q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact hF.continuousLinearMap_comp (LinearMap.toContinuousLinearMap T)

private theorem memLp_tileMeanDatum
    {F Y : α → EdgeField (largeSquare N r hN hr)} (hF : MemLp F 2 μ) (hY : MemLp Y 2 μ)
    (q : Fin N × Fin N) : MemLp (fun ω => tileMeanDatum N r hN hr (F ω) (Y ω) q) 2 μ := by
  let Q := smallSquare r hr
  let T := LinearMap.toContinuousLinearMap (datumMean Q)
  let A (ω : α) := datumMean Q (restrictTileEdge N r hN hr q (F ω))
  let B (ω : α) := datumMean Q (restrictTileEdge N r hN hr q (Y ω))
  have hA : MemLp A 2 μ := (memLp_tile_restriction hF q).continuousLinearMap_comp T
  have hB : MemLp B 2 μ := (memLp_tile_restriction hY q).continuousLinearMap_comp T
  have hm : AEStronglyMeasurable (fun ω => pair (A ω) (B ω)) μ :=
    (WithLp.prod_continuous_toLp 2 _ _).comp_aestronglyMeasurable (hA.1.prodMk hB.1)
  apply (memLp_two_iff_integrable_sq_norm hm).2
  simp_rw [norm_pair_sq]
  exact (hA.integrable_norm_pow' (p := 2)).add (hB.integrable_norm_pow' (p := 2))

private theorem integrable_insertionDefectEnergy (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : Face U → ℝ) {P : α → Datum2} {F J : α → EdgeField U}
    (hP : MemLp P 2 μ) (hF : MemLp F 2 μ) (hJ : MemLp J 2 μ) :
    Integrable (fun ω => insertionDefectEnergy U ν hν g ψ (P ω) (F ω) (J ω)) μ := by
  let C := LinearMap.toContinuousLinearMap (datumConstant U)
  let K (u : Face U → ℝ) := LinearMap.toContinuousLinearMap (streamOperator U u)
  have hp := (hP.continuousLinearMap_comp (WithLp.fstL 2 ℝ _ _)).continuousLinearMap_comp C
  have hq := (hP.continuousLinearMap_comp (WithLp.sndL 2 ℝ _ _)).continuousLinearMap_comp C
  have hu : MemLp (fun ω => localGradient U ν hν g (P ω)) 2 μ :=
    (memLp_linear hP (primalMinimizerMap ν hν (streamOperator U g) (datumConstant U)
      (potZero U) (solZero U))).continuousLinearMap_comp (WithLp.fstL 2 ℝ _ _)
  have hD := ((hu.sub hp).continuousLinearMap_comp (K ψ)).continuousLinearMap_comp (pot U).starProjection
  have hX := hF.sub hp
  have hY := (((hJ.sub (hF.continuousLinearMap_comp (K ψ))).sub hq).sub
    (hX.continuousLinearMap_comp (K g))).sub hD
  exact ((hX.integrable_norm_pow' (p := 2)).const_mul ν).add
    ((hY.integrable_norm_pow' (p := 2)).const_mul ν⁻¹)

omit [IsFiniteMeasure μ] in
private theorem integrable_centeredTile (s : ℝ) (A : Mat) {P : α → Datum2}
    (hP : MemLp P 2 μ) :
    Integrable (fun ω => inner ℝ (normalizedTileDatum s (P ω))
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) A (normalizedTileDatum s (P ω)))) μ := by
  let T := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) A
  have hZ : MemLp (fun ω => normalizedTileDatum s (P ω)) 2 μ :=
    memLp_normalizedTileDatum s hP
  have hTZ := hZ.continuousLinearMap_comp T
  apply (L2.integrable_inner (𝕜 := ℝ) (hZ.toLp _) (hTZ.toLp _)).congr
  filter_upwards [hZ.coeFn_toLp, hTZ.coeFn_toLp] with ω h₁ h₂
  rw [h₁, h₂]

/-- The signed contribution of the centred old matrices and the energy
of the two insertion errors, with the same parameter in Young's inequality. -/
def insertionRemainder (D : ChangedCellTileData N r hN hr) (ν : ℝ) (hν : 0 < ν)
    (s ε : ℝ) (B : Mat) (P : Fin N × Fin N → Datum2)
    (F J : EdgeField (largeSquare N r hN hr)) : ℝ :=
  let Q := smallSquare r hr
  let w := tileMass N r hN hr
  let Z := fun q => normalizedTileDatum s (P q)
  let A := fun q => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
    (D.oldMatrix ν hν (Real.sqrt s)⁻¹ q - B)
  (1 + ε) * (∑ q, w * inner ℝ (Z q) (A q (Z q))) +
    (1 + ε⁻¹) * ∑ q, w * insertionDefectEnergy Q ν hν (D.oldTile q)
      (D.increment q) (P q) (restrictTileEdge N r hN hr q F) (restrictTileEdge N r hN hr q J)

open SquareIce.ComponentBandBridge.RealRadiusCutoff

theorem integrable_planar_insertionDefectEnergy
    {D : StationaryModel} {R L : ℝ} (hRL : R ≤ L) {M : ℕ}
    (hM : L - 2 ≤ (M : ℝ) + 1) (ν : ℝ) (hν : 0 < ν)
    {P : Ω → Fin N × Fin N → Datum2} {F J : Ω → EdgeField (largeSquare N r hN hr)}
    (hP : ∀ q, MemLp (fun ω => P ω q) 2 (law D)) (hF : MemLp F 2 (law D))
    (hJ : MemLp J 2 (law D)) :
    ∀ q, Integrable (fun ω =>
      let T := planarChangedCellTileData hN hr 0 hRL hM ω
      insertionDefectEnergy (smallSquare r hr) ν hν (T.oldTile q) (T.increment q) (P ω q)
        (restrictTileEdge N r hN hr q (F ω)) (restrictTileEdge N r hN hr q (J ω))) (law D) := by
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let G := cellData (Iic (R - 2)) M (Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hM)) U 0
  let G' := cellData (Iic (L - 2)) M (Iic_subset_Iic.mpr hM) U 0
  intro q
  let T := restrictTileFace N r hN hr q
  exact integrable_finite_choice (G.pair G') (fun g ω =>
    insertionDefectEnergy Q ν hν (T g.1) (T g.2 - T g.1) (P ω q)
      (restrictTileEdge N r hN hr q (F ω)) (restrictTileEdge N r hN hr q (J ω)))
    (fun _ => integrable_insertionDefectEnergy Q ν hν _ _ (hP q)
      (memLp_tile_restriction hF q) (memLp_tile_restriction hJ q))

theorem integrable_planar_centeredTile
    {D : StationaryModel} {R L : ℝ} (hRL : R ≤ L) {M : ℕ}
    (hM : L - 2 ≤ (M : ℝ) + 1) (ν : ℝ) (hν : 0 < ν) (s : ℝ) (B : Mat)
    {P : Ω → Fin N × Fin N → Datum2}
    (hP : ∀ q, MemLp (fun ω => P ω q) 2 (law D)) :
    ∀ q, Integrable (fun ω =>
      let T := planarChangedCellTileData hN hr 0 hRL hM ω
      let Z := normalizedTileDatum s (P ω q)
      inner ℝ Z (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
        (T.oldMatrix ν hν (Real.sqrt s)⁻¹ q - B) Z)) (law D) := by
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let G := cellData (Iic (R - 2)) M (Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hM)) U 0
  intro q
  exact integrable_finite_choice G (fun g ω =>
    inner ℝ (normalizedTileDatum s (P ω q)) (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
      (normalizedCellMatrix4 Q (restrictTileFace N r hN hr q g) ν hν (Real.sqrt s)⁻¹ - B)
      (normalizedTileDatum s (P ω q)))) (fun _ => integrable_centeredTile s _ (hP q))

theorem integrable_planar_insertionRemainder
    {D : StationaryModel} {R L : ℝ} (hRL : R ≤ L) {M : ℕ}
    (hM : L - 2 ≤ (M : ℝ) + 1) (ν : ℝ) (hν : 0 < ν) (s ε : ℝ) (B : Mat)
    {P : Ω → Fin N × Fin N → Datum2} {F J : Ω → EdgeField (largeSquare N r hN hr)}
    (hP : ∀ q, MemLp (fun ω => P ω q) 2 (law D)) (hF : MemLp F 2 (law D))
    (hJ : MemLp J 2 (law D)) :
    Integrable (fun ω => insertionRemainder (planarChangedCellTileData hN hr 0 hRL hM ω)
      ν hν s ε B (P ω) (F ω) (J ω)) (law D) := by
  unfold insertionRemainder
  apply Integrable.add
  · apply Integrable.const_mul
    apply integrable_finsetSum
    intro q _
    apply Integrable.const_mul
    exact integrable_planar_centeredTile (hN := hN) (hr := hr) hRL hM ν hν s B (P := P) hP q
  · apply Integrable.const_mul
    apply integrable_finsetSum
    intro q _
    apply Integrable.const_mul
    exact integrable_planar_insertionDefectEnergy hRL hM ν hν (P := P) hP hF hJ q

/-- After averaging the two macroscopic fields on each intermediate square the
scalar term is bounded by its global energy. In particular there is no
estimate involving a supremum over the edges of the large square. -/
theorem integral_normalizedCellMatrix4_le_inserted
    {W : ℕ} (hW : 0 < W) (hN : 0 < N) (hr : 0 < r)
    {D : StationaryModel} {R L : ℝ} (hRL : R ≤ L) {M : ℕ}
    (hM : L - 2 ≤ (M : ℝ) + 1) {ν s ε : ℝ} (hν : 0 < ν) (hs : 0 < s)
    (hε : 0 < ε) (B : Mat) (i : Fin 4) {F J : Ω → EdgeField (largeSquare (W * N) r (Nat.mul_pos hW hN) hr)}
    (hF : MemLp F 2 (law D)) (hJ : MemLp J 2 (law D)) :
    let U := largeSquare (W * N) r (Nat.mul_pos hW hN) hr
    let T := planarChangedCellTileData (Nat.mul_pos hW hN) hr 0 hRL hM
    let Y (ω : Ω) := J ω - streamOperator U ((T ω).newField - (T ω).oldField) (F ω)
    let P (ω : Ω) (q : Fin (W * N) × Fin (W * N)) :=
      blockMeanDatum W N r hW hN hr (F ω) (Y ω) (enclosingTile q)
    let t := (Real.sqrt s)⁻¹
    let X := datumDiagonalScale t (datum2Basis (finSumFinEquiv.symm i))
    (∀ ω, macroPrimalDefect U X (F ω) ∈ potZero U) →
    (∀ ω, macroDualDefect U X (J ω) ∈ solZero U) →
    (∫ ω, normalizedCellMatrix4 U (T ω).newField ν hν t i i ∂law D) ≤
      (1 + ε) * ‖B‖ * (∫ ω, s * ‖F ω‖ ^ 2 + s⁻¹ * ‖Y ω‖ ^ 2 ∂law D) +
      ∫ ω, insertionRemainder (T ω) ν hν s ε B (P ω) (F ω) (J ω) ∂law D := by
  intro U T Y P t X hp hq
  let G := cellData (Iic (R - 2)) M (Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hM)) U 0
  let G' := cellData (Iic (L - 2)) M (Iic_subset_Iic.mpr hM) U 0
  have hY : MemLp Y 2 (law D) := by
    exact memLp_finite_choice (G.pair G') (fun g ω =>
      J ω - streamOperator U (g.2 - g.1) (F ω))
      (fun g => hJ.sub (memLp_linear hF (streamOperator U (g.2 - g.1))))
  have hP (q : Fin (W * N) × Fin (W * N)) : MemLp (fun ω => P ω q) 2 (law D) := by
    have e : U = largeSquare W (N * r) hW (Nat.mul_pos hN hr) := by
      simp only [U, largeSquare, partitionSquare, Nat.mul_assoc]
    have hc {U V : Rect} (e : U = V) {f : Ω → EdgeField U} (h : MemLp f 2 (law D)) :
        MemLp (fun ω => (e ▸ f ω : EdgeField V)) 2 (law D) := by
      subst V
      exact h
    exact memLp_tileMeanDatum (hc e hF) (hc e hY) (enclosingTile q)
  have hrem := integrable_planar_insertionRemainder hRL hM ν hν s ε B (P := P) hP hF hJ
  have hE : Integrable (fun ω => s * ‖F ω‖ ^ 2 + s⁻¹ * ‖Y ω‖ ^ 2) (law D) := ((hF.integrable_norm_pow' (p := 2)).const_mul s).add
    ((hY.integrable_norm_pow' (p := 2)).const_mul s⁻¹)
  have hA := G'.integrable_comp (μ := law D) (fun g => normalizedCellMatrix4 U g ν hν t i i)
  rw [← integral_const_mul, ← integral_add (hE.const_mul ((1 + ε) * ‖B‖)) hrem]
  apply integral_mono hA ((hE.const_mul ((1 + ε) * ‖B‖)).add hrem)
  intro ω
  refine (normalizedCellMatrix4_le_inserted (T ω) ν hν hs hε B (P ω) i (F ω) (J ω)
    (hp ω) (hq ω)).trans ?_
  have h := mul_le_mul_of_nonneg_left (sum_norm_blockMeanDatum_sq_le W N r hW hN hr hs.le
    (F ω) (Y ω)) (show 0 ≤ (1 + ε) * ‖B‖ by positivity)
  simp only [insertionRemainder, Pi.add_apply, P]
  rw [mul_add (1 + ε), ← mul_assoc (1 + ε) ‖B‖, add_assoc]
  exact add_le_add_left h _

end
end SquareIce.FiniteCell.ShortInterval
