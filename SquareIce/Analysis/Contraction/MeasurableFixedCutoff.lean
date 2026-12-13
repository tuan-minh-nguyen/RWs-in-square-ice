import SquareIce.Analysis.Contraction.NestedNormalizedContraction
import SquareIce.InfiniteVolume.CellHeightContinuity

/-!
# Fixed-cutoff contraction for measurable height data

We verify integrability of the localized energy and of the flux on the event
where the fine-scale coarse matrix is bounded. We use only the height maximum
and the coarse matrix moments.
-/

open MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace

namespace SquareIce.FiniteCell.Grid

open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

/-- The maximum of the absolute height over the plaquettes of a rectangle. -/
def cellHeightMaximum (U : Rect) (g : Face U → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(⟨0, U.hm⟩, ⟨0, U.hn⟩), Finset.mem_univ _⟩ (fun x => |g x|)

theorem abs_le_cellHeightMaximum (U : Rect) (g : Face U → ℝ) (x : Face U) :
    |g x| ≤ cellHeightMaximum U g :=
  Finset.le_sup' (fun x => |g x|) (Finset.mem_univ x)

theorem cellHeightMaximum_nonneg (U : Rect) (g : Face U → ℝ) : 0 ≤ cellHeightMaximum U g :=
  (abs_nonneg (g (⟨0, U.hm⟩, ⟨0, U.hn⟩))).trans
    (abs_le_cellHeightMaximum U g _)

private theorem continuous_cellDualGradient (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Continuous (fun g : Face U → ℝ => cellDualGradient U g ν hν P) := by
  let X := fun g => localPrimalMinimizer U ν hν g P
  have hX : Continuous X := continuous_localPrimalMinimizer_streamOperator U ν hν P
  have hF : Continuous (fun g => WithLp.fst (X g)) :=
    (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).comp hX
  have hJ : Continuous (fun g => WithLp.snd (X g)) :=
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)).comp hX
  have hK := (continuous_streamOperator_apply U).comp (continuous_id.prodMk hF)
  exact ((hJ.sub hK).const_smul ν⁻¹).sub hF

private theorem continuous_dualCellEnergy (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Continuous (fun g : Face U → ℝ => dualCellEnergy U g ν hν P) :=
  continuous_const.mul ((continuous_cellDualGradient U ν hν P).norm.pow 2)

private theorem continuous_localizedEdgeEnergy (U : Rect) (χ : Vertex U → ℝ) :
    Continuous (localizedEdgeEnergy U χ) := by
  have heq : localizedEdgeEnergy U χ = fun F => (area U)⁻¹ *
      ∑ e : Edge U, edgeWeight U e * cellEdgeAverage U χ e * (F e)^2 :=
    funext (localizedEdgeEnergy_eq U χ)
  rw [heq]
  apply continuous_const.mul (continuous_finsetSum _ fun e _ => ?_)
  let ev : EdgeField U →ₗ[ℝ] ℝ :=
    { toFun F := F e, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  exact continuous_const.mul (ev.continuous_of_finiteDimensional.pow 2)

private theorem continuous_adjointFlux (U : Rect) (ν : ℝ) :
    Continuous (fun x : (Face U → ℝ) × EdgeField U =>
      adjointFlux ν (streamOperator U x.1) x.2) := by
  simp only [adjointFlux, streamOperator_adjoint, LinearMap.neg_apply]
  exact (continuous_snd.const_smul ν).add (continuous_streamOperator_apply U).neg

section Tiles

variable (N r : ℕ) (hN : 0 < N) (hr : 0 < r)

local notation "OuterSquare" => largeSquare N r hN hr
local notation "SingleTile" => smallSquare r hr

private theorem continuous_restrictTileFace (q : Fin N × Fin N) :
    Continuous (restrictTileFace N r hN hr q) :=
  continuous_pi fun f => continuous_apply (tileFace N r hN hr q f)

private theorem continuous_restrictTileEdge (q : Fin N × Fin N) :
    Continuous (restrictTileEdge N r hN hr q) :=
  (show EdgeField OuterSquare →ₗ[ℝ] EdgeField SingleTile from
    { toFun := restrictTileEdge N r hN hr q
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }).continuous_of_finiteDimensional

private theorem continuous_tileActualFluxEnergy (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun g : Face OuterSquare → ℝ => tileActualFluxEnergy N r hN hr g ν hν t p) := by
  unfold tileActualFluxEnergy
  apply continuous_finsetSum _ fun q _ => ?_
  have hW := (continuous_restrictTileEdge N r hN hr q).comp
    (continuous_cellDualGradient OuterSquare ν hν (datumDiagonalScale t (pair p p)))
  have h := (continuous_adjointFlux SingleTile ν).comp
    ((continuous_restrictTileFace N r hN hr q).prodMk hW)
  exact continuous_const.mul (continuous_const.mul
    (((datumMean SingleTile).continuous_of_finiteDimensional.comp h).norm.pow 2))

private theorem tileActualFluxEnergy_le_of_coarse_bound
    (g : Face OuterSquare → ℝ) (ν : ℝ) (hν : 0 < ν)
    {s C₀ t : ℝ} (hs : 0 < s) (hC₀ : 0 ≤ C₀) (hts : t^2 = s⁻¹)
    (p : EuclideanSpace ℝ (Fin 2))
    (hA : ∀ (q : Fin N × Fin N) (X : Datum2),
      inner ℝ X (coarseOperator ν hν (streamOperator SingleTile (restrictTileFace N r hN hr q g))
        (datumConstant SingleTile) (potZero SingleTile) (solZero SingleTile) X) ≤
        C₀ * (s * ‖WithLp.fst X‖^2 + s⁻¹ * ‖WithLp.snd X‖^2)) :
    tileActualFluxEnergy N r hN hr g ν hν t p ≤
      2*C₀ * dualCellEnergy OuterSquare g ν hν (datumDiagonalScale t (pair p p)) := by
  let P := datumDiagonalScale t (pair p p)
  let W := cellDualGradient OuterSquare g ν hν P
  unfold tileActualFluxEnergy dualCellEnergy
  change (∑ q : Fin N × Fin N, tileMass N r hN hr * (t^2 *
    ‖datumMean SingleTile (adjointFlux ν (streamOperator SingleTile (restrictTileFace N r hN hr q g))
      (restrictTileEdge N r hN hr q W))‖^2)) ≤ 2*C₀*(ν*‖W‖^2)
  have h (q : Fin N × Fin N) :
      t^2 * ‖datumMean SingleTile (adjointFlux ν (streamOperator SingleTile (restrictTileFace N r hN hr q g))
        (restrictTileEdge N r hN hr q W))‖^2 ≤
      2*C₀*ν*‖restrictTileEdge N r hN hr q W‖^2 := by
    have hq := adjointHarmonic_mean_bound SingleTile (restrictTileFace N r hN hr q g)
      ν hν hs hC₀ (hA q) _ (restrictTile_dualGradient_harmonic N r hN hr g ν hν P q)
    simp only [map_neg, norm_neg] at hq
    rw [hts]
    exact (le_add_of_nonneg_left (mul_nonneg hs.le (sq_nonneg _))).trans hq
  calc
    _ ≤ ∑ q : Fin N × Fin N, tileMass N r hN hr *
          (2*C₀*ν*‖restrictTileEdge N r hN hr q W‖^2) :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (h q) (tileMass_nonneg N r hN hr)
    _ = (2*C₀*ν) * ∑ q : Fin N × Fin N, tileMass N r hN hr *
          ‖restrictTileEdge N r hN hr q W‖^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
    _ = _ := by rw [sum_tileNormSq]; ring

end Tiles

private theorem dualCellEnergy_memLp_of_coarse_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (U : Rect) (g : Ω → Face U → ℝ) (hg : AEMeasurable g μ)
    (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : t ≠ 0) (p : EuclideanSpace ℝ (Fin 2))
    (hM : MemLp (fun a => ‖normalizedCellCoarse U (g a) ν hν t‖) 2 μ) :
    MemLp (fun a => dualCellEnergy U (g a) ν hν (datumDiagonalScale t (pair p p))) 2 μ := by
  have hI := hM.const_mul (2*‖p‖^2)
  apply hI.mono' (((continuous_dualCellEnergy U ν hν
    (datumDiagonalScale t (pair p p))).measurable.comp_aemeasurable hg).aestronglyMeasurable)
  filter_upwards with a
  rw [Function.comp_apply, Real.norm_of_nonneg (dualCellEnergy_nonneg U (g a) ν hν _)]
  have h := dualCellEnergy_normalized_le U (g a) ν hν ht p
  rw [mul_assoc, mul_comm ‖normalizedCellCoarse U (g a) ν hν t‖, ← mul_assoc] at h
  exact h

variable (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)

local notation "OuterCell" => largeSquare N (M*k) hN (Nat.mul_pos hM hk)
local notation "MiddleCell" => smallSquare (M*k) (Nat.mul_pos hM hk)
local notation "FineCell" => smallSquare k hk
local notation "restrictMiddleCell" => restrictTileFace N (M*k) hN (Nat.mul_pos hM hk)
local notation "middleCellWeight" => tileMass N (M*k) hN (Nat.mul_pos hM hk)

set_option maxHeartbeats 800000 in
/-- The fixed-cutoff estimate for measurable heights with the stated
height and coarse matrix moments. -/
theorem integral_fixedCutoff_contraction
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hL : 2 ≤ N*(M*k)) (hsmall : 32*((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ) ≤ 1/4)
    (ν : ℝ) (hν : 0 < ν) {s C₀ ε : ℝ} (hs : ν ≤ s) (hC₀ : 0 ≤ C₀)
    {t : ℝ} (ht : t ≠ 0) (hts : t^2 = s⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (gm : ℝ)
    (g : Ω → Face OuterCell → ℝ) (hg : AEMeasurable g μ) (G : Set Ω) (hG : MeasurableSet G)
    (hH : MemLp (fun a => cellHeightMaximum OuterCell (g a)) 2 μ)
    (hM₂ : MemLp (fun a => ‖normalizedCellCoarse OuterCell (g a) ν hν t‖) 2 μ)
    (hAfine : ∀ a ∈ G, ∀ (q : Fin N × Fin N) (j : Fin M × Fin M) (X : Datum2),
      inner ℝ X (coarseOperator ν hν (streamOperator FineCell
        (restrictTileFace M k hM hk j (restrictMiddleCell q (g a))))
        (datumConstant FineCell) (potZero FineCell) (solZero FineCell) X) ≤
      C₀ * (s * ‖WithLp.fst X‖^2 + s⁻¹ * ‖WithLp.snd X‖^2))
    (hscale : (k : ℝ) ≤ Real.sqrt (2*C₀*ν/s)*((M*k : ℕ) : ℝ))
    (hstat : ∀ q : Fin N × Fin N,
      (∫ a, dualCellEnergy MiddleCell (restrictMiddleCell q (g a)) ν hν (datumDiagonalScale t (pair p p)) ∂μ) = gm)
    (hErr₂ : ∀ q : Fin N × Fin N, MemLp
      (fun a => ‖normalizedCellCoarse MiddleCell (restrictMiddleCell q (g a)) ν hν t -
        ContinuousLinearMap.id ℝ Datum2‖) 2 μ)
    (herror : ∀ q : Fin N × Fin N,
      (∫ a, ‖normalizedCellCoarse MiddleCell (restrictMiddleCell q (g a)) ν hν t -
        ContinuousLinearMap.id ℝ Datum2‖^2 ∂μ) ≤ ε^2)
    (hd : 4*(200*Real.sqrt (8*C₀)+64)*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ)) < 1/2) :
    let gn := ∫ a, dualCellEnergy OuterCell (g a) ν hν (datumDiagonalScale t (pair p p)) ∂μ
    let a := 1600*Real.sqrt (8*C₀)
    let d := 4*(200*Real.sqrt (8*C₀)+64)*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ))
    let Mn := Real.sqrt (∫ a, ‖normalizedCellCoarse OuterCell (g a) ν hν t‖^2 ∂μ)
    let Hn := Real.sqrt (∫ a, (cellHeightMaximum OuterCell (g a))^2 ∂μ)
    let R := 16*(200*Real.sqrt (8*C₀)+64)*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ))*
      ν⁻¹*Hn*Mn*‖p‖^2 + 32*Mn*‖p‖^2*Real.sqrt (μ.real Gᶜ)
    let K := 16+a^2*C₀/2
    gn ≤ (K/(K+1/2-d))*gm + (a^2/2*(ε^2*‖p‖^2)+R)/(K+1/2-d) := by
  let P := datumDiagonalScale t (pair p p)
  let H := fun a => cellHeightMaximum OuterCell (g a)
  have hs₀ : 0 < s := hν.trans_le hs
  have hz (a : Ω) : ∃ z : Vertex OuterCell → ℝ,
      vertexMean OuterCell z = 0 ∧ gradient OuterCell z = cellDualGradient OuterCell (g a) ν hν P := by
    obtain ⟨v, hv⟩ := (cellDualGradient_harmonic OuterCell (g a) ν hν P).1
    let w : Vertex OuterCell → ℝ := fun x => v x - vertexMean OuterCell v
    refine ⟨w, ?_, ?_⟩
    · change cellMeanMap OuterCell (v - fun _ => vertexMean OuterCell v) = 0
      rw [map_sub]
      change vertexMean OuterCell v - vertexMean OuterCell (fun _ => vertexMean OuterCell v) = 0
      rw [vertexMean_const, sub_self]
    · rw [← hv]
      funext e
      cases e <;> simp only [gradient_h, gradient_v, w] <;> ring
  choose z hmean hz using hz
  have hE := dualCellEnergy_memLp_of_coarse_moment OuterCell g hg ν hν ht p hM₂
  have hglobal := hE.integrable (by norm_num)
  have hlocal (q : Fin N × Fin N) : Integrable
      (fun a => dualCellEnergy MiddleCell (restrictMiddleCell q (g a)) ν hν P) μ := by
    let A := fun a => normalizedCellCoarse MiddleCell (restrictMiddleCell q (g a)) ν hν t
    let Id := ContinuousLinearMap.id ℝ Datum2
    have hnorm := (hErr₂ q).add (memLp_const (μ := μ) (p := 2) ‖Id‖)
    have hbound := hnorm.const_mul (2*‖p‖^2)
    apply (hbound.integrable (by norm_num)).mono'
    · have h := (continuous_dualCellEnergy MiddleCell ν hν P).comp
        (continuous_restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q)
      exact (h.measurable.comp_aemeasurable hg).aestronglyMeasurable
    · filter_upwards with a
      rw [Real.norm_of_nonneg (dualCellEnergy_nonneg MiddleCell (restrictMiddleCell q (g a)) ν hν P)]
      have hA₁ : ‖A a‖ ≤ ‖A a - Id‖ + ‖Id‖ := by
        simpa only [sub_add_cancel] using norm_add_le (A a - Id) Id
      have h := dualCellEnergy_normalized_le MiddleCell (restrictMiddleCell q (g a)) ν hν ht p
      change dualCellEnergy MiddleCell (restrictMiddleCell q (g a)) ν hν P ≤ 2*‖A a‖*‖p‖^2 at h
      rw [mul_assoc, mul_comm ‖A a‖, ← mul_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_left hA₁ (by positivity))
  have hAmiddle : ∀ a ∈ G, ∀ (q : Fin N × Fin N) (X : Datum2),
      inner ℝ X (coarseOperator ν hν (streamOperator MiddleCell (restrictMiddleCell q (g a)))
        (datumConstant MiddleCell) (potZero MiddleCell) (solZero MiddleCell) X) ≤
        C₀ * (s * ‖WithLp.fst X‖^2 + s⁻¹ * ‖WithLp.snd X‖^2) := by
    intro a ha q X
    refine (tile_coarse_quadratic_le M k hM hk (restrictMiddleCell q (g a)) ν hν X).trans ?_
    calc
      _ ≤ ∑ _j : Fin M × Fin M, tileMass M k hM hk *
          (C₀*(s*‖WithLp.fst X‖^2+s⁻¹*‖WithLp.snd X‖^2)) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hAfine a ha q j X) (tileMass_nonneg M k hM hk)
      _ = _ := by rw [← Finset.sum_mul, sum_tileMass, one_mul]
  have hflux : Integrable (G.indicator (fun a =>
      tileActualFluxEnergy N (M*k) hN (Nat.mul_pos hM hk) (g a) ν hν t p)) μ := by
    have hc := continuous_tileActualFluxEnergy N (M*k) hN (Nat.mul_pos hM hk) ν hν t p
    have hmeas := (hc.measurable.comp_aemeasurable hg).aestronglyMeasurable.indicator hG
    apply (hglobal.const_mul (2*C₀)).mono' hmeas
    filter_upwards with a
    by_cases ha : a ∈ G
    · rw [Set.indicator_of_mem ha, Real.norm_of_nonneg (by
        exact Finset.sum_nonneg fun q _ => mul_nonneg
          (tileMass_nonneg N (M*k) hN (Nat.mul_pos hM hk)) (by positivity))]
      exact tileActualFluxEnergy_le_of_coarse_bound N (M*k) hN (Nat.mul_pos hM hk)
        (g a) ν hν hs₀ hC₀ hts p (hAmiddle a ha)
    · rw [Set.indicator_of_notMem ha, norm_zero]
      exact mul_nonneg (by positivity) (dualCellEnergy_nonneg OuterCell (g a) ν hν P)
  let χ := squareCutoff (N*(M*k)) (Nat.mul_pos hN (Nat.mul_pos hM hk))
  have hχ := squareCutoff_bounds (N*(M*k)) (Nat.mul_pos hN (Nat.mul_pos hM hk)) hL
  have hlocalized : Integrable (fun a => ν*localizedEdgeEnergy OuterCell χ
      (cellDualGradient OuterCell (g a) ν hν P)) μ := by
    have hc : Continuous (fun v : Face OuterCell → ℝ => ν * localizedEdgeEnergy OuterCell χ
        (cellDualGradient OuterCell v ν hν P)) :=
      continuous_const.mul ((continuous_localizedEdgeEnergy OuterCell χ).comp
        (continuous_cellDualGradient OuterCell ν hν P))
    apply (hglobal.const_mul 4).mono' ((hc.measurable.comp_aemeasurable hg).aestronglyMeasurable)
    filter_upwards with a
    change ‖ν*localizedEdgeEnergy OuterCell χ (cellDualGradient OuterCell (g a) ν hν P)‖ ≤
      4*dualCellEnergy OuterCell (g a) ν hν P
    rw [Real.norm_of_nonneg (mul_nonneg hν.le (localizedEdgeEnergy_nonneg OuterCell χ _ hχ))]
    rw [dualCellEnergy, ← mul_assoc 4, mul_comm 4 ν, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (localizedEdgeEnergy_le OuterCell χ (cellDualGradient OuterCell (g a) ν hν P) hχ) hν.le
  let err := fun q a => ‖normalizedCellCoarse MiddleCell (restrictMiddleCell q (g a)) ν hν t -
    ContinuousLinearMap.id ℝ Datum2‖^2
  have herrInt (q : Fin N × Fin N) : Integrable (err q) μ := by
    simpa only [err, Real.norm_of_nonneg (norm_nonneg _)] using
      (hErr₂ q).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have herr : (∫ a, ∑ q, middleCellWeight * err q a ∂μ) ≤ ε^2 := by
    rw [integral_finsetSum _ (fun q _ => (herrInt q).const_mul _)]
    simp only [integral_const_mul]
    calc
      _ ≤ ∑ _q : Fin N × Fin N, middleCellWeight * ε^2 :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (herror q)
          (tileMass_nonneg N (M*k) hN (Nat.mul_pos hM hk))
      _ = _ := by rw [← Finset.sum_mul, sum_tileMass, one_mul]
  exact integral_nested_dualEnergy_contraction_of_fine_bounds N M k hN hM hk μ hL hsmall
    ν hν hs hC₀ ht hts p gm g H z G hG
    (fun a => abs_le_cellHeightMaximum OuterCell (g a))
    (fun a => cellHeightMaximum_nonneg OuterCell (g a)) hz (fun a _ => hmean a)
    hAfine hscale hlocal hstat hglobal hE hM₂ hH hflux hlocalized
    (integrable_finsetSum _ fun q _ => (herrInt q).const_mul _) herr hd

private theorem dualCellEnergy_le_of_height_bound (R : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (v : Face R → ℝ) (H : ℝ), 0 ≤ H → (∀ x, |v x| ≤ H) →
        dualCellEnergy R v ν hν P ≤ A + B * H^2 := by
  let c := datumConstant R
  let F := c (WithLp.fst P)
  let J := c (WithLp.snd P)
  let d := inner ℝ (WithLp.fst P) (WithLp.snd P)
  let A := ν*‖F‖^2 + 2*ν⁻¹*‖J‖^2 + 2*|d|
  let B := 8*ν⁻¹*‖F‖^2
  refine ⟨A, B, by dsimp only [A]; positivity, by dsimp only [B]; positivity, ?_⟩
  intro v H hH hv
  let S := streamOperator R v
  have hS : ‖S F‖ ≤ 2*H*‖F‖ := streamOperator_norm_apply_le R v F hv
  have hres : ‖J - S F‖^2 ≤ 2*‖J‖^2 + 8*H^2*‖F‖^2 := by
    have htri := (norm_sub_le J (S F)).trans (add_le_add_right hS ‖J‖)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖J‖ + 2*H*‖F‖)).mpr htri
    nlinarith only [hsq, sq_nonneg (‖J‖ - 2*H*‖F‖)]
  have hmin := primalMinimizer_energy_le ν hν S c (potZero R) (solZero R) P 0
    ((pairSubspace (potZero R) (solZero R)).zero_mem)
  rw [add_zero, ← coarseOperator_energy] at hmin
  change _ ≤ ν*‖F‖^2 + ν⁻¹*‖J-S F‖^2 at hmin
  rw [dualCellEnergy, cellDualGradient_energy]
  change inner ℝ P (coarseOperator ν hν S c (potZero R) (solZero R) P) - 2*d ≤ _
  have hbound := mul_le_mul_of_nonneg_left hres (inv_nonneg.mpr hν.le)
  calc
    _ ≤ ν*‖F‖^2 + ν⁻¹*(2*‖J‖^2 + 8*H^2*‖F‖^2) - 2*d :=
      sub_le_sub_right (hmin.trans (add_le_add_right hbound _)) _
    _ ≤ ν*‖F‖^2 + ν⁻¹*(2*‖J‖^2 + 8*H^2*‖F‖^2) + 2*|d| := by
      rw [sub_eq_add_neg, ← mul_neg]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (neg_le_abs d) (by norm_num)) _
    _ = _ := by dsimp only [A, B]; ring

private theorem integrable_dualCellEnergy_of_height_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Rect) (g : Ω → Face R → ℝ) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (hm : AEStronglyMeasurable (fun a => dualCellEnergy R (g a) ν hν P) μ)
    (H : Ω → ℝ) (hH : MemLp H 2 μ) (hH₀ : ∀ a, 0 ≤ H a) (hbound : ∀ a x, |g a x| ≤ H a) :
    Integrable (fun a => dualCellEnergy R (g a) ν hν P) μ := by
  obtain ⟨A, B, _, _, hAB⟩ := dualCellEnergy_le_of_height_bound R ν hν P
  have hsq : Integrable (fun a => (H a)^2) μ := by
    have h := hH.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hint := (integrable_const (μ := μ) A).add (hsq.const_mul B)
  apply hint.mono' hm
  filter_upwards with a
  rw [Real.norm_of_nonneg (dualCellEnergy_nonneg R (g a) ν hν P)]
  exact hAB (g a) (H a) (hH₀ a) (hbound a)

/-- Stationarity and an integrable squared height maximum give monotonicity
of the expected dual energy under tiling. -/
theorem integral_dualCellEnergy_le_of_stationary
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (g : Ω → Face (largeSquare N r hN hr) → ℝ) (hg : AEMeasurable g μ)
    (hH : MemLp (fun a => cellHeightMaximum (largeSquare N r hN hr) (g a)) 2 μ) (gm : ℝ)
    (hstat : ∀ q : Fin N × Fin N, (∫ a, dualCellEnergy (smallSquare r hr)
      (restrictTileFace N r hN hr q (g a)) ν hν P ∂μ) = gm) :
    (∫ a, dualCellEnergy (largeSquare N r hN hr) (g a) ν hν P ∂μ) ≤ gm := by
  let R := largeSquare N r hN hr
  let H := fun a => cellHeightMaximum R (g a)
  have h₀ : ∀ a, 0 ≤ H a := fun a => cellHeightMaximum_nonneg R (g a)
  have h₁ : ∀ a x, |g a x| ≤ H a := fun a => abs_le_cellHeightMaximum R (g a)
  have hm := ((continuous_dualCellEnergy R ν hν P).measurable.comp_aemeasurable hg).aestronglyMeasurable
  have hglobal := integrable_dualCellEnergy_of_height_bound R g ν hν P hm H hH h₀ h₁
  have hlocal (q : Fin N × Fin N) : Integrable (fun a => dualCellEnergy (smallSquare r hr)
      (restrictTileFace N r hN hr q (g a)) ν hν P) μ := by
    have hc : Continuous (fun v : Face R → ℝ =>
        dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q v) ν hν P) :=
      (continuous_dualCellEnergy (smallSquare r hr) ν hν P).comp
        (continuous_pi fun f => continuous_apply (tileFace N r hN hr q f))
    exact integrable_dualCellEnergy_of_height_bound (smallSquare r hr)
      (fun a => restrictTileFace N r hN hr q (g a)) ν hν P
      (hc.measurable.comp_aemeasurable hg).aestronglyMeasurable H hH h₀
      (fun a x => h₁ a (tileFace N r hN hr q x))
  have hgap := integral_tileCoarseGap_eq_of_stationary N r hN hr μ g ν hν P gm hlocal hstat hglobal
  have hnonneg : 0 ≤ ∫ a, tileCoarseGap N r hN hr (g a) ν hν P ∂μ :=
    integral_nonneg (fun a => tileCoarseGap_nonneg N r hN hr (g a) ν hν P)
  exact sub_nonneg.mp (hgap ▸ hnonneg)

/-- The mean energy on a tiled square is at most the common mean energy on
its tiles. Stationarity identifies the tile expectations in Section 5. -/
theorem integral_finiteRange_dualCellEnergy_le_of_stationary
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (g : FiniteRangeMap Ω (Face (largeSquare N r hN hr) → ℝ)) (gm : ℝ)
    (hstat : ∀ q : Fin N × Fin N,
      (∫ ω, dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q (g.toFun ω))
        ν hν P ∂μ) = gm) :
    (∫ ω, dualCellEnergy (largeSquare N r hN hr) (g.toFun ω) ν hν P ∂μ) ≤ gm := by
  exact integral_dualCellEnergy_le_of_stationary μ N r hN hr ν hν P g.toFun
    g.measurable_toFun.aemeasurable (g.memLp_comp 2 (cellHeightMaximum _)) gm hstat

/-- For a finite-range random height, the fixed-cutoff contraction follows
from the fine-scale pointwise bound and the middle-scale second moment.
The local expectations agree by stationarity in the manuscript. -/
theorem integral_finiteRange_fixedCutoff_contraction
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hL : 2 ≤ N*(M*k)) (hsmall : 32*((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ) ≤ 1/4)
    (ν : ℝ) (hν : 0 < ν) {s C₀ ε : ℝ} (hs : ν ≤ s) (hC₀ : 0 ≤ C₀)
    {t : ℝ} (ht : t ≠ 0) (hts : t^2 = s⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (gm : ℝ)
    (g : FiniteRangeMap Ω (Face OuterCell → ℝ)) (G : Set Ω) (hG : MeasurableSet G)
    (hAfine : ∀ ω ∈ G, ∀ (q : Fin N × Fin N) (j : Fin M × Fin M) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator FineCell (restrictTileFace M k hM hk j (restrictMiddleCell q (g.toFun ω))))
        (datumConstant FineCell) (potZero FineCell) (solZero FineCell) X) ≤
      C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2))
    (hscale : (k : ℝ) ≤ Real.sqrt (2*C₀*ν/s)*((M*k : ℕ) : ℝ))
    (hstat : ∀ q : Fin N × Fin N,
      (∫ ω, dualCellEnergy MiddleCell (restrictMiddleCell q (g.toFun ω)) ν hν
        (datumDiagonalScale t (pair p p)) ∂μ) = gm)
    (herror : ∀ q : Fin N × Fin N,
      (∫ ω, ‖normalizedCellCoarse MiddleCell (restrictMiddleCell q (g.toFun ω)) ν hν t -
        ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂μ) ≤ ε ^ 2)
    (hd : 4*(200*Real.sqrt (8*C₀)+64)*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ)) < 1/2) :
    let gn := ∫ ω, dualCellEnergy OuterCell (g.toFun ω) ν hν (datumDiagonalScale t (pair p p)) ∂μ
    let a := 1600*Real.sqrt (8*C₀)
    let d := 4*(200*Real.sqrt (8*C₀)+64)*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ))
    let Mn := Real.sqrt (∫ ω, ‖normalizedCellCoarse OuterCell (g.toFun ω) ν hν t‖ ^ 2 ∂μ)
    let Hn := Real.sqrt (∫ ω, (cellHeightMaximum OuterCell (g.toFun ω)) ^ 2 ∂μ)
    let R := 16*(200*Real.sqrt (8*C₀)+64)*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ))*
      ν⁻¹*Hn*Mn*‖p‖^2 + 32*Mn*‖p‖^2*Real.sqrt (μ.real Gᶜ)
    let K := 16+a^2*C₀/2
    gn ≤ (K/(K+1/2-d))*gm + (a^2/2*(ε^2*‖p‖^2)+R)/(K+1/2-d) := by
  exact integral_fixedCutoff_contraction N M k hN hM hk μ hL hsmall
    ν hν hs hC₀ ht hts p gm g.toFun g.measurable_toFun.aemeasurable G hG
    (g.memLp_comp 2 (cellHeightMaximum OuterCell))
    (g.memLp_comp 2 (fun v => ‖normalizedCellCoarse OuterCell v ν hν t‖))
    hAfine hscale hstat (fun q => g.memLp_comp 2 (fun v =>
      ‖normalizedCellCoarse MiddleCell (restrictMiddleCell q v) ν hν t -
        ContinuousLinearMap.id ℝ Datum2‖))
    herror hd

end
end SquareIce.FiniteCell.Grid
