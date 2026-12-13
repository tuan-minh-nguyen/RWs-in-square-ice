import SquareIce.Analysis.Contraction.TileFluxMoment

/-!
# Normalized flux moments in the contraction argument

The normalization of the datum and of the flux is the same in the
coarse operator and in the true local flux. On the good event the
pointwise local flux comparison is integrated against the original
measure. The energy gap is nonnegative everywhere, so the event can
be removed from its expectation without any independence assumption.
-/

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open MeasureTheory
open scoped BigOperators InnerProductSpace
noncomputable section

/-- Multiply the potential datum by t and the flux datum by its reciprocal. -/
def datumDiagonalScale (t : ℝ) : Datum2 →ₗ[ℝ] Datum2 where
  toFun P := pair (t • WithLp.fst P) (t⁻¹ • WithLp.snd P)
  map_add' P Q := by apply pair_ext <;> simp [smul_add]
  map_smul' c P := by apply pair_ext <;> simp [smul_smul, mul_comm]

@[simp] theorem datumDiagonalScale_fst (t : ℝ) (P : Datum2) :
    WithLp.fst (datumDiagonalScale t P)=t • WithLp.fst P := rfl

@[simp] theorem datumDiagonalScale_snd (t : ℝ) (P : Datum2) :
    WithLp.snd (datumDiagonalScale t P)=t⁻¹ • WithLp.snd P := rfl

/-- The actual normalized coarse operator, acting on the Euclidean pair. -/
def normalizedCellCoarse (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0<ν) (t : ℝ) : Datum2 →L[ℝ] Datum2 :=
  (Module.End.toContinuousLinearMap (𝕜 := ℝ) Datum2)
    ((datumDiagonalScale t).comp
      ((coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U)).comp
          (datumDiagonalScale t)))

/-- The specialized endomorphism conversion has exactly the original
threefold composition as its underlying linear map. -/
private theorem normalizedCellCoarse_toLinearMap (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0<ν) (t : ℝ) :
    (normalizedCellCoarse U g ν hν t).toLinearMap =
      (datumDiagonalScale t).comp
        ((coarseOperator ν hν (streamOperator U g)
          (datumConstant U) (potZero U) (solZero U)).comp
            (datumDiagonalScale t)) := rfl

private theorem normalizedCellCoarse_apply (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0<ν) (t : ℝ) (P : Datum2) :
    normalizedCellCoarse U g ν hν t P =
      datumDiagonalScale t (coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U)
          (datumDiagonalScale t P)) := rfl

private theorem normalizedCell_flux_mean_smul (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0<ν) {t : ℝ} (ht : t≠0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    t • datumMean U (adjointFlux ν (streamOperator U g)
      (cellDualGradient U g ν hν (datumDiagonalScale t (pair p p)))) =
    -WithLp.fst ((normalizedCellCoarse U g ν hν t-
      ContinuousLinearMap.id ℝ Datum2) (pair p p)) := by
  let P := datumDiagonalScale t (pair p p)
  have hJ := cellDualGradient_flux_mean U g ν hν P
  have hD : (normalizedCellCoarse U g ν hν t-
      ContinuousLinearMap.id ℝ Datum2) (pair p p) = datumDiagonalScale t
      (coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U) P)-pair p p := by
    rw [sub_apply,ContinuousLinearMap.id_apply,normalizedCellCoarse_apply]
  rw [hJ,datumDiagonalScale_snd,withLp_snd_pair,smul_sub,smul_smul,
    mul_inv_cancel₀ ht,one_smul,hD]
  change p-t • WithLp.fst (coarseOperator ν hν (streamOperator U g)
    (datumConstant U) (potZero U) (solZero U) P) =
      -(t • WithLp.fst (coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U) P)-p)
  abel

private theorem sq_norm_fst_le_two_opNorm (t : ℝ) (D : Datum2 →L[ℝ] Datum2)
    (J p : EuclideanSpace ℝ (Fin 2))
    (he : t • J = -WithLp.fst (D (pair p p))) :
    t^2*‖J‖^2≤2*‖D‖^2*‖p‖^2 := by
  have hnorm : t^2*‖J‖^2=‖WithLp.fst (D (pair p p))‖^2 := by
    calc
      _ = ‖t • J‖^2 := by rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      _ = _ := by rw [he,norm_neg]
  rw [hnorm]
  have h1 : ‖WithLp.fst (D (pair p p))‖≤‖D (pair p p)‖ :=
    WithLp.norm_fst_le (EuclideanSpace ℝ (Fin 2)) (D (pair p p))
  have h2 : ‖D (pair p p)‖≤‖D‖*‖pair p p‖ := D.le_opNorm _
  have h := h1.trans h2
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg D)
    (norm_nonneg (pair p p)))).mpr h
  rw [mul_pow,norm_pair_sq] at hs
  linarith only [hs]

/-- The exact squared flux error at the normalized datum (p,p).
The operator norm is that of the genuine Euclidean four-dimensional
coarse operator, not an entrywise matrix norm. -/
theorem normalizedCellFluxError_sq_le (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0<ν) {t : ℝ} (ht : t≠0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    let P := datumDiagonalScale t (pair p p)
    let B := normalizedCellCoarse U g ν hν t
    t^2*‖datumMean U
      (adjointFlux ν (streamOperator U g) (cellDualGradient U g ν hν P))‖^2 ≤
      2*‖B-ContinuousLinearMap.id ℝ Datum2‖^2*‖p‖^2 := by
  dsimp only
  exact sq_norm_fst_le_two_opNorm t _ _ p
    (normalizedCell_flux_mean_smul U g ν hν ht p)

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

/-- The normalized squared reference-flux error, averaged over the
actual cells. -/
def tileReferenceFluxError
    (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ q : Fin N × Fin N,tileMass N r hN hr*(t^2*
    ‖datumMean (smallSquare r hr)
      (adjointFlux ν (streamOperator (smallSquare r hr)
        (restrictTileFace N r hN hr q g))
        (cellDualGradient (smallSquare r hr) (restrictTileFace N r hN hr q g)
          ν hν (datumDiagonalScale t (pair p p))))‖^2)

/-- The normalized local flux second moment in celfm. -/
def tileActualFluxEnergy
    (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ q : Fin N × Fin N,tileMass N r hN hr*(t^2*
    ‖datumMean (smallSquare r hr)
      (adjointFlux ν (streamOperator (smallSquare r hr)
        (restrictTileFace N r hN hr q g))
        (restrictTileEdge N r hN hr q
          (cellDualGradient (largeSquare N r hN hr) g ν hν
            (datumDiagonalScale t (pair p p)))))‖^2)

/-- The nonnegative actual coarse energy difference. -/
def tileCoarseGap
    (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) : ℝ :=
  (∑ q : Fin N × Fin N,tileMass N r hN hr*
    inner ℝ P (coarseOperator ν hν
      (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g))
      (datumConstant (smallSquare r hr)) (potZero (smallSquare r hr))
      (solZero (smallSquare r hr)) P))-
  inner ℝ P (coarseOperator ν hν (streamOperator (largeSquare N r hN hr) g)
    (datumConstant (largeSquare N r hN hr)) (potZero (largeSquare N r hN hr))
    (solZero (largeSquare N r hN hr)) P)

theorem tileCoarseGap_nonneg
    (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) :
    0≤tileCoarseGap N r hN hr g ν hν P :=
  sub_nonneg.mpr (tile_coarse_quadratic_le N r hN hr g ν hν P)

theorem tileReferenceFluxError_le
    (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) {t : ℝ} (ht : t≠0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    tileReferenceFluxError N r hN hr g ν hν t p ≤
      2*‖p‖^2*(∑ q : Fin N × Fin N,tileMass N r hN hr*
        ‖normalizedCellCoarse (smallSquare r hr) (restrictTileFace N r hN hr q g)
          ν hν t-ContinuousLinearMap.id ℝ Datum2‖^2) := by
  unfold tileReferenceFluxError
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  have h := normalizedCellFluxError_sq_le (smallSquare r hr)
    (restrictTileFace N r hN hr q g) ν hν ht p
  dsimp only at h
  calc
    _ ≤ tileMass N r hN hr*(2*
        ‖normalizedCellCoarse (smallSquare r hr) (restrictTileFace N r hN hr q g)
          ν hν t-ContinuousLinearMap.id ℝ Datum2‖^2*‖p‖^2) :=
      mul_le_mul_of_nonneg_left h (tileMass_nonneg N r hN hr)
    _ = _ := by ring

/-- The good-event celfm estimate, with the explicit weighted normalization
t²=s⁻¹. The expectation of the actual coarse gap and the matrix-error
second moment are the two statistical inputs of the manuscript. -/
theorem integral_tileActualFluxEnergy_indicator_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : Ω → Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) {t s C₀ ε : ℝ}
    (ht : t≠0) (hs : 0<s) (hts : t^2=s⁻¹) (hC₀ : 0≤C₀)
    (p : EuclideanSpace ℝ (Fin 2)) (G : Set Ω)
    (hA : ∀ ω ∈ G, ∀ (q : Fin N × Fin N) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)))
        (datumConstant (smallSquare r hr)) (potZero (smallSquare r hr))
        (solZero (smallSquare r hr)) X) ≤
      C₀*(s*‖WithLp.fst X‖^2+s⁻¹*‖WithLp.snd X‖^2))
    (hgapInt : Integrable (fun ω => tileCoarseGap N r hN hr (g ω) ν hν
      (datumDiagonalScale t (pair p p))) μ)
    (herrInt : Integrable (fun ω =>
      ∑ q : Fin N × Fin N,tileMass N r hN hr*
        ‖normalizedCellCoarse (smallSquare r hr) (restrictTileFace N r hN hr q (g ω))
          ν hν t-ContinuousLinearMap.id ℝ Datum2‖^2) μ)
    (herror : (∫ ω,∑ q : Fin N × Fin N,tileMass N r hN hr*
        ‖normalizedCellCoarse (smallSquare r hr) (restrictTileFace N r hN hr q (g ω))
          ν hν t-ContinuousLinearMap.id ℝ Datum2‖^2 ∂μ)≤ε^2) :
    (∫ ω,G.indicator (fun ω => tileActualFluxEnergy N r hN hr (g ω) ν hν t p) ω ∂μ)≤
      4*C₀*(∫ ω,tileCoarseGap N r hN hr (g ω) ν hν
        (datumDiagonalScale t (pair p p)) ∂μ)+4*ε^2*‖p‖^2 := by
  classical
  let P := datumDiagonalScale t (pair p p)
  let D := fun ω => tileCoarseGap N r hN hr (g ω) ν hν P
  let E := fun ω => ∑ q : Fin N × Fin N,tileMass N r hN hr*
    ‖normalizedCellCoarse (smallSquare r hr) (restrictTileFace N r hN hr q (g ω))
      ν hν t-ContinuousLinearMap.id ℝ Datum2‖^2
  let F := fun ω => tileActualFluxEnergy N r hN hr (g ω) ν hν t p
  have hnon (ω : Ω) : 0≤G.indicator F ω := by
    by_cases hω : ω∈G
    · rw [Set.indicator_of_mem hω]
      unfold F tileActualFluxEnergy
      exact Finset.sum_nonneg fun q _ => mul_nonneg (tileMass_nonneg N r hN hr) (by positivity)
    · rw [Set.indicator_of_notMem hω]
  have hupper (ω : Ω) : G.indicator F ω≤4*C₀*D ω+4*‖p‖^2*E ω := by
    by_cases hω : ω∈G
    · rw [Set.indicator_of_mem hω]
      have h := sum_tileDualGradient_flux_mean_sq_le N r hN hr (g ω) ν hν P hs hC₀
        (hA ω hω)
      dsimp only at h
      have he := tileReferenceFluxError_le N r hN hr (g ω) ν hν ht p
      change tileReferenceFluxError N r hN hr (g ω) ν hν t p≤2*‖p‖^2*E ω at he
      have hRef : tileReferenceFluxError N r hN hr (g ω) ν hν t p =
          s⁻¹*(∑ q : Fin N × Fin N,tileMass N r hN hr*
            ‖WithLp.snd P-WithLp.fst (coarseOperator ν hν
              (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)))
              (datumConstant (smallSquare r hr)) (potZero (smallSquare r hr))
              (solZero (smallSquare r hr)) P)‖^2) := by
        unfold tileReferenceFluxError
        simp only [hts,cellDualGradient_flux_mean]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
      have hActual : F ω≤4*C₀*D ω+2*tileReferenceFluxError N r hN hr (g ω) ν hν t p := by
        rw [hRef]
        unfold F tileActualFluxEnergy D tileCoarseGap
        rw [hts]
        linarith only [h]
      have h' := hActual
      linarith only [h',he]
    · rw [Set.indicator_of_notMem hω]
      exact add_nonneg (mul_nonneg (by positivity) (tileCoarseGap_nonneg N r hN hr (g ω) ν hν P))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ =>
          mul_nonneg (tileMass_nonneg N r hN hr) (sq_nonneg _)))
  have hi : Integrable (fun ω => 4*C₀*D ω+4*‖p‖^2*E ω) μ :=
    (hgapInt.const_mul _).add (herrInt.const_mul _)
  change (∫ ω,G.indicator F ω ∂μ)≤4*C₀*(∫ ω,D ω ∂μ)+_
  calc
    _ ≤ ∫ ω,4*C₀*D ω+4*‖p‖^2*E ω ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ hnon) hi (ae_of_all _ hupper)
    _ = 4*C₀*(∫ ω,D ω ∂μ)+4*‖p‖^2*(∫ ω,E ω ∂μ) := by
      rw [integral_add (hgapInt.const_mul _) (herrInt.const_mul _),integral_const_mul,integral_const_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left herror (by positivity : 0≤4*‖p‖^2)
      linarith only [h]

end
end SquareIce.FiniteCell.Grid
