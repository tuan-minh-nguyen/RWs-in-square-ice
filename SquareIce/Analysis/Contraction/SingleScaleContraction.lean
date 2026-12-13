import SquareIce.Analysis.Contraction.CutoffOscillation
import SquareIce.Analysis.Contraction.NormalizedFluxExpectation

/-!
# Single-scale localization of the adjoint-form pairing

The defining plaquette form is exactly additive under the weighted
restriction of BOTH edge fields. Thus the localization test can be
paired directly with the local adjoint fluxes at the first admissible
scale. No comparison of a local flux with a globally restricted flux,
nor a telescoping chain of coarser mean tests, is needed.

The error term is the oscillation of the test field on that one scale.
-/

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

private theorem abs_weighted_inner_sum_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ι → ℝ) (hm : ∀ i,0 ≤ m i) (F G : ι → E) :
    |∑ i,m i*inner ℝ (F i) (G i)|≤
      Real.sqrt (∑ i,m i*‖F i‖^2)*Real.sqrt (∑ i,m i*‖G i‖^2) := by
  calc
    _ ≤ ∑ i,|m i*inner ℝ (F i) (G i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,m i*‖F i‖*‖G i‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (hm i),mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hm i)
    _ ≤ _ := weighted_tile_sum_mul_le m (fun i => ‖F i‖) (fun i => ‖G i‖)
      hm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

/-- The absolute global pairing is bounded directly at a single
partition scale. The second term contains the local flux mean,
not the mean of a globally restricted flux. -/
theorem abs_adjointPairing_singleScale_le
    (ν : ℝ) (hν : 0≤ν)
    (g : Face (largeSquare N r hN hr) → ℝ)
    (V F : EdgeField (largeSquare N r hN hr)) {H : ℝ}
    (hH : 0≤H) (hg : ∀ z, |g z|≤H) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    let J := fun q => adjointFlux ν (streamOperator Q (restrictTileFace N r hN hr q g))
      (restrictTileEdge N r hN hr q F)
    |inner ℝ V (adjointFlux ν (streamOperator U g) F)|≤
      ‖V‖*Real.sqrt (∑ q : Fin N × Fin N,tileMass N r hN hr*‖datumMean Q (J q)‖^2)+
      Real.sqrt (∑ q : Fin N × Fin N,tileMass N r hN hr*
        ‖centeredEdge Q (restrictTileEdge N r hN hr q V)‖^2)*
        ((ν+2*H)*‖F‖) := by
  dsimp only
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let m := fun _ : Fin N × Fin N => tileMass N r hN hr
  let Vq := fun q => restrictTileEdge N r hN hr q V
  let Fq := fun q => restrictTileEdge N r hN hr q F
  let J := fun q => adjointFlux ν (streamOperator Q (restrictTileFace N r hN hr q g)) (Fq q)
  let M := fun q => datumMean Q (Vq q)
  let L := fun q => datumMean Q (J q)
  let X := fun q => centeredEdge Q (Vq q)
  let Y := fun q => centeredEdge Q (J q)
  have hm (q : Fin N × Fin N) : 0 ≤ m q := tileMass_nonneg N r hN hr
  have hp : inner ℝ V (adjointFlux ν (streamOperator U g) F)=
      (∑ q,m q*inner ℝ (M q) (L q))+(∑ q,m q*inner ℝ (X q) (Y q)) := by
    calc
      _ = ∑ q,m q*inner ℝ (Vq q) (J q) :=
        (sum_tileAdjointPairing N r hN hr ν g V F).symm
      _ = ∑ q,m q*(inner ℝ (M q) (L q)+inner ℝ (X q) (Y q)) := by
        apply Finset.sum_congr rfl
        intro q _
        dsimp only [M,L,X,Y]
        rw [cellInner_mean_centered]
      _ = _ := by simp only [mul_add,Finset.sum_add_distrib]
  have hM : Real.sqrt (∑ q,m q*‖M q‖^2)≤‖V‖ := by
    have hh : (∑ q,m q*‖M q‖^2)≤‖V‖^2 := by
      calc
        _ ≤ ∑ q,m q*‖Vq q‖^2 := Finset.sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_left (cellMean_norm_sq_le Q (Vq q)) (hm q)
        _ = _ := sum_tileNormSq N r hN hr V
    exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq (norm_nonneg V))
  have hJ (q : Fin N × Fin N) : ‖J q‖≤(ν+2*H)*‖Fq q‖ := by
    dsimp only [J]
    unfold adjointFlux
    rw [streamOperator_adjoint,LinearMap.neg_apply]
    calc
      _ ≤ ‖ν • Fq q‖+‖-(streamOperator Q (restrictTileFace N r hN hr q g) (Fq q))‖ :=
        norm_add_le _ _
      _ ≤ ν*‖Fq q‖+2*H*‖Fq q‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hν,norm_neg]
        exact add_le_add (le_refl _) (streamOperator_norm_apply_le Q
          (restrictTileFace N r hN hr q g) (Fq q) (fun z => hg (tileFace N r hN hr q z)))
      _ = _ := by ring
  have hY : Real.sqrt (∑ q,m q*‖Y q‖^2)≤(ν+2*H)*‖F‖ := by
    have hh (q : Fin N × Fin N) :
        ‖Y q‖^2≤(ν+2*H)^2*‖Fq q‖^2 := by
      have h := (sq_le_sq₀ (norm_nonneg (J q)) (by positivity :
        0≤(ν+2*H)*‖Fq q‖)).mpr (hJ q)
      rw [mul_pow] at h
      exact (centeredEdge_norm_sq_le Q (J q)).trans h
    have hsum : (∑ q,m q*‖Y q‖^2)≤((ν+2*H)*‖F‖)^2 := by
      calc
        _ ≤ ∑ q,m q*((ν+2*H)^2*‖Fq q‖^2) :=
          Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hh q) (hm q)
        _ = (ν+2*H)^2*(∑ q,m q*‖Fq q‖^2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          ring
        _ = _ := by
          change (ν+2*H)^2*(∑ q,tileMass N r hN hr*
            ‖restrictTileEdge N r hN hr q F‖^2)=_
          rw [sum_tileNormSq N r hN hr,mul_pow]
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))
  rw [hp]
  calc
    _ ≤ |∑ q,m q*inner ℝ (M q) (L q)|+
          |∑ q,m q*inner ℝ (X q) (Y q)| := abs_add_le _ _
    _ ≤ Real.sqrt (∑ q,m q*‖M q‖^2)*Real.sqrt (∑ q,m q*‖L q‖^2)+
          Real.sqrt (∑ q,m q*‖X q‖^2)*Real.sqrt (∑ q,m q*‖Y q‖^2) :=
      add_le_add (abs_weighted_inner_sum_le m hm M L) (abs_weighted_inner_sum_le m hm X Y)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hY (Real.sqrt_nonneg _))

/-- After inserting the two cutoff oscillation estimates, the pairing
has the precise form needed for celdec, with just the level-m flux
second moment. The normalized scale satisfies s≥ν. -/
theorem abs_adjointPairing_singleScale_normalized_le
    (ν : ℝ) (hν : 0<ν) {s H C δ : ℝ}
    (hs : ν ≤ s) (hH : 0≤H) (hC : 0≤C) (hδ : 0≤δ)
    (g : Face (largeSquare N r hN hr) → ℝ)
    (hg : ∀ z, |g z|≤H)
    (V F : EdgeField (largeSquare N r hN hr))
    (hV : s*‖V‖^2≤C^2*ν*‖F‖^2)
    (hosc : s*(∑ q : Fin N × Fin N,tileMass N r hN hr*
      ‖centeredEdge (smallSquare r hr) (restrictTileEdge N r hN hr q V)‖^2)≤
      C^2*δ^2*ν*‖F‖^2) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    let J := fun q => adjointFlux ν (streamOperator Q (restrictTileFace N r hN hr q g))
      (restrictTileEdge N r hN hr q F)
    |inner ℝ V (adjointFlux ν (streamOperator U g) F)|≤
      C*Real.sqrt (ν*‖F‖^2)*Real.sqrt
        (s⁻¹*(∑ q : Fin N × Fin N,tileMass N r hN hr*‖datumMean Q (J q)‖^2))+
      C*δ*(1+2*H/ν)*ν*‖F‖^2 := by
  dsimp only
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let J := fun q => adjointFlux ν (streamOperator Q (restrictTileFace N r hN hr q g))
    (restrictTileEdge N r hN hr q F)
  let M := ∑ q : Fin N × Fin N,tileMass N r hN hr*‖datumMean Q (J q)‖^2
  let O := ∑ q : Fin N × Fin N,tileMass N r hN hr*
    ‖centeredEdge Q (restrictTileEdge N r hN hr q V)‖^2
  have hs0 : 0<s := hν.trans_le hs
  have hM : 0≤M := Finset.sum_nonneg fun q _ =>
    mul_nonneg (tileMass_nonneg N r hN hr) (sq_nonneg _)
  have hO : 0≤O := Finset.sum_nonneg fun q _ =>
    mul_nonneg (tileMass_nonneg N r hN hr) (sq_nonneg _)
  have hfirst : ‖V‖*Real.sqrt M≤C*Real.sqrt (ν*‖F‖^2)*Real.sqrt (s⁻¹*M) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hM,mul_pow,mul_pow,
      Real.sq_sqrt (mul_nonneg hν.le (sq_nonneg _)),
      Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hs0.le) hM)]
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ hs0).mpr (by
      simpa only [mul_comm s (‖V‖^2)] using hV)) hM
    calc
      _ ≤ (C^2*ν*‖F‖^2/s)*M := h
      _ = _ := by ring
  have hO' : O≤C^2*δ^2*‖F‖^2 := by
    change s*O≤C^2*δ^2*ν*‖F‖^2 at hosc
    have h := mul_le_mul_of_nonneg_right hs (by positivity : 0≤C^2*δ^2*‖F‖^2)
    apply le_of_mul_le_mul_left _ hs0
    nlinarith only [hosc,h]
  have hOsqrt : Real.sqrt O≤C*δ*‖F‖ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg O) (by positivity)).mp
    rw [Real.sq_sqrt hO]
    simpa only [mul_pow] using hO'
  change |inner ℝ V (adjointFlux ν (streamOperator U g) F)|≤
    C*Real.sqrt (ν*‖F‖^2)*Real.sqrt (s⁻¹*M)+_
  have hb := abs_adjointPairing_singleScale_le N r hN hr ν hν.le g V F hH hg
  dsimp only at hb
  change |inner ℝ V (adjointFlux ν (streamOperator U g) F)|≤
    ‖V‖*Real.sqrt M+Real.sqrt O*((ν+2*H)*‖F‖) at hb
  refine hb.trans (add_le_add hfirst ?_)
  calc
    _ ≤ (C*δ*‖F‖)*((ν+2*H)*‖F‖) :=
      mul_le_mul_of_nonneg_right hOsqrt (by positivity)
    _ = _ := by field_simp [hν.ne']

end
end SquareIce.FiniteCell.Grid
