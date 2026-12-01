import SquareIce.Analysis.O3BoundaryFlux
import SquareIce.Analysis.O3CutoffOscillation
import SquareIce.Analysis.O3TileDualComparison

/-!
# Exact telescoping of local means and flux comparison

Use the weighted local restrictions at every scale. In particular
the parent mean is a constant field in the parent cell; it is never
defined by identifying different means on a shared edge.
-/

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

/-- The weighted child mean increments have exactly the difference
between the child-pairing sum and the parent-pairing term. -/
theorem tileMeanPairing_increment
    (F G : EdgeField (largeSquare N r hN hr)) :
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      inner ℝ (datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q F)-
        datumMean (largeSquare N r hN hr) F)
        (datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q G))) =
      (∑ q : Fin N × Fin N,tileMass N r hN hr*
        inner ℝ (datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q F))
          (datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q G)))-
      inner ℝ (datumMean (largeSquare N r hN hr) F)
        (datumMean (largeSquare N r hN hr) G) := by
  simp_rw [inner_sub_left,mul_sub,Finset.sum_sub_distrib]
  rw [sum_tileMeanPairing N r hN hr]

/-- The weighted squared increments of the means are controlled by
the oscillation on the parent cell. -/
theorem sum_tileMean_increment_sq_le
    (F : EdgeField (largeSquare N r hN hr)) :
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      ‖datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q F)-
        datumMean (largeSquare N r hN hr) F‖^2) ≤
      ‖centeredEdge (largeSquare N r hN hr) F‖^2 := by
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let d := datumMean U F
  have he (q : Fin N × Fin N) :
      restrictTileEdge N r hN hr q (centeredEdge U F)=
        restrictTileEdge N r hN hr q F-datumConstant Q d := by
    funext e
    change F (tileEdge N r hN hr q e)-
      datumConstant U d (tileEdge N r hN hr q e)=
      F (tileEdge N r hN hr q e)-datumConstant Q d e
    cases e <;> rfl
  calc
    _ = ∑ q : Fin N × Fin N,tileMass N r hN hr*
        ‖datumMean Q (restrictTileEdge N r hN hr q (centeredEdge U F))‖^2 := by
      apply Finset.sum_congr rfl
      intro q _
      rw [he,map_sub,datum_mean_constant]
    _ ≤ ∑ q : Fin N × Fin N,tileMass N r hN hr*
        ‖restrictTileEdge N r hN hr q (centeredEdge U F)‖^2 :=
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
        (cellMean_norm_sq_le Q _) (tileMass_nonneg N r hN hr)
    _ = _ := sum_tileNormSq N r hN hr _

/-- Weighted Cauchy-Schwarz for the actual family of local mean tests. -/
theorem abs_tileMean_pairing_le
    (v w : Fin N × Fin N → EuclideanSpace ℝ (Fin 2)) :
    |∑ q : Fin N × Fin N,tileMass N r hN hr*inner ℝ (v q) (w q)| ≤
      Real.sqrt (∑ q : Fin N × Fin N,tileMass N r hN hr*‖v q‖^2)*
      Real.sqrt (∑ q : Fin N × Fin N,tileMass N r hN hr*‖w q‖^2) := by
  calc
    _ ≤ ∑ q : Fin N × Fin N,|tileMass N r hN hr*inner ℝ (v q) (w q)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q : Fin N × Fin N,tileMass N r hN hr*‖v q‖*‖w q‖ := by
      apply Finset.sum_le_sum
      intro q _
      rw [abs_mul,abs_of_nonneg (tileMass_nonneg N r hN hr),mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
        (tileMass_nonneg N r hN hr)
    _ ≤ _ := weighted_tile_sum_mul_le (fun _ => tileMass N r hN hr)
      (fun q => ‖v q‖) (fun q => ‖w q‖) (fun _ => tileMass_nonneg N r hN hr)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

/-- On each tile the symmetric part of the adjoint flux cancels.
The discrepancy of the two means is the negative of the stream
discrepancy. This is an exact identity for arbitrary edge fields. -/
theorem tileAdjointMean_sub_eq_stream
    (ν : ℝ) (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr)) (q : Fin N × Fin N) :
    datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q
        (adjointFlux ν (streamOperator (largeSquare N r hN hr) g) F))-
      datumMean (smallSquare r hr) (adjointFlux ν
        (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g))
        (restrictTileEdge N r hN hr q F)) =
      -datumMean (smallSquare r hr)
        (restrictTileEdge N r hN hr q (streamOperator (largeSquare N r hN hr) g F)-
          streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
            (restrictTileEdge N r hN hr q F)) := by
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let G := restrictTileEdge N r hN hr q F
  let K := restrictTileEdge N r hN hr q (streamOperator U g F)
  let K' := streamOperator Q (restrictTileFace N r hN hr q g) G
  have he : restrictTileEdge N r hN hr q (adjointFlux ν (streamOperator U g) F)=
      ν • G-K := by
    unfold adjointFlux
    rw [streamOperator_adjoint,LinearMap.neg_apply]
    funext e
    rfl
  rw [he]
  change datumMean Q (ν • G-K)-
    datumMean Q (adjointFlux ν (streamOperator Q (restrictTileFace N r hN hr q g)) G)=
    -datumMean Q (K-K')
  unfold adjointFlux
  rw [streamOperator_adjoint,LinearMap.neg_apply]
  change datumMean Q (ν • G-K)-datumMean Q (ν • G-K')=-datumMean Q (K-K')
  simp only [map_sub,map_smul]
  abel

/-- The area-weighted squared discrepancy for the actual adjoint
fluxes. This is the summed form of celbd used in celtel. -/
theorem sum_tileAdjointMean_discrepancy_sq_le
    (ν : ℝ) (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr))
    {H : ℝ} (hH : 0≤H) (hg : ∀ z, |g z|≤H) :
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      ‖datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q
          (adjointFlux ν (streamOperator (largeSquare N r hN hr) g) F))-
        datumMean (smallSquare r hr) (adjointFlux ν
          (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g))
          (restrictTileEdge N r hN hr q F))‖^2)≤
      16*(r:ℝ)⁻¹*H^2*‖F‖^2 := by
  simp_rw [tileAdjointMean_sub_eq_stream N r hN hr ν g F,norm_neg]
  exact sum_tileStream_mean_discrepancy_sq_le N r hN hr g F hH hg

/-- The weighted pairing of any family of local two-vector tests with
the global adjoint flux can be compared with its pairing against the
actual local adjoint fluxes. This applies to the mean increments
and to the terminal mean, without any maximum assumption on F. -/
theorem abs_tileAdjointMean_pairing_le
    (ν : ℝ) (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr))
    (v : Fin N × Fin N → EuclideanSpace ℝ (Fin 2))
    {H : ℝ} (hH : 0≤H) (hg : ∀ z, |g z|≤H) :
    |∑ q : Fin N × Fin N,tileMass N r hN hr*
      inner ℝ (v q) (datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q
        (adjointFlux ν (streamOperator (largeSquare N r hN hr) g) F)))|≤
      Real.sqrt (∑ q : Fin N × Fin N,tileMass N r hN hr*‖v q‖^2)*
        (Real.sqrt (∑ q : Fin N × Fin N,tileMass N r hN hr*
          ‖datumMean (smallSquare r hr) (adjointFlux ν
            (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g))
            (restrictTileEdge N r hN hr q F))‖^2)+
          4*Real.sqrt ((r:ℝ)⁻¹)*H*‖F‖) := by
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let J := fun q => datumMean Q (restrictTileEdge N r hN hr q
    (adjointFlux ν (streamOperator U g) F))
  let j := fun q => datumMean Q (adjointFlux ν
    (streamOperator Q (restrictTileFace N r hN hr q g)) (restrictTileEdge N r hN hr q F))
  let m := tileMass N r hN hr
  let T := Real.sqrt (∑ q,m*‖v q‖^2)
  let D := Real.sqrt (∑ q,m*‖J q-j q‖^2)
  have he : (∑ q,m*inner ℝ (v q) (J q))=
      (∑ q,m*inner ℝ (v q) (j q))+(∑ q,m*inner ℝ (v q) (J q-j q)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [inner_sub_right]
    ring
  have hD : D≤4*Real.sqrt ((r:ℝ)⁻¹)*H*‖F‖ := by
    have hs : 0≤∑ q,m*‖J q-j q‖^2 :=
      Finset.sum_nonneg fun q _ => mul_nonneg (tileMass_nonneg N r hN hr) (sq_nonneg _)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hs]
    have h := sum_tileAdjointMean_discrepancy_sq_le N r hN hr ν g F hH hg
    change (∑ q,m*‖J q-j q‖^2)≤_ at h
    calc
      _ ≤ 16*(r:ℝ)⁻¹*H^2*‖F‖^2 := h
      _ = _ := by
        simp only [mul_pow,Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg r))]
        ring
  change |∑ q,m*inner ℝ (v q) (J q)|≤
    T*(Real.sqrt (∑ q,m*‖j q‖^2)+4*Real.sqrt ((r:ℝ)⁻¹)*H*‖F‖)
  rw [he]
  calc
    _ ≤ |∑ q,m*inner ℝ (v q) (j q)|+|∑ q,m*inner ℝ (v q) (J q-j q)| :=
      abs_add_le _ _
    _ ≤ T*Real.sqrt (∑ q,m*‖j q‖^2)+T*D :=
      add_le_add (abs_tileMean_pairing_le N r hN hr v j)
        (abs_tileMean_pairing_le N r hN hr v (fun q => J q-j q))
    _ ≤ _ := by
      rw [mul_add]
      have hT : 0 ≤ T := Real.sqrt_nonneg _
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hD hT)

end
end SquareIce.FiniteCell.Grid
