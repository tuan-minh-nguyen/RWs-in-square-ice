import SquareIce.Analysis.Contraction.TileOscillation
import SquareIce.Analysis.Contraction.HarmonicMean

/-!
# Improved Poincare inequality on the actual tiled square

Split the pairing on each local edge space separately. The large
square is embedded isometrically into the product of those spaces
by restriction. On shared edges the two local means need not agree,
so no orthogonal projection of the original global edge space is used.
-/

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

private theorem weighted_sum_sq_nonneg {ι : Type*} [Fintype ι]
    (w a : ι → ℝ) (hw : ∀ i,0≤w i) :
    0≤∑ i,w i*(a i)^2 :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem weighted_tile_sum_mul_le {ι : Type*} [Fintype ι]
    (w a b : ι → ℝ) (hw : ∀ i,0≤w i)
    (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i) :
    (∑ i,w i*a i*b i) ≤
      Real.sqrt (∑ i,w i*(a i)^2)*Real.sqrt (∑ i,w i*(b i)^2) := by
  let A : ι → ℝ := fun i => Real.sqrt (w i)*a i
  let B : ι → ℝ := fun i => Real.sqrt (w i)*b i
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) A B
  have hAB (i : ι) : A i*B i=w i*a i*b i := by
    dsimp [A,B]
    calc
      _ = (Real.sqrt (w i))^2*a i*b i := by ring
      _ = _ := by rw [Real.sq_sqrt (hw i)]
  have hAA (i : ι) : (A i)^2=w i*(a i)^2 := by
    dsimp [A]
    rw [mul_pow,Real.sq_sqrt (hw i)]
  have hBB (i : ι) : (B i)^2=w i*(b i)^2 := by
    dsimp [B]
    rw [mul_pow,Real.sq_sqrt (hw i)]
  simp only [hAB,hAA,hBB] at h
  apply (sq_le_sq₀
    (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hw i) (ha i)) (hb i))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (weighted_sum_sq_nonneg w a hw),
    Real.sq_sqrt (weighted_sum_sq_nonneg w b hw)]
  exact h

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

/-- The true weighted mean and centred-field decomposition on a tiled
square, including all copies on shared edges. -/
theorem sum_tileMean_centered_pairing
    (F G : EdgeField (largeSquare N r hN hr)) :
    inner ℝ F G =
      (∑ q : Fin N × Fin N,tileMass N r hN hr*
        inner ℝ (datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q F))
          (datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q G)))+
      ∑ q : Fin N × Fin N,tileMass N r hN hr*
        inner ℝ (centeredEdge (smallSquare r hr) (restrictTileEdge N r hN hr q F))
          (centeredEdge (smallSquare r hr) (restrictTileEdge N r hN hr q G)) := by
  rw [← sum_tileInner N r hN hr F G]
  calc
    _ = ∑ q : Fin N × Fin N,tileMass N r hN hr*
        (inner ℝ (datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q F))
            (datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q G))+
          inner ℝ (centeredEdge (smallSquare r hr) (restrictTileEdge N r hN hr q F))
            (centeredEdge (smallSquare r hr) (restrictTileEdge N r hN hr q G))) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [cellInner_mean_centered]
    _ = _ := by simp only [mul_add,Finset.sum_add_distrib]

/-- Actual celpoin on a square of side N*r partitioned into squares of
side r. The sole coefficient premise is the original local quadratic
upper bound. The Neumann oscillation estimate and restriction of
adjoint harmonicity are supplied by the preceding geometric lemmas. -/
theorem actual_tiled_adjointHarmonic_poincare
    (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) {s C₀ : ℝ} (hs : 0<s) (hC₀ : 0≤C₀)
    (w : Vertex (largeSquare N r hN hr) → ℝ)
    (hw : gradient (largeSquare N r hN hr) w ∈
      adjointHarmonic ν (streamOperator (largeSquare N r hN hr) g)
        (pot (largeSquare N r hN hr)) (potZero (largeSquare N r hN hr)))
    (hA : ∀ (q : Fin N × Fin N) (P : Datum2),
      inner ℝ P (coarseOperator ν hν
        (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g))
        (datumConstant (smallSquare r hr)) (potZero (smallSquare r hr))
        (solZero (smallSquare r hr)) P) ≤
      C₀*(s*‖WithLp.fst P‖^2+s⁻¹*‖WithLp.snd P‖^2)) :
    let U := largeSquare N r hN hr
    let f := fun x => w x-vertexMean U w
    Real.sqrt (vertexInner U f f) ≤
      (Real.sqrt (2*C₀*ν/s)*(U.m:ℝ)+(r:ℝ))*‖gradient U w‖ := by
  dsimp only
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let f : Vertex U → ℝ := fun x => w x-vertexMean U w
  let a := Real.sqrt (2*C₀*ν/s)
  let v := Real.sqrt (vertexInner U f f)
  let A := gradient U w
  have hf : vertexMean U f=0 := by
    change cellMeanMap U (w-(fun _ => vertexMean U w))=0
    rw [map_sub]
    change vertexMean U w-vertexMean U (fun _ => vertexMean U w)=0
    rw [vertexMean_const,sub_self]
  obtain ⟨φ,⟨hφ,hsolve⟩,_⟩ := existsUnique_cellNeumann U rfl f hf
  let B := gradient U φ
  let mass : Fin N × Fin N → ℝ := fun _ => tileMass N r hN hr
  let Aq := fun q => restrictTileEdge N r hN hr q A
  let Bq := fun q => restrictTileEdge N r hN hr q B
  let mA := fun q => ‖datumMean Q (Aq q)‖
  let mB := fun q => ‖datumMean Q (Bq q)‖
  let cA := fun q => ‖centeredEdge Q (Aq q)‖
  let cB := fun q => ‖centeredEdge Q (Bq q)‖
  have hm0 (q : Fin N × Fin N) : (0 : ℝ) ≤ mass q := tileMass_nonneg N r hN hr
  have ha0 : 0≤a := Real.sqrt_nonneg _
  have hv0 : 0≤v := Real.sqrt_nonneg _
  have harg : 0≤2*C₀*ν/s := by positivity
  have hv : v^2=vertexInner U f f := Real.sq_sqrt (weighted_vertex_self_nonneg U f)
  have ha : a^2=2*C₀*ν/s := Real.sq_sqrt harg
  have hgrad : gradient U f=A := by
    funext e
    cases e <;> simp only [gradient_h,gradient_v,f,A] <;> ring
  have hB : ‖B‖≤(U.m:ℝ)*v := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hv0)).mp
    rw [mul_pow,hv]
    exact cellNeumann_gradient_sq_le U rfl f φ hφ hsolve
  have hmA (q : Fin N × Fin N) : (mA q)^2≤a^2*‖Aq q‖^2 := by
    have hq := restrictTile_adjointHarmonic N r hN hr ν g w hw q
    have h := adjointHarmonic_mean_bound Q
      (restrictTileFace N r hN hr q g) ν hν hs hC₀ (hA q)
      (gradient Q (restrictTileVertex N r hN hr q w)) hq
    rw [← restrictTile_gradient] at h
    change s*(mA q)^2+s⁻¹*‖datumMean Q
      (-adjointFlux ν (streamOperator Q (restrictTileFace N r hN hr q g)) (Aq q))‖^2 ≤
      2*C₀*ν*‖Aq q‖^2 at h
    have hnon : (0 : ℝ) ≤ s⁻¹ * ‖datumMean Q
      (-adjointFlux ν (streamOperator Q (restrictTileFace N r hN hr q g)) (Aq q))‖^2 :=
      mul_nonneg (inv_nonneg.mpr hs.le) (sq_nonneg _)
    rw [ha]
    apply le_of_mul_le_mul_left _ hs
    calc
      s*(mA q)^2 ≤ 2*C₀*ν*‖Aq q‖^2 := by linarith only [h,hnon]
      _ = s*((2*C₀*ν/s)*‖Aq q‖^2) := by field_simp [hs.ne']
  have hmeanA : (∑ q,mass q*(mA q)^2)≤a^2*‖A‖^2 := by
    calc
      _ ≤ ∑ q,mass q*(a^2*‖Aq q‖^2) :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hmA q) (hm0 q)
      _ = _ := by
        have he (q : Fin N × Fin N) : mass q*(a^2*‖Aq q‖^2)=a^2*(mass q*‖Aq q‖^2) := by ring
        simp_rw [he,← Finset.mul_sum]
        rw [show (∑ q,mass q*‖Aq q‖^2)=‖A‖^2 from sum_tileNormSq N r hN hr A]
  have hmeanB : (∑ q,mass q*(mB q)^2)≤‖B‖^2 := by
    calc
      _ ≤ ∑ q,mass q*‖Bq q‖^2 :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (cellMean_norm_sq_le Q (Bq q)) (hm0 q)
      _ = _ := sum_tileNormSq N r hN hr B
  have hcentA : (∑ q,mass q*(cA q)^2)≤‖A‖^2 := by
    calc
      _ ≤ ∑ q,mass q*‖Aq q‖^2 :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (centeredEdge_norm_sq_le Q (Aq q)) (hm0 q)
      _ = _ := sum_tileNormSq N r hN hr A
  have hcentB : (∑ q,mass q*(cB q)^2)≤(r:ℝ)^2*v^2 := by
    rw [hv]
    exact sum_tile_gradient_oscillation_le r hr N hN φ f hsolve
  have hsqrt {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (h : x≤y^2) :
      Real.sqrt x≤y := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hy).mp
    rwa [Real.sq_sqrt hx]
  have hma := hsqrt (weighted_sum_sq_nonneg mass mA hm0)
    (mul_nonneg ha0 (norm_nonneg A)) (by rw [mul_pow]; exact hmeanA)
  have hmb := hsqrt (weighted_sum_sq_nonneg mass mB hm0) (norm_nonneg B) hmeanB
  have hca := hsqrt (weighted_sum_sq_nonneg mass cA hm0) (norm_nonneg A) hcentA
  have hcb := hsqrt (weighted_sum_sq_nonneg mass cB hm0)
    (mul_nonneg (Nat.cast_nonneg r) hv0) (by rw [mul_pow]; exact hcentB)
  have hpairM : (∑ q,mass q*inner ℝ (datumMean Q (Aq q)) (datumMean Q (Bq q))) ≤
      a*‖A‖*((U.m:ℝ)*v) := by
    calc
      _ ≤ ∑ q,mass q*mA q*mB q := by
        apply Finset.sum_le_sum
        intro q _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) (hm0 q)
      _ ≤ Real.sqrt (∑ q,mass q*(mA q)^2)*Real.sqrt (∑ q,mass q*(mB q)^2) :=
        weighted_tile_sum_mul_le mass mA mB hm0 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      _ ≤ _ := mul_le_mul hma (hmb.trans hB) (Real.sqrt_nonneg _) (mul_nonneg ha0 (norm_nonneg _))
  have hpairC : (∑ q,mass q*inner ℝ (centeredEdge Q (Aq q)) (centeredEdge Q (Bq q))) ≤
      ‖A‖*((r:ℝ)*v) := by
    calc
      _ ≤ ∑ q,mass q*cA q*cB q := by
        apply Finset.sum_le_sum
        intro q _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) (hm0 q)
      _ ≤ Real.sqrt (∑ q,mass q*(cA q)^2)*Real.sqrt (∑ q,mass q*(cB q)^2) :=
        weighted_tile_sum_mul_le mass cA cB hm0 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      _ ≤ _ := mul_le_mul hca hcb (Real.sqrt_nonneg _) (norm_nonneg _)
  have hpair := cellNeumann_pairing U f φ
  rw [hsolve,hgrad] at hpair
  change vertexInner U f f=inner ℝ A B at hpair
  rw [sum_tileMean_centered_pairing N r hN hr] at hpair
  have hfinal : v^2≤v*((a*(U.m:ℝ)+(r:ℝ))*‖A‖) := by
    rw [hv,hpair]
    calc
      _ ≤ a*‖A‖*((U.m:ℝ)*v)+‖A‖*((r:ℝ)*v) := add_le_add hpairM hpairC
      _ = _ := by ring
  change v≤(a*(U.m:ℝ)+(r:ℝ))*‖A‖
  by_cases hz : v=0
  · rw [hz]
    positivity
  · apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hv0 (Ne.symm hz))
    nlinarith only [hfinal]

end
end SquareIce.FiniteCell.Grid
