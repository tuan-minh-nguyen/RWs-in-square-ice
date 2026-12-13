import SquareIce.Analysis.Contraction.SingleScaleLocalized

/-!
# Expected localized energy at one intermediate scale

Stationarity is used only for the expected energy of each translated
local minimizer. The difference energy is the exact dual gap. The
same scale is used in the localized estimate and the comparison of
the localized energy with the unweighted energy.
-/

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
open MeasureTheory
noncomputable section

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

/-- Symmetric energy of the dual gradient at the actual datum. -/
def dualCellEnergy (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) : ℝ :=
  ν*‖cellDualGradient U g ν hν P‖^2

theorem dualCellEnergy_nonneg (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) :
    0≤dualCellEnergy U g ν hν P := mul_nonneg hν.le (sq_nonneg _)

theorem tileCoarseGap_eq_dualEnergy_sub
    (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) :
    tileCoarseGap N r hN hr g ν hν P=
      (∑ q : Fin N × Fin N,tileMass N r hN hr*
        dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q g) ν hν P)-
      dualCellEnergy (largeSquare N r hN hr) g ν hν P := by
  unfold tileCoarseGap dualCellEnergy
  simp_rw [cellDualGradient_energy,mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,sum_tileMass N r hN hr,one_mul]
  ring

/-- The actual local energy comparison, before integrating. -/
theorem polynomial_cutoff_dualEnergy_compare
    (hL : 2≤N*r) (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    let W := cellDualGradient U g ν hν P
    let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
    let m := tileMass N r hN hr
    let E := fun q => dualCellEnergy Q (restrictTileFace N r hN hr q g) ν hν P
    (∑ q : Fin N × Fin N,m*tileCutoffValue N r q*E q)≤
      2*(ν*localizedEdgeEnergy U χ W)+8*tileCoarseGap N r hN hr g ν hν P+
      (32*(r:ℝ)/((N*r:ℕ):ℝ))*(∑ q : Fin N × Fin N,m*E q) := by
  dsimp only
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let W := cellDualGradient U g ν hν P
  let Wq := fun q => cellDualGradient Q (restrictTileFace N r hN hr q g) ν hν P
  let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
  let m := tileMass N r hN hr
  let E := fun q => dualCellEnergy Q (restrictTileFace N r hN hr q g) ν hν P
  have h := mul_le_mul_of_nonneg_left
    (polynomial_cutoff_localization_compare N r hN hr hL W Wq) hν.le
  change ν*(∑ q : Fin N × Fin N,m*tileCutoffValue N r q*‖Wq q‖^2)≤
    ν*(2*localizedEdgeEnergy U χ W+
      8*(∑ q : Fin N × Fin N,m*‖restrictTileEdge N r hN hr q W-Wq q‖^2)+
      (32*(r:ℝ)/((N*r:ℕ):ℝ))*(∑ q : Fin N × Fin N,m*‖Wq q‖^2)) at h
  have h1 : (∑ q : Fin N × Fin N,m*tileCutoffValue N r q*E q)=
      ν*(∑ q : Fin N × Fin N,m*tileCutoffValue N r q*‖Wq q‖^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    change m*tileCutoffValue N r q*(ν*‖Wq q‖^2)=_
    ring
  have h2 : (∑ q : Fin N × Fin N,m*E q)=
      ν*(∑ q : Fin N × Fin N,m*‖Wq q‖^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    change m*(ν*‖Wq q‖^2)=_
    ring
  have hgap := tile_coarse_quadratic_gap N r hN hr g ν hν P
  change tileCoarseGap N r hN hr g ν hν P=
    ν*(∑ q : Fin N × Fin N,m*‖restrictTileEdge N r hN hr q W-Wq q‖^2) at hgap
  change (∑ q : Fin N × Fin N,m*tileCutoffValue N r q*E q)≤_
  rw [h1,h2,hgap]
  linarith only [h]

/-- Localized energy dominates the final unweighted energy up to the
actual expected coarse gap. The required side ratio is at most 1/128.
The equal local expectations are the literal use of stationarity. -/
theorem integral_polynomial_cutoff_dualEnergy_compare
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hL : 2≤N*r) (hsmall : 32*(r:ℝ)/((N*r:ℕ):ℝ)≤1/4)
    (g : Ω → Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) (gm : ℝ)
    (hE : ∀ q : Fin N × Fin N, Integrable
      (fun ω => dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)) ν hν P) μ)
    (hstat : ∀ q : Fin N × Fin N,
      (∫ ω,dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)) ν hν P ∂μ)=gm)
    (hglobal : Integrable (fun ω => dualCellEnergy (largeSquare N r hN hr) (g ω) ν hν P) μ)
    (hloc : Integrable (fun ω => ν*localizedEdgeEnergy (largeSquare N r hN hr)
      (squareCutoff (N*r) (Nat.mul_pos hN hr))
      (cellDualGradient (largeSquare N r hN hr) (g ω) ν hν P)) μ) :
    let gn := ∫ ω,dualCellEnergy (largeSquare N r hN hr) (g ω) ν hν P ∂μ
    gn≤4*(∫ ω,ν*localizedEdgeEnergy (largeSquare N r hN hr)
      (squareCutoff (N*r) (Nat.mul_pos hN hr))
      (cellDualGradient (largeSquare N r hN hr) (g ω) ν hν P) ∂μ)+16*(gm-gn) := by
  dsimp only
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
  let m := tileMass N r hN hr
  let c := fun q => tileCutoffValue N r q
  let d := 32*(r:ℝ)/((N*r:ℕ):ℝ)
  let A := fun (q : Fin N × Fin N) ω =>
    dualCellEnergy Q (restrictTileFace N r hN hr q (g ω)) ν hν P
  let E := fun ω => dualCellEnergy U (g ω) ν hν P
  let B := fun ω => ν*localizedEdgeEnergy U χ (cellDualGradient U (g ω) ν hν P)
  let D := fun ω => tileCoarseGap N r hN hr (g ω) ν hν P
  let S := fun ω => ∑ q : Fin N × Fin N,m*A q ω
  let T := fun ω => ∑ q : Fin N × Fin N,m*c q*A q ω
  let gn := ∫ ω,E ω ∂μ
  have hAmean (q : Fin N × Fin N) : (∫ ω,A q ω ∂μ)=gm := hstat q
  have hD (ω : Ω) : D ω=S ω-E ω :=
    tileCoarseGap_eq_dualEnergy_sub N r hN hr (g ω) ν hν P
  have hSInt : Integrable S μ :=
    integrable_finsetSum _ (fun q _ => (hE q).const_mul m)
  have hTInt : Integrable T μ :=
    integrable_finsetSum _ (fun q _ => (hE q).const_mul (m*c q))
  have hDInt : Integrable D μ := by
    have he : D=fun ω => S ω-E ω := funext hD
    rw [he]
    exact hSInt.sub hglobal
  have hSmean : (∫ ω,S ω ∂μ)=gm := by
    dsimp only [S]
    rw [integral_finsetSum Finset.univ]
    · simp_rw [integral_const_mul,hAmean]
      rw [← Finset.sum_mul,sum_tileMass N r hN hr,one_mul]
    · intro q _
      exact (hE q).const_mul m
  have hTmean : (∫ ω,T ω ∂μ)=gm*(∑ q : Fin N × Fin N,m*c q) := by
    dsimp only [T]
    rw [integral_finsetSum Finset.univ]
    · simp_rw [integral_const_mul,hAmean]
      rw [← Finset.sum_mul]
      ring
    · intro q _
      exact (hE q).const_mul (m*c q)
  have hDmean : (∫ ω,D ω ∂μ)=gm-gn := by
    have he : D=fun ω => S ω-E ω := funext hD
    rw [he,integral_sub hSInt hglobal,hSmean]
  have hgn : 0≤gn := integral_nonneg (fun ω => dualCellEnergy_nonneg U (g ω) ν hν P)
  have hgap : 0≤gm-gn := by
    rw [← hDmean]
    exact integral_nonneg (fun ω => tileCoarseGap_nonneg N r hN hr (g ω) ν hν P)
  have hgm : 0≤gm := by linarith
  have hc := abs_sum_tileCutoffValue_sub_one_le N r hN hr hL
  change |(∑ q : Fin N × Fin N,m*c q)-1|≤d at hc
  have hcut : 1-d≤∑ q : Fin N × Fin N,m*c q := by
    have h := (abs_le.mp hc).1
    linarith only [h]
  have hpoint (ω : Ω) : T ω≤2*B ω+8*D ω+d*S ω :=
    polynomial_cutoff_dualEnergy_compare N r hN hr hL (g ω) ν hν P
  have hB2 : Integrable (fun ω => 2*B ω) μ := hloc.const_mul 2
  have hD8 : Integrable (fun ω => 8*D ω) μ := hDInt.const_mul 8
  have hSd : Integrable (fun ω => d*S ω) μ := hSInt.const_mul d
  have hright : Integrable (fun ω => 2*B ω+8*D ω+d*S ω) μ :=
    (hB2.add hD8).add hSd
  have hi := integral_mono hTInt hright hpoint
  have hadd2 : (∫ ω,2*B ω+8*D ω+d*S ω ∂μ)=
      (∫ ω,2*B ω+8*D ω ∂μ)+(∫ ω,d*S ω ∂μ) :=
    integral_add (hB2.add hD8) hSd
  have hadd1 : (∫ ω,2*B ω+8*D ω ∂μ)=
      (∫ ω,2*B ω ∂μ)+(∫ ω,8*D ω ∂μ) := integral_add hB2 hD8
  have hmul2 : (∫ ω,2*B ω ∂μ)=2*(∫ ω,B ω ∂μ) := by
    rw [integral_const_mul]
  have hmul8 : (∫ ω,8*D ω ∂μ)=8*(∫ ω,D ω ∂μ) := by
    rw [integral_const_mul]
  have hmuld : (∫ ω,d*S ω ∂μ)=d*(∫ ω,S ω ∂μ) := by
    rw [integral_const_mul]
  rw [hadd2,hadd1,hmul2,hmul8,hmuld,hTmean,hDmean,hSmean] at hi
  have hlow := mul_le_mul_of_nonneg_left hcut hgm
  have hd : d≤1/4 := hsmall
  have hh := mul_le_mul_of_nonneg_right hd hgm
  change gn≤4*(∫ ω,B ω ∂μ)+16*(gm-gn)
  linarith only [hi,hlow,hh,hgap]

end
end SquareIce.FiniteCell.Grid
