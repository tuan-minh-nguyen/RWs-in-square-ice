import SquareIce.Analysis.O3NestedNormalizedContraction
import SquareIce.InfiniteVolume.StationaryCellTrial

/-!
# Fixed-cutoff contraction for finite-range height data

We use the maximum of the height on the outer square in the error term.
Finite range gives the integrability of each statistic of the height data.
-/

open MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace

namespace SquareIce.FiniteCell.Grid

open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.InfiniteVolume.StationaryCellTrial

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

private theorem exists_centered_dualPotential (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∃ z : Vertex U → ℝ, vertexMean U z = 0 ∧
      gradient U z = cellDualGradient U g ν hν P := by
  obtain ⟨v, hv⟩ := (cellDualGradient_harmonic U g ν hν P).1
  let w : Vertex U → ℝ := fun x => v x - vertexMean U v
  have hw : vertexMean U w = 0 := by
    change cellMeanMap U (v - fun _ => vertexMean U v) = 0
    rw [map_sub]
    change vertexMean U v - vertexMean U (fun _ => vertexMean U v) = 0
    rw [vertexMean_const, sub_self]
  refine ⟨w, hw, ?_⟩
  rw [← hv]
  funext e
  cases e <;> simp only [gradient_h, gradient_v, w] <;> ring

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
  have hgap := integral_tileCoarseGap_eq_of_stationary N r hN hr μ g.toFun ν hν P gm
    (fun q => g.integrable_comp (fun v => dualCellEnergy (smallSquare r hr)
      (restrictTileFace N r hN hr q v) ν hν P)) hstat
    (g.integrable_comp (fun v => dualCellEnergy (largeSquare N r hN hr) v ν hν P))
  have hnonneg : 0 ≤ ∫ ω, tileCoarseGap N r hN hr (g.toFun ω) ν hν P ∂μ :=
    integral_nonneg (fun ω => tileCoarseGap_nonneg N r hN hr (g.toFun ω) ν hν P)
  exact sub_nonneg.mp (hgap ▸ hnonneg)

variable (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)

local notation "Outer" => largeSquare N (M*k) hN (Nat.mul_pos hM hk)
local notation "Middle" => smallSquare (M*k) (Nat.mul_pos hM hk)
local notation "Fine" => smallSquare k hk
local notation "restrictMiddle" => restrictTileFace N (M*k) hN (Nat.mul_pos hM hk)
local notation "tileWeight" => tileMass N (M*k) hN (Nat.mul_pos hM hk)

/-- For a finite-range random height, the fixed-cutoff contraction follows
from the fine-scale pointwise bound and the middle-scale second moment.
The local expectations agree by stationarity in the manuscript. -/
theorem integral_finiteRange_fixedCutoff_contraction
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hL : 2 ≤ N*(M*k)) (hsmall : 32*((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ) ≤ 1/4)
    (ν : ℝ) (hν : 0 < ν) {s C₀ ε : ℝ} (hs : ν ≤ s) (hC₀ : 0 ≤ C₀)
    {t : ℝ} (ht : t ≠ 0) (hts : t^2 = s⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (gm : ℝ)
    (g : FiniteRangeMap Ω (Face Outer → ℝ)) (G : Set Ω) (hG : MeasurableSet G)
    (hAfine : ∀ ω ∈ G, ∀ (q : Fin N × Fin N) (j : Fin M × Fin M) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator Fine (restrictTileFace M k hM hk j (restrictMiddle q (g.toFun ω))))
        (datumConstant Fine) (potZero Fine) (solZero Fine) X) ≤
      C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2))
    (hscale : (k : ℝ) ≤ Real.sqrt (2*C₀*ν/s)*((M*k : ℕ) : ℝ))
    (hstat : ∀ q : Fin N × Fin N,
      (∫ ω, dualCellEnergy Middle (restrictMiddle q (g.toFun ω)) ν hν
        (datumDiagonalScale t (pair p p)) ∂μ) = gm)
    (herror : ∀ q : Fin N × Fin N,
      (∫ ω, ‖normalizedCellCoarse Middle (restrictMiddle q (g.toFun ω)) ν hν t -
        ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂μ) ≤ ε ^ 2)
    (hd : 4*(200*Real.sqrt (8*C₀)+64)*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ)) < 1/2) :
    let gn := ∫ ω, dualCellEnergy Outer (g.toFun ω) ν hν (datumDiagonalScale t (pair p p)) ∂μ
    let a := 1600*Real.sqrt (8*C₀)
    let d := 4*(200*Real.sqrt (8*C₀)+64)*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ))
    let Mn := Real.sqrt (∫ ω, ‖normalizedCellCoarse Outer (g.toFun ω) ν hν t‖ ^ 2 ∂μ)
    let Hn := Real.sqrt (∫ ω, (cellHeightMaximum Outer (g.toFun ω)) ^ 2 ∂μ)
    let R := 16*(200*Real.sqrt (8*C₀)+64)*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ))*
      ν⁻¹*Hn*Mn*‖p‖^2 + 32*Mn*‖p‖^2*Real.sqrt (μ.real Gᶜ)
    let K := 16+a^2*C₀/2
    gn ≤ (K/(K+1/2-d))*gm + (a^2/2*(ε^2*‖p‖^2)+R)/(K+1/2-d) := by
  let P := datumDiagonalScale t (pair p p)
  let H := fun ω => cellHeightMaximum Outer (g.toFun ω)
  choose z hmean hz using fun ω => exists_centered_dualPotential Outer (g.toFun ω) ν hν P
  have hlocal (q : Fin N × Fin N) : Integrable
      (fun ω => dualCellEnergy Middle (restrictMiddle q (g.toFun ω)) ν hν P) μ :=
    g.integrable_comp (fun v => dualCellEnergy Middle (restrictMiddle q v) ν hν P)
  have hglobal : Integrable (fun ω => dualCellEnergy Outer (g.toFun ω) ν hν P) μ :=
    g.integrable_comp (fun v => dualCellEnergy Outer v ν hν P)
  have hE : MemLp (fun ω => dualCellEnergy Outer (g.toFun ω) ν hν P) 2 μ :=
    g.memLp_comp 2 (fun v => dualCellEnergy Outer v ν hν P)
  have hM₂ : MemLp (fun ω => ‖normalizedCellCoarse Outer (g.toFun ω) ν hν t‖) 2 μ :=
    g.memLp_comp 2 (fun v => ‖normalizedCellCoarse Outer v ν hν t‖)
  have hH : MemLp H 2 μ := g.memLp_comp 2 (cellHeightMaximum Outer)
  have hflux : Integrable (G.indicator (fun ω =>
      tileActualFluxEnergy N (M*k) hN (Nat.mul_pos hM hk) (g.toFun ω) ν hν t p)) μ :=
    (g.integrable_comp (fun v =>
      tileActualFluxEnergy N (M*k) hN (Nat.mul_pos hM hk) v ν hν t p)).indicator hG
  have hlocalized : Integrable (fun ω => ν * localizedEdgeEnergy Outer
      (squareCutoff (N*(M*k)) (Nat.mul_pos hN (Nat.mul_pos hM hk)))
      (cellDualGradient Outer (g.toFun ω) ν hν P)) μ :=
    g.integrable_comp (fun v => ν * localizedEdgeEnergy Outer
      (squareCutoff (N*(M*k)) (Nat.mul_pos hN (Nat.mul_pos hM hk)))
      (cellDualGradient Outer v ν hν P))
  let err := fun q v => ‖normalizedCellCoarse Middle (restrictMiddle q v) ν hν t -
    ContinuousLinearMap.id ℝ Datum2‖ ^ 2
  have herrInt : Integrable (fun ω => ∑ q, tileWeight * err q (g.toFun ω)) μ :=
    g.integrable_comp (fun v => ∑ q, tileWeight * err q v)
  have herr : (∫ ω, ∑ q, tileWeight * err q (g.toFun ω) ∂μ) ≤ ε ^ 2 := by
    rw [integral_finset_sum _ (fun q _ => (g.integrable_comp (err q)).const_mul _)]
    simp only [integral_const_mul]
    calc
      _ ≤ ∑ _q : Fin N × Fin N, tileWeight * ε ^ 2 := Finset.sum_le_sum fun q _ =>
        mul_le_mul_of_nonneg_left (herror q) (tileMass_nonneg N (M*k) hN (Nat.mul_pos hM hk))
      _ = _ := by rw [← Finset.sum_mul, sum_tileMass, one_mul]
  exact integral_nested_dualEnergy_contraction_of_fine_bounds N M k hN hM hk μ
    hL hsmall ν hν hs hC₀ ht hts p gm g.toFun H z G hG
    (fun ω => abs_le_cellHeightMaximum Outer (g.toFun ω))
    (fun ω => cellHeightMaximum_nonneg Outer (g.toFun ω)) hz (fun ω _ => hmean ω)
    hAfine hscale hlocal hstat hglobal hE hM₂ hH hflux hlocalized herrInt herr hd

end
end SquareIce.FiniteCell.Grid
