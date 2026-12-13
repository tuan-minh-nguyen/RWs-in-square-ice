import SquareIce.Analysis.Contraction.CutoffEnergyComparison

/-!
# Single-scale localized inequality with the explicit cutoff

The two Poincare estimates are the literal global and local
consequences of actual_tiled_adjointHarmonic_poincare. Their common
constant is retained here so this theorem is independent of the
choice of the smaller cell side at which the coarse bound holds.
-/

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

theorem polynomial_cutoff_oscillation
    (hL : 2≤N*r) (ν : ℝ) (hν : 0<ν) {s C : ℝ}
    (hs : ν ≤ s) (hC : 0≤C)
    (z : Vertex (largeSquare N r hN hr) → ℝ)
    (hglobal : vertexInner (largeSquare N r hN hr) z z≤
      C^2*((N*r:ℕ):ℝ)^2*(ν/s)*‖gradient (largeSquare N r hN hr) z‖^2)
    (hlocal : (∑ q : Fin N × Fin N,tileMass N r hN hr*
      vertexInner (smallSquare r hr)
        (fun x => restrictTileVertex N r hN hr q z x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q z))
        (fun x => restrictTileVertex N r hN hr q z x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q z)))≤
      C^2*(r:ℝ)^2*(ν/s)*‖gradient (largeSquare N r hN hr) z‖^2) :
    let U := largeSquare N r hN hr
    let F := gradient U z
    let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
    let V := cellAverageMul U z (gradient U χ)
    s*‖V‖^2≤(200*C)^2*ν*‖F‖^2 ∧
    s*(∑ q : Fin N × Fin N,tileMass N r hN hr*
      ‖centeredEdge (smallSquare r hr) (restrictTileEdge N r hN hr q V)‖^2)≤
      (200*C)^2*((r:ℝ)/((N*r:ℕ):ℝ))^2*ν*‖F‖^2 := by
  dsimp only
  let U := largeSquare N r hN hr
  let F := gradient U z
  let L := ((N*r:ℕ):ℝ)
  let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
  let A := gradient U χ
  let V := cellAverageMul U z A
  have hL0 : 0<L := Nat.cast_pos.mpr (Nat.mul_pos hN hr)
  have hs0 : 0<s := hν.trans_le hs
  have hA : ∀ e, |A e|≤16/L :=
    abs_squareCutoff_gradient_le (N*r) (Nat.mul_pos hN hr) hL
  have hD : ∀ q e, |restrictTileEdge N r hN hr q A e-
      datumConstant (smallSquare r hr) (tileCutoffDatum N r q) e|≤96*(r:ℝ)/L^2 :=
    abs_restrictTile_cutoffGradient_sub_le N r hN hr hL
  have hV := cellAverageMul_norm_sq_le_vertex U z A (by positivity : 0≤16/L) hA
  change ‖V‖^2≤_ at hV
  change vertexInner U z z≤C^2*L^2*(ν/s)*‖F‖^2 at hglobal
  constructor
  · change s*‖V‖^2≤_
    calc
      _ ≤ s*(2*(16/L)^2*vertexInner U z z) := mul_le_mul_of_nonneg_left hV hs0.le
      _ ≤ s*(2*(16/L)^2*(C^2*L^2*(ν/s)*‖F‖^2)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hglobal (by positivity)) hs0.le
      _ = 512*C^2*ν*‖F‖^2 := by
        field_simp [hL0.ne',hs0.ne']
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (by norm_num : (512:ℝ)≤40000)
          (show 0≤C^2*ν*‖F‖^2 from
            mul_nonneg (mul_nonneg (pow_nonneg hC 2) hν.le) (sq_nonneg _))
        nlinarith only [h]
  · have ho := sum_tileCutoff_oscillation_le N r hN hr z A
      (tileCutoffDatum N r) (by positivity : 0≤16/L)
      (by positivity : 0≤96*(r:ℝ)/L^2) hA hD hlocal
    calc
      _ ≤ s*(4*(16/L)^2*(C^2*(r:ℝ)^2*(ν/s)*‖F‖^2)+
          4*(96*(r:ℝ)/L^2)^2*vertexInner U z z) :=
        mul_le_mul_of_nonneg_left ho hs0.le
      _ ≤ s*(4*(16/L)^2*(C^2*(r:ℝ)^2*(ν/s)*‖F‖^2)+
          4*(96*(r:ℝ)/L^2)^2*(C^2*L^2*(ν/s)*‖F‖^2)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hglobal (by positivity))) hs0.le
      _ = 37888*C^2*((r:ℝ)/L)^2*ν*‖F‖^2 := by
        field_simp [hL0.ne',hs0.ne']
        ring
      _ ≤ _ := by
        change _≤(200*C)^2*((r:ℝ)/L)^2*ν*‖F‖^2
        have h := mul_le_mul_of_nonneg_right (by norm_num : (37888:ℝ)≤40000)
          (by positivity : 0≤C^2*((r:ℝ)/L)^2*ν*‖F‖^2)
        nlinarith only [h]

/-- The deterministic localization bound in celdec needs the flux
second moment at only one intermediate scale. -/
theorem polynomial_cutoff_localized_adjoint_le
    (hL : 2≤N*r) (ν : ℝ) (hν : 0<ν) {s C H : ℝ}
    (hs : ν ≤ s) (hC : 0≤C) (hH : 0≤H)
    (g : Face (largeSquare N r hN hr) → ℝ)
    (hg : ∀ x, |g x|≤H)
    (z : Vertex (largeSquare N r hN hr) → ℝ)
    (hw : gradient (largeSquare N r hN hr) z ∈
      adjointHarmonic ν (streamOperator (largeSquare N r hN hr) g)
        (pot (largeSquare N r hN hr)) (potZero (largeSquare N r hN hr)))
    (hglobal : vertexInner (largeSquare N r hN hr) z z≤
      C^2*((N*r:ℕ):ℝ)^2*(ν/s)*‖gradient (largeSquare N r hN hr) z‖^2)
    (hlocal : (∑ q : Fin N × Fin N,tileMass N r hN hr*
      vertexInner (smallSquare r hr)
        (fun x => restrictTileVertex N r hN hr q z x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q z))
        (fun x => restrictTileVertex N r hN hr q z x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q z)))≤
      C^2*(r:ℝ)^2*(ν/s)*‖gradient (largeSquare N r hN hr) z‖^2) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    let F := gradient U z
    let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
    let J := fun q => adjointFlux ν (streamOperator Q (restrictTileFace N r hN hr q g))
      (restrictTileEdge N r hN hr q F)
    ν*localizedEdgeEnergy U χ F≤
      200*C*Real.sqrt (ν*‖F‖^2)*Real.sqrt
        (s⁻¹*(∑ q : Fin N × Fin N,tileMass N r hN hr*‖datumMean Q (J q)‖^2))+
      (200*C+64)*((r:ℝ)/((N*r:ℕ):ℝ))*(1+2*H/ν)*ν*‖F‖^2 := by
  dsimp only
  let U := largeSquare N r hN hr
  let F := gradient U z
  let L := ((N*r:ℕ):ℝ)
  let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
  let V := cellAverageMul U z (gradient U χ)
  let δ := (r:ℝ)/L
  have hL0 : 0<L := Nat.cast_pos.mpr (Nat.mul_pos hN hr)
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have h := polynomial_cutoff_oscillation N r hN hr hL ν hν hs hC z hglobal hlocal
  dsimp only at h
  have hpair := abs_adjointPairing_singleScale_normalized_le N r hN hr ν hν
    hs hH (by positivity : 0≤200*C) hδ g hg V F h.1 h.2
  dsimp only at hpair
  have hloc := adjointHarmonic_localized_energy U g ν z χ
    (squareCutoff_boundary (N*r) (Nat.mul_pos hN hr)) hw hH
    (by positivity : 0≤16/L) hg
    (abs_squareCutoff_gradient_le (N*r) (Nat.mul_pos hN hr) hL)
  dsimp only at hloc
  rw [inner_neg_right,abs_neg] at hloc
  have hskew : 4*H*(16/L)*‖F‖^2≤64*δ*(1+2*H/ν)*ν*‖F‖^2 := by
    have hr1 : (1:ℝ)≤(r:ℝ) := by exact_mod_cast hr
    have h1 : H≤(r:ℝ)*(ν+2*H) := by
      have hh := mul_le_mul_of_nonneg_right hr1 (by positivity : 0≤ν+2*H)
      nlinarith only [hh,hν.le,hH]
    calc
      _ = (64/L*‖F‖^2)*H := by ring
      _ ≤ (64/L*‖F‖^2)*((r:ℝ)*(ν+2*H)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by dsimp [δ]; field_simp [hν.ne']
  change ν*inner ℝ (cellAverageMul U χ F) F≤_
  dsimp only [δ,L] at hpair hskew
  linarith only [hloc,hpair,hskew]

end
end SquareIce.FiniteCell.Grid
