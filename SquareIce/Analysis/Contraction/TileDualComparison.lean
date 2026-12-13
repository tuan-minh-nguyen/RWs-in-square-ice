import SquareIce.Analysis.Contraction.RectRestriction
import SquareIce.Analysis.FiniteCell.CellResponse

/-!
# Exact difference-energy comparison across a tiled square

The dual objective is additive under restriction: the linear flux
term is an adjoint-form pairing with a constant edge field, and the
quadratic term is the actual weighted edge energy. Restriction of
adjoint harmonicity then permits the local dual pairing identities
to be applied to the restricted large-cell optimizer.

This gives the difference-gradient comparison in celdec directly,
without having to construct a glued primal flux.
-/

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

def cellDualGradient (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) : EdgeField U :=
  residual ν (streamOperator U g) (primalMinimizer ν hν
    (streamOperator U g) (datumConstant U) (potZero U) (solZero U) P)-
  WithLp.fst (primalMinimizer ν hν
    (streamOperator U g) (datumConstant U) (potZero U) (solZero U) P)

theorem cellDualGradient_harmonic (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) :
    cellDualGradient U g ν hν P ∈
      adjointHarmonic ν (streamOperator U g) (pot U) (potZero U) :=
  dualGradient_mem_adjointHarmonic ν hν (streamOperator U g)
    (stream_skewAdjoint U g) (datumConstant U) (pot U) (potZero U)
    (potZero_le_pot U) (datum_constant_pot U) (datum_constant_sol U) P

theorem cellDualGradient_pairing (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) (w : EdgeField U)
    (hw : w ∈ adjointHarmonic ν (streamOperator U g) (pot U) (potZero U)) :
    ν*inner ℝ w (cellDualGradient U g ν hν P) =
      inner ℝ (WithLp.snd P) (datumMean U w)-
      inner ℝ (WithLp.fst P) (datumMean U (adjointFlux ν (streamOperator U g) w)) :=
  dual_pairing_identity ν hν (streamOperator U g) (datumConstant U)
    (datumMean U) (pot U) (potZero U) (potZero_le_pot U) (datum_constant_inner U) P w hw

theorem cellDualGradient_energy (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) :
    ν*‖cellDualGradient U g ν hν P‖^2 =
      inner ℝ P (coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U) P)-
        2*inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  have h := celj_peak_value ν hν (streamOperator U g) (stream_skewAdjoint U g)
    (datumConstant U) (datumMean U) (pot U) (potZero U)
    (potZero_le_pot U) (datum_constant_inner U) (datum_mean_constant U)
    (datum_constant_pot U) (datum_constant_sol U) P
  change (ν/2)*‖cellDualGradient U g ν hν P‖^2 = _ at h
  unfold solZero
  linear_combination 2*h

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

theorem sum_tileMass :
    (∑ _q : Fin N × Fin N,tileMass N r hN hr)=1 := by
  unfold tileMass
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,area,smallSquare,largeSquare,partitionSquare]
  have hN' : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  have hr' : (r:ℝ)≠0 := Nat.cast_ne_zero.mpr hr.ne'
  field_simp [hN',hr']

theorem restrictTile_datumConstant (q : Fin N × Fin N)
    (d : EuclideanSpace ℝ (Fin 2)) :
    restrictTileEdge N r hN hr q (datumConstant (largeSquare N r hN hr) d) =
      datumConstant (smallSquare r hr) d := by
  funext e
  cases e <;> rfl

theorem sum_tileMeanPairing (d : EuclideanSpace ℝ (Fin 2))
    (F : EdgeField (largeSquare N r hN hr)) :
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      inner ℝ d (datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q F))) =
      inner ℝ d (datumMean (largeSquare N r hN hr) F) := by
  calc
    _ = ∑ q : Fin N × Fin N,tileMass N r hN hr*
        inner ℝ (restrictTileEdge N r hN hr q
          (datumConstant (largeSquare N r hN hr) d))
          (restrictTileEdge N r hN hr q F) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [restrictTile_datumConstant,datum_constant_inner]
    _ = inner ℝ (datumConstant (largeSquare N r hN hr) d) F :=
      sum_tileInner N r hN hr _ F
    _ = _ := datum_constant_inner _ d F

theorem sum_tileAdjointMeanPairing (ν : ℝ)
    (g : Face (largeSquare N r hN hr) → ℝ) (d : EuclideanSpace ℝ (Fin 2))
    (F : EdgeField (largeSquare N r hN hr)) :
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      inner ℝ d (datumMean (smallSquare r hr)
        (adjointFlux ν (streamOperator (smallSquare r hr)
          (restrictTileFace N r hN hr q g)) (restrictTileEdge N r hN hr q F)))) =
      inner ℝ d (datumMean (largeSquare N r hN hr)
        (adjointFlux ν (streamOperator (largeSquare N r hN hr) g) F)) := by
  calc
    _ = ∑ q : Fin N × Fin N,tileMass N r hN hr*
        inner ℝ (restrictTileEdge N r hN hr q
          (datumConstant (largeSquare N r hN hr) d))
          (adjointFlux ν (streamOperator (smallSquare r hr)
            (restrictTileFace N r hN hr q g)) (restrictTileEdge N r hN hr q F)) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [restrictTile_datumConstant,datum_constant_inner]
    _ = inner ℝ (datumConstant (largeSquare N r hN hr) d)
        (adjointFlux ν (streamOperator (largeSquare N r hN hr) g) F) :=
      sum_tileAdjointPairing N r hN hr ν g _ F
    _ = _ := datum_constant_inner _ d _

theorem restrictTile_dualGradient_harmonic
    (g : Face (largeSquare N r hN hr) → ℝ) (ν : ℝ) (hν : 0<ν)
    (P : Datum2) (q : Fin N × Fin N) :
    restrictTileEdge N r hN hr q (cellDualGradient (largeSquare N r hN hr) g ν hν P) ∈
      adjointHarmonic ν (streamOperator (smallSquare r hr)
        (restrictTileFace N r hN hr q g)) (pot (smallSquare r hr)) (potZero (smallSquare r hr)) := by
  have hh := cellDualGradient_harmonic (largeSquare N r hN hr) g ν hν P
  obtain ⟨w,hw⟩ := hh.1
  rw [← hw,restrictTile_gradient]
  apply restrictTile_adjointHarmonic N r hN hr ν g w
  rwa [hw]

/-- The linear Euler pairing of the restricted global dual optimizer
with the local dual optimizer equals the global squared norm. -/
theorem sum_tileDualGradient_cross
    (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    let W := cellDualGradient U g ν hν P
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      inner ℝ (restrictTileEdge N r hN hr q W)
        (cellDualGradient Q (restrictTileFace N r hN hr q g) ν hν P)) =
      ‖W‖^2 := by
  dsimp only
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let W := cellDualGradient U g ν hν P
  let Wq := fun q => cellDualGradient Q (restrictTileFace N r hN hr q g) ν hν P
  let A := fun q => restrictTileEdge N r hN hr q W
  let a := fun q => inner ℝ (WithLp.snd P) (datumMean Q (A q))
  let b := fun q => inner ℝ (WithLp.fst P) (datumMean Q
    (adjointFlux ν (streamOperator Q (restrictTileFace N r hN hr q g)) (A q)))
  have hloc (q : Fin N × Fin N) :
      ν*inner ℝ (A q) (Wq q)=a q-b q :=
    cellDualGradient_pairing Q (restrictTileFace N r hN hr q g) ν hν P (A q)
      (restrictTile_dualGradient_harmonic N r hN hr g ν hν P q)
  have hg := cellDualGradient_pairing U g ν hν P W
    (cellDualGradient_harmonic U g ν hν P)
  rw [real_inner_self_eq_norm_sq] at hg
  apply mul_left_cancel₀ hν.ne'
  change ν*(∑ q,tileMass N r hN hr*inner ℝ (A q) (Wq q))=ν*‖W‖^2
  calc
    _ = ∑ q,tileMass N r hN hr*(ν*inner ℝ (A q) (Wq q)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = (∑ q,tileMass N r hN hr*a q)-(∑ q,tileMass N r hN hr*b q) := by
      simp_rw [hloc,mul_sub,Finset.sum_sub_distrib]
    _ = _ := by
      dsimp only [a,b,A,Q,U]
      rw [sum_tileMeanPairing N r hN hr, sum_tileAdjointMeanPairing N r hN hr]
      exact hg.symm

/-- Exact difference-gradient gap. In particular the manuscript's
upper bound with factor two is valid without a separate primal
gluing construction. -/
theorem sum_tileDualGradient_gap
    (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    let W := cellDualGradient U g ν hν P
    let Wq := fun q => cellDualGradient Q (restrictTileFace N r hN hr q g) ν hν P
    ν*(∑ q : Fin N × Fin N,tileMass N r hN hr*
      ‖restrictTileEdge N r hN hr q W-Wq q‖^2) =
      (∑ q : Fin N × Fin N,tileMass N r hN hr*(ν*‖Wq q‖^2))-
      ν*‖W‖^2 := by
  dsimp only
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let W := cellDualGradient U g ν hν P
  let Wq := fun q => cellDualGradient Q (restrictTileFace N r hN hr q g) ν hν P
  let A := fun q => restrictTileEdge N r hN hr q W
  have he (q : Fin N × Fin N) :
      ‖A q-Wq q‖^2=‖A q‖^2+‖Wq q‖^2-2*inner ℝ (A q) (Wq q) := by
    rw [norm_sub_sq_real]
    ring
  change ν*(∑ q,tileMass N r hN hr*‖A q-Wq q‖^2)=_
  simp_rw [he,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have h1 := sum_tileNormSq N r hN hr W
  have h2 := sum_tileDualGradient_cross N r hN hr g ν hν P
  change (∑ q,tileMass N r hN hr*inner ℝ (A q) (Wq q))=‖W‖^2 at h2
  have h3 (q : Fin N × Fin N) : tileMass N r hN hr*(2*inner ℝ (A q) (Wq q)) =
      2*(tileMass N r hN hr*inner ℝ (A q) (Wq q)) := by ring
  simp_rw [h3,← Finset.mul_sum]
  have h1' : tileMass N r hN hr*(∑ q,‖A q‖^2)=‖W‖^2 := by
    rw [Finset.mul_sum]
    exact h1
  have h2' : tileMass N r hN hr*(∑ q,inner ℝ (A q) (Wq q))=‖W‖^2 := by
    rw [Finset.mul_sum]
    exact h2
  rw [h1',h2']
  dsimp only [Wq]
  ring

/-- Actual subadditivity and the precise coarse quadratic difference
from the same dual gradients. This is a quadratic-form statement for
every datum, hence includes the local-to-global Loewner bound. -/
theorem tile_coarse_quadratic_gap
    (g : Face (largeSquare N r hN hr) → ℝ) (ν : ℝ) (hν : 0<ν)
    (P : Datum2) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    let W := cellDualGradient U g ν hν P
    let Wq := fun q => cellDualGradient Q (restrictTileFace N r hN hr q g) ν hν P
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      inner ℝ P (coarseOperator ν hν (streamOperator Q
        (restrictTileFace N r hN hr q g)) (datumConstant Q) (potZero Q) (solZero Q) P))-
      inner ℝ P (coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U) P) =
      ν*(∑ q : Fin N × Fin N,tileMass N r hN hr*
        ‖restrictTileEdge N r hN hr q W-Wq q‖^2) := by
  dsimp only
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let W := cellDualGradient U g ν hν P
  let Wq := fun q => cellDualGradient Q (restrictTileFace N r hN hr q g) ν hν P
  let c := 2*inner ℝ (WithLp.fst P) (WithLp.snd P)
  have he := cellDualGradient_energy U g ν hν P
  have heq (q : Fin N × Fin N) :
      inner ℝ P (coarseOperator ν hν (streamOperator Q
        (restrictTileFace N r hN hr q g)) (datumConstant Q) (potZero Q) (solZero Q) P) =
        ν*‖Wq q‖^2+c := by
    have h := cellDualGradient_energy Q (restrictTileFace N r hN hr q g) ν hν P
    change ν*‖Wq q‖^2=_-c at h
    linarith only [h]
  have hlarge : inner ℝ P (coarseOperator ν hν (streamOperator U g)
      (datumConstant U) (potZero U) (solZero U) P)=ν*‖W‖^2+c := by
    change ν*‖W‖^2=_-c at he
    linarith only [he]
  change (∑ q,tileMass N r hN hr*inner ℝ P
    (coarseOperator ν hν (streamOperator Q (restrictTileFace N r hN hr q g))
      (datumConstant Q) (potZero Q) (solZero Q) P))-
      inner ℝ P (coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U) P)=_
  simp_rw [heq,mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,sum_tileMass N r hN hr,one_mul,hlarge]
  calc
    _ = (∑ q,tileMass N r hN hr*(ν*‖Wq q‖^2))-ν*‖W‖^2 := by ring
    _ = _ := (sum_tileDualGradient_gap N r hN hr g ν hν P).symm

theorem tile_coarse_quadratic_le
    (g : Face (largeSquare N r hN hr) → ℝ) (ν : ℝ) (hν : 0<ν) (P : Datum2) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    inner ℝ P (coarseOperator ν hν (streamOperator U g)
      (datumConstant U) (potZero U) (solZero U) P) ≤
      ∑ q : Fin N × Fin N,tileMass N r hN hr*
        inner ℝ P (coarseOperator ν hν (streamOperator Q
          (restrictTileFace N r hN hr q g)) (datumConstant Q) (potZero Q) (solZero Q) P) := by
  have h := tile_coarse_quadratic_gap N r hN hr g ν hν P
  dsimp only at h ⊢
  apply sub_nonneg.mp
  rw [h]
  exact mul_nonneg hν.le (Finset.sum_nonneg fun q _ =>
    mul_nonneg (tileMass_nonneg N r hN hr) (sq_nonneg _))

end
end SquareIce.FiniteCell.Grid
