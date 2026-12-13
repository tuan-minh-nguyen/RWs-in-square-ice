/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.Comparison.NativeWideCorrectorInsertion
import SquareIce.Analysis.Contraction.RectRestriction

set_option maxHeartbeats 800000
set_option autoImplicit false
set_option warningAsError true

/-!
# Global weighted corrector gluing for the wide cell comparison

This file supplies the global geometric step left open by
`NativeWideCorrectorInsertion`.  Local inserted dual fields are averaged on
shared edges with their actual trapezoidal weights.  Local old correctors are
extended by zero before taking the global gradient.  The arguments are
pointwise and deterministic; all moment and spectral estimates remain clients.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation
open CellGrid.Rect

noncomputable section

variable (N r : ℕ) (hN : 0 < N) (hr : 0 < r)

/-- Boundary-weighted average of a family of tile edge fields.  The sum over
`q` and `x` contains precisely the local copies of the global edge `e`; their
weights, rather than an artificial uniform multiplicity, determine the mean. -/
def tileWeightedGlue
    (J : (Fin N × Fin N) → EdgeField (smallSquare r hr)) :
    EdgeField (largeSquare N r hN hr) :=
  fun e => (edgeWeight (largeSquare N r hN hr) e)⁻¹ *
    ∑ q : Fin N × Fin N, ∑ x : Edge (smallSquare r hr),
      if tileEdge N r hN hr q x = e then edgeWeight (smallSquare r hr) x * J q x else 0

/-- Symbol summing the local copies above one global edge. -/
def tileFiberSum
    (J : (Fin N × Fin N) → EdgeField (smallSquare r hr))
    (e : Edge (largeSquare N r hN hr)) : ℝ :=
  ∑ q : Fin N × Fin N, ∑ x : Edge (smallSquare r hr),
    if tileEdge N r hN hr q x = e then edgeWeight (smallSquare r hr) x * J q x else 0

/-- Reindex a fiber sum over all global edges as a sum over local copies. -/
theorem sum_tileFiber (J : (Fin N × Fin N) → EdgeField (smallSquare r hr))
    (H : Edge (largeSquare N r hN hr) → ℝ) :
    (∑ e : Edge (largeSquare N r hN hr), H e * tileFiberSum N r hN hr J e) =
      ∑ q : Fin N × Fin N, ∑ x : Edge (smallSquare r hr),
        H (tileEdge N r hN hr q x) * (edgeWeight (smallSquare r hr) x * J q x) := by
  unfold tileFiberSum
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ q : Fin N × Fin N, ∑ e : Edge (largeSquare N r hN hr),
        ∑ x : Edge (smallSquare r hr), H e *
          (if tileEdge N r hN hr q x = e then edgeWeight (smallSquare r hr) x * J q x else 0) :=
      Finset.sum_comm
    _ = ∑ q : Fin N × Fin N, ∑ x : Edge (smallSquare r hr),
        ∑ e : Edge (largeSquare N r hN hr), H e *
          (if tileEdge N r hN hr q x = e then edgeWeight (smallSquare r hr) x * J q x else 0) := by
      apply Finset.sum_congr rfl
      intro q _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro x _
      simp

/-- Exact pairing of the boundary-weighted gluing with a global field.  This
is the gluing identity underlying both admissibility and energy subadditivity. -/
theorem inner_tileWeightedGlue
    (J : (Fin N × Fin N) → EdgeField (smallSquare r hr))
    (A : EdgeField (largeSquare N r hN hr)) :
    inner ℝ (tileWeightedGlue N r hN hr J) A =
      ∑ q : Fin N × Fin N, tileMass N r hN hr *
        inner ℝ (J q) (restrictTileEdge N r hN hr q A) := by
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  have hm : tileMass N r hN hr * (area Q)⁻¹ = (area U)⁻¹ := by
    dsimp [U, Q]
    unfold tileMass
    field_simp [area_ne_zero (smallSquare r hr),
      area_ne_zero (largeSquare N r hN hr)]
  have hw (e : Edge U) :
      edgeWeight U e * ((edgeWeight U e)⁻¹ * tileFiberSum N r hN hr J e) * A e =
        A e * tileFiberSum N r hN hr J e := by
    have hwe := (edgeWeight_pos U e).ne'
    field_simp [hwe]
  change (area U)⁻¹ * ∑ e : Edge U,
      edgeWeight U e * ((edgeWeight U e)⁻¹ * tileFiberSum N r hN hr J e) * A e = _
  simp_rw [hw]
  rw [sum_tileFiber N r hN hr J A]
  have hlocal (q : Fin N × Fin N) :
      tileMass N r hN hr * ((area Q)⁻¹ * ∑ x : Edge Q,
          edgeWeight Q x * J q x * A (tileEdge N r hN hr q x)) =
        (area U)⁻¹ * ∑ x : Edge Q,
          edgeWeight Q x * J q x * A (tileEdge N r hN hr q x) := by
    rw [← mul_assoc, hm, Finset.mul_sum]
  have hrhs :
      (∑ q : Fin N × Fin N, tileMass N r hN hr *
        inner ℝ (J q) (restrictTileEdge N r hN hr q A)) =
        (area U)⁻¹ * ∑ q : Fin N × Fin N, ∑ x : Edge Q,
          A (tileEdge N r hN hr q x) * (edgeWeight Q x * J q x) := by
    simp only [inner_eq_edgeInner, edgeInner, restrictTileEdge]
    calc
      _ = ∑ q : Fin N × Fin N, (area U)⁻¹ * ∑ x : Edge Q,
          edgeWeight Q x * J q x * A (tileEdge N r hN hr q x) := by
        apply Finset.sum_congr rfl
        intro q _
        exact hlocal q
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro q _
        apply Finset.sum_congr rfl
        intro x _
        ring
  exact hrhs.symm

/-- Gluing the local restrictions of a global field returns that field. -/
theorem tileWeightedGlue_restrict (A : EdgeField (largeSquare N r hN hr)) :
    tileWeightedGlue N r hN hr
        (fun q => restrictTileEdge N r hN hr q A) = A := by
  apply ext_inner_right ℝ
  intro B
  rw [inner_tileWeightedGlue]
  exact sum_tileInner N r hN hr A B

/-- The weighted gluing is additive. -/
theorem tileWeightedGlue_add
    (J K : (Fin N × Fin N) → EdgeField (smallSquare r hr)) :
    tileWeightedGlue N r hN hr (fun q => J q + K q) =
      tileWeightedGlue N r hN hr J + tileWeightedGlue N r hN hr K := by
  apply ext_inner_right ℝ
  intro A
  simp only [inner_add_left, inner_tileWeightedGlue, mul_add,
    Finset.sum_add_distrib]

/-- The weighted gluing preserves subtraction. -/
theorem tileWeightedGlue_sub
    (J K : (Fin N × Fin N) → EdgeField (smallSquare r hr)) :
    tileWeightedGlue N r hN hr (fun q => J q - K q) =
      tileWeightedGlue N r hN hr J - tileWeightedGlue N r hN hr K := by
  apply ext_inner_right ℝ
  intro A
  simp only [inner_sub_left, inner_tileWeightedGlue, mul_sub,
    Finset.sum_sub_distrib]

end
end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing


namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation
open CellGrid.Rect

noncomputable section

variable (N r : ℕ) (hN : 0 < N) (hr : 0 < r)

/-- Constant-one Jensen inequality for the exact boundary-weighted gluing.
The proof is dual Cauchy--Schwarz and uses `sum_tileNormSq`; no overlap
constant or enlarged cell is introduced. -/
theorem normSq_tileWeightedGlue_le
    (J : (Fin N × Fin N) → EdgeField (smallSquare r hr)) :
    ‖tileWeightedGlue N r hN hr J‖ ^ 2 ≤
      ∑ q : Fin N × Fin N, tileMass N r hN hr * ‖J q‖ ^ 2 := by
  let G := tileWeightedGlue N r hN hr J
  let a : (Fin N × Fin N) → ℝ := fun q =>
    Real.sqrt (tileMass N r hN hr) * ‖J q‖
  let b : (Fin N × Fin N) → ℝ := fun q =>
    Real.sqrt (tileMass N r hN hr) * ‖restrictTileEdge N r hN hr q G‖
  have hm0 : 0 ≤ tileMass N r hN hr := tileMass_nonneg N r hN hr
  have hab (q : Fin N × Fin N) : a q * b q =
      tileMass N r hN hr * (‖J q‖ * ‖restrictTileEdge N r hN hr q G‖) := by
    dsimp [a, b]
    rw [show Real.sqrt (tileMass N r hN hr) * ‖J q‖ *
        (Real.sqrt (tileMass N r hN hr) * ‖restrictTileEdge N r hN hr q G‖) =
      (Real.sqrt (tileMass N r hN hr)) ^ 2 *
        (‖J q‖ * ‖restrictTileEdge N r hN hr q G‖) by ring,
      Real.sq_sqrt hm0]
  have ha (q : Fin N × Fin N) : a q ^ 2 = tileMass N r hN hr * ‖J q‖ ^ 2 := by
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt hm0]
  have hb (q : Fin N × Fin N) : b q ^ 2 =
      tileMass N r hN hr * ‖restrictTileEdge N r hN hr q G‖ ^ 2 := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt hm0]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N)) a b
  simp only [hab, ha, hb] at hc
  rw [sum_tileNormSq N r hN hr G] at hc
  have hterm (q : Fin N × Fin N) :
      tileMass N r hN hr * inner ℝ (J q) (restrictTileEdge N r hN hr q G) ≤
        a q * b q := by
    rw [hab]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hm0
  have hsum :
      (∑ q : Fin N × Fin N, tileMass N r hN hr *
        inner ℝ (J q) (restrictTileEdge N r hN hr q G)) ≤
          ∑ q : Fin N × Fin N, a q * b q :=
    Finset.sum_le_sum (fun q _ => hterm q)
  have henergy := inner_tileWeightedGlue N r hN hr J G
  change inner ℝ G G = _ at henergy
  rw [real_inner_self_eq_norm_sq] at henergy
  have hsquare : (‖G‖ ^ 2) ^ 2 ≤ (∑ q : Fin N × Fin N, a q * b q) ^ 2 := by
    have hnonneg : 0 ≤ ‖G‖ ^ 2 + ∑ q : Fin N × Fin N, a q * b q := by
      have hsum0 : 0 ≤ ∑ q : Fin N × Fin N, a q * b q := by
        apply Finset.sum_nonneg
        intro q _
        dsimp [a, b]
        positivity
      linarith [sq_nonneg ‖G‖]
    nlinarith
  have hsq : (‖G‖ ^ 2) ^ 2 ≤
      (∑ q : Fin N × Fin N, tileMass N r hN hr * ‖J q‖ ^ 2) * ‖G‖ ^ 2 := by
    calc
      (‖G‖ ^ 2) ^ 2 ≤ (∑ q : Fin N × Fin N, a q * b q) ^ 2 := hsquare
      _ ≤ _ := by simpa only [hab] using hc
  change ‖G‖ ^ 2 ≤ _
  by_cases hG : G = 0
  · have hS : 0 ≤ ∑ q : Fin N × Fin N, tileMass N r hN hr * ‖J q‖ ^ 2 := by
      apply Finset.sum_nonneg
      intro q _
      exact mul_nonneg hm0 (sq_nonneg _)
    simpa [hG] using hS
  · have hn : 0 < ‖G‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG)
    nlinarith

/-- The global stream operator is precisely the boundary-weighted gluing of
its tile restrictions.  This is an operator identity, not merely a bound on
interior edges. -/
theorem tileWeightedGlue_stream
    (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr)) :
    tileWeightedGlue N r hN hr (fun q =>
      streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
        (restrictTileEdge N r hN hr q F)) =
      streamOperator (largeSquare N r hN hr) g F := by
  apply ext_inner_right ℝ
  intro A
  rw [inner_tileWeightedGlue]
  simp_rw [streamOperator_inner_left]
  exact sum_tileStreamForm N r hN hr g A F

end
end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing


namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation
open CellGrid.Rect

noncomputable section

/-- The old corrector is literally the gradient of the canonical old local
potential, not an independently chosen potential. -/
theorem oldCorrectorGradient_eq_dirichletGradient
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g : Face U → ℝ) (P : Datum2) :
    oldCorrectorGradient U ν hν g P =
      dirichletGradient U (localPotential U ν hν g P) := by
  change WithLp.fst (localPrimalMinimizer U ν hν g P) -
    datumConstant U (WithLp.fst P) = _
  rw [gradient_localPotential U ν hν g P]
  abel

variable (N r : ℕ) (hN : 0 < N) (hr : 0 < r)

/-- Sum of the zero-extended canonical old local potentials. -/
def tileOldCorrectionPotential (ν : ℝ) (hν : 0 < ν)
    (g : (Fin N × Fin N) → Face (smallSquare r hr) → ℝ)
    (P : (Fin N × Fin N) → Datum2) :
    Vertex (largeSquare N r hN hr) → ℝ :=
  ∑ q : Fin N × Fin N, tileZeroExtension N r hN hr q (localPotential
    (smallSquare r hr) ν hν (g q) (P q))

/-- Restriction to a tile selects exactly its own zero-extended potential. -/
theorem restrictTile_tileOldCorrectionPotential (ν : ℝ) (hν : 0 < ν)
    (g : (Fin N × Fin N) → Face (smallSquare r hr) → ℝ)
    (P : (Fin N × Fin N) → Datum2) (q : Fin N × Fin N) :
    restrictTileVertex N r hN hr q (tileOldCorrectionPotential N r hN hr ν hν g P) =
      (localPotential (smallSquare r hr) ν hν (g q) (P q)).1 := by
  classical
  unfold tileOldCorrectionPotential restrictTileVertex
  simp only [Finset.sum_apply]
  funext x
  rw [Finset.sum_eq_single q]
  · exact congrFun (restrict_tileZeroExtension_self N r hN hr q _) x
  · intro q' _ hqq
    exact congrFun (restrict_tileZeroExtension_ne N r hN hr q' q hqq _) x
  · simp

/-- The summed old correction potential is globally Dirichlet. -/
theorem tileOldCorrectionPotential_mem_dirichlet (ν : ℝ) (hν : 0 < ν)
    (g : (Fin N × Fin N) → Face (smallSquare r hr) → ℝ)
    (P : (Fin N × Fin N) → Datum2) :
    tileOldCorrectionPotential N r hN hr ν hν g P ∈
      dirichlet (largeSquare N r hN hr) := by
  unfold tileOldCorrectionPotential
  apply Submodule.sum_mem
  intro q _
  exact tileZeroExtension_mem_dirichlet N r hN hr q _

/-- Globally glued microscopic primal field. -/
def gluedInsertedPrimal (ν : ℝ) (hν : 0 < ν)
    (g : (Fin N × Fin N) → Face (smallSquare r hr) → ℝ)
    (P : (Fin N × Fin N) → Datum2)
    (F : EdgeField (largeSquare N r hN hr)) :
    EdgeField (largeSquare N r hN hr) :=
  F + gradient (largeSquare N r hN hr) (tileOldCorrectionPotential N r hN hr ν hν g P)

/-- Every tile restriction of the global primal is the previously constructed
local inserted primal, with the same canonical old potential. -/
theorem restrictTile_gluedInsertedPrimal (ν : ℝ) (hν : 0 < ν)
    (g : (Fin N × Fin N) → Face (smallSquare r hr) → ℝ)
    (P : (Fin N × Fin N) → Datum2)
    (F : EdgeField (largeSquare N r hN hr)) (q : Fin N × Fin N) :
    restrictTileEdge N r hN hr q (gluedInsertedPrimal N r hN hr ν hν g P F) =
      insertedPrimal (smallSquare r hr) ν hν (g q) (P q)
        (restrictTileEdge N r hN hr q F) := by
  change restrictTileEdge N r hN hr q F +
    restrictTileEdge N r hN hr q
      (gradient (largeSquare N r hN hr)
        (tileOldCorrectionPotential N r hN hr ν hν g P)) = _
  rw [restrictTile_gradient, restrictTile_tileOldCorrectionPotential]
  change restrictTileEdge N r hN hr q F +
    dirichletGradient (smallSquare r hr) (localPotential (smallSquare r hr) ν hν (g q) (P q)) = _
  rw [← oldCorrectorGradient_eq_dirichletGradient]
  rfl

/-- The global dual field obtained by the actual weighted average of all local
inserted dual fields. -/
def gluedInsertedDual (ν : ℝ) (hν : 0 < ν)
    (g ψ : (Fin N × Fin N) → Face (smallSquare r hr) → ℝ)
    (P : (Fin N × Fin N) → Datum2)
    (J : EdgeField (largeSquare N r hN hr)) :
    EdgeField (largeSquare N r hN hr) :=
  tileWeightedGlue N r hN hr (fun q =>
    insertedDual (smallSquare r hr) ν hν (g q) (ψ q) (P q)
      (restrictTileEdge N r hN hr q J))

/-- On one tile, the inserted dual minus the macroscopic dual is the old flux
corrector plus the exact solenoidal correction.  No `J-q_Q` admissibility
premise is needed. -/
theorem insertedDual_sub_macroDual_mem_solZero
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g ψ : Face U → ℝ)
    (P : Datum2) (J : EdgeField U) :
    insertedDual U ν hν g ψ P J - J ∈ solZero U := by
  have hold := oldDual_sub_datum_mem_solZero U ν hν g P
  have hcorr : insertedSolenoidalCorrection U ν hν g ψ P ∈ solZero U :=
    solenoidalCorrection_mem (pot U) (streamOperator U ψ)
      (oldCorrectorGradient U ν hν g P)
  have heq : insertedDual U ν hν g ψ P J - J =
      (localFlux U ν hν g P - datumConstant U (WithLp.snd P)) +
        insertedSolenoidalCorrection U ν hν g ψ P := by
    unfold insertedDual macroDualDefect
    abel
  rw [heq]
  exact (solZero U).add_mem hold hcorr

/-- Global zero-mean solenoidality of the glued correction.  This proves the
manuscript's pairing with every global potential, including its boundary. -/
theorem gluedInsertedDual_sub_mem_solZero (ν : ℝ) (hν : 0 < ν)
    (g ψ : (Fin N × Fin N) → Face (smallSquare r hr) → ℝ)
    (P : (Fin N × Fin N) → Datum2)
    (J : EdgeField (largeSquare N r hN hr)) :
    gluedInsertedDual N r hN hr ν hν g ψ P J - J ∈
      solZero (largeSquare N r hN hr) := by
  have heq : gluedInsertedDual N r hN hr ν hν g ψ P J - J =
      tileWeightedGlue N r hN hr (fun q =>
        insertedDual (smallSquare r hr) ν hν (g q) (ψ q) (P q)
          (restrictTileEdge N r hN hr q J) - restrictTileEdge N r hN hr q J) := by
    unfold gluedInsertedDual
    rw [tileWeightedGlue_sub, tileWeightedGlue_restrict]
  rw [heq, solZero, Submodule.mem_orthogonal']
  intro A hA
  obtain ⟨z, rfl⟩ := hA
  rw [inner_tileWeightedGlue]
  apply Finset.sum_eq_zero
  intro q _
  have hq := insertedDual_sub_macroDual_mem_solZero (smallSquare r hr) ν hν
    (g q) (ψ q) (P q) (restrictTileEdge N r hN hr q J)
  rw [solZero, Submodule.mem_orthogonal'] at hq
  rw [restrictTile_gradient, hq (gradient (smallSquare r hr)
    (restrictTileVertex N r hN hr q z)) ⟨restrictTileVertex N r hN hr q z, rfl⟩,
    mul_zero]

/-- Global zero-boundary admissibility of the inserted primal variation. -/
theorem gluedInsertedPrimal_sub_datum_mem_potZero (ν : ℝ) (hν : 0 < ν)
    (g : (Fin N × Fin N) → Face (smallSquare r hr) → ℝ)
    (P : (Fin N × Fin N) → Datum2) (Pglobal : Datum2)
    (F : EdgeField (largeSquare N r hN hr))
    (hF : macroPrimalDefect (largeSquare N r hN hr) Pglobal F ∈
      potZero (largeSquare N r hN hr)) :
    gluedInsertedPrimal N r hN hr ν hν g P F -
        datumConstant (largeSquare N r hN hr) (WithLp.fst Pglobal) ∈
      potZero (largeSquare N r hN hr) := by
  let u : dirichlet (largeSquare N r hN hr) :=
    ⟨tileOldCorrectionPotential N r hN hr ν hν g P,
      tileOldCorrectionPotential_mem_dirichlet N r hN hr ν hν g P⟩
  have hu : gradient (largeSquare N r hN hr)
      (tileOldCorrectionPotential N r hN hr ν hν g P) ∈
        potZero (largeSquare N r hN hr) := ⟨u, rfl⟩
  have heq : gluedInsertedPrimal N r hN hr ν hν g P F -
      datumConstant (largeSquare N r hN hr) (WithLp.fst Pglobal) =
      macroPrimalDefect (largeSquare N r hN hr) Pglobal F +
        gradient (largeSquare N r hN hr) (tileOldCorrectionPotential N r hN hr ν hν g P) := by
    unfold gluedInsertedPrimal macroPrimalDefect
    abel
  rw [heq]
  exact (potZero (largeSquare N r hN hr)).add_mem hF hu

end
end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing


namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation
open CellGrid.Rect

noncomputable section

variable (N r : ℕ) (hN : 0 < N) (hr : 0 < r)

/-- The residual of the globally glued pair is the weighted gluing of the
local inserted residuals, including both macro and projected corrector terms. -/
theorem gluedInsertedDual_sub_stream_gluedInsertedPrimal
    (g ψ : Face (largeSquare N r hN hr) → ℝ)
    (P : (Fin N × Fin N) → Datum2)
    (F J : EdgeField (largeSquare N r hN hr)) (ν : ℝ) (hν : 0 < ν) :
    gluedInsertedDual N r hN hr ν hν
        (fun q => restrictTileFace N r hN hr q g)
        (fun q => restrictTileFace N r hN hr q ψ) P J -
      streamOperator (largeSquare N r hN hr) (fun x => g x + ψ x)
        (gluedInsertedPrimal N r hN hr ν hν
          (fun q => restrictTileFace N r hN hr q g) P F) =
    tileWeightedGlue N r hN hr (fun q =>
      insertedDual (smallSquare r hr) ν hν
        (restrictTileFace N r hN hr q g) (restrictTileFace N r hN hr q ψ) (P q)
        (restrictTileEdge N r hN hr q J) -
      streamOperator (smallSquare r hr)
        (fun x => restrictTileFace N r hN hr q g x + restrictTileFace N r hN hr q ψ x)
        (insertedPrimal (smallSquare r hr) ν hν
          (restrictTileFace N r hN hr q g) (P q)
          (restrictTileEdge N r hN hr q F))) := by
  have hs := tileWeightedGlue_stream N r hN hr (fun x => g x + ψ x)
    (gluedInsertedPrimal N r hN hr ν hν
      (fun q => restrictTileFace N r hN hr q g) P F)
  simp_rw [restrictTile_gluedInsertedPrimal] at hs
  unfold gluedInsertedDual
  rw [← hs, ← tileWeightedGlue_sub]
  rfl

/-- Constant-one energy subadditivity of global weighted corrector gluing.
The left side is the actual new-stream energy on the large cell. -/
theorem gluedCompetitorEnergy_le_sum_tile
    (g ψ : Face (largeSquare N r hN hr) → ℝ)
    (P : (Fin N × Fin N) → Datum2)
    (F J : EdgeField (largeSquare N r hN hr)) (ν : ℝ) (hν : 0 < ν) :
    streamEnergy ν
        (streamOperator (largeSquare N r hN hr) (fun x => g x + ψ x))
        (FiniteCell.pair
          (gluedInsertedPrimal N r hN hr ν hν
            (fun q => restrictTileFace N r hN hr q g) P F)
          (gluedInsertedDual N r hN hr ν hν
            (fun q => restrictTileFace N r hN hr q g)
            (fun q => restrictTileFace N r hN hr q ψ) P J)) ≤
      ∑ q : Fin N × Fin N, tileMass N r hN hr *
        streamEnergy ν
          (streamOperator (smallSquare r hr)
            (fun x => restrictTileFace N r hN hr q g x + restrictTileFace N r hN hr q ψ x))
          (FiniteCell.pair
            (insertedPrimal (smallSquare r hr) ν hν
              (restrictTileFace N r hN hr q g) (P q)
              (restrictTileEdge N r hN hr q F))
            (insertedDual (smallSquare r hr) ν hν
              (restrictTileFace N r hN hr q g) (restrictTileFace N r hN hr q ψ) (P q)
              (restrictTileEdge N r hN hr q J))) := by
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let G := gluedInsertedPrimal N r hN hr ν hν
    (fun q => restrictTileFace N r hN hr q g) P F
  let D := gluedInsertedDual N r hN hr ν hν
    (fun q => restrictTileFace N r hN hr q g)
    (fun q => restrictTileFace N r hN hr q ψ) P J
  have hp : ‖G‖ ^ 2 = ∑ q : Fin N × Fin N, tileMass N r hN hr *
      ‖insertedPrimal Q ν hν (restrictTileFace N r hN hr q g) (P q)
        (restrictTileEdge N r hN hr q F)‖ ^ 2 := by
    have h := sum_tileNormSq N r hN hr G
    dsimp [G, Q] at h
    simp_rw [restrictTile_gluedInsertedPrimal] at h
    exact h.symm
  have hres : ‖D - streamOperator U (fun x => g x + ψ x) G‖ ^ 2 ≤
      ∑ q : Fin N × Fin N, tileMass N r hN hr *
        ‖insertedDual Q ν hν (restrictTileFace N r hN hr q g)
            (restrictTileFace N r hN hr q ψ) (P q) (restrictTileEdge N r hN hr q J) -
          streamOperator Q
            (fun x => restrictTileFace N r hN hr q g x + restrictTileFace N r hN hr q ψ x)
            (insertedPrimal Q ν hν (restrictTileFace N r hN hr q g) (P q)
              (restrictTileEdge N r hN hr q F))‖ ^ 2 := by
    rw [gluedInsertedDual_sub_stream_gluedInsertedPrimal]
    exact normSq_tileWeightedGlue_le N r hN hr _
  change ν * ‖G‖ ^ 2 + ν⁻¹ * ‖D - streamOperator U (fun x => g x + ψ x) G‖ ^ 2 ≤ _
  rw [hp]
  calc
    _ ≤ ν * (∑ q : Fin N × Fin N, tileMass N r hN hr *
          ‖insertedPrimal Q ν hν (restrictTileFace N r hN hr q g) (P q)
            (restrictTileEdge N r hN hr q F)‖ ^ 2) +
        ν⁻¹ * (∑ q : Fin N × Fin N, tileMass N r hN hr *
          ‖insertedDual Q ν hν (restrictTileFace N r hN hr q g)
              (restrictTileFace N r hN hr q ψ) (P q) (restrictTileEdge N r hN hr q J) -
            streamOperator Q
              (fun x => restrictTileFace N r hN hr q g x + restrictTileFace N r hN hr q ψ x)
              (insertedPrimal Q ν hν (restrictTileFace N r hN hr q g) (P q)
                (restrictTileEdge N r hN hr q F))‖ ^ 2) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hres (inv_nonneg.mpr hν.le))
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      change _ = tileMass N r hN hr *
        (ν * _ + ν⁻¹ * _)
      simp only [withLp_fst_pair, withLp_snd_pair]
      ring

/-- The globally glued pair is admissible and therefore bounds the actual new
coarse quadratic form. -/
theorem cellCoarse_le_gluedCompetitorEnergy
    (g ψ : Face (largeSquare N r hN hr) → ℝ)
    (P : (Fin N × Fin N) → Datum2) (Pglobal : Datum2)
    (F J : EdgeField (largeSquare N r hN hr)) (ν : ℝ) (hν : 0 < ν)
    (hF : macroPrimalDefect (largeSquare N r hN hr) Pglobal F ∈
      potZero (largeSquare N r hN hr))
    (hJ : macroDualDefect (largeSquare N r hN hr) Pglobal J ∈
      solZero (largeSquare N r hN hr)) :
    inner ℝ Pglobal (CelisoDuality.cellCoarse (largeSquare N r hN hr)
        (fun x => g x + ψ x) ν hν Pglobal) ≤
      streamEnergy ν
        (streamOperator (largeSquare N r hN hr) (fun x => g x + ψ x))
        (FiniteCell.pair
          (gluedInsertedPrimal N r hN hr ν hν
            (fun q => restrictTileFace N r hN hr q g) P F)
          (gluedInsertedDual N r hN hr ν hν
            (fun q => restrictTileFace N r hN hr q g)
            (fun q => restrictTileFace N r hN hr q ψ) P J)) := by
  let U := largeSquare N r hN hr
  let G := gluedInsertedPrimal N r hN hr ν hν
    (fun q => restrictTileFace N r hN hr q g) P F
  let D := gluedInsertedDual N r hN hr ν hν
    (fun q => restrictTileFace N r hN hr q g)
    (fun q => restrictTileFace N r hN hr q ψ) P J
  let v : FiniteCell.PairSpace (EdgeField U) := FiniteCell.pair
    (G - datumConstant U (WithLp.fst Pglobal))
    (D - datumConstant U (WithLp.snd Pglobal))
  have hG : G - datumConstant U (WithLp.fst Pglobal) ∈ potZero U :=
    gluedInsertedPrimal_sub_datum_mem_potZero N r hN hr ν hν
      (fun q => restrictTileFace N r hN hr q g) P Pglobal F hF
  have hD0 : D - J ∈ solZero U := gluedInsertedDual_sub_mem_solZero N r hN hr ν hν
    (fun q => restrictTileFace N r hN hr q g)
    (fun q => restrictTileFace N r hN hr q ψ) P J
  have hD : D - datumConstant U (WithLp.snd Pglobal) ∈ solZero U := by
    have heq : D - datumConstant U (WithLp.snd Pglobal) =
        (D - J) + macroDualDefect U Pglobal J := by
      unfold macroDualDefect
      abel
    rw [heq]
    exact (solZero U).add_mem hD0 hJ
  have hv : v ∈ pairSubspace (potZero U) (solZero U) := ⟨hG, hD⟩
  have hle := primalMinimizer_energy_le ν hν
    (streamOperator U (fun x => g x + ψ x)) (datumConstant U)
    (potZero U) (solZero U) Pglobal v hv
  rw [← coarseOperator_energy ν hν] at hle
  have hpair : constantMap (datumConstant U) Pglobal + v = FiniteCell.pair G D := by
    apply FiniteCell.pair_ext
    · change datumConstant U (WithLp.fst Pglobal) +
        (G - datumConstant U (WithLp.fst Pglobal)) = G
      abel
    · change datumConstant U (WithLp.snd Pglobal) +
        (D - datumConstant U (WithLp.snd Pglobal)) = D
      abel
  rw [hpair] at hle
  exact hle

/-- Complete deterministic global corrector insertion: the new coarse form is
bounded by the area-weighted sum of the exact local inserted energies. -/
theorem cellCoarse_le_sum_tile_insertedCompetitorEnergy
    (g ψ : Face (largeSquare N r hN hr) → ℝ)
    (P : (Fin N × Fin N) → Datum2) (Pglobal : Datum2)
    (F J : EdgeField (largeSquare N r hN hr)) (ν : ℝ) (hν : 0 < ν)
    (hF : macroPrimalDefect (largeSquare N r hN hr) Pglobal F ∈
      potZero (largeSquare N r hN hr))
    (hJ : macroDualDefect (largeSquare N r hN hr) Pglobal J ∈
      solZero (largeSquare N r hN hr)) :
    inner ℝ Pglobal (CelisoDuality.cellCoarse (largeSquare N r hN hr)
        (fun x => g x + ψ x) ν hν Pglobal) ≤
      ∑ q : Fin N × Fin N, tileMass N r hN hr *
        streamEnergy ν
          (streamOperator (smallSquare r hr)
            (fun x => restrictTileFace N r hN hr q g x + restrictTileFace N r hN hr q ψ x))
          (FiniteCell.pair
            (insertedPrimal (smallSquare r hr) ν hν
              (restrictTileFace N r hN hr q g) (P q)
              (restrictTileEdge N r hN hr q F))
            (insertedDual (smallSquare r hr) ν hν
              (restrictTileFace N r hN hr q g) (restrictTileFace N r hN hr q ψ) (P q)
              (restrictTileEdge N r hN hr q J))) :=
  (cellCoarse_le_gluedCompetitorEnergy N r hN hr g ψ P Pglobal F J ν hν hF hJ).trans
    (gluedCompetitorEnergy_le_sum_tile N r hN hr g ψ P F J ν hν)

end
end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing


namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation
open CellGrid.Rect

noncomputable section

/-- Primal old/macro cross term in the inserted energy. -/
def insertionPrimalCross (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Face U → ℝ) (P : Datum2) (F : EdgeField U) : ℝ :=
  2 * ν * inner ℝ (localGradient U ν hν g P) (macroPrimalDefect U P F)

/-- Dual old/(macro minus projected-corrector) cross term. -/
def insertionDualCross (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : Face U → ℝ) (P : Datum2) (F J : EdgeField U) : ℝ :=
  2 * ν⁻¹ * inner ℝ
    (localFlux U ν hν g P - streamOperator U g (localGradient U ν hν g P))
    (macroResidualDefect U g ψ P F J - projectedCorrectorDefect U ν hν g ψ P)

/-- Direct-sum defect energy, before any moment estimate. -/
def insertionDefectEnergy (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : Face U → ℝ) (P : Datum2) (F J : EdgeField U) : ℝ :=
  ν * ‖macroPrimalDefect U P F‖ ^ 2 + ν⁻¹ *
    ‖macroResidualDefect U g ψ P F J - projectedCorrectorDefect U ν hν g ψ P‖ ^ 2

/-- The exact old/new energy comparison in one cell.  Both signed cross terms
and the nonnegative defect are explicit; neither is discarded. -/
theorem streamEnergy_insertedCompetitor_eq_old_add_defects
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g ψ : Face U → ℝ)
    (P : Datum2) (F J : EdgeField U) :
    streamEnergy ν (streamOperator U (fun x => g x + ψ x))
        (FiniteCell.pair (insertedPrimal U ν hν g P F) (insertedDual U ν hν g ψ P J)) =
      inner ℝ P (CelisoDuality.cellCoarse U g ν hν P) +
        insertionPrimalCross U ν hν g P F +
        insertionDualCross U ν hν g ψ P F J +
        insertionDefectEnergy U ν hν g ψ P F J := by
  rw [streamEnergy_insertedCompetitor_eq]
  unfold insertionPrimalCross insertionDualCross insertionDefectEnergy
  ring

/-- Two Young inequalities bound the inserted energy by twice the old energy
and twice the genuine direct-sum defect. -/
theorem streamEnergy_insertedCompetitor_le_two_old_add_two_defect
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g ψ : Face U → ℝ)
    (P : Datum2) (F J : EdgeField U) :
    streamEnergy ν (streamOperator U (fun x => g x + ψ x))
        (FiniteCell.pair (insertedPrimal U ν hν g P F) (insertedDual U ν hν g ψ P J)) ≤
      2 * inner ℝ P (CelisoDuality.cellCoarse U g ν hν P) +
        2 * insertionDefectEnergy U ν hν g ψ P F J := by
  let G := localGradient U ν hν g P
  let R := localFlux U ν hν g P - streamOperator U g G
  let A := macroPrimalDefect U P F
  let B := macroResidualDefect U g ψ P F J - projectedCorrectorDefect U ν hν g ψ P
  have hp : 2 * inner ℝ G A ≤ ‖G‖ ^ 2 + ‖A‖ ^ 2 := by
    have hi := real_inner_le_norm G A
    have hs := sq_nonneg (‖G‖ - ‖A‖)
    nlinarith
  have hd : 2 * inner ℝ R B ≤ ‖R‖ ^ 2 + ‖B‖ ^ 2 := by
    have hi := real_inner_le_norm R B
    have hs := sq_nonneg (‖R‖ - ‖B‖)
    nlinarith
  have hpw : 2 * ν * inner ℝ G A ≤ ν * ‖G‖ ^ 2 + ν * ‖A‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hp hν.le
    nlinarith
  have hdw : 2 * ν⁻¹ * inner ℝ R B ≤ ν⁻¹ * ‖R‖ ^ 2 + ν⁻¹ * ‖B‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hν.le)
    nlinarith
  have hold := coarseOperator_energy ν hν (streamOperator U g)
    (datumConstant U) (potZero U) (solZero U) P
  change inner ℝ P (CelisoDuality.cellCoarse U g ν hν P) =
    ν * ‖G‖ ^ 2 + ν⁻¹ * ‖R‖ ^ 2 at hold
  rw [streamEnergy_insertedCompetitor_eq_old_add_defects]
  unfold insertionPrimalCross insertionDualCross insertionDefectEnergy
  change inner ℝ P (CelisoDuality.cellCoarse U g ν hν P) +
      2 * ν * inner ℝ G A + 2 * ν⁻¹ * inner ℝ R B +
      (ν * ‖A‖ ^ 2 + ν⁻¹ * ‖B‖ ^ 2) ≤ _
  rw [hold]
  nlinarith

variable (N r : ℕ) (hN : 0 < N) (hr : 0 < r)

/-- Area-weighted exact old/new energy expansion, retaining every signed term. -/
theorem sum_tile_insertedCompetitorEnergy_eq
    (g ψ : Face (largeSquare N r hN hr) → ℝ)
    (P : (Fin N × Fin N) → Datum2)
    (F J : EdgeField (largeSquare N r hN hr)) (ν : ℝ) (hν : 0 < ν) :
    (∑ q : Fin N × Fin N, tileMass N r hN hr *
      streamEnergy ν
        (streamOperator (smallSquare r hr)
          (fun x => restrictTileFace N r hN hr q g x + restrictTileFace N r hN hr q ψ x))
        (FiniteCell.pair
          (insertedPrimal (smallSquare r hr) ν hν
            (restrictTileFace N r hN hr q g) (P q) (restrictTileEdge N r hN hr q F))
          (insertedDual (smallSquare r hr) ν hν
            (restrictTileFace N r hN hr q g) (restrictTileFace N r hN hr q ψ) (P q)
            (restrictTileEdge N r hN hr q J)))) =
    (∑ q : Fin N × Fin N, tileMass N r hN hr *
      inner ℝ (P q) (CelisoDuality.cellCoarse (smallSquare r hr)
        (restrictTileFace N r hN hr q g) ν hν (P q))) +
    (∑ q : Fin N × Fin N, tileMass N r hN hr *
      (insertionPrimalCross (smallSquare r hr) ν hν
        (restrictTileFace N r hN hr q g) (P q) (restrictTileEdge N r hN hr q F) +
       insertionDualCross (smallSquare r hr) ν hν
        (restrictTileFace N r hN hr q g) (restrictTileFace N r hN hr q ψ) (P q)
        (restrictTileEdge N r hN hr q F) (restrictTileEdge N r hN hr q J))) +
    (∑ q : Fin N × Fin N, tileMass N r hN hr *
      insertionDefectEnergy (smallSquare r hr) ν hν
        (restrictTileFace N r hN hr q g) (restrictTileFace N r hN hr q ψ) (P q)
        (restrictTileEdge N r hN hr q F) (restrictTileEdge N r hN hr q J)) := by
  calc
    _ = ∑ q : Fin N × Fin N, tileMass N r hN hr *
        (inner ℝ (P q) (CelisoDuality.cellCoarse (smallSquare r hr)
          (restrictTileFace N r hN hr q g) ν hν (P q)) +
        insertionPrimalCross (smallSquare r hr) ν hν
          (restrictTileFace N r hN hr q g) (P q) (restrictTileEdge N r hN hr q F) +
        insertionDualCross (smallSquare r hr) ν hν
          (restrictTileFace N r hN hr q g) (restrictTileFace N r hN hr q ψ) (P q)
          (restrictTileEdge N r hN hr q F) (restrictTileEdge N r hN hr q J) +
        insertionDefectEnergy (smallSquare r hr) ν hν
          (restrictTileFace N r hN hr q g) (restrictTileFace N r hN hr q ψ) (P q)
          (restrictTileEdge N r hN hr q F) (restrictTileEdge N r hN hr q J)) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [streamEnergy_insertedCompetitor_eq_old_add_defects]
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib]
      ring

/-- Final deterministic old/new dual-energy comparison.  The two remaining
clients are precisely the weighted old energy and the weighted direct-sum
insertion defect; no `hAfine`, `herror`, covariance or variance premise occurs. -/
theorem cellCoarse_le_two_tile_old_add_two_defect
    (g ψ : Face (largeSquare N r hN hr) → ℝ)
    (P : (Fin N × Fin N) → Datum2) (Pglobal : Datum2)
    (F J : EdgeField (largeSquare N r hN hr)) (ν : ℝ) (hν : 0 < ν)
    (hF : macroPrimalDefect (largeSquare N r hN hr) Pglobal F ∈
      potZero (largeSquare N r hN hr))
    (hJ : macroDualDefect (largeSquare N r hN hr) Pglobal J ∈
      solZero (largeSquare N r hN hr)) :
    inner ℝ Pglobal (CelisoDuality.cellCoarse (largeSquare N r hN hr)
        (fun x => g x + ψ x) ν hν Pglobal) ≤
      2 * (∑ q : Fin N × Fin N, tileMass N r hN hr *
        inner ℝ (P q) (CelisoDuality.cellCoarse (smallSquare r hr)
          (restrictTileFace N r hN hr q g) ν hν (P q))) +
      2 * (∑ q : Fin N × Fin N, tileMass N r hN hr *
        insertionDefectEnergy (smallSquare r hr) ν hν
          (restrictTileFace N r hN hr q g) (restrictTileFace N r hN hr q ψ) (P q)
          (restrictTileEdge N r hN hr q F) (restrictTileEdge N r hN hr q J)) := by
  refine (cellCoarse_le_sum_tile_insertedCompetitorEnergy N r hN hr
    g ψ P Pglobal F J ν hν hF hJ).trans ?_
  calc
    _ ≤ ∑ q : Fin N × Fin N, tileMass N r hN hr *
        (2 * inner ℝ (P q) (CelisoDuality.cellCoarse (smallSquare r hr)
          (restrictTileFace N r hN hr q g) ν hν (P q)) +
        2 * insertionDefectEnergy (smallSquare r hr) ν hν
          (restrictTileFace N r hN hr q g) (restrictTileFace N r hN hr q ψ) (P q)
          (restrictTileEdge N r hN hr q F) (restrictTileEdge N r hN hr q J)) := by
      apply Finset.sum_le_sum
      intro q _
      exact mul_le_mul_of_nonneg_left
        (streamEnergy_insertedCompetitor_le_two_old_add_two_defect _ _ hν _ _ _ _ _)
        (tileMass_nonneg N r hN hr)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

end
end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing


namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation
open CellGrid.Rect
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativeQaddUpper
open SquareIce.CelisoReflection.AEObservableResponse

noncomputable section

/-- Literal native cumulative-cutoff client of global weighted corrector
insertion.  The new stream is exactly the level-`K` cumulative field and the
old stream plus the full nonconstant `(M,K]` interval field is used on every
large-cell face. -/
theorem cumulativeNormalized_cellCoarse_le_two_tile_old_add_two_defect
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M K : ℕ} (hMK : M ≤ K) (σ : Phase) (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (θ : GridOffset (largeSquare N r hN hr)) (x : Lattice) (ω : Environment)
    (P : (Fin N × Fin N) → Datum2) (Pglobal : Datum2)
    (F J : EdgeField (largeSquare N r hN hr)) (ν : ℝ) (hν : 0 < ν)
    (hF : macroPrimalDefect (largeSquare N r hN hr) Pglobal F ∈
      potZero (largeSquare N r hN hr))
    (hJ : macroDualDefect (largeSquare N r hN hr) Pglobal J ∈
      solZero (largeSquare N r hN hr)) :
    inner ℝ Pglobal (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite K σ)
        (largeSquare N r hN hr) ν hν θ x ω Pglobal) ≤
      2 * (∑ q : Fin N × Fin N, tileMass N r hN hr *
        inner ℝ (P q) (CelisoDuality.cellCoarse (smallSquare r hr)
          (restrictTileFace N r hN hr q (cellFaceData (largeSquare N r hN hr) θ x
            (fun y => cumulativeNormalizedPhaseObservable D hfinite M σ y ω)))
          ν hν (P q))) +
      2 * (∑ q : Fin N × Fin N, tileMass N r hN hr *
        insertionDefectEnergy (smallSquare r hr) ν hν
          (restrictTileFace N r hN hr q (cellFaceData (largeSquare N r hN hr) θ x
            (fun y => cumulativeNormalizedPhaseObservable D hfinite M σ y ω)))
          (restrictTileFace N r hN hr q
            (cumulativeIntervalFaceData D hfinite M K σ (largeSquare N r hN hr) θ x ω))
          (P q) (restrictTileEdge N r hN hr q F) (restrictTileEdge N r hN hr q J)) := by
  let U := largeSquare N r hN hr
  let g := cellFaceData U θ x
    (fun y => cumulativeNormalizedPhaseObservable D hfinite M σ y ω)
  let ψ := cumulativeIntervalFaceData D hfinite M K σ U θ x ω
  have h := cellCoarse_le_two_tile_old_add_two_defect N r hN hr g ψ P Pglobal
    F J ν hν hF hJ
  change inner ℝ Pglobal (CelisoDuality.cellCoarse U (cellFaceData U θ x
    (fun y => cumulativeNormalizedPhaseObservable D hfinite K σ y ω)) ν hν Pglobal) ≤ _
  rw [cellFaceData_cumulativeNormalized_eq_old_add_interval D hfinite hMK σ U θ x ω]
  exact h

end
end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing
