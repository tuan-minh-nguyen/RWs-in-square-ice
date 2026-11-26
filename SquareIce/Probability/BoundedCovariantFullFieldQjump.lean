/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorQmomMixedEnvelope
import SquareIce.Probability.ActualCutoffPositiveMassCellStatistics

/-!
# Full-field fourth jumps for bounded covariant changing fields

This module extends the process-to-cell comparison from finite-range whole
functions to the native bounded-covariant carrier.  The potential
representative is proved measurable through the finite-dimensional inverse of
the Dirichlet gradient; no finite-range replacement is made.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

set_option maxHeartbeats 800000

namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryModel InfiniteVolume.StationaryCellTrial
open ComponentBandBridge ComponentBandBridge.ComponentNormalized
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid
open CelisoReflection.GridTranspose

noncomputable section

local instance bcFullNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance bcFullNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance bcFullEdgeMeasurableSpace (U : Rect) :
    MeasurableSpace (Rect.EdgeField U) := borel _
local instance bcFullEdgeBorelSpace (U : Rect) : BorelSpace (Rect.EdgeField U) := ⟨rfl⟩
local instance bcFullPairMeasurableSpace (U : Rect) :
    MeasurableSpace (PairSpace (Rect.EdgeField U)) := borel _
local instance bcFullPairBorelSpace (U : Rect) : BorelSpace (PairSpace (Rect.EdgeField U)) := ⟨rfl⟩
local instance bcFullOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

private lemma dirichletGradient_injective (U : Rect) :
    Function.Injective (Rect.dirichletGradient U) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  apply Subtype.ext
  funext x
  have hsq := dirichlet_apply_sq_le_horizontal U u x.1 x.2
  have hz : Rect.gradient U u.1 = 0 := hu
  rw [hz] at hsq
  simp at hsq
  simpa using hsq

/-- The chosen local potential is jointly measurable.  The Dirichlet gradient
is inverted on its range; finite dimensionality makes that inverse measurable. -/
theorem measurable_boundedCovariantLocalPotential_zero
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    Measurable (fun a : Environment × GridOffset U =>
      localPotential U ν hν (boundedCovariantCellFaceData G U a 0) P) := by
  let e := LinearEquiv.ofInjective (Rect.dirichletGradient U)
    (dirichletGradient_injective U)
  let F : (Environment × GridOffset U) → Rect.EdgeField U := fun a =>
    WithLp.fst (localPrimalMinimizer U ν hν
      (boundedCovariantCellFaceData G U a 0) P) - datumConstant U (WithLp.fst P)
  have hFmem (a : Environment × GridOffset U) : F a ∈ (Rect.dirichletGradient U).range := by
    refine ⟨localPotential U ν hν (boundedCovariantCellFaceData G U a 0) P, ?_⟩
    dsimp [F]
    rw [gradient_localPotential]
    abel
  let R : (Environment × GridOffset U) → (Rect.dirichletGradient U).range :=
    fun a => ⟨F a, hFmem a⟩
  have hmin := measurable_boundedCovariantLocalPrimalMinimizer_joint G U ν hν P
  have hfst : Measurable (fun a : Environment × GridOffset U =>
      WithLp.fst (localPrimalMinimizer U ν hν
        (boundedCovariantCellFaceData G U a 0) P)) := by
    exact (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable.comp hmin
  have hF : Measurable F := hfst.sub measurable_const
  have hR : Measurable R := hF.subtype_mk
  have hinv : Measurable (fun r : (Rect.dirichletGradient U).range =>
      e.symm.toLinearMap r) :=
    (LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap).measurable
  have heq : (fun a : Environment × GridOffset U =>
      localPotential U ν hν (boundedCovariantCellFaceData G U a 0) P) =
      (fun a => e.symm.toLinearMap (R a)) := by
    funext a
    apply e.injective
    change e (localPotential U ν hν (boundedCovariantCellFaceData G U a 0) P) = e (e.symm (R a))
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    change Rect.dirichletGradient U
      (localPotential U ν hν (boundedCovariantCellFaceData G U a 0) P) = F a
    dsimp [F]
    rw [gradient_localPotential]
    abel
  rw [heq]
  exact hinv.comp hR

/-- The literal tiled zero-boundary potential on bounded covariant data. -/
def boundedCovariantTiledPotentialValue
    (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  (localPotential U ν hν (boundedCovariantCellFaceData G U a x) P).1
    (gridVertex U a.2 x)

lemma boundedCovariantTiledPotentialValue_translate
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (z x : Lattice) (a : Environment × GridOffset U) :
    boundedCovariantTiledPotentialValue G U ν hν P (jointTranslate U z a) (x - z) =
      boundedCovariantTiledPotentialValue G U ν hν P a x := by
  rcases a with ⟨ω, θ⟩
  unfold boundedCovariantTiledPotentialValue
  rw [boundedCovariantCellFaceData_translate]
  change (localPotential U ν hν (boundedCovariantCellFaceData G U (ω, θ) x) P).1
      (gridVertex U (θ - offsetCast U z) (x - z)) = _
  rw [gridVertex_translate]


lemma measurable_boundedCovariantTiledPotentialValue_zero
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    Measurable (fun a : Environment × GridOffset U =>
      boundedCovariantTiledPotentialValue G U ν hν P a 0) := by
  classical
  have hpot := measurable_boundedCovariantLocalPotential_zero G U ν hν P
  have heq : (fun a : Environment × GridOffset U =>
      boundedCovariantTiledPotentialValue G U ν hν P a 0) =
      (fun a => ∑ θ : GridOffset U, if a.2 = θ then
        (localPotential U ν hν (boundedCovariantCellFaceData G U a 0) P).1
          (gridVertex U θ 0) else 0) := by
    funext a
    simp [boundedCovariantTiledPotentialValue]
  rw [heq]
  apply Finset.measurable_sum
  intro θ _hθ
  have hs : MeasurableSet {a : Environment × GridOffset U | a.2 = θ} := by
    change MeasurableSet ((Prod.snd : Environment × GridOffset U → GridOffset U) ⁻¹' {θ})
    exact (measurableSet_singleton θ).preimage measurable_snd
  exact Measurable.ite hs
    ((measurable_pi_apply (gridVertex U θ 0)).comp
      (measurable_subtype_coe.comp hpot)) measurable_const

 theorem measurable_boundedCovariantTiledPotentialValue
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (x : Lattice) :
    Measurable (fun a : Environment × GridOffset U =>
      boundedCovariantTiledPotentialValue G U ν hν P a x) := by
  have hzero := measurable_boundedCovariantTiledPotentialValue_zero G U ν hν P
  have hoff : Measurable (fun θ : GridOffset U => θ - offsetCast U x) := measurable_of_finite _
  have htrans : Measurable (jointTranslate U x) := by
    exact ((measurable_translate x).comp measurable_fst).prodMk (hoff.comp measurable_snd)
  have hcomp := hzero.comp htrans
  have heq : (fun a : Environment × GridOffset U =>
      boundedCovariantTiledPotentialValue G U ν hν P a x) =
      (fun a => boundedCovariantTiledPotentialValue G U ν hν P
        (jointTranslate U x a) 0) := by
    funext a
    simpa only [sub_self] using
      (boundedCovariantTiledPotentialValue_translate G U ν hν P x x a).symm
  rw [heq]
  exact hcomp

lemma boundedCovariantTiledPotentialValue_eq_zero_of_boundary
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (x : Lattice)
    (hx : localCoordinate a.2.1 x.1 = 0 ∨ localCoordinate a.2.2 x.2 = 0) :
    boundedCovariantTiledPotentialValue G U ν hν P a x = 0 := by
  apply (localPotential U ν hν (boundedCovariantCellFaceData G U a x) P).2
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (Or.inr (Or.inl hx))

lemma boundedCovariantTiledPotentialValue_cellVertexPoint
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (v : Rect.Vertex U) :
    boundedCovariantTiledPotentialValue G U ν hν P a (cellVertexPoint U a.2 v) =
      (localPotential U ν hν (boundedCovariantCellFaceData G U a 0) P).1 v := by
  by_cases hv : v.1.val = 0 ∨ v.1.val = U.m ∨ v.2.val = 0 ∨ v.2.val = U.n
  · have hc := localCoordinate_cellVertexPoint U a.2 v
    have hz : localCoordinate a.2.1 (cellVertexPoint U a.2 v).1 = 0 ∨
        localCoordinate a.2.2 (cellVertexPoint U a.2 v).2 = 0 := by
      rcases hv with h | h | h | h
      · left; simp [h] at hc ⊢; exact hc.1
      · left; simp [h] at hc ⊢; exact hc.1
      · right; simp [h] at hc ⊢; exact hc.2
      · right; simp [h] at hc ⊢; exact hc.2
    rw [boundedCovariantTiledPotentialValue_eq_zero_of_boundary G U ν hν P a _ hz]
    exact ((localPotential U ν hν (boundedCovariantCellFaceData G U a 0) P).2 v hv).symm
  · have hv1 : v.1.val < U.m := by
      push Not at hv
      omega
    have hv2 : v.2.val < U.n := by
      push Not at hv
      omega
    have ha := cellAnchor_cellVertexPoint_of_interior U a.2 v hv1 hv2
    have hv' := gridVertex_cellVertexPoint_of_interior U a.2 v hv1 hv2
    unfold boundedCovariantTiledPotentialValue boundedCovariantCellFaceData cellFaceData
    rw [ha, hv']

/-- The full minimizing field induced by bounded covariant data. -/
def boundedCovariantTiledMinimizingValue
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  tiledGradientData U ν hν P (G.toFun a.1) i a.2 x

lemma boundedCovariantTiledMinimizingValue_translate
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (z x : Lattice) (a : Environment × GridOffset U) :
    boundedCovariantTiledMinimizingValue G U ν hν P i (jointTranslate U z a) (x - z) =
      boundedCovariantTiledMinimizingValue G U ν hν P i a x := by
  have hoffset : (jointTranslate U z a).2 = a.2 - offsetCast U z := by
    rcases a with ⟨ω, θ⟩
    rfl
  have hdata : cellFaceData U (a.2 - offsetCast U z) (x - z)
      (G.toFun (translate z a.1)) = boundedCovariantCellFaceData G U a x := by
    exact boundedCovariantCellFaceData_translate G U z x a
  unfold boundedCovariantTiledMinimizingValue
  rw [show (jointTranslate U z a).1 = translate z a.1 from rfl, hoffset]
  fin_cases i
  · change tiledGradientData U ν hν P (G.toFun (translate z a.1)) 0
      (a.2 - offsetCast U z) (x - z) = tiledGradientData U ν hν P (G.toFun a.1) 0 a.2 x
    rw [tiledGradientData_horizontal_current, tiledGradientData_horizontal_current,
      gridHEdge_translate]
    exact congrArg (fun g => localGradient U ν hν g P
      (Sum.inl (gridHEdge U a.2 x))) hdata
  · change tiledGradientData U ν hν P (G.toFun (translate z a.1)) 1
      (a.2 - offsetCast U z) (x - z) = tiledGradientData U ν hν P (G.toFun a.1) 1 a.2 x
    rw [tiledGradientData_vertical_current, tiledGradientData_vertical_current,
      gridVEdge_translate]
    exact congrArg (fun g => localGradient U ν hν g P
      (Sum.inr (gridVEdge U a.2 x))) hdata

/-- The tiled potential's forward gradient. -/
def boundedCovariantTiledGradientValue
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  boundedCovariantTiledPotentialValue G U ν hν P a (x + step i) -
    boundedCovariantTiledPotentialValue G U ν hν P a x

lemma boundedCovariantTiledGradientValue_translate
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (z x : Lattice) (a : Environment × GridOffset U) :
    boundedCovariantTiledGradientValue G U ν hν P i (jointTranslate U z a) (x - z) =
      boundedCovariantTiledGradientValue G U ν hν P i a x := by
  unfold boundedCovariantTiledGradientValue
  have hi := boundedCovariantTiledPotentialValue_translate G U ν hν P z (x + step i) a
  have hx := boundedCovariantTiledPotentialValue_translate G U ν hν P z x a
  have hp : x - z + step i = x + step i - z := by abel
  rw [hp, hi, hx]

lemma boundedCovariantTiledGradient_cellHEdgePoint
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (e : Rect.HEdge U) :
    boundedCovariantTiledGradientValue G U ν hν P 0 a (cellHEdgePoint U a.2 e) =
      Rect.gradient U (localPotential U ν hν
        (boundedCovariantCellFaceData G U a 0) P).1 (Sum.inl e) := by
  change boundedCovariantTiledPotentialValue G U ν hν P a
    (cellHEdgePoint U a.2 e + step 0) - _ = _
  rw [cellHEdgePoint_add_step]
  unfold cellHEdgePoint
  rw [boundedCovariantTiledPotentialValue_cellVertexPoint,
    boundedCovariantTiledPotentialValue_cellVertexPoint]
  rfl

lemma boundedCovariantTiledGradient_cellVEdgePoint
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (e : Rect.VEdge U) :
    boundedCovariantTiledGradientValue G U ν hν P 1 a (cellVEdgePoint U a.2 e) =
      Rect.gradient U (localPotential U ν hν
        (boundedCovariantCellFaceData G U a 0) P).1 (Sum.inr e) := by
  change boundedCovariantTiledPotentialValue G U ν hν P a
    (cellVEdgePoint U a.2 e + step 1) - _ = _
  rw [cellVEdgePoint_add_step]
  unfold cellVEdgePoint
  rw [boundedCovariantTiledPotentialValue_cellVertexPoint,
    boundedCovariantTiledPotentialValue_cellVertexPoint]
  rfl

lemma boundedCovariantTiledMinimizingValue_zero_eq_datum_add_gradient
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (a : Environment × GridOffset U) :
    boundedCovariantTiledMinimizingValue G U ν hν P i a 0 =
      (WithLp.fst P).ofLp i + boundedCovariantTiledGradientValue G U ν hν P i a 0 := by
  fin_cases i
  · change tiledGradientData U ν hν P (G.toFun a.1) 0 a.2 0 = _
    rw [tiledGradientData_horizontal_current]
    let e := gridHEdge U a.2 0
    have hpot := boundedCovariantTiledGradient_cellHEdgePoint G U ν hν P a e
    have he : cellHEdgePoint U a.2 e = 0 := cellHEdgePoint_gridHEdge_zero U a.2
    rw [he] at hpot
    change cellGradientData U ν hν P (G.toFun a.1) a.2 0 (Sum.inl e) =
      (WithLp.fst P).ofLp 0 + boundedCovariantTiledGradientValue G U ν hν P 0 a 0
    rw [hpot]
    exact congrFun (gradient_localPotential U ν hν
      (boundedCovariantCellFaceData G U a 0) P) (Sum.inl e)
  · change tiledGradientData U ν hν P (G.toFun a.1) 1 a.2 0 = _
    rw [tiledGradientData_vertical_current]
    let e := gridVEdge U a.2 0
    have hpot := boundedCovariantTiledGradient_cellVEdgePoint G U ν hν P a e
    have he : cellVEdgePoint U a.2 e = 0 := cellVEdgePoint_gridVEdge_zero U a.2
    rw [he] at hpot
    change cellGradientData U ν hν P (G.toFun a.1) a.2 0 (Sum.inr e) =
      (WithLp.fst P).ofLp 1 + boundedCovariantTiledGradientValue G U ν hν P 1 a 0
    rw [hpot]
    exact congrFun (gradient_localPotential U ν hν
      (boundedCovariantCellFaceData G U a 0) P) (Sum.inr e)

 theorem boundedCovariantTiledMinimizingValue_eq_datum_add_gradient
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (a : Environment × GridOffset U) (x : Lattice) :
    boundedCovariantTiledMinimizingValue G U ν hν P i a x =
      (WithLp.fst P).ofLp i + boundedCovariantTiledGradientValue G U ν hν P i a x := by
  have h := boundedCovariantTiledMinimizingValue_zero_eq_datum_add_gradient
    G U ν hν P i (jointTranslate U x a)
  have hF := boundedCovariantTiledMinimizingValue_translate G U ν hν P i x x a
  have hg := boundedCovariantTiledGradientValue_translate G U ν hν P i x x a
  simp only [sub_self] at hF hg
  rw [hF, hg] at h
  exact h

lemma boundedCovariantTiledMinimizing_cellHEdgePoint
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (e : Rect.HEdge U) :
    boundedCovariantTiledMinimizingValue G U ν hν P 0 a (cellHEdgePoint U a.2 e) =
      localGradient U ν hν (boundedCovariantCellFaceData G U a 0) P (Sum.inl e) := by
  rw [boundedCovariantTiledMinimizingValue_eq_datum_add_gradient,
    boundedCovariantTiledGradient_cellHEdgePoint]
  change _ = WithLp.fst (localPrimalMinimizer U ν hν
    (boundedCovariantCellFaceData G U a 0) P) (Sum.inl e)
  rw [gradient_localPotential]
  rfl

lemma boundedCovariantTiledMinimizing_cellVEdgePoint
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (e : Rect.VEdge U) :
    boundedCovariantTiledMinimizingValue G U ν hν P 1 a (cellVEdgePoint U a.2 e) =
      localGradient U ν hν (boundedCovariantCellFaceData G U a 0) P (Sum.inr e) := by
  rw [boundedCovariantTiledMinimizingValue_eq_datum_add_gradient,
    boundedCovariantTiledGradient_cellVEdgePoint]
  change _ = WithLp.fst (localPrimalMinimizer U ν hν
    (boundedCovariantCellFaceData G U a 0) P) (Sum.inr e)
  rw [gradient_localPotential]
  rfl


lemma measurable_boundedCovariantTiledMinimizingValue
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (x : Lattice) :
    Measurable (fun a : Environment × GridOffset U =>
      boundedCovariantTiledMinimizingValue G U ν hν P i a x) := by
  rw [show (fun a : Environment × GridOffset U =>
      boundedCovariantTiledMinimizingValue G U ν hν P i a x) =
      (fun a => (WithLp.fst P).ofLp i +
        boundedCovariantTiledPotentialValue G U ν hν P a (x + step i) -
        boundedCovariantTiledPotentialValue G U ν hν P a x) by
    funext a
    rw [boundedCovariantTiledMinimizingValue_eq_datum_add_gradient]
    unfold boundedCovariantTiledGradientValue
    ring]
  exact (measurable_const.add
    (measurable_boundedCovariantTiledPotentialValue G U ν hν P (x + step i))).sub
      (measurable_boundedCovariantTiledPotentialValue G U ν hν P x)

private lemma single_fourth_le_two_mul_area_fourthEnergy
    (U : Rect) (F : Rect.EdgeField U) (e : Rect.Edge U) :
    F e ^ 4 ≤ 2 * Rect.area U * Rect.fourthEnergy U F := by
  have hw : (1 / 2 : ℝ) * F e ^ 4 ≤
      Rect.horizontalFourthEnergy U F + Rect.verticalFourthEnergy U F := by
    cases e with
    | inl e =>
      calc
        (1 / 2 : ℝ) * F (Sum.inl e) ^ 4 ≤
            Rect.coordWeight U.n e.2 * F (Sum.inl e) ^ 4 := by
          exact mul_le_mul_of_nonneg_right (Rect.coordWeight_half_le e.2) (by positivity)
        _ ≤ Rect.horizontalFourthEnergy U F := by
          unfold Rect.horizontalFourthEnergy
          exact Finset.single_le_sum
            (f := fun k : Rect.HEdge U => Rect.coordWeight U.n k.2 * F (Sum.inl k) ^ 4)
            (fun k _hk => mul_nonneg (Rect.coordWeight_pos _).le (by positivity)) (Finset.mem_univ e)
        _ ≤ Rect.horizontalFourthEnergy U F + Rect.verticalFourthEnergy U F := by
          exact le_add_of_nonneg_right (Rect.verticalFourthEnergy_nonneg U F)
    | inr e =>
      calc
        (1 / 2 : ℝ) * F (Sum.inr e) ^ 4 ≤
            Rect.coordWeight U.m e.1 * F (Sum.inr e) ^ 4 := by
          exact mul_le_mul_of_nonneg_right (Rect.coordWeight_half_le e.1) (by positivity)
        _ ≤ Rect.verticalFourthEnergy U F := by
          unfold Rect.verticalFourthEnergy
          exact Finset.single_le_sum
            (f := fun k : Rect.VEdge U => Rect.coordWeight U.m k.1 * F (Sum.inr k) ^ 4)
            (fun k _hk => mul_nonneg (Rect.coordWeight_pos _).le (by positivity)) (Finset.mem_univ e)
        _ ≤ Rect.horizontalFourthEnergy U F + Rect.verticalFourthEnergy U F := by
          exact le_add_of_nonneg_left (Rect.horizontalFourthEnergy_nonneg U F)
  have hA := Rect.area_pos U
  have hinv : (1 / 2 : ℝ) * F e ^ 4 ≤
      Rect.area U * Rect.fourthEnergy U F := by
    calc
      (1 / 2 : ℝ) * F e ^ 4 ≤
          Rect.horizontalFourthEnergy U F + Rect.verticalFourthEnergy U F := hw
      _ = Rect.area U * Rect.fourthEnergy U F := by
        unfold Rect.fourthEnergy
        field_simp [hA.ne']
  nlinarith

lemma integrable_boundedCovariantTiledMinimizingValue_zero_four
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (hE : Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0) P)) (jointLaw D U)) :
    Integrable (fun a : Environment × GridOffset U =>
      boundedCovariantTiledMinimizingValue G U ν hν P i a 0 ^ 4) (jointLaw D U) := by
  have hm := (measurable_boundedCovariantTiledMinimizingValue G U ν hν P i 0).pow_const 4
  have hmajor : Integrable (fun a : Environment × GridOffset U =>
      2 * Rect.area U * Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0) P)) (jointLaw D U) := hE.const_mul _
  apply hmajor.mono' hm.aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_of_nonneg (by positivity)]
  fin_cases i
  · let e := gridHEdge U a.2 0
    have he : cellHEdgePoint U a.2 e = 0 := cellHEdgePoint_gridHEdge_zero U a.2
    have hrep : boundedCovariantTiledMinimizingValue G U ν hν P 0 a 0 =
        localGradient U ν hν (boundedCovariantCellFaceData G U a 0) P (Sum.inl e) := by
      have h := boundedCovariantTiledMinimizing_cellHEdgePoint G U ν hν P a e
      rw [he] at h
      exact h
    change boundedCovariantTiledMinimizingValue G U ν hν P 0 a 0 ^ 4 ≤ _
    rw [hrep]
    exact single_fourth_le_two_mul_area_fourthEnergy U _ (Sum.inl e)
  · let e := gridVEdge U a.2 0
    have he : cellVEdgePoint U a.2 e = 0 := cellVEdgePoint_gridVEdge_zero U a.2
    have hrep : boundedCovariantTiledMinimizingValue G U ν hν P 1 a 0 =
        localGradient U ν hν (boundedCovariantCellFaceData G U a 0) P (Sum.inr e) := by
      have h := boundedCovariantTiledMinimizing_cellVEdgePoint G U ν hν P a e
      rw [he] at h
      exact h
    change boundedCovariantTiledMinimizingValue G U ν hν P 1 a 0 ^ 4 ≤ _
    rw [hrep]
    exact single_fourth_le_two_mul_area_fourthEnergy U _ (Sum.inr e)

lemma integrable_boundedCovariantTiledMinimizingValue_four
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (hE : Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0) P)) (jointLaw D U)) (x : Lattice) :
    Integrable (fun a : Environment × GridOffset U =>
      boundedCovariantTiledMinimizingValue G U ν hν P i a x ^ 4) (jointLaw D U) := by
  have hzero := integrable_boundedCovariantTiledMinimizingValue_zero_four D G U ν hν P i hE
  have hm := measurePreserving_jointTranslate D U x
  have hmeas := (measurable_boundedCovariantTiledMinimizingValue G U ν hν P i 0).pow_const 4
  have hcomp : Integrable ((fun a : Environment × GridOffset U =>
      boundedCovariantTiledMinimizingValue G U ν hν P i a 0 ^ 4) ∘
      jointTranslate U x) (jointLaw D U) := (hm.integrable_comp hmeas.aestronglyMeasurable).2 hzero
  apply hcomp.congr
  filter_upwards with a
  change boundedCovariantTiledMinimizingValue G U ν hν P i (jointTranslate U x a) 0 ^ 4 = _
  rw [← sub_self x]
  exact congrArg (· ^ 4) (boundedCovariantTiledMinimizingValue_translate G U ν hν P i x x a)

lemma integrable_boundedCovariantTiledMinimizingValue_atPoints_four
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (hE : Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0) P)) (jointLaw D U))
    (X : GridOffset U → Lattice) :
    Integrable (fun a : Environment × GridOffset U =>
      boundedCovariantTiledMinimizingValue G U ν hν P i a (X a.2) ^ 4) (jointLaw D U) := by
  classical
  have heq : (fun a : Environment × GridOffset U =>
      boundedCovariantTiledMinimizingValue G U ν hν P i a (X a.2) ^ 4) =
      (fun a => ∑ θ : GridOffset U, {b : Environment × GridOffset U | b.2 = θ}.indicator
        (fun b => boundedCovariantTiledMinimizingValue G U ν hν P i b (X θ) ^ 4) a) := by
    funext a
    simp [Set.indicator]
  rw [heq]
  apply integrable_finsetSum
  intro θ _hθ
  apply Integrable.indicator
    (integrable_boundedCovariantTiledMinimizingValue_four D G U ν hν P i hE (X θ))
  exact (measurableSet_singleton θ).preimage measurable_snd

/-- Normalized horizontal bond form for an arbitrary covariant joint observable. -/
private def covariantCellHEdgeForm (U : Rect)
    (A : (Environment × GridOffset U) → Lattice → ℝ)
    (a : Environment × GridOffset U) : ℝ :=
  (Rect.area U)⁻¹ * ∑ e : Rect.HEdge U,
    Rect.coordWeight U.n e.2 * A a (cellHEdgePoint U a.2 e)

private def covariantCellVEdgeForm (U : Rect)
    (A : (Environment × GridOffset U) → Lattice → ℝ)
    (a : Environment × GridOffset U) : ℝ :=
  (Rect.area U)⁻¹ * ∑ e : Rect.VEdge U,
    Rect.coordWeight U.m e.1 * A a (cellVEdgePoint U a.2 e)

private lemma integral_covariant_atPoints
    (D : StationaryModel) (U : Rect)
    (A : (Environment × GridOffset U) → Lattice → ℝ)
    (hA : ∀ z a x, A (jointTranslate U z a) (x - z) = A a x)
    (X : GridOffset U → Lattice) (r : GridOffset U)
    (hr : ∀ θ, θ - offsetCast U (X θ) = r)
    (hInt : Integrable (fun a => A a (X a.2)) (jointLaw D U)) :
    (∫ a, A a (X a.2) ∂jointLaw D U) = ∫ ω, A (ω, r) 0 ∂D.π := by
  rw [integral_prod_symm _ hInt]
  have hi (θ : GridOffset U) :
      (∫ ω, A (ω, θ) (X θ) ∂D.π) = ∫ ω, A (ω, r) 0 ∂D.π := by
    calc
      (∫ ω, A (ω, θ) (X θ) ∂D.π) = ∫ ω, A (translate (X θ) ω, r) 0 ∂D.π := by
        apply integral_congr_ae
        filter_upwards with ω
        rw [← hA (X θ) (ω, θ) (X θ)]
        simp only [sub_self, jointTranslate]
        rw [hr]
      _ = _ := by
        change (∫ x, (fun η : Environment => A (η, r) 0)
          ((translateEquiv (X θ)) x) ∂D.π) = _
        exact MeasurePreserving.integral_comp' (G := ℝ)
          (f := translateEquiv (X θ)) (D.stationary _) (fun η : Environment => A (η, r) 0)
  change (∫ θ, ∫ ω, A (ω, θ) (X θ) ∂D.π ∂offsetLaw U) = _
  rw [integral_congr_ae (ae_of_all _ hi), integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]

private lemma integral_covariantCellHEdgeForm
    (D : StationaryModel) (U : Rect)
    (A : (Environment × GridOffset U) → Lattice → ℝ)
    (hA : ∀ z a x, A (jointTranslate U z a) (x - z) = A a x)
    (hInt : ∀ X : GridOffset U → Lattice,
      Integrable (fun a => A a (X a.2)) (jointLaw D U)) :
    (∫ a, covariantCellHEdgeForm U A a ∂jointLaw D U) = ∫ a, A a 0 ∂jointLaw D U := by
  unfold covariantCellHEdgeForm
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_const_mul]
    have he (e : Rect.HEdge U) :
        (∫ a, A a (cellHEdgePoint U a.2 e) ∂jointLaw D U) =
          ∫ ω, A (ω, FiniteRangeJointField.vertexResidue U (e.1.castSucc, e.2)) 0 ∂D.π :=
      integral_covariant_atPoints D U A hA _ _ (FiniteRangeJointField.hpoint_offset_residue U · e)
        (hInt (fun θ => cellHEdgePoint U θ e))
    simp_rw [he]
    rw [integral_prod_symm _ (hInt (fun _ => 0)), integral_offset_eq_area_inv_sum]
    congr 1
    let Φ : GridOffset U → ℝ := fun θ => ∫ ω, A (ω, θ) 0 ∂D.π
    change (∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
      Φ (FiniteRangeJointField.vertexResidue U (e.1.castSucc, e.2))) = ∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (r, s)
    calc
      (∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
          Φ (FiniteRangeJointField.vertexResidue U (e.1.castSucc, e.2))) =
          ∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (-r, -s) := FiniteRangeJointField.sum_hWeight_residue U Φ
      _ = ∑ θ : GridOffset U, Φ (-θ) :=
        (Fintype.sum_prod_type (fun θ : GridOffset U => Φ (-θ))).symm
      _ = ∑ θ : GridOffset U, Φ θ := Equiv.sum_comp (Equiv.neg (GridOffset U)) Φ
      _ = _ := Fintype.sum_prod_type Φ
  · intro e _he
    exact (hInt (fun θ => cellHEdgePoint U θ e)).const_mul _

private lemma integral_covariantCellVEdgeForm
    (D : StationaryModel) (U : Rect)
    (A : (Environment × GridOffset U) → Lattice → ℝ)
    (hA : ∀ z a x, A (jointTranslate U z a) (x - z) = A a x)
    (hInt : ∀ X : GridOffset U → Lattice,
      Integrable (fun a => A a (X a.2)) (jointLaw D U)) :
    (∫ a, covariantCellVEdgeForm U A a ∂jointLaw D U) = ∫ a, A a 0 ∂jointLaw D U := by
  unfold covariantCellVEdgeForm
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_const_mul]
    have he (e : Rect.VEdge U) :
        (∫ a, A a (cellVEdgePoint U a.2 e) ∂jointLaw D U) =
          ∫ ω, A (ω, FiniteRangeJointField.vertexResidue U (e.1, e.2.castSucc)) 0 ∂D.π :=
      integral_covariant_atPoints D U A hA _ _ (FiniteRangeJointField.vpoint_offset_residue U · e)
        (hInt (fun θ => cellVEdgePoint U θ e))
    simp_rw [he]
    rw [integral_prod_symm _ (hInt (fun _ => 0)), integral_offset_eq_area_inv_sum]
    congr 1
    let Φ : GridOffset U → ℝ := fun θ => ∫ ω, A (ω, θ) 0 ∂D.π
    change (∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
      Φ (FiniteRangeJointField.vertexResidue U (e.1, e.2.castSucc))) = ∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (r, s)
    calc
      (∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
          Φ (FiniteRangeJointField.vertexResidue U (e.1, e.2.castSucc))) =
          ∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (-r, -s) := FiniteRangeJointField.sum_vWeight_residue U Φ
      _ = ∑ θ : GridOffset U, Φ (-θ) :=
        (Fintype.sum_prod_type (fun θ : GridOffset U => Φ (-θ))).symm
      _ = ∑ θ : GridOffset U, Φ θ := Equiv.sum_comp (Equiv.neg (GridOffset U)) Φ
      _ = _ := Fintype.sum_prod_type Φ
  · intro e _he
    exact (hInt (fun θ => cellVEdgePoint U θ e)).const_mul _


noncomputable def boundedCovariantOriginFourthMoment
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) : ℝ :=
  ∫ a, boundedCovariantTiledMinimizingValue G U ν hν P i a 0 ^ 4 ∂jointLaw D U

noncomputable def boundedCovariantLocalMinimizingFourthCellMoment
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : ℝ :=
  ∫ a, Rect.fourthEnergy U (localGradient U ν hν
    (boundedCovariantCellFaceData G U a 0) P) ∂jointLaw D U

private lemma boundedCovariantFourthEnergy_eq_covariantEdgeForms
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) :
    Rect.fourthEnergy U (localGradient U ν hν
      (boundedCovariantCellFaceData G U a 0) P) =
      covariantCellHEdgeForm U (fun b x =>
        boundedCovariantTiledMinimizingValue G U ν hν P 0 b x ^ 4) a +
      covariantCellVEdgeForm U (fun b x =>
        boundedCovariantTiledMinimizingValue G U ν hν P 1 b x ^ 4) a := by
  have hH : covariantCellHEdgeForm U (fun b x =>
      boundedCovariantTiledMinimizingValue G U ν hν P 0 b x ^ 4) a =
      (Rect.area U)⁻¹ * Rect.horizontalFourthEnergy U
        (localGradient U ν hν (boundedCovariantCellFaceData G U a 0) P) := by
    unfold covariantCellHEdgeForm Rect.horizontalFourthEnergy
    congr 1
    apply Finset.sum_congr rfl
    intro e _he
    change Rect.coordWeight U.n e.2 *
      boundedCovariantTiledMinimizingValue G U ν hν P 0 a (cellHEdgePoint U a.2 e) ^ 4 = _
    rw [boundedCovariantTiledMinimizing_cellHEdgePoint]
  have hV : covariantCellVEdgeForm U (fun b x =>
      boundedCovariantTiledMinimizingValue G U ν hν P 1 b x ^ 4) a =
      (Rect.area U)⁻¹ * Rect.verticalFourthEnergy U
        (localGradient U ν hν (boundedCovariantCellFaceData G U a 0) P) := by
    unfold covariantCellVEdgeForm Rect.verticalFourthEnergy
    congr 1
    apply Finset.sum_congr rfl
    intro e _he
    change Rect.coordWeight U.m e.1 *
      boundedCovariantTiledMinimizingValue G U ν hν P 1 a (cellVEdgePoint U a.2 e) ^ 4 = _
    rw [boundedCovariantTiledMinimizing_cellVEdgePoint]
  rw [hH, hV]
  unfold Rect.fourthEnergy
  ring

 theorem integrable_fourthEnergy_boundedCovariant_edgeForms
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (hE : Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0) P)) (jointLaw D U)) :
    Integrable (fun a => covariantCellHEdgeForm U (fun b x =>
      boundedCovariantTiledMinimizingValue G U ν hν P 0 b x ^ 4) a) (jointLaw D U) ∧
    Integrable (fun a => covariantCellVEdgeForm U (fun b x =>
      boundedCovariantTiledMinimizingValue G U ν hν P 1 b x ^ 4) a) (jointLaw D U) := by
  constructor
  · unfold covariantCellHEdgeForm
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro e _he
    exact (integrable_boundedCovariantTiledMinimizingValue_atPoints_four
      D G U ν hν P 0 hE (fun θ => cellHEdgePoint U θ e)).const_mul _
  · unfold covariantCellVEdgeForm
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro e _he
    exact (integrable_boundedCovariantTiledMinimizingValue_atPoints_four
      D G U ν hν P 1 hE (fun θ => cellVEdgePoint U θ e)).const_mul _

/-- Exact offset averaging for the bounded-covariant cell fourth energy. -/
theorem integral_boundedCovariantLocalMinimizing_fourthEnergy
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (hE : Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0) P)) (jointLaw D U)) :
    boundedCovariantLocalMinimizingFourthCellMoment D G U ν hν P =
      boundedCovariantOriginFourthMoment D G U ν hν P 0 +
      boundedCovariantOriginFourthMoment D G U ν hν P 1 := by
  have hA (i : Axis) (z : Lattice) (a : Environment × GridOffset U) (x : Lattice) :
      boundedCovariantTiledMinimizingValue G U ν hν P i (jointTranslate U z a) (x - z) ^ 4 =
        boundedCovariantTiledMinimizingValue G U ν hν P i a x ^ 4 := by
    rw [boundedCovariantTiledMinimizingValue_translate]
  rcases integrable_fourthEnergy_boundedCovariant_edgeForms D G U ν hν P hE with ⟨hH, hV⟩
  unfold boundedCovariantLocalMinimizingFourthCellMoment boundedCovariantOriginFourthMoment
  calc
    _ = ∫ a, (covariantCellHEdgeForm U (fun b x =>
        boundedCovariantTiledMinimizingValue G U ν hν P 0 b x ^ 4) a +
        covariantCellVEdgeForm U (fun b x =>
          boundedCovariantTiledMinimizingValue G U ν hν P 1 b x ^ 4) a) ∂jointLaw D U := by
      apply integral_congr_ae
      exact ae_of_all _ (boundedCovariantFourthEnergy_eq_covariantEdgeForms G U ν hν P)
    _ = _ := by
      rw [integral_add hH hV,
        integral_covariantCellHEdgeForm D U _ (hA 0)
          (integrable_boundedCovariantTiledMinimizingValue_atPoints_four D G U ν hν P 0 hE),
        integral_covariantCellVEdgeForm D U _ (hA 1)
          (integrable_boundedCovariantTiledMinimizingValue_atPoints_four D G U ν hν P 1 hE)]

/-- One signed scalar component of the bounded-covariant joint jump. -/
def boundedCovariantTiledSignedFieldJump
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (c : Choice) (a : Environment × GridOffset U) : ℝ :=
  tiledJumpSign c * boundedCovariantTiledMinimizingValue G U ν hν P c.1 a (tiledJumpPoint c)

/-- The two-component bounded-covariant joint minimizing-field jump. -/
def boundedCovariantTiledJointFieldJump
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) (c : Choice) (a : Environment × GridOffset U) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (boundedCovariantTiledSignedFieldJump G U ν hν P c a,
    boundedCovariantTiledSignedFieldJump G U ν hν Q c a)

def boundedCovariantTiledJointFieldFourthEnvelope
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) (a : Environment × GridOffset U) : ℝ :=
  ∑ c : Choice, ‖boundedCovariantTiledJointFieldJump G U ν hν P Q c a‖ ^ 4

noncomputable def boundedCovariantTiledJointFieldFourthMoment
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) : ℝ :=
  ∫ a, boundedCovariantTiledJointFieldFourthEnvelope G U ν hν P Q a ∂jointLaw D U

lemma boundedCovariantTiledSignedFieldJump_eq
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (c : Choice) (a : Environment × GridOffset U) :
    boundedCovariantTiledSignedFieldJump G U ν hν P c a =
      tiledJumpSign c * (WithLp.fst P).ofLp c.1 +
        boundedCovariantTiledPotentialValue G U ν hν P a (spatialJump c) -
        boundedCovariantTiledPotentialValue G U ν hν P a 0 := by
  rcases c with ⟨i, b⟩
  cases b <;>
    simp only [boundedCovariantTiledSignedFieldJump, tiledJumpSign, tiledJumpPoint,
      spatialJump, boundedCovariantTiledMinimizingValue_eq_datum_add_gradient,
      boundedCovariantTiledGradientValue, Bool.false_eq_true, ↓reduceIte,
      zero_add, neg_add_cancel] <;> ring

lemma measurable_boundedCovariantTiledSignedFieldJump
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (c : Choice) :
    Measurable (fun a : Environment × GridOffset U =>
      boundedCovariantTiledSignedFieldJump G U ν hν P c a) := by
  exact measurable_const.mul
    (measurable_boundedCovariantTiledMinimizingValue G U ν hν P c.1 (tiledJumpPoint c))

lemma integrable_boundedCovariantTiledSignedFieldJump_four
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (c : Choice)
    (hE : Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0) P)) (jointLaw D U)) :
    Integrable (fun a => boundedCovariantTiledSignedFieldJump G U ν hν P c a ^ 4)
      (jointLaw D U) := by
  have hm := integrable_boundedCovariantTiledMinimizingValue_four
    D G U ν hν P c.1 hE (tiledJumpPoint c)
  have heq : (fun a : Environment × GridOffset U =>
      boundedCovariantTiledSignedFieldJump G U ν hν P c a ^ 4) =
      (fun a => boundedCovariantTiledMinimizingValue G U ν hν P c.1 a (tiledJumpPoint c) ^ 4) := by
    funext a
    unfold boundedCovariantTiledSignedFieldJump
    calc
      (tiledJumpSign c * boundedCovariantTiledMinimizingValue G U ν hν P c.1 a
        (tiledJumpPoint c)) ^ 4 = tiledJumpSign c ^ 4 *
          boundedCovariantTiledMinimizingValue G U ν hν P c.1 a (tiledJumpPoint c) ^ 4 := by ring
      _ = _ := by rw [tiledJumpSign_pow_four, one_mul]
  rw [heq]
  exact hm

lemma norm_boundedCovariantTiledJointFieldJump_pow_four_le
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) (c : Choice) (a : Environment × GridOffset U) :
    ‖boundedCovariantTiledJointFieldJump G U ν hν P Q c a‖ ^ 4 ≤
      2 * (boundedCovariantTiledSignedFieldJump G U ν hν P c a ^ 4 +
        boundedCovariantTiledSignedFieldJump G U ν hν Q c a ^ 4) := by
  rw [show ‖boundedCovariantTiledJointFieldJump G U ν hν P Q c a‖ ^ 4 =
    (‖boundedCovariantTiledJointFieldJump G U ν hν P Q c a‖ ^ 2) ^ 2 by ring,
    WithLp.prod_norm_sq_eq_of_L2]
  change (‖boundedCovariantTiledSignedFieldJump G U ν hν P c a‖ ^ 2 +
    ‖boundedCovariantTiledSignedFieldJump G U ν hν Q c a‖ ^ 2) ^ 2 ≤ _
  have h := sq_nonneg (boundedCovariantTiledSignedFieldJump G U ν hν P c a ^ 2 -
    boundedCovariantTiledSignedFieldJump G U ν hν Q c a ^ 2)
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

lemma measurable_boundedCovariantTiledJointFieldFourthEnvelope
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) :
    Measurable (fun a : Environment × GridOffset U =>
      boundedCovariantTiledJointFieldFourthEnvelope G U ν hν P Q a) := by
  unfold boundedCovariantTiledJointFieldFourthEnvelope
  apply Finset.measurable_sum
  intro c _hc
  exact ((WithLp.measurable_toLp 2 (ℝ × ℝ)).comp
    ((measurable_boundedCovariantTiledSignedFieldJump G U ν hν P c).prodMk
      (measurable_boundedCovariantTiledSignedFieldJump G U ν hν Q c))).norm.pow_const 4

lemma integrable_boundedCovariantTiledJointFieldFourthEnvelope
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2)
    (hEP : Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0) P)) (jointLaw D U))
    (hEQ : Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0) Q)) (jointLaw D U)) :
    Integrable (fun a => boundedCovariantTiledJointFieldFourthEnvelope G U ν hν P Q a)
      (jointLaw D U) := by
  have hmajor : Integrable (fun a : Environment × GridOffset U => ∑ c : Choice,
      2 * (boundedCovariantTiledSignedFieldJump G U ν hν P c a ^ 4 +
        boundedCovariantTiledSignedFieldJump G U ν hν Q c a ^ 4)) (jointLaw D U) := by
    apply integrable_finsetSum
    intro c _hc
    exact ((integrable_boundedCovariantTiledSignedFieldJump_four D G U ν hν P c hEP).add
      (integrable_boundedCovariantTiledSignedFieldJump_four D G U ν hν Q c hEQ)).const_mul 2
  apply hmajor.mono' (measurable_boundedCovariantTiledJointFieldFourthEnvelope G U ν hν P Q).aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_of_nonneg (by unfold boundedCovariantTiledJointFieldFourthEnvelope; positivity)]
  unfold boundedCovariantTiledJointFieldFourthEnvelope
  apply Finset.sum_le_sum
  intro c _hc
  exact norm_boundedCovariantTiledJointFieldJump_pow_four_le G U ν hν P Q c a


lemma integral_boundedCovariantTiledSignedFieldJump_pow_four_eq_origin
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (c : Choice) :
    (∫ a, boundedCovariantTiledSignedFieldJump G U ν hν P c a ^ 4 ∂jointLaw D U) =
      boundedCovariantOriginFourthMoment D G U ν hν P c.1 := by
  rcases c with ⟨i, b⟩
  cases b with
  | false =>
      simp only [boundedCovariantTiledSignedFieldJump, tiledJumpPoint, Bool.false_eq_true,
        ↓reduceIte, mul_pow, tiledJumpSign_pow_four, one_mul]
      simpa only [zero_sub, boundedCovariantOriginFourthMoment] using
        (integral_jointBackward_of_covariant D U
          (fun a x => boundedCovariantTiledMinimizingValue G U ν hν P i a x ^ 4)
          (by
            intro z a x
            rw [boundedCovariantTiledMinimizingValue_translate]) i 0)
  | true =>
      simp only [boundedCovariantTiledSignedFieldJump, tiledJumpPoint, Bool.false_eq_true,
        ↓reduceIte, mul_pow, tiledJumpSign_pow_four, one_mul,
        boundedCovariantOriginFourthMoment]

lemma sum_integral_boundedCovariantTiledSignedFieldJump_pow_four
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∑ c : Choice, ∫ a, boundedCovariantTiledSignedFieldJump G U ν hν P c a ^ 4
      ∂jointLaw D U) =
      2 * (boundedCovariantOriginFourthMoment D G U ν hν P 0 +
        boundedCovariantOriginFourthMoment D G U ν hν P 1) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, integral_boundedCovariantTiledSignedFieldJump_pow_four_eq_origin]
  simp only [Fin.sum_univ_two]
  ring

/-- Joint-envelope bound by the four scalar origin moments. -/
theorem boundedCovariantTiledJointFieldFourthMoment_le_four_origin
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2)
    (hEP : Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0) P)) (jointLaw D U))
    (hEQ : Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0) Q)) (jointLaw D U)) :
    boundedCovariantTiledJointFieldFourthMoment D G U ν hν P Q ≤
      4 * (boundedCovariantOriginFourthMoment D G U ν hν P 0 +
        boundedCovariantOriginFourthMoment D G U ν hν P 1 +
        boundedCovariantOriginFourthMoment D G U ν hν Q 0 +
        boundedCovariantOriginFourthMoment D G U ν hν Q 1) := by
  have hmajor : Integrable (fun a : Environment × GridOffset U => ∑ c : Choice,
      2 * (boundedCovariantTiledSignedFieldJump G U ν hν P c a ^ 4 +
        boundedCovariantTiledSignedFieldJump G U ν hν Q c a ^ 4)) (jointLaw D U) := by
    apply integrable_finsetSum
    intro c _hc
    exact ((integrable_boundedCovariantTiledSignedFieldJump_four D G U ν hν P c hEP).add
      (integrable_boundedCovariantTiledSignedFieldJump_four D G U ν hν Q c hEQ)).const_mul 2
  unfold boundedCovariantTiledJointFieldFourthMoment
  calc
    (∫ a, boundedCovariantTiledJointFieldFourthEnvelope G U ν hν P Q a ∂jointLaw D U) ≤
        ∫ a, ∑ c : Choice, 2 * (boundedCovariantTiledSignedFieldJump G U ν hν P c a ^ 4 +
          boundedCovariantTiledSignedFieldJump G U ν hν Q c a ^ 4) ∂jointLaw D U := by
      apply integral_mono (integrable_boundedCovariantTiledJointFieldFourthEnvelope
        D G U ν hν P Q hEP hEQ) hmajor
      intro a
      unfold boundedCovariantTiledJointFieldFourthEnvelope
      apply Finset.sum_le_sum
      intro c _hc
      exact norm_boundedCovariantTiledJointFieldJump_pow_four_le G U ν hν P Q c a
    _ = ∑ c : Choice, ∫ a, 2 * (boundedCovariantTiledSignedFieldJump G U ν hν P c a ^ 4 +
          boundedCovariantTiledSignedFieldJump G U ν hν Q c a ^ 4) ∂jointLaw D U := by
      apply integral_finsetSum
      intro c _hc
      exact ((integrable_boundedCovariantTiledSignedFieldJump_four D G U ν hν P c hEP).add
        (integrable_boundedCovariantTiledSignedFieldJump_four D G U ν hν Q c hEQ)).const_mul 2
    _ = 4 * (boundedCovariantOriginFourthMoment D G U ν hν P 0 +
          boundedCovariantOriginFourthMoment D G U ν hν P 1 +
          boundedCovariantOriginFourthMoment D G U ν hν Q 0 +
          boundedCovariantOriginFourthMoment D G U ν hν Q 1) := by
      simp_rw [integral_const_mul, integral_add
        (integrable_boundedCovariantTiledSignedFieldJump_four D G U ν hν P _ hEP)
        (integrable_boundedCovariantTiledSignedFieldJump_four D G U ν hν Q _ hEQ), mul_add,
        Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_integral_boundedCovariantTiledSignedFieldJump_pow_four]
      ring

/-- Real offset marginal of the bounded-covariant tiled potential. -/
def boundedCovariantEnvironmentMarginalTrialValue
    (_D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (ω : Environment) : ℝ :=
  ∫ θ, boundedCovariantTiledPotentialValue G U ν hν P (ω, θ) 0 ∂offsetLaw U

lemma measurable_boundedCovariantEnvironmentMarginalTrialValue
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Measurable (boundedCovariantEnvironmentMarginalTrialValue D G U ν hν P) := by
  let f : Environment × GridOffset U → ℝ := fun a =>
    boundedCovariantTiledPotentialValue G U ν hν P a 0
  have hf : Measurable f := measurable_boundedCovariantTiledPotentialValue_zero G U ν hν P
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := offsetLaw U)).measurable

lemma boundedCovariantEnvironmentMarginalTrialValue_translate_eq_integral
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (z : Lattice) (ω : Environment) :
    boundedCovariantEnvironmentMarginalTrialValue D G U ν hν P (translate z ω) =
      ∫ θ, boundedCovariantTiledPotentialValue G U ν hν P (ω, θ) z ∂offsetLaw U := by
  let f : GridOffset U → ℝ := fun θ =>
    boundedCovariantTiledPotentialValue G U ν hν P (translate z ω, θ) 0
  have hmp := measurePreserving_offset_sub U (offsetCast U z)
  have hi := hmp.integral_comp' (f := MeasurableEquiv.subRight (offsetCast U z)) f
  have hpoint (θ : GridOffset U) :
      f (θ - offsetCast U z) = boundedCovariantTiledPotentialValue G U ν hν P (ω, θ) z := by
    have h := boundedCovariantTiledPotentialValue_translate G U ν hν P z z (ω, θ)
    simpa only [f, jointTranslate, sub_self] using h
  change (∫ θ, f θ ∂offsetLaw U) = _
  change (∫ θ, f (θ - offsetCast U z) ∂offsetLaw U) = ∫ θ, f θ ∂offsetLaw U at hi
  simp_rw [hpoint] at hi
  exact hi.symm

/-- Real two-component bounded-covariant environment-marginal corrector. -/
def boundedCovariantTiledTrialVector
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2)
    (ω : Environment) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (boundedCovariantEnvironmentMarginalTrialValue D G U ν hν P ω,
    boundedCovariantEnvironmentMarginalTrialValue D G U ν hν Q ω)

lemma measurable_boundedCovariantTiledTrialVector
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    Measurable (boundedCovariantTiledTrialVector D G U ν hν P Q) := by
  unfold boundedCovariantTiledTrialVector
  exact (WithLp.measurable_toLp 2 (ℝ × ℝ)).comp
    ((measurable_boundedCovariantEnvironmentMarginalTrialValue D G U ν hν P).prodMk
      (measurable_boundedCovariantEnvironmentMarginalTrialValue D G U ν hν Q))

lemma integral_boundedCovariantTiledSignedFieldJump
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (c : Choice) (ω : Environment) :
    (∫ θ, boundedCovariantTiledSignedFieldJump G U ν hν P c (ω, θ) ∂offsetLaw U) =
      tiledJumpSign c * (WithLp.fst P).ofLp c.1 +
        boundedCovariantEnvironmentMarginalTrialValue D G U ν hν P
          (translate (spatialJump c) ω) -
        boundedCovariantEnvironmentMarginalTrialValue D G U ν hν P ω := by
  simp_rw [boundedCovariantTiledSignedFieldJump_eq G U ν hν P]
  rw [integral_sub (Integrable.of_finite.add Integrable.of_finite) Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const]
  rw [← boundedCovariantEnvironmentMarginalTrialValue_translate_eq_integral D G U ν hν P]
  simp only [boundedCovariantEnvironmentMarginalTrialValue, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul]

 theorem fullFieldJump_boundedCovariantTiledTrialVector_coordinateDatum_eq_integral
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2))
    (ω : Environment) (c : Choice) :
    fullFieldJump (boundedCovariantTiledTrialVector D G U ν hν
      (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) ω c =
      ∫ θ, boundedCovariantTiledJointFieldJump G U ν hν
        (coordinateDatum 0 qP) (coordinateDatum 1 qQ) c (ω, θ) ∂offsetLaw U := by
  rw [WithLp.ext_iff, ofLp_integral _ Integrable.of_finite]
  simp only [fullFieldJump, boundedCovariantTiledTrialVector,
    boundedCovariantTiledJointFieldJump, euclideanEmbed,
    WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_toLp]
  rw [integral_pair Integrable.of_finite Integrable.of_finite]
  apply Prod.ext
  · change (((spatialJump c).1 : ℝ) + _ - _) = _
    rw [integral_boundedCovariantTiledSignedFieldJump D G U ν hν (coordinateDatum 0 qP) c ω,
      tiledJumpSign_coordinateDatum_zero]
  · change (((spatialJump c).2 : ℝ) + _ - _) = _
    rw [integral_boundedCovariantTiledSignedFieldJump D G U ν hν (coordinateDatum 1 qQ) c ω,
      tiledJumpSign_coordinateDatum_one]

 theorem fullFieldFourthEnvelope_boundedCovariant_coordinateDatum_le
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2)) (ω : Environment) :
    fullFieldFourthEnvelope (boundedCovariantTiledTrialVector D G U ν hν
      (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) ω ≤
      ∫ θ, boundedCovariantTiledJointFieldFourthEnvelope G U ν hν
        (coordinateDatum 0 qP) (coordinateDatum 1 qQ) (ω, θ) ∂offsetLaw U := by
  unfold fullFieldFourthEnvelope boundedCovariantTiledJointFieldFourthEnvelope
  calc
    (∑ c : Choice, ‖fullFieldJump (boundedCovariantTiledTrialVector D G U ν hν
        (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) ω c‖ ^ 4) =
        ∑ c : Choice, ‖∫ θ, boundedCovariantTiledJointFieldJump G U ν hν
          (coordinateDatum 0 qP) (coordinateDatum 1 qQ) c (ω, θ) ∂offsetLaw U‖ ^ 4 := by
      apply Finset.sum_congr rfl
      intro c _hc
      rw [fullFieldJump_boundedCovariantTiledTrialVector_coordinateDatum_eq_integral]
    _ ≤ ∑ c : Choice, ∫ θ, ‖boundedCovariantTiledJointFieldJump G U ν hν
          (coordinateDatum 0 qP) (coordinateDatum 1 qQ) c (ω, θ)‖ ^ 4 ∂offsetLaw U := by
      apply Finset.sum_le_sum
      intro c _hc
      exact norm_integral_pow_four_le U _
    _ = _ := by
      symm
      apply integral_finsetSum
      intro c _hc
      exact Integrable.of_finite

/-- Process-to-joint comparison for the actual bounded-covariant carrier. -/
theorem fullFieldFourthMoment_le_boundedCovariantTiledJointFieldFourthMoment
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2))
    (hEP : Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0) (coordinateDatum 0 qP))) (jointLaw D U))
    (hEQ : Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0) (coordinateDatum 1 qQ))) (jointLaw D U)) :
    fullFieldFourthMoment D (boundedCovariantTiledTrialVector D G U ν hν
      (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) ≤
      boundedCovariantTiledJointFieldFourthMoment D G U ν hν
        (coordinateDatum 0 qP) (coordinateDatum 1 qQ) := by
  have hjoint := integrable_boundedCovariantTiledJointFieldFourthEnvelope
    D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ) hEP hEQ
  have hright : Integrable (fun ω => ∫ θ,
      boundedCovariantTiledJointFieldFourthEnvelope G U ν hν
        (coordinateDatum 0 qP) (coordinateDatum 1 qQ) (ω, θ) ∂offsetLaw U) D.π :=
    hjoint.integral_prod_left
  have hleft : Integrable (fullFieldFourthEnvelope
      (boundedCovariantTiledTrialVector D G U ν hν
        (coordinateDatum 0 qP) (coordinateDatum 1 qQ))) D.π := by
    apply hright.mono' (measurable_fullFieldFourthEnvelope
      (measurable_boundedCovariantTiledTrialVector D G U ν hν _ _)).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_of_nonneg (fullFieldFourthEnvelope_nonneg _ _)]
    exact fullFieldFourthEnvelope_boundedCovariant_coordinateDatum_le D G U ν hν qP qQ ω
  unfold fullFieldFourthMoment boundedCovariantTiledJointFieldFourthMoment
  rw [integral_prod _ hjoint]
  exact integral_mono hleft hright
    (fullFieldFourthEnvelope_boundedCovariant_coordinateDatum_le D G U ν hν qP qQ)



private lemma dirichlet_apply_sq_le_four_area_mass_sq_norm_sq
    (U : Rect) (u : Rect.dirichlet U) (v : Rect.Vertex U) :
    u.1 v ^ 2 ≤ 4 * Rect.area U * (U.m : ℝ) ^ 2 * ‖Rect.gradient U u.1‖ ^ 2 := by
  have hsingle : (1 / 4 : ℝ) * u.1 v ^ 2 ≤
      ∑ x, Rect.vertexWeight U x * u.1 x * u.1 x := by
    calc
      (1 / 4 : ℝ) * u.1 v ^ 2 ≤ Rect.vertexWeight U v * u.1 v * u.1 v := by
        have hw : (1 / 4 : ℝ) ≤ Rect.vertexWeight U v := by
          unfold Rect.vertexWeight
          have hx := Rect.coordWeight_half_le v.1
          have hy := Rect.coordWeight_half_le v.2
          nlinarith
        nlinarith [sq_nonneg (u.1 v)]
      _ = Rect.vertexWeight U v * u.1 v ^ 2 := by ring
      _ ≤ ∑ x, Rect.vertexWeight U x * u.1 x ^ 2 := by
        exact Finset.single_le_sum
          (f := fun x : Rect.Vertex U => Rect.vertexWeight U x * u.1 x ^ 2)
          (fun x _hx => mul_nonneg (Rect.vertexWeight_pos U x).le (sq_nonneg _))
          (Finset.mem_univ v)
      _ = _ := by apply Finset.sum_congr rfl; intro x _; ring
  have hp := dirichlet_poincare_horizontal U u
  have harea := Rect.area_pos U
  have hnon : 0 ≤ ∑ x, Rect.vertexWeight U x * u.1 x * u.1 x := by
    apply Finset.sum_nonneg
    intro x _hx
    simpa only [pow_two, mul_assoc] using
      mul_nonneg (Rect.vertexWeight_pos U x).le (sq_nonneg (u.1 x))
  unfold Rect.vertexInner at hp
  have hmul : (1 / 4 : ℝ) * u.1 v ^ 2 ≤
      Rect.area U * ((Rect.area U)⁻¹ * ∑ x, Rect.vertexWeight U x * u.1 x * u.1 x) := by
    rw [mul_inv_cancel_left₀ harea.ne']
    exact hsingle
  have hmul' : (1 / 4 : ℝ) * u.1 v ^ 2 ≤
      Rect.area U * ((U.m : ℝ) ^ 2 * ‖Rect.gradient U u.1‖ ^ 2) := by
    apply hmul.trans
    exact mul_le_mul_of_nonneg_left hp harea.le
  nlinarith

lemma boundedCovariantLocalGradient_coordinate_norm_sq_le_five
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (i : Axis) (s : ℝ) (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * G.bound ≤ s)
    (a : Environment × GridOffset U) (x : Lattice) :
    ‖localGradient U ν hν (boundedCovariantCellFaceData G U a x)
      (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))‖ ^ 2 ≤ 5 * s ^ 4 := by
  let g := boundedCovariantCellFaceData G U a x
  have hs1 : 1 ≤ s := (le_max_left 1 ν⁻¹).trans hs
  have hsinv : ν⁻¹ ≤ s := (le_max_right 1 ν⁻¹).trans hs
  have hs0 : 0 ≤ s := zero_le_one.trans hs1
  have hg : ∀ f, |g f| ≤ G.bound := abs_boundedCovariantCellFaceData_le G U a x
  have hK := streamOperator_coordinate_le U g i G.bound hg
  have hC0 : 0 ≤ G.bound := by
    have h := (norm_nonneg (Rect.streamOperator U g
      (datumConstant U (EuclideanSpace.single i (1 : ℝ))))).trans hK
    linarith
  have he := localGradient_norm_sq_le_datum_add_source U ν hν g
    (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))
  simp only [coordinateDatum, withLp_fst_pair, withLp_snd_pair] at he
  simp only [PiLp.norm_single, norm_one, one_pow] at he
  have hq : ‖datumConstant U (s • EuclideanSpace.single i (1 : ℝ))‖ = s := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0,
      datumConstant_coordinate_norm, mul_one]
  have hsrc : ‖datumConstant U (s • EuclideanSpace.single i (1 : ℝ)) -
      Rect.streamOperator U g (datumConstant U (EuclideanSpace.single i (1 : ℝ)))‖ ≤
        s + 2 * G.bound := by
    calc
      _ ≤ ‖datumConstant U (s • EuclideanSpace.single i (1 : ℝ))‖ +
          ‖Rect.streamOperator U g (datumConstant U (EuclideanSpace.single i (1 : ℝ)))‖ := norm_sub_le _ _
      _ ≤ s + 2 * G.bound := add_le_add (le_of_eq hq) hK
  have hsrcSq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hsrc
  have he1 : ‖localGradient U ν hν g
      (FiniteCell.pair (EuclideanSpace.single i (1 : ℝ))
        (s • EuclideanSpace.single i (1 : ℝ)))‖ ^ 2 ≤ 1 + ν⁻¹ ^ 2 * (s + 2 * G.bound) ^ 2 := by
    have hscaled := mul_le_mul_of_nonneg_left hsrcSq (sq_nonneg ν⁻¹)
    exact he.trans (add_le_add (le_refl 1) hscaled)
  have hsum : (s + 2 * G.bound) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
  have hinvSq : ν⁻¹ ^ 2 ≤ s ^ 2 := (sq_le_sq₀ (by positivity) hs0).mpr hsinv
  have hprod : ν⁻¹ ^ 2 * (s + 2 * G.bound) ^ 2 ≤ s ^ 2 * (4 * s ^ 2) :=
    mul_le_mul hinvSq hsum (sq_nonneg _) (sq_nonneg _)
  have hs4 : 1 ≤ s ^ 4 := one_le_pow₀ hs1
  change ‖localGradient U ν hν g (coordinateDatum i
    (s • EuclideanSpace.single i (1 : ℝ)))‖ ^ 2 ≤ 5 * s ^ 4
  change ‖localGradient U ν hν g
    (FiniteCell.pair (EuclideanSpace.single i (1 : ℝ))
      (s • EuclideanSpace.single i (1 : ℝ)))‖ ^ 2 ≤ 5 * s ^ 4
  nlinarith

/-- A uniform pointwise band for either coordinate tiled potential. -/
theorem exists_boundedCovariantTiledPotentialValue_band
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (i : Axis) (s : ℝ) (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * G.bound ≤ s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : Environment × GridOffset U) (x : Lattice),
      |boundedCovariantTiledPotentialValue G U ν hν
        (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))) a x| ≤ B := by
  let L : ℝ := 4 * Rect.area U * (U.m : ℝ) ^ 2 * (2 * (5 * s ^ 4 + 1))
  have hs1 : 1 ≤ s := (le_max_left 1 ν⁻¹).trans hs
  have hs0 : 0 ≤ s := zero_le_one.trans hs1
  have hA := Rect.area_pos U
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨Real.sqrt L, Real.sqrt_nonneg _, ?_⟩
  intro a x
  let P := coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))
  let u := localPotential U ν hν (boundedCovariantCellFaceData G U a x) P
  have hp := dirichlet_apply_sq_le_four_area_mass_sq_norm_sq U u (gridVertex U a.2 x)
  have hgrad : ‖Rect.gradient U u.1‖ ^ 2 ≤ 2 * (5 * s ^ 4 + 1) := by
    have hdecomp := gradient_localPotential U ν hν (boundedCovariantCellFaceData G U a x) P
    have he : Rect.gradient U u.1 =
        localGradient U ν hν (boundedCovariantCellFaceData G U a x) P -
          datumConstant U (EuclideanSpace.single i (1 : ℝ)) := by
      rw [← Rect.dirichletGradient_apply]
      change Rect.dirichletGradient U u = _
      change Rect.dirichletGradient U u = WithLp.fst (localPrimalMinimizer U ν hν
        (boundedCovariantCellFaceData G U a x) P) - datumConstant U (EuclideanSpace.single i (1 : ℝ))
      rw [hdecomp]
      dsimp [P, coordinateDatum]
      abel
    have hn := boundedCovariantLocalGradient_coordinate_norm_sq_le_five
      G U ν hν i s hs hsC a x
    have hd : ‖datumConstant U (EuclideanSpace.single i (1 : ℝ))‖ = 1 :=
      datumConstant_coordinate_norm U i
    have hnorm : ‖Rect.gradient U u.1‖ ≤
        ‖localGradient U ν hν (boundedCovariantCellFaceData G U a x) P‖ + 1 := by
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add (le_refl _) (le_of_eq hd))
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
    dsimp [P] at hnorm hn hsq
    calc
      ‖Rect.gradient U u.1‖ ^ 2 ≤
          (‖localGradient U ν hν (boundedCovariantCellFaceData G U a x)
            (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))‖ + 1) ^ 2 := hsq
      _ ≤ 2 * (‖localGradient U ν hν (boundedCovariantCellFaceData G U a x)
            (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))‖ ^ 2 + 1) := by
        nlinarith [sq_nonneg (‖localGradient U ν hν (boundedCovariantCellFaceData G U a x)
          (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))‖ - 1)]
      _ ≤ 2 * (5 * s ^ 4 + 1) := by nlinarith
  have hv : u.1 (gridVertex U a.2 x) ^ 2 ≤ L := by
    dsimp [L]
    exact hp.trans (mul_le_mul_of_nonneg_left hgrad (by positivity))
  change |u.1 (gridVertex U a.2 x)| ≤ Real.sqrt L
  apply (Real.le_sqrt (abs_nonneg _) hL).mpr
  rw [sq_abs]
  exact hv

/-- Full process moment bounded by the two literal bounded-covariant cell
fourth energies, with the same factor four as in the finite-range bridge. -/
theorem fullFieldFourthMoment_le_four_boundedCovariantCellFourthEnergy
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2))
    (hEP : Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0) (coordinateDatum 0 qP))) (jointLaw D U))
    (hEQ : Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0) (coordinateDatum 1 qQ))) (jointLaw D U)) :
    fullFieldFourthMoment D (boundedCovariantTiledTrialVector D G U ν hν
      (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) ≤
      4 * (boundedCovariantLocalMinimizingFourthCellMoment D G U ν hν
        (coordinateDatum 0 qP) + boundedCovariantLocalMinimizingFourthCellMoment
          D G U ν hν (coordinateDatum 1 qQ)) := by
  have hprocess := fullFieldFourthMoment_le_boundedCovariantTiledJointFieldFourthMoment
    D G U ν hν qP qQ hEP hEQ
  have hjoint := boundedCovariantTiledJointFieldFourthMoment_le_four_origin
    D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ) hEP hEQ
  have hP := integral_boundedCovariantLocalMinimizing_fourthEnergy
    D G U ν hν (coordinateDatum 0 qP) hEP
  have hQ := integral_boundedCovariantLocalMinimizing_fourthEnergy
    D G U ν hν (coordinateDatum 1 qQ) hEQ
  exact hprocess.trans (hjoint.trans_eq (by linarith))

/-- The full changing-field fourth-moment input at the `r²·sCell⁸` scale.
Only the established bounded-covariant positive-mass hypotheses are used. -/
theorem fullFieldFourthMoment_boundedCovariant_le_four_hundred_of_inv_le
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (s : ℝ)
    (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * G.bound ≤ s) :
    fullFieldFourthMoment D (boundedCovariantTiledTrialVector D G U ν hν
      (coordinateDatum 0 (s • EuclideanSpace.single 0 (1 : ℝ)))
      (coordinateDatum 1 (s • EuclideanSpace.single 1 (1 : ℝ)))) ≤
      400 * Rect.area U * s ^ 8 := by
  let qP : EuclideanSpace ℝ (Fin 2) := s • EuclideanSpace.single 0 (1 : ℝ)
  let qQ : EuclideanSpace ℝ (Fin 2) := s • EuclideanSpace.single 1 (1 : ℝ)
  have hEP := integrable_fourthEnergy_boundedCovariantCellData_of_inv_le
    D G U ν hν 0 s hs hsC
  have hEQ := integrable_fourthEnergy_boundedCovariantCellData_of_inv_le
    D G U ν hν 1 s hs hsC
  have hmain := fullFieldFourthMoment_le_four_boundedCovariantCellFourthEnergy
    D G U ν hν qP qQ hEP hEQ
  have hP := boundedCovariantCoordinateFourthCellMoment_le_fifty_of_inv_le
    D G U ν hν 0 s hs hsC
  have hQ := boundedCovariantCoordinateFourthCellMoment_le_fifty_of_inv_le
    D G U ν hν 1 s hs hsC
  unfold boundedCovariantLocalMinimizingFourthCellMoment at hmain
  change fullFieldFourthMoment D (boundedCovariantTiledTrialVector D G U ν hν
    (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) ≤ 400 * Rect.area U * s ^ 8
  unfold boundedCovariantCoordinateFourthCellMoment at hP hQ
  change fullFieldFourthMoment D (boundedCovariantTiledTrialVector D G U ν hν
    (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) ≤ _ at hmain
  exact hmain.trans (by nlinarith)

/-- Canonical positive-mass amplitude form of the changing-field estimate. -/
theorem fullFieldFourthMoment_boundedCovariant_canonicalAmplitude_le
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) :
    fullFieldFourthMoment D (boundedCovariantTiledTrialVector D G U ν hν
      (coordinateDatum 0 (positiveMassCellAmplitude G.bound ν •
        EuclideanSpace.single 0 (1 : ℝ)))
      (coordinateDatum 1 (positiveMassCellAmplitude G.bound ν •
        EuclideanSpace.single 1 (1 : ℝ)))) ≤
      400 * Rect.area U * positiveMassCellAmplitude G.bound ν ^ 8 := by
  exact fullFieldFourthMoment_boundedCovariant_le_four_hundred_of_inv_le
    D G U ν hν (positiveMassCellAmplitude G.bound ν)
    (max_one_inv_le_positiveMassCellAmplitude G.bound ν)
    (two_mul_le_positiveMassCellAmplitude G.bound ν)


noncomputable def boundedCovariantTiledPotentialBand
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (i : Axis) (s : ℝ) (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * G.bound ≤ s) : ℝ :=
  Classical.choose (exists_boundedCovariantTiledPotentialValue_band G U ν hν i s hs hsC)

lemma boundedCovariantTiledPotentialBand_nonneg
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (i : Axis) (s : ℝ) (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * G.bound ≤ s) :
    0 ≤ boundedCovariantTiledPotentialBand G U ν hν i s hs hsC :=
  (Classical.choose_spec (exists_boundedCovariantTiledPotentialValue_band
    G U ν hν i s hs hsC)).1

lemma abs_boundedCovariantTiledPotentialValue_le_band
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (i : Axis) (s : ℝ) (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * G.bound ≤ s)
    (a : Environment × GridOffset U) (x : Lattice) :
    |boundedCovariantTiledPotentialValue G U ν hν
      (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))) a x| ≤
      boundedCovariantTiledPotentialBand G U ν hν i s hs hsC :=
  (Classical.choose_spec (exists_boundedCovariantTiledPotentialValue_band
    G U ν hν i s hs hsC)).2 a x

lemma abs_boundedCovariantEnvironmentMarginalTrialValue_le_band
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (i : Axis) (s : ℝ)
    (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * G.bound ≤ s) (ω : Environment) :
    |boundedCovariantEnvironmentMarginalTrialValue D G U ν hν
      (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))) ω| ≤
      boundedCovariantTiledPotentialBand G U ν hν i s hs hsC := by
  unfold boundedCovariantEnvironmentMarginalTrialValue
  have h := norm_integral_le_of_norm_le_const
    (μ := offsetLaw U) (C := boundedCovariantTiledPotentialBand G U ν hν i s hs hsC)
    (f := fun θ => boundedCovariantTiledPotentialValue G U ν hν
      (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))) (ω, θ) 0)
    (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs]
      exact abs_boundedCovariantTiledPotentialValue_le_band G U ν hν i s hs hsC (ω, θ) 0)
  simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, mul_one] using h

/-- Sum of the two coordinate potential bands used by the process wrapper. -/
noncomputable def boundedCovariantTiledTrialBand
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (s : ℝ) (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * G.bound ≤ s) : ℝ :=
  boundedCovariantTiledPotentialBand G U ν hν 0 s hs hsC +
    boundedCovariantTiledPotentialBand G U ν hν 1 s hs hsC

lemma boundedCovariantTiledTrialBand_nonneg
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (s : ℝ) (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * G.bound ≤ s) :
    0 ≤ boundedCovariantTiledTrialBand G U ν hν s hs hsC :=
  add_nonneg (boundedCovariantTiledPotentialBand_nonneg G U ν hν 0 s hs hsC)
    (boundedCovariantTiledPotentialBand_nonneg G U ν hν 1 s hs hsC)

lemma norm_boundedCovariantTiledTrialVector_le_band
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (s : ℝ)
    (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * G.bound ≤ s) (ω : Environment) :
    ‖boundedCovariantTiledTrialVector D G U ν hν
      (coordinateDatum 0 (s • EuclideanSpace.single 0 (1 : ℝ)))
      (coordinateDatum 1 (s • EuclideanSpace.single 1 (1 : ℝ))) ω‖ ≤
      boundedCovariantTiledTrialBand G U ν hν s hs hsC := by
  let BP := boundedCovariantTiledPotentialBand G U ν hν 0 s hs hsC
  let BQ := boundedCovariantTiledPotentialBand G U ν hν 1 s hs hsC
  have hP := abs_boundedCovariantEnvironmentMarginalTrialValue_le_band
    D G U ν hν 0 s hs hsC ω
  have hQ := abs_boundedCovariantEnvironmentMarginalTrialValue_le_band
    D G U ν hν 1 s hs hsC ω
  have hBP : 0 ≤ BP := boundedCovariantTiledPotentialBand_nonneg G U ν hν 0 s hs hsC
  have hBQ : 0 ≤ BQ := boundedCovariantTiledPotentialBand_nonneg G U ν hν 1 s hs hsC
  change ‖boundedCovariantTiledTrialVector D G U ν hν _ _ ω‖ ≤ BP + BQ
  rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg hBP hBQ), WithLp.prod_norm_sq_eq_of_L2]
  change ‖boundedCovariantEnvironmentMarginalTrialValue D G U ν hν _ ω‖ ^ 2 +
    ‖boundedCovariantEnvironmentMarginalTrialValue D G U ν hν _ ω‖ ^ 2 ≤ (BP + BQ) ^ 2
  have hPsq : ‖boundedCovariantEnvironmentMarginalTrialValue D G U ν hν
      (coordinateDatum 0 (s • EuclideanSpace.single 0 (1 : ℝ))) ω‖ ^ 2 ≤ BP ^ 2 := by
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hBP).2 hP
  have hQsq : ‖boundedCovariantEnvironmentMarginalTrialValue D G U ν hν
      (coordinateDatum 1 (s • EuclideanSpace.single 1 (1 : ℝ))) ω‖ ^ 2 ≤ BQ ^ 2 := by
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hBQ).2 hQ
  change ‖boundedCovariantEnvironmentMarginalTrialValue D G U ν hν
    (coordinateDatum 0 (s • EuclideanSpace.single 0 (1 : ℝ))) ω‖ ^ 2 +
    ‖boundedCovariantEnvironmentMarginalTrialValue D G U ν hν
      (coordinateDatum 1 (s • EuclideanSpace.single 1 (1 : ℝ))) ω‖ ^ 2 ≤ (BP + BQ) ^ 2
  calc
    _ ≤ BP ^ 2 + BQ ^ 2 := add_le_add hPsq hQsq
    _ ≤ (BP + BQ) ^ 2 := by nlinarith [mul_nonneg hBP hBQ]

/-- Actual full-plane annealed fourth-jump budget for the bounded-covariant
corrector, including the clock rate and the process full-field comparison. -/
theorem fullPlaneAnnealedCorrectedFourthJumpMoment_boundedCovariant_le
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (s : ℝ)
    (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * G.bound ≤ s)
    (start : Lattice) (t : ℝ) :
    fullPlaneAnnealedCorrectedFourthJumpMoment D
      (boundedCovariantTiledTrialVector D G U ν hν
        (coordinateDatum 0 (s • EuclideanSpace.single 0 (1 : ℝ)))
        (coordinateDatum 1 (s • EuclideanSpace.single 1 (1 : ℝ)))) start t ≤
      800 * TorusWalk.timeCut t * Rect.area U * s ^ 8 := by
  have hclock := fullPlaneAnnealedCorrectedFourthJumpMoment_le_fullField D
    (measurable_boundedCovariantTiledTrialVector D G U ν hν _ _)
    (boundedCovariantTiledTrialBand_nonneg G U ν hν s hs hsC)
    (norm_boundedCovariantTiledTrialVector_le_band D G U ν hν s hs hsC) start t
  have hmoment := fullFieldFourthMoment_boundedCovariant_le_four_hundred_of_inv_le
    D G U ν hν s hs hsC
  have hmul := mul_le_mul_of_nonneg_left hmoment
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (TorusWalk.timeCut_nonneg t))
  exact hclock.trans (hmul.trans_eq (by ring))

/-- Changing-process, full-field dyadic summability.  This is the literal
normalized corrected fourth-jump series for growing bounded-covariant cells;
its last hypothesis is exactly the remaining scale/radius tail. -/
theorem summable_normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_dyadic_boundedCovariant
    (D : StationaryModel) (G : ℕ → BoundedCovariantFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (sCell s : ℕ → ℝ) (hsMass : ∀ n, max 1 (ν n)⁻¹ ≤ sCell n)
    (hsC : ∀ n, 2 * (G n).bound ≤ sCell n)
    (start : Lattice) {Cscale m : ℝ} (hm : 0 ≤ m) (hs : ∀ n, 0 < s n)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (htail : Summable (fun n => (N n : ℝ) ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n)) :
    Summable (fun n =>
      fullPlaneAnnealedCorrectedFourthJumpMoment D
        (boundedCovariantTiledTrialVector D (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
          (coordinateDatum 0 (sCell n • EuclideanSpace.single 0 (1 : ℝ)))
          (coordinateDatum 1 (sCell n • EuclideanSpace.single 1 (1 : ℝ))))
        start ((2 : ℝ) ^ n * m) / qpaperNormalization ((2 : ℝ) ^ n) (s n) ^ 4) := by
  let U : ℕ → Environment → WithLp 2 (ℝ × ℝ) := fun n =>
    boundedCovariantTiledTrialVector D (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
      (coordinateDatum 0 (sCell n • EuclideanSpace.single 0 (1 : ℝ)))
      (coordinateDatum 1 (sCell n • EuclideanSpace.single 1 (1 : ℝ)))
  let B : ℕ → ℝ := fun n => boundedCovariantTiledTrialBand
    (G n) (squareRect (N n) (hN n)) (ν n) (hν n) (sCell n) (hsMass n) (hsC n)
  have hu : ∀ n, Measurable (U n) := fun n =>
    measurable_boundedCovariantTiledTrialVector D (G n) _ _ _ _ _
  have hB : ∀ n, 0 ≤ B n := fun n =>
    boundedCovariantTiledTrialBand_nonneg (G n) _ _ _ _ _ _
  have hbound : ∀ n ω, ‖U n ω‖ ≤ B n := fun n ω =>
    norm_boundedCovariantTiledTrialVector_le_band D (G n) _ _ _ _ _ _ ω
  have hsharp : ∀ n, fullFieldFourthMoment D (U n) ≤
      400 * (N n : ℝ) ^ 2 * sCell n ^ 8 := by
    intro n
    have h := fullFieldFourthMoment_boundedCovariant_le_four_hundred_of_inv_le
      D (G n) (squareRect (N n) (hN n)) (ν n) (hν n) (sCell n) (hsMass n) (hsC n)
    rwa [area_squareRect (N n) (hN n)] at h
  exact summable_normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_dyadic_of_sharp_of_comparable
    D U B hu hB hbound start (fun n => (N n : ℝ)) sCell s
    (K := 400) (A := Cscale) (by norm_num) (by
      by_cases h : 0 ≤ Cscale
      · exact h
      · exfalso
        have h0 := hcompare 0
        have hs0 := sq_pos_of_pos (hs 0)
        have hn : Cscale < 0 := lt_of_not_ge h
        nlinarith [sq_nonneg (sCell 0), mul_neg_of_neg_of_pos hn hs0])
    hm hs hsharp hcompare htail

end
end SquareIce.FullPlaneWalk
