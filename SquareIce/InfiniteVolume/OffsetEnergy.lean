import SquareIce.InfiniteVolume.StationaryCellFlux
import SquareIce.Analysis.CellEnergyResidual

/-!
# Uniform-offset conversion for finite-range cell observables
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance offsetEnergyNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance offsetEnergyNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance offsetEnergyProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

lemma intCast_localCoordinate {N : ℕ} [NeZero N] (θ : ZMod N) (x : ℤ) :
    ((localCoordinate θ x : ℤ) : ZMod N) = (x : ZMod N) - θ := by
  change ((((((x : ZMod N) - θ).val : ℕ) : ℤ) : ZMod N)) = (x : ZMod N) - θ
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Boundary half weights identify the two endpoint copies of zero. -/
lemma sum_coordWeight_cast {N : ℕ} [NeZero N] (hN : 0 < N) (φ : ZMod N → ℝ) :
    (∑ i : Fin (N + 1), Rect.coordWeight N i * φ (i.val : ZMod N)) =
      ∑ r : ZMod N, φ r := by
  classical
  let ez : Fin N ≃ ZMod N := (ZMod.finEquiv N).toEquiv
  let rot : Fin N ≃ Fin N := ez.trans ((Equiv.addRight 1).trans ez.symm)
  have hez (j : Fin N) : ez j = (j.val : ZMod N) := by
    change (ZMod.finEquiv N) j = (j.val : ZMod N)
    cases N with
    | zero => simp at hN
    | succ N => exact (Fin.cast_val_eq_self j).symm
  have hbase : (∑ j : Fin N, φ (j.val : ZMod N)) = ∑ r : ZMod N, φ r := by
    calc
      (∑ j : Fin N, φ (j.val : ZMod N)) = ∑ j : Fin N, φ (ez j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hez]
      _ = ∑ r : ZMod N, φ r := Equiv.sum_comp ez φ
  have hrot : (∑ j : Fin N, φ ((j.val + 1 : ℕ) : ZMod N)) =
      ∑ j : Fin N, φ (j.val : ZMod N) := by
    calc
      (∑ j : Fin N, φ ((j.val + 1 : ℕ) : ZMod N)) =
          ∑ j : Fin N, φ (ez (rot j)) := by
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        rw [show ez (rot j) = ez j + 1 by simp [rot], hez,
          Nat.cast_add, Nat.cast_one]
      _ = ∑ j : Fin N, φ (ez j) := Equiv.sum_comp rot (fun j => φ (ez j))
      _ = ∑ r : ZMod N, φ r := Equiv.sum_comp ez φ
      _ = ∑ j : Fin N, φ (j.val : ZMod N) := hbase.symm
  let G : Fin (N + 1) → ℝ := fun i => φ (i.val : ZMod N)
  calc
    (∑ i : Fin (N + 1), Rect.coordWeight N i * φ (i.val : ZMod N)) =
        ∑ i : Fin (N + 1), Rect.coordWeight N i * G i := rfl
    _ = ∑ j : Fin N, (G j.castSucc + G j.succ) / 2 :=
      (Rect.sum_adjacent_average_fin hN G).symm
    _ = (∑ j : Fin N,
        (φ (j.val : ZMod N) + φ ((j.val + 1 : ℕ) : ZMod N))) / 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      simp only [G, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    _ = ((∑ j : Fin N, φ (j.val : ZMod N)) +
        (∑ j : Fin N, φ ((j.val + 1 : ℕ) : ZMod N))) / 2 := by
      rw [Finset.sum_add_distrib]
    _ = ∑ r : ZMod N, φ r := by rw [hrot, hbase]; ring

/-- The southwest anchor of every tile is congruent to the grid offset. -/
lemma offsetCast_cellAnchor (U : Rect) (θ : GridOffset U) (x : Lattice) :
    offsetCast U (cellAnchor U θ x) = θ := by
  apply Prod.ext
  · change ((x.1 - (localCoordinate θ.1 x.1 : ℤ) : ℤ) : ZMod U.m) = θ.1
    rw [Int.cast_sub, intCast_localCoordinate]
    abel
  · change ((x.2 - (localCoordinate θ.2 x.2 : ℤ) : ℤ) : ZMod U.n) = θ.2
    rw [Int.cast_sub, intCast_localCoordinate]
    abel


/-- A coordinate measured from its tile anchor has the expected residue. -/
lemma localCoordinate_anchor_add_cast {N : ℕ} [NeZero N] (θ : ZMod N) (x : ℤ)
    (k : ℕ) :
    localCoordinate θ (x - (localCoordinate θ x : ℤ) + (k : ℤ)) =
      ((k : ZMod N)).val := by
  change (((((x - (localCoordinate θ x : ℤ) + (k : ℤ) : ℤ) : ZMod N) - θ)).val) =
    ((k : ZMod N)).val
  congr 1
  rw [Int.cast_add, Int.cast_sub, intCast_localCoordinate, Int.cast_natCast]
  abel

/-- A local vertex in the tile containing zero, viewed as a global lattice point. -/
def cellVertexPoint (U : Rect) (θ : GridOffset U) (v : Rect.Vertex U) : Lattice :=
  cellAnchor U θ 0 + ((v.1.val : ℤ), (v.2.val : ℤ))

lemma offsetCast_cellVertexPoint (U : Rect) (θ : GridOffset U) (v : Rect.Vertex U) :
    offsetCast U (cellVertexPoint U θ v) =
      θ + (((v.1.val : ℤ) : ZMod U.m), ((v.2.val : ℤ) : ZMod U.n)) := by
  have ha := offsetCast_cellAnchor U θ 0
  apply Prod.ext
  · change (((cellAnchor U θ 0).1 + (v.1.val : ℤ) : ℤ) : ZMod U.m) = _
    rw [Int.cast_add]
    congr 1
    exact congrArg Prod.fst ha
  · change (((cellAnchor U θ 0).2 + (v.2.val : ℤ) : ℤ) : ZMod U.n) = _
    rw [Int.cast_add]
    congr 1
    exact congrArg Prod.snd ha

lemma localCoordinate_cellVertexPoint (U : Rect) (θ : GridOffset U)
    (v : Rect.Vertex U) :
    localCoordinate θ.1 (cellVertexPoint U θ v).1 = ((v.1.val : ZMod U.m)).val ∧
    localCoordinate θ.2 (cellVertexPoint U θ v).2 = ((v.2.val : ZMod U.n)).val := by
  constructor
  · simpa [cellVertexPoint, cellAnchor] using
      (localCoordinate_anchor_add_cast θ.1 (0 : ℤ) v.1.val)
  · simpa [cellVertexPoint, cellAnchor] using
      (localCoordinate_anchor_add_cast θ.2 (0 : ℤ) v.2.val)

lemma cellAnchor_cellVertexPoint_of_interior (U : Rect) (θ : GridOffset U)
    (v : Rect.Vertex U) (hv1 : v.1.val < U.m) (hv2 : v.2.val < U.n) :
    cellAnchor U θ (cellVertexPoint U θ v) = cellAnchor U θ 0 := by
  have hc := localCoordinate_cellVertexPoint U θ v
  rw [ZMod.val_cast_of_lt hv1, ZMod.val_cast_of_lt hv2] at hc
  apply Prod.ext
  · change (cellVertexPoint U θ v).1 -
      (localCoordinate θ.1 (cellVertexPoint U θ v).1 : ℤ) = (cellAnchor U θ 0).1
    rw [hc.1]
    simp [cellVertexPoint, cellAnchor]
  · change (cellVertexPoint U θ v).2 -
      (localCoordinate θ.2 (cellVertexPoint U θ v).2 : ℤ) = (cellAnchor U θ 0).2
    rw [hc.2]
    simp [cellVertexPoint, cellAnchor]

lemma gridVertex_cellVertexPoint_of_interior (U : Rect) (θ : GridOffset U)
    (v : Rect.Vertex U) (hv1 : v.1.val < U.m) (hv2 : v.2.val < U.n) :
    gridVertex U θ (cellVertexPoint U θ v) = v := by
  have hc := localCoordinate_cellVertexPoint U θ v
  rw [ZMod.val_cast_of_lt hv1, ZMod.val_cast_of_lt hv2] at hc
  apply Prod.ext <;> apply Fin.ext
  · exact hc.1
  · exact hc.2

/-- The tiled zero-boundary potential really restricts to the minimizing potential
on the tile containing zero, including both copies of every boundary vertex. -/
theorem tiledPotentialValue_cellVertexPoint (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (v : Rect.Vertex U) :
    tiledPotentialValue G U ν hν P a (cellVertexPoint U a.2 v) =
      (localPotential U ν hν (fieldCellFaceData G U a 0) P).1 v := by
  by_cases hv : v.1.val = 0 ∨ v.1.val = U.m ∨ v.2.val = 0 ∨ v.2.val = U.n
  · have hc := localCoordinate_cellVertexPoint U a.2 v
    have hz : localCoordinate a.2.1 (cellVertexPoint U a.2 v).1 = 0 ∨
        localCoordinate a.2.2 (cellVertexPoint U a.2 v).2 = 0 := by
      rcases hv with h | h | h | h
      · left; simp [h] at hc ⊢; exact hc.1
      · left; simp [h] at hc ⊢; exact hc.1
      · right; simp [h] at hc ⊢; exact hc.2
      · right; simp [h] at hc ⊢; exact hc.2
    rw [tiledPotentialValue_eq_zero_of_boundary G U ν hν P a _ hz]
    exact ((localPotential U ν hν (fieldCellFaceData G U a 0) P).2 v hv).symm
  · have hv1 : v.1.val < U.m := by
      push Not at hv
      omega
    have hv2 : v.2.val < U.n := by
      push Not at hv
      omega
    have ha := cellAnchor_cellVertexPoint_of_interior U a.2 v hv1 hv2
    have hv' := gridVertex_cellVertexPoint_of_interior U a.2 v hv1 hv2
    unfold tiledPotentialValue fieldCellFaceData cellFaceData
    rw [ha, hv']



namespace FiniteRangeMap

variable {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSingletonClass β] [MeasurableSpace δ] [MeasurableSingletonClass δ]

/-- Keep the finite offset coordinate alongside a finite-range observable. -/
def prodSnd [Finite δ] (F : FiniteRangeMap (α × δ) β) :
    FiniteRangeMap (α × δ) (β × δ) where
  toFun := fun a => (F.toFun a, a.2)
  measurable_toFun := F.measurable_toFun.prodMk measurable_snd
  finite_range := (F.finite_range.prod Set.finite_univ).subset (by
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, Set.mem_univ a.2⟩)

end FiniteRangeMap

/-- A finite-range scalar field on the independent environment/offset space,
with the same translation covariance as the tiled constructions. -/
structure FiniteRangeJointField (U : Rect) where
  data : FiniteRangeMap (Environment × GridOffset U) (Lattice → ℝ)
  covariant : ∀ z a x, data.toFun (jointTranslate U z a) (x - z) = data.toFun a x

namespace FiniteRangeJointField

variable {U : Rect}

/-- Pointwise squaring preserves finite range and exact covariance. -/
def sq (F : FiniteRangeJointField U) : FiniteRangeJointField U where
  data := F.data.map (fun H x => (H x) ^ 2)
  covariant := by
    intro z a x
    change (F.data.toFun (jointTranslate U z a) (x - z)) ^ 2 =
      (F.data.toFun a x) ^ 2
    rw [F.covariant]

/-- Evaluation on a global vertex of the tile containing zero. -/
def atCellVertex (F : FiniteRangeJointField U) (v : Rect.Vertex U) :
    FiniteRangeMap (Environment × GridOffset U) ℝ :=
  F.data.prodSnd.map (fun Hθ => Hθ.1 (cellVertexPoint U Hθ.2 v))

/-- A fixed-offset section of the value at the origin. -/
def atZeroSection (F : FiniteRangeJointField U) (θ : GridOffset U) :
    FiniteRangeMap Environment ℝ where
  toFun := fun ω => F.data.toFun (ω, θ) 0
  measurable_toFun := (F.data.measurable_comp (fun H => H 0)).comp
    (measurable_id.prodMk measurable_const)
  finite_range := (F.data.finite_range.image (fun H => H 0)).subset (by
    rintro _ ⟨ω, rfl⟩
    exact ⟨F.data.toFun (ω, θ), ⟨⟨(ω, θ), rfl⟩, rfl⟩⟩)

lemma integrable_atCellVertex (F : FiniteRangeJointField U) (v : Rect.Vertex U)
    {μ : Measure (Environment × GridOffset U)} [IsFiniteMeasure μ] :
    Integrable (fun a => (F.atCellVertex v).toFun a) μ :=
  (F.atCellVertex v).integrable_comp id

lemma integrable_atZeroSection (F : FiniteRangeJointField U) (θ : GridOffset U)
    (D : StationaryModel) :
    Integrable (fun ω => F.data.toFun (ω, θ) 0) D.π :=
  (F.atZeroSection θ).integrable_comp id

lemma integrable_atZero (F : FiniteRangeJointField U)
    {μ : Measure (Environment × GridOffset U)} [IsFiniteMeasure μ] :
    Integrable (fun a => F.data.toFun a 0) μ :=
  F.data.integrable_comp (fun H => H 0)

/-- The residue represented by a local vertex; the sign comes from the
`θ ↦ θ-x` convention in `jointTranslate`. -/
def vertexResidue (U : Rect) (v : Rect.Vertex U) : GridOffset U :=
  -(((v.1.val : ℤ) : ZMod U.m), ((v.2.val : ℤ) : ZMod U.n))

lemma value_cellVertexPoint (F : FiniteRangeJointField U)
    (a : Environment × GridOffset U) (v : Rect.Vertex U) :
    F.data.toFun a (cellVertexPoint U a.2 v) =
      F.data.toFun (translate (cellVertexPoint U a.2 v) a.1, vertexResidue U v) 0 := by
  rw [← F.covariant (cellVertexPoint U a.2 v) a (cellVertexPoint U a.2 v)]
  simp only [sub_self, jointTranslate]
  rw [offsetCast_cellVertexPoint]
  dsimp [vertexResidue]
  abel
  rfl

/-- Integrating one tile-vertex value first uses stationarity in the environment.
The translated offsets no longer depend on the original grid offset. -/
theorem integral_atCellVertex (D : StationaryModel) (F : FiniteRangeJointField U)
    (v : Rect.Vertex U) :
    (∫ a, F.data.toFun a (cellVertexPoint U a.2 v) ∂jointLaw D U) =
      ∫ ω, F.data.toFun (ω, vertexResidue U v) 0 ∂D.π := by
  change (∫ a, (F.atCellVertex v).toFun a ∂jointLaw D U) = _
  rw [integral_prod_symm _ (F.integrable_atCellVertex v)]
  have hi (θ : GridOffset U) :
      (∫ ω, F.data.toFun (ω, θ) (cellVertexPoint U θ v) ∂D.π) =
        ∫ ω, F.data.toFun (ω, vertexResidue U v) 0 ∂D.π := by
    calc
      (∫ ω, F.data.toFun (ω, θ) (cellVertexPoint U θ v) ∂D.π) =
          ∫ ω, F.data.toFun
            (translate (cellVertexPoint U θ v) ω, vertexResidue U v) 0 ∂D.π := by
        apply integral_congr_ae
        exact ae_of_all _ (fun ω => F.value_cellVertexPoint (ω, θ) v)
      _ = _ := by
        change (∫ x, (fun η => F.data.toFun (η, vertexResidue U v) 0)
          ((translateEquiv (cellVertexPoint U θ v)) x) ∂D.π) = _
        exact MeasurePreserving.integral_comp' (G := ℝ)
          (f := translateEquiv (cellVertexPoint U θ v)) (D.stationary _)
          (fun η : Environment => F.data.toFun (η, vertexResidue U v) 0)
  change (∫ θ, ∫ ω, F.data.toFun (ω, θ) (cellVertexPoint U θ v) ∂D.π
    ∂offsetLaw U) = _
  rw [integral_congr_ae (ae_of_all _ hi), integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]

end FiniteRangeJointField

/-- The actual tiled potential as a finite-range covariant joint field. -/
def tiledPotentialJointField (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : FiniteRangeJointField U where
  data := (fieldOffsetMap G U).map (fun Hθ x =>
    (localPotential U ν hν (cellFaceData U Hθ.2 x Hθ.1) P).1
      (gridVertex U Hθ.2 x))
  covariant := by
    intro z a x
    exact tiledPotentialValue_translate G U ν hν P z x a

lemma tiledPotentialJointField_toFun (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Environment × GridOffset U)
    (x : Lattice) :
    (tiledPotentialJointField G U ν hν P).data.toFun a x =
      tiledPotentialValue G U ν hν P a x := rfl



/-- The uniform offset law has the explicit rectangle-area normalization. -/
lemma integral_offset_eq_area_inv_sum (U : Rect) (Φ : GridOffset U → ℝ) :
    (∫ θ, Φ θ ∂offsetLaw U) = (Rect.area U)⁻¹ *
      ∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (r, s) := by
  unfold offsetLaw
  rw [PMF.integral_eq_sum]
  simp_rw [PMF.uniformOfFintype_apply]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, Rect.area]
  simp only [Finset.mul_sum]



namespace FiniteRangeJointField

variable {U : Rect}

/-- The normalized vertex form sampled on the tile containing zero.  Taking
`F` to be a squared field gives the cell vertex energy. -/
def cellVertexForm (F : FiniteRangeJointField U)
    (a : Environment × GridOffset U) : ℝ :=
  (Rect.area U)⁻¹ * ∑ v : Rect.Vertex U,
    Rect.vertexWeight U v * F.data.toFun a (cellVertexPoint U a.2 v)

lemma sum_vertexWeight_vertexResidue (U : Rect) (Φ : GridOffset U → ℝ) :
    (∑ v : Rect.Vertex U, Rect.vertexWeight U v *
        Φ (vertexResidue U v)) =
      ∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (-r, -s) := by
  classical
  have hvr (v : Rect.Vertex U) : vertexResidue U v =
      (-(v.1.val : ZMod U.m), -(v.2.val : ZMod U.n)) := by
    simp only [vertexResidue, Int.cast_natCast]
    rfl
  simp_rw [hvr]
  rw [Fintype.sum_prod_type]
  calc
    (∑ i : Fin (U.m + 1), ∑ j : Fin (U.n + 1),
        Rect.vertexWeight U (i, j) *
          Φ (-(i.val : ZMod U.m), -(j.val : ZMod U.n))) =
        ∑ i : Fin (U.m + 1), ∑ j : Fin (U.n + 1),
          Rect.coordWeight U.n j * (Rect.coordWeight U.m i *
            Φ (-(i.val : ZMod U.m), -(j.val : ZMod U.n))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [Rect.vertexWeight]
      ring
    _ = ∑ i : Fin (U.m + 1), ∑ s : ZMod U.n,
        Rect.coordWeight U.m i * Φ (-(i.val : ZMod U.m), -s) := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_coordWeight_cast U.hn
        (fun s => Rect.coordWeight U.m i * Φ (-(i.val : ZMod U.m), -s))
    _ = ∑ i : Fin (U.m + 1), Rect.coordWeight U.m i *
        (∑ s : ZMod U.n, Φ (-(i.val : ZMod U.m), -s)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = _ := sum_coordWeight_cast U.hm
      (fun r => ∑ s : ZMod U.n, Φ (-r, -s))

/-- Exact offset conversion in residue form. -/
theorem integral_cellVertexForm_eq_area_inv_sum (D : StationaryModel)
    (F : FiniteRangeJointField U) :
    (∫ a, F.cellVertexForm a ∂jointLaw D U) = (Rect.area U)⁻¹ *
      ∑ r : ZMod U.m, ∑ s : ZMod U.n,
        ∫ ω, F.data.toFun (ω, (-r, -s)) 0 ∂D.π := by
  unfold cellVertexForm
  rw [integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_atCellVertex]
    congr 1
    exact sum_vertexWeight_vertexResidue U
      (fun θ => ∫ ω, F.data.toFun (ω, θ) 0 ∂D.π)
  · intro v _
    exact (F.integrable_atCellVertex v).const_mul _

/-- The normalized cell vertex form and the stationary value at the origin
have exactly the same full expectation. -/
theorem integral_cellVertexForm (D : StationaryModel)
    (F : FiniteRangeJointField U) :
    (∫ a, F.cellVertexForm a ∂jointLaw D U) =
      ∫ a, F.data.toFun a 0 ∂jointLaw D U := by
  rw [integral_cellVertexForm_eq_area_inv_sum]
  rw [integral_prod_symm _ F.integrable_atZero]
  rw [integral_offset_eq_area_inv_sum]
  congr 1
  let Φ : GridOffset U → ℝ := fun θ => ∫ ω, F.data.toFun (ω, θ) 0 ∂D.π
  change (∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (-r, -s)) =
    ∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (r, s)
  calc
    (∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (-r, -s)) =
        ∑ θ : GridOffset U, Φ (-θ) :=
      (Fintype.sum_prod_type (fun θ : GridOffset U => Φ (-θ))).symm
    _ = ∑ θ : GridOffset U, Φ θ := Equiv.sum_comp (Equiv.neg (GridOffset U)) Φ
    _ = _ := Fintype.sum_prod_type Φ

end FiniteRangeJointField



/-- The finite positive-bond coordinates in the tile containing zero. -/
def cellHEdgePoint (U : Rect) (θ : GridOffset U) (e : Rect.HEdge U) : Lattice :=
  cellVertexPoint U θ (e.1.castSucc, e.2)

def cellVEdgePoint (U : Rect) (θ : GridOffset U) (e : Rect.VEdge U) : Lattice :=
  cellVertexPoint U θ (e.1, e.2.castSucc)

lemma sum_fin_cast {N : ℕ} [NeZero N] (φ : ZMod N → ℝ) :
    (∑ j : Fin N, φ (j.val : ZMod N)) = ∑ r : ZMod N, φ r := by
  classical
  let ez : Fin N ≃ ZMod N := (ZMod.finEquiv N).toEquiv
  have hez (j : Fin N) : ez j = (j.val : ZMod N) := by
    change (ZMod.finEquiv N) j = (j.val : ZMod N)
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ N => exact (Fin.cast_val_eq_self j).symm
  calc
    (∑ j : Fin N, φ (j.val : ZMod N)) = ∑ j : Fin N, φ (ez j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hez]
    _ = _ := Equiv.sum_comp ez φ

namespace FiniteRangeJointField

variable {U : Rect}

/-- Evaluation at an offset-dependent finite family of global points. -/
def atPoints (F : FiniteRangeJointField U) (X : GridOffset U → Lattice) :
    FiniteRangeMap (Environment × GridOffset U) ℝ :=
  F.data.prodSnd.map (fun Hθ => Hθ.1 (X Hθ.2))

lemma integrable_atPoints (F : FiniteRangeJointField U) (X : GridOffset U → Lattice)
    {μ : Measure (Environment × GridOffset U)} [IsFiniteMeasure μ] :
    Integrable (fun a => (F.atPoints X).toFun a) μ :=
  (F.atPoints X).integrable_comp id

lemma value_atPoints (F : FiniteRangeJointField U) (X : GridOffset U → Lattice)
    (r : GridOffset U) (hr : ∀ θ, θ - offsetCast U (X θ) = r)
    (a : Environment × GridOffset U) :
    F.data.toFun a (X a.2) = F.data.toFun (translate (X a.2) a.1, r) 0 := by
  rw [← F.covariant (X a.2) a (X a.2)]
  simp only [sub_self, jointTranslate]
  rw [hr]

/-- General stationarity/Fubini step for offset-dependent tile sites. -/
theorem integral_atPoints (D : StationaryModel) (F : FiniteRangeJointField U)
    (X : GridOffset U → Lattice) (r : GridOffset U)
    (hr : ∀ θ, θ - offsetCast U (X θ) = r) :
    (∫ a, F.data.toFun a (X a.2) ∂jointLaw D U) =
      ∫ ω, F.data.toFun (ω, r) 0 ∂D.π := by
  change (∫ a, (F.atPoints X).toFun a ∂jointLaw D U) = _
  rw [integral_prod_symm _ (F.integrable_atPoints X)]
  have hi (θ : GridOffset U) :
      (∫ ω, F.data.toFun (ω, θ) (X θ) ∂D.π) =
        ∫ ω, F.data.toFun (ω, r) 0 ∂D.π := by
    calc
      (∫ ω, F.data.toFun (ω, θ) (X θ) ∂D.π) =
          ∫ ω, F.data.toFun (translate (X θ) ω, r) 0 ∂D.π := by
        apply integral_congr_ae
        exact ae_of_all _ (fun ω => F.value_atPoints X r hr (ω, θ))
      _ = _ := by
        change (∫ x, (fun η : Environment => F.data.toFun (η, r) 0)
          ((translateEquiv (X θ)) x) ∂D.π) = _
        exact MeasurePreserving.integral_comp' (G := ℝ)
          (f := translateEquiv (X θ)) (D.stationary _)
          (fun η : Environment => F.data.toFun (η, r) 0)
  change (∫ θ, ∫ ω, F.data.toFun (ω, θ) (X θ) ∂D.π ∂offsetLaw U) = _
  rw [integral_congr_ae (ae_of_all _ hi), integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]

/-- Normalized horizontal-bond form on the tile containing zero. -/
def cellHEdgeForm (F : FiniteRangeJointField U)
    (a : Environment × GridOffset U) : ℝ :=
  (Rect.area U)⁻¹ * ∑ e : Rect.HEdge U,
    Rect.coordWeight U.n e.2 * F.data.toFun a (cellHEdgePoint U a.2 e)

/-- Normalized vertical-bond form on the tile containing zero. -/
def cellVEdgeForm (F : FiniteRangeJointField U)
    (a : Environment × GridOffset U) : ℝ :=
  (Rect.area U)⁻¹ * ∑ e : Rect.VEdge U,
    Rect.coordWeight U.m e.1 * F.data.toFun a (cellVEdgePoint U a.2 e)

lemma hpoint_offset_residue (U : Rect) (θ : GridOffset U) (e : Rect.HEdge U) :
    θ - offsetCast U (cellHEdgePoint U θ e) =
      vertexResidue U (e.1.castSucc, e.2) := by
  rw [cellHEdgePoint, offsetCast_cellVertexPoint]
  dsimp [vertexResidue]
  abel
  rfl

lemma vpoint_offset_residue (U : Rect) (θ : GridOffset U) (e : Rect.VEdge U) :
    θ - offsetCast U (cellVEdgePoint U θ e) =
      vertexResidue U (e.1, e.2.castSucc) := by
  rw [cellVEdgePoint, offsetCast_cellVertexPoint]
  dsimp [vertexResidue]
  abel
  rfl

lemma sum_hWeight_residue (U : Rect) (Φ : GridOffset U → ℝ) :
    (∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
        Φ (vertexResidue U (e.1.castSucc, e.2))) =
      ∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (-r, -s) := by
  classical
  have hvr (i : Fin U.m) (j : Fin (U.n + 1)) :
      vertexResidue U (i.castSucc, j) = (-(i.val : ZMod U.m), -(j.val : ZMod U.n)) := by
    simp only [vertexResidue, Int.cast_natCast]
    rfl
  rw [Fintype.sum_prod_type]
  simp_rw [hvr]
  calc
    (∑ i : Fin U.m, ∑ j : Fin (U.n + 1), Rect.coordWeight U.n j *
        Φ (-(i.val : ZMod U.m), -(j.val : ZMod U.n))) =
        ∑ i : Fin U.m, ∑ s : ZMod U.n, Φ (-(i.val : ZMod U.m), -s) := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_coordWeight_cast U.hn (fun s => Φ (-(i.val : ZMod U.m), -s))
    _ = _ := sum_fin_cast (fun r => ∑ s : ZMod U.n, Φ (-r, -s))

lemma sum_vWeight_residue (U : Rect) (Φ : GridOffset U → ℝ) :
    (∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
        Φ (vertexResidue U (e.1, e.2.castSucc))) =
      ∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (-r, -s) := by
  classical
  have hvr (i : Fin (U.m + 1)) (j : Fin U.n) :
      vertexResidue U (i, j.castSucc) = (-(i.val : ZMod U.m), -(j.val : ZMod U.n)) := by
    simp only [vertexResidue, Int.cast_natCast]
    rfl
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [hvr]
  calc
    (∑ j : Fin U.n, ∑ i : Fin (U.m + 1), Rect.coordWeight U.m i *
        Φ (-(i.val : ZMod U.m), -(j.val : ZMod U.n))) =
        ∑ j : Fin U.n, ∑ r : ZMod U.m, Φ (-r, -(j.val : ZMod U.n)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact sum_coordWeight_cast U.hm (fun r => Φ (-r, -(j.val : ZMod U.n)))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      exact sum_fin_cast (fun s => Φ (-r, -s))

/-- Exact horizontal cell-edge to stationary conversion. -/
theorem integral_cellHEdgeForm (D : StationaryModel) (F : FiniteRangeJointField U) :
    (∫ a, F.cellHEdgeForm a ∂jointLaw D U) =
      ∫ a, F.data.toFun a 0 ∂jointLaw D U := by
  unfold cellHEdgeForm
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_const_mul]
    have he (e : Rect.HEdge U) :
        (∫ a, F.data.toFun a (cellHEdgePoint U a.2 e) ∂jointLaw D U) =
          ∫ ω, F.data.toFun (ω, vertexResidue U (e.1.castSucc, e.2)) 0 ∂D.π :=
      F.integral_atPoints D (fun θ => cellHEdgePoint U θ e) _ (hpoint_offset_residue U · e)
    simp_rw [he]
    rw [integral_prod_symm _ F.integrable_atZero, integral_offset_eq_area_inv_sum]
    congr 1
    let Φ : GridOffset U → ℝ := fun θ => ∫ ω, F.data.toFun (ω, θ) 0 ∂D.π
    change (∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
      Φ (vertexResidue U (e.1.castSucc, e.2))) =
        ∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (r, s)
    calc
      (∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
          Φ (vertexResidue U (e.1.castSucc, e.2))) =
          ∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (-r, -s) :=
        sum_hWeight_residue U Φ
      _ =
          ∑ θ : GridOffset U, Φ (-θ) :=
        (Fintype.sum_prod_type (fun θ : GridOffset U => Φ (-θ))).symm
      _ = ∑ θ : GridOffset U, Φ θ := Equiv.sum_comp (Equiv.neg (GridOffset U)) Φ
      _ = _ := Fintype.sum_prod_type Φ
  · intro e _
    exact (F.integrable_atPoints (fun θ => cellHEdgePoint U θ e)).const_mul _

/-- Exact vertical cell-edge to stationary conversion. -/
theorem integral_cellVEdgeForm (D : StationaryModel) (F : FiniteRangeJointField U) :
    (∫ a, F.cellVEdgeForm a ∂jointLaw D U) =
      ∫ a, F.data.toFun a 0 ∂jointLaw D U := by
  unfold cellVEdgeForm
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_const_mul]
    have he (e : Rect.VEdge U) :
        (∫ a, F.data.toFun a (cellVEdgePoint U a.2 e) ∂jointLaw D U) =
          ∫ ω, F.data.toFun (ω, vertexResidue U (e.1, e.2.castSucc)) 0 ∂D.π :=
      F.integral_atPoints D (fun θ => cellVEdgePoint U θ e) _ (vpoint_offset_residue U · e)
    simp_rw [he]
    rw [integral_prod_symm _ F.integrable_atZero, integral_offset_eq_area_inv_sum]
    congr 1
    let Φ : GridOffset U → ℝ := fun θ => ∫ ω, F.data.toFun (ω, θ) 0 ∂D.π
    change (∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
      Φ (vertexResidue U (e.1, e.2.castSucc))) =
        ∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (r, s)
    calc
      (∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
          Φ (vertexResidue U (e.1, e.2.castSucc))) =
          ∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (-r, -s) :=
        sum_vWeight_residue U Φ
      _ =
          ∑ θ : GridOffset U, Φ (-θ) :=
        (Fintype.sum_prod_type (fun θ : GridOffset U => Φ (-θ))).symm
      _ = ∑ θ : GridOffset U, Φ θ := Equiv.sum_comp (Equiv.neg (GridOffset U)) Φ
      _ = _ := Fintype.sum_prod_type Φ
  · intro e _
    exact (F.integrable_atPoints (fun θ => cellVEdgePoint U θ e)).const_mul _

end FiniteRangeJointField



/-- The forward lattice gradient of the actual zero-boundary tiled potential. -/
def tiledGradientValue (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  tiledPotentialValue G U ν hν P a (x + step i) -
    tiledPotentialValue G U ν hν P a x

/-- The two_gradient components as finite-range covariant joint fields. -/
def tiledGradientJointField (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) : FiniteRangeJointField U where
  data := (tiledPotentialJointField G U ν hν P).data.map
    (fun H x => H (x + step i) - H x)
  covariant := by
    intro z a x
    change tiledPotentialValue G U ν hν P (jointTranslate U z a)
        (x - z + step i) - tiledPotentialValue G U ν hν P (jointTranslate U z a) (x - z) =
      tiledPotentialValue G U ν hν P a (x + step i) - tiledPotentialValue G U ν hν P a x
    have hi := tiledPotentialValue_translate G U ν hν P z (x + step i) a
    have hx := tiledPotentialValue_translate G U ν hν P z x a
    have hp : x - z + step i = x + step i - z := by abel
    rw [hp, hi, hx]

lemma tiledGradientJointField_toFun (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Environment × GridOffset U) (x : Lattice) :
    (tiledGradientJointField G U ν hν P i).data.toFun a x =
      tiledGradientValue G U ν hν P i a x := rfl

/-- Exact translation covariance of the actual forward gradient. -/
theorem tiledGradientValue_translate (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (z x : Lattice)
    (a : Environment × GridOffset U) :
    tiledGradientValue G U ν hν P i (jointTranslate U z a) (x - z) =
      tiledGradientValue G U ν hν P i a x :=
  (tiledGradientJointField G U ν hν P i).covariant z a x

lemma cellHEdgePoint_add_step (U : Rect) (θ : GridOffset U) (e : Rect.HEdge U) :
    cellHEdgePoint U θ e + step 0 = cellVertexPoint U θ (e.1.succ, e.2) := by
  apply Prod.ext <;>
    simp [cellHEdgePoint, cellVertexPoint, Nat.cast_add, Nat.cast_one] ; abel

lemma cellVEdgePoint_add_step (U : Rect) (θ : GridOffset U) (e : Rect.VEdge U) :
    cellVEdgePoint U θ e + step 1 = cellVertexPoint U θ (e.1, e.2.succ) := by
  apply Prod.ext <;>
    simp [cellVEdgePoint, cellVertexPoint, Nat.cast_add, Nat.cast_one] ; abel

/-- The global forward gradient restricts to the literal rectangular gradient
on every horizontal positive bond. -/
theorem tiledGradient_cellHEdgePoint (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (e : Rect.HEdge U) :
    tiledGradientValue G U ν hν P 0 a (cellHEdgePoint U a.2 e) =
      Rect.gradient U (localPotential U ν hν (fieldCellFaceData G U a 0) P).1
        (Sum.inl e) := by
  change tiledPotentialValue G U ν hν P a (cellHEdgePoint U a.2 e + step 0) -
    tiledPotentialValue G U ν hν P a (cellHEdgePoint U a.2 e) = _
  rw [cellHEdgePoint_add_step]
  unfold cellHEdgePoint
  rw [tiledPotentialValue_cellVertexPoint, tiledPotentialValue_cellVertexPoint]
  rfl

/-- The global forward gradient restricts to the literal rectangular gradient
on every vertical positive bond. -/
theorem tiledGradient_cellVEdgePoint (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (e : Rect.VEdge U) :
    tiledGradientValue G U ν hν P 1 a (cellVEdgePoint U a.2 e) =
      Rect.gradient U (localPotential U ν hν (fieldCellFaceData G U a 0) P).1
        (Sum.inr e) := by
  change tiledPotentialValue G U ν hν P a (cellVEdgePoint U a.2 e + step 1) -
    tiledPotentialValue G U ν hν P a (cellVEdgePoint U a.2 e) = _
  rw [cellVEdgePoint_add_step]
  unfold cellVEdgePoint
  rw [tiledPotentialValue_cellVertexPoint, tiledPotentialValue_cellVertexPoint]
  rfl

namespace FiniteRangeJointField

variable {U : Rect}

lemma integrable_cellVertexForm (F : FiniteRangeJointField U)
    {μ : Measure (Environment × GridOffset U)} [IsFiniteMeasure μ] :
    Integrable (fun a => F.cellVertexForm a) μ := by
  unfold cellVertexForm
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro v _
  exact (F.integrable_atCellVertex v).const_mul _

lemma integrable_cellHEdgeForm (F : FiniteRangeJointField U)
    {μ : Measure (Environment × GridOffset U)} [IsFiniteMeasure μ] :
    Integrable (fun a => F.cellHEdgeForm a) μ := by
  unfold cellHEdgeForm
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro e _
  exact (F.integrable_atPoints (fun θ => cellHEdgePoint U θ e)).const_mul _

lemma integrable_cellVEdgeForm (F : FiniteRangeJointField U)
    {μ : Measure (Environment × GridOffset U)} [IsFiniteMeasure μ] :
    Integrable (fun a => F.cellVEdgeForm a) μ := by
  unfold cellVEdgeForm
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro e _
  exact (F.integrable_atPoints (fun θ => cellVEdgePoint U θ e)).const_mul _

end FiniteRangeJointField

/-- The sampled horizontal form is the horizontal component of the local
Dirichlet-gradient mean. -/
lemma cellHEdgeForm_tiledGradient (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    (tiledGradientJointField G U ν hν P 0).cellHEdgeForm a =
      Rect.edgeMean U (Rect.dirichletGradient U
        (localPotential U ν hν (fieldCellFaceData G U a 0) P)) 0 := by
  unfold FiniteRangeJointField.cellHEdgeForm Rect.edgeMean
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [tiledGradientJointField_toFun, Rect.dirichletGradient_apply,
    tiledGradient_cellHEdgePoint]

/-- The sampled vertical form is the vertical component of the local
Dirichlet-gradient mean. -/
lemma cellVEdgeForm_tiledGradient (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    (tiledGradientJointField G U ν hν P 1).cellVEdgeForm a =
      Rect.edgeMean U (Rect.dirichletGradient U
        (localPotential U ν hν (fieldCellFaceData G U a 0) P)) 1 := by
  unfold FiniteRangeJointField.cellVEdgeForm Rect.edgeMean
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [tiledGradientJointField_toFun, Rect.dirichletGradient_apply,
    tiledGradient_cellVEdgePoint]

/-- Horizontal quadratic cell form, with the exact area normalization. -/
lemma cellHEdgeForm_sq_tiledGradient (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    ((tiledGradientJointField G U ν hν P 0).sq.cellHEdgeForm a) =
      (Rect.area U)⁻¹ * Rect.horizontalEnergy U (Rect.dirichletGradient U
        (localPotential U ν hν (fieldCellFaceData G U a 0) P)) := by
  unfold FiniteRangeJointField.cellHEdgeForm Rect.horizontalEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  change Rect.coordWeight U.n e.2 *
    (tiledGradientValue G U ν hν P 0 a (cellHEdgePoint U a.2 e)) ^ 2 = _
  rw [tiledGradient_cellHEdgePoint, Rect.dirichletGradient_apply]
  ring

/-- Vertical quadratic cell form, with the exact area normalization. -/
lemma cellVEdgeForm_sq_tiledGradient (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    ((tiledGradientJointField G U ν hν P 1).sq.cellVEdgeForm a) =
      (Rect.area U)⁻¹ * Rect.verticalEnergy U (Rect.dirichletGradient U
        (localPotential U ν hν (fieldCellFaceData G U a 0) P)) := by
  unfold FiniteRangeJointField.cellVEdgeForm Rect.verticalEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  change Rect.coordWeight U.m e.1 *
    (tiledGradientValue G U ν hν P 1 a (cellVEdgePoint U a.2 e)) ^ 2 = _
  rw [tiledGradient_cellVEdgePoint, Rect.dirichletGradient_apply]
  ring

/-- The two converted edge forms sum to the literal cell gradient energy. -/
lemma cellGradientEnergy_eq_edgeForms (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    ‖Rect.dirichletGradient U (localPotential U ν hν
        (fieldCellFaceData G U a 0) P)‖ ^ 2 =
      (tiledGradientJointField G U ν hν P 0).sq.cellHEdgeForm a +
        (tiledGradientJointField G U ν hν P 1).sq.cellVEdgeForm a := by
  rw [cellHEdgeForm_sq_tiledGradient, cellVEdgeForm_sq_tiledGradient,
    Rect.norm_sq_eq_unnormalizedEnergy, Rect.unnormalizedEnergy_eq]
  ring

/-- The sampled vertex quadratic form is the literal local vertex pairing. -/
lemma cellVertexForm_sq_tiledPotential (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    ((tiledPotentialJointField G U ν hν P).sq.cellVertexForm a) =
      Rect.vertexInner U (localPotential U ν hν (fieldCellFaceData G U a 0) P).1
        (localPotential U ν hν (fieldCellFaceData G U a 0) P).1 := by
  unfold FiniteRangeJointField.cellVertexForm Rect.vertexInner
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  change Rect.vertexWeight U v *
    (tiledPotentialValue G U ν hν P a (cellVertexPoint U a.2 v)) ^ 2 = _
  rw [tiledPotentialValue_cellVertexPoint]
  ring



/-- The normalized cell vertex energy equals the stationary squared potential. -/
theorem integral_tiledPotential_vertexInner (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, Rect.vertexInner U (localPotential U ν hν (fieldCellFaceData G U a 0) P).1
        (localPotential U ν hν (fieldCellFaceData G U a 0) P).1 ∂jointLaw D U) =
      ∫ a, (tiledPotentialValue G U ν hν P a 0) ^ 2 ∂jointLaw D U := by
  calc
    _ = ∫ a, (tiledPotentialJointField G U ν hν P).sq.cellVertexForm a
        ∂jointLaw D U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => (cellVertexForm_sq_tiledPotential G U ν hν P a).symm)
    _ = _ := FiniteRangeJointField.integral_cellVertexForm D _

/-- Full stationary energy conversion for the actual tiled forward gradient. -/
theorem integral_tiledGradient_energy (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (fieldCellFaceData G U a 0) P)‖ ^ 2 ∂jointLaw D U) =
      (∫ a, (tiledGradientValue G U ν hν P 0 a 0) ^ 2 ∂jointLaw D U) +
        ∫ a, (tiledGradientValue G U ν hν P 1 a 0) ^ 2 ∂jointLaw D U := by
  calc
    _ = ∫ a, ((tiledGradientJointField G U ν hν P 0).sq.cellHEdgeForm a +
        (tiledGradientJointField G U ν hν P 1).sq.cellVEdgeForm a) ∂jointLaw D U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => cellGradientEnergy_eq_edgeForms G U ν hν P a)
    _ = (∫ a, (tiledGradientJointField G U ν hν P 0).sq.cellHEdgeForm a
        ∂jointLaw D U) + ∫ a, (tiledGradientJointField G U ν hν P 1).sq.cellVEdgeForm a
        ∂jointLaw D U := by
      rw [integral_add
        (tiledGradientJointField G U ν hν P 0).sq.integrable_cellHEdgeForm
        (tiledGradientJointField G U ν hν P 1).sq.integrable_cellVEdgeForm]
    _ = _ := by
      rw [FiniteRangeJointField.integral_cellHEdgeForm,
        FiniteRangeJointField.integral_cellVEdgeForm]
      rfl

/-- The horizontal stationary gradient has mean zero, from the exact local
Dirichlet/adjoint identity. -/
theorem integral_tiledGradientValue_zero (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, tiledGradientValue G U ν hν P 0 a 0 ∂jointLaw D U) = 0 := by
  change (∫ a, (tiledGradientJointField G U ν hν P 0).data.toFun a 0
    ∂jointLaw D U) = 0
  rw [← FiniteRangeJointField.integral_cellHEdgeForm D
    (tiledGradientJointField G U ν hν P 0)]
  have hz (a : Environment × GridOffset U) :
      (tiledGradientJointField G U ν hν P 0).cellHEdgeForm a = 0 := by
    rw [cellHEdgeForm_tiledGradient, Rect.edgeMean_dirichletGradient]
  simp_rw [hz]
  simp

/-- The vertical stationary gradient has mean zero, from the exact local
Dirichlet/adjoint identity. -/
theorem integral_tiledGradientValue_one (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, tiledGradientValue G U ν hν P 1 a 0 ∂jointLaw D U) = 0 := by
  change (∫ a, (tiledGradientJointField G U ν hν P 1).data.toFun a 0
    ∂jointLaw D U) = 0
  rw [← FiniteRangeJointField.integral_cellVEdgeForm D
    (tiledGradientJointField G U ν hν P 1)]
  have hz (a : Environment × GridOffset U) :
      (tiledGradientJointField G U ν hν P 1).cellVEdgeForm a = 0 := by
    rw [cellVEdgeForm_tiledGradient, Rect.edgeMean_dirichletGradient]
  simp_rw [hz]
  simp

/-- Offset conversion transports the sharp rectangular Poincare inequality to
the full stationary potential and gradient energies. -/
theorem stationary_tiledPotential_sq_le_gradient (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, (tiledPotentialValue G U ν hν P a 0) ^ 2 ∂jointLaw D U) ≤
      (U.m : ℝ) ^ 2 * ((∫ a, (tiledGradientValue G U ν hν P 0 a 0) ^ 2
        ∂jointLaw D U) + ∫ a, (tiledGradientValue G U ν hν P 1 a 0)^2
        ∂jointLaw D U) := by
  rw [← integral_tiledPotential_vertexInner, ← integral_tiledGradient_energy]
  have hiV : Integrable (fun a : Environment × GridOffset U =>
      Rect.vertexInner U (localPotential U ν hν (fieldCellFaceData G U a 0) P).1
        (localPotential U ν hν (fieldCellFaceData G U a 0) P).1) (jointLaw D U) := by
    apply ((tiledPotentialJointField G U ν hν P).sq.integrable_cellVertexForm).congr
    exact ae_of_all _ (fun a => cellVertexForm_sq_tiledPotential G U ν hν P a)
  have hiG : Integrable (fun a : Environment × GridOffset U =>
      ‖Rect.dirichletGradient U (localPotential U ν hν
        (fieldCellFaceData G U a 0) P)‖ ^ 2) (jointLaw D U) := by
    apply (((tiledGradientJointField G U ν hν P 0).sq.integrable_cellHEdgeForm).add
      (tiledGradientJointField G U ν hν P 1).sq.integrable_cellVEdgeForm).congr
    exact ae_of_all _ (fun a => (cellGradientEnergy_eq_edgeForms G U ν hν P a).symm)
  rw [← integral_const_mul]
  apply integral_mono hiV (hiG.const_mul _)
  intro a
  exact FiniteCell.Response.Grid.dirichlet_poincare_horizontal U
    (localPotential U ν hν (fieldCellFaceData G U a 0) P)


/-- Orthogonality of the constant datum and the zero-boundary corrector
gradient gives the literal full-field energy decomposition on every tile. -/
lemma localPrimalMinimizer_norm_sq (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    ‖WithLp.fst (localPrimalMinimizer U ν hν (fieldCellFaceData G U a 0) P)‖ ^ 2 =
      ‖WithLp.fst P‖ ^ 2 + ‖Rect.dirichletGradient U
        (localPotential U ν hν (fieldCellFaceData G U a 0) P)‖ ^ 2 := by
  rw [gradient_localPotential]
  have hd : inner ℝ (datumConstant U (WithLp.fst P)) (Rect.dirichletGradient U
      (localPotential U ν hν (fieldCellFaceData G U a 0) P)) = 0 := by
    rw [datum_constant_inner]
    have hm : datumMean U (Rect.dirichletGradient U
        (localPotential U ν hν (fieldCellFaceData G U a 0) P)) = 0 :=
      datum_mean_potZero U _ ⟨_, rfl⟩
    rw [hm, inner_zero_right]
  rw [norm_add_sq_real, hd, FiniteCell.Response.Grid.datumConstant_norm_sq]
  ring

lemma integrable_localPotential_gradientEnergy (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Integrable (fun a : Environment × GridOffset U =>
      ‖Rect.dirichletGradient U (localPotential U ν hν
        (fieldCellFaceData G U a 0) P)‖ ^ 2) (jointLaw D U) := by
  apply (((tiledGradientJointField G U ν hν P 0).sq.integrable_cellHEdgeForm).add
    (tiledGradientJointField G U ν hν P 1).sq.integrable_cellVEdgeForm).congr
  exact ae_of_all _ (fun a => (cellGradientEnergy_eq_edgeForms G U ν hν P a).symm)

/-- The full minimizing-field energy (not merely the corrector energy) has the
stationary covariance formula `|p|² + E|∇u|²`. -/
theorem integral_localPrimalMinimizer_energy (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, ‖WithLp.fst (localPrimalMinimizer U ν hν
        (fieldCellFaceData G U a 0) P)‖ ^ 2 ∂jointLaw D U) =
      ‖WithLp.fst P‖ ^ 2 +
        ((∫ a, (tiledGradientValue G U ν hν P 0 a 0) ^ 2 ∂jointLaw D U) +
          ∫ a, (tiledGradientValue G U ν hν P 1 a 0)^2 ∂jointLaw D U) := by
  calc
    _ = ∫ a, (‖WithLp.fst P‖ ^ 2 + ‖Rect.dirichletGradient U
        (localPotential U ν hν (fieldCellFaceData G U a 0) P)‖ ^ 2)
        ∂jointLaw D U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => localPrimalMinimizer_norm_sq G U ν hν P a)
    _ = ‖WithLp.fst P‖ ^ 2 + ∫ a, ‖Rect.dirichletGradient U
        (localPotential U ν hν (fieldCellFaceData G U a 0) P)‖ ^ 2
        ∂jointLaw D U := by
      rw [integral_add (integrable_const _) (integrable_localPotential_gradientEnergy D G U ν hν P)]
      simp
    _ = _ := by rw [integral_tiledGradient_energy]

#print axioms localPrimalMinimizer_norm_sq
#print axioms integral_localPrimalMinimizer_energy

#print axioms sum_coordWeight_cast
#print axioms offsetCast_cellAnchor
#print axioms tiledPotentialValue_cellVertexPoint
#print axioms FiniteRangeJointField.integral_atCellVertex
#print axioms FiniteRangeJointField.integral_cellVertexForm
#print axioms FiniteRangeJointField.integral_cellHEdgeForm
#print axioms FiniteRangeJointField.integral_cellVEdgeForm
#print axioms tiledGradientValue_translate
#print axioms tiledGradient_cellHEdgePoint
#print axioms tiledGradient_cellVEdgePoint
#print axioms integral_tiledPotential_vertexInner
#print axioms integral_tiledGradient_energy
#print axioms integral_tiledGradientValue_zero
#print axioms integral_tiledGradientValue_one
#print axioms stationary_tiledPotential_sq_le_gradient


end
end SquareIce.InfiniteVolume.StationaryCellTrial
