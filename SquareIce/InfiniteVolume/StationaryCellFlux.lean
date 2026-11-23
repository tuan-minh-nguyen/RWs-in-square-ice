import SquareIce.InfiniteVolume.StationaryCellTrial

/-!
# Boundary-weighted fluxes on the explicit rectangular tiling

The positive lattice edges are identified with their cell edges.  On an
interior tangential edge there is one incident cell; on a seam there are two,
each with coefficient one half.  These are physical minimizing fluxes, not the
adjoint `correctorFlux` used in `(celflux)`.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance cellFluxNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance cellFluxNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance cellFluxOffsetLaw_isProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

lemma localFaceCoordinate_translate {N : ℕ} [NeZero N]
    (θ : ZMod N) (x z : ℤ) :
    localFaceCoordinate (θ - (z : ZMod N)) (x - z) = localFaceCoordinate θ x := by
  apply Fin.ext
  exact localCoordinate_translate θ x z

/-- Horizontal positive-bond identification at the lower endpoint `x`. -/
def gridHEdge (U : Rect) (θ : GridOffset U) (x : Lattice) : Rect.HEdge U :=
  (localFaceCoordinate θ.1 x.1, localVertexCoordinate θ.2 x.2)

/-- Vertical positive-bond identification at the lower endpoint `x`. -/
def gridVEdge (U : Rect) (θ : GridOffset U) (x : Lattice) : Rect.VEdge U :=
  (localVertexCoordinate θ.1 x.1, localFaceCoordinate θ.2 x.2)

/-- The upper horizontal boundary of the preceding vertical cell. -/
def cellTopHEdge (U : Rect) (θ : GridOffset U) (x : Lattice) : Rect.HEdge U :=
  (localFaceCoordinate θ.1 x.1, ⟨U.n, Nat.lt_succ_self _⟩)

/-- The right vertical boundary of the preceding horizontal cell. -/
def cellRightVEdge (U : Rect) (θ : GridOffset U) (x : Lattice) : Rect.VEdge U :=
  (⟨U.m, Nat.lt_succ_self _⟩, localFaceCoordinate θ.2 x.2)

lemma gridHEdge_translate (U : Rect) (θ : GridOffset U) (x z : Lattice) :
    gridHEdge U (θ - offsetCast U z) (x - z) = gridHEdge U θ x := by
  apply Prod.ext <;> apply Fin.ext <;>
    simp [gridHEdge, localFaceCoordinate, localVertexCoordinate,
      offsetCast, localCoordinate_translate]

lemma gridVEdge_translate (U : Rect) (θ : GridOffset U) (x z : Lattice) :
    gridVEdge U (θ - offsetCast U z) (x - z) = gridVEdge U θ x := by
  apply Prod.ext <;> apply Fin.ext <;>
    simp [gridVEdge, localFaceCoordinate, localVertexCoordinate,
      offsetCast, localCoordinate_translate]

lemma cellTopHEdge_translate (U : Rect) (θ : GridOffset U) (x z : Lattice) :
    cellTopHEdge U (θ - offsetCast U z) (x - z) = cellTopHEdge U θ x := by
  apply Prod.ext
  · apply Fin.ext
    simp [cellTopHEdge, localFaceCoordinate, offsetCast, localCoordinate_translate]
  · rfl

lemma cellRightVEdge_translate (U : Rect) (θ : GridOffset U) (x z : Lattice) :
    cellRightVEdge U (θ - offsetCast U z) (x - z) = cellRightVEdge U θ x := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    simp [cellRightVEdge, localFaceCoordinate, offsetCast, localCoordinate_translate]

/-- Raw horizontal flux, before averaging over the independent offset. -/
def tiledHorizontalFluxData (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) : ℝ :=
  Rect.coordWeight U.n (gridHEdge U θ x).2 *
      localFlux U ν hν (cellFaceData U θ x H) P (Sum.inl (gridHEdge U θ x)) +
    if localCoordinate θ.2 x.2 = 0 then
      Rect.coordWeight U.n (cellTopHEdge U θ x).2 *
        localFlux U ν hν (cellFaceData U θ (x - step 1) H) P
          (Sum.inl (cellTopHEdge U θ x))
    else 0

/-- Raw vertical flux, before averaging over the independent offset. -/
def tiledVerticalFluxData (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) : ℝ :=
  Rect.coordWeight U.m (gridVEdge U θ x).1 *
      localFlux U ν hν (cellFaceData U θ x H) P (Sum.inr (gridVEdge U θ x)) +
    if localCoordinate θ.1 x.1 = 0 then
      Rect.coordWeight U.m (cellRightVEdge U θ x).1 *
        localFlux U ν hν (cellFaceData U θ (x - step 0) H) P
          (Sum.inr (cellRightVEdge U θ x))
    else 0

/-- Positive-axis physical flux on all lattice bonds. -/
def tiledFluxData (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (i : Axis) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) : ℝ :=
  match i with
  | 0 => tiledHorizontalFluxData U ν hν P H θ x
  | 1 => tiledVerticalFluxData U ν hν P H θ x

/-- The scalar environment/offset observable for physical flux. -/
def tiledFluxValue (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  tiledFluxData U ν hν P i (G.data.toFun a.1) a.2 x

lemma coordWeight_localVertex_eq_one {N : ℕ} [NeZero N]
    (θ : ZMod N) (x : ℤ) (hx : localCoordinate θ x ≠ 0) :
    Rect.coordWeight N (localVertexCoordinate θ x) = 1 := by
  simp [Rect.coordWeight, localVertexCoordinate, hx, (localCoordinate_lt θ x).ne]

/-- Away from a perpendicular seam, horizontal flux is literally the
selected cell's minimizing flux (with coefficient one). -/
theorem tiledHorizontalFluxData_of_nonboundary
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice)
    (hx : localCoordinate θ.2 x.2 ≠ 0) :
    tiledHorizontalFluxData U ν hν P H θ x =
      localFlux U ν hν (cellFaceData U θ x H) P (Sum.inl (gridHEdge U θ x)) := by
  unfold tiledHorizontalFluxData
  rw [if_neg hx, add_zero]
  have hw : Rect.coordWeight U.n (gridHEdge U θ x).2 = 1 :=
    coordWeight_localVertex_eq_one θ.2 x.2 hx
  rw [hw, one_mul]

/-- On a perpendicular seam, horizontal flux is the exact equal-weight
average of the lower and upper incident cells. -/
theorem tiledHorizontalFluxData_of_boundary
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice)
    (hx : localCoordinate θ.2 x.2 = 0) :
    tiledHorizontalFluxData U ν hν P H θ x =
      (1 / 2 : ℝ) *
          localFlux U ν hν (cellFaceData U θ x H) P (Sum.inl (gridHEdge U θ x)) +
        (1 / 2 : ℝ) *
          localFlux U ν hν (cellFaceData U θ (x - step 1) H) P
            (Sum.inl (cellTopHEdge U θ x)) := by
  unfold tiledHorizontalFluxData
  rw [if_pos hx]
  have hw : Rect.coordWeight U.n (gridHEdge U θ x).2 = 1 / 2 := by
    simp [Rect.coordWeight, gridHEdge, localVertexCoordinate, hx]
  have ht : Rect.coordWeight U.n (cellTopHEdge U θ x).2 = 1 / 2 := by
    simp [Rect.coordWeight, cellTopHEdge]
  rw [hw, ht]

/-- Away from a perpendicular seam, vertical flux is the selected cell's
minimizing flux. -/
theorem tiledVerticalFluxData_of_nonboundary
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice)
    (hx : localCoordinate θ.1 x.1 ≠ 0) :
    tiledVerticalFluxData U ν hν P H θ x =
      localFlux U ν hν (cellFaceData U θ x H) P (Sum.inr (gridVEdge U θ x)) := by
  unfold tiledVerticalFluxData
  rw [if_neg hx, add_zero]
  have hw : Rect.coordWeight U.m (gridVEdge U θ x).1 = 1 :=
    coordWeight_localVertex_eq_one θ.1 x.1 hx
  rw [hw, one_mul]

/-- Exact equal-weight vertical seam gluing. -/
theorem tiledVerticalFluxData_of_boundary
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice)
    (hx : localCoordinate θ.1 x.1 = 0) :
    tiledVerticalFluxData U ν hν P H θ x =
      (1 / 2 : ℝ) *
          localFlux U ν hν (cellFaceData U θ x H) P (Sum.inr (gridVEdge U θ x)) +
        (1 / 2 : ℝ) *
          localFlux U ν hν (cellFaceData U θ (x - step 0) H) P
            (Sum.inr (cellRightVEdge U θ x)) := by
  unfold tiledVerticalFluxData
  rw [if_pos hx]
  have hw : Rect.coordWeight U.m (gridVEdge U θ x).1 = 1 / 2 := by
    simp [Rect.coordWeight, gridVEdge, localVertexCoordinate, hx]
  have ht : Rect.coordWeight U.m (cellRightVEdge U θ x).1 = 1 / 2 := by
    simp [Rect.coordWeight, cellRightVEdge]
  rw [hw, ht]

lemma tiledHorizontalFluxValue_translate (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (z x : Lattice)
    (a : Environment × GridOffset U) :
    tiledFluxValue G U ν hν P 0 (jointTranslate U z a) (x - z) =
      tiledFluxValue G U ν hν P 0 a x := by
  have hprevpoint : x - z - step 1 = (x - step 1) - z := by abel
  have hoffset : (jointTranslate U z a).2 = a.2 - offsetCast U z := by
    rcases a with ⟨ω, θ⟩
    rfl
  have hdata (y : Lattice) :
      cellFaceData U (a.2 - offsetCast U z) (y - z)
          (G.data.toFun (translate z a.1)) =
        cellFaceData U a.2 y (G.data.toFun a.1) := by
    exact fieldCellFaceData_translate G U z y a
  have hb : localCoordinate (a.2 - offsetCast U z).2 (x - z).2 =
      localCoordinate a.2.2 x.2 := by
    change localCoordinate (a.2.2 - (z.2 : ZMod U.n)) (x.2 - z.2) = _
    exact localCoordinate_translate _ _ _
  change tiledHorizontalFluxData U ν hν P (G.data.toFun (translate z a.1))
      (jointTranslate U z a).2 (x - z) =
    tiledHorizontalFluxData U ν hν P (G.data.toFun a.1) a.2 x
  rw [hoffset]
  unfold tiledHorizontalFluxData
  rw [hdata x, hprevpoint, hdata (x - step 1)]
  rw [gridHEdge_translate, cellTopHEdge_translate, hb]

lemma tiledVerticalFluxValue_translate (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (z x : Lattice)
    (a : Environment × GridOffset U) :
    tiledFluxValue G U ν hν P 1 (jointTranslate U z a) (x - z) =
      tiledFluxValue G U ν hν P 1 a x := by
  have hprevpoint : x - z - step 0 = (x - step 0) - z := by abel
  have hoffset : (jointTranslate U z a).2 = a.2 - offsetCast U z := by
    rcases a with ⟨ω, θ⟩
    rfl
  have hdata (y : Lattice) :
      cellFaceData U (a.2 - offsetCast U z) (y - z)
          (G.data.toFun (translate z a.1)) =
        cellFaceData U a.2 y (G.data.toFun a.1) := by
    exact fieldCellFaceData_translate G U z y a
  have hb : localCoordinate (a.2 - offsetCast U z).1 (x - z).1 =
      localCoordinate a.2.1 x.1 := by
    change localCoordinate (a.2.1 - (z.1 : ZMod U.m)) (x.1 - z.1) = _
    exact localCoordinate_translate _ _ _
  change tiledVerticalFluxData U ν hν P (G.data.toFun (translate z a.1))
      (jointTranslate U z a).2 (x - z) =
    tiledVerticalFluxData U ν hν P (G.data.toFun a.1) a.2 x
  rw [hoffset]
  unfold tiledVerticalFluxData
  rw [hdata x, hprevpoint, hdata (x - step 0)]
  rw [gridVEdge_translate, cellRightVEdge_translate, hb]

theorem tiledFluxValue_translate (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (z x : Lattice)
    (a : Environment × GridOffset U) :
    tiledFluxValue G U ν hν P i (jointTranslate U z a) (x - z) =
      tiledFluxValue G U ν hν P i a x := by
  fin_cases i
  · exact tiledHorizontalFluxValue_translate G U ν hν P z x a
  · exact tiledVerticalFluxValue_translate G U ν hν P z x a

/-- Complex representative of the boundary-weighted physical flux. -/
def tiledFluxComplex (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Environment × GridOffset U) (x : Lattice) : ℂ :=
  (tiledFluxValue G U ν hν P i a x : ℂ)

/-- Actual complex `L²` physical flux objects on the independent law. -/
noncomputable def tiledFluxL2 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    Lp ℂ 2 (jointLaw D U) :=
  (fieldOffsetMap G U).toLp (μ := jointLaw D U) 2 (fun Hθ =>
    (tiledFluxData U ν hν P i Hθ.1 Hθ.2 x : ℂ))

lemma coeFn_tiledFluxL2 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    tiledFluxL2 D G U ν hν P i x =ᵐ[jointLaw D U] fun a =>
      tiledFluxComplex G U ν hν P i a x :=
  (fieldOffsetMap G U).coeFn_toLp (μ := jointLaw D U) 2 _

/-- Exact `L²` translation covariance of the glued physical flux. -/
theorem jointTranslateLp_tiledFluxL2 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (z x : Lattice) :
    jointTranslateLp D U 2 z (tiledFluxL2 D G U ν hν P i x) =
      tiledFluxL2 D G U ν hν P i (x + z) := by
  apply Lp.ext
  filter_upwards [coeFn_jointTranslateLp D U 2 z (tiledFluxL2 D G U ν hν P i x),
    coeFn_tiledFluxL2 D G U ν hν P i (x + z),
    (measurePreserving_jointTranslate D U z).quasiMeasurePreserving.ae
      (coeFn_tiledFluxL2 D G U ν hν P i x)] with a htrans hright hleft
  rw [htrans, hleft, hright]
  have h := tiledFluxValue_translate G U ν hν P i z (x + z) a
  simpa only [tiledFluxComplex, add_sub_cancel_right] using
    congrArg (fun r : ℝ => (r : ℂ)) h

/-- Expected physical cell-flux mean under the actual independent offset law.
This is the minimizing `localFlux`, not `localCorrectorFlux` (`celflux`). -/
theorem integral_tiledCellFlux_mean (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    ∫ a, datumMean U (localFlux U ν hν (fieldCellFaceData G U a x) P)
      ∂jointLaw D U = WithLp.snd P := by
  simpa only [fieldCellDataMap_toFun] using
    (integral_localFlux_mean (μ := jointLaw D U)
      (fieldCellDataMap G U x) ν hν P)

#print axioms tiledHorizontalFluxData_of_nonboundary
#print axioms tiledHorizontalFluxData_of_boundary
#print axioms tiledVerticalFluxData_of_nonboundary
#print axioms tiledVerticalFluxData_of_boundary
#print axioms tiledFluxValue_translate
#print axioms tiledFluxL2
#print axioms jointTranslateLp_tiledFluxL2
#print axioms integral_tiledCellFlux_mean

end
end SquareIce.InfiniteVolume.StationaryCellTrial
