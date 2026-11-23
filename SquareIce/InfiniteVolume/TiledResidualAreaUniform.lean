import SquareIce.InfiniteVolume.TiledResidualEnergy

/-!
# Area-uniform offset averaging of the tiled residual

The single-edge estimate in `TiledResidualEnergy` is deliberately rough. This
module instead integrates the two incident terms before estimating a coordinate
by the full cell norm. Fixed-offset stationarity and a finite residue change
of variables turn the two terms into the exact weighted cell edge sums.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance areaUniformNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance areaUniformNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance areaUniformOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- At every fixed offset, the entire local face configuration has the same
environment law at every lattice anchor. The translated offset is zero since
an anchor is congruent to the original offset. -/
theorem integral_fieldCellObservable_fixedOffset
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (Φ : (Rect.Face U → ℝ) → ℝ) (θ : GridOffset U) (x : Lattice) :
    (∫ ω, Φ (fieldCellFaceData G U (ω, θ) x) ∂D.π) =
      ∫ ω, Φ (fieldCellFaceData G U (ω, 0) 0) ∂D.π := by
  let z : Lattice := cellAnchor U θ x
  have hz : offsetCast U z = θ := offsetCast_cellAnchor U θ x
  have hz1 : localCoordinate θ.1 z.1 = 0 := by
    have h := congrArg Prod.fst hz
    change localCoordinate θ.1 z.1 = 0
    unfold localCoordinate
    rw [show (z.1 : ZMod U.m) = θ.1 from h]
    simp
  have hz2 : localCoordinate θ.2 z.2 = 0 := by
    have h := congrArg Prod.snd hz
    change localCoordinate θ.2 z.2 = 0
    unfold localCoordinate
    rw [show (z.2 : ZMod U.n) = θ.2 from h]
    simp
  have hzz : cellAnchor U θ z = z := by
    apply Prod.ext <;> simp [cellAnchor, hz1, hz2]
  have hanchor : cellAnchor U θ x = cellAnchor U θ z := by
    change z = cellAnchor U θ z
    exact hzz.symm
  have hcell (ω : Environment) :
      fieldCellFaceData G U (ω, θ) x = fieldCellFaceData G U (ω, θ) z := by
    exact cellFaceData_of_anchor_eq U θ x z (G.data.toFun ω) hanchor
  have htrans (ω : Environment) :
      fieldCellFaceData G U (ω, θ) z =
        fieldCellFaceData G U (translate z ω, 0) 0 := by
    have h := fieldCellFaceData_translate G U z z (ω, θ)
    simp only [sub_self] at h
    change fieldCellFaceData G U (translate z ω, θ - offsetCast U z) 0 = _ at h
    rw [hz] at h
    simpa using h.symm
  calc
    (∫ ω, Φ (fieldCellFaceData G U (ω, θ) x) ∂D.π) =
        ∫ ω, Φ (fieldCellFaceData G U (ω, θ) z) ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => congrArg Φ (hcell ω))
    _ = ∫ ω, Φ (fieldCellFaceData G U (translate z ω, 0) 0) ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => congrArg Φ (htrans ω))
    _ = ∫ ω, Φ (fieldCellFaceData G U (ω, 0) 0) ∂D.π := by
      change (∫ x, (fun η : Environment =>
        Φ (fieldCellFaceData G U (η, 0) 0)) ((translateEquiv z) x) ∂D.π) = _
      exact MeasurePreserving.integral_comp' (G := ℝ)
        (f := translateEquiv z) (D.stationary z)
        (fun η : Environment => Φ (fieldCellFaceData G U (η, 0) 0))

/-- The remainder-coordinate map is a bijection onto the local face indices. -/
def localFaceEquiv {N : ℕ} [NeZero N] (x : ℤ) : ZMod N ≃ Fin N where
  toFun θ := localFaceCoordinate θ x
  invFun i := (x : ZMod N) - (i.val : ZMod N)
  left_inv θ := by
    change (x : ZMod N) -
      (((((x : ZMod N) - θ).val : ℕ) : ZMod N)) = θ
    rw [ZMod.natCast_zmod_val]
    abel
  right_inv i := by
    apply Fin.ext
    change (((x : ZMod N) - ((x : ZMod N) - (i.val : ZMod N))).val) = i.val
    rw [show (x : ZMod N) - ((x : ZMod N) - (i.val : ZMod N)) =
      (i.val : ZMod N) by abel]
    exact ZMod.val_cast_of_lt i.isLt

/-- Joint integral of an observable independent of the offset. -/
theorem integral_jointLaw_comp_fst (D : StationaryModel) (U : Rect)
    (f : Environment → ℝ) (hf : Integrable (fun a : Environment × GridOffset U => f a.1)
      (jointLaw D U)) :
    (∫ a, f a.1 ∂jointLaw D U) = ∫ ω, f ω ∂D.π := by
  rw [integral_prod_symm _ hf]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul]

namespace AreaUniformBookkeeping

/-- Reindex a grid offset by the two local face coordinates at a fixed point. -/
def offsetEquiv (U : Rect) (x : Lattice) : GridOffset U ≃ Fin U.m × Fin U.n :=
  (localFaceEquiv x.1).prodCongr (localFaceEquiv x.2)

lemma gridHEdge_offsetEquiv (U : Rect) (θ : GridOffset U) (x : Lattice) :
    gridHEdge U θ x =
      ((offsetEquiv U x θ).1, (offsetEquiv U x θ).2.castSucc) := by
  apply Prod.ext <;> apply Fin.ext <;> rfl

lemma cellTopHEdge_offsetEquiv (U : Rect) (θ : GridOffset U) (x : Lattice) :
    cellTopHEdge U θ x = ((offsetEquiv U x θ).1, Fin.last U.n) := by
  apply Prod.ext <;> apply Fin.ext <;> rfl

lemma gridVEdge_offsetEquiv (U : Rect) (θ : GridOffset U) (x : Lattice) :
    gridVEdge U θ x =
      ((offsetEquiv U x θ).1.castSucc, (offsetEquiv U x θ).2) := by
  apply Prod.ext <;> apply Fin.ext <;> rfl

lemma cellRightVEdge_offsetEquiv (U : Rect) (θ : GridOffset U) (x : Lattice) :
    cellRightVEdge U θ x = (Fin.last U.m, (offsetEquiv U x θ).2) := by
  apply Prod.ext <;> apply Fin.ext <;> rfl

lemma seam_one_offsetEquiv (U : Rect) (θ : GridOffset U) (x : Lattice) :
    localCoordinate (N := U.n) θ.2 x.2 = 0 ↔ (offsetEquiv U x θ).2 = 0 := by
  change (offsetEquiv U x θ).2.val = 0 ↔ (offsetEquiv U x θ).2 = 0
  exact Fin.val_eq_zero_iff

lemma seam_zero_offsetEquiv (U : Rect) (θ : GridOffset U) (x : Lattice) :
    localCoordinate (N := U.m) θ.1 x.1 = 0 ↔ (offsetEquiv U x θ).1 = 0 := by
  change (offsetEquiv U x θ).1.val = 0 ↔ (offsetEquiv U x θ).1 = 0
  exact Fin.val_eq_zero_iff

/-- Exact horizontal incidence sum. The selected term supplies all lower and
interior copies; the predecessor term, present only at the zero residue,
supplies the final (top) copy with its half weight. -/
theorem sum_horizontal_incidence (U : Rect) (x : Lattice)
    (Ψ : Rect.HEdge U → ℝ) :
    (∑ θ : GridOffset U, (
      Rect.coordWeight U.n (gridHEdge U θ x).2 * Ψ (gridHEdge U θ x) +
        (if localCoordinate (N := U.n) θ.2 x.2 = 0 then
          Rect.coordWeight U.n (cellTopHEdge U θ x).2 * Ψ (cellTopHEdge U θ x)
        else 0))) =
      ∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 * Ψ e := by
  classical
  let E := offsetEquiv U x
  let A : Fin U.m × Fin U.n → ℝ := fun q =>
    Rect.coordWeight U.n q.2.castSucc * Ψ (q.1, q.2.castSucc)
  let B : Fin U.m × Fin U.n → ℝ := fun q =>
    if q.2 = 0 then Rect.coordWeight U.n (Fin.last U.n) * Ψ (q.1, Fin.last U.n)
    else 0
  calc
    (∑ θ : GridOffset U, (
      Rect.coordWeight U.n (gridHEdge U θ x).2 * Ψ (gridHEdge U θ x) +
        (if localCoordinate (N := U.n) θ.2 x.2 = 0 then
          Rect.coordWeight U.n (cellTopHEdge U θ x).2 * Ψ (cellTopHEdge U θ x)
        else 0))) = (∑ θ : GridOffset U, (A (E θ) + B (E θ))) := by
      apply Finset.sum_congr rfl
      intro θ _
      rw [gridHEdge_offsetEquiv, cellTopHEdge_offsetEquiv]
      simp only [A, B, E]
      rw [show (if localCoordinate (N := U.n) θ.2 x.2 = 0 then
          Rect.coordWeight U.n (Fin.last U.n) *
            Ψ ((offsetEquiv U x θ).1, Fin.last U.n) else 0) =
        if (offsetEquiv U x θ).2 = 0 then
          Rect.coordWeight U.n (Fin.last U.n) *
            Ψ ((offsetEquiv U x θ).1, Fin.last U.n) else 0 by
        simp only [seam_one_offsetEquiv]]
    _ = (∑ q : Fin U.m × Fin U.n, (A q + B q)) := Equiv.sum_comp E (fun q => A q + B q)
    _ = (∑ q : Fin U.m × Fin U.n, A q) + (∑ q : Fin U.m × Fin U.n, B q) := by
      rw [Finset.sum_add_distrib]
    _ = ∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 * Ψ e := by
      simp only [Fintype.sum_prod_type]
      rw [show (∑ i : Fin U.m, ∑ j : Fin U.n, B (i, j)) =
          ∑ i : Fin U.m, Rect.coordWeight U.n (Fin.last U.n) *
            Ψ (i, Fin.last U.n) by
        apply Finset.sum_congr rfl
        intro i _
        simp [B]]
      simp only [A]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact (Fin.sum_univ_castSucc (fun j : Fin (U.n + 1) =>
        Rect.coordWeight U.n j * Ψ (i, j))).symm

/-- Exact vertical counterpart, with the right-boundary half copy supplied on
zero horizontal residue. -/
theorem sum_vertical_incidence (U : Rect) (x : Lattice)
    (Ψ : Rect.VEdge U → ℝ) :
    (∑ θ : GridOffset U, (
      Rect.coordWeight U.m (gridVEdge U θ x).1 * Ψ (gridVEdge U θ x) +
        (if localCoordinate (N := U.m) θ.1 x.1 = 0 then
          Rect.coordWeight U.m (cellRightVEdge U θ x).1 * Ψ (cellRightVEdge U θ x)
        else 0))) =
      ∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 * Ψ e := by
  classical
  let E := offsetEquiv U x
  let A : Fin U.m × Fin U.n → ℝ := fun q =>
    Rect.coordWeight U.m q.1.castSucc * Ψ (q.1.castSucc, q.2)
  let B : Fin U.m × Fin U.n → ℝ := fun q =>
    if q.1 = 0 then Rect.coordWeight U.m (Fin.last U.m) * Ψ (Fin.last U.m, q.2)
    else 0
  calc
    (∑ θ : GridOffset U, (
      Rect.coordWeight U.m (gridVEdge U θ x).1 * Ψ (gridVEdge U θ x) +
        (if localCoordinate (N := U.m) θ.1 x.1 = 0 then
          Rect.coordWeight U.m (cellRightVEdge U θ x).1 * Ψ (cellRightVEdge U θ x)
        else 0))) = (∑ θ : GridOffset U, (A (E θ) + B (E θ))) := by
      apply Finset.sum_congr rfl
      intro θ _
      rw [gridVEdge_offsetEquiv, cellRightVEdge_offsetEquiv]
      simp only [A, B, E]
      rw [show (if localCoordinate (N := U.m) θ.1 x.1 = 0 then
          Rect.coordWeight U.m (Fin.last U.m) *
            Ψ (Fin.last U.m, (offsetEquiv U x θ).2) else 0) =
        if (offsetEquiv U x θ).1 = 0 then
          Rect.coordWeight U.m (Fin.last U.m) *
            Ψ (Fin.last U.m, (offsetEquiv U x θ).2) else 0 by
        simp only [seam_zero_offsetEquiv]]
    _ = (∑ q : Fin U.m × Fin U.n, (A q + B q)) := Equiv.sum_comp E (fun q => A q + B q)
    _ = (∑ q : Fin U.m × Fin U.n, A q) + (∑ q : Fin U.m × Fin U.n, B q) := by
      rw [Finset.sum_add_distrib]
    _ = ∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 * Ψ e := by
      simp only [Fintype.sum_prod_type]
      rw [show (∑ i : Fin U.m, ∑ j : Fin U.n, B (i, j)) =
          ∑ j : Fin U.n,
            Rect.coordWeight U.m (Fin.last U.m) * Ψ (Fin.last U.m, j) by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        simp [B]]
      simp only [A]
      exact (Fin.sum_univ_castSucc (fun i : Fin (U.m + 1) =>
        ∑ j : Fin U.n, Rect.coordWeight U.m i * Ψ (i, j))).symm



end AreaUniformBookkeeping

/-- Local face data at a fixed offset and anchor, as a finite-range
environment observable. -/
def fieldCellDataFixedMap (G : FiniteRangeFaceField) (U : Rect)
    (θ : GridOffset U) (x : Lattice) : FiniteRangeMap Environment (Rect.Face U → ℝ) :=
  G.data.map (fun H => cellFaceData U θ x H)

lemma fieldCellDataFixedMap_toFun (G : FiniteRangeFaceField) (U : Rect)
    (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    (fieldCellDataFixedMap G U θ x).toFun ω = fieldCellFaceData G U (ω, θ) x := rfl

/-- The general exact measured horizontal incidence formula. -/
theorem integral_horizontalCellIncidence
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (Φ : (Rect.Face U → ℝ) → Rect.HEdge U → ℝ) (x : Lattice)
    (hi : Integrable (fun a : Environment × GridOffset U =>
      Rect.coordWeight U.n (gridHEdge U a.2 x).2 *
          Φ (fieldCellFaceData G U a x) (gridHEdge U a.2 x) +
        (if localCoordinate (N := U.n) a.2.2 x.2 = 0 then
          Rect.coordWeight U.n (cellTopHEdge U a.2 x).2 *
            Φ (fieldCellFaceData G U a (x - step 1)) (cellTopHEdge U a.2 x)
        else 0)) (jointLaw D U)) :
    (∫ a, (Rect.coordWeight U.n (gridHEdge U a.2 x).2 *
          Φ (fieldCellFaceData G U a x) (gridHEdge U a.2 x) +
        (if localCoordinate (N := U.n) a.2.2 x.2 = 0 then
          Rect.coordWeight U.n (cellTopHEdge U a.2 x).2 *
            Φ (fieldCellFaceData G U a (x - step 1)) (cellTopHEdge U a.2 x)
        else 0)) ∂jointLaw D U) =
      (Rect.area U)⁻¹ * ∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
        (∫ ω, Φ (fieldCellFaceData G U (ω, 0) 0) e ∂D.π) := by
  let Ψ : Rect.HEdge U → ℝ := fun e =>
    ∫ ω, Φ (fieldCellFaceData G U (ω, 0) 0) e ∂D.π
  have hθ (θ : GridOffset U) :
      (∫ ω, (Rect.coordWeight U.n (gridHEdge U θ x).2 *
          Φ (fieldCellFaceData G U (ω, θ) x) (gridHEdge U θ x) +
        (if localCoordinate (N := U.n) θ.2 x.2 = 0 then
          Rect.coordWeight U.n (cellTopHEdge U θ x).2 *
            Φ (fieldCellFaceData G U (ω, θ) (x - step 1)) (cellTopHEdge U θ x)
        else 0)) ∂D.π) =
      Rect.coordWeight U.n (gridHEdge U θ x).2 * Ψ (gridHEdge U θ x) +
        (if localCoordinate (N := U.n) θ.2 x.2 = 0 then
          Rect.coordWeight U.n (cellTopHEdge U θ x).2 * Ψ (cellTopHEdge U θ x)
        else 0) := by
    have hiC : Integrable (fun ω => Φ (fieldCellFaceData G U (ω, θ) x)
        (gridHEdge U θ x)) D.π :=
      (fieldCellDataFixedMap G U θ x).integrable_comp
        (fun g => Φ g (gridHEdge U θ x))
    have hiP : Integrable (fun ω => Φ (fieldCellFaceData G U (ω, θ) (x - step 1))
        (cellTopHEdge U θ x)) D.π :=
      (fieldCellDataFixedMap G U θ (x - step 1)).integrable_comp
        (fun g => Φ g (cellTopHEdge U θ x))
    by_cases hb : localCoordinate (N := U.n) θ.2 x.2 = 0
    · simp only [hb, if_pos]
      rw [integral_add (hiC.const_mul _) (hiP.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_fieldCellObservable_fixedOffset D G U
          (fun g => Φ g (gridHEdge U θ x)) θ x,
        integral_fieldCellObservable_fixedOffset D G U
          (fun g => Φ g (cellTopHEdge U θ x)) θ (x - step 1)]
    · simp only [hb, if_false, add_zero]
      rw [integral_const_mul,
        integral_fieldCellObservable_fixedOffset D G U
          (fun g => Φ g (gridHEdge U θ x)) θ x]
  rw [integral_prod_symm _ hi, integral_offset_eq_area_inv_sum]
  simp_rw [hθ]
  congr 1
  simpa only [Fintype.sum_prod_type] using
    AreaUniformBookkeeping.sum_horizontal_incidence U x Ψ

/-- The general exact measured vertical incidence formula. -/
theorem integral_verticalCellIncidence
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (Φ : (Rect.Face U → ℝ) → Rect.VEdge U → ℝ) (x : Lattice)
    (hi : Integrable (fun a : Environment × GridOffset U =>
      Rect.coordWeight U.m (gridVEdge U a.2 x).1 *
          Φ (fieldCellFaceData G U a x) (gridVEdge U a.2 x) +
        (if localCoordinate (N := U.m) a.2.1 x.1 = 0 then
          Rect.coordWeight U.m (cellRightVEdge U a.2 x).1 *
            Φ (fieldCellFaceData G U a (x - step 0)) (cellRightVEdge U a.2 x)
        else 0)) (jointLaw D U)) :
    (∫ a, (Rect.coordWeight U.m (gridVEdge U a.2 x).1 *
          Φ (fieldCellFaceData G U a x) (gridVEdge U a.2 x) +
        (if localCoordinate (N := U.m) a.2.1 x.1 = 0 then
          Rect.coordWeight U.m (cellRightVEdge U a.2 x).1 *
            Φ (fieldCellFaceData G U a (x - step 0)) (cellRightVEdge U a.2 x)
        else 0)) ∂jointLaw D U) =
      (Rect.area U)⁻¹ * ∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
        (∫ ω, Φ (fieldCellFaceData G U (ω, 0) 0) e ∂D.π) := by
  let Ψ : Rect.VEdge U → ℝ := fun e =>
    ∫ ω, Φ (fieldCellFaceData G U (ω, 0) 0) e ∂D.π
  have hθ (θ : GridOffset U) :
      (∫ ω, (Rect.coordWeight U.m (gridVEdge U θ x).1 *
          Φ (fieldCellFaceData G U (ω, θ) x) (gridVEdge U θ x) +
        (if localCoordinate (N := U.m) θ.1 x.1 = 0 then
          Rect.coordWeight U.m (cellRightVEdge U θ x).1 *
            Φ (fieldCellFaceData G U (ω, θ) (x - step 0)) (cellRightVEdge U θ x)
        else 0)) ∂D.π) =
      Rect.coordWeight U.m (gridVEdge U θ x).1 * Ψ (gridVEdge U θ x) +
        (if localCoordinate (N := U.m) θ.1 x.1 = 0 then
          Rect.coordWeight U.m (cellRightVEdge U θ x).1 * Ψ (cellRightVEdge U θ x)
        else 0) := by
    have hiC : Integrable (fun ω => Φ (fieldCellFaceData G U (ω, θ) x)
        (gridVEdge U θ x)) D.π :=
      (fieldCellDataFixedMap G U θ x).integrable_comp
        (fun g => Φ g (gridVEdge U θ x))
    have hiP : Integrable (fun ω => Φ (fieldCellFaceData G U (ω, θ) (x - step 0))
        (cellRightVEdge U θ x)) D.π :=
      (fieldCellDataFixedMap G U θ (x - step 0)).integrable_comp
        (fun g => Φ g (cellRightVEdge U θ x))
    by_cases hb : localCoordinate (N := U.m) θ.1 x.1 = 0
    · simp only [hb, if_pos]
      rw [integral_add (hiC.const_mul _) (hiP.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_fieldCellObservable_fixedOffset D G U
          (fun g => Φ g (gridVEdge U θ x)) θ x,
        integral_fieldCellObservable_fixedOffset D G U
          (fun g => Φ g (cellRightVEdge U θ x)) θ (x - step 0)]
    · simp only [hb, if_false, add_zero]
      rw [integral_const_mul,
        integral_fieldCellObservable_fixedOffset D G U
          (fun g => Φ g (gridVEdge U θ x)) θ x]
  rw [integral_prod_symm _ hi, integral_offset_eq_area_inv_sum]
  simp_rw [hθ]
  congr 1
  simpa only [Fintype.sum_prod_type] using
    AreaUniformBookkeeping.sum_vertical_incidence U x Ψ

/-- A local observable at the zero anchor under the joint law has the same
expectation as its zero-offset environment section. -/
theorem integral_fieldCellObservable_atZero_eq_fixedOffset
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (Φ : (Rect.Face U → ℝ) → ℝ) :
    (∫ a, Φ (fieldCellFaceData G U a 0) ∂jointLaw D U) =
      ∫ ω, Φ (fieldCellFaceData G U (ω, 0) 0) ∂D.π := by
  have hi : Integrable (fun a => Φ (fieldCellFaceData G U a 0)) (jointLaw D U) :=
    (fieldCellDataMap G U 0).integrable_comp Φ
  rw [integral_prod_symm _ hi]
  simp_rw [integral_fieldCellObservable_fixedOffset D G U Φ]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul]



/-- The local minimizing-field difference whose area-normalized energy appears
in `celiso`. -/
def localDifference (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) : Rect.EdgeField U :=
  localGradient U ν hν g P - localResidual U ν hν g P

/-- The two physical horizontal incident-square terms, retaining their exact
boundary weights and seam indicator. -/
def tiledIncidentZeroSqData (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) : ℝ :=
  Rect.coordWeight U.n (gridHEdge U θ x).2 *
      (localDifference U ν hν (cellFaceData U θ x H) P
        (Sum.inl (gridHEdge U θ x))) ^ 2 +
    (if localCoordinate θ.2 x.2 = 0 then
      Rect.coordWeight U.n (cellTopHEdge U θ x).2 *
        (localDifference U ν hν (cellFaceData U θ (x - step 1) H) P
          (Sum.inl (cellTopHEdge U θ x))) ^ 2
    else 0)

/-- The two physical vertical incident-square terms. -/
def tiledIncidentOneSqData (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) : ℝ :=
  Rect.coordWeight U.m (gridVEdge U θ x).1 *
      (localDifference U ν hν (cellFaceData U θ x H) P
        (Sum.inr (gridVEdge U θ x))) ^ 2 +
    (if localCoordinate θ.1 x.1 = 0 then
      Rect.coordWeight U.m (cellRightVEdge U θ x).1 *
        (localDifference U ν hν (cellFaceData U θ (x - step 0) H) P
          (Sum.inr (cellRightVEdge U θ x))) ^ 2
    else 0)

/-- Sharp horizontal pointwise bound: convexity on a seam and the selected
value away from it. -/
theorem tiledResidualZData_zero_sq_le_incident
    (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    tiledResidualZData U ν hν P H 0 θ x ^ 2 ≤
      tiledIncidentZeroSqData U ν hν P H θ x := by
  rw [tiledResidualZData_eq_gluedCellData]
  by_cases hb : localCoordinate θ.2 x.2 = 0
  · have hw : Rect.coordWeight U.n (gridHEdge U θ x).2 = 1 / 2 := by
      simp [Rect.coordWeight, gridHEdge, localVertexCoordinate, hb]
    have ht : Rect.coordWeight U.n (cellTopHEdge U θ x).2 = 1 / 2 := by
      simp [Rect.coordWeight, cellTopHEdge]
    simp only [gluedCellData, gluedCellHorizontalData, hb, if_pos, hw, ht,
      tiledIncidentZeroSqData, localDifference]
    let a := (cellGradientData U ν hν P H θ x - cellResidualData U ν hν P H θ x)
      (Sum.inl (gridHEdge U θ x))
    let b := (cellGradientData U ν hν P H θ (x - step 1) -
      cellResidualData U ν hν P H θ (x - step 1))
        (Sum.inl (cellTopHEdge U θ x))
    change (1 / 2 * a + 1 / 2 * b) ^ 2 ≤ (1 / 2 : ℝ) * a ^ 2 + 1 / 2 * b ^ 2
    nlinarith [sq_nonneg (a - b)]
  · have hw : Rect.coordWeight U.n (gridHEdge U θ x).2 = 1 :=
      coordWeight_localVertex_eq_one θ.2 x.2 hb
    simp only [gluedCellData, gluedCellHorizontalData, hb, hw,
      tiledIncidentZeroSqData, localDifference]
    let a := (cellGradientData U ν hν P H θ x - cellResidualData U ν hν P H θ x)
      (Sum.inl (gridHEdge U θ x))
    change (1 * a + 0) ^ 2 ≤ (1 : ℝ) * a ^ 2 + 0
    simp

/-- Sharp vertical pointwise bound. -/
theorem tiledResidualZData_one_sq_le_incident
    (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    tiledResidualZData U ν hν P H 1 θ x ^ 2 ≤
      tiledIncidentOneSqData U ν hν P H θ x := by
  rw [tiledResidualZData_eq_gluedCellData]
  by_cases hb : localCoordinate θ.1 x.1 = 0
  · have hw : Rect.coordWeight U.m (gridVEdge U θ x).1 = 1 / 2 := by
      simp [Rect.coordWeight, gridVEdge, localVertexCoordinate, hb]
    have ht : Rect.coordWeight U.m (cellRightVEdge U θ x).1 = 1 / 2 := by
      simp [Rect.coordWeight, cellRightVEdge]
    simp only [gluedCellData, gluedCellVerticalData, hb, if_pos, hw, ht,
      tiledIncidentOneSqData, localDifference]
    let a := (cellGradientData U ν hν P H θ x - cellResidualData U ν hν P H θ x)
      (Sum.inr (gridVEdge U θ x))
    let b := (cellGradientData U ν hν P H θ (x - step 0) -
      cellResidualData U ν hν P H θ (x - step 0))
        (Sum.inr (cellRightVEdge U θ x))
    change (1 / 2 * a + 1 / 2 * b) ^ 2 ≤ (1 / 2 : ℝ) * a ^ 2 + 1 / 2 * b ^ 2
    nlinarith [sq_nonneg (a - b)]
  · have hw : Rect.coordWeight U.m (gridVEdge U θ x).1 = 1 :=
      coordWeight_localVertex_eq_one θ.1 x.1 hb
    simp only [gluedCellData, gluedCellVerticalData, hb, hw,
      tiledIncidentOneSqData, localDifference]
    let a := (cellGradientData U ν hν P H θ x - cellResidualData U ν hν P H θ x)
      (Sum.inr (gridVEdge U θ x))
    change (1 * a + 0) ^ 2 ≤ (1 : ℝ) * a ^ 2 + 0
    simp

/-- Finite-range integrability of the exact horizontal incident expression. -/
lemma integrable_tiledIncidentZeroSqData (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (x : Lattice) :
    Integrable (fun a : Environment × GridOffset U =>
      tiledIncidentZeroSqData U ν hν P (G.data.toFun a.1) a.2 x) (jointLaw D U) := by
  have hiC := ((fieldCellDataMap G U x).prodSnd).integrable_comp
    (μ := jointLaw D U) (fun gθ =>
      Rect.coordWeight U.n (gridHEdge U gθ.2 x).2 *
        (localDifference U ν hν gθ.1 P (Sum.inl (gridHEdge U gθ.2 x))) ^ 2)
  have hiP := ((fieldCellDataMap G U (x - step 1)).prodSnd).integrable_comp
    (μ := jointLaw D U) (fun gθ =>
      if localCoordinate gθ.2.2 x.2 = 0 then
        Rect.coordWeight U.n (cellTopHEdge U gθ.2 x).2 *
          (localDifference U ν hν gθ.1 P (Sum.inl (cellTopHEdge U gθ.2 x))) ^ 2
      else 0)
  exact hiC.add hiP

/-- Finite-range integrability of the exact vertical incident expression. -/
lemma integrable_tiledIncidentOneSqData (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (x : Lattice) :
    Integrable (fun a : Environment × GridOffset U =>
      tiledIncidentOneSqData U ν hν P (G.data.toFun a.1) a.2 x) (jointLaw D U) := by
  have hiC := ((fieldCellDataMap G U x).prodSnd).integrable_comp
    (μ := jointLaw D U) (fun gθ =>
      Rect.coordWeight U.m (gridVEdge U gθ.2 x).1 *
        (localDifference U ν hν gθ.1 P (Sum.inr (gridVEdge U gθ.2 x))) ^ 2)
  have hiP := ((fieldCellDataMap G U (x - step 0)).prodSnd).integrable_comp
    (μ := jointLaw D U) (fun gθ =>
      if localCoordinate gθ.2.1 x.1 = 0 then
        Rect.coordWeight U.m (cellRightVEdge U gθ.2 x).1 *
          (localDifference U ν hν gθ.1 P (Sum.inr (cellRightVEdge U gθ.2 x))) ^ 2
      else 0)
  exact hiC.add hiP



/-- Exact expectation of the horizontal physical incident-square expression. -/
theorem integral_tiledIncidentZeroSqData (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (x : Lattice) :
    (∫ a, tiledIncidentZeroSqData U ν hν P (G.data.toFun a.1) a.2 x
      ∂jointLaw D U) =
      (Rect.area U)⁻¹ * ∫ ω, Rect.horizontalEnergy U
        (localDifference U ν hν (fieldCellFaceData G U (ω, 0) 0) P) ∂D.π := by
  have hinc := integral_horizontalCellIncidence D G U
    (fun g e => (localDifference U ν hν g P (Sum.inl e)) ^ 2) x
    (integrable_tiledIncidentZeroSqData D G U ν hν P x)
  change (∫ a, tiledIncidentZeroSqData U ν hν P (G.data.toFun a.1) a.2 x
    ∂jointLaw D U) = _ at hinc
  rw [hinc]
  congr 1
  calc
    (∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
        (∫ ω, (localDifference U ν hν (fieldCellFaceData G U (ω, 0) 0) P
          (Sum.inl e)) ^ 2 ∂D.π)) =
        ∫ ω, ∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
          (localDifference U ν hν (fieldCellFaceData G U (ω, 0) 0) P
            (Sum.inl e)) ^ 2 ∂D.π := by
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
      · intro e _
        exact ((fieldCellDataFixedMap G U 0 0).integrable_comp
          (fun g => (localDifference U ν hν g P (Sum.inl e)) ^ 2)).const_mul _
    _ = ∫ ω, Rect.horizontalEnergy U
        (localDifference U ν hν (fieldCellFaceData G U (ω, 0) 0) P) ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => by simp only [Rect.horizontalEnergy, pow_two, mul_assoc])

/-- Exact expectation of the vertical physical incident-square expression. -/
theorem integral_tiledIncidentOneSqData (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (x : Lattice) :
    (∫ a, tiledIncidentOneSqData U ν hν P (G.data.toFun a.1) a.2 x
      ∂jointLaw D U) =
      (Rect.area U)⁻¹ * ∫ ω, Rect.verticalEnergy U
        (localDifference U ν hν (fieldCellFaceData G U (ω, 0) 0) P) ∂D.π := by
  have hinc := integral_verticalCellIncidence D G U
    (fun g e => (localDifference U ν hν g P (Sum.inr e)) ^ 2) x
    (integrable_tiledIncidentOneSqData D G U ν hν P x)
  change (∫ a, tiledIncidentOneSqData U ν hν P (G.data.toFun a.1) a.2 x
    ∂jointLaw D U) = _ at hinc
  rw [hinc]
  congr 1
  calc
    (∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
        (∫ ω, (localDifference U ν hν (fieldCellFaceData G U (ω, 0) 0) P
          (Sum.inr e)) ^ 2 ∂D.π)) =
        ∫ ω, ∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
          (localDifference U ν hν (fieldCellFaceData G U (ω, 0) 0) P
            (Sum.inr e)) ^ 2 ∂D.π := by
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
      · intro e _
        exact ((fieldCellDataFixedMap G U 0 0).integrable_comp
          (fun g => (localDifference U ν hν g P (Sum.inr e)) ^ 2)).const_mul _
    _ = ∫ ω, Rect.verticalEnergy U
        (localDifference U ν hν (fieldCellFaceData G U (ω, 0) 0) P) ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => by simp only [Rect.verticalEnergy, pow_two, mul_assoc])

/-- Dropping the other axis gives an area-normalized directional energy
bound by the full local norm. -/
lemma area_inv_mul_horizontalEnergy_le_norm_sq (U : Rect) (F : Rect.EdgeField U) :
    (Rect.area U)⁻¹ * Rect.horizontalEnergy U F ≤ ‖F‖ ^ 2 := by
  rw [Rect.norm_sq_eq_unnormalizedEnergy, Rect.unnormalizedEnergy_eq]
  have ha : 0 ≤ (Rect.area U)⁻¹ := inv_nonneg.mpr (Rect.area_pos U).le
  have hv := Rect.verticalEnergy_nonneg U F
  nlinarith

lemma area_inv_mul_verticalEnergy_le_norm_sq (U : Rect) (F : Rect.EdgeField U) :
    (Rect.area U)⁻¹ * Rect.verticalEnergy U F ≤ ‖F‖ ^ 2 := by
  rw [Rect.norm_sq_eq_unnormalizedEnergy, Rect.unnormalizedEnergy_eq]
  have ha : 0 ≤ (Rect.area U)⁻¹ := inv_nonneg.mpr (Rect.area_pos U).le
  have hh := Rect.horizontalEnergy_nonneg U F
  nlinarith



/-- Area-uniform horizontal residual moment bound. The physical residual and
its exact incident weights are unchanged; only offset averaging is used. -/
theorem integral_residualZ_zero_sq_le_localDifference_energy
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    (∫ a, (tiledResidualZValue G U ν hν P 0 a x) ^ 2 ∂jointLaw D U) ≤
      ∫ a, ‖localDifference U ν hν (fieldCellFaceData G U a 0) P‖ ^ 2
        ∂jointLaw D U := by
  have hiZ : Integrable (fun a => (tiledResidualZValue G U ν hν P 0 a x) ^ 2)
      (jointLaw D U) := by
    exact (fieldOffsetMap G U).integrable_comp (fun Hθ =>
      (tiledResidualZData U ν hν P Hθ.1 0 Hθ.2 x) ^ 2)
  have hiI := integrable_tiledIncidentZeroSqData D G U ν hν P x
  have hInt : (∫ a, (tiledResidualZValue G U ν hν P 0 a x) ^ 2 ∂jointLaw D U) ≤
      ∫ a, tiledIncidentZeroSqData U ν hν P (G.data.toFun a.1) a.2 x
        ∂jointLaw D U := by
    apply integral_mono hiZ hiI
    intro a
    exact tiledResidualZData_zero_sq_le_incident U ν hν P (G.data.toFun a.1) a.2 x
  calc
    (∫ a, (tiledResidualZValue G U ν hν P 0 a x) ^ 2 ∂jointLaw D U) ≤
        ∫ a, tiledIncidentZeroSqData U ν hν P (G.data.toFun a.1) a.2 x
          ∂jointLaw D U := hInt
    _ = (Rect.area U)⁻¹ * ∫ ω, Rect.horizontalEnergy U
        (localDifference U ν hν (fieldCellFaceData G U (ω, 0) 0) P) ∂D.π :=
      integral_tiledIncidentZeroSqData D G U ν hν P x
    _ ≤ ∫ ω, ‖localDifference U ν hν (fieldCellFaceData G U (ω, 0) 0) P‖ ^ 2
        ∂D.π := by
      rw [← integral_const_mul]
      apply integral_mono
      · exact ((fieldCellDataFixedMap G U 0 0).integrable_comp
          (fun g => Rect.horizontalEnergy U (localDifference U ν hν g P))).const_mul _
      · exact (fieldCellDataFixedMap G U 0 0).integrable_comp
          (fun g => ‖localDifference U ν hν g P‖ ^ 2)
      · intro ω
        exact area_inv_mul_horizontalEnergy_le_norm_sq U
          (localDifference U ν hν (fieldCellFaceData G U (ω, 0) 0) P)
    _ = ∫ a, ‖localDifference U ν hν (fieldCellFaceData G U a 0) P‖ ^ 2
        ∂jointLaw D U :=
      (integral_fieldCellObservable_atZero_eq_fixedOffset D G U
        (fun g => ‖localDifference U ν hν g P‖ ^ 2)).symm

/-- Area-uniform vertical residual moment bound. -/
theorem integral_residualZ_one_sq_le_localDifference_energy
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    (∫ a, (tiledResidualZValue G U ν hν P 1 a x) ^ 2 ∂jointLaw D U) ≤
      ∫ a, ‖localDifference U ν hν (fieldCellFaceData G U a 0) P‖ ^ 2
        ∂jointLaw D U := by
  have hiZ : Integrable (fun a => (tiledResidualZValue G U ν hν P 1 a x) ^ 2)
      (jointLaw D U) := by
    exact (fieldOffsetMap G U).integrable_comp (fun Hθ =>
      (tiledResidualZData U ν hν P Hθ.1 1 Hθ.2 x) ^ 2)
  have hiI := integrable_tiledIncidentOneSqData D G U ν hν P x
  have hInt : (∫ a, (tiledResidualZValue G U ν hν P 1 a x) ^ 2 ∂jointLaw D U) ≤
      ∫ a, tiledIncidentOneSqData U ν hν P (G.data.toFun a.1) a.2 x
        ∂jointLaw D U := by
    apply integral_mono hiZ hiI
    intro a
    exact tiledResidualZData_one_sq_le_incident U ν hν P (G.data.toFun a.1) a.2 x
  calc
    (∫ a, (tiledResidualZValue G U ν hν P 1 a x) ^ 2 ∂jointLaw D U) ≤
        ∫ a, tiledIncidentOneSqData U ν hν P (G.data.toFun a.1) a.2 x
          ∂jointLaw D U := hInt
    _ = (Rect.area U)⁻¹ * ∫ ω, Rect.verticalEnergy U
        (localDifference U ν hν (fieldCellFaceData G U (ω, 0) 0) P) ∂D.π :=
      integral_tiledIncidentOneSqData D G U ν hν P x
    _ ≤ ∫ ω, ‖localDifference U ν hν (fieldCellFaceData G U (ω, 0) 0) P‖ ^ 2
        ∂D.π := by
      rw [← integral_const_mul]
      apply integral_mono
      · exact ((fieldCellDataFixedMap G U 0 0).integrable_comp
          (fun g => Rect.verticalEnergy U (localDifference U ν hν g P))).const_mul _
      · exact (fieldCellDataFixedMap G U 0 0).integrable_comp
          (fun g => ‖localDifference U ν hν g P‖ ^ 2)
      · intro ω
        exact area_inv_mul_verticalEnergy_le_norm_sq U
          (localDifference U ν hν (fieldCellFaceData G U (ω, 0) 0) P)
    _ = ∫ a, ‖localDifference U ν hν (fieldCellFaceData G U a 0) P‖ ^ 2
        ∂jointLaw D U :=
      (integral_fieldCellObservable_atZero_eq_fixedOffset D G U
        (fun g => ‖localDifference U ν hν g P‖ ^ 2)).symm

/-- Horizontal `celiso` consequence with no rectangle-area factor. -/
theorem integral_residualZ_zero_sq_le_of_celiso_areaUniform
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (x : Lattice)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    ν * (∫ a, (tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p))
        0 a x) ^ 2 ∂jointLaw D U) ≤ s * d / 2 := by
  have hz := integral_residualZ_zero_sq_le_localDifference_energy D G U ν hν
    (FiniteCell.pair p (s • p)) x
  have he := integral_localDifference_sub_energy_of_celiso D G U ν hν p hp 0 hceliso
  calc
    ν * (∫ a, (tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p))
        0 a x) ^ 2 ∂jointLaw D U) ≤
        ν * (∫ a, ‖localDifference U ν hν (fieldCellFaceData G U a 0)
          (FiniteCell.pair p (s • p))‖ ^ 2 ∂jointLaw D U) :=
      mul_le_mul_of_nonneg_left hz hν.le
    _ = s * d / 2 := he

/-- Vertical `celiso` consequence with no rectangle-area factor. -/
theorem integral_residualZ_one_sq_le_of_celiso_areaUniform
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (x : Lattice)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    ν * (∫ a, (tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p))
        1 a x) ^ 2 ∂jointLaw D U) ≤ s * d / 2 := by
  have hz := integral_residualZ_one_sq_le_localDifference_energy D G U ν hν
    (FiniteCell.pair p (s • p)) x
  have he := integral_localDifference_sub_energy_of_celiso D G U ν hν p hp 0 hceliso
  calc
    ν * (∫ a, (tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p))
        1 a x) ^ 2 ∂jointLaw D U) ≤
        ν * (∫ a, ‖localDifference U ν hν (fieldCellFaceData G U a 0)
          (FiniteCell.pair p (s • p))‖ ^ 2 ∂jointLaw D U) :=
      mul_le_mul_of_nonneg_left hz hν.le
    _ = s * d / 2 := he



/-- The two physical residual components together are bounded by `s*d`, still
with no rectangle-area or mass-dependent cutoff constant. -/
theorem integral_residualZ_sq_add_sq_le_of_celiso_areaUniform
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (x : Lattice)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    ν * ((∫ a, (tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p))
        0 a x) ^ 2 ∂jointLaw D U) +
      ∫ a, (tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p))
        1 a x) ^ 2 ∂jointLaw D U) ≤ s * d := by
  have h0 := integral_residualZ_zero_sq_le_of_celiso_areaUniform
    D G U ν hν p hp x hceliso
  have h1 := integral_residualZ_one_sq_le_of_celiso_areaUniform
    D G U ν hν p hp x hceliso
  calc
    ν * ((∫ a, (tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p))
        0 a x) ^ 2 ∂jointLaw D U) +
      ∫ a, (tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p))
        1 a x) ^ 2 ∂jointLaw D U) =
        ν * (∫ a, (tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p))
          0 a x) ^ 2 ∂jointLaw D U) +
        ν * (∫ a, (tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p))
          1 a x) ^ 2 ∂jointLaw D U) := by ring
    _ ≤ s * d / 2 + s * d / 2 := add_le_add h0 h1
    _ = s * d := by ring


end
end SquareIce.InfiniteVolume.StationaryCellTrial
