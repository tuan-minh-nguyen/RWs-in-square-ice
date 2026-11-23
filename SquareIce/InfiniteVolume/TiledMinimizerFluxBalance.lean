import SquareIce.InfiniteVolume.DefectFreeGeometricGluing

/-!
# Divergence-free flux of the actual finite-cell minimizer

The proof uses only the true finite-cell minimizer: its zero-datum flux
variation belongs to `solZero`.  Pairing with a single-vertex gradient gives
an exact incoming-minus-outgoing balance.  Boundary-weighted gluing then
preserves this balance on all four combinations of tile seams.  This module is
self-contained and has no corrector-equation, response, or energy premise.
-/

namespace SquareIce.InfiniteVolume.StationaryCellTrial.MinimizerDivergence

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory
open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

local instance minimizerFluxNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance minimizerFluxNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

def currentDivergenceData (F : Axis → Lattice → ℝ) (x : Lattice) : ℝ :=
  F 0 (x - step 0) - F 0 x + (F 1 (x - step 1) - F 1 x)


lemma horizontal_gradient_single_sum (U : Rect) (J : Rect.EdgeField U) (v : Rect.Vertex U) :
    (∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
      (Rect.gradient U (fun x => if x = v then 1 else 0) (Sum.inl e)) * J (Sum.inl e)) =
      (if h : 0 < v.1.val then Rect.coordWeight U.n v.2 *
        J (Sum.inl (⟨v.1.val - 1, by omega⟩, v.2)) else 0) -
      (if h : v.1.val < U.m then Rect.coordWeight U.n v.2 *
        J (Sum.inl (⟨v.1.val, h⟩, v.2)) else 0) := by
  classical
  let fA : Rect.HEdge U → ℝ := fun e => Rect.coordWeight U.n e.2 *
    (if (e.1.succ, e.2) = v then 1 else 0) * J (Sum.inl e)
  let fB : Rect.HEdge U → ℝ := fun e => Rect.coordWeight U.n e.2 *
    (if (e.1.castSucc, e.2) = v then 1 else 0) * J (Sum.inl e)
  have hrewrite : (∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
      (Rect.gradient U (fun x => if x = v then 1 else 0) (Sum.inl e)) * J (Sum.inl e)) =
      ∑ e, (fA e - fB e) := by
    apply Finset.sum_congr rfl
    intro e he
    simp only [Rect.gradient_h, fA, fB]
    ring
  rw [hrewrite, Finset.sum_sub_distrib]
  have hA : (∑ e, fA e) = (if h : 0 < v.1.val then Rect.coordWeight U.n v.2 *
      J (Sum.inl (⟨v.1.val - 1, by omega⟩, v.2)) else 0) := by
    by_cases h0 : 0 < v.1.val
    · let a : Rect.HEdge U := (⟨v.1.val - 1, by omega⟩, v.2)
      have ha : (a.1.succ, a.2) = v := by
        apply Prod.ext
        · apply Fin.ext
          simp [a]
          omega
        · rfl
      have hsum : (∑ e, fA e) = fA a := by
        apply Fintype.sum_eq_single a
        intro c hc
        by_cases hp : (c.1.succ, c.2) = v
        · exfalso
          apply hc
          apply Prod.ext
          · apply Fin.succ_injective
            have h1 := congrArg Prod.fst hp
            have h2 := congrArg Prod.fst ha
            exact h1.trans h2.symm
          · have h1 := congrArg Prod.snd hp
            have h2 := congrArg Prod.snd ha
            exact h1.trans h2.symm
        · simp [fA, hp]
      rw [hsum]
      simp only [h0, ↓reduceIte]
      rw [show fA a = Rect.coordWeight U.n v.2 * J (Sum.inl a) from by
        simp only [fA, ha, if_pos]
        ring]
      rfl
    · have hv : v.1.val = 0 := Nat.eq_zero_of_not_pos h0
      have hzero : (∑ e, fA e) = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        by_cases hp : (c.1.succ, c.2) = v
        · have hh := congrArg (fun q : Rect.Vertex U => q.1.val) hp
          simp at hh
          omega
        · simp [fA, hp]
      simp [h0, hzero]
  have hB : (∑ e, fB e) = (if h : v.1.val < U.m then Rect.coordWeight U.n v.2 *
      J (Sum.inl (⟨v.1.val, h⟩, v.2)) else 0) := by
    by_cases h1 : v.1.val < U.m
    · let b : Rect.HEdge U := (⟨v.1.val, h1⟩, v.2)
      have hb : (b.1.castSucc, b.2) = v := by
        apply Prod.ext
        · apply Fin.ext
          rfl
        · rfl
      have hsum : (∑ e, fB e) = fB b := by
        apply Fintype.sum_eq_single b
        intro c hc
        by_cases hp : (c.1.castSucc, c.2) = v
        · exfalso
          apply hc
          apply Prod.ext
          · apply Fin.castSucc_injective
            have h1 := congrArg Prod.fst hp
            have h2 := congrArg Prod.fst hb
            exact h1.trans h2.symm
          · have h1 := congrArg Prod.snd hp
            have h2 := congrArg Prod.snd hb
            exact h1.trans h2.symm
        · simp [fB, hp]
      rw [hsum]
      simp only [h1, ↓reduceIte]
      rw [show fB b = Rect.coordWeight U.n v.2 * J (Sum.inl b) from by
        simp only [fB, hb, if_pos]
        ring]
      rfl
    · have hv : v.1.val = U.m := by omega
      have hzero : (∑ e, fB e) = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        by_cases hp : (c.1.castSucc, c.2) = v
        · have hh := congrArg (fun q : Rect.Vertex U => q.1.val) hp
          simp at hh
          have hlt := c.1.isLt
          omega
        · simp [fB, hp]
      simp [h1, hzero]
  rw [hA, hB]


lemma vertical_gradient_single_sum (U : Rect) (J : Rect.EdgeField U) (v : Rect.Vertex U) :
    (∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
      (Rect.gradient U (fun x => if x = v then 1 else 0) (Sum.inr e)) * J (Sum.inr e)) =
      (if h : 0 < v.2.val then Rect.coordWeight U.m v.1 *
        J (Sum.inr (v.1, ⟨v.2.val - 1, by omega⟩)) else 0) -
      (if h : v.2.val < U.n then Rect.coordWeight U.m v.1 *
        J (Sum.inr (v.1, ⟨v.2.val, h⟩)) else 0) := by
  classical
  let fA : Rect.VEdge U → ℝ := fun e => Rect.coordWeight U.m e.1 *
    (if (e.1, e.2.succ) = v then 1 else 0) * J (Sum.inr e)
  let fB : Rect.VEdge U → ℝ := fun e => Rect.coordWeight U.m e.1 *
    (if (e.1, e.2.castSucc) = v then 1 else 0) * J (Sum.inr e)
  have hrewrite : (∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
      (Rect.gradient U (fun x => if x = v then 1 else 0) (Sum.inr e)) * J (Sum.inr e)) =
      ∑ e, (fA e - fB e) := by
    apply Finset.sum_congr rfl
    intro e he
    simp only [Rect.gradient_v, fA, fB]
    ring
  rw [hrewrite, Finset.sum_sub_distrib]
  have hA : (∑ e, fA e) = (if h : 0 < v.2.val then Rect.coordWeight U.m v.1 *
      J (Sum.inr (v.1, ⟨v.2.val - 1, by omega⟩)) else 0) := by
    by_cases h0 : 0 < v.2.val
    · let a : Rect.VEdge U := (v.1, ⟨v.2.val - 1, by omega⟩)
      have ha : (a.1, a.2.succ) = v := by
        apply Prod.ext
        · rfl
        · apply Fin.ext
          simp [a]
          omega
      have hsum : (∑ e, fA e) = fA a := by
        apply Fintype.sum_eq_single a
        intro c hc
        by_cases hp : (c.1, c.2.succ) = v
        · exfalso
          apply hc
          apply Prod.ext
          · have h1 := congrArg Prod.fst hp
            have h2 := congrArg Prod.fst ha
            exact h1.trans h2.symm
          · apply Fin.succ_injective
            have h1 := congrArg Prod.snd hp
            have h2 := congrArg Prod.snd ha
            exact h1.trans h2.symm
        · simp [fA, hp]
      rw [hsum]
      simp only [h0]
      rw [show fA a = Rect.coordWeight U.m v.1 * J (Sum.inr a) from by
        simp only [fA, ha, if_pos]
        ring]
      rfl
    · have hv : v.2.val = 0 := Nat.eq_zero_of_not_pos h0
      have hzero : (∑ e, fA e) = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        by_cases hp : (c.1, c.2.succ) = v
        · have hh := congrArg (fun q : Rect.Vertex U => q.2.val) hp
          simp at hh
          omega
        · simp [fA, hp]
      simp [h0, hzero]
  have hB : (∑ e, fB e) = (if h : v.2.val < U.n then Rect.coordWeight U.m v.1 *
      J (Sum.inr (v.1, ⟨v.2.val, h⟩)) else 0) := by
    by_cases h1 : v.2.val < U.n
    · let b : Rect.VEdge U := (v.1, ⟨v.2.val, h1⟩)
      have hb : (b.1, b.2.castSucc) = v := by
        apply Prod.ext
        · rfl
        · apply Fin.ext
          rfl
      have hsum : (∑ e, fB e) = fB b := by
        apply Fintype.sum_eq_single b
        intro c hc
        by_cases hp : (c.1, c.2.castSucc) = v
        · exfalso
          apply hc
          apply Prod.ext
          · have h1 := congrArg Prod.fst hp
            have h2 := congrArg Prod.fst hb
            exact h1.trans h2.symm
          · apply Fin.castSucc_injective
            have h1 := congrArg Prod.snd hp
            have h2 := congrArg Prod.snd hb
            exact h1.trans h2.symm
        · simp [fB, hp]
      rw [hsum]
      simp only [h1]
      rw [show fB b = Rect.coordWeight U.m v.1 * J (Sum.inr b) from by
        simp only [fB, hb, if_pos]
        ring]
      rfl
    · have hv : v.2.val = U.n := by omega
      have hzero : (∑ e, fB e) = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        by_cases hp : (c.1, c.2.castSucc) = v
        · have hh := congrArg (fun q : Rect.Vertex U => q.2.val) hp
          simp at hh
          have hlt := c.2.isLt
          omega
        · simp [fB, hp]
      simp [h1, hzero]
  rw [hA, hB]


lemma horizontal_gradient_single_sum_comm (U : Rect) (J : Rect.EdgeField U)
    (v : Rect.Vertex U) :
    (∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 * J (Sum.inl e) *
      (Rect.gradient U (fun x => if x = v then 1 else 0) (Sum.inl e))) =
      (if h : 0 < v.1.val then Rect.coordWeight U.n v.2 *
        J (Sum.inl (⟨v.1.val - 1, by omega⟩, v.2)) else 0) -
      (if h : v.1.val < U.m then Rect.coordWeight U.n v.2 *
        J (Sum.inl (⟨v.1.val, h⟩, v.2)) else 0) := by
  rw [← horizontal_gradient_single_sum]
  apply Finset.sum_congr rfl
  intro e he
  ring

lemma vertical_gradient_single_sum_comm (U : Rect) (J : Rect.EdgeField U)
    (v : Rect.Vertex U) :
    (∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 * J (Sum.inr e) *
      (Rect.gradient U (fun x => if x = v then 1 else 0) (Sum.inr e))) =
      (if h : 0 < v.2.val then Rect.coordWeight U.m v.1 *
        J (Sum.inr (v.1, ⟨v.2.val - 1, by omega⟩)) else 0) -
      (if h : v.2.val < U.n then Rect.coordWeight U.m v.1 *
        J (Sum.inr (v.1, ⟨v.2.val, h⟩)) else 0) := by
  rw [← vertical_gradient_single_sum]
  apply Finset.sum_congr rfl
  intro e he
  ring

/-- Exact incoming-minus-outgoing balance of a zero-mean solenoidal cell field. -/
lemma solZero_balance (U : Rect) (J : Rect.EdgeField U) (hJ : J ∈ Rect.solZero U)
    (v : Rect.Vertex U) :
    ((if h : 0 < v.1.val then Rect.coordWeight U.n v.2 *
        J (Sum.inl (⟨v.1.val - 1, by omega⟩, v.2)) else 0) -
      (if h : v.1.val < U.m then Rect.coordWeight U.n v.2 *
        J (Sum.inl (⟨v.1.val, h⟩, v.2)) else 0)) +
    ((if h : 0 < v.2.val then Rect.coordWeight U.m v.1 *
        J (Sum.inr (v.1, ⟨v.2.val - 1, by omega⟩)) else 0) -
      (if h : v.2.val < U.n then Rect.coordWeight U.m v.1 *
        J (Sum.inr (v.1, ⟨v.2.val, h⟩)) else 0)) = 0 := by
  classical
  let f : Rect.Vertex U → ℝ := fun x => if x = v then 1 else 0
  have h := (Submodule.mem_orthogonal' (K := Rect.pot U) (v := J)).mp hJ
    (Rect.gradient U f) ⟨f, rfl⟩
  rw [Rect.inner_eq_edgeInner, Rect.edgeInner] at h
  simp only [Rect.edgeWeight, Fintype.sum_sum_type] at h
  change (Rect.area U)⁻¹ * ((∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
      J (Sum.inl e) * (Rect.gradient U f (Sum.inl e))) +
    (∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
      J (Sum.inr e) * (Rect.gradient U f (Sum.inr e)))) = 0 at h
  rw [horizontal_gradient_single_sum_comm, vertical_gradient_single_sum_comm] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Rect.area_ne_zero U))

lemma localVariation_second_mem_solZero (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) :
    datumConstant U (WithLp.snd P) - localFlux U ν hν g P ∈ Rect.solZero U := by
  have h := (localVariation_mem U ν hν g P).2
  change WithLp.snd (localVariation U ν hν g P) ∈ Rect.solZero U at h
  change WithLp.snd (constantMap (datumConstant U) P - localPrimalMinimizer U ν hν g P) ∈
    Rect.solZero U at h
  change datumConstant U (WithLp.snd P) - localFlux U ν hν g P ∈
    Rect.solZero U at h
  exact h


theorem tiledFluxData_divergence (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    currentDivergenceData (fun i => tiledFluxData U ν hν P i H θ) x = 0 := by
  let J : Lattice → Rect.EdgeField U := fun y =>
    localFlux U ν hν (cellFaceData U θ y H) P
  have hmem (y : Lattice) :
      datumConstant U (WithLp.snd P) - J y ∈ Rect.solZero U := by
    exact localVariation_second_mem_solZero U ν hν (cellFaceData U θ y H) P
  by_cases hb0 : localCoordinate θ.1 x.1 = 0
  · by_cases hb1 : localCoordinate θ.2 x.2 = 0
    · let vw : Rect.Vertex U := (⟨U.m, Nat.lt_succ_self _⟩, localVertexCoordinate θ.2 x.2)
      let vs : Rect.Vertex U := (localVertexCoordinate θ.1 x.1, ⟨U.n, Nat.lt_succ_self _⟩)
      let vsw : Rect.Vertex U := (⟨U.m, Nat.lt_succ_self _⟩, ⟨U.n, Nat.lt_succ_self _⟩)
      have hc := solZero_balance U (datumConstant U (WithLp.snd P) - J x)
        (hmem x) (gridVertex U θ x)
      have hw := solZero_balance U (datumConstant U (WithLp.snd P) - J (x - step 0))
        (hmem (x - step 0)) vw
      have hs := solZero_balance U (datumConstant U (WithLp.snd P) - J (x - step 1))
        (hmem (x - step 1)) vs
      have hsw := solZero_balance U (datumConstant U (WithLp.snd P) - J (x - step 0 - step 1))
        (hmem (x - step 0 - step 1)) vsw
      have hcomm : x - step 1 - step 0 = x - step 0 - step 1 := by abel
      have edge_sub (F G : Rect.EdgeField U) (e : Rect.Edge U) :
          (F - G) e = F e - G e := rfl
      have datum_h (e : Rect.HEdge U) :
          datumConstant U (WithLp.snd P) (Sum.inl e) = (WithLp.snd P).ofLp 0 := rfl
      have datum_v (e : Rect.VEdge U) :
          datumConstant U (WithLp.snd P) (Sum.inr e) = (WithLp.snd P).ofLp 1 := rfl
      simp [gridVertex, localVertexCoordinate, localFaceCoordinate, hb0, hb1,
        U.hm, U.hn, localCoordinate_lt] at hc
      simp [vw, localVertexCoordinate, localFaceCoordinate, hb0, hb1, U.hm, U.hn,
        localCoordinate_sub_one_of_zero] at hw
      simp [vs, localVertexCoordinate, localFaceCoordinate, hb0, hb1, U.hm, U.hn,
        localCoordinate_sub_one_of_zero] at hs
      simp [vsw, U.hm, U.hn] at hsw
      simp only [edge_sub, datum_h, datum_v, J] at hc hw hs hsw
      unfold currentDivergenceData tiledFluxData tiledHorizontalFluxData tiledVerticalFluxData
      simp only [hcomm]
      simp [step, hb0, hb1, gridHEdge, gridVEdge, localVertexCoordinate,
        localFaceCoordinate, cellTopHEdge, cellRightVEdge,
        localCoordinate_sub_one_of_zero]
      linear_combination -hc - hw - hs - hsw
    · have hk1 : 0 < localCoordinate θ.2 x.2 := Nat.pos_of_ne_zero hb1
      have hlt0 := localCoordinate_lt θ.1 x.1
      have hlt1 := localCoordinate_lt θ.2 x.2
      let vw : Rect.Vertex U := (⟨U.m, Nat.lt_succ_self _⟩, localVertexCoordinate θ.2 x.2)
      have hc := solZero_balance U (datumConstant U (WithLp.snd P) - J x)
        (hmem x) (gridVertex U θ x)
      have hw := solZero_balance U (datumConstant U (WithLp.snd P) - J (x - step 0))
        (hmem (x - step 0)) vw
      have hd1 : cellFaceData U θ (x - step 1) H = cellFaceData U θ x H :=
        cellFaceData_of_anchor_eq U θ (x - step 1) x H
          (cellAnchor_sub_step_one_of_ne_zero U θ x hb1)
      have hdW : cellFaceData U θ (x - step 1 - step 0) H =
          cellFaceData U θ (x - step 0) H := by
        apply cellFaceData_of_anchor_eq U θ (x - step 1 - step 0) (x - step 0) H
        rw [show x - step 1 - step 0 = (x - step 0) - step 1 by abel]
        exact cellAnchor_sub_step_one_of_ne_zero U θ (x - step 0) (by simpa [step] using hb1)
      have edge_sub (F G : Rect.EdgeField U) (e : Rect.Edge U) :
          (F - G) e = F e - G e := rfl
      have datum_h (e : Rect.HEdge U) :
          datumConstant U (WithLp.snd P) (Sum.inl e) = (WithLp.snd P).ofLp 0 := rfl
      have datum_v (e : Rect.VEdge U) :
          datumConstant U (WithLp.snd P) (Sum.inr e) = (WithLp.snd P).ofLp 1 := rfl
      simp [gridVertex, localVertexCoordinate, localFaceCoordinate, hb0, hb1, hk1,
        hlt0, hlt1, U.hm, localCoordinate_sub_one_of_ne_zero] at hc
      simp [vw, localVertexCoordinate, localFaceCoordinate, hb0, hb1, hk1, hlt0, hlt1,
        U.hm, localCoordinate_sub_one_of_ne_zero, localCoordinate_sub_one_of_zero] at hw
      simp only [edge_sub, datum_h, datum_v, J] at hc hw
      unfold currentDivergenceData tiledFluxData tiledHorizontalFluxData tiledVerticalFluxData
      simp only [hd1, hdW]
      simp [step, hb0, hb1, gridHEdge, gridVEdge, localVertexCoordinate,
        localFaceCoordinate, cellTopHEdge, cellRightVEdge,
        localCoordinate_sub_one_of_ne_zero, localCoordinate_sub_one_of_zero]
      linear_combination -hc - hw

  · by_cases hb1 : localCoordinate θ.2 x.2 = 0
    · have hk0 : 0 < localCoordinate θ.1 x.1 := Nat.pos_of_ne_zero hb0
      have hlt0 := localCoordinate_lt θ.1 x.1
      have hlt1 := localCoordinate_lt θ.2 x.2
      let vs : Rect.Vertex U := (localVertexCoordinate θ.1 x.1, ⟨U.n, Nat.lt_succ_self _⟩)
      have hc := solZero_balance U (datumConstant U (WithLp.snd P) - J x)
        (hmem x) (gridVertex U θ x)
      have hs := solZero_balance U (datumConstant U (WithLp.snd P) - J (x - step 1))
        (hmem (x - step 1)) vs
      have hd0 : cellFaceData U θ (x - step 0) H = cellFaceData U θ x H :=
        cellFaceData_of_anchor_eq U θ (x - step 0) x H
          (cellAnchor_sub_step_zero_of_ne_zero U θ x hb0)
      have hdS : cellFaceData U θ (x - step 0 - step 1) H =
          cellFaceData U θ (x - step 1) H := by
        apply cellFaceData_of_anchor_eq U θ (x - step 0 - step 1) (x - step 1) H
        rw [show x - step 0 - step 1 = (x - step 1) - step 0 by abel]
        exact cellAnchor_sub_step_zero_of_ne_zero U θ (x - step 1) (by simpa [step] using hb0)
      have edge_sub (F G : Rect.EdgeField U) (e : Rect.Edge U) :
          (F - G) e = F e - G e := rfl
      have datum_h (e : Rect.HEdge U) :
          datumConstant U (WithLp.snd P) (Sum.inl e) = (WithLp.snd P).ofLp 0 := rfl
      have datum_v (e : Rect.VEdge U) :
          datumConstant U (WithLp.snd P) (Sum.inr e) = (WithLp.snd P).ofLp 1 := rfl
      simp [gridVertex, localVertexCoordinate, localFaceCoordinate, hb0, hb1, hk0,
        hlt0, hlt1, U.hn, localCoordinate_sub_one_of_ne_zero] at hc
      simp [vs, localVertexCoordinate, localFaceCoordinate, hb0, hb1, hk0, hlt0, hlt1,
        U.hn, localCoordinate_sub_one_of_ne_zero, localCoordinate_sub_one_of_zero] at hs
      simp only [edge_sub, datum_h, datum_v, J] at hc hs
      unfold currentDivergenceData tiledFluxData tiledHorizontalFluxData tiledVerticalFluxData
      simp only [hd0, hdS]
      simp [step, hb0, hb1, gridHEdge, gridVEdge, localVertexCoordinate,
        localFaceCoordinate, cellTopHEdge, cellRightVEdge,
        localCoordinate_sub_one_of_ne_zero, localCoordinate_sub_one_of_zero]
      linear_combination -hc - hs
    · have hc := solZero_balance U (datumConstant U (WithLp.snd P) - J x)
        (hmem x) (gridVertex U θ x)
      have hd0 : cellFaceData U θ (x - step 0) H = cellFaceData U θ x H :=
        cellFaceData_of_anchor_eq U θ (x - step 0) x H
          (cellAnchor_sub_step_zero_of_ne_zero U θ x hb0)
      have hd1 : cellFaceData U θ (x - step 1) H = cellFaceData U θ x H :=
        cellFaceData_of_anchor_eq U θ (x - step 1) x H
          (cellAnchor_sub_step_one_of_ne_zero U θ x hb1)
      have hd01 : cellFaceData U θ (x - step 0 - step 1) H = cellFaceData U θ x H := by
        rw [cellFaceData_of_anchor_eq U θ (x - step 0 - step 1) (x - step 0) H
          (cellAnchor_sub_step_one_of_ne_zero U θ (x - step 0) (by simpa [step] using hb1))]
        exact hd0
      have hk0 : 0 < localCoordinate θ.1 x.1 := Nat.pos_of_ne_zero hb0
      have hk1 : 0 < localCoordinate θ.2 x.2 := Nat.pos_of_ne_zero hb1
      have hlt0 := localCoordinate_lt θ.1 x.1
      have hlt1 := localCoordinate_lt θ.2 x.2
      simp [gridVertex, gridHEdge, gridVEdge, localVertexCoordinate,
        localFaceCoordinate, hb0, hb1, hk0, hk1, hlt0, hlt1,
        localCoordinate_sub_one_of_ne_zero] at hc
      have edge_sub (F G : Rect.EdgeField U) (e : Rect.Edge U) :
          (F - G) e = F e - G e := rfl
      have datum_h (e : Rect.HEdge U) :
          datumConstant U (WithLp.snd P) (Sum.inl e) = (WithLp.snd P).ofLp 0 := rfl
      have datum_v (e : Rect.VEdge U) :
          datumConstant U (WithLp.snd P) (Sum.inr e) = (WithLp.snd P).ofLp 1 := rfl
      simp only [edge_sub, datum_h, datum_v, J] at hc
      unfold currentDivergenceData tiledFluxData tiledHorizontalFluxData tiledVerticalFluxData
      simp only [hd0, hd1, hd01]
      simp [step, hb0, hb1, gridHEdge, gridVEdge,
        localVertexCoordinate, localFaceCoordinate, cellTopHEdge, cellRightVEdge,
        localCoordinate_sub_one_of_ne_zero]
      linear_combination -hc



end

end SquareIce.InfiniteVolume.StationaryCellTrial.MinimizerDivergence

#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.MinimizerDivergence.solZero_balance
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.MinimizerDivergence.localVariation_second_mem_solZero
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.MinimizerDivergence.tiledFluxData_divergence
