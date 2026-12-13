import SquareIce.Analysis.MassiveResponse.MassivePairing

/-! # Summation by parts on the planar cell

We distribute each edge product equally between its adjacent faces.
For the stream term we expand the two averaged gradients in the four
corner values of the test function. In expectation the boundary terms
cancel for every test with stationary boundary values.
-/

set_option autoImplicit false
set_option maxHeartbeats 430000

open MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.ComponentBandBridge.RealRadiusCutoff

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable {D : StationaryModel} {U : Rect} {v : Ω → ℝ} {W : Ω → Vertex U → ℝ}

/-- Contribution of one face to the weak equation at one of its vertices. -/
private def piece (ν L : ℝ) (x y z : Lattice) (a e : ℝ) (v : Ω → ℝ) (b : Ω) :=
  let X := v (augTranslate x b)
  let Y := v (augTranslate y b)
  ν / 2 * (2 * v b - X - Y) + e * massiveHeight L (augTranslate z b) * (Y - X + a)

private theorem piece_memLp (hv : MemLp v 2 (law D))
    (ν L : ℝ) (x y z : Lattice) (a e : ℝ) :
    MemLp (piece ν L x y z a e v) 2 (law D) := by
  let h := phaseField (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L]))
  have hH : MemLp (massiveHeight L) ∞ (law D) := by
    refine MemLp.of_bound ?_ h.bound (ae_of_all _ ?_)
    · apply Measurable.aestronglyMeasurable
      apply measurable_from_prod_countable_left
      exact fun σ => h.measurable_toFun σ 0
    · exact fun b => h.norm_le b.2 b.1 0
  have hx := hv.comp_measurePreserving (measurePreserving_augTranslate D x)
  have hy := hv.comp_measurePreserving (measurePreserving_augTranslate D y)
  have hz := hH.comp_measurePreserving (measurePreserving_augTranslate D z)
  exact ((((hv.const_mul 2).sub hx).sub hy).const_mul (ν / 2)).add
    (((hy.sub hx).add (memLp_const a)).mul' (hz.const_mul e))

private def ll (ν L : ℝ) (p : Fin 2 → ℝ) :=
  piece ν L (step 0) (step 1) 0 (p 1 - p 0) 1

private def lr (ν L : ℝ) (p : Fin 2 → ℝ) :=
  piece ν L (-step 0) (step 1) (-step 0) (p 1 + p 0) (-1)

private def ul (ν L : ℝ) (p : Fin 2 → ℝ) :=
  piece ν L (step 0) (-step 1) (-step 1) (-p 1 - p 0) (-1)

private def ur (ν L : ℝ) (p : Fin 2 → ℝ) :=
  piece ν L (-step 0) (-step 1) (-(step 0 + step 1)) (p 0 - p 1) 1

private theorem sum_piece (m ν L : ℝ) (p : Fin 2 → ℝ) (v : Ω → ℝ) (b : Ω) :
    massiveStencil m ν p L v b =
      m * v b + ll ν L p v b + lr ν L p v b + ul ν L p v b + ur ν L p v b := by
  dsimp only [massiveStencil, ll, lr, ul, ur, piece]
  ring

private theorem massiveHeight_eq_cellData (U : Rect) (L : ℝ) (b : Ω) (f : Face U) :
    let g := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) U 0
    g.toFun b f = massiveHeight L (augTranslate (f.1.val, f.2.val) b) := by
  let h := phaseField (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L]))
  let z : Lattice := (f.1.val, f.2.val)
  change h.toFun b.2 b.1 (0 + z) =
    h.toFun (phaseIncrement z + b.2) (translate z b.1) 0
  rw [add_comm (phaseIncrement z), h.covariant]

private theorem scalar_piece (ν h p q V X Y Z a c d e : ℝ) :
    ν * (((c - a) * (X - V) + (e - d) * (Z - Y)) / 2 +
      ((d - a) * (Y - V) + (e - c) * (Z - X)) / 2) -
      2 * (h * (((c - a) + (e - d)) / 2 * (q + ((Y - V) + (Z - X)) / 2) -
        ((d - a) + (e - c)) / 2 * (p + ((X - V) + (Z - Y)) / 2))) =
    a * (ν / 2 * (2 * V - X - Y) + 1 * h * (Y - X + (q - p))) +
    c * (ν / 2 * (2 * X - V - Z) + -1 * h * (Z - V + (q + p))) +
    d * (ν / 2 * (2 * Y - Z - V) + -1 * h * (V - Z + (-q - p))) +
    e * (ν / 2 * (2 * Z - Y - X) + 1 * h * (X - Y + (p - q))) := by
  ring

private theorem sum_piece_face (U : Rect) (ν L : ℝ) (p : Fin 2 → ℝ) (v : Ω → ℝ)
    (b : Ω) (w : Vertex U → ℝ) (f : Face U) :
    let g := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) U 0
    let F := gradient U (massiveTest U v b)
    let H := gradient U w
    let G := constantField U p + F
    let T := fun e => H e * F e
    let a := (f.1.castSucc, f.2.castSucc)
    let c := (f.1.succ, f.2.castSucc)
    let d := (f.1.castSucc, f.2.succ)
    let e := (f.1.succ, f.2.succ)
    ν * (faceA U T f + faceB U T f) -
        2 * (g.toFun b f * (faceA U H f * faceB U G f - faceB U H f * faceA U G f)) =
      w a * massiveTest U (ll ν L p v) b a + w c * massiveTest U (lr ν L p v) b c +
      w d * massiveTest U (ul ν L p v) b d + w e * massiveTest U (ur ν L p v) b e := by
  intro g F H G T a c d e
  have hg : g.toFun b f = massiveHeight L (augTranslate (f.1.val, f.2.val) b) :=
    massiveHeight_eq_cellData U L b f
  rw [hg]
  simp only [G, faceA_add, faceB_add, faceA_constant, faceB_constant]
  simp only [T, H, F, faceA, faceB,
    gradient_h, gradient_v, a, c, d, e, massiveTest, ll, lr, ul, ur, piece, ← augTranslate_add]
  have hneg (i j : ℤ) : -(i, j) = (-i, -j) := rfl
  have hOne (i : ℤ) : 1 + i = i + 1 := add_comm _ _
  have hOne' (i : ℤ) : -1 + (i + 1) = i := by ring
  simp only [show step 0 = ((1, 0) : Lattice) from rfl,
    show step 1 = ((0, 1) : Lattice) from rfl,
    Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, zero_add,
    Prod.mk_add_mk, hneg, neg_zero, hOne', hOne]
  exact scalar_piece ν (massiveHeight L (augTranslate (f.1.val, f.2.val) b)) (p 0) (p 1)
    (massiveTest U v b a) (massiveTest U v b c) (massiveTest U v b d) (massiveTest U v b e)
    (w a) (w c) (w d) (w e)

private theorem sum_piece_cell (U : Rect) (ν L : ℝ) (p : Fin 2 → ℝ)
    (v : Ω → ℝ) (b : Ω) (w : Vertex U → ℝ) :
    let g := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) U 0
    let F := gradient U (massiveTest U v b)
    let S := fun (i : Fin U.m → Fin (U.m + 1)) (j : Fin U.n → Fin (U.n + 1)) y =>
      ∑ f : Face U, w (i f.1, j f.2) * massiveTest U y b (i f.1, j f.2)
    inner ℝ (gradient U w) (ν • F + streamOperator U (g.toFun b) (constantField U p + F)) =
      (area U)⁻¹ * (S Fin.castSucc Fin.castSucc (ll ν L p v) +
        S Fin.succ Fin.castSucc (lr ν L p v) +
        S Fin.castSucc Fin.succ (ul ν L p v) + S Fin.succ Fin.succ (ur ν L p v)) := by
  intro g F S
  let H := gradient U w
  let T : EdgeField U := fun e => H e * F e
  have hE : inner ℝ (gradient U w) F =
      (area U)⁻¹ * ∑ f : Face U, (faceA U T f + faceB U T f) := by
    rw [inner_eq_edgeInner, edgeInner, Fintype.sum_sum_type, Finset.sum_add_distrib,
      sum_faceA, sum_faceB]
    simp only [T, H, edgeWeight, mul_assoc]
  rw [inner_add_right, real_inner_smul_right, hE, streamOperator_inner, streamForm]
  dsimp only [S]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [← sum_piece_face U ν L p v b w]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  dsimp only [g, T, H, F]
  ring

/-- The exact equation in expectation for a general square-integrable
test with stationary boundary values, at a finite planar cutoff. -/
theorem integral_massiveTest_weak (hW : VertexL2 D U W) (hv : MemLp v 2 (law D))
    (hb : ∀ b x, onBoundary U x → W b x = massiveTest U v b x)
    (m ν L : ℝ) (p : Fin 2 → ℝ) :
    let g := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) U 0
    let F := fun b => gradient U (massiveTest U v b)
    let J := fun b => ν • F b + streamOperator U (g.toFun b) (constantField U p + F b)
    Integrable (fun b => inner ℝ (gradient U (W b)) (J b)) (law D) ∧
    (∫ b, vertexInner U (W b) (massiveTest U (massiveStencil m ν p L v) b) ∂law D) =
      m * (∫ b, vertexInner U (W b) (massiveTest U v b) ∂law D) +
      ∫ b, inner ℝ (gradient U (W b)) (J b) ∂law D := by
  intro g F J
  let A := ll ν L p v
  let B := lr ν L p v
  let C := ul ν L p v
  let E := ur ν L p v
  have hA : MemLp A 2 (law D) := piece_memLp hv _ _ _ _ _ _ _
  have hB : MemLp B 2 (law D) := piece_memLp hv _ _ _ _ _ _ _
  have hC : MemLp C 2 (law D) := piece_memLp hv _ _ _ _ _ _ _
  have hE : MemLp E 2 (law D) := piece_memLp hv _ _ _ _ _ _ _
  have hX := hW.pair (VertexL2.massiveTest U hv)
  have hI := hW.pair (VertexL2.massiveTest U hA)
  have hJ := hW.pair (VertexL2.massiveTest U hB)
  have hK := hW.pair (VertexL2.massiveTest U hC)
  have hM := hW.pair (VertexL2.massiveTest U hE)
  obtain ⟨ha, ea⟩ := integral_massiveTest_corner hW hA hb _ _ (Or.inl rfl) (Or.inl rfl)
  obtain ⟨hb', eb⟩ := integral_massiveTest_corner hW hB hb _ _ (Or.inr rfl) (Or.inl rfl)
  obtain ⟨hc, ec⟩ := integral_massiveTest_corner hW hC hb _ _ (Or.inl rfl) (Or.inr rfl)
  obtain ⟨he, ee⟩ := integral_massiveTest_corner hW hE hb _ _ (Or.inr rfl) (Or.inr rfl)
  have hs (b : Ω) : vertexInner U (W b) (massiveTest U (massiveStencil m ν p L v) b) =
      m * vertexInner U (W b) (massiveTest U v b) +
        vertexInner U (W b) (massiveTest U A b) + vertexInner U (W b) (massiveTest U B b) +
        vertexInner U (W b) (massiveTest U C b) + vertexInner U (W b) (massiveTest U E b) := by
    have hmul : ∀ a c : ℝ, a * (m * c) = m * (a * c) := fun _ _ => by ring
    simp only [A, B, C, E, vertexInner, massiveTest, sum_piece, mul_add, Finset.sum_add_distrib,
      hmul, ← Finset.mul_sum]
  simp_rw [hs]
  have hj (b : Ω) := sum_piece_cell U ν L p v b (W b)
  dsimp only [J, F, g]
  simp_rw [hj]
  refine ⟨((((ha.add hb').add hc).add he).const_mul _), ?_⟩
  rw [integral_const_mul]
  simp only [A, B, C, E] at ha hb' hc he ea eb ec ee hI hJ hK hM ⊢
  have addI {f g : Ω → ℝ} (hf : Integrable f (law D)) (hg : Integrable g (law D)) :
      Integrable (fun b => f b + g b) (law D) := hf.add hg
  have hX₁ := addI (hX.const_mul m) hI
  have hX₂ := addI hX₁ hJ
  have hX₃ := addI hX₂ hK
  rw [integral_add hX₃ hM, integral_add hX₂ hK, integral_add hX₁ hJ,
    integral_add (hX.const_mul m) hI, integral_const_mul]
  rw [integral_add (addI (addI ha hb') hc) he, integral_add (addI ha hb') hc,
    integral_add ha hb', ea, eb, ec, ee]
  field_simp [area_ne_zero U]
  ring

end
end SquareIce.FiniteCell.ShortInterval
