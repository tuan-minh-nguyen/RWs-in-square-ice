import SquareIce.Analysis.MassiveResponse.MassiveFlux

/-! # The constant flux in the massive comparison

We first telescope a stationary gradient across the cell. Moving the
translation of length $r$ from the test function to the omitted stream
under the integral, we retain the factor $1/r$ from the edge weights.
-/

set_option autoImplicit false
set_option maxHeartbeats 300000

open MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

theorem abs_integral_mul_le_lpNorm_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ ω, f ω * g ω ∂μ| ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  let _ : ENNReal.HolderTriple 2 2 1 := holderSame (p := 2) (q := 1) (by norm_num) (by norm_num)
  have hi : Integrable (f * g) μ := hf.integrable_mul hg
  change |∫ ω, (f * g) ω ∂μ| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← lpNorm_one_eq_integral_norm hi.aestronglyMeasurable]
  exact lpNorm_mul_le hf hg

variable {D : StationaryModel} {v c : Ω → ℝ} {r : ℕ}

private def boundarySum (x : Fin (r + 1) → Lattice) (z : Lattice) (v : Ω → ℝ) (b : Ω) : ℝ :=
  ∑ i, coordWeight r i * (v (augTranslate (x i + z) b) - v (augTranslate (x i) b))

private theorem integral_boundarySum_le (hr : 0 < r) (x : Fin (r + 1) → Lattice)
    (z : Lattice) (hv : MemLp v 2 (law D)) (hc : MemLp c 2 (law D)) {B : ℝ}
    (hB : lpNorm (fun b => c b - c (augTranslate z b)) 2 (law D) ≤ B) :
    Integrable (fun b => c b * boundarySum x z v b) (law D) ∧
    |∫ b, c b * boundarySum x z v b ∂law D| ≤ (r : ℝ) * (B * lpNorm v 2 (law D)) := by
  let V := fun y => v ∘ augTranslate y
  let C := c ∘ augTranslate z
  have hV (y : Lattice) : MemLp (V y) 2 (law D) :=
    hv.comp_measurePreserving (measurePreserving_augTranslate D y)
  have hC : MemLp C 2 (law D) := hc.comp_measurePreserving (measurePreserving_augTranslate D z)
  have he (y : Lattice) : lpNorm (V y) 2 (law D) = lpNorm v 2 (law D) := by
    rw [← toReal_eLpNorm (hV y).aestronglyMeasurable, ← toReal_eLpNorm hv.aestronglyMeasurable,
      eLpNorm_comp_measurePreserving hv.aestronglyMeasurable (measurePreserving_augTranslate D y)]
  let f (y : Lattice) (b : Ω) := c b * (V (y + z) b - V y b)
  have hf (y : Lattice) : Integrable (f y) (law D) :=
    hc.integrable_mul ((hV (y + z)).sub (hV y))
  have h (y : Lattice) : |∫ b, f y b ∂law D| ≤ B * lpNorm v 2 (law D) := by
    have ht : (∫ b, C b * V (y + z) b ∂law D) = ∫ b, c b * V y b ∂law D := by
      simpa only [C, V, Function.comp_apply, augTranslate_add, augTranslateEquiv,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk] using
        MeasurePreserving.integral_comp' (f := augTranslateEquiv z)
          (measurePreserving_augTranslate D z) (fun b => c b * V y b)
    have hid : (∫ b, f y b ∂law D) = ∫ b, (c - C) b * V (y + z) b ∂law D := by
      simp only [f, mul_sub, Pi.sub_apply, sub_mul]
      have hm (x : Lattice) : Integrable (fun b => c b * V x b) (law D) :=
        hc.integrable_mul (hV x)
      have hM (x : Lattice) : Integrable (fun b => C b * V x b) (law D) :=
        hC.integrable_mul (hV x)
      rw [integral_sub (hm _) (hm _), integral_sub (hm _) (hM _), ht]
    rw [hid]
    refine (abs_integral_mul_le_lpNorm_two (hc.sub hC) (hV _)).trans ?_
    rw [he]
    exact mul_le_mul_of_nonneg_right hB lpNorm_nonneg
  have hid : (fun b => c b * boundarySum x z v b) =
      fun b => ∑ i, coordWeight r i * f (x i) b := by
    funext b
    simp only [boundarySum, Finset.mul_sum, f, V, Function.comp_apply]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hi (i : Fin (r + 1)) (_ : i ∈ Finset.univ) :
      Integrable (fun b => coordWeight r i * f (x i) b) (law D) := (hf _).const_mul _
  rw [hid]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, coordWeight r i * (B * lpNorm v 2 (law D)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_const_mul, abs_mul, abs_of_pos (coordWeight_pos i)]
      exact mul_le_mul_of_nonneg_left (h _) (coordWeight_pos i).le
    _ = _ := by rw [← Finset.sum_mul, coordWeight_sum hr]

/-- The restriction of a stationary vertex function to one fixed cell. -/
def massiveTest (U : Rect) (v : Ω → ℝ) (b : Ω) (x : Vertex U) : ℝ :=
  v (augTranslate ((x.1.val : ℤ), (x.2.val : ℤ)) b)

private theorem boundarySum_pairing (hr : 0 < r) (v : Ω → ℝ) (b : Ω) (p : Fin 2 → ℝ) :
    let U := smallSquare r hr
    inner ℝ (gradient U (massiveTest U v b)) (constantField U p) =
      p 0 * ((area U)⁻¹ * boundarySum (r := r) (fun j => (0, j.val)) (r, 0) v b) +
      p 1 * ((area U)⁻¹ * boundarySum (r := r) (fun i => (i.val, 0)) (0, r) v b) := by
  intro U
  rw [inner_constantField_right]
  have hx : (∑ e : HEdge U, coordWeight U.n e.2 *
      gradient U (massiveTest U v b) (Sum.inl e)) =
      boundarySum (r := r) (fun j => (0, j.val)) (r, 0) v b := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [gradient_h, ← Finset.mul_sum]
    rw [sum_fin_gradient (N := U.m) (fun i => massiveTest U v b (i, j))]
    simp [massiveTest, U, smallSquare, partitionSquare]
  have hy : (∑ e : VEdge U, coordWeight U.m e.1 *
      gradient U (massiveTest U v b) (Sum.inr e)) =
      boundarySum (r := r) (fun i => (i.val, 0)) (0, r) v b := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [gradient_v, ← Finset.mul_sum]
    rw [sum_fin_gradient (N := U.n) (fun j => massiveTest U v b (i, j))]
    simp [massiveTest, U, smallSquare, partitionSquare]
  rw [hx, hy]

/-- The term at the corner involves only two differences at distance $r$. -/
theorem integral_massiveTest_constant_le (hr : 0 < r) (hv : MemLp v 2 (law D))
    (hc : MemLp c 2 (law D)) {B : ℝ} (p : Fin 2 → ℝ)
    (hx : lpNorm (fun b => c b - c (augTranslate (r, 0) b)) 2 (law D) ≤ B)
    (hy : lpNorm (fun b => c b - c (augTranslate (0, r) b)) 2 (law D) ≤ B) :
    let U := smallSquare r hr
    let f := fun b => c b * inner ℝ (gradient U (massiveTest U v b)) (constantField U p)
    Integrable f (law D) ∧ |∫ b, f b ∂law D| ≤
      (|p 0| + |p 1|) * B * lpNorm v 2 (law D) / r := by
  intro U f
  let X := boundarySum (r := r) (fun j => (0, j.val)) (r, 0) v
  let Y := boundarySum (r := r) (fun i => (i.val, 0)) (0, r) v
  obtain ⟨hX, hX'⟩ := integral_boundarySum_le hr (fun j => (0, j.val)) (r, 0) hv hc hx
  obtain ⟨hY, hY'⟩ := integral_boundarySum_le hr (fun i => (i.val, 0)) (0, r) hv hc hy
  have he : f = fun b => (p 0 * (area U)⁻¹) * (c b * X b) + (p 1 * (area U)⁻¹) * (c b * Y b) := by
    funext b
    dsimp only [f]
    rw [boundarySum_pairing hr]
    dsimp only [U, X, Y]
    ring
  rw [he]
  refine ⟨(hX.const_mul _).add (hY.const_mul _), ?_⟩
  rw [integral_add (hX.const_mul _) (hY.const_mul _), integral_const_mul, integral_const_mul]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_inv, abs_of_pos (area_pos U)]
  have hU := area_pos U
  refine (add_le_add (mul_le_mul_of_nonneg_left hX' (by positivity))
    (mul_le_mul_of_nonneg_left hY' (by positivity))).trans_eq ?_
  change |p 0| * ((r : ℝ) * r)⁻¹ * _ + |p 1| * ((r : ℝ) * r)⁻¹ * _ = _
  field_simp

/-- We bound the corner term in the weak residual by oscillation on the
square of side $r+1$. The two extreme faces are at distance $r$. -/
theorem exists_integral_planar_massive_corner
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {K a : ℝ} (hK : 0 < K) (ha : 0 < a) (hβ : 824 ≤ a * S.beta) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℕ} (hr : 0 < r) {n j : ℕ}, n ≤ j →
      ∀ {s : ℝ}, 1 ≤ s → 4 ≤ ((r + 1 : ℕ) : ℝ) → ((r + 1 : ℕ) : ℝ) ≤ 2 ^ n / 16 →
      5 + Real.logb 2 (2 + ((r + 1 : ℕ) : ℝ) ^ 2) ≤ K * s ^ 2 →
      ((r + 1 : ℕ) : ℝ) / 2 ^ n ≤ 10 * s ^ (-a) →
      ∀ {v : Ω → ℝ}, MemLp v 2 (law D) → ∀ p : Fin 2 → ℝ,
      let R := (2 : ℝ) ^ n
      let L := (2 : ℝ) ^ j
      let U := smallSquare r hr
      let c := phaseField (Ioc (R - 2) (L - 2)) ⌈L⌉₊ (fun _ h =>
        (mem_Ioc.mp h).2.trans (by linarith [Nat.le_ceil L]))
      let f := fun b : Ω => inner ℝ (gradient U (massiveTest U v b))
        (constantField U (gaugeMap (c.toFun b.2 b.1 0) p))
      Integrable f (law D) ∧ |∫ b, f b ∂law D| ≤
        (|p 0| + |p 1|) * (C * s⁻¹ ^ 100) * lpNorm v 2 (law D) / r := by
  obtain ⟨B, hB, htail⟩ := exists_lpNorm_planar_massive_tail_four S E hcross hS hf hK ha hβ
  refine ⟨2 * B, by positivity, ?_⟩
  intro r hr n j hnj s hs hr₄ hrR hcard hratio v hv p R L U c f
  have hRL : R ≤ L := pow_le_pow_right₀ (by norm_num) hnj
  have hM : L - 2 ≤ (⌈L⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil L]
  let ht : 0 < r + 1 := Nat.succ_pos _
  let T := planarChangedCellTileData Nat.one_pos ht 0 hRL hM
  let q : Fin 1 × Fin 1 := (0, 0)
  let d := fun b => (T b).oscillation q
  let w := fun b : Ω => c.toFun b.2 b.1 0
  have hint (b : Ω) (i : Face (smallSquare (r + 1) ht)) :
      (T b).increment q i = c.toFun b.2 b.1 (i.1.val, i.2.val) := by
    simpa [T, tileFacePosition, tileFace, tileIndex, q, c,
      RealPlanarRadiusCutoff.phaseField, RealPlanarRadiusCutoff.preimage_add_two_Ioc] using
      planarChangedCellTileData_increment Nat.one_pos ht 0 hRL hM b q i
  have hcentre (b : Ω) : (T b).shearCentre q = w b := by
    exact hint b (⟨0, ht⟩, ⟨0, ht⟩)
  have hw : MemLp w 2 (law D) := by
    rw [show w = (fun b => (T b).shearCentre q) from (funext hcentre).symm]
    exact (planarChangedCellObservable Nat.one_pos ht 0 hRL hM (fun t => t.shearCentre q)).memLp_comp 2 id
  have hmd : MemLp d 4 (law D) :=
    memLp_planarChangedCell_oscillation Nat.one_pos ht D 0 q hRL hM 4
  have hd : lpNorm d 2 (law D) ≤ B * s⁻¹ ^ 100 := by
    refine le_trans ?_ (htail Nat.one_pos ht 0 q hnj hM hs hr₄ hrR hcard hratio)
    rw [← toReal_eLpNorm hmd.aestronglyMeasurable, ← toReal_eLpNorm hmd.aestronglyMeasurable]
    exact ENNReal.toReal_mono hmd.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hmd.aestronglyMeasurable)
  have hdiff (i : Face (smallSquare (r + 1) ht)) :
      lpNorm (fun b => w b - w (augTranslate (i.1.val, i.2.val) b)) 2 (law D) ≤ B * s⁻¹ ^ 100 := by
    refine (lpNorm_mono_real (hmd.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)) ?_).trans hd
    intro b
    have he : w (augTranslate (i.1.val, i.2.val) b) = (T b).increment q i := by
      rw [hint]
      dsimp only [w, augTranslate]
      rw [add_comm (phaseIncrement _), c.covariant, zero_add]
    rw [Real.norm_eq_abs, he, abs_sub_comm, ← hcentre]
    exact (T b).abs_increment_sub_centre_le_oscillation q i
  have hx : lpNorm (fun b => w b - w (augTranslate (r, 0) b)) 2 (law D) ≤ B * s⁻¹ ^ 100 := by
    exact hdiff (Fin.last r, ⟨0, ht⟩)
  have hy : lpNorm (fun b => w b - w (augTranslate (0, r) b)) 2 (law D) ≤ B * s⁻¹ ^ 100 := by
    exact hdiff (⟨0, ht⟩, Fin.last r)
  have hconst (b : Ω) : constantField U (gaugeMap (w b) p) =
      w b • constantField U (gaugeMap 1 p) := by
    funext e
    cases e <;> simp [gaugeMap] <;> ring
  have he : f = fun b => w b * inner ℝ (gradient U (massiveTest U v b))
      (constantField U (gaugeMap 1 p)) := by
    funext b
    change inner ℝ _ (constantField U (gaugeMap (w b) p)) = _
    rw [hconst, real_inner_smul_right]
  rw [he]
  obtain ⟨hi, hb⟩ := integral_massiveTest_constant_le hr hv hw (gaugeMap 1 p) hx hy
  refine ⟨hi, hb.trans_eq ?_⟩
  simp only [gaugeMap_zero, gaugeMap_one, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_one]
  ring

end
end SquareIce.FiniteCell.ShortInterval
