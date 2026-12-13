import SquareIce.Analysis.FiniteCell.CellGridPerturbation
import SquareIce.Analysis.FiniteCell.CellCutoffExpectation

/-! # Energy after adding a conditionally centred stream -/

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace SquareIce.CellGrid.Rect

open SquareIce SquareIce.FiniteCell.ShortInterval SquareIce.FiniteCell.Perturbation

noncomputable section

/-- The energy of the pure primal trial at the normalization of the long
comparison. -/
theorem streamEnergy_purePrimal (U : Rect) (g : Face U → ℝ) {s : ℝ} (hs : 0 < s)
    (p j : EdgeField U) :
    streamEnergy s (streamOperator U g)
      ((Real.sqrt s)⁻¹ • p) ((Real.sqrt s)⁻¹ • j) =
      ‖p‖ ^ 2 + s⁻¹ ^ 2 * ‖j - streamOperator U g p‖ ^ 2 := by
  have hss : (Real.sqrt s)⁻¹ ^ 2 = s⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hs.le]
  have hsi : 0 ≤ (Real.sqrt s)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  simp only [streamEnergy, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsi, mul_pow, hss]
  field_simp

/-- In the pure flux trial, only a quadratic pairing and a fourth-order
stream term remain after expansion and skew-adjointness. -/
theorem streamEnergy_pureFlux (U : Rect) (g : Face U → ℝ) {s : ℝ} (hs : 0 < s)
    (q f : EdgeField U) :
    streamEnergy s (streamOperator U g)
      ((Real.sqrt s)⁻¹ • (s⁻¹ • f)) (Real.sqrt s • q) =
      ‖q‖ ^ 2 + s⁻¹ ^ 2 * (‖f‖ ^ 2 + 2 * inner ℝ f (streamOperator U g q)) +
        s⁻¹ ^ 4 * ‖streamOperator U g f‖ ^ 2 := by
  have hss : (Real.sqrt s)⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs.le]
  have hroot : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have he : (Real.sqrt s)⁻¹ * s⁻¹ = Real.sqrt s * s⁻¹ ^ 2 := by
    field_simp
    rw [Real.sq_sqrt hs.le]
  have hR : Real.sqrt s • q - streamOperator U g ((Real.sqrt s)⁻¹ • (s⁻¹ • f)) =
      Real.sqrt s • (q - s⁻¹ ^ 2 • streamOperator U g f) := by
    simp only [map_smul, smul_sub, smul_smul, he]
  rw [streamEnergy, hR]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hroot.le,
    abs_of_nonneg (inv_nonneg.mpr hroot.le), abs_of_nonneg (inv_nonneg.mpr hs.le),
    mul_pow, hss, Real.sq_sqrt hs.le]
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    real_inner_smul_right, streamOperator_skew U g q f]
  field_simp
  ring

/-- Sum of the values at the adjacent faces along a row or column, using
zero for the face outside the cell. -/
def adjacentFaceSum {N : ℕ} (g : Fin N → ℝ) (i : Fin (N + 1)) : ℝ :=
  (if hi : i.val < N then g ⟨i.val, hi⟩ else 0) +
  (if hi : 0 < i.val then g ⟨i.val - 1, by omega⟩ else 0)

private theorem sum_adjacentFaceSum_mul {N : ℕ} (g : Fin N → ℝ) (f : Fin (N + 1) → ℝ) :
    ∑ i, adjacentFaceSum g i * f i = ∑ j, g j * (f j.castSucc + f j.succ) := by
  simp only [adjacentFaceSum, add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, dite_false, zero_mul, add_zero,
      Fin.val_castSucc, Fin.is_lt, dite_true]
  · rw [Fin.sum_univ_succ]
    simp [Fin.val_succ]

/-- Each horizontal row of the finite-cell operator is the signed sum of
the adjacent face contributions divided by the edge weight. The analogous
vertical row has the opposite sign. -/
theorem streamOperator_apply_adjacentFaces (U : Rect) (g : Face U → ℝ) (F : EdgeField U) :
    (∀ e : HEdge U, streamOperator U g F (Sum.inl e) = -(coordWeight U.n e.2)⁻¹ *
      adjacentFaceSum (fun j => g (e.1, j) * faceB U F (e.1, j)) e.2) ∧
    (∀ e : VEdge U, streamOperator U g F (Sum.inr e) = (coordWeight U.m e.1)⁻¹ *
      adjacentFaceSum (fun i => g (i, e.2) * faceA U F (i, e.2)) e.1) := by
  let J : EdgeField U := fun e => match e with
    | Sum.inl h => -(coordWeight U.n h.2)⁻¹ *
        adjacentFaceSum (fun j => g (h.1, j) * faceB U F (h.1, j)) h.2
    | Sum.inr v => (coordWeight U.m v.1)⁻¹ *
        adjacentFaceSum (fun i => g (i, v.2) * faceA U F (i, v.2)) v.1
  have hJ : streamOperator U g F = J := by
    apply ext_inner_left ℝ
    intro W
    rw [streamOperator_inner, streamForm, inner_eq_edgeInner, edgeInner]
    have hh (h : HEdge U) :
        edgeWeight U (Sum.inl h) * W (Sum.inl h) * J (Sum.inl h) =
          -(adjacentFaceSum (fun j => g (h.1, j) * faceB U F (h.1, j)) h.2 *
            W (Sum.inl h)) := by
      change coordWeight U.n h.2 * W (Sum.inl h) * (-(coordWeight U.n h.2)⁻¹ * _) = _
      field_simp [coordWeight_ne_zero]
    have hv (v : VEdge U) :
        edgeWeight U (Sum.inr v) * W (Sum.inr v) * J (Sum.inr v) =
          adjacentFaceSum (fun i => g (i, v.2) * faceA U F (i, v.2)) v.1 *
            W (Sum.inr v) := by
      change coordWeight U.m v.1 * W (Sum.inr v) * ((coordWeight U.m v.1)⁻¹ * _) = _
      field_simp [coordWeight_ne_zero]
    simp only [Fintype.sum_sum_type, hh, hv, Finset.sum_neg_distrib, Fintype.sum_prod_type,
      HEdge, VEdge]
    have h₁ :
        (∑ i : Fin U.m, ∑ j : Fin (U.n + 1),
          adjacentFaceSum (fun k => g (i, k) * faceB U F (i, k)) j * W (Sum.inl (i, j))) =
        ∑ x : Face U, g x * faceB U F x *
          (W (Sum.inl (x.1, x.2.castSucc)) + W (Sum.inl (x.1, x.2.succ))) := by
      simp only [Face, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => sum_adjacentFaceSum_mul _ _
    have h₂ :
        (∑ i : Fin (U.m + 1), ∑ j : Fin U.n,
          adjacentFaceSum (fun k => g (k, j) * faceA U F (k, j)) i * W (Sum.inr (i, j))) =
        ∑ x : Face U, g x * faceA U F x *
          (W (Sum.inr (x.1.castSucc, x.2)) + W (Sum.inr (x.1.succ, x.2))) := by
      rw [Finset.sum_comm]
      simp only [Face, Fintype.sum_prod_type]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => sum_adjacentFaceSum_mul _ _
    rw [h₁, h₂, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    have ht : (∑ x : Face U, g x * (faceA U W x * faceB U F x - faceB U W x * faceA U F x)) =
        ∑ i : Fin U.m, ∑ j : Fin U.n,
          g (i, j) * (faceA U W (i, j) * faceB U F (i, j) - faceB U W (i, j) * faceA U F (i, j)) := by
      exact Fintype.sum_prod_type _
    rw [← ht, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [faceA, faceB]
    ring
  constructor
  · intro e
    rw [hJ]
  · intro e
    rw [hJ]

/-- The pure first-direction current uses the sum of the two adjacent
stream values at an interior vertical edge and twice the single adjacent
stream value at a vertical boundary edge. -/
theorem streamOperator_constantFirst_apply (U : Rect) (g : ℤ × ℤ → ℝ) :
    let ψ (x : Face U) := g (x.1.val, x.2.val)
    let P := constantField U ![1, 0]
    (∀ e : HEdge U, streamOperator U ψ P (Sum.inl e) = 0) ∧
    (∀ e : VEdge U, streamOperator U ψ P (Sum.inr e) =
      if e.1.val = 0 then 2 * g (0, e.2.val)
      else if e.1.val = U.m then 2 * g ((U.m : ℤ) - 1, e.2.val)
      else g (e.1.val, e.2.val) + g ((e.1.val : ℤ) - 1, e.2.val)) := by
  intro ψ P
  have h := streamOperator_apply_adjacentFaces U ψ P
  constructor
  · intro e
    rw [h.1]
    simp only [P, faceB_constant, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_zero, adjacentFaceSum, dite_eq_ite, ite_self, add_zero]
  · intro e
    rw [h.2]
    simp only [P, faceA_constant, Matrix.cons_val_zero, mul_one]
    by_cases h₀ : e.1.val = 0
    · have hlt : e.1.val < U.m := h₀ ▸ U.hm
      have hpos : ¬0 < e.1.val := by omega
      rw [coordWeight, if_pos (Or.inl h₀), adjacentFaceSum, dif_pos hlt, dif_neg hpos, if_pos h₀]
      norm_num [ψ, h₀]
    · have hpos : 0 < e.1.val := Nat.pos_of_ne_zero h₀
      have hc : ((e.1.val - 1 : ℕ) : ℤ) = (e.1.val : ℤ) - 1 := by omega
      by_cases hfar : e.1.val = U.m
      · have hlt : ¬e.1.val < U.m := by omega
        rw [coordWeight, if_pos (Or.inr hfar), adjacentFaceSum, dif_neg hlt, dif_pos hpos,
          if_neg h₀, if_pos hfar]
        have hm : 0 < U.m := U.hm
        have hcast : ((U.m - 1 : ℕ) : ℤ) = (U.m : ℤ) - 1 := by omega
        norm_num [ψ, hfar, hcast]
      · have hlt : e.1.val < U.m := by have he := e.1.isLt; omega
        rw [coordWeight, if_neg (not_or.mpr ⟨h₀, hfar⟩), adjacentFaceSum, dif_pos hlt,
          dif_pos hpos, if_neg h₀, if_neg hfar]
        simp only [ψ, hc, inv_one, one_mul]

private def faceALinear (U : Rect) (x : Face U) : EdgeField U →L[ℝ] ℝ :=
  (⟨⟨fun v => faceA U v x, fun v w => faceA_add U v w x⟩,
    fun c v => faceA_smul U c v x⟩ : EdgeField U →ₗ[ℝ] ℝ).toContinuousLinearMap

private def faceBLinear (U : Rect) (x : Face U) : EdgeField U →L[ℝ] ℝ :=
  (⟨⟨fun v => faceB U v x, fun v w => faceB_add U v w x⟩,
    fun c v => faceB_smul U c v x⟩ : EdgeField U →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- The stream energy is bounded by the facewise products of the stream
and the two edge averages. The bound uses the normalized face sum. -/
theorem streamOperator_norm_sq_le_face_products (U : Rect)
    (g : Face U → ℝ) (F : EdgeField U) :
    ‖streamOperator U g F‖ ^ 2 ≤
      (4 / area U) * ∑ z : Face U, g z ^ 2 * (faceA U F z ^ 2 + faceB U F z ^ 2) := by
  let W := streamOperator U g F
  let a : Face U ⊕ Face U → ℝ := Sum.elim (faceA U W) (faceB U W)
  let b : Face U ⊕ Face U → ℝ :=
    Sum.elim (fun z => g z * faceB U F z) (fun z => -(g z * faceA U F z))
  have hab :
      (∑ i, a i * b i) =
        ∑ z : Face U, g z * (faceA U W z * faceB U F z - faceB U W z * faceA U F z) := by
    simp only [Fintype.sum_sum_type, a, b, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  have ha : (∑ i, a i ^ 2) ≤ unnormalizedEnergy U W := by
    simp only [Fintype.sum_sum_type, a, Sum.elim_inl, Sum.elim_inr, unnormalizedEnergy_eq]
    exact add_le_add (sum_faceA_sq_le U W) (sum_faceB_sq_le U W)
  let G := ∑ z : Face U, g z ^ 2 * (faceA U F z ^ 2 + faceB U F z ^ 2)
  have hb : (∑ i, b i ^ 2) = G := by
    simp only [G, Fintype.sum_sum_type, b, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Face U ⊕ Face U)) a b
  rw [hb] at hcs
  have hbound := hcs.trans (mul_le_mul_of_nonneg_right ha hG)
  have hW : ‖W‖ ^ 2 = -(2 / area U) * ∑ i, a i * b i := by
    rw [hab, ← real_inner_self_eq_norm_sq]
    exact streamOperator_inner U g W F
  change ‖W‖ ^ 2 ≤ (4 / area U) * G
  by_cases hz : W = 0
  · rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (div_nonneg (by norm_num) (area_pos U).le) hG
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hz))
  calc
    ‖W‖ ^ 2 * ‖W‖ ^ 2 = (-(2 / area U)) ^ 2 * (∑ i, a i * b i) ^ 2 := by
      rw [← pow_two, hW, mul_pow]
    _ ≤ (-(2 / area U)) ^ 2 * (unnormalizedEnergy U W * G) :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ = _ := by
      rw [norm_sq_eq_unnormalizedEnergy U W]
      ring

/-- Pointwise fourth moments bound the expected finite-cell stream energy
uniformly in the side lengths of the cell. -/
theorem integral_streamOperator_norm_sq_le_face_fourth
    (U : Rect) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (g : Ω → Face U → ℝ) (F : Ω → EdgeField U) {G H : ℝ}
    (hg : ∀ z : Face U, MemLp (fun ω => g ω z) 4 μ)
    (hA : ∀ z : Face U, MemLp (fun ω => faceA U (F ω) z) 4 μ)
    (hB : ∀ z : Face U, MemLp (fun ω => faceB U (F ω) z) 4 μ)
    (hg₄ : ∀ z : Face U, (∫ ω, g ω z ^ 4 ∂μ) ≤ G)
    (hA₄ : ∀ z : Face U, (∫ ω, faceA U (F ω) z ^ 4 ∂μ) ≤ H)
    (hB₄ : ∀ z : Face U, (∫ ω, faceB U (F ω) z ^ 4 ∂μ) ≤ H)
    (hm : AEStronglyMeasurable (fun ω => ‖streamOperator U (g ω) (F ω)‖ ^ 2) μ) :
    (∫ ω, ‖streamOperator U (g ω) (F ω)‖ ^ 2 ∂μ) ≤ 8 * Real.sqrt G * Real.sqrt H := by
  have hsquare {u : Ω → ℝ} (hu : MemLp u 4 μ) : MemLp (fun ω => u ω ^ 2) 2 μ := by
    have h := hu.norm_rpow_div (2 : ℝ≥0∞)
    have hp : (4 : ℝ≥0∞) / 2 = 2 := by
      calc
        _ = ENNReal.ofReal (4 / 2) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]
          norm_num
        _ = _ := by norm_num
    simpa only [hp, ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using h
  have hproduct {u v : Ω → ℝ} (hu : MemLp u 4 μ) (hv : MemLp v 4 μ)
      (hu₄ : (∫ ω, u ω ^ 4 ∂μ) ≤ G) (hv₄ : (∫ ω, v ω ^ 4 ∂μ) ≤ H) :
      Integrable (fun ω => u ω ^ 2 * v ω ^ 2) μ ∧
        (∫ ω, u ω ^ 2 * v ω ^ 2 ∂μ) ≤ Real.sqrt G * Real.sqrt H := by
    have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    have h₂u := hsquare hu
    have h₂v := hsquare hv
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
      (f := fun ω => u ω ^ 2) (g := fun ω => v ω ^ 2)
      (ae_of_all μ fun _ => sq_nonneg _) (ae_of_all μ fun _ => sq_nonneg _)
      (by simpa only [ENNReal.ofReal_ofNat] using h₂u)
      (by simpa only [ENNReal.ofReal_ofNat] using h₂v)
    simp only [Real.rpow_two, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide, ← Real.sqrt_eq_rpow] at h
    exact ⟨h₂u.integrable_mul h₂v, h.trans (mul_le_mul
      (Real.sqrt_le_sqrt hu₄) (Real.sqrt_le_sqrt hv₄) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩
  let P (z : Face U) (ω : Ω) :=
    g ω z ^ 2 * (faceA U (F ω) z ^ 2 + faceB U (F ω) z ^ 2)
  have hP (z : Face U) : Integrable (P z) μ ∧
      (∫ ω, P z ω ∂μ) ≤ 2 * (Real.sqrt G * Real.sqrt H) := by
    obtain ⟨ha, ha₄⟩ := hproduct (hg z) (hA z) (hg₄ z) (hA₄ z)
    obtain ⟨hb, hb₄⟩ := hproduct (hg z) (hB z) (hg₄ z) (hB₄ z)
    simp only [P, mul_add]
    refine ⟨ha.add hb, ?_⟩
    rw [integral_add ha hb, two_mul]
    exact add_le_add ha₄ hb₄
  have hsum := (integrable_finsetSum Finset.univ (fun z _ => (hP z).1)).const_mul (4 / area U)
  have hpoint := streamOperator_norm_sq_le_face_products U
  have hi := hsum.mono' hm (ae_of_all μ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpoint (g ω) (F ω))
  calc
    _ ≤ ∫ ω, (4 / area U) * ∑ z : Face U, P z ω ∂μ :=
      integral_mono hi hsum fun ω => hpoint (g ω) (F ω)
    _ = (4 / area U) * ∑ z : Face U, ∫ ω, P z ω ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun z _ => (hP z).1)]
    _ ≤ (4 / area U) * ∑ _z : Face U, 2 * (Real.sqrt G * Real.sqrt H) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => (hP z).2)
        (div_nonneg (by norm_num) (area_pos U).le)
    _ = _ := by
      have hc : (Fintype.card (Face U) : ℝ) = area U := by
        simp [Face, area, Fintype.card_prod]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hc]
      field_simp [area_ne_zero U]
      ring

/-- The cross term with the added stream has zero expectation when the
potential field and the old residual are measurable under the conditioning. -/
theorem integral_inner_streamOperator_eq_zero_of_condExp
    (U : Rect) {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    [IsFiniteMeasure μ] (hm : m ≤ m₀)
    (h : Ω → Face U → ℝ) (F R : Ω → EdgeField U)
    (hF : StronglyMeasurable[m] F) (hR : StronglyMeasurable[m] R)
    (hInt : ∀ x : Face U, Integrable (fun ω => h ω x) μ)
    (hmom : ∀ x : Face U, Integrable (fun ω => h ω x *
      (faceA U (R ω) x * faceB U (F ω) x - faceB U (R ω) x * faceA U (F ω) x)) μ)
    (hcenter : ∀ x : Face U, μ[(fun ω => h ω x) | m] =ᵐ[μ] 0) :
    (∫ ω, inner ℝ (R ω) (streamOperator U (h ω) (F ω)) ∂μ) = 0 := by
  let L (x : Face U) (ω : Ω) :=
    faceA U (R ω) x * faceB U (F ω) x - faceB U (R ω) x * faceA U (F ω) x
  have hL (x : Face U) : StronglyMeasurable[m] (L x) := by
    exact (((faceALinear U x).continuous.comp_stronglyMeasurable hR).mul
      ((faceBLinear U x).continuous.comp_stronglyMeasurable hF)).sub
        (((faceBLinear U x).continuous.comp_stronglyMeasurable hR).mul
          ((faceALinear U x).continuous.comp_stronglyMeasurable hF))
  have hz (x : Face U) : (∫ ω, h ω x * L x ω ∂μ) = 0 := by
    simpa only [setIntegral_univ] using
      setIntegral_mul_eq_zero_of_condExp_eq_zero (μ := μ) hm
        (G := Set.univ) MeasurableSet.univ (hL x) (hInt x)
        (hmom x).restrict (hcenter x)
  simp_rw [streamOperator_inner, streamForm]
  change (∫ ω, -(2 / area U) * ∑ x : Face U, h ω x * L x ω ∂μ) = 0
  have hi (x : Face U) (_ : x ∈ Finset.univ) : Integrable (fun ω => h ω x * L x ω) μ := hmom x
  rw [integral_const_mul, integral_finsetSum Finset.univ hi]
  simp_rw [hz, Finset.sum_const_zero, mul_zero]

/-- The energy of the original residual plus the second moment of the
added stream term is exactly the expected energy at the new cutoff. -/
theorem integral_residualEnergy_add_stream_of_condExp
    (U : Rect) {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    [IsFiniteMeasure μ] (hm : m ≤ m₀)
    (g h : Ω → Face U → ℝ) (F J : Ω → EdgeField U) :
    let R ω := J ω - streamOperator U (g ω) (F ω)
    let B ω := streamOperator U (h ω) (F ω)
    StronglyMeasurable[m] F → StronglyMeasurable[m] R →
    MemLp R 2 μ → MemLp B 2 μ →
    (∀ x : Face U, Integrable (fun ω => h ω x) μ) →
    (∀ x : Face U, Integrable (fun ω => h ω x *
      (faceA U (R ω) x * faceB U (F ω) x - faceB U (R ω) x * faceA U (F ω) x)) μ) →
    (∀ x : Face U, μ[(fun ω => h ω x) | m] =ᵐ[μ] 0) →
    (∫ ω, ‖J ω - streamOperator U (fun x => g ω x + h ω x) (F ω)‖ ^ 2 ∂μ) =
      (∫ ω, ‖R ω‖ ^ 2 ∂μ) + ∫ ω, ‖B ω‖ ^ 2 ∂μ := by
  intro R B hF hR hR₂ hB₂ hInt hmom hcenter
  have hc : (∫ ω, inner ℝ (R ω) (B ω) ∂μ) = 0 :=
    integral_inner_streamOperator_eq_zero_of_condExp U hm h F R hF hR hInt hmom hcenter
  have hinner : Integrable (fun ω => inner ℝ (R ω) (B ω)) μ := by
    refine (L2.integrable_inner (hR₂.toLp R) (hB₂.toLp B)).congr ?_
    filter_upwards [hR₂.coeFn_toLp, hB₂.coeFn_toLp] with ω h₁ h₂
    rw [h₁, h₂]
  have hRint := hR₂.integrable_norm_pow' (p := 2)
  have hBint := hB₂.integrable_norm_pow' (p := 2)
  have he (ω : Ω) : ‖J ω - streamOperator U (fun x => g ω x + h ω x) (F ω)‖ ^ 2 =
      ‖R ω‖ ^ 2 + ‖B ω‖ ^ 2 - 2 * inner ℝ (R ω) (B ω) := by
    rw [streamOperator_add, LinearMap.add_apply, ← sub_sub]
    change ‖R ω - B ω‖ ^ 2 = _
    rw [norm_sub_sq_real]
    ring
  simp_rw [he]
  have hab : Integrable (fun ω => ‖R ω‖ ^ 2 + ‖B ω‖ ^ 2) μ := hRint.add hBint
  have hc₂ : Integrable (fun ω => 2 * inner ℝ (R ω) (B ω)) μ := hinner.const_mul 2
  rw [integral_sub hab hc₂, integral_add hRint hBint, integral_const_mul, hc, mul_zero, sub_zero]

end
end SquareIce.CellGrid.Rect
