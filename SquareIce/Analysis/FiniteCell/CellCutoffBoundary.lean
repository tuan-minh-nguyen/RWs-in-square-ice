import SquareIce.Analysis.FiniteCell.CellEdgeMoments
import SquareIce.Analysis.Comparison.CelwideSmoothCutoff
import SquareIce.Analysis.Contraction.LocalRegularizationMoment

/-! # The weighted boundary error of a scalar cutoff -/

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators ENNReal

namespace SquareIce.CellGrid.Rect

open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport
open SquareIce.Analysis.O3CelwideScalarTrial SquareIce.Analysis.O3CelwideSmoothCutoff
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2StationaryComparison
open SquareIce.Analysis.O3WideCorrectorMacroMoments (edgeBase edgeDirection)

noncomputable section

/-- The base vertex of an edge lies at least `b` lattice steps from all sides. -/
def edgeInInterior (U : Rect) (b : ℕ) : Edge U → Prop
  | Sum.inl e => b ≤ min e.1.val (U.m - e.1.val) ∧ b ≤ min e.2.val (U.n - e.2.val)
  | Sum.inr e => b ≤ min e.1.val (U.m - e.1.val) ∧ b ≤ min e.2.val (U.n - e.2.val)

instance (U : Rect) (b : ℕ) : DecidablePred (edgeInInterior U b) := fun e =>
  match e with
  | Sum.inl _ => inferInstanceAs (Decidable (_ ∧ _))
  | Sum.inr _ => inferInstanceAs (Decidable (_ ∧ _))

private theorem sum_axis_boundary_le (N b d : ℕ) (hd : d ≤ N + 1) :
    (∑ i : Fin d, if min i.val (N - i.val) < b then (1 : ℝ) else 0) ≤ 2 * b := by
  classical
  have hL : (Finset.univ.filter (fun i : Fin d => i.val < b)).card ≤ b := by
    simpa using Finset.card_le_card_of_injOn (fun i : Fin d => i.val)
      (t := Finset.range b)
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun i _ j _ hij => Fin.ext hij)
  have hR : (Finset.univ.filter (fun i : Fin d => N - i.val < b)).card ≤ b := by
    simpa using Finset.card_le_card_of_injOn (fun i : Fin d => N - i.val)
      (t := Finset.range b)
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun i _ j _ hij => Fin.ext (by
        change N - i.val = N - j.val at hij
        have hi := i.isLt
        have hj := j.isLt
        omega))
  calc
    _ ≤ ∑ i : Fin d, ((if i.val < b then (1 : ℝ) else 0) +
        (if N - i.val < b then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h₁ : i.val < b <;> by_cases h₂ : N - i.val < b <;>
        simp [h₁, h₂]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
      have h₁ : ((Finset.univ.filter (fun i : Fin d => i.val < b)).card : ℝ) ≤ b := by
        exact_mod_cast hL
      have h₂ : ((Finset.univ.filter (fun i : Fin d => N - i.val < b)).card : ℝ) ≤ b := by
        exact_mod_cast hR
      linarith only [h₁, h₂]

private theorem sum_rect_boundary_le (m n b d k : ℕ) (hd : d ≤ m + 1) (hk : k ≤ n + 1) :
    (∑ ij : Fin d × Fin k, if b ≤ min ij.1.val (m - ij.1.val) ∧
        b ≤ min ij.2.val (n - ij.2.val) then (0 : ℝ) else 1) ≤
      2 * b * ((d : ℝ) + k) := by
  classical
  let a (i : Fin d) : ℝ := if min i.val (m - i.val) < b then 1 else 0
  let c (j : Fin k) : ℝ := if min j.val (n - j.val) < b then 1 else 0
  calc
    _ ≤ ∑ ij : Fin d × Fin k, (a ij.1 + c ij.2) := by
      apply Finset.sum_le_sum
      intro ij _
      dsimp only [a, c]
      split_ifs <;> norm_num
      all_goals omega
    _ = (k : ℝ) * (∑ i, a i) + (d : ℝ) * (∑ j, c j) := by
      rw [Finset.sum_add_distrib]
      simp [Fintype.sum_prod_type, ← Finset.mul_sum]
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left (sum_axis_boundary_le m b d hd)
        (Nat.cast_nonneg (α := ℝ) k)
      have h₂ := mul_le_mul_of_nonneg_left (sum_axis_boundary_le n b k hk)
        (Nat.cast_nonneg (α := ℝ) d)
      change (k : ℝ) * (∑ i, a i) ≤ _ at h₁
      change (d : ℝ) * (∑ j, c j) ≤ _ at h₂
      linarith only [h₁, h₂]

/-- The total boundary weight is proportional to the width and perimeter. -/
theorem sum_edgeWeight_not_interior_le (U : Rect) (b : ℕ) :
    (∑ e : Edge U, edgeWeight U e * (if edgeInInterior U b e then (0 : ℝ) else 1)) ≤
      4 * (b : ℝ) * ((U.m : ℝ) + U.n + 1) := by
  calc
    _ ≤ ∑ e : Edge U, if edgeInInterior U b e then (0 : ℝ) else 1 := by
      apply Finset.sum_le_sum
      intro e _
      split_ifs
      · simp
      · simpa using edgeWeight_le_one U e
    _ ≤ _ := by
      rw [Fintype.sum_sum_type]
      have h₁ := sum_rect_boundary_le U.m U.n b U.m (U.n + 1) (Nat.le_succ _) le_rfl
      have h₂ := sum_rect_boundary_le U.m U.n b (U.m + 1) U.n le_rfl (Nat.le_succ _)
      simp only [Nat.cast_add, Nat.cast_one] at h₁ h₂
      simp only [edgeInInterior]
      exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- A uniform second-moment bound on a boundary-supported field gives a
perimeter-over-area estimate in the weighted norm. -/
theorem integral_norm_sq_le_of_zero_on_interior
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (U : Rect) (b : ℕ)
    (F : Ω → EdgeField U) (hf : ∀ e, MemLp (fun ω => F ω e) 2 μ)
    (hz : ∀ e, edgeInInterior U b e → ∀ᵐ ω ∂μ, F ω e = 0)
    {H : ℝ} (hH : 0 ≤ H) (h₂ : ∀ e, (∫ ω, F ω e ^ 2 ∂μ) ≤ H) :
    (∫ ω, ‖F ω‖ ^ 2 ∂μ) ≤
      4 * (b : ℝ) * ((U.m : ℝ) + U.n + 1) / area U * H := by
  simp_rw [norm_sq_eq_sum, mul_assoc, ← pow_two]
  have hi (e : Edge U) : Integrable (fun ω => edgeWeight U e * F ω e ^ 2) μ :=
    (hf e).integrable_sq.const_mul _
  rw [integral_const_mul, integral_finsetSum _ (fun e _ => hi e)]
  simp_rw [integral_const_mul]
  calc
    _ ≤ (area U)⁻¹ * ∑ e, edgeWeight U e * (if edgeInInterior U b e then (0 : ℝ) else 1) * H := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (area_pos U).le)
      apply Finset.sum_le_sum
      intro e _
      by_cases he : edgeInInterior U b e
      · have hzero : (∫ ω, F ω e ^ 2 ∂μ) = 0 := by
          rw [integral_congr_ae (f := fun ω => F ω e ^ 2) (g := fun _ => (0 : ℝ))]
          · simp
          · filter_upwards [hz e he] with ω hω
            simp [hω]
        simp [he, hzero]
      · simpa only [he, if_false, mul_one, mul_assoc] using
          mul_le_mul_of_nonneg_left (h₂ e) (edgeWeight_pos U e).le
    _ ≤ _ := by
      rw [← Finset.sum_mul, div_eq_mul_inv]
      have h := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sum_edgeWeight_not_interior_le U b) hH)
        (inv_nonneg.mpr (area_pos U).le)
      linarith only [h]

private theorem latticeSmoothCutoff_eq_one (U : Rect) {a i j : ℕ} (ha : 0 < a)
    (hi : 3 * a + 2 ≤ min i (U.m - i)) (hj : 3 * a + 2 ≤ min j (U.n - j)) :
    latticeSmoothCutoff U a (i, j) = 1 := by
  apply latticeSmoothCutoff_eq_one_of_interior U ha (⟨i, by omega⟩, ⟨j, by omega⟩) hi hj

private theorem latticeSmoothCutoff_eq_one_at_edge (U : Rect) {a : ℕ} (ha : 0 < a)
    (e : Edge U) (he : edgeInInterior U (3 * a + 3) e) :
    latticeSmoothCutoff U a (edgeBase e) = 1 ∧
      (∀ i, latticeSmoothCutoff U a (edgeBase e + step i) = 1) ∧
      ∀ i, latticeSmoothCutoff U a (edgeBase e - step i) = 1 := by
  have hbase {i j : ℕ}
      (hi : 3 * a + 3 ≤ min i (U.m - i)) (hj : 3 * a + 3 ≤ min j (U.n - j)) :
      let z : Lattice := (i, j)
      latticeSmoothCutoff U a z = 1 ∧
        (∀ k, latticeSmoothCutoff U a (z + step k) = 1) ∧
        ∀ k, latticeSmoothCutoff U a (z - step k) = 1 := by
    dsimp only
    refine ⟨latticeSmoothCutoff_eq_one U ha (by omega) (by omega), ?_, ?_⟩
    · intro k
      fin_cases k
      · change latticeSmoothCutoff U a (((i : ℤ), (j : ℤ)) + step 0) = 1
        simpa only [step_zero, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one]
          using latticeSmoothCutoff_eq_one U ha (i := i + 1) (j := j) (by omega) (by omega)
      · change latticeSmoothCutoff U a (((i : ℤ), (j : ℤ)) + step 1) = 1
        simpa only [step_one, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one]
          using latticeSmoothCutoff_eq_one U ha (i := i) (j := j + 1) (by omega) (by omega)
    · intro k
      fin_cases k
      · change latticeSmoothCutoff U a (((i : ℤ), (j : ℤ)) - step 0) = 1
        simpa only [step_zero, Prod.mk_sub_mk, sub_zero, Int.natCast_sub (by omega : 1 ≤ i),
          Nat.cast_one] using latticeSmoothCutoff_eq_one U ha (i := i - 1) (j := j)
          (by omega) (by omega)
      · change latticeSmoothCutoff U a (((i : ℤ), (j : ℤ)) - step 1) = 1
        simpa only [step_one, Prod.mk_sub_mk, sub_zero, Int.natCast_sub (by omega : 1 ≤ j),
          Nat.cast_one] using latticeSmoothCutoff_eq_one U ha (i := i) (j := j - 1)
          (by omega) (by omega)
  cases e with
  | inl e => exact hbase he.1 he.2
  | inr e => exact hbase he.1 he.2

/-- Cutoff gradient as a literal finite-cell field. -/
def smoothCutoffGradient (U : Rect) (a : ℕ) (v : Lattice → ℝ) : EdgeField U :=
  gradient U (restrictCutoffPotential U (latticeSmoothCutoff U a) v)

theorem smoothCutoffGradient_apply (U : Rect) (a : ℕ) (v : Lattice → ℝ) (e : Edge U) :
    smoothCutoffGradient U a v e =
      forwardDifference (edgeDirection e) (fun z => latticeSmoothCutoff U a z * v z)
        (edgeBase e) := by
  cases e with
  | inl e =>
    have hs : (e.1.succ.val : ℤ) = e.1.val + 1 := by simp
    simp only [smoothCutoffGradient, gradient_h, restrictCutoffPotential, restrictVertex,
      forwardDifference, edgeBase, edgeDirection, step_zero, Prod.mk_add_mk, add_zero,
      hs, Fin.val_castSucc]
  | inr e =>
    have hs : (e.2.succ.val : ℤ) = e.2.val + 1 := by simp
    simp only [smoothCutoffGradient, gradient_v, restrictCutoffPotential, restrictVertex,
      forwardDifference, edgeBase, edgeDirection, step_one, Prod.mk_add_mk, add_zero,
      hs, Fin.val_castSucc]

/-- Cutoff curl as a literal finite-cell field. -/
def smoothCutoffCurl (U : Rect) (a : ℕ) (v : Lattice → ℝ) : EdgeField U :=
  finiteBackwardCurl U (restrictCutoffPotential U (latticeSmoothCutoff U a) v)

theorem smoothCutoffGradient_mem_potZero (U : Rect) (a : ℕ) (v : Lattice → ℝ) :
    smoothCutoffGradient U a v ∈ potZero U := by
  refine ⟨⟨restrictCutoffPotential U (latticeSmoothCutoff U a) v, ?_⟩, rfl⟩
  intro x hx
  simp [restrictCutoffPotential, restrictVertex, show latticeSmoothCutoff U a (x.1.val, x.2.val) = 0
    from latticeSmoothCutoff_boundary U a x hx]

theorem smoothCutoffCurl_mem_solZero (U : Rect) (a : ℕ) (v : Lattice → ℝ) :
    smoothCutoffCurl U a v ∈ solZero U := by
  apply finiteBackwardCurl_mem_solZero
  · intro x hx
    have h := latticeSmoothCutoff_far U a x hx
    exact mul_eq_zero_of_left h _
  · intro x hx
    have h := latticeSmoothCutoff_boundary U a x hx
    exact mul_eq_zero_of_left h _

private theorem smoothCutoffCurl_inl_of_pos (U : Rect) (a : ℕ) (v : Lattice → ℝ)
    (e : HEdge U) (he : 0 < e.2.val) :
    smoothCutoffCurl U a v (Sum.inl e) =
      backwardCurl (fun z => latticeSmoothCutoff U a z * v z)
        (edgeBase (Sum.inl e : Edge U)) 0 := by
  simp only [smoothCutoffCurl, finiteBackwardCurl, extendVertices, restrictCutoffPotential,
    restrictVertex, backwardCurl, edgeBase, Matrix.cons_val_zero, step_one, Prod.mk_sub_mk, sub_zero]
  rw [dif_pos (Nat.lt_succ_of_lt e.1.isLt), dif_pos e.2.isLt,
    dif_pos (Nat.lt_succ_of_lt e.1.isLt), dif_pos (by have := e.2.isLt; omega)]
  rw [Int.natCast_sub he, Nat.cast_one]

private theorem smoothCutoffCurl_inr_of_pos (U : Rect) (a : ℕ) (v : Lattice → ℝ)
    (e : VEdge U) (he : 0 < e.1.val) :
    smoothCutoffCurl U a v (Sum.inr e) =
      backwardCurl (fun z => latticeSmoothCutoff U a z * v z)
        (edgeBase (Sum.inr e : Edge U)) 1 := by
  simp only [smoothCutoffCurl, finiteBackwardCurl, extendVertices, restrictCutoffPotential,
    restrictVertex, backwardCurl, edgeBase, Matrix.cons_val_one, Matrix.cons_val_zero,
    step_zero, Prod.mk_sub_mk, sub_zero]
  rw [dif_pos (by have := e.1.isLt; omega), dif_pos (Nat.lt_succ_of_lt e.2.isLt),
    dif_pos e.1.isLt, dif_pos (Nat.lt_succ_of_lt e.2.isLt)]
  rw [Int.natCast_sub he, Nat.cast_one]

/-- In the plateau the cutoff gradient agrees with the full-lattice gradient. -/
theorem smoothCutoffGradient_eq_on_interior (U : Rect) {a : ℕ} (ha : 0 < a)
    (v : Lattice → ℝ) (e : Edge U) (he : edgeInInterior U (3 * a + 3) e) :
    smoothCutoffGradient U a v e = forwardDifference (edgeDirection e) v (edgeBase e) := by
  obtain ⟨h, h₁, _⟩ := latticeSmoothCutoff_eq_one_at_edge U ha e he
  simp only [smoothCutoffGradient_apply, forwardDifference, h, h₁, one_mul]

/-- In the plateau the cutoff curl agrees with the full-lattice curl. -/
theorem smoothCutoffCurl_eq_on_interior (U : Rect) {a : ℕ} (ha : 0 < a)
    (v : Lattice → ℝ) (e : Edge U) (he : edgeInInterior U (3 * a + 3) e) :
    smoothCutoffCurl U a v e = backwardCurl v (edgeBase e) (edgeDirection e) := by
  obtain ⟨h, _, h₂⟩ := latticeSmoothCutoff_eq_one_at_edge U ha e he
  cases e with
  | inl e =>
    have he' : 0 < e.2.val := by have := he.2; omega
    rw [smoothCutoffCurl_inl_of_pos U a v e he']
    simp only [edgeDirection, backwardCurl, Matrix.cons_val_zero, h, h₂, one_mul]
  | inr e =>
    have he' : 0 < e.1.val := by have := he.1; omega
    rw [smoothCutoffCurl_inr_of_pos U a v e he']
    simp only [edgeDirection, backwardCurl, Matrix.cons_val_one, Matrix.cons_val_zero, h, h₂, one_mul]

private theorem squared_sub_sub_comm (a b c d : ℝ) :
    (a - b - (c - d)) ^ 2 = (b - a - (d - c)) ^ 2 := by ring

theorem integral_sq_spatialReal_le (D : StationaryModel) (u : phaseH D) (z : Lattice) :
    (∫ ω, spatialReal D u z ω ^ 2 ∂law D) ≤ ‖u‖ ^ 2 := by
  rw [SquareIce.Analysis.norm_Lp_pow_eq_integral (by decide : 0 < (2 : ℕ))]
  calc
    _ ≤ ∫ ω, ‖spatial D u z ω‖ ^ 2 ∂law D := by
      apply integral_mono (memLp_spatialReal D u z).integrable_sq
        ((memLp_spatial D u z).integrable_norm_pow' (p := 2))
      intro ω
      change (spatialReal D u z ω) ^ 2 ≤ ‖spatial D u z ω‖ ^ 2
      rw [← sq_abs (spatialReal D u z ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    _ = _ := MeasurePreserving.integral_comp' (f := augTranslateEquiv z)
      (measurePreserving_augTranslate D z) (fun ω => ‖u ω‖ ^ 2)

private theorem integral_sq_spatialReal_sub_le (D : StationaryModel)
    (u : phaseH D) (z k : Lattice) :
    (∫ ω, (spatialReal D u (z + k) ω - spatialReal D u z ω) ^ 2 ∂law D) ≤
      ‖differenceLp D 2 k u‖ ^ 2 := by
  have h := integral_congr_ae ((ae_spatialReal_differenceLp D u z k).fun_comp (fun x : ℝ => x ^ 2))
  exact h.le.trans (integral_sq_spatialReal_le D _ z)

private theorem integral_cutoff_difference_error_sq_le (D : StationaryModel)
    (u : phaseH D) (χ : Lattice → ℝ) (z k : Lattice) {d : ℝ}
    (hχ₀ : 0 ≤ χ (z + k)) (hχ₁ : χ (z + k) ≤ 1)
    (hδ : |χ (z + k) - χ z| ≤ d) :
    (∫ ω, (χ (z + k) * spatialReal D u (z + k) ω - χ z * spatialReal D u z ω -
      (spatialReal D u (z + k) ω - spatialReal D u z ω)) ^ 2 ∂law D) ≤
      2 * (‖differenceLp D 2 k u‖ ^ 2 + d ^ 2 * ‖u‖ ^ 2) := by
  let v := spatialReal D u (z + k)
  let w := spatialReal D u z
  let F := fun ω => χ (z + k) * v ω - χ z * w ω - (v ω - w ω)
  have hF : MemLp F 2 (law D) :=
    (((memLp_spatialReal D u (z + k)).const_mul _).sub
      ((memLp_spatialReal D u z).const_mul _)).sub
        ((memLp_spatialReal D u (z + k)).sub (memLp_spatialReal D u z))
  have h₁ : Integrable (fun ω => (v ω - w ω) ^ 2) (law D) :=
    ((memLp_spatialReal D u (z + k)).sub (memLp_spatialReal D u z)).integrable_sq
  have h₂ : Integrable (fun ω => w ω ^ 2) (law D) := (memLp_spatialReal D u z).integrable_sq
  have hχ : (χ (z + k) - 1) ^ 2 ≤ 1 := by nlinarith only [hχ₀, hχ₁, mul_nonneg hχ₀ (sub_nonneg.mpr hχ₁)]
  have hδ₂ : (χ (z + k) - χ z) ^ 2 ≤ d ^ 2 := by
    rw [← sq_abs (χ (z + k) - χ z)]
    exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
  calc
    _ ≤ ∫ ω, 2 * ((v ω - w ω) ^ 2 + d ^ 2 * w ω ^ 2) ∂law D := by
      apply integral_mono hF.integrable_sq ((h₁.add (h₂.const_mul (d ^ 2))).const_mul 2)
      intro ω
      change F ω ^ 2 ≤ 2 * ((v ω - w ω) ^ 2 + d ^ 2 * w ω ^ 2)
      have he : F ω = (χ (z + k) - 1) * (v ω - w ω) + (χ (z + k) - χ z) * w ω := by
        dsimp only [F]
        ring
      rw [he]
      have hA := mul_le_mul_of_nonneg_right hχ (sq_nonneg (v ω - w ω))
      have hB := mul_le_mul_of_nonneg_right hδ₂ (sq_nonneg (w ω))
      rw [one_mul, ← mul_pow] at hA
      rw [← mul_pow] at hB
      nlinarith only [hA, hB, sq_nonneg ((χ (z + k) - 1) * (v ω - w ω) -
        (χ (z + k) - χ z) * w ω)]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add h₁ (h₂.const_mul _), integral_const_mul]
      gcongr
      · exact integral_sq_spatialReal_sub_le D u z k
      · exact integral_sq_spatialReal_le D u z

theorem memLp_smoothCutoffGradient_apply
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (U : Rect) (a : ℕ) (u : Lp ℂ p (law D)) (e : Edge U) :
    MemLp (fun ω => smoothCutoffGradient U a (fun z => spatialReal D u z ω) e) p (law D) := by
  simp_rw [smoothCutoffGradient_apply, forwardDifference]
  exact ((memLp_spatialReal D u _).const_mul _).sub ((memLp_spatialReal D u _).const_mul _)

theorem memLp_smoothCutoffCurl_apply
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : StationaryModel)
    (U : Rect) (a : ℕ) (u : Lp ℂ p (law D)) (e : Edge U) :
    MemLp (fun ω => smoothCutoffCurl U a (fun z => spatialReal D u z ω) e) p (law D) := by
  have hc (i j : ℕ) : MemLp (fun ω => extendVertices U
      (restrictCutoffPotential U (latticeSmoothCutoff U a) (fun z => spatialReal D u z ω)) i j)
      p (law D) := by
    unfold extendVertices
    split_ifs
    · exact (memLp_spatialReal D u _).const_mul _
    · exact MemLp.zero
    · exact MemLp.zero
  cases e <;> exact (hc _ _).sub (hc _ _)

/-- The weighted mean-square error from putting the stationary gradient on
the finite rectangle. The boundary-layer factor multiplies the full
first-difference and inverse-width second moments. -/
theorem integral_norm_sq_smoothCutoffGradient_error_le (D : StationaryModel)
    (U : Rect) {a : ℕ} (ha : 0 < a) (u : phaseH D) {G : ℝ} (hG : 0 ≤ G)
    (hgrad : ∀ i, ‖differenceLp D 2 (step i) u‖ ^ 2 ≤ G) :
    let v (ω : Ω) (z : Lattice) := spatialReal D u z ω
    let f (ω : Ω) : EdgeField U := fun e => forwardDifference (edgeDirection e) (v ω) (edgeBase e)
    (∫ ω, ‖smoothCutoffGradient U a (v ω) - f ω‖ ^ 2 ∂law D) ≤
      4 * ((3 * a + 3 : ℕ) : ℝ) * ((U.m : ℝ) + U.n + 1) / area U *
        (2 * (G + ((a : ℝ)⁻¹) ^ 2 * ‖u‖ ^ 2)) := by
  intro v f
  let F (ω : Ω) := smoothCutoffGradient U a (v ω) - f ω
  have heq (e : Edge U) (ω : Ω) :
      F ω e = latticeSmoothCutoff U a (edgeBase e + step (edgeDirection e)) *
          v ω (edgeBase e + step (edgeDirection e)) -
        latticeSmoothCutoff U a (edgeBase e) * v ω (edgeBase e) -
        (v ω (edgeBase e + step (edgeDirection e)) - v ω (edgeBase e)) := by
    change smoothCutoffGradient U a (v ω) e - forwardDifference (edgeDirection e) (v ω) (edgeBase e) = _
    rw [smoothCutoffGradient_apply]
    rfl
  apply integral_norm_sq_le_of_zero_on_interior U (3 * a + 3) F
  · intro e
    simp_rw [heq]
    exact (((memLp_spatialReal D u _).const_mul _).sub ((memLp_spatialReal D u _).const_mul _)).sub
      ((memLp_spatialReal D u _).sub (memLp_spatialReal D u _))
  · intro e h
    exact ae_of_all _ fun ω => by
      change smoothCutoffGradient U a (v ω) e - forwardDifference (edgeDirection e) (v ω) (edgeBase e) = 0
      rw [smoothCutoffGradient_eq_on_interior U ha (v ω) e h, sub_self]
  · positivity
  · intro e
    simp_rw [heq]
    have h := integral_cutoff_difference_error_sq_le D u (latticeSmoothCutoff U a)
      (edgeBase e) (step (edgeDirection e)) (d := (a : ℝ)⁻¹)
      (latticeSmoothCutoff_nonneg U a _) (latticeSmoothCutoff_le_one U a _)
      (by simpa only [one_div, forwardDifference] using
        abs_latticeSmoothCutoff_forwardDifference_le U ha (edgeDirection e) (edgeBase e))
    exact h.trans (by gcongr; exact hgrad _)

private theorem memLp_smoothCutoffCurl_error_apply (D : StationaryModel)
    (U : Rect) (a : ℕ) (u : phaseH D) (e : Edge U) :
    MemLp (fun ω =>
      smoothCutoffCurl U a (fun z => spatialReal D u z ω) e -
      backwardCurl (fun z => spatialReal D u z ω) (edgeBase e) (edgeDirection e)) 2 (law D) := by
  refine (memLp_smoothCutoffCurl_apply D U a u e).sub ?_
  cases e <;> exact (memLp_spatialReal D u _).sub (memLp_spatialReal D u _)

/-- The analogous weighted estimate for the backward curl. -/
theorem integral_norm_sq_smoothCutoffCurl_error_le (D : StationaryModel)
    (U : Rect) {a : ℕ} (ha : 0 < a) (u : phaseH D) {G : ℝ} (hG : 0 ≤ G)
    (hgrad : ∀ i, ‖differenceLp D 2 (-step i) u‖ ^ 2 ≤ G) :
    let v (ω : Ω) (z : Lattice) := spatialReal D u z ω
    let j (ω : Ω) : EdgeField U := fun e => backwardCurl (v ω) (edgeBase e) (edgeDirection e)
    (∫ ω, ‖smoothCutoffCurl U a (v ω) - j ω‖ ^ 2 ∂law D) ≤
      4 * ((3 * a + 3 : ℕ) : ℝ) * ((U.m : ℝ) + U.n + 1) / area U *
        (2 * (G + ((a : ℝ)⁻¹) ^ 2 * ‖u‖ ^ 2)) := by
  intro v j
  let J (ω : Ω) := smoothCutoffCurl U a (v ω) - j ω
  apply integral_norm_sq_le_of_zero_on_interior U (3 * a + 3) J
  · exact memLp_smoothCutoffCurl_error_apply D U a u
  · intro e he
    exact ae_of_all _ fun ω => by
      change smoothCutoffCurl U a (v ω) e - backwardCurl (v ω) (edgeBase e) (edgeDirection e) = 0
      rw [smoothCutoffCurl_eq_on_interior U ha (v ω) e he, sub_self]
  · positivity
  · intro e
    have hδ (z : Lattice) (i : Fin 2) :
        |latticeSmoothCutoff U a (z - step i) - latticeSmoothCutoff U a z| ≤ (a : ℝ)⁻¹ := by
      simpa only [forwardDifference, sub_add_cancel, abs_sub_comm, one_div] using
        abs_latticeSmoothCutoff_forwardDifference_le U ha i (z - step i)
    have h (z : Lattice) (i : Fin 2) :
        (∫ ω, (latticeSmoothCutoff U a (z - step i) * v ω (z - step i) -
          latticeSmoothCutoff U a z * v ω z - (v ω (z - step i) - v ω z)) ^ 2 ∂law D) ≤
          2 * (G + ((a : ℝ)⁻¹) ^ 2 * ‖u‖ ^ 2) := by
      have hh := integral_cutoff_difference_error_sq_le D u (latticeSmoothCutoff U a)
        z (-step i) (latticeSmoothCutoff_nonneg U a _) (latticeSmoothCutoff_le_one U a _)
        (by simpa only [sub_eq_add_neg] using hδ z i)
      rw [← sub_eq_add_neg] at hh
      exact hh.trans (by gcongr; exact hgrad _)
    have hzero (z : Lattice) (i : Fin 2) :
        (∫ ω, (v ω (z - step i) - v ω z) ^ 2 ∂law D) ≤
          2 * (G + ((a : ℝ)⁻¹) ^ 2 * ‖u‖ ^ 2) := by
      have hu := integral_sq_spatialReal_sub_le D u z (-step i)
      rw [← sub_eq_add_neg] at hu
      have hmul : 0 ≤ ((a : ℝ)⁻¹) ^ 2 * ‖u‖ ^ 2 := by positivity
      exact hu.trans ((hgrad i).trans (by linarith only [hG, hmul]))
    change (∫ ω, (smoothCutoffCurl U a (v ω) e - backwardCurl (v ω) (edgeBase e) (edgeDirection e)) ^ 2 ∂law D) ≤ _
    cases e with
    | inl e =>
      by_cases he : 0 < e.2.val
      · simp only [smoothCutoffCurl_inl_of_pos U a _ e he, edgeDirection,
          backwardCurl, Matrix.cons_val_zero]
        refine (le_of_eq ?_).trans (h (edgeBase (Sum.inl e : Edge U)) 1)
        exact integral_congr_ae (ae_of_all _ fun ω => squared_sub_sub_comm _ _ _ _)
      · have heq : e.2 = ⟨0, Nat.succ_pos U.n⟩ := Fin.ext (by change e.2.val = 0; omega)
        have hj : ∀ ω, smoothCutoffCurl U a (v ω) (Sum.inl e) = 0 := by
          intro ω
          rw [show e = (e.1, ⟨0, Nat.succ_pos U.n⟩) by exact Prod.ext rfl heq]
          exact finiteBackwardCurl_bottom_eq_zero U _ _
        simpa only [hj, edgeDirection, backwardCurl, Matrix.cons_val_zero,
          zero_sub, neg_sub] using hzero (edgeBase (Sum.inl e : Edge U)) 1
    | inr e =>
      by_cases he : 0 < e.1.val
      · simpa only [smoothCutoffCurl_inr_of_pos U a _ e he, edgeDirection,
          backwardCurl, Matrix.cons_val_one, Matrix.cons_val_zero] using h (edgeBase (Sum.inr e : Edge U)) 0
      · have heq : e.1 = ⟨0, Nat.succ_pos U.m⟩ := Fin.ext (by change e.1.val = 0; omega)
        have hj : ∀ ω, smoothCutoffCurl U a (v ω) (Sum.inr e) = 0 := by
          intro ω
          rw [show e = (⟨0, Nat.succ_pos U.m⟩, e.2) by exact Prod.ext heq rfl]
          exact finiteBackwardCurl_left_eq_zero U _ _
        simpa only [hj, edgeDirection, backwardCurl, Matrix.cons_val_one,
          Matrix.cons_val_zero, zero_sub, even_two.neg_pow] using hzero (edgeBase (Sum.inr e : Edge U)) 0

end
end SquareIce.CellGrid.Rect
