import SquareIce.InfiniteVolume.ActualOmittedStream
import SquareIce.InfiniteVolume.ForwardCurrentHodge
import SquareIce.Probability.ActualTiledCorrectorQequ
import Mathlib.Analysis.Normed.Module.HahnBanach

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

local instance omittedCurrentFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A preimage in the range of a continuous linear map, used only to define
its bounded pairing functional. -/
noncomputable def rangePreimage (A : H →L[ℂ] K)
    (x : LinearMap.range A.toLinearMap) : H :=
  Classical.choose x.property

omit [CompleteSpace H] [CompleteSpace K] in
lemma apply_rangePreimage (A : H →L[ℂ] K)
    (x : LinearMap.range A.toLinearMap) :
    A (rangePreimage A x) = x :=
  Classical.choose_spec x.property

omit [CompleteSpace H] [CompleteSpace K] in
lemma inner_rangePreimage_eq_of_bound (A : H →L[ℂ] K) (r : H) (C : ℝ)
    (hbound : ∀ g : H, ‖⟪r, g⟫_ℂ‖ ≤ C * ‖A g‖)
    (g : H) (hg : A g = 0) :
    ⟪r, g⟫_ℂ = 0 := by
  have h := hbound g
  rw [hg, norm_zero, mul_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

/-- The bounded pairing functional on the range of `A`. -/
noncomputable def rangePairing (A : H →L[ℂ] K) (r : H) (C : ℝ)
    (hbound : ∀ g : H, ‖⟪r, g⟫_ℂ‖ ≤ C * ‖A g‖) :
    StrongDual ℂ (LinearMap.range A.toLinearMap) := by
  let hzero : ∀ g : H, A g = 0 → ⟪r, g⟫_ℂ = 0 :=
    fun g hg => inner_rangePreimage_eq_of_bound A r C hbound g hg
  let f : LinearMap.range A.toLinearMap →ₗ[ℂ] ℂ :=
    { toFun := fun x => ⟪r, rangePreimage A x⟫_ℂ
      map_add' := by
        intro x y
        have hz := hzero
          (rangePreimage A (x + y) - rangePreimage A x - rangePreimage A y)
          (by simp only [map_sub, apply_rangePreimage, Submodule.coe_add]; simp)
        simp only [inner_sub_right, sub_eq_zero] at hz
        linear_combination hz
      map_smul' := by
        intro c x
        have hz := hzero
          (rangePreimage A (c • x) - c • rangePreimage A x)
          (by simp only [map_sub, map_smul, apply_rangePreimage, Submodule.coe_smul]; simp)
        simp only [inner_sub_right, inner_smul_right, sub_eq_zero] at hz
        linear_combination hz }
  apply LinearMap.mkContinuous f C
  intro x
  change ‖⟪r, rangePreimage A x⟫_ℂ‖ ≤ C * ‖x‖
  have hx := hbound (rangePreimage A x)
  rw [apply_rangePreimage] at hx
  exact hx

omit [CompleteSpace H] [CompleteSpace K] in
/-- A real-part estimate controls the full complex pairing after a unit-phase
rotation of the test vector. -/
lemma norm_inner_le_of_abs_re_inner_le (A : H →L[ℂ] K) (r : H) (C : ℝ)
    (hbound : ∀ g : H, |re ⟪g, r⟫_ℂ| ≤ C * ‖A g‖) (g : H) :
    ‖⟪r, g⟫_ℂ‖ ≤ C * ‖A g‖ := by
  let z : ℂ := ⟪r, g⟫_ℂ
  by_cases hz : z = 0
  · have hnonneg : 0 ≤ C * ‖A g‖ :=
      (abs_nonneg (re ⟪g, r⟫_ℂ)).trans (hbound g)
    simpa only [z, hz, norm_zero] using hnonneg
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let a : ℂ := (starRingEnd ℂ) z / (‖z‖ : ℂ)
    have ha_norm : ‖a‖ = 1 := by
      simp [a, hzpos.ne']
    have ha_z : a * z = (‖z‖ : ℂ) := by
      dsimp [a]
      rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
      simp only [Complex.ofReal_pow]
      field_simp [show (‖z‖ : ℂ) ≠ 0 from by exact_mod_cast hzpos.ne']
    have h := hbound (a • g)
    rw [inner_re_symm (a • g) r, inner_smul_right, show ⟪r, g⟫_ℂ = z from rfl,
      ha_z, map_smul, norm_smul, ha_norm, one_mul] at h
    change |Complex.re (‖z‖ : ℂ)| ≤ C * ‖A g‖ at h
    rw [Complex.ofReal_re, abs_of_pos hzpos] at h
    simpa only [abs_of_pos hzpos, z] using h

/-- A bounded functional of `A g` is represented by an actual Hilbert-space
vector, with the adjoint identity and the same norm bound. -/
theorem exists_adjoint_eq_of_norm_inner_le (A : H →L[ℂ] K) (r : H) (C : ℝ)
    (hC : 0 ≤ C) (hbound : ∀ g : H, ‖⟪r, g⟫_ℂ‖ ≤ C * ‖A g‖) :
    ∃ w : K, ‖w‖ ≤ C ∧ (A†) w = r := by
  let f := rangePairing A r C hbound
  obtain ⟨e, he, hnorm⟩ := exists_extension_norm_eq
    (LinearMap.range A.toLinearMap) f
  let w : K := (InnerProductSpace.toDual ℂ K).symm e
  have hfnorm : ‖f‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro x
    change ‖⟪r, rangePreimage A x⟫_ℂ‖ ≤ C * ‖x‖
    have hx := hbound (rangePreimage A x)
    rw [apply_rangePreimage] at hx
    exact hx
  have henorm : ‖e‖ ≤ C := hnorm.trans_le hfnorm
  have hwnorm : ‖w‖ ≤ C := by
    rw [show ‖w‖ = ‖e‖ from by
      exact (InnerProductSpace.toDual ℂ K).symm.norm_map e]
    exact henorm
  refine ⟨w, hwnorm, ?_⟩
  apply ext_inner_right ℂ
  intro g
  rw [A.adjoint_inner_left]
  change ⟪w, A g⟫_ℂ = ⟪r, g⟫_ℂ
  rw [InnerProductSpace.toDual_symm_apply]
  rw [he ⟨A g, ⟨g, rfl⟩⟩]
  change ⟪r, rangePreimage A ⟨A g, ⟨g, rfl⟩⟩⟫_ℂ = ⟪r, g⟫_ℂ
  have hz := inner_rangePreimage_eq_of_bound A r C hbound
    (rangePreimage A ⟨A g, ⟨g, rfl⟩⟩ - g)
    (by simp only [map_sub, apply_rangePreimage, sub_self])
  simp only [inner_sub_right, sub_eq_zero] at hz
  exact hz

/-- The two ordinary nearest-neighbour forward differences. -/
noncomputable def forwardComponent (D : StationaryModel) : Fin 2 → D.H →L[ℂ] D.H :=
  ![D.difference (step 0), D.difference (step 1)]

/-- The `L²` Hilbert space of two-forward currents and its gradient map. -/
noncomputable def forwardGradient (D : StationaryModel) :
    D.H →L[ℂ] PiLp 2 (fun _ : Fin 2 => D.H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => D.H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (forwardComponent D))

@[simp] lemma forwardGradient_apply (D : StationaryModel) (v : D.H) (k : Fin 2) :
    forwardGradient D v k = forwardComponent D k v := rfl

lemma adjoint_forwardGradient (D : StationaryModel)
    (w : PiLp 2 (fun _ : Fin 2 => D.H)) :
    ((forwardGradient D)†) w = ∑ k, (((forwardComponent D k)†) (w k)) := by
  apply ext_inner_left ℂ
  intro v
  rw [(forwardGradient D).adjoint_inner_right, PiLp.inner_apply]
  simp only [forwardGradient_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [(forwardComponent D k).adjoint_inner_right]

lemma forwardGradient_adjoint (D : StationaryModel)
    (w : PiLp 2 (fun _ : Fin 2 => D.H)) :
    ((forwardGradient D)†) w = forwardDivergence D (w 0) (w 1) := by
  rw [adjoint_forwardGradient, Fin.sum_univ_two, forwardDivergence_eq]
  simp only [forwardComponent, Matrix.cons_val_zero, Matrix.cons_val_one,
    D.adjoint_difference]

lemma forwardGradient_norm_sq (D : StationaryModel) (v : D.H) :
    ‖forwardGradient D v‖ ^ 2 =
      ‖D.difference (step 0) v‖ ^ 2 + ‖D.difference (step 1) v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  rfl

lemma norm_difference_neg (D : StationaryModel) (z : Lattice) (v : D.H) :
    ‖D.difference (-z) v‖ = ‖D.difference z v‖ := by
  have hL : D.difference (-z) =
      -(D.translateL (-z)).comp (D.difference z) := by
    simp only [difference, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_id]
    apply ContinuousLinearMap.ext
    intro w
    simp only [neg_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [D.translateL_apply_translateL, neg_add_cancel, D.translateL_zero]
    abel
  rw [hL]
  simp only [neg_apply, ContinuousLinearMap.comp_apply,
    norm_neg, D.norm_translateL]

lemma faceMap_norm_eq_forwardGradient (D : StationaryModel) (v : D.H) :
    ‖D.faceMap v‖ = ‖forwardGradient D v‖ := by
  have hback := fun i : Axis => norm_difference_neg D (step i) v
  have henergy : 2 * D.dirichletEnergy v = ‖forwardGradient D v‖ ^ 2 := by
    rw [forwardGradient_norm_sq]
    unfold dirichletEnergy
    rw [Fin.sum_univ_two]
    change 2 * ((1 / 4 : ℝ) *
      ((‖D.difference (step 0) v‖ ^ 2 + ‖D.difference (-step 0) v‖ ^ 2) +
        (‖D.difference (step 1) v‖ ^ 2 + ‖D.difference (-step 1) v‖ ^ 2))) = _
    rw [hback 0, hback 1]
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [D.faceMap_norm_sq]
  exact henergy

/-- **Actual omitted stream current.**  The scalar remainder is exactly the
literal full-minus-cutoff forcing.  The two `L²` current components represent
the full-minus-cutoff corrector stream by Riesz representation on the actual
two-forward gradients. -/
theorem exists_omittedResidual_current (D : StationaryModel)
    (ψ : StreamBoundedFace D) (xi : Axis → ℝ) (u : Lp ℂ 4 D.π) :
    ∃ c0 c1 : D.H,
      omittedResidual D ψ xi u =
        omittedForcing D ψ xi + forwardDivergence D c0 c1 ∧
      ‖c0‖ ^ 2 + ‖c1‖ ^ 2 ≤
        (4 * Real.sqrt 2 * omittedStreamFaceNorm D ψ * ‖u‖) ^ 2 := by
  let A := forwardGradient D
  let r := omittedStreamOperator D ψ (fourToTwo D u)
  let C : ℝ := 4 * Real.sqrt 2 * omittedStreamFaceNorm D ψ * ‖u‖
  have hC : 0 ≤ C := by
    have hF := omittedStreamFaceNorm_nonneg D ψ
    have hu : 0 ≤ ‖u‖ := norm_nonneg u
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hF) hu
  have hreal (g : D.H) : |re ⟪g, r⟫_ℂ| ≤ C * ‖A g‖ := by
    have h := abs_re_inner_omittedStream_le D ψ u g
    calc
      |re ⟪g, r⟫_ℂ| ≤
          4 * Real.sqrt 2 * omittedStreamFaceNorm D ψ * ‖u‖ * ‖D.faceMap g‖ := h
      _ = C * ‖A g‖ := by
        rw [faceMap_norm_eq_forwardGradient]
  have hcomplex (g : D.H) : ‖⟪r, g⟫_ℂ‖ ≤ C * ‖A g‖ :=
    norm_inner_le_of_abs_re_inner_le A r C hreal g
  obtain ⟨w, hwnorm, hw⟩ := exists_adjoint_eq_of_norm_inner_le A r C hC hcomplex
  have hstream : forwardDivergence D (w 0) (w 1) = r := by
    rw [← forwardGradient_adjoint D w]
    exact hw
  have hnormsq : ‖(w 0 : D.H)‖ ^ 2 + ‖(w 1 : D.H)‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  refine ⟨w 0, w 1, ?_, ?_⟩
  · rw [omittedResidual]
    change r + omittedForcing D ψ xi = _
    rw [← hstream]
    exact add_comm _ _
  · rw [hnormsq]
    exact (sq_le_sq₀ (norm_nonneg _) hC).mpr hwnorm

/-- The new current is genuinely a current for the literal omitted stream,
not a `v = omittedResidual, c = 0` split.  This form cancels the retained
forcing from the preceding decomposition. -/
theorem exists_omittedStream_current (D : StationaryModel)
    (ψ : StreamBoundedFace D) (xi : Axis → ℝ) (u : Lp ℂ 4 D.π) :
    ∃ c0 c1 : D.H,
      omittedStreamOperator D ψ (fourToTwo D u) = forwardDivergence D c0 c1 ∧
      ‖c0‖ ^ 2 + ‖c1‖ ^ 2 ≤
        (4 * Real.sqrt 2 * omittedStreamFaceNorm D ψ * ‖u‖) ^ 2 := by
  obtain ⟨c0, c1, hsplit, hnorm⟩ := exists_omittedResidual_current D ψ xi u
  rw [omittedResidual] at hsplit
  have heq : omittedStreamOperator D ψ (fourToTwo D u) = forwardDivergence D c0 c1 := by
    calc
      omittedStreamOperator D ψ (fourToTwo D u) =
          (omittedStreamOperator D ψ (fourToTwo D u) + omittedForcing D ψ xi) -
            omittedForcing D ψ xi := by abel
      _ = (omittedForcing D ψ xi + forwardDivergence D c0 c1) -
            omittedForcing D ψ xi := by rw [hsplit]
      _ = forwardDivergence D c0 c1 := by abel
  exact ⟨c0, c1, heq, hnorm⟩

end
end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

local instance omittedCurrentTrialFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) :=
  ⟨by norm_num⟩

/-- **Actual tiled-cell `qequ` with an `L²` omitted current.**  This is the
literal zero-mass/symmetric-rate-one model at the common cell datum.  The
scalar tail is the full-minus-cutoff forcing, and the new two-component current
is added to the previously accepted tiled residual. -/
theorem environmentMarginalBridge_qequ_actualOmittedResidual_current
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect) (P : Datum2) :
    ∃ c0 c1 : D.H,
      -(2 : ℂ) •
          (D.driftXi (fun i => (WithLp.fst P).ofLp i) +
            D.G (environmentMarginalBridge D G U 1 one_pos P).trial) =
        omittedForcing D (StationaryModel.cutoffFace D G)
            (fun i => (WithLp.fst P).ofLp i) +
          forwardDivergence D
            ((environmentMarginalBridge D G U 1 one_pos P).residualZero + c0)
            ((environmentMarginalBridge D G U 1 one_pos P).residualOne + c1) ∧
      ‖c0‖ ^ 2 + ‖c1‖ ^ 2 ≤
        (4 * Real.sqrt 2 *
          omittedStreamFaceNorm D (StationaryModel.cutoffFace D G) *
            ‖environmentMarginalTrialL4 D G U 1 one_pos P‖) ^ 2 := by
  obtain ⟨c0, c1, hsplit, hnorm⟩ := exists_omittedResidual_current D
    (StationaryModel.cutoffFace D G) (fun i => (WithLp.fst P).ofLp i)
    (environmentMarginalTrialL4 D G U 1 one_pos P)
  refine ⟨c0, c1, ?_, hnorm⟩
  exact environmentMarginalBridge_qequ_of_omittedResidual_split D G U P
    (omittedForcing D (StationaryModel.cutoffFace D G)
      (fun i => (WithLp.fst P).ofLp i)) c0 c1 hsplit

end
end SquareIce.InfiniteVolume.StationaryCellTrial
