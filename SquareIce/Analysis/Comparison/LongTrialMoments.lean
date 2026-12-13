import SquareIce.Analysis.Comparison.LongStationaryComparison
import SquareIce.Analysis.FiniteCell.CellCutoffMoment
import SquareIce.Analysis.Multipliers.CorrectorExponentCompatibility

/-! # Fourth moments of the cutoff gradient in the actual stream energy -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory
open scoped ENNReal NNReal

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open PhaseAugmented.FinitePVector O2StationaryComparison
open SquareIce.Analysis.O3CelwideScalarTrial O3CelwideScalarCutoffMoments O3CelwideSmoothCutoff
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport
open SquareIce.Analysis.O3WideCorrectorMacroMoments (edgeBase edgeDirection)

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The massive first-direction potential computed in different moment
spaces has the same representative. -/
theorem ae_comparisonV_first_of_ae_eq {D : StationaryModel}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {u : Lp ℂ p (law D)} {v : Lp ℂ q (law D)}
    (h : (u : Ω → ℂ) =ᵐ[law D] (v : Ω → ℂ))
    {μ : ℝ} (hμ : 0 < μ) :
    (comparisonV D p μ u 1 0 : Ω → ℂ) =ᵐ[law D] (comparisonV D q μ v 1 0 : Ω → ℂ) := by
  simp only [comparisonV, one_smul, zero_smul, add_zero]
  change (-(streamCorrectorOne D p μ u) : Lp ℂ p (law D)) =ᵐ[law D]
    (-(streamCorrectorOne D q μ v) : Lp ℂ q (law D))
  filter_upwards [Lp.coeFn_neg (streamCorrectorOne D p μ u),
    Lp.coeFn_neg (streamCorrectorOne D q μ v),
    O2ExponentCompatibility.streamCorrectorOne_ae_eq_of_input_ae_eq D p q hμ u v h]
    with ω h₁ h₂ hw
  rw [h₁, h₂, Pi.neg_apply, Pi.neg_apply, hw]

private theorem ae_spatialReal_of_ae_eq {D : StationaryModel}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {u : Lp ℂ p (law D)} {v : Lp ℂ q (law D)}
    (h : (u : Ω → ℂ) =ᵐ[law D] (v : Ω → ℂ)) (z : Lattice) :
    spatialReal D u z =ᵐ[law D] spatialReal D v z := by
  filter_upwards [ae_comp (measurePreserving_augTranslate D z) h] with ω hω
  exact congrArg Complex.re hω

private theorem ae_cutoffGradient_apply_of_ae_eq {D : StationaryModel}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {u : Lp ℂ p (law D)} {v : Lp ℂ q (law D)}
    (h : (u : Ω → ℂ) =ᵐ[law D] (v : Ω → ℂ)) (U : Rect) (a : ℕ) (e : Edge U) :
    (fun ω => smoothCutoffGradient U a (fun z => spatialReal D u z ω) e) =ᵐ[law D]
      fun ω => smoothCutoffGradient U a (fun z => spatialReal D v z ω) e := by
  filter_upwards [ae_spatialReal_of_ae_eq h (edgeBase e),
    ae_spatialReal_of_ae_eq h (edgeBase e + step (edgeDirection e))] with ω h₀ h₁
  simp only [smoothCutoffGradient_apply, forwardDifference, h₀, h₁]

/-- The norm of the cutoff-gradient observable controls the real fourth
moment on every edge. -/
theorem integral_smoothCutoffGradient_pow_four_le (D : StationaryModel) (U : Rect)
    {a : ℕ} (ha : 0 < a) {μ : ℝ} (hμ : 0 < μ)
    (u : phaseH D) (v : Lp ℂ 4 (law D))
    (huv : (u : Ω → ℂ) =ᵐ[law D] (v : Ω → ℂ)) (e : Edge U) :
    let f (ω : Ω) := smoothCutoffGradient U a
      (fun z => spatialReal D (comparisonV D 2 μ u 1 0) z ω) e
    MemLp f 4 (law D) ∧
      (∫ ω, f ω ^ 4 ∂law D) ≤
        ((‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant (4 : ℝ≥0) +
          (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ / a) * ‖v‖) ^ 4 := by
  intro f
  let w := comparisonV D 4 μ v 1 0
  have haep := ae_cutoffGradient_apply_of_ae_eq (ae_comparisonV_first_of_ae_eq huv hμ) U a e
  have hwₚ := memLp_smoothCutoffGradient_apply D U a w e
  refine ⟨hwₚ.ae_eq haep.symm, ?_⟩
  have h := integral_congr_ae (haep.fun_comp (fun x : ℝ => x ^ 4))
  refine h.le.trans ?_
  let z := edgeBase e
  let i := edgeDirection e
  let χ := latticeSmoothCutoff U a
  let w₁ := spatialLp D (differenceLp D 4 (step i) w) z
  let w₀ := spatialLp D w z
  let Z := cutoffForwardGradientLp D χ w i z
  have he : (fun ω => smoothCutoffGradient U a (fun z => spatialReal D w z ω) e) =ᵐ[law D]
      fun ω => (Z ω).re := by
    filter_upwards [Lp.coeFn_add (χ (z + step i) • w₁) ((χ (z + step i) - χ z) • w₀),
      Lp.coeFn_smul (χ (z + step i)) w₁,
      Lp.coeFn_smul (χ (z + step i) - χ z) w₀,
      (memLp_spatial D (differenceLp D 4 (step i) w) z).coeFn_toLp,
      (memLp_spatial D w z).coeFn_toLp, ae_spatialReal_differenceLp D w z (step i)]
      with ω ha' h₁ h₀ hd hw hdifference
    rw [smoothCutoffGradient_apply, forwardDifference_mul]
    change χ (z + step i) * (spatialReal D w (z + step i) ω - spatialReal D w z ω) +
      (χ (z + step i) - χ z) * spatialReal D w z ω = _
    change (w₁ : Ω → ℂ) ω = _ at hd
    change (w₀ : Ω → ℂ) ω = _ at hw
    change _ = ((χ (z + step i) • w₁ + (χ (z + step i) - χ z) • w₀) ω).re
    rw [ha', Pi.add_apply, h₁, h₀, Pi.smul_apply, Pi.smul_apply, hd, hw, hdifference]
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, spatialReal]
  have hmoment :
      (∫ ω, smoothCutoffGradient U a (fun z => spatialReal D w z ω) e ^ 4 ∂law D) ≤ ‖Z‖ ^ 4 := by
    rw [SquareIce.Analysis.norm_Lp_pow_eq_integral (by decide : 0 < (4 : ℕ))]
    refine (integral_congr_ae (he.fun_comp (fun x : ℝ => x ^ 4))).le.trans ?_
    apply integral_mono ((Lp.memLp Z).re.integrable_norm_pow' (p := 4) |>.congr ?_)
      ((Lp.memLp Z).integrable_norm_pow' (p := 4))
    · intro ω
      change (Z ω).re ^ 4 ≤ ‖Z ω‖ ^ 4
      rw [← show |(Z ω).re| ^ 4 = (Z ω).re ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, pow_mul]]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 4
    · exact ae_of_all _ fun ω => by
        change |(Z ω).re| ^ 4 = (Z ω).re ^ 4
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, pow_mul]
  refine hmoment.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 4)
  let _ : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hnorm := norm_cutoffForwardGradient_comparisonV_le (p := (4 : ℝ≥0))
    (by norm_num) D hμ v ![1, 0] (by exact_mod_cast ha) χ (abs_latticeSmoothCutoff_le_one U a)
    (fun i z => abs_latticeSmoothCutoff_forwardDifference_le U ha i z) z i
  change ‖cutoffForwardGradientLp D χ (comparisonV D 4 μ v 1 0) i z‖ ≤ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, Complex.ofReal_zero,
    norm_one, norm_zero, add_zero, mul_one, ENNReal.coe_ofNat] at hnorm
  convert hnorm using 1 <;> rfl

private theorem integral_average_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ)
    {H : ℝ} (hfH : (∫ ω, f ω ^ 4 ∂μ) ≤ H) (hgH : (∫ ω, g ω ^ 4 ∂μ) ≤ H) :
    MemLp (fun ω => (f ω + g ω) / 2) 4 μ ∧
      (∫ ω, ((f ω + g ω) / 2) ^ 4 ∂μ) ≤ H := by
  have ha : MemLp (fun ω => (f ω + g ω) / 2) 4 μ := by
    simpa only [div_eq_mul_inv, ← Pi.add_apply] using ((hf.add hg).mul_const (2 : ℝ)⁻¹)
  have hpow {f : Ω → ℝ} (hf : MemLp f 4 μ) : Integrable (fun ω => f ω ^ 4) μ := by
    refine (hf.integrable_norm_pow' (p := 4)).congr (ae_of_all _ fun ω => ?_)
    change |f ω| ^ 4 = f ω ^ 4
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, pow_mul]
  refine ⟨ha, ?_⟩
  calc
    _ ≤ ∫ ω, (2 : ℝ)⁻¹ * (f ω ^ 4 + g ω ^ 4) ∂μ := by
      apply integral_mono (hpow ha) (((hpow hf).add (hpow hg)).const_mul _)
      intro ω
      change ((f ω + g ω) / 2) ^ 4 ≤ (2 : ℝ)⁻¹ * (f ω ^ 4 + g ω ^ 4)
      have he : (2 : ℝ)⁻¹ * (f ω ^ 4 + g ω ^ 4) - ((f ω + g ω) / 2) ^ 4 =
          (f ω - g ω) ^ 2 * ((f ω - g ω) ^ 2 + 6 * (f ω + g ω) ^ 2) / 16 := by ring
      have h : 0 ≤ (f ω - g ω) ^ 2 * ((f ω - g ω) ^ 2 + 6 * (f ω + g ω) ^ 2) / 16 := by
        positivity
      exact sub_nonneg.mp (he ▸ h : 0 ≤ (2 : ℝ)⁻¹ * (f ω ^ 4 + g ω ^ 4) - ((f ω + g ω) / 2) ^ 4)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (hpow hf) (hpow hg)]
      linarith only [hfH, hgH]

/-- The square of the full stream applied to the trial gradient is
integrable and bounded by the face and edge fourth moments. -/
theorem memLp_integral_streamOperator_norm_sq_le_of_edge_fourth
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (U : Rect)
    (g : Ω → Face U → ℝ) (F : Ω → EdgeField U) {G H : ℝ}
    (hg : ∀ z : Face U, MemLp (fun ω => g ω z) 4 μ)
    (hf : ∀ e : Edge U, MemLp (fun ω => F ω e) 4 μ)
    (hg₄ : ∀ z : Face U, (∫ ω, g ω z ^ 4 ∂μ) ≤ G)
    (hf₄ : ∀ e : Edge U, (∫ ω, F ω e ^ 4 ∂μ) ≤ H) :
    MemLp (fun ω => streamOperator U (g ω) (F ω)) 2 μ ∧
      (∫ ω, ‖streamOperator U (g ω) (F ω)‖ ^ 2 ∂μ) ≤ 8 * Real.sqrt G * Real.sqrt H := by
  have hA (z : Face U) :
      MemLp (fun ω => faceA U (F ω) z) 4 μ ∧ (∫ ω, faceA U (F ω) z ^ 4 ∂μ) ≤ H :=
    integral_average_pow_four_le (hf _) (hf _) (hf₄ _) (hf₄ _)
  have hB (z : Face U) :
      MemLp (fun ω => faceB U (F ω) z) 4 μ ∧ (∫ ω, faceB U (F ω) z ^ 4 ∂μ) ≤ H :=
    integral_average_pow_four_le (hf _) (hf _) (hf₄ _) (hf₄ _)
  let _ : ENNReal.HolderTriple 4 4 2 :=
    SquareIce.FiniteCell.ShortInterval.holderSame (p := 4) (q := 2) (by norm_num) (by norm_num)
  have hadj {N : ℕ} (a : Ω → Fin N → ℝ)
      (ha : ∀ j, MemLp (fun ω => a ω j) 2 μ) (i : Fin (N + 1)) :
      MemLp (fun ω => adjacentFaceSum (a ω) i) 2 μ := by
    unfold adjacentFaceSum
    split_ifs
    · exact (ha _).add (ha _)
    · simpa only [add_zero] using ha _
    · simpa only [zero_add] using ha _
    · simp only [add_zero]
      exact memLp_const (0 : ℝ)
  have hm : MemLp (fun ω => streamOperator U (g ω) (F ω)) 2 μ := by
    apply memLp_edgeField_two_of_coordinates U
    intro e
    cases e with
    | inl e =>
      refine ((hadj (fun ω j => g ω (e.1, j) * faceB U (F ω) (e.1, j))
        (fun j => (hB (e.1, j)).1.mul' (hg _)) e.2).const_mul
          (-(coordWeight U.n e.2)⁻¹)).ae_eq (ae_of_all _ fun ω => ?_)
      exact ((streamOperator_apply_adjacentFaces U (g ω) (F ω)).1 e).symm
    | inr e =>
      refine ((hadj (fun ω i => g ω (i, e.2) * faceA U (F ω) (i, e.2))
        (fun i => (hA (i, e.2)).1.mul' (hg _)) e.1).const_mul
          ((coordWeight U.m e.1)⁻¹)).ae_eq (ae_of_all _ fun ω => ?_)
      exact ((streamOperator_apply_adjacentFaces U (g ω) (F ω)).2 e).symm
  exact ⟨hm, integral_streamOperator_norm_sq_le_face_fourth U g F hg (fun z => (hA z).1)
    (fun z => (hB z).1) hg₄ (fun z => (hA z).2) (fun z => (hB z).2)
    (hm.aestronglyMeasurable.norm.pow 2)⟩

/-- The fourth-order term of the pure flux trial, with both scalar streams
represented in the fourth-moment space. -/
theorem memLp_integral_streamOperator_cutoffGradient_le
    (D : StationaryModel) (U : Rect) {a : ℕ} (ha : 0 < a) {μ : ℝ} (hμ : 0 < μ)
    (ψ ψfull : phaseH D) (u v : Lp ℂ 4 (law D))
    (hu : (ψ : Ω → ℂ) =ᵐ[law D] (u : Ω → ℂ))
    (hv : (ψfull : Ω → ℂ) =ᵐ[law D] (v : Ω → ℂ)) :
    let f (ω : Ω) := smoothCutoffGradient U a
      (fun z => spatialReal D (comparisonV D 2 μ ψ 1 0) z ω)
    let g := stationaryFaceRestriction D U ψfull
    let K := ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant (4 : ℝ≥0) +
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ / a
    MemLp (fun ω => streamOperator U (g ω) (f ω)) 2 (law D) ∧
      (∫ ω, ‖streamOperator U (g ω) (f ω)‖ ^ 2 ∂law D) ≤ 8 * ‖v‖ ^ 2 * (K * ‖u‖) ^ 2 := by
  intro f g K
  have hg (z : Face U) : (fun ω => g ω z) =ᵐ[law D]
      spatialReal D v (z.1.val, z.2.val) :=
    ae_spatialReal_of_ae_eq hv _
  have h₂ (z : Face U) : MemLp (fun ω => g ω z) 4 (law D) :=
    (memLp_spatialReal D v _).ae_eq (hg z).symm
  have h₄ (z : Face U) : (∫ ω, g ω z ^ 4 ∂law D) ≤ ‖v‖ ^ 4 := by
    have h := integral_congr_ae ((hg z).fun_comp (fun x : ℝ => x ^ 4))
    refine h.le.trans ?_
    let x : Lattice := (z.1.val, z.2.val)
    change (∫ ω, spatialReal D v x ω ^ 4 ∂law D) ≤ _
    rw [SquareIce.Analysis.norm_Lp_pow_eq_integral (by decide : 0 < (4 : ℕ))]
    calc
      _ ≤ ∫ ω, ‖spatial D v x ω‖ ^ 4 ∂law D := by
        have hr := (memLp_spatialReal D v x).integrable_norm_pow' (p := 4)
        have hr' : Integrable (fun ω => spatialReal D v x ω ^ 4) (law D) := by
          refine hr.congr (ae_of_all _ fun ω => ?_)
          change |spatialReal D v x ω| ^ 4 = spatialReal D v x ω ^ 4
          rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, pow_mul]
        apply integral_mono hr' ((memLp_spatial D v x).integrable_norm_pow' (p := 4))
        intro ω
        change spatialReal D v x ω ^ 4 ≤ ‖spatial D v x ω‖ ^ 4
        rw [← show |spatialReal D v x ω| ^ 4 = spatialReal D v x ω ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, pow_mul]]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 4
      _ = _ := MeasurePreserving.integral_comp' (f := augTranslateEquiv x)
        (measurePreserving_augTranslate D x) (fun ω => ‖v ω‖ ^ 4)
  have hf := integral_smoothCutoffGradient_pow_four_le D U ha hμ ψ u hu
  obtain ⟨hm, h⟩ := memLp_integral_streamOperator_norm_sq_le_of_edge_fourth U g f h₂
    (fun e => (hf e).1) h₄ (fun e => (hf e).2)
  refine ⟨hm, h.trans_eq ?_⟩
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul,
    Real.sqrt_sq (sq_nonneg ‖v‖), Real.sqrt_sq (sq_nonneg (K * ‖u‖))]
  
end
end SquareIce.Analysis.RealPlanarRadiusSpectral
