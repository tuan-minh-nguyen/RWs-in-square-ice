import SquareIce.Analysis.SmoothPeriodicResolvent
import SquareIce.Analysis.MassiveMultiplierL2

/-!
# All-`Lp` transfer for the literal massive `b₁A₂` multiplier

Original Lean code for this swarm.  The analytic input is the regular periodic
Mikhlin kernel theorem already verified in `SmoothPeriodicResolvent`; the new
part is the exact Fourier/kernel correspondence for the literal square-ice
symbol and the resulting transfer to the actual checkerboard-phase action.
No singular Calderón--Zygmund or mass-zero statement is claimed.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier

noncomputable section

set_option maxHeartbeats 800000

/-- The literal `b₁A₂` symbol in period-one Fourier coordinates. -/
def periodicB1A2 (μ : ℝ) : ℝ → ℝ → ℂ :=
  fun x y => firstFamilyB1A2 μ (2 * Real.pi * x) (2 * Real.pi * y)

lemma unitExp_add_two_pi (x : ℝ) :
    Transverse.unitExp (x + 2 * Real.pi) = Transverse.unitExp x := by
  unfold Transverse.unitExp
  push_cast
  exact Complex.exp_mul_I_periodic x

lemma contDiff_unitExp : ContDiff ℝ ∞ Transverse.unitExp := by
  unfold Transverse.unitExp
  exact Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

lemma contDiff_periodicB1A2 {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicB1A2 μ)) := by
  have hexp : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      Transverse.unitExp (2 * Real.pi * p.1)) :=
    contDiff_unitExp.comp (by fun_prop)
  have hexpy : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      Transverse.unitExp (2 * Real.pi * p.2)) :=
    contDiff_unitExp.comp (by fun_prop)
  have hcosx : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      Real.cos (2 * Real.pi * p.1)) := Real.contDiff_cos.comp (by fun_prop)
  have hcosy : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      Real.cos (2 * Real.pi * p.2)) := Real.contDiff_cos.comp (by fun_prop)
  have hden : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      massiveDenominator μ (2 * Real.pi * p.1) (2 * Real.pi * p.2)) := by
    unfold massiveDenominator massiveLambda
    exact contDiff_const.add ((contDiff_const.sub (contDiff_const.mul hcosx)).sub
      (contDiff_const.mul hcosy))
  unfold periodicB1A2 firstFamilyB1A2 Transverse.A2 Function.uncurry
  simp only [div_eq_mul_inv]
  apply ContDiff.mul
  · exact (hexp.sub contDiff_const).mul
      (((hexp.sub contDiff_const).neg).mul (hexpy.add contDiff_const))
  · apply ContDiff.inv
    · exact Complex.ofRealCLM.contDiff.comp hden
    · intro p
      exact Complex.ofReal_ne_zero.mpr
        (massiveDenominator_pos (x := 2 * Real.pi * p.1)
          (y := 2 * Real.pi * p.2) hμ).ne'


lemma periodic_x_periodicB1A2 (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => periodicB1A2 μ x y) 1 := by
  intro x
  unfold periodicB1A2 firstFamilyB1A2 Transverse.A2 massiveDenominator massiveLambda
  dsimp only
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
    unitExp_add_two_pi, Real.cos_add_two_pi]

lemma periodic_y_periodicB1A2 (μ : ℝ) (x : ℝ) :
    Function.Periodic (periodicB1A2 μ x) 1 := by
  intro y
  unfold periodicB1A2 firstFamilyB1A2 Transverse.A2 massiveDenominator massiveLambda
  rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring,
    unitExp_add_two_pi, Real.cos_add_two_pi]

open DiscreteMikhlin

/-- Evaluation of the negative multivariate Fourier character in real period-one
coordinates, with the same sign as `periodicPhase`. -/
lemma mFourier_neg_coe_finTwo (k : TwoIndex) (x : Fin 2 → ℝ) :
    UnitAddTorus.mFourier (-k) (fun i => (x i : UnitAddCircle)) =
      periodicPhase (k 0) (x 0) * periodicPhase (k 1) (x 1) := by
  simp only [UnitAddTorus.mFourier, Fin.prod_univ_two, Pi.neg_apply,
    ContinuousMap.coe_mk]
  rw [← periodicPhase_eq_fourier, ← periodicPhase_eq_fourier]

/-- Fubini on the period square, keeping the exact product of restricted
Lebesgue measures and the `Fin 2` regrouping explicit. -/
lemma setIntegral_fundamentalSquare_eq_iterated
    {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) :
    (∫ x : Fin 2 → ℝ in {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}, F (x 0) (x 1)) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F x y := by
  let I : Set ℝ := Set.Ioc 0 1
  let μ : Measure ℝ := volume.restrict I
  have hs : {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin 2 => I) := by
    ext x
    simp [I]
  rw [hs]
  change (∫ x, F (x 0) (x 1)
      ∂((Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).restrict
        (Set.univ.pi (fun _ : Fin 2 => I)))) = _
  rw [Measure.restrict_pi_pi]
  have hp := measurePreserving_finTwoArrow μ
  have hmp := hp.integral_comp' (fun p : ℝ × ℝ => F p.1 p.2)
  have hregroup :
      (∫ x : Fin 2 → ℝ, F (x 0) (x 1) ∂Measure.pi (fun _ => μ)) =
        ∫ p : ℝ × ℝ, F p.1 p.2 ∂μ.prod μ := by
    simpa only [MeasurableEquiv.finTwoArrow_apply] using hmp
  change (∫ x : Fin 2 → ℝ, F (x 0) (x 1) ∂Measure.pi (fun _ => μ)) = _
  rw [hregroup]
  have hInt : Integrable (Function.uncurry F) (μ.prod μ) := by
    dsimp only [μ, I]
    rw [Measure.prod_restrict]
    have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    have hInt' := ContinuousOn.integrableOn_compact (μ := volume) hK hF.continuousOn
    exact hInt'.mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact (MeasureTheory.integral_integral hInt).symm

/-- Iterated period integrals are the corresponding integral on the product
of two fundamental intervals. -/
lemma periodicKernel2_eq_fundamentalSquare_integral
    {m : ℝ → ℝ → ℂ} (hm : Continuous (Function.uncurry m)) (k : TwoIndex) :
    periodicKernel2 m k =
      ∫ x : Fin 2 → ℝ in {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1},
        UnitAddTorus.mFourier (-k) (fun i => (x i : UnitAddCircle)) • m (x 0) (x 1) := by
  let F : ℝ → ℝ → ℂ := fun x y =>
    periodicPhase (k 0) x * (periodicPhase (k 1) y * m x y)
  have hF : Continuous (Function.uncurry F) := by
    apply Continuous.mul
    · exact (continuous_periodicPhase (k 0)).comp continuous_fst
    · apply Continuous.mul
      · exact (continuous_periodicPhase (k 1)).comp continuous_snd
      · exact hm
  rw [periodicKernel2_eq_iterated]
  rw [← setIntegral_fundamentalSquare_eq_iterated hF]
  have hs : MeasurableSet {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
    rw [show {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin 2 => Set.Ioc (0 : ℝ) 1) by ext x; simp]
    rw [measurableSet_pi Set.countable_univ]
    exact Or.inl (fun _ _ => measurableSet_Ioc)
  apply setIntegral_congr_fun hs
  intro x hx
  simp only [F, mFourier_neg_coe_finTwo, smul_eq_mul]
  ring

/-- The two period-integral normalizations of a continuous symbol agree. -/
lemma periodicKernel2_eq_mFourierCoeff_lift
    {m : ℝ → ℝ → ℂ} (hm : Continuous (Function.uncurry m)) (k : TwoIndex) :
    periodicKernel2 m k = UnitAddTorus.mFourierCoeff
      (fun z : TwoTorus => m (representative z 0) (representative z 1)) k := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ k (fun _ => (0 : ℝ))]
  simp only [zero_add]
  rw [periodicKernel2_eq_fundamentalSquare_integral hm]
  have hs : MeasurableSet {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
    rw [show {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin 2 => Set.Ioc (0 : ℝ) 1) by ext x; simp]
    rw [measurableSet_pi Set.countable_univ]
    exact Or.inl (fun _ _ => measurableSet_Ioc)
  apply setIntegral_congr_fun hs
  intro x hx
  have hx0 : x 0 ∈ Set.Ioc (0 : ℝ) (0 + 1) := by simpa using hx 0
  have hx1 : x 1 ∈ Set.Ioc (0 : ℝ) (0 + 1) := by simpa using hx 1
  have hr0 : representative (fun i => (x i : UnitAddCircle)) 0 = x 0 := by
    unfold representative
    rw [AddCircle.equivIoc_coe_eq hx0]
  have hr1 : representative (fun i => (x i : UnitAddCircle)) 1 = x 1 := by
    unfold representative
    rw [AddCircle.equivIoc_coe_eq hx1]
  dsimp only
  rw [hr0, hr1]

/-- The literal massive `b₁A₂` periodic kernel is unconditionally summable. -/
theorem summable_periodicKernel2_periodicB1A2 {μ : ℝ} (hμ : 0 < μ) :
    Summable (DiscreteMikhlin.periodicKernel2 (periodicB1A2 μ)) :=
  DiscreteMikhlin.summable_periodicKernel2_contDiff
    (contDiff_periodicB1A2 hμ) (periodic_x_periodicB1A2 μ)
      (periodic_y_periodicB1A2 μ)

/-- The matrix coefficients of the existing Fourier `L²` operator are exactly
the regular two-dimensional period kernel, including Fourier signs and the
`2π` normalization. -/
theorem massiveB1A2Kernel_eq_periodicKernel2 {μ : ℝ} (hμ : 0 < μ)
    (k : TwoIndex) :
    massiveB1A2Kernel μ k = periodicKernel2 (periodicB1A2 μ) k := by
  symm
  exact periodicKernel2_eq_mFourierCoeff_lift (contDiff_periodicB1A2 hμ).continuous k

/-- **Unconditional `ℓ¹` summability of the actual massive `b₁A₂` matrix
coefficients.** -/
theorem summable_massiveB1A2Kernel {μ : ℝ} (hμ : 0 < μ) :
    Summable (massiveB1A2Kernel μ) := by
  apply (summable_periodicKernel2_periodicB1A2 hμ).congr
  intro k
  exact (massiveB1A2Kernel_eq_periodicKernel2 hμ k).symm

open InfiniteVolume InfiniteVolume.PhaseAugmented

/-- The actual coefficient sequence reindexed on the square lattice `ℤ × ℤ`. -/
def massiveB1A2LatticeKernel (μ : ℝ) : Lattice → ℂ :=
  fun z => massiveB1A2Kernel μ ((finTwoArrowEquiv ℤ).symm z)

theorem summable_massiveB1A2LatticeKernel {μ : ℝ} (hμ : 0 < μ) :
    Summable (massiveB1A2LatticeKernel μ) := by
  change Summable (fun z : ℤ × ℤ =>
    massiveB1A2Kernel μ ((finTwoArrowEquiv ℤ).symm z))
  exact (finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summable_massiveB1A2Kernel hμ)

lemma tsum_norm_massiveB1A2LatticeKernel (μ : ℝ) :
    (∑' z, ‖massiveB1A2LatticeKernel μ z‖) =
      ∑' k, ‖massiveB1A2Kernel μ k‖ := by
  change (∑' z : ℤ × ℤ,
    ‖massiveB1A2Kernel μ ((finTwoArrowEquiv ℤ).symm z)‖) = _
  exact (finTwoArrowEquiv ℤ).symm.tsum_eq (fun k => ‖massiveB1A2Kernel μ k‖)

/-- **All-`Lp` transference for the literal massive `b₁A₂` coefficient
operator.**  The translated observables use Nguyen's checkerboard phase
increment and an arbitrary existing stationary model; no new invariance or
independence assumption is introduced. -/
theorem norm_convolutionOperator_massiveB1A2_le
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D p (massiveB1A2LatticeKernel μ)‖ ≤
      ∑' k, ‖massiveB1A2Kernel μ k‖ := by
  calc
    ‖convolutionOperator D p (massiveB1A2LatticeKernel μ)‖ ≤
        ∑' z, ‖massiveB1A2LatticeKernel μ z‖ :=
      norm_convolutionOperator_le D p (summable_massiveB1A2LatticeKernel hμ)
    _ = ∑' k, ‖massiveB1A2Kernel μ k‖ :=
      tsum_norm_massiveB1A2LatticeKernel μ

/-- The exact convergent convolution series, with no kernel reversal silently
introduced: the coefficient at lattice displacement `z` multiplies the
observable translated by the same `z`. -/
theorem massiveB1A2_convolutionOperator_apply
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ p (law D)) :
    convolutionOperator D p (massiveB1A2LatticeKernel μ) v =
      ∑' z, massiveB1A2LatticeKernel μ z • translateLp D p z v :=
  convolutionOperator_apply D p (summable_massiveB1A2LatticeKernel hμ) v

/-- The corresponding estimate for every individual stationary observable. -/
theorem norm_convolutionOperator_massiveB1A2_apply_le
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ p (law D)) :
    ‖convolutionOperator D p (massiveB1A2LatticeKernel μ) v‖ ≤
      (∑' k, ‖massiveB1A2Kernel μ k‖) * ‖v‖ :=
  by
  rw [← tsum_norm_massiveB1A2LatticeKernel]
  exact norm_convolutionOperator_apply_le D p
    (summable_massiveB1A2LatticeKernel hμ) v

#print axioms contDiff_periodicB1A2
#print axioms summable_periodicKernel2_periodicB1A2
#print axioms periodicKernel2_eq_mFourierCoeff_lift
#print axioms massiveB1A2Kernel_eq_periodicKernel2
#print axioms summable_massiveB1A2Kernel
#print axioms massiveB1A2_convolutionOperator_apply
#print axioms norm_convolutionOperator_massiveB1A2_le
#print axioms norm_convolutionOperator_massiveB1A2_apply_le

end

end SquareIce.MassiveMultiplier
