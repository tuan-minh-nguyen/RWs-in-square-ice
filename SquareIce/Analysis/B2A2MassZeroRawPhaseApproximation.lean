import SquareIce.Analysis.B2A2MassZeroNonperiodicCovariance
import Mathlib.MeasureTheory.Function.UniformIntegrable

set_option warningAsError true

/-!
# Mass-zero approximation of the raw and finite-period phase B2A2 multipliers

The literal positive-mass B2A2 symbols converge pointwise to the literal
mass-zero symbol at every frequency.  At a zero of the mass-zero
resolvent denominator this uses the vanishing numerator, not a fictitious
continuous extension through approaching frequencies.  Uniform one-bounds
therefore give strong `L²` convergence of the actual raw Fourier multipliers
and, by the Fourier isometry, of the raw lattice operators.

The same finite coefficient computation gives operator-norm convergence of
the finite-period phase multipliers.  This is a comparison of the existing
raw and periodic-phase objects.  It does not construct a nonperiodic phase
operator, interchange a nonsummable kernel series, or claim convergence of
raw convolution cutoffs.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

noncomputable local instance b2A2ApproxMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance b2A2ApproxHaar : Measure.IsAddHaarMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance b2A2ApproxProbability : IsProbabilityMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation

noncomputable section

open SquareIce InfiniteVolume MassiveMultiplier Transverse DiscreteMikhlin
open SquareIce.TorusLimit SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.MassiveMultiplier.MassZeroPeriodicPhaseAction

set_option maxHeartbeats 800000

/-- The numerator vanishes identically at a zero of the literal mass-zero
resolvent denominator.  In particular there is no exceptional zero mode in
the subsequent one-sided mass limit. -/
theorem firstFamilyB2A2_eq_zero_of_massiveLambda_eq_zero
    (μ x y : ℝ) (hxy : massiveLambda x y = 0) :
    firstFamilyB2A2 μ x y = 0 := by
  have hsum : Complex.normSq (unitExp x - 1) + Complex.normSq (unitExp y - 1) = 0 := by
    simpa only [massiveLambda_eq_complexGradientSymbol, complexGradientSymbol] using hxy
  have hx0 : Complex.normSq (unitExp x - 1) = 0 := by
    nlinarith [Complex.normSq_nonneg (unitExp x - 1),
      Complex.normSq_nonneg (unitExp y - 1)]
  have hy0 : Complex.normSq (unitExp y - 1) = 0 := by
    nlinarith [Complex.normSq_nonneg (unitExp x - 1),
      Complex.normSq_nonneg (unitExp y - 1)]
  have hx : unitExp x = 1 := sub_eq_zero.mp (Complex.normSq_eq_zero.mp hx0)
  have hy : unitExp y = 1 := sub_eq_zero.mp (Complex.normSq_eq_zero.mp hy0)
  simp [firstFamilyB2A2, Transverse.A2, hx, hy]

/-- Pointwise convergence in the mass parameter at fixed real frequencies.
Away from a zero denominator this is division by a nonvanishing limit; at a
zero denominator both sides are identically zero in the mass parameter. -/
theorem tendsto_firstFamilyB2A2_zero_mass (x y : ℝ) :
    Tendsto (fun μ : ℝ => firstFamilyB2A2 μ x y) (𝓝 0)
      (𝓝 (firstFamilyB2A2 0 x y)) := by
  by_cases hxy : massiveLambda x y = 0
  · have heq : (fun μ : ℝ => firstFamilyB2A2 μ x y) = fun _ => 0 := by
      funext μ
      exact firstFamilyB2A2_eq_zero_of_massiveLambda_eq_zero μ x y hxy
    rw [heq, firstFamilyB2A2_eq_zero_of_massiveLambda_eq_zero 0 x y hxy]
    exact tendsto_const_nhds
  · have hden : massiveDenominator 0 x y ≠ 0 := by
      simpa [massiveDenominator] using hxy
    have hdenC : ((massiveDenominator 0 x y : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hden
    have hreal : Tendsto (fun μ : ℝ => massiveDenominator μ x y) (𝓝 0)
        (𝓝 (massiveDenominator 0 x y)) := by
      unfold massiveDenominator
      simpa using (tendsto_id.add_const (massiveLambda x y) :
        Tendsto (fun μ : ℝ => μ + massiveLambda x y) (𝓝 0)
          (𝓝 (0 + massiveLambda x y)))
    have hcomplex : Tendsto (fun μ : ℝ => (massiveDenominator μ x y : ℂ)) (𝓝 0)
        (𝓝 ((massiveDenominator 0 x y : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    exact tendsto_const_nhds.div hcomplex hdenC

/-- Every fixed torus frequency has the literal mass-zero symbol as its
one-sided (indeed, two-sided) mass limit. -/
theorem tendsto_b2A2SymbolTorus_zero_mass (z : TwoTorus) :
    Tendsto (fun μ : ℝ => b2A2SymbolTorus μ z) (𝓝 0)
      (𝓝 (b2A2SymbolTorus 0 z)) := by
  exact tendsto_firstFamilyB2A2_zero_mass
    (2 * Real.pi * representative z 0) (2 * Real.pi * representative z 1)

/-- Sequence form of the pointwise symbol approximation. -/
theorem tendsto_b2A2SymbolTorus_zero_mass_seq
    (μ : ℕ → ℝ) (hμ : Tendsto μ atTop (𝓝 0)) (z : TwoTorus) :
    Tendsto (fun n => b2A2SymbolTorus (μ n) z) atTop
      (𝓝 (b2A2SymbolTorus 0 z)) :=
  (tendsto_b2A2SymbolTorus_zero_mass z).comp hμ

private lemma unifIntegrable_of_memLp_dominates
    {ι : Type*} {f : ι → TwoTorus → ℂ} {F : TwoTorus → ℝ}
    (hF : MemLp F 2 (volume : Measure TwoTorus))
    (hfF : ∀ i, ∀ᵐ z ∂(volume : Measure TwoTorus), ‖f i z‖ ≤ F z) :
    UnifIntegrable f 2 (volume : Measure TwoTorus) := by
  intro ε hε
  obtain ⟨δ, hδ, hFδ⟩ := hF.eLpNorm_indicator_le
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hε
  refine ⟨δ, hδ, fun i s hs hμs => (eLpNorm_mono_ae_real ?_).trans (hFδ s hs hμs)⟩
  filter_upwards [hfF i] with z hz
  by_cases hzs : z ∈ s
  · simpa only [Set.indicator_of_mem hzs] using hz
  · simp [Set.indicator_of_notMem hzs]

/-- Strong convergence on the torus `L²` space.  The common dominating
function is `z ↦ ‖f z‖`, so no kernel summability or operator-norm convergence
is used. -/
theorem tendsto_b2A2TorusMultiplication_zero_mass
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (f : TwoL2) :
    Tendsto (fun n => b2A2TorusMultiplication (μ n) (hμpos n) f) atTop
      (𝓝 (massZeroB2A2TorusMultiplication f)) := by
  let F : ℕ → TwoTorus → ℂ := fun n z => b2A2SymbolTorus (μ n) z * f z
  let G : TwoTorus → ℂ := fun z => b2A2SymbolTorus 0 z * f z
  have hFm : ∀ n, AEStronglyMeasurable (F n) (volume : Measure TwoTorus) := by
    intro n
    exact (measurable_b2A2SymbolTorus (μ n) (hμpos n)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  have hbound : ∀ n, ∀ z, ‖F n z‖ ≤ ‖f z‖ := by
    intro n z
    calc
      ‖F n z‖ = ‖b2A2SymbolTorus (μ n) z‖ * ‖f z‖ := norm_mul _ _
      _ ≤ 1 * ‖f z‖ := mul_le_mul_of_nonneg_right
        (norm_b2A2SymbolTorus_le_one (hμpos n) z) (norm_nonneg _)
      _ = ‖f z‖ := one_mul _
  have hGbound : ∀ z, ‖G z‖ ≤ ‖f z‖ := by
    intro z
    calc
      ‖G z‖ = ‖b2A2SymbolTorus 0 z‖ * ‖f z‖ := norm_mul _ _
      _ ≤ 1 * ‖f z‖ := mul_le_mul_of_nonneg_right
        (norm_b2A2SymbolTorus_zero_le_one z) (norm_nonneg _)
      _ = ‖f z‖ := one_mul _
  have hdom : MemLp (fun z => ‖f z‖) 2 (volume : Measure TwoTorus) :=
    (Lp.memLp f).norm
  have hGm : AEStronglyMeasurable G (volume : Measure TwoTorus) :=
    measurable_b2A2SymbolTorus_zero.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  have hG : MemLp G 2 (volume : Measure TwoTorus) :=
    hdom.mono' hGm (Eventually.of_forall hGbound)
  have hui : UnifIntegrable F 2 (volume : Measure TwoTorus) :=
    unifIntegrable_of_memLp_dominates hdom (fun n => Eventually.of_forall (hbound n))
  have hlim : ∀ᵐ z ∂(volume : Measure TwoTorus),
      Tendsto (fun n => F n z) atTop (𝓝 (G z)) := by
    exact Eventually.of_forall (fun z =>
      (tendsto_b2A2SymbolTorus_zero_mass_seq μ hμ z).mul tendsto_const_nhds)
  have hnorm : Tendsto (fun n => eLpNorm (F n - G) 2 (volume : Measure TwoTorus))
      atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num) hFm hG hui hlim
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  apply hnorm.congr'
  filter_upwards with n
  apply eLpNorm_congr_ae
  filter_upwards [coeFn_b2A2TorusMultiplication (hμpos n) f,
    coeFn_massZeroB2A2TorusMultiplication f] with z hn hz
  simp only [Pi.sub_apply, F, G, hn, hz]

local notation "ℱ" => (HilbertBasis.repr unitTwoFourierBasis)

/-- Strong raw-lattice approximation of the literal mass-zero B2A2 operator
by the actual positive-mass operators. -/
theorem tendsto_b2A2MultiplierOperator_zero_mass
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (v : lp (fun _ : TwoIndex => ℂ) 2) :
    Tendsto (fun n => b2A2MultiplierOperator (μ n) (hμpos n) v) atTop
      (𝓝 (massZeroB2A2MultiplierOperator v)) := by
  have htorus := tendsto_b2A2TorusMultiplication_zero_mass μ hμpos hμ ((ℱ).symm v)
  have hmapped := (ℱ).toContinuousLinearEquiv.continuous.continuousAt.tendsto.comp htorus
  change Tendsto (fun n => (ℱ) (b2A2TorusMultiplication (μ n) (hμpos n)
      ((ℱ).symm v))) atTop
    (𝓝 ((ℱ) (massZeroB2A2TorusMultiplication ((ℱ).symm v)))) at hmapped
  simpa only [b2A2MultiplierOperator_apply, massZeroB2A2MultiplierOperator_apply] using hmapped

/-- Coefficientwise convergence of finitely many symbols gives convergence in
continuous-operator norm for the exact finite-period phase functional
calculus. -/
theorem tendsto_phaseMultiplier
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (a : ℕ → Freq n → ℂ) (a₀ : Freq n → ℂ)
    (ha : ∀ q, Tendsto (fun k => a k q) atTop (𝓝 (a₀ q))) :
    Tendsto (fun k => phaseMultiplier D (a k)) atTop
      (𝓝 (phaseMultiplier D a₀)) := by
  unfold phaseMultiplier
  apply tendsto_finsetSum
  intro q _hq
  exact (ha q).smul_const (modeOperator D q)

/-- The literal positive-mass B2A2 symbol on one finite periodic resolution. -/
noncomputable def massivePhaseMultiplier (D : StationaryModel) {n : ℕ} [NeZero n]
    (μ : ℝ) : H D →L[ℂ] H D :=
  phaseMultiplier (n := n) D (fun q => b2A2SymbolTorus μ (frequencyTorus q))

/-- At mass zero the finite-period massive multiplier is literally the
previously constructed mass-zero phase multiplier. -/
theorem massivePhaseMultiplier_zero (D : StationaryModel) {n : ℕ} [NeZero n] :
    massivePhaseMultiplier (n := n) D 0 = massZeroPhaseMultiplier (n := n) D := by
  unfold massivePhaseMultiplier massZeroPhaseMultiplier
  rfl

/-- Operator-norm mass approximation on every fixed finite periodic
resolution.  No nonperiodic phase limit is inferred from this statement. -/
theorem tendsto_massivePhaseMultiplier_zero_mass
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (μ : ℕ → ℝ) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun k => massivePhaseMultiplier (n := n) D (μ k)) atTop
      (𝓝 (massZeroPhaseMultiplier (n := n) D)) := by
  change Tendsto (fun k => phaseMultiplier (n := n) D
      (fun q => b2A2SymbolTorus (μ k) (frequencyTorus (n := n) q))) atTop
    (𝓝 (phaseMultiplier (n := n) D
      (fun q => b2A2SymbolTorus 0 (frequencyTorus (n := n) q))))
  apply tendsto_phaseMultiplier
  intro q
  exact tendsto_b2A2SymbolTorus_zero_mass_seq μ hμ (frequencyTorus (n := n) q)

end

end SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation
