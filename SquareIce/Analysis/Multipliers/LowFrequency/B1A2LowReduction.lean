import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowKernel

/-!
# Conditional mass-uniform weak-(1,1) reduction for literal `b₁A₂`

The six analytic inputs are deliberately separate:
* weak-(1,1) for each of the three explicit local Riesz-model kernels;
* strong-(1,1) for the tight high-frequency kernel and for each second-order
  error kernel.

The finite-mass smoothness/summability facts below are not mass-uniform. The
final estimate has the displayed constant depending only on the six inputs.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier

noncomputable section

open Transverse
open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Smoothness and separate one-periodicity of a two-variable symbol. -/
structure SmoothPeriodicLow (m : ℝ → ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry m)
  periodic_x : ∀ y, Function.Periodic (fun x => m x y) 1
  periodic_y : ∀ x, Function.Periodic (m x) 1

lemma periodicLow_mul {f g : ℝ → ℂ} (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) : Function.Periodic (fun x => f x * g x) 1 := by
  intro x
  dsimp only
  rw [hf x, hg x]

lemma periodicLow_add {f g : ℝ → ℂ} (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) : Function.Periodic (fun x => f x + g x) 1 := by
  intro x
  dsimp only
  rw [hf x, hg x]

lemma periodicLow_sub {f g : ℝ → ℂ} (hf : Function.Periodic f 1)
    (hg : Function.Periodic g 1) : Function.Periodic (fun x => f x - g x) 1 := by
  intro x
  dsimp only
  rw [hf x, hg x]

lemma continuousUncurry_add_low {m g : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (hg : Continuous (Function.uncurry g)) :
    Continuous (Function.uncurry (fun x y => m x y + g x y)) := by
  rw [continuous_iff_continuousAt] at hm hg ⊢
  intro p
  exact (hm p).add (hg p)

lemma periodicLow_const (c : ℂ) : Function.Periodic (fun _ : ℝ => c) 1 := by
  intro x
  rfl

lemma summable_periodicKernel2_of_smoothPeriodicLow {m : ℝ → ℝ → ℂ}
    (h : SmoothPeriodicLow m) : Summable (periodicKernel2 m) :=
  DiscreteMikhlin.summable_periodicKernel2_contDiff h.smooth h.periodic_x h.periodic_y

lemma periodic_x_b1A2LowHighCutoff (y : ℝ) :
    Function.Periodic (fun x => (b1A2LowHighCutoffReal x y : ℂ)) 1 := by
  intro x
  exact congrArg (fun r : ℝ => (r : ℂ)) (periodic_x_b1A2LowHighCutoffReal y x)

lemma periodic_y_b1A2LowHighCutoff (x : ℝ) :
    Function.Periodic (fun y => (b1A2LowHighCutoffReal x y : ℂ)) 1 := by
  intro y
  exact congrArg (fun r : ℝ => (r : ℂ)) (periodic_y_b1A2LowHighCutoffReal x y)

lemma periodic_x_b1A2TightHighSymbol (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => b1A2TightHighSymbol μ x y) 1 := by
  simpa only [Function.Periodic, b1A2TightHighSymbol] using periodicLow_mul
    (periodic_x_b1A2LowHighCutoff y) (periodic_x_periodicB1A2 μ y)

lemma periodic_y_b1A2TightHighSymbol (μ : ℝ) (x : ℝ) :
    Function.Periodic (b1A2TightHighSymbol μ x) 1 := by
  simpa only [Function.Periodic, b1A2TightHighSymbol] using periodicLow_mul
    (periodic_y_b1A2LowHighCutoff x) (periodic_y_periodicB1A2 μ x)

lemma smoothPeriodicLow_b1A2TightHighSymbol {μ : ℝ} (hμ : 0 < μ) :
    SmoothPeriodicLow (b1A2TightHighSymbol μ) :=
  ⟨contDiff_b1A2TightHighSymbol hμ, periodic_x_b1A2TightHighSymbol μ,
    periodic_y_b1A2TightHighSymbol μ⟩

lemma periodic_x_b1A2LowSymbol (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => b1A2LowSymbol μ x y) 1 := by
  simpa only [Function.Periodic, b1A2LowSymbol] using periodicLow_mul
    (periodic_x_b1A2LowCutoff y) (periodic_x_periodicB1A2 μ y)

lemma periodic_y_b1A2LowSymbol (μ : ℝ) (x : ℝ) :
    Function.Periodic (b1A2LowSymbol μ x) 1 := by
  simpa only [Function.Periodic, b1A2LowSymbol] using periodicLow_mul
    (periodic_y_b1A2LowCutoff x) (periodic_y_periodicB1A2 μ x)

lemma smoothPeriodicLow_b1A2LowSymbol {μ : ℝ} (hμ : 0 < μ) :
    SmoothPeriodicLow (b1A2LowSymbol μ) :=
  ⟨contDiff_b1A2LowSymbol hμ, periodic_x_b1A2LowSymbol μ, periodic_y_b1A2LowSymbol μ⟩

lemma periodic_sine_ofReal : Function.Periodic (fun x => (b1A2LocalSine x : ℂ)) 1 := by
  simpa only [Function.comp_def] using periodic_b1A2LocalSine.comp (fun r : ℝ => (r : ℂ))

lemma periodic_x_b1A2DiscreteRieszReal (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => b1A2DiscreteRieszReal μ x y) 1 := by
  intro x
  try dsimp only
  unfold b1A2DiscreteRieszReal massiveDenominator massiveLambda
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

lemma periodic_y_b1A2DiscreteRieszReal (μ : ℝ) (x : ℝ) :
    Function.Periodic (b1A2DiscreteRieszReal μ x) 1 := by
  intro y
  try dsimp only
  unfold b1A2DiscreteRieszReal massiveDenominator massiveLambda
  rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

lemma periodic_x_b1A2DiscreteRieszReal_ofReal (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => (b1A2DiscreteRieszReal μ x y : ℂ)) 1 := by
  intro x
  exact congrArg (fun r : ℝ => (r : ℂ)) (periodic_x_b1A2DiscreteRieszReal μ y x)

lemma periodic_y_b1A2DiscreteRieszReal_ofReal (μ : ℝ) (x : ℝ) :
    Function.Periodic (fun y => (b1A2DiscreteRieszReal μ x y : ℂ)) 1 := by
  intro y
  exact congrArg (fun r : ℝ => (r : ℂ)) (periodic_y_b1A2DiscreteRieszReal μ x y)

lemma smoothPeriodicLow_b1A2LowModelZero {μ : ℝ} (hμ : 0 < μ) :
    SmoothPeriodicLow (b1A2LowModelZero μ) := by
  refine ⟨contDiff_b1A2LowCutoff.mul (contDiff_const.mul (contDiff_b1A2LocalRiesz hμ)),
    ?_, ?_⟩
  · intro y
    simpa only [Function.Periodic, b1A2LowModelZero] using periodicLow_mul (periodic_x_b1A2LowCutoff y)
      (periodicLow_mul (periodicLow_const 2) (periodic_x_b1A2LocalRiesz μ y))
  · intro x
    simpa only [Function.Periodic, b1A2LowModelZero] using periodicLow_mul (periodic_y_b1A2LowCutoff x)
      (periodicLow_mul (periodicLow_const 2) (periodic_y_b1A2LocalRiesz μ x))

lemma smoothPeriodicLow_b1A2LowModelX {μ : ℝ} (hμ : 0 < μ) :
    SmoothPeriodicLow (b1A2LowModelX μ) := by
  have hs : ContDiff ℝ ∞ (Function.uncurry
      (fun x y => (2 * Complex.I * (b1A2LocalSine x : ℂ)) * b1A2LocalRiesz μ x y)) := by
    exact (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_b1A2LocalSine.comp contDiff_fst))).mul
        (contDiff_b1A2LocalRiesz hμ)
  refine ⟨contDiff_b1A2LowCutoff.mul hs, ?_, ?_⟩
  · intro y
    simpa only [Function.Periodic, b1A2LowModelX] using periodicLow_mul (periodic_x_b1A2LowCutoff y)
      (periodicLow_mul (periodicLow_mul (periodicLow_const (2 * Complex.I)) periodic_sine_ofReal)
        (periodic_x_b1A2LocalRiesz μ y))
  · intro x
    simpa only [Function.Periodic, b1A2LowModelX] using periodicLow_mul (periodic_y_b1A2LowCutoff x)
      (periodicLow_mul (periodicLow_const (2 * Complex.I * (b1A2LocalSine x : ℂ)))
        (periodic_y_b1A2LocalRiesz μ x))

lemma smoothPeriodicLow_b1A2LowModelY {μ : ℝ} (hμ : 0 < μ) :
    SmoothPeriodicLow (b1A2LowModelY μ) := by
  have hs : ContDiff ℝ ∞ (Function.uncurry
      (fun x y => (Complex.I * (b1A2LocalSine y : ℂ)) * b1A2LocalRiesz μ x y)) := by
    exact (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_b1A2LocalSine.comp contDiff_snd))).mul
        (contDiff_b1A2LocalRiesz hμ)
  refine ⟨contDiff_b1A2LowCutoff.mul hs, ?_, ?_⟩
  · intro y
    have hy : Function.Periodic (fun x => (Complex.I * (b1A2LocalSine y : ℂ)) *
        b1A2LocalRiesz μ x y) 1 := by
      exact periodicLow_mul (periodicLow_const (Complex.I * (b1A2LocalSine y : ℂ)))
        (periodic_x_b1A2LocalRiesz μ y)
    simpa only [Function.Periodic, b1A2LowModelY] using periodicLow_mul (periodic_x_b1A2LowCutoff y) hy
  · intro x
    simpa only [Function.Periodic, b1A2LowModelY] using periodicLow_mul (periodic_y_b1A2LowCutoff x)
      (periodicLow_mul (periodicLow_mul (periodicLow_const Complex.I) periodic_sine_ofReal)
        (periodic_y_b1A2LocalRiesz μ x))

lemma smoothPeriodicLow_b1A2LowPhaseRemainder {μ : ℝ} (hμ : 0 < μ) :
    SmoothPeriodicLow (b1A2LowPhaseRemainder μ) := by
  have hs : ContDiff ℝ ∞ (Function.uncurry
      (fun x y => b1A2LowCutoff x y * (b1A2LowPhase x y - b1A2LowPhaseTaylor x y))) :=
    contDiff_b1A2LowCutoff.mul (contDiff_b1A2LowPhase.sub contDiff_b1A2LowPhaseTaylor)
  refine ⟨hs.mul (contDiff_b1A2LocalRiesz hμ), ?_, ?_⟩
  · intro y
    have hp : Function.Periodic (fun x => b1A2LowCutoff x y *
        (b1A2LowPhase x y - b1A2LowPhaseTaylor x y)) 1 := by
      exact periodicLow_mul (periodic_x_b1A2LowCutoff y)
        (periodicLow_sub (periodic_x_b1A2LowPhase y) (periodic_x_b1A2LowPhaseTaylor y))
    simpa only [Function.Periodic, b1A2LowPhaseRemainder] using periodicLow_mul hp (periodic_x_b1A2LocalRiesz μ y)
  · intro x
    have hp : Function.Periodic (fun y => b1A2LowCutoff x y *
        (b1A2LowPhase x y - b1A2LowPhaseTaylor x y)) 1 := by
      exact periodicLow_mul (periodic_y_b1A2LowCutoff x)
        (periodicLow_sub (periodic_y_b1A2LowPhase x) (periodic_y_b1A2LowPhaseTaylor x))
    simpa only [Function.Periodic, b1A2LowPhaseRemainder] using periodicLow_mul hp (periodic_y_b1A2LocalRiesz μ x)

lemma smoothPeriodicLow_b1A2LowDenominatorRemainder {μ : ℝ} (hμ : 0 < μ) :
    SmoothPeriodicLow (b1A2LowDenominatorRemainder μ) := by
  have hr : ContDiff ℝ ∞ (Function.uncurry
      (fun x y => ((b1A2DiscreteRieszReal μ x y - b1A2LocalRieszReal μ x y : ℝ) : ℂ))) :=
    Complex.ofRealCLM.contDiff.comp
      ((contDiff_b1A2DiscreteRieszReal hμ).sub (contDiff_b1A2LocalRieszReal hμ))
  refine ⟨(contDiff_b1A2LowCutoff.mul contDiff_b1A2LowPhase).mul hr, ?_, ?_⟩
  · intro y
    have hp : Function.Periodic (fun x => b1A2LowCutoff x y * b1A2LowPhase x y) 1 := by
      exact periodicLow_mul (periodic_x_b1A2LowCutoff y) (periodic_x_b1A2LowPhase y)
    have hd : Function.Periodic (fun x =>
        ((b1A2DiscreteRieszReal μ x y - b1A2LocalRieszReal μ x y : ℝ) : ℂ)) 1 := by
      simpa only [b1A2LocalRiesz, Complex.ofReal_sub] using
        periodicLow_sub (periodic_x_b1A2DiscreteRieszReal_ofReal μ y)
          (periodic_x_b1A2LocalRiesz μ y)
    simpa only [Function.Periodic, b1A2LowDenominatorRemainder, Complex.ofReal_sub] using periodicLow_mul hp hd
  · intro x
    have hp : Function.Periodic (fun y => b1A2LowCutoff x y * b1A2LowPhase x y) 1 := by
      exact periodicLow_mul (periodic_y_b1A2LowCutoff x) (periodic_y_b1A2LowPhase x)
    have hd : Function.Periodic (fun y =>
        ((b1A2DiscreteRieszReal μ x y - b1A2LocalRieszReal μ x y : ℝ) : ℂ)) 1 := by
      simpa only [b1A2LocalRiesz, Complex.ofReal_sub] using
        periodicLow_sub (periodic_y_b1A2DiscreteRieszReal_ofReal μ x)
          (periodic_y_b1A2LocalRiesz μ x)
    simpa only [Function.Periodic, b1A2LowDenominatorRemainder, Complex.ofReal_sub] using periodicLow_mul hp hd

/-- All six pieces have unconditionally summable kernels for each fixed positive mass. -/
theorem summable_b1A2LowPieces {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (b1A2TightHighSymbol μ)) ∧
    Summable (periodicKernel2 (b1A2LowModelZero μ)) ∧
    Summable (periodicKernel2 (b1A2LowModelX μ)) ∧
    Summable (periodicKernel2 (b1A2LowModelY μ)) ∧
    Summable (periodicKernel2 (b1A2LowPhaseRemainder μ)) ∧
    Summable (periodicKernel2 (b1A2LowDenominatorRemainder μ)) :=
  ⟨summable_periodicKernel2_of_smoothPeriodicLow (smoothPeriodicLow_b1A2TightHighSymbol hμ),
   summable_periodicKernel2_of_smoothPeriodicLow (smoothPeriodicLow_b1A2LowModelZero hμ),
   summable_periodicKernel2_of_smoothPeriodicLow (smoothPeriodicLow_b1A2LowModelX hμ),
   summable_periodicKernel2_of_smoothPeriodicLow (smoothPeriodicLow_b1A2LowModelY hμ),
   summable_periodicKernel2_of_smoothPeriodicLow (smoothPeriodicLow_b1A2LowPhaseRemainder hμ),
   summable_periodicKernel2_of_smoothPeriodicLow (smoothPeriodicLow_b1A2LowDenominatorRemainder hμ)⟩

/-- Pointwise Fourier-kernel form of the low symbol split. -/
theorem periodicKernel2_low_eq_six {μ : ℝ} (hμ : 0 < μ) (n : TwoIndex) :
    periodicKernel2 (b1A2LowSymbol μ) n =
      periodicKernel2 (b1A2LowModelZero μ) n + periodicKernel2 (b1A2LowModelX μ) n +
        periodicKernel2 (b1A2LowModelY μ) n + periodicKernel2 (b1A2LowPhaseRemainder μ) n +
          periodicKernel2 (b1A2LowDenominatorRemainder μ) n := by
  let h0 := smoothPeriodicLow_b1A2LowModelZero hμ
  let hx := smoothPeriodicLow_b1A2LowModelX hμ
  let hy := smoothPeriodicLow_b1A2LowModelY hμ
  let hp := smoothPeriodicLow_b1A2LowPhaseRemainder hμ
  let hd := smoothPeriodicLow_b1A2LowDenominatorRemainder hμ
  rw [show b1A2LowSymbol μ = fun x y =>
      b1A2LowModelZero μ x y + b1A2LowModelX μ x y + b1A2LowModelY μ x y +
        b1A2LowPhaseRemainder μ x y + b1A2LowDenominatorRemainder μ x y from
    funext fun x => funext fun y => b1A2LowSymbol_eq_model_add_remainders hμ x y]
  rw [periodicKernel2_add_low
    (continuousUncurry_add_low
      (continuousUncurry_add_low (continuousUncurry_add_low h0.smooth.continuous
        hx.smooth.continuous) hy.smooth.continuous) hp.smooth.continuous) hd.smooth.continuous]
  rw [periodicKernel2_add_low
    (continuousUncurry_add_low (continuousUncurry_add_low h0.smooth.continuous
      hx.smooth.continuous) hy.smooth.continuous) hp.smooth.continuous]
  rw [periodicKernel2_add_low (continuousUncurry_add_low h0.smooth.continuous
    hx.smooth.continuous) hy.smooth.continuous]
  rw [periodicKernel2_add_low h0.smooth.continuous hx.smooth.continuous]

/-- The exact six-term expansion of the actual massive `b₁A₂` matrix coefficient. -/
theorem massiveB1A2Kernel_eq_six {μ : ℝ} (hμ : 0 < μ) (n : TwoIndex) :
    massiveB1A2Kernel μ n =
      periodicKernel2 (b1A2TightHighSymbol μ) n +
        (periodicKernel2 (b1A2LowModelZero μ) n + periodicKernel2 (b1A2LowModelX μ) n +
          periodicKernel2 (b1A2LowModelY μ) n + periodicKernel2 (b1A2LowPhaseRemainder μ) n +
            periodicKernel2 (b1A2LowDenominatorRemainder μ) n) := by
  rw [massiveB1A2Kernel_eq_periodicKernel2 hμ]
  have hH := smoothPeriodicLow_b1A2TightHighSymbol hμ
  have hL := smoothPeriodicLow_b1A2LowSymbol hμ
  rw [show periodicB1A2 μ = fun x y => b1A2TightHighSymbol μ x y + b1A2LowSymbol μ x y from
    funext fun x => funext fun y => (b1A2TightHigh_add_low μ x y).symm]
  rw [periodicKernel2_add_low hH.smooth.continuous hL.smooth.continuous, periodicKernel2_low_eq_six hμ]

/-- Explicit constant produced by five threshold splittings. -/
def b1A2LowEndpointConstant (cH c0 cX cY cP cD : ℝ≥0∞) : ℝ≥0∞ :=
  2 * (cH + 2 * (c0 + 2 * (cX + 2 * (cY + 2 * (cP + cD)))))

/-- **Conditional mass-uniform weak-(1,1) reduction.** The only remaining
inputs are the three model weak-(1,1) inequalities and the three strong-(1,1)
high/error inequalities shown in the statement. -/
theorem hasWeakType_one_one_massiveB1A2_of_low_inputs
    {μ : ℝ} (hμ : 0 < μ) {cH c0 cX cY cP cD : ℝ≥0∞}
    (hH : HasStrongType (kernelConvolution (periodicKernel2 (b1A2TightHighSymbol μ)))
      1 1 Measure.count Measure.count cH)
    (h0 : HasWeakType (kernelConvolution (periodicKernel2 (b1A2LowModelZero μ)))
      1 1 Measure.count Measure.count c0)
    (hX : HasWeakType (kernelConvolution (periodicKernel2 (b1A2LowModelX μ)))
      1 1 Measure.count Measure.count cX)
    (hY : HasWeakType (kernelConvolution (periodicKernel2 (b1A2LowModelY μ)))
      1 1 Measure.count Measure.count cY)
    (hP : HasStrongType (kernelConvolution (periodicKernel2 (b1A2LowPhaseRemainder μ)))
      1 1 Measure.count Measure.count cP)
    (hD : HasStrongType (kernelConvolution (periodicKernel2 (b1A2LowDenominatorRemainder μ)))
      1 1 Measure.count Measure.count cD) :
    HasWeakType (kernelConvolution (massiveB1A2Kernel μ)) 1 1 Measure.count Measure.count
      (b1A2LowEndpointConstant cH c0 cX cY cP cD) := by
  obtain ⟨sH, s0, sX, sY, sP, sD⟩ := summable_b1A2LowPieces hμ
  let KH := periodicKernel2 (b1A2TightHighSymbol μ)
  let K0 := periodicKernel2 (b1A2LowModelZero μ)
  let KX := periodicKernel2 (b1A2LowModelX μ)
  let KY := periodicKernel2 (b1A2LowModelY μ)
  let KP := periodicKernel2 (b1A2LowPhaseRemainder μ)
  let KD := periodicKernel2 (b1A2LowDenominatorRemainder μ)
  let KPD := fun n => KP n + KD n
  let KYPD := fun n => KY n + KPD n
  let KXYPD := fun n => KX n + KYPD n
  let K0XYPD := fun n => K0 n + KXYPD n
  let KAll := fun n => KH n + K0XYPD n
  have hPw := hP.hasWeakType (by norm_num)
  have hDw := hD.hasWeakType (by norm_num)
  have hPD0 := hasWeakType_one_one_add_low hPw hDw
  have hPD : HasWeakType (kernelConvolution KPD) 1 1 Measure.count Measure.count
      (2 * (cP + cD)) := by
    intro f hf
    have h := hPD0 f hf
    have heq : kernelConvolution KPD f = fun n =>
        kernelConvolution KP f n + kernelConvolution KD f n := by
      funext n
      exact kernelConvolution_add_kernel_low sP sD hf n
    rw [heq]
    exact h
  have hYPD0 := hasWeakType_one_one_add_low hY hPD
  have hYPD : HasWeakType (kernelConvolution KYPD) 1 1 Measure.count Measure.count
      (2 * (cY + 2 * (cP + cD))) := by
    intro f hf
    have h := hYPD0 f hf
    have heq : kernelConvolution KYPD f = fun n =>
        kernelConvolution KY f n + kernelConvolution KPD f n := by
      funext n
      exact kernelConvolution_add_kernel_low sY (sP.add sD) hf n
    rw [heq]
    exact h
  have hXYPD0 := hasWeakType_one_one_add_low hX hYPD
  have hXYPD : HasWeakType (kernelConvolution KXYPD) 1 1 Measure.count Measure.count
      (2 * (cX + 2 * (cY + 2 * (cP + cD)))) := by
    intro f hf
    have h := hXYPD0 f hf
    have heq : kernelConvolution KXYPD f = fun n =>
        kernelConvolution KX f n + kernelConvolution KYPD f n := by
      funext n
      exact kernelConvolution_add_kernel_low sX (sY.add (sP.add sD)) hf n
    rw [heq]
    exact h
  have h0XYPD0 := hasWeakType_one_one_add_low h0 hXYPD
  have h0XYPD : HasWeakType (kernelConvolution K0XYPD) 1 1 Measure.count Measure.count
      (2 * (c0 + 2 * (cX + 2 * (cY + 2 * (cP + cD))))) := by
    intro f hf
    have h := h0XYPD0 f hf
    have heq : kernelConvolution K0XYPD f = fun n =>
        kernelConvolution K0 f n + kernelConvolution KXYPD f n := by
      funext n
      exact kernelConvolution_add_kernel_low s0 (sX.add (sY.add (sP.add sD))) hf n
    rw [heq]
    exact h
  have hHw := hH.hasWeakType (by norm_num)
  have hAll0 := hasWeakType_one_one_add_low hHw h0XYPD
  have hAll : HasWeakType (kernelConvolution KAll) 1 1 Measure.count Measure.count
      (b1A2LowEndpointConstant cH c0 cX cY cP cD) := by
    intro f hf
    have h := hAll0 f hf
    have heq : kernelConvolution KAll f = fun n =>
        kernelConvolution KH f n + kernelConvolution K0XYPD f n := by
      funext n
      exact kernelConvolution_add_kernel_low sH
        (s0.add (sX.add (sY.add (sP.add sD)))) hf n
    rw [heq]
    exact h
  have hKAll : KAll = massiveB1A2Kernel μ := by
    funext n
    rw [massiveB1A2Kernel_eq_six hμ]
    dsimp [KAll, K0XYPD, KXYPD, KYPD, KPD]
    ring
  rw [← hKAll]
  exact hAll

/-- The smooth summable part after removing the three explicit singular models. -/
def b1A2LowSmoothRemainder (μ : ℝ) (x y : ℝ) : ℂ :=
  b1A2TightHighSymbol μ x y + b1A2LowPhaseRemainder μ x y +
    b1A2LowDenominatorRemainder μ x y

lemma contDiff_b1A2LowSmoothRemainder {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LowSmoothRemainder μ)) := by
  have hH := (smoothPeriodicLow_b1A2TightHighSymbol hμ).smooth
  have hP := (smoothPeriodicLow_b1A2LowPhaseRemainder hμ).smooth
  have hD := (smoothPeriodicLow_b1A2LowDenominatorRemainder hμ).smooth
  unfold b1A2LowSmoothRemainder
  fun_prop (disch := assumption)

lemma periodic_x_b1A2LowSmoothRemainder {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    Function.Periodic (fun x => b1A2LowSmoothRemainder μ x y) 1 := by
  exact periodicLow_add
    (periodicLow_add (periodic_x_b1A2TightHighSymbol μ y)
      ((smoothPeriodicLow_b1A2LowPhaseRemainder hμ).periodic_x y))
    ((smoothPeriodicLow_b1A2LowDenominatorRemainder hμ).periodic_x y)

lemma periodic_y_b1A2LowSmoothRemainder {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    Function.Periodic (b1A2LowSmoothRemainder μ x) 1 := by
  exact periodicLow_add
    (periodicLow_add (periodic_y_b1A2TightHighSymbol μ x)
      ((smoothPeriodicLow_b1A2LowPhaseRemainder hμ).periodic_y x))
    ((smoothPeriodicLow_b1A2LowDenominatorRemainder hμ).periodic_y x)

lemma periodicKernel2_b1A2LowSmoothRemainder {μ : ℝ} (hμ : 0 < μ) (n : TwoIndex) :
    periodicKernel2 (b1A2LowSmoothRemainder μ) n =
      periodicKernel2 (b1A2TightHighSymbol μ) n +
        periodicKernel2 (b1A2LowPhaseRemainder μ) n +
          periodicKernel2 (b1A2LowDenominatorRemainder μ) n := by
  have hH := (smoothPeriodicLow_b1A2TightHighSymbol hμ).smooth.continuous
  have hP := (smoothPeriodicLow_b1A2LowPhaseRemainder hμ).smooth.continuous
  have hD := (smoothPeriodicLow_b1A2LowDenominatorRemainder hμ).smooth.continuous
  unfold b1A2LowSmoothRemainder
  rw [periodicKernel2_add_low (continuousUncurry_add_low hH hP) hD,
    periodicKernel2_add_low hH hP]

/-- The aggregate remainder is smooth and has a summable kernel for each fixed positive mass.
This theorem does not give a mass-uniform norm bound. -/
theorem summable_periodicKernel2_b1A2LowSmoothRemainder {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (b1A2LowSmoothRemainder μ)) := by
  obtain ⟨sH, s0, sX, sY, sP, sD⟩ := summable_b1A2LowPieces hμ
  rw [show periodicKernel2 (b1A2LowSmoothRemainder μ) = fun n =>
      periodicKernel2 (b1A2TightHighSymbol μ) n +
        periodicKernel2 (b1A2LowPhaseRemainder μ) n +
          periodicKernel2 (b1A2LowDenominatorRemainder μ) n from
    funext (periodicKernel2_b1A2LowSmoothRemainder hμ)]
  exact (sH.add sP).add sD

/-- Three explicit singular models plus one smooth summable remainder. -/
theorem periodicB1A2_eq_models_add_smoothRemainder {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    periodicB1A2 μ x y = b1A2LowModelZero μ x y + b1A2LowModelX μ x y +
      b1A2LowModelY μ x y + b1A2LowSmoothRemainder μ x y := by
  rw [periodicB1A2_eq_tightHigh_add_low_models hμ]
  unfold b1A2LowSmoothRemainder
  ring

/-- The same three-plus-one decomposition for the literal matrix coefficients. -/
theorem massiveB1A2Kernel_eq_models_add_smoothRemainder {μ : ℝ} (hμ : 0 < μ)
    (n : TwoIndex) :
    massiveB1A2Kernel μ n =
      periodicKernel2 (b1A2LowModelZero μ) n + periodicKernel2 (b1A2LowModelX μ) n +
        periodicKernel2 (b1A2LowModelY μ) n +
          periodicKernel2 (b1A2LowSmoothRemainder μ) n := by
  rw [massiveB1A2Kernel_eq_six hμ, periodicKernel2_b1A2LowSmoothRemainder hμ]
  ring

end

end SquareIce.MassiveMultiplier
