import SquareIce.Analysis.B1A2LowReduction
import SquareIce.Analysis.B1A2HighSummability

/-!
# Mass-uniform strong (1,1) bound for the tight high `b₁A₂` piece

The tight cutoff is literally `smoothTransition (8 * rho - 1/2)`, whereas the
older high cutoff is `smoothTransition (rho - 1/16)`; they are not identified.
They do have the same radial variable and both vanish for `rho ≤ 1/16`.
Thus the existing angular Mikhlin bounds apply on the tight high support.
A new periodic cutoff tower supplies mass-independent second derivatives.
Second-order Fourier summability followed by the discrete Young inequality
then gives the actual `HasStrongType 1 1` input to `B1A2LowReduction`.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier

noncomputable section

open Transverse DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Complex form of the literal tight high cutoff. -/
abbrev b1A2TightHighCutoff (x y : ℝ) : ℂ := (b1A2LowHighCutoffReal x y : ℂ)

lemma contDiff_b1A2TightHighCutoff :
    ContDiff ℝ ∞ (Function.uncurry b1A2TightHighCutoff) :=
  Complex.ofRealCLM.contDiff.comp contDiff_b1A2LowHighCutoffReal

lemma periodic_x_b1A2TightHighCutoff (y : ℝ) :
    Function.Periodic (fun x => b1A2TightHighCutoff x y) 1 :=
  periodic_x_b1A2LowHighCutoff y

lemma periodic_y_b1A2TightHighCutoff (x : ℝ) :
    Function.Periodic (b1A2TightHighCutoff x) 1 :=
  periodic_y_b1A2LowHighCutoff x

/-- The radial variables in the old and tight cutoffs are definitionally equal. -/
theorem b1A2LowCutoffRho_eq_b1A2CutoffRho :
    b1A2LowCutoffRho = b1A2CutoffRho := rfl

/-- Literal formula in the old radial notation; no algebraic identification
with the old cutoff itself is asserted. -/
theorem b1A2LowHighCutoffReal_eq_oldRho (x y : ℝ) :
    b1A2LowHighCutoffReal x y =
      Real.smoothTransition (8 * b1A2CutoffRho x y - (1 / 2 : ℝ)) := rfl


/-- Existence of one mass-independent bound for every cutoff derivative used
in the second-order product formula. -/
lemma exists_b1A2TightHighCutoff_secondOrder_bound :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ x y, ‖partialX b1A2TightHighCutoff x y‖ ≤ K) ∧
      (∀ x y, ‖partialX (partialX b1A2TightHighCutoff) x y‖ ≤ K) ∧
      (∀ x y, ‖partialY b1A2TightHighCutoff x y‖ ≤ K) ∧
      (∀ x y, ‖partialY (partialY b1A2TightHighCutoff) x y‖ ≤ K) ∧
      (∀ x y, ‖partialY (partialX b1A2TightHighCutoff) x y‖ ≤ K) := by
  have hc := contDiff_b1A2TightHighCutoff
  have hd := hc.differentiable (by simp)
  have hx := contDiff_partialX hc
  have hy := contDiff_partialY hc
  have hxx := contDiff_partialX hx
  have hyy := contDiff_partialY hy
  have hxy := contDiff_partialY hx
  have hdx := hx.differentiable (by simp)
  have hdy := hy.differentiable (by simp)
  have hpx := periodic_x_b1A2TightHighCutoff
  have hpy := periodic_y_b1A2TightHighCutoff
  obtain ⟨Cx, hCx0, hCx⟩ := exists_norm_bound_of_continuous_of_periodic_two
    hx.continuous (periodicX_partialX hd hpx) (periodicY_partialX hd hpy)
  obtain ⟨Cxx, hCxx0, hCxx⟩ := exists_norm_bound_of_continuous_of_periodic_two
    hxx.continuous (periodicX_partialX hdx (periodicX_partialX hd hpx))
    (periodicY_partialX hdx (periodicY_partialX hd hpy))
  obtain ⟨Cy, hCy0, hCy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    hy.continuous (periodicX_partialY hd hpx) (periodicY_partialY hd hpy)
  obtain ⟨Cyy, hCyy0, hCyy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    hyy.continuous (periodicX_partialY hdy (periodicX_partialY hd hpx))
    (periodicY_partialY hdy (periodicY_partialY hd hpy))
  obtain ⟨Cxy, hCxy0, hCxy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    hxy.continuous (periodicX_partialY hdx (periodicX_partialX hd hpx))
    (periodicY_partialY hdx (periodicY_partialX hd hpy))
  refine ⟨Cx + Cxx + Cy + Cyy + Cxy, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact (hCx x y).trans (by linarith)
  · intro x y
    exact (hCxx x y).trans (by linarith)
  · intro x y
    exact (hCy x y).trans (by linarith)
  · intro x y
    exact (hCyy x y).trans (by linarith)
  · intro x y
    exact (hCxy x y).trans (by linarith)


/-- The fixed cutoff-tower bound. This definition does not mention `μ`. -/
noncomputable def b1A2TightHighCutoffSecondOrderBound : ℝ :=
  Classical.choose exists_b1A2TightHighCutoff_secondOrder_bound

lemma b1A2TightHighCutoffSecondOrderBound_nonneg :
    0 ≤ b1A2TightHighCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2TightHighCutoff_secondOrder_bound).1

lemma norm_partialX_b1A2TightHighCutoff_le (x y : ℝ) :
    ‖partialX b1A2TightHighCutoff x y‖ ≤ b1A2TightHighCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2TightHighCutoff_secondOrder_bound).2.1 x y

lemma norm_partialXX_b1A2TightHighCutoff_le (x y : ℝ) :
    ‖partialX (partialX b1A2TightHighCutoff) x y‖ ≤ b1A2TightHighCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2TightHighCutoff_secondOrder_bound).2.2.1 x y

lemma norm_partialY_b1A2TightHighCutoff_le (x y : ℝ) :
    ‖partialY b1A2TightHighCutoff x y‖ ≤ b1A2TightHighCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2TightHighCutoff_secondOrder_bound).2.2.2.1 x y

lemma norm_partialYY_b1A2TightHighCutoff_le (x y : ℝ) :
    ‖partialY (partialY b1A2TightHighCutoff) x y‖ ≤ b1A2TightHighCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2TightHighCutoff_secondOrder_bound).2.2.2.2.1 x y

lemma norm_partialXY_b1A2TightHighCutoff_le (x y : ℝ) :
    ‖partialY (partialX b1A2TightHighCutoff) x y‖ ≤ b1A2TightHighCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2TightHighCutoff_secondOrder_bound).2.2.2.2.2 x y

lemma norm_b1A2TightHighCutoff_le_one (x y : ℝ) : ‖b1A2TightHighCutoff x y‖ ≤ 1 := by
  rw [b1A2TightHighCutoff, Complex.norm_real, Real.norm_eq_abs, b1A2LowHighCutoffReal,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _


/-- The fixed mass-independent second-derivative bound for the high symbol. -/
noncomputable def b1A2TightHighSecondDerivativeBound : ℝ :=
  2 * b1A2TightHighCutoffSecondOrderBound +
    32 * b1A2TightHighCutoffSecondOrderBound * firstFamilyB1A2C1 +
      256 * firstFamilyB1A2C2

lemma b1A2TightHighSecondDerivativeBound_nonneg :
    0 ≤ b1A2TightHighSecondDerivativeBound := by
  unfold b1A2TightHighSecondDerivativeBound
  have hK := b1A2TightHighCutoffSecondOrderBound_nonneg
  have hC1 := firstFamilyB1A2C1_pos.le
  have hC2 := firstFamilyB1A2C2_pos.le
  positivity


/-- Explicit first derivative of the cutoff product. -/
def b1A2TightHighDx (μ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  partialX b1A2TightHighCutoff x y * periodicB1A2 μ x y +
    b1A2TightHighCutoff x y * periodicB1A2Dx μ x y

/-- Explicit pure second `x` derivative of the cutoff product. -/
def b1A2TightHighDxx (μ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  partialX (partialX b1A2TightHighCutoff) x y * periodicB1A2 μ x y +
    2 * partialX b1A2TightHighCutoff x y * periodicB1A2Dx μ x y +
      b1A2TightHighCutoff x y * periodicB1A2Dxx μ x y

/-- Explicit first `y` derivative of the cutoff product. -/
def b1A2TightHighDy (μ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  partialY b1A2TightHighCutoff x y * periodicB1A2 μ x y +
    b1A2TightHighCutoff x y * periodicB1A2Dy μ x y

/-- Explicit pure second `y` derivative of the cutoff product. -/
def b1A2TightHighDyy (μ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  partialY (partialY b1A2TightHighCutoff) x y * periodicB1A2 μ x y +
    2 * partialY b1A2TightHighCutoff x y * periodicB1A2Dy μ x y +
      b1A2TightHighCutoff x y * periodicB1A2Dyy μ x y

/-- Explicit mixed derivative of the cutoff product. -/
def b1A2TightHighDxy (μ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  partialY (partialX b1A2TightHighCutoff) x y * periodicB1A2 μ x y +
    partialX b1A2TightHighCutoff x y * periodicB1A2Dy μ x y +
      partialY b1A2TightHighCutoff x y * periodicB1A2Dx μ x y +
        b1A2TightHighCutoff x y * periodicB1A2Dxy μ x y


lemma partialX_b1A2TightHighSymbol {μ : ℝ} (hμ : 0 < μ) :
    partialX (b1A2TightHighSymbol μ) = b1A2TightHighDx μ := by
  unfold b1A2TightHighSymbol b1A2TightHighDx
  rw [partialX_mul_high contDiff_b1A2TightHighCutoff (contDiff_periodicB1A2 hμ),
    partialX_periodicB1A2 hμ]

lemma partialX_b1A2TightHighDx {μ : ℝ} (hμ : 0 < μ) :
    partialX (b1A2TightHighDx μ) = b1A2TightHighDxx μ := by
  unfold b1A2TightHighDx b1A2TightHighDxx
  rw [partialX_add_high
    (f := fun x y => partialX b1A2TightHighCutoff x y * periodicB1A2 μ x y)
    (g := fun x y => b1A2TightHighCutoff x y * periodicB1A2Dx μ x y)
    ((contDiff_partialX contDiff_b1A2TightHighCutoff).mul
      (contDiff_periodicB1A2 hμ))
    (contDiff_b1A2TightHighCutoff.mul (contDiff_periodicB1A2Dx hμ)),
    partialX_mul_high (f := partialX b1A2TightHighCutoff) (g := periodicB1A2 μ)
      (contDiff_partialX contDiff_b1A2TightHighCutoff) (contDiff_periodicB1A2 hμ),
    partialX_mul_high (f := b1A2TightHighCutoff) (g := periodicB1A2Dx μ)
      contDiff_b1A2TightHighCutoff (contDiff_periodicB1A2Dx hμ),
    partialX_periodicB1A2 hμ, partialX_periodicB1A2Dx hμ]
  funext x y
  ring

lemma partialY_b1A2TightHighSymbol {μ : ℝ} (hμ : 0 < μ) :
    partialY (b1A2TightHighSymbol μ) = b1A2TightHighDy μ := by
  unfold b1A2TightHighSymbol b1A2TightHighDy
  rw [partialY_mul_high contDiff_b1A2TightHighCutoff (contDiff_periodicB1A2 hμ),
    partialY_periodicB1A2 hμ]

lemma partialY_b1A2TightHighDy {μ : ℝ} (hμ : 0 < μ) :
    partialY (b1A2TightHighDy μ) = b1A2TightHighDyy μ := by
  unfold b1A2TightHighDy b1A2TightHighDyy
  rw [partialY_add_high
    (f := fun x y => partialY b1A2TightHighCutoff x y * periodicB1A2 μ x y)
    (g := fun x y => b1A2TightHighCutoff x y * periodicB1A2Dy μ x y)
    ((contDiff_partialY contDiff_b1A2TightHighCutoff).mul
      (contDiff_periodicB1A2 hμ))
    (contDiff_b1A2TightHighCutoff.mul (contDiff_periodicB1A2Dy hμ)),
    partialY_mul_high (f := partialY b1A2TightHighCutoff) (g := periodicB1A2 μ)
      (contDiff_partialY contDiff_b1A2TightHighCutoff) (contDiff_periodicB1A2 hμ),
    partialY_mul_high (f := b1A2TightHighCutoff) (g := periodicB1A2Dy μ)
      contDiff_b1A2TightHighCutoff (contDiff_periodicB1A2Dy hμ),
    partialY_periodicB1A2 hμ, partialY_periodicB1A2Dy hμ]
  funext x y
  ring

lemma partialY_b1A2TightHighDx {μ : ℝ} (hμ : 0 < μ) :
    partialY (b1A2TightHighDx μ) = b1A2TightHighDxy μ := by
  unfold b1A2TightHighDx b1A2TightHighDxy
  rw [partialY_add_high
    (f := fun x y => partialX b1A2TightHighCutoff x y * periodicB1A2 μ x y)
    (g := fun x y => b1A2TightHighCutoff x y * periodicB1A2Dx μ x y)
    ((contDiff_partialX contDiff_b1A2TightHighCutoff).mul
      (contDiff_periodicB1A2 hμ))
    (contDiff_b1A2TightHighCutoff.mul (contDiff_periodicB1A2Dx hμ)),
    partialY_mul_high (f := partialX b1A2TightHighCutoff) (g := periodicB1A2 μ)
      (contDiff_partialX contDiff_b1A2TightHighCutoff) (contDiff_periodicB1A2 hμ),
    partialY_mul_high (f := b1A2TightHighCutoff) (g := periodicB1A2Dx μ)
      contDiff_b1A2TightHighCutoff (contDiff_periodicB1A2Dx hμ),
    partialY_periodicB1A2 hμ, partialY_periodicB1A2Dx hμ]
  funext x y
  ring

/-- The full second-order data of the actual high symbol. -/
theorem periodicMixedSecondOrder_b1A2TightHighSymbol {μ : ℝ} (hμ : 0 < μ) :
    PeriodicMixedSecondOrder (b1A2TightHighSymbol μ) (b1A2TightHighDx μ) (b1A2TightHighDxx μ)
      (b1A2TightHighDy μ) (b1A2TightHighDyy μ) (b1A2TightHighDxy μ) := by
  have h := periodicMixedSecondOrder_of_contDiff (contDiff_b1A2TightHighSymbol hμ)
    (periodic_x_b1A2TightHighSymbol μ) (periodic_y_b1A2TightHighSymbol μ)
  rw [partialX_b1A2TightHighSymbol hμ, partialX_b1A2TightHighDx hμ,
    partialY_b1A2TightHighSymbol hμ, partialY_b1A2TightHighDy hμ,
    partialY_b1A2TightHighDx hμ] at h
  exact h


lemma norm_b1A2TightHighSymbol_le_two {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2TightHighSymbol μ x y‖ ≤ 2 := by
  rw [b1A2TightHighSymbol, norm_mul]
  calc
    ‖b1A2TightHighCutoff x y‖ * ‖periodicB1A2 μ x y‖ ≤ 1 * 2 :=
      mul_le_mul (norm_b1A2TightHighCutoff_le_one x y) (norm_periodicB1A2_le_two hμ x y)
        (norm_nonneg _) zero_le_one
    _ = 2 := one_mul 2


/-- The high symbol is locally zero below the cutoff level. -/
lemma b1A2TightHighSymbol_eventuallyEq_zero {μ : ℝ} {x y : ℝ}
    (hρ : b1A2CutoffRho x y < (1 / 16 : ℝ)) :
    Function.uncurry (b1A2TightHighSymbol μ) =ᶠ[𝓝 (x, y)] 0 := by
  have hopen : IsOpen {p : ℝ × ℝ | b1A2CutoffRho p.1 p.2 < (1 / 16 : ℝ)} :=
    isOpen_lt continuous_b1A2CutoffRho continuous_const
  filter_upwards [hopen.mem_nhds hρ] with p hp
  change b1A2TightHighCutoff p.1 p.2 * periodicB1A2 μ p.1 p.2 = 0
  have hc : b1A2TightHighCutoff p.1 p.2 = 0 := by
    unfold b1A2TightHighCutoff
    rw [b1A2LowHighCutoffReal_eq_zero hp.le]
    exact Complex.ofReal_zero
  rw [hc, zero_mul]

lemma b1A2TightHighSymbol_eq_zero_of_rho_lt {μ : ℝ} {x y : ℝ}
    (hρ : b1A2CutoffRho x y < (1 / 16 : ℝ)) : b1A2TightHighSymbol μ x y = 0 := by
  exact (b1A2TightHighSymbol_eventuallyEq_zero (μ := μ) hρ).eq_of_nhds

lemma b1A2TightHighDxx_eq_zero_of_rho_lt {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2CutoffRho x y < (1 / 16 : ℝ)) : b1A2TightHighDxx μ x y = 0 := by
  rw [← partialX_b1A2TightHighDx hμ, ← partialX_b1A2TightHighSymbol hμ]
  have hopen : IsOpen {p : ℝ × ℝ | b1A2CutoffRho p.1 p.2 < (1 / 16 : ℝ)} :=
    isOpen_lt continuous_b1A2CutoffRho continuous_const
  have hev : Function.uncurry (partialX (b1A2TightHighSymbol μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    change fderiv ℝ (Function.uncurry (b1A2TightHighSymbol μ)) p (1, 0) = 0
    rw [(b1A2TightHighSymbol_eventuallyEq_zero hp).fderiv_eq]
    simp
  change fderiv ℝ (Function.uncurry (partialX (b1A2TightHighSymbol μ))) (x, y) (1, 0) = 0
  rw [hev.fderiv_eq]
  simp

lemma b1A2TightHighDyy_eq_zero_of_rho_lt {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2CutoffRho x y < (1 / 16 : ℝ)) : b1A2TightHighDyy μ x y = 0 := by
  rw [← partialY_b1A2TightHighDy hμ, ← partialY_b1A2TightHighSymbol hμ]
  have hopen : IsOpen {p : ℝ × ℝ | b1A2CutoffRho p.1 p.2 < (1 / 16 : ℝ)} :=
    isOpen_lt continuous_b1A2CutoffRho continuous_const
  have hev : Function.uncurry (partialY (b1A2TightHighSymbol μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    change fderiv ℝ (Function.uncurry (b1A2TightHighSymbol μ)) p (0, 1) = 0
    rw [(b1A2TightHighSymbol_eventuallyEq_zero hp).fderiv_eq]
    simp
  change fderiv ℝ (Function.uncurry (partialY (b1A2TightHighSymbol μ))) (x, y) (0, 1) = 0
  rw [hev.fderiv_eq]
  simp

lemma b1A2TightHighDxy_eq_zero_of_rho_lt {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2CutoffRho x y < (1 / 16 : ℝ)) : b1A2TightHighDxy μ x y = 0 := by
  rw [← partialY_b1A2TightHighDx hμ, ← partialX_b1A2TightHighSymbol hμ]
  have hopen : IsOpen {p : ℝ × ℝ | b1A2CutoffRho p.1 p.2 < (1 / 16 : ℝ)} :=
    isOpen_lt continuous_b1A2CutoffRho continuous_const
  have hev : Function.uncurry (partialX (b1A2TightHighSymbol μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    change fderiv ℝ (Function.uncurry (b1A2TightHighSymbol μ)) p (1, 0) = 0
    rw [(b1A2TightHighSymbol_eventuallyEq_zero hp).fderiv_eq]
    simp
  change fderiv ℝ (Function.uncurry (partialX (b1A2TightHighSymbol μ))) (x, y) (0, 1) = 0
  rw [hev.fderiv_eq]
  simp

/-- The exact product formula gives a mass-uniform bound on the centred
period square; the symbol vanishes below the cutoff. -/
lemma norm_b1A2TightHighDxx_le_of_centered {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    ‖b1A2TightHighDxx μ x y‖ ≤ b1A2TightHighSecondDerivativeBound := by
  by_cases hlow : b1A2CutoffRho x y < (1 / 16 : ℝ)
  · rw [b1A2TightHighDxx_eq_zero_of_rho_lt hμ hlow, norm_zero]
    exact b1A2TightHighSecondDerivativeBound_nonneg
  · have hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y := le_of_not_gt hlow
    unfold b1A2TightHighDxx
    calc
      ‖partialX (partialX b1A2TightHighCutoff) x y * periodicB1A2 μ x y +
          2 * partialX b1A2TightHighCutoff x y * periodicB1A2Dx μ x y +
          b1A2TightHighCutoff x y * periodicB1A2Dxx μ x y‖ ≤
          b1A2TightHighCutoffSecondOrderBound * 2 +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB1A2C1) +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB1A2C1) +
            1 * (256 * firstFamilyB1A2C2) :=
        norm_second_product_three_le b1A2TightHighCutoffSecondOrderBound_nonneg
          (norm_partialXX_b1A2TightHighCutoff_le x y) (norm_periodicB1A2_le_two hμ x y)
          (norm_partialX_b1A2TightHighCutoff_le x y)
          (norm_periodicB1A2Dx_le_of_cutoff hμ hx hy hρ)
          (norm_b1A2TightHighCutoff_le_one x y)
          (norm_periodicB1A2Dxx_le_of_cutoff hμ hx hy hρ)
      _ = b1A2TightHighSecondDerivativeBound := by
        unfold b1A2TightHighSecondDerivativeBound
        ring

lemma norm_b1A2TightHighDyy_le_of_centered {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    ‖b1A2TightHighDyy μ x y‖ ≤ b1A2TightHighSecondDerivativeBound := by
  by_cases hlow : b1A2CutoffRho x y < (1 / 16 : ℝ)
  · rw [b1A2TightHighDyy_eq_zero_of_rho_lt hμ hlow, norm_zero]
    exact b1A2TightHighSecondDerivativeBound_nonneg
  · have hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y := le_of_not_gt hlow
    unfold b1A2TightHighDyy
    calc
      ‖partialY (partialY b1A2TightHighCutoff) x y * periodicB1A2 μ x y +
          2 * partialY b1A2TightHighCutoff x y * periodicB1A2Dy μ x y +
          b1A2TightHighCutoff x y * periodicB1A2Dyy μ x y‖ ≤
          b1A2TightHighCutoffSecondOrderBound * 2 +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB1A2C1) +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB1A2C1) +
            1 * (256 * firstFamilyB1A2C2) :=
        norm_second_product_three_le b1A2TightHighCutoffSecondOrderBound_nonneg
          (norm_partialYY_b1A2TightHighCutoff_le x y) (norm_periodicB1A2_le_two hμ x y)
          (norm_partialY_b1A2TightHighCutoff_le x y)
          (norm_periodicB1A2Dy_le_of_cutoff hμ hx hy hρ)
          (norm_b1A2TightHighCutoff_le_one x y)
          (norm_periodicB1A2Dyy_le_of_cutoff hμ hx hy hρ)
      _ = b1A2TightHighSecondDerivativeBound := by
        unfold b1A2TightHighSecondDerivativeBound
        ring

lemma norm_b1A2TightHighDxy_le_of_centered {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    ‖b1A2TightHighDxy μ x y‖ ≤ b1A2TightHighSecondDerivativeBound := by
  by_cases hlow : b1A2CutoffRho x y < (1 / 16 : ℝ)
  · rw [b1A2TightHighDxy_eq_zero_of_rho_lt hμ hlow, norm_zero]
    exact b1A2TightHighSecondDerivativeBound_nonneg
  · have hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y := le_of_not_gt hlow
    unfold b1A2TightHighDxy
    calc
      ‖partialY (partialX b1A2TightHighCutoff) x y * periodicB1A2 μ x y +
          partialX b1A2TightHighCutoff x y * periodicB1A2Dy μ x y +
          partialY b1A2TightHighCutoff x y * periodicB1A2Dx μ x y +
          b1A2TightHighCutoff x y * periodicB1A2Dxy μ x y‖ ≤
          b1A2TightHighCutoffSecondOrderBound * 2 +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB1A2C1) +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB1A2C1) +
            1 * (256 * firstFamilyB1A2C2) :=
        norm_second_product_four_le b1A2TightHighCutoffSecondOrderBound_nonneg
          (norm_partialXY_b1A2TightHighCutoff_le x y) (norm_periodicB1A2_le_two hμ x y)
          (norm_partialX_b1A2TightHighCutoff_le x y)
          (norm_periodicB1A2Dy_le_of_cutoff hμ hx hy hρ)
          (norm_partialY_b1A2TightHighCutoff_le x y)
          (norm_periodicB1A2Dx_le_of_cutoff hμ hx hy hρ)
          (norm_b1A2TightHighCutoff_le_one x y)
          (norm_periodicB1A2Dxy_le_of_cutoff hμ hx hy hρ)
      _ = b1A2TightHighSecondDerivativeBound := by
        unfold b1A2TightHighSecondDerivativeBound
        ring

/-- Global pure-`x` second derivative estimate, uniform for every positive
mass. -/
theorem norm_b1A2TightHighDxx_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2TightHighDxx μ x y‖ ≤ b1A2TightHighSecondDerivativeBound := by
  have hdata := periodicMixedSecondOrder_b1A2TightHighSymbol hμ
  have hmx := contDiff_partialX (contDiff_b1A2TightHighSymbol hμ)
  rw [partialX_b1A2TightHighSymbol hμ] at hmx
  apply norm_le_of_periodic_two_of_centered
    (f := b1A2TightHighDxx μ) _ _ (fun u v hu hv => norm_b1A2TightHighDxx_le_of_centered hμ hu hv)
  · exact hdata.periodic_x_mx2
  · intro u
    rw [← partialX_b1A2TightHighDx hμ]
    exact periodicY_partialX (hmx.differentiable (by simp)) hdata.periodic_y_mx u

/-- Global pure-`y` second derivative estimate, with the same fixed bound. -/
theorem norm_b1A2TightHighDyy_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2TightHighDyy μ x y‖ ≤ b1A2TightHighSecondDerivativeBound := by
  have hm := contDiff_b1A2TightHighSymbol hμ
  have hmy := contDiff_partialY hm
  rw [partialY_b1A2TightHighSymbol hμ] at hmy
  have hpx : ∀ v, Function.Periodic (fun u => b1A2TightHighDy μ u v) 1 := by
    intro v
    rw [← partialY_b1A2TightHighSymbol hμ]
    exact periodicX_partialY (hm.differentiable (by simp))
      (periodic_x_b1A2TightHighSymbol μ) v
  have hpy : ∀ u, Function.Periodic (b1A2TightHighDy μ u) 1 := by
    intro u
    rw [← partialY_b1A2TightHighSymbol hμ]
    exact periodicY_partialY (hm.differentiable (by simp))
      (periodic_y_b1A2TightHighSymbol μ) u
  apply norm_le_of_periodic_two_of_centered
    (f := b1A2TightHighDyy μ) _ _ (fun u v hu hv => norm_b1A2TightHighDyy_le_of_centered hμ hu hv)
  · intro v
    rw [← partialY_b1A2TightHighDy hμ]
    exact periodicX_partialY (hmy.differentiable (by simp)) hpx v
  · intro u
    rw [← partialY_b1A2TightHighDy hμ]
    exact periodicY_partialY (hmy.differentiable (by simp)) hpy u

/-- Global mixed second derivative estimate, again with the same fixed bound. -/
theorem norm_b1A2TightHighDxy_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2TightHighDxy μ x y‖ ≤ b1A2TightHighSecondDerivativeBound := by
  have hdata := periodicMixedSecondOrder_b1A2TightHighSymbol hμ
  have hmx := contDiff_partialX (contDiff_b1A2TightHighSymbol hμ)
  rw [partialX_b1A2TightHighSymbol hμ] at hmx
  apply norm_le_of_periodic_two_of_centered
    (f := b1A2TightHighDxy μ) _ _ (fun u v hu hv => norm_b1A2TightHighDxy_le_of_centered hμ hu hv)
  · intro v
    rw [← partialY_b1A2TightHighDx hμ]
    exact periodicX_partialY (hmx.differentiable (by simp)) hdata.periodic_x_mx v
  · intro u
    rw [← partialY_b1A2TightHighDx hμ]
    exact periodicY_partialY (hmx.differentiable (by simp)) hdata.periodic_y_mx u

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin


/-- The exact mass-independent constant supplied by the second-order
summability theorem for the high cutoff symbol. -/
noncomputable def b1A2TightHighL1Bound : ℝ :=
  2 + (b1A2TightHighSecondDerivativeBound / (2 * Real.pi) ^ 2 +
      b1A2TightHighSecondDerivativeBound / (2 * Real.pi) ^ 2) *
        (∑' n : ℤ, quadraticWeightSecondOrder n) +
    ((∑' n : TwoIndex, quadraticWeightSecondOrder (n 0) *
        quadraticWeightSecondOrder (n 1)) +
      (2 * Real.pi)⁻¹ ^ 4 * b1A2TightHighSecondDerivativeBound ^ 2) / 2

/-- **Quantitative absolute summability of the actual high-cutoff kernel.**
The same real constant works for every positive mass `μ`; the theorem concerns
only `b1A2TightHighSymbol`, not the complementary low-frequency symbol. -/
theorem summable_periodicKernel2_b1A2TightHighSymbol_and_tsum_le {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (b1A2TightHighSymbol μ)) ∧
      (∑' n : TwoIndex, ‖periodicKernel2 (b1A2TightHighSymbol μ) n‖) ≤
        b1A2TightHighL1Bound := by
  unfold b1A2TightHighL1Bound
  apply summable_periodicKernel2_secondOrder_and_tsum_le
    (periodicMixedSecondOrder_b1A2TightHighSymbol hμ) (by norm_num : (0 : ℝ) ≤ 2)
    b1A2TightHighSecondDerivativeBound_nonneg b1A2TightHighSecondDerivativeBound_nonneg
  · intro x _ y _
    exact norm_b1A2TightHighSymbol_le_two hμ x y
  · intro x _ y _
    exact norm_b1A2TightHighDxx_le hμ x y
  · intro x _ y _
    exact norm_b1A2TightHighDyy_le hμ x y
  · intro x _ y _
    exact norm_b1A2TightHighDxy_le hμ x y


/-- Discrete Young: convolution by an absolutely summable kernel has strong
`(1,1)` type with constant its `ℓ¹` norm, for counting measure. -/
theorem hasStrongType_one_one_kernelConvolution_of_summable
    {K : TwoIndex → ℂ} (hK : Summable K) :
    HasStrongType (kernelConvolution K) 1 1 Measure.count Measure.count
      (ENNReal.ofReal (∑' n : TwoIndex, ‖K n‖)) := by
  intro f hf
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm, MeasureTheory.lintegral_count]
  have hKenorm : ENNReal.ofReal (∑' n : TwoIndex, ‖K n‖) =
      ∑' n : TwoIndex, ‖K n‖ₑ := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hK.norm]
    apply tsum_congr
    intro n
    exact ofReal_norm _
  calc
    (∑' n : TwoIndex, ‖kernelConvolution K f n‖ₑ) ≤
        ∑' n : TwoIndex, ∑' m : TwoIndex, ‖K (n - m) * f m‖ₑ := by
      apply ENNReal.tsum_le_tsum
      intro n
      unfold kernelConvolution
      exact enorm_tsum_le_tsum_enorm
    _ = ∑' m : TwoIndex, ∑' n : TwoIndex, ‖K (n - m) * f m‖ₑ :=
      ENNReal.tsum_comm
    _ = ∑' m : TwoIndex, (∑' k : TwoIndex, ‖K k‖ₑ) * ‖f m‖ₑ := by
      apply tsum_congr
      intro m
      simp_rw [enorm_mul]
      rw [ENNReal.tsum_mul_right]
      congr 1
      exact (Equiv.subRight m).tsum_eq (fun k : TwoIndex => ‖K k‖ₑ)
    _ = (∑' k : TwoIndex, ‖K k‖ₑ) * ∑' m : TwoIndex, ‖f m‖ₑ := by
      rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (∑' k : TwoIndex, ‖K k‖) * eLpNorm f 1 Measure.count := by
      rw [← hKenorm, eLpNorm_one_eq_lintegral_enorm, MeasureTheory.lintegral_count]



/-- The quantitative tight-high estimate upgrades to the literal strong
`(1,1)` gate. Its operator constant is independent of the positive mass. -/
theorem hasStrongType_one_one_b1A2TightHighSymbol {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (periodicKernel2 (b1A2TightHighSymbol μ)))
      1 1 Measure.count Measure.count (ENNReal.ofReal b1A2TightHighL1Bound) := by
  obtain ⟨hsum, hbound⟩ := summable_periodicKernel2_b1A2TightHighSymbol_and_tsum_le hμ
  intro f hf
  obtain ⟨hmeas, hnorm⟩ :=
    hasStrongType_one_one_kernelConvolution_of_summable hsum f hf
  refine ⟨hmeas, hnorm.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hbound) (by positivity)

/-- The low-frequency reduction after discharging its tight-high input. The
three local models and the two error remainders retain exactly their original
hypotheses; no low-model or global endpoint conclusion is hidden here. -/
theorem hasWeakType_one_one_massiveB1A2_of_five_low_inputs
    {μ : ℝ} (hμ : 0 < μ) {c0 cX cY cP cD : ℝ≥0∞}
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
      (b1A2LowEndpointConstant (ENNReal.ofReal b1A2TightHighL1Bound) c0 cX cY cP cD) :=
  hasWeakType_one_one_massiveB1A2_of_low_inputs hμ
    (hasStrongType_one_one_b1A2TightHighSymbol hμ) h0 hX hY hP hD
end
end SquareIce.MassiveMultiplier
