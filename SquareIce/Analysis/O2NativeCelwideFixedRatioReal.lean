import SquareIce.Analysis.O2NativeCelwideFixedRatioLinearCircuitClient

set_option autoImplicit false
set_option warningAsError true

/-!
# Real fixed-ratio endpoints for the native transverse estimate

The core native interval is `(R,ρ]`, with dyadic endpoints, while the
manuscript's comparison length is `h = log (R'/R)`.  This module proves the
actual endpoint conversion from the two ratio conditions in `main.tex` and
then applies it to the literal native projected stream energy.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2NativeCelwideFixedRatioReal

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2NativeCelwideSpectral
open SquareIce.Analysis.O2NativeCelwideLogAssembly
open SquareIce.Analysis.O2NativeCelwideRegularizationBudget
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.O2DyadicSummation
open SquareIce.Analysis.NonperiodicWalkEnergy
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
open SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The two displayed ratio conditions imply `1 ≤ R'/ρ` and the exact
logarithmic upper bound used in `celcore`.  Here `ρ ∈ [L q⁻ᴰ/2, L q⁻ᴰ]`
is written using only ordinary natural powers. -/
theorem fixedRatio_outerRadius_log_bounds
    {R' ρ L q : ℝ} (s d : ℕ)
    (hR' : 0 < R') (hρ : 0 < ρ) (hL : 0 < L) (hq : 1 ≤ q)
    (houterLo : q ^ s ≤ R' / L) (houterHi : R' / L < 2 * q ^ s)
    (hcoreLo : L / (2 * q ^ d) ≤ ρ) (hcoreHi : ρ ≤ L / q ^ d) :
    1 ≤ R' / ρ ∧
      Real.log (R' / ρ) ≤ ((s + d : ℕ) : ℝ) * Real.log q + Real.log 4 := by
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hqs : 0 < q ^ s := pow_pos hq0 s
  have hqd : 0 < q ^ d := pow_pos hq0 d
  have hmidLo : q ^ d ≤ L / ρ := by
    apply (le_div_iff₀ hρ).2
    have h := (le_div_iff₀ hqd).1 hcoreHi
    nlinarith
  have hmidHi : L / ρ ≤ 2 * q ^ d := by
    apply (div_le_iff₀ hρ).2
    have h := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hqd)).1 hcoreLo
    nlinarith
  have houterLo0 : 0 ≤ R' / L := le_trans (by positivity) houterLo
  have hmidHi0 : 0 ≤ L / ρ := by positivity
  have hratio : R' / ρ = (R' / L) * (L / ρ) := by
    field_simp [hL.ne', hρ.ne']
  have hratioLo : 1 ≤ R' / ρ := by
    rw [hratio]
    calc
      1 = 1 * 1 := by ring
      _ ≤ q ^ s * q ^ d := by
        apply mul_le_mul
        · exact (one_le_pow₀ hq)
        · exact (one_le_pow₀ hq)
        · norm_num
        · positivity
      _ ≤ (R' / L) * (L / ρ) :=
        mul_le_mul houterLo hmidLo (by positivity) houterLo0
  have hratioHi : R' / ρ ≤ 4 * q ^ (s + d) := by
    rw [hratio]
    calc
      (R' / L) * (L / ρ) ≤ (2 * q ^ s) * (2 * q ^ d) := by
        apply mul_le_mul houterHi.le hmidHi hmidHi0 (by positivity)
      _ = 4 * q ^ (s + d) := by rw [pow_add]; ring
  have hratioPos : 0 < R' / ρ := div_pos hR' hρ
  refine ⟨hratioLo, ?_⟩
  calc
    Real.log (R' / ρ) ≤ Real.log (4 * q ^ (s + d)) :=
      Real.log_le_log hratioPos hratioHi
    _ = ((s + d : ℕ) : ℝ) * Real.log q + Real.log 4 := by
      rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero _ hq0.ne'),
        Real.log_pow]
      ring

/-- The actual `celcore` conversion.  If the discarded exterior logarithm
`log (R'/ρ)` is at most `h/2`, then the core logarithm
`log (ρ/R)` is between `h/2` and `h`. -/
theorem fixedRatio_core_log_bounds_of_tail
    {R ρ R' : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hR' : 0 < R')
    (htail0 : 0 ≤ Real.log (R' / ρ))
    (htail : 2 * Real.log (R' / ρ) ≤ Real.log (R' / R)) :
    Real.log (R' / R) / 2 ≤ Real.log (ρ / R) ∧
      Real.log (ρ / R) ≤ Real.log (R' / R) := by
  have htid : Real.log (R' / R) = Real.log (ρ / R) + Real.log (R' / ρ) := by
    rw [Real.log_div hR'.ne' hR.ne', Real.log_div hρ.ne' hR.ne',
      Real.log_div hR'.ne' hρ.ne']
    ring
  constructor <;> linarith

/-- The two raw ratio conditions and the explicit exterior-width bound give
`h/2 ≤ log(ρ/R) ≤ h`, without any shell or large-window premise. -/
theorem fixedRatio_core_log_bounds
    {R ρ R' L q : ℝ} (s d : ℕ)
    (hR : 0 < R) (hρ : 0 < ρ) (hR' : 0 < R') (hL : 0 < L) (hq : 1 ≤ q)
    (houterLo : q ^ s ≤ R' / L) (houterHi : R' / L < 2 * q ^ s)
    (hcoreLo : L / (2 * q ^ d) ≤ ρ) (hcoreHi : ρ ≤ L / q ^ d)
    (hwide : 2 * (((s + d : ℕ) : ℝ) * Real.log q + Real.log 4) ≤
      Real.log (R' / R)) :
    Real.log (R' / R) / 2 ≤ Real.log (ρ / R) ∧
      Real.log (ρ / R) ≤ Real.log (R' / R) := by
  obtain ⟨hfrac, hlog⟩ := fixedRatio_outerRadius_log_bounds
    s d hR' hρ hL hq houterLo houterHi hcoreLo hcoreHi
  have htail : 2 * Real.log (R' / ρ) ≤ Real.log (R' / R) := by
    calc
      2 * Real.log (R' / ρ) ≤
          2 * (((s + d : ℕ) : ℝ) * Real.log q + Real.log 4) := by
        exact mul_le_mul_of_nonneg_left hlog (by norm_num)
      _ ≤ Real.log (R' / R) := hwide
  exact fixedRatio_core_log_bounds_of_tail hR hρ hR'
    (Real.log_nonneg hfrac) htail

end

end SquareIce.Analysis.O2NativeCelwideFixedRatioReal
