import SquareIce.Probability.PaperTransverseScaleBridge
import SquareIce.Components.Transverse

/-!
# Nonzero spectral client for `PaperTransverseScaleBridge`

A unit spectral weight at `(π, 0)` has total mass one but transverse energy
four.  Thus pointwise cutoff mass and the manuscript's transverse energy are
not definitionally or universally the same quantity, and their square roots
must not be interchanged.  This is a finite spectral-sum diagnostic, not a
full-plane cutoff-field construction.
-/

open scoped BigOperators ENNReal NNReal

namespace SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

/-- Total mass of a unit spectral weight at `(π, 0)` is exactly one. -/
theorem singleton_transverseMassSum :
    SquareIce.Transverse.massSum {(Real.pi, 0)} (fun _ => (1 : ℝ)) = 1 := by
  simp [SquareIce.Transverse.massSum]

/-- The same unit spectral weight has physical transverse energy exactly four:
at `(π, 0)` the multiplier is `4 * (1 - 0) = 4`. -/
theorem singleton_transverseEnergy :
    SquareIce.Transverse.physicalEnergySum {(Real.pi, 0)} (fun _ => (1 : ℝ)) = 4 := by
  norm_num [SquareIce.Transverse.physicalEnergySum, SquareIce.Transverse.multiplier,
    SquareIce.Transverse.harmonicMultiplier]

/-- Hence transverse energy is not equal to total pointwise mass in general.
This rules out identifying `physicalSbar^2` with the manuscript `V` without a
separate spectral comparison (the finite geometry `physicalSbar` uses the
pointwise cutoff variance). -/
theorem singleton_transverseEnergy_ne_massSum :
    SquareIce.Transverse.physicalEnergySum {(Real.pi, 0)} (fun _ => (1 : ℝ)) ≠
      SquareIce.Transverse.massSum {(Real.pi, 0)} (fun _ => (1 : ℝ)) := by
  rw [singleton_transverseEnergy, singleton_transverseMassSum]
  norm_num

/-- At every radius, the square of the physical amplitude for this constant
energy function is the transverse energy four, not the pointwise mass one. -/
theorem singleton_transverseEnergyAmplitude_sq (r : ℝ) :
    transverseEnergyAmplitude
      (fun _ : ℝ => SquareIce.Transverse.physicalEnergySum
        {(Real.pi, 0)} (fun _ => (1 : ℝ))) r ^ 2 = 4 := by
  rw [transverseEnergyAmplitude_sq]
  · exact singleton_transverseEnergy
  · rw [singleton_transverseEnergy]
    norm_num

/-- At unit time the corresponding literal squared QIP scale is `sqrt 4 = 2`.
This is a direct client of the squared-scale normalization, not a physical
square-ice moment calculation. -/
theorem singleton_unitTime_transverseSpatialScale_sq :
    paperSpatialScale
      (transverseEnergyAmplitude
        (fun _ : ℝ => SquareIce.Transverse.physicalEnergySum
          {(Real.pi, 0)} (fun _ => (1 : ℝ)))) 1 ^ 2 = 2 := by
  rw [paperSpatialScale_transverseEnergyAmplitude_sq]
  norm_num [singleton_transverseEnergy, show Real.sqrt (4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

end
end SquareIce.FullPlaneWalk.QuenchedJ1
