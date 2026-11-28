import SquareIce.Analysis.ReversibleZeroModeWindow

/-!
# Evaluated zero-mode clients

At physical mass `1/16` and `K = 1`, the constant observable falsifies the
unprojected derivative-window premise while its dual-skew energy is zero.  The
projected premise is true and instantiates the actual square-ice projected
theorem.  A separate mass-one evaluation gives the nonperiodic even-lift Green
energy `1/2`.  These clients concern the constant mode, not `D.phi`, and prove
no small-mass response asymptotic or QIP statement.
-/

open ComplexConjugate InnerProductSpace RCLike MeasureTheory
open scoped ComplexConjugate InnerProduct BigOperators ENNReal

noncomputable section

namespace SquareIce.InfiniteVolume.StationaryModel.ZeroModeWindow.Client

open SquareIce SquareIce.InfiniteVolume SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.NonperiodicWalkEnergy SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

variable (D : StationaryModel)

/-- Evaluated native obstruction: at mass `1/16` and `K = 1`, the unprojected derivative-window premise is false. -/
lemma one_derivativeWindow_failure_K_one :
    let hlambda : (0 : ℝ) < 1 / 16 := by norm_num
    ¬ (4 * (-deriv (fun mu : ℝ =>
        D.dissipativeSkewPair.dualEnergyAtMass D.one mu) (1 / 16)) ≤
      1 * D.dissipativeSkewPair.hMinusEnergy hlambda D.one *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda D.one)) := by
  dsimp only
  apply zeroMode_derivativeWindow_false_of_sqrt D.dissipativeSkewPair
    (by norm_num : (0 : ℝ) < 1 / 16) (one_ne_zero D) (pair_symmetric_one D)
  have hs : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [norm_one, hs]
  norm_num

/-- The same native data simultaneously have zero dual-skew energy and fail the sufficient unprojected derivative window. -/
lemma one_zeroSkew_and_windowFailure :
    let hlambda : (0 : ℝ) < 1 / 16 := by norm_num
    D.dissipativeSkewPair.dualSkewEnergy hlambda D.one = 0 ∧
      ¬ (4 * (-deriv (fun mu : ℝ =>
        D.dissipativeSkewPair.dualEnergyAtMass D.one mu) (1 / 16)) ≤
        1 * D.dissipativeSkewPair.hMinusEnergy hlambda D.one *
          Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda D.one)) := by
  exact ⟨dualSkewEnergy_one D (by norm_num),
    one_derivativeWindow_failure_K_one D⟩

/-- Evaluated companion client: after removing the constant component, the residual is zero and the derivative-window premise holds. -/
lemma one_projectedWindow_K_one :
    let hlambda : (0 : ℝ) < 1 / 16 := by norm_num
    4 * (-deriv (fun mu : ℝ => D.dissipativeSkewPair.dualEnergyAtMass
        (D.one - ⟪D.one, D.one⟫_ℂ • D.one) mu) (1 / 16)) ≤
      1 * D.dissipativeSkewPair.hMinusEnergy hlambda
        (D.one - ⟪D.one, D.one⟫_ℂ • D.one) *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda
          (D.one - ⟪D.one, D.one⟫_ℂ • D.one)) := by
  dsimp only
  have hii : ⟪D.one, D.one⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_one]
    norm_num
  rw [hii]
  simp [dualEnergyAtMass, hMinusEnergy]

/-- Mass-one evaluation of the nonperiodic even-lift zero mode. -/
lemma walkDualEnergy_evenLift_one_mass_one :
    walkDualEnergy D 2 (evenLift D 2 D.one) = 1 / 2 := by
  have h := walkDualEnergy_evenLift_one D (by norm_num : (0 : ℝ) < 1)
  norm_num at h ⊢
  exact h

/-- The projected native theorem applies at exactly the mass and constant where
the original unprojected derivative-window premise fails. -/
lemma one_offOne_dualSkew_bound_K_one :
    let hlambda : (0 : ℝ) < 1 / 16 := by norm_num
    D.dissipativeSkewPair.dualSkewEnergy hlambda D.one ≤
      1 * D.dissipativeSkewPair.hMinusEnergy hlambda D.one *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda D.one) := by
  exact dualSkewEnergy_le_of_derivativeWindow_off_one D (by norm_num) (by norm_num)
    (one_projectedWindow_K_one D)

end SquareIce.InfiniteVolume.StationaryModel.ZeroModeWindow.Client
