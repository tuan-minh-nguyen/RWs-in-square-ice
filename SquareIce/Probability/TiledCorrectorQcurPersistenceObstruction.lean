import SquareIce.Analysis.ReversibleHeightCoefficientAudit
import SquareIce.TorusLimit.BalancedArrowOrientationLaw
import SquareIce.Probability.TiledCorrectorQbrsumDivergenceTerminalIntegrability

set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# A persistent-occupation obstruction to bounded-density shortcuts

The two-atom law below is stationary and reversal invariant. Its arrows are
centred, bounded, and have maximal spatial correlation. Nevertheless, holding
one arrow observable fixed along a persistent occupation gives a quadratic
terminal second moment. This is a countermodel to deriving a linear-horizon
bound from bounded density and arrow correlation alone.

The persistent observable is not asserted to be the tiled divergence current.
Consequently this module does not refute `qcur` for that current: the missing
input is precisely the current-specific forward/backward compensation and its
bracket estimate. It also does not replace terminal integrability by a new
assumption.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorQcurPersistenceObstruction

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.Analysis.AppendixBAudit
open SquareIce.TorusLimit

/-- The equal mixture of the diagonal ice environment and its global reversal. -/
def balancedDiagonalLaw : Measure Environment :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac diagonalEnvironment +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (SquareIce.reverse diagonalEnvironment)

instance balancedDiagonalLawIsProbability : IsProbabilityMeasure balancedDiagonalLaw := by
  constructor
  simp [balancedDiagonalLaw, ENNReal.inv_two_add_inv_two]

/-- This two-atom mixture is a genuine stationary full-plane model. -/
def balancedDiagonalModel : StationaryModel where
  π := balancedDiagonalLaw
  probability := balancedDiagonalLawIsProbability
  stationary z := by
    refine ⟨measurable_translate z, ?_⟩
    rw [balancedDiagonalLaw, Measure.map_add _ _ (measurable_translate z)]
    simp only [Measure.map_smul, Measure.map_dirac' (measurable_translate z),
      translate_diagonalEnvironment]
    have hreverse : translate z (SquareIce.reverse diagonalEnvironment) =
        SquareIce.reverse diagonalEnvironment := by
      change SquareIce.reverse (translate z diagonalEnvironment) = _
      rw [translate_diagonalEnvironment]
    rw [hreverse]

/-- Global reversal exchanges the two atoms and hence preserves their equal mixture. -/
theorem measurePreserving_reverse_balancedDiagonalLaw :
    MeasurePreserving SquareIce.reverse balancedDiagonalLaw balancedDiagonalLaw := by
  refine ⟨measurable_reverse, ?_⟩
  rw [balancedDiagonalLaw, Measure.map_add _ _ measurable_reverse]
  simp only [Measure.map_smul, Measure.map_dirac' measurable_reverse,
    SquareIce.reverse_reverse]
  exact add_comm _ _

/-- Reversal gives exact centring of every arrow at every lattice point. -/
theorem integral_arrow_balancedDiagonalLaw_eq_zero (i : Axis) (x : Lattice) :
    (∫ ω, (arrow i ω x : ℝ) ∂balancedDiagonalLaw) = 0 := by
  exact integral_arrow_eq_zero_of_reversal
    measurePreserving_reverse_balancedDiagonalLaw i x

/-- Integration against the two-atom law is the arithmetic mean of two evaluations. -/
theorem integral_balancedDiagonalLaw (f : Environment → ℝ)
    (hf : StronglyMeasurable f) :
    (∫ ω, f ω ∂balancedDiagonalLaw) =
      (f diagonalEnvironment + f (SquareIce.reverse diagonalEnvironment)) / 2 := by
  have hdirac (a : Environment) : Integrable f (Measure.dirac a) :=
    integrable_dirac' hf (by simp)
  have hleft : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac diagonalEnvironment) :=
    (hdirac _).smul_measure (by simp)
  have hright : Integrable f
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (SquareIce.reverse diagonalEnvironment)) :=
    (hdirac _).smul_measure (by simp)
  rw [balancedDiagonalLaw, integral_add_measure hleft hright,
    integral_smul_measure, integral_smul_measure,
    integral_dirac' f _ hf, integral_dirac' f _ hf]
  norm_num
  ring

/-- Every spatial arrow pair has maximal correlation on the balanced diagonal model.
The diagonal cases are `1`; the two cross-axis cases are `-1`. -/
theorem arrowCovariance_balancedDiagonalModel (i j : Axis) (x y : Lattice) :
    arrowCovariance balancedDiagonalModel.π i j x y = if i = j then 1 else -1 := by
  have hm (k : Axis) (z : Lattice) : Measurable fun ω : Environment => (arrow k ω z : ℝ) :=
    Int.cast_continuous.measurable.comp (measurable_arrow k z)
  have hprod : StronglyMeasurable fun ω : Environment =>
      (arrow i ω x : ℝ) * (arrow j ω y : ℝ) :=
    ((hm i x).mul (hm j y)).stronglyMeasurable
  change (∫ ω, (arrow i ω x : ℝ) * (arrow j ω y : ℝ) ∂balancedDiagonalLaw) = _
  rw [integral_balancedDiagonalLaw _ hprod]
  fin_cases i <;> fin_cases j <;>
    norm_num [diagonalEnvironment, SquareIce.arrowOfHeight,
      SquareIce.diagonalHeight, SquareIce.reverse, arrow, arrow_reverse]

/-- The density used below is uniformly bounded by one in every realization. -/
theorem norm_arrow_le_one_persistentObstruction (i : Axis) (ω : Environment) (x : Lattice) :
    ‖(arrow i ω x : ℝ)‖ ≤ 1 := by
  rcases arrow_pm i ω x with h | h <;> simp [h]

/-- A persistent occupation with a fixed arrow density. Its clock path holds
that observable constant; it is deliberately not the tiled quenched skeleton. -/
def persistentArrowCurrentIntegral (i : Axis) (T : ℝ) (ω : Environment) : ℝ :=
  ∫ _u : ℝ, (arrow i ω 0 : ℝ) ∂(volume.restrict (Set.Ioc 0 T))

/-- Exact evaluation of the persistent occupation, including the unfinished interval. -/
theorem persistentArrowCurrentIntegral_eq (i : Axis) (T : ℝ) (ω : Environment) :
    persistentArrowCurrentIntegral i T ω = max T 0 * (arrow i ω 0 : ℝ) := by
  simp only [persistentArrowCurrentIntegral, integral_const,
    measureReal_restrict_apply_univ, Real.volume_real_Ioc, sub_zero, smul_eq_mul]

/-- The persistent occupation itself is centred at every horizon. -/
theorem integral_persistentArrowCurrentIntegral_eq_zero (i : Axis) (T : ℝ) :
    (∫ ω, persistentArrowCurrentIntegral i T ω ∂balancedDiagonalModel.π) = 0 := by
  calc
    (∫ ω, persistentArrowCurrentIntegral i T ω ∂balancedDiagonalModel.π) =
        ∫ ω, max T 0 * (arrow i ω 0 : ℝ) ∂balancedDiagonalModel.π := by
      apply integral_congr_ae
      filter_upwards [] with ω
      exact persistentArrowCurrentIntegral_eq i T ω
    _ = max T 0 * ∫ ω, (arrow i ω 0 : ℝ) ∂balancedDiagonalModel.π :=
      integral_const_mul _ _
    _ = 0 := by
      change max T 0 * (∫ ω, (arrow i ω 0 : ℝ) ∂balancedDiagonalLaw) = 0
      rw [integral_arrow_balancedDiagonalLaw_eq_zero, mul_zero]

/-- The persistent terminal second moment is exactly quadratic in the horizon. -/
theorem integral_persistentArrowCurrentIntegral_sq (i : Axis) (T : ℝ) :
    (∫ ω, (persistentArrowCurrentIntegral i T ω) ^ 2 ∂balancedDiagonalModel.π) =
      (max T 0) ^ 2 := by
  have hm (k : Axis) (z : Lattice) : Measurable fun ω : Environment => (arrow k ω z : ℝ) :=
    Int.cast_continuous.measurable.comp (measurable_arrow k z)
  have hprod : StronglyMeasurable fun ω : Environment =>
      (arrow i ω 0 : ℝ) * (arrow i ω 0 : ℝ) :=
    ((hm i 0).mul (hm i 0)).stronglyMeasurable
  have hsecond : (∫ ω, (arrow i ω 0 : ℝ) * (arrow i ω 0 : ℝ)
      ∂balancedDiagonalModel.π) = 1 := by
    change (∫ ω, (arrow i ω 0 : ℝ) * (arrow i ω 0 : ℝ) ∂balancedDiagonalLaw) = 1
    rw [integral_balancedDiagonalLaw _ hprod]
    fin_cases i <;>
      norm_num [diagonalEnvironment, SquareIce.arrowOfHeight,
        SquareIce.diagonalHeight, SquareIce.reverse, arrow, arrow_reverse]
  calc
    (∫ ω, (persistentArrowCurrentIntegral i T ω) ^ 2 ∂balancedDiagonalModel.π) =
        ∫ ω, (max T 0) ^ 2 * ((arrow i ω 0 : ℝ) * (arrow i ω 0 : ℝ))
          ∂balancedDiagonalModel.π := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [persistentArrowCurrentIntegral_eq]
      ring
    _ = (max T 0) ^ 2 * ∫ ω, (arrow i ω 0 : ℝ) * (arrow i ω 0 : ℝ)
          ∂balancedDiagonalModel.π := integral_const_mul _ _
    _ = (max T 0) ^ 2 := by rw [hsecond, mul_one]

/-- Dyadic form of the exact quadratic moment with the `hcur` horizon `2^n*m`. -/
theorem integral_persistentArrowCurrentIntegral_dyadic_sq (i : Axis)
    (n : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    (∫ ω, (persistentArrowCurrentIntegral i ((2 : ℝ) ^ n * m) ω) ^ 2
      ∂balancedDiagonalModel.π) = ((2 : ℝ) ^ n * m) ^ 2 := by
  rw [integral_persistentArrowCurrentIntegral_sq]
  congr 1
  exact max_eq_left (mul_nonneg (by positivity) hm)

/-- No single constant gives the linear `hcur` inequality for this persistent
family, even with `m=1` and unit radius/cell factors. -/
theorem no_universal_linear_horizon_persistent :
    ¬ ∃ C : ℝ, ∀ n : ℕ,
      (∫ ω, (persistentArrowCurrentIntegral 0 ((2 : ℝ) ^ n) ω) ^ 2
        ∂balancedDiagonalModel.π) ≤
        C * ((2 : ℝ) ^ n * (1 : ℝ)) * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 8 := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have hb := hC n
  rw [integral_persistentArrowCurrentIntegral_sq,
    max_eq_left (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)] at hb
  norm_num at hb
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  nlinarith

/-- The same obstruction at arbitrary positive `m`. The displayed right side
is literally the linear `hcur` normalizer with `r=sCell=1`. -/
theorem no_universal_linear_horizon_persistent_of_pos {m : ℝ} (hm : 0 < m) :
    ¬ ∃ C : ℝ, ∀ n : ℕ,
      (∫ ω, (persistentArrowCurrentIntegral 0 ((2 : ℝ) ^ n * m) ω) ^ 2
        ∂balancedDiagonalModel.π) ≤
        C * ((2 : ℝ) ^ n * m) * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 8 := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / m) (by norm_num : (1 : ℝ) < 2)
  have hCm : C < (2 : ℝ) ^ n * m := (div_lt_iff₀ hm).mp hn
  have hb := hC n
  rw [integral_persistentArrowCurrentIntegral_dyadic_sq 0 n hm.le] at hb
  norm_num at hb
  have hp : (0 : ℝ) < (2 : ℝ) ^ n * m := mul_pos (by positivity) hm
  nlinarith

end
end SquareIce.FullPlaneWalk.TiledCorrectorQcurPersistenceObstruction
