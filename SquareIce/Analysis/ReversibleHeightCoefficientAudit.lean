import SquareIce.Analysis.ReversibleResolventConvexity
import SquareIce.Analysis.ReversibleZeroModeWindow
import Mathlib.Analysis.SpecificLimits.Normed
import SquareIce.TorusLimit.HeightVariance

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.Analysis.AppendixBAudit
open SquareIce SquareIce.InfiniteVolume
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel

noncomputable section

/-- The already-present diagonal height, used only as a coefficient diagnostic. -/
def diagonalEnvironment : Environment :=
  arrowOfHeight diagonalHeight diagonalHeight_oneLipschitz

@[simp] lemma normalizedHeight_diagonalEnvironment :
    normalizedHeight diagonalEnvironment = diagonalHeight := by
  symm
  exact normalizedHeight_unique (by simp [diagonalHeight]) (arrowOfHeight_rep _ _)

@[simp] lemma translate_diagonalEnvironment (z : Lattice) :
    translate z diagonalEnvironment = diagonalEnvironment := by
  apply Environment.ext <;> funext x <;>
    simp [diagonalEnvironment, translate, arrowOfHeight, diagonalHeight]

/-- Dirac mass on the diagonal environment is a genuine stationary model. -/
def diagonalModel : StationaryModel where
  π := Measure.dirac diagonalEnvironment
  probability := inferInstance
  stationary z := by
    refine ⟨measurable_translate z, ?_⟩
    rw [Measure.map_dirac' (measurable_translate z), translate_diagonalEnvironment]

lemma diagonalModel_pi : diagonalModel.π = Measure.dirac diagonalEnvironment := rfl

lemma normalizedHeight_at_diagonal (x : Lattice) :
    normalizedHeight diagonalEnvironment x = x.1 + x.2 := by
  rw [normalizedHeight_diagonalEnvironment]
  rfl

lemma diagonal_secondMoment (z : Lattice) :
    heightSecondMoment diagonalModel.π z 0 =
      ((z.1 + z.2 : ℤ) : ℝ) ^ 2 := by
  rw [heightSecondMoment, diagonalModel_pi,
    integral_dirac' _ _ (continuous_heightSecondFunction z 0).measurable.stronglyMeasurable]
  simp [heightSecondFunction, heightDifferenceFunction, diagonalHeight]

lemma diagonal_phi_zero : diagonalModel.phi 0 = diagonalModel.one := by
  apply Lp.ext
  change _ =ᵐ[Measure.dirac diagonalEnvironment] _
  filter_upwards [diagonalModel.coeFn_phi 0,
    ae_eq_dirac' (f := drift 0) (measurable_drift 0),
    diagonalModel.coeFn_one] with ω hφ hdrift hone
  rw [hφ, hdrift, hone]
  norm_num [drift, diagonalEnvironment, arrowOfHeight, arrow, diagonalHeight]

lemma diagonal_phi_one : diagonalModel.phi 1 = -diagonalModel.one := by
  apply Lp.ext
  change _ =ᵐ[Measure.dirac diagonalEnvironment] _
  filter_upwards [diagonalModel.coeFn_phi 1,
    ae_eq_dirac' (f := drift 1) (measurable_drift 1),
    diagonalModel.coeFn_one, Lp.coeFn_neg diagonalModel.one] with ω hφ hdrift hone hneg
  rw [hφ, hdrift, hneg]
  simp only [Function.const_apply, Pi.neg_apply, hone]
  norm_num [drift, diagonalEnvironment, arrowOfHeight, arrow, diagonalHeight]

lemma diagonal_reversibleEnergy_zero {lambda : ℝ} (hlambda : 0 < lambda) :
    diagonalModel.dissipativeSkewPair.hMinusEnergy hlambda (diagonalModel.phi 0) =
      lambda⁻¹ := by
  rw [diagonal_phi_zero]
  exact ZeroModeWindow.hMinusEnergy_one diagonalModel hlambda

lemma diagonal_reversibleEnergy_one {lambda : ℝ} (hlambda : 0 < lambda) :
    diagonalModel.dissipativeSkewPair.hMinusEnergy hlambda (diagonalModel.phi 1) =
      lambda⁻¹ := by
  rw [diagonal_phi_one]
  have h := diagonalModel.dissipativeSkewPair.hMinusEnergy_real_smul
    hlambda (-1) diagonalModel.one
  norm_num at h
  rw [h]
  exact ZeroModeWindow.hMinusEnergy_one diagonalModel hlambda

/-- The canonical backward height increment `b_j = h(0) - h(-e_j)`. -/
def heightBackIncrement (j : Axis) (ω : Environment) : ℂ :=
  ((normalizedHeight ω 0 - normalizedHeight ω (-step j) : ℤ) : ℂ)

lemma measurable_heightBackIncrement (j : Axis) : Measurable (heightBackIncrement j) := by
  exact Int.cast_continuous.measurable.comp
    ((continuous_normalizedHeight_int 0).sub
      (continuous_normalizedHeight_int (-step j))).measurable

lemma heightBackIncrement_zero (ω : Environment) :
    heightBackIncrement 0 ω = -(arrow 1 ω 0 : ℂ) := by
  have h := (normalizedHeight_rep ω 0).2
  change ((normalizedHeight ω 0 - normalizedHeight ω (-(1, 0)) : ℤ) : ℂ) = _
  have hb : normalizedHeight ω 0 - normalizedHeight ω (-(1, 0)) = -ω.omega2 0 := by
    have hp : (0 : Lattice) - (1, 0) = -(1, 0) := by abel
    rw [← hp]
    change normalizedHeight ω 0 - normalizedHeight ω (0 - (1, 0)) = _
    linarith
  rw [hb]
  simp only [arrow_one, Int.cast_neg]

lemma heightBackIncrement_one (ω : Environment) :
    heightBackIncrement 1 ω = (arrow 0 ω 0 : ℂ) := by
  have h := (normalizedHeight_rep ω 0).1
  change ((normalizedHeight ω 0 - normalizedHeight ω (-(0, 1)) : ℤ) : ℂ) = _
  have hb : normalizedHeight ω 0 - normalizedHeight ω (-(0, 1)) = ω.omega1 0 := by
    have hp : (0 : Lattice) - (0, 1) = -(0, 1) := by abel
    rw [← hp]
    exact h.symm
  rw [hb]
  rfl

lemma norm_heightBackIncrement (j : Axis) (ω : Environment) :
    ‖heightBackIncrement j ω‖ ≤ 1 := by
  fin_cases j
  · change ‖heightBackIncrement 0 ω‖ ≤ 1
    rw [heightBackIncrement_zero]
    rcases ω.omega2_pm 0 with h | h <;> simp [h]
  · change ‖heightBackIncrement 1 ω‖ ≤ 1
    rw [heightBackIncrement_one]
    rcases ω.omega1_pm 0 with h | h <;> simp [h]

/-- The backward height increment as an actual `L²` observable. -/
noncomputable def heightBack (D : StationaryModel) (j : Axis) : D.H :=
  D.boundedLp 2 (measurable_heightBackIncrement j) 1 (norm_heightBackIncrement j)

lemma coeFn_heightBack (D : StationaryModel) (j : Axis) :
    heightBack D j =ᵐ[D.π] heightBackIncrement j :=
  D.coeFn_boundedLp 2 (measurable_heightBackIncrement j) 1 (norm_heightBackIncrement j)

lemma heightBackIncrement_at_diagonal (j : Axis) :
    heightBackIncrement j diagonalEnvironment = 1 := by
  fin_cases j
  · change heightBackIncrement 0 diagonalEnvironment = 1
    rw [heightBackIncrement_zero]
    norm_num [diagonalEnvironment, arrowOfHeight, arrow, diagonalHeight]
  · change heightBackIncrement 1 diagonalEnvironment = 1
    rw [heightBackIncrement_one]
    norm_num [diagonalEnvironment, arrowOfHeight, arrow, diagonalHeight]

lemma diagonal_heightBack (j : Axis) : heightBack diagonalModel j = diagonalModel.one := by
  apply Lp.ext
  change _ =ᵐ[Measure.dirac diagonalEnvironment] _
  filter_upwards [coeFn_heightBack diagonalModel j,
    ae_eq_dirac' (f := heightBackIncrement j) (measurable_heightBackIncrement j),
    diagonalModel.coeFn_one] with ω hb hbconst hone
  rw [hb, hbconst, hone]
  exact heightBackIncrement_at_diagonal j

lemma diagonal_correction_zero {lambda : ℝ} (hlambda : 0 < lambda) (i j : Axis) :
    diagonalModel.dissipativeSkewPair.hMinusEnergy hlambda
      (heightBack diagonalModel j - diagonalModel.translateL (-step i)
        (heightBack diagonalModel j)) = 0 := by
  rw [diagonal_heightBack, translateL_one, sub_self]
  simp [DissipativeSkewPair.hMinusEnergy]

lemma diagonal_two_corrections_zero {lambda : ℝ} (hlambda : 0 < lambda) :
    (1 / 4 : ℝ) * (diagonalModel.dissipativeSkewPair.hMinusEnergy hlambda
        (heightBack diagonalModel 1 - diagonalModel.translateL (-step 0)
          (heightBack diagonalModel 1)) +
      diagonalModel.dissipativeSkewPair.hMinusEnergy hlambda
        (heightBack diagonalModel 0 - diagonalModel.translateL (-step 1)
          (heightBack diagonalModel 0))) = 0 := by
  rw [diagonal_correction_zero hlambda, diagonal_correction_zero hlambda]
  norm_num

lemma diagonal_heightSecondMoment_zero :
    heightSecondMoment diagonalModel.π 0 0 = 0 := by
  rw [diagonal_secondMoment]
  norm_num

/-- The flat-height second moment has unit lattice Laplacian `(P_lat-I)V`.
Consequently its simple-walk expectation satisfies `A_(n+1)-A_n = 1`; with
`A_0 = 0` this is the sequence `A_n = n` used below. -/
lemma diagonal_heightSecondMoment_laplacian (z : Lattice) :
    (1 / 4 : ℝ) * ∑ j : Axis,
        (heightSecondMoment diagonalModel.π (z + step j) 0 +
          heightSecondMoment diagonalModel.π (z - step j) 0) -
      heightSecondMoment diagonalModel.π z 0 = 1 := by
  simp [Fin.sum_univ_two, step, diagonal_secondMoment]
  ring

/-- The geometric-time value for the diagonal height's simple-walk moment
`A_n = n`, evaluated without an independence premise. -/
lemma diagonal_geometricHeightMoment {lambda : ℝ} (hlambda : 0 < lambda) :
    let r : ℝ := 2 / (lambda + 2)
    (1 - r) * ∑' n : ℕ, r ^ n * (n : ℝ) = 2 * lambda⁻¹ := by
  let r : ℝ := 2 / (lambda + 2)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    rw [div_lt_one (by linarith)]
    linarith
  have hrnorm : ‖r‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  dsimp only
  change (1 - r) * ∑' n : ℕ, r ^ n * (n : ℝ) = _
  rw [show (∑' n : ℕ, r ^ n * (n : ℝ)) = ∑' n : ℕ, (n : ℝ) * r ^ n by
    apply tsum_congr; intro n; ring]
  rw [tsum_coe_mul_geometric_of_norm_lt_one hrnorm]
  have hr : 1 - r = lambda / (lambda + 2) := by
    dsimp [r]
    field_simp
    ring
  rw [hr]
  dsimp [r]
  field_simp [ne_of_gt hlambda]

lemma diagonal_two_reversibleEnergies {lambda : ℝ} (hlambda : 0 < lambda) :
    diagonalModel.dissipativeSkewPair.hMinusEnergy hlambda (diagonalModel.phi 0) +
      diagonalModel.dissipativeSkewPair.hMinusEnergy hlambda (diagonalModel.phi 1) =
        2 * lambda⁻¹ := by
  rw [diagonal_reversibleEnergy_zero hlambda, diagonal_reversibleEnergy_one hlambda]
  ring

lemma diagonal_energy_geometric_agreement {lambda : ℝ} (hlambda : 0 < lambda) :
    diagonalModel.dissipativeSkewPair.hMinusEnergy hlambda (diagonalModel.phi 0) +
      diagonalModel.dissipativeSkewPair.hMinusEnergy hlambda (diagonalModel.phi 1) =
      let r : ℝ := 2 / (lambda + 2)
      (1 - r) * ∑' n : ℕ, r ^ n * (n : ℝ) := by
  rw [diagonal_two_reversibleEnergies hlambda]
  exact (diagonal_geometricHeightMoment hlambda).symm

/-- Literal two-component Appendix B coefficient check on the diagonal model.
The required `rowModel` response client is separate; this theorem is not used
as evidence for the intended nonperiodic square-ice law. -/
theorem diagonal_appendixB_coefficient_check {lambda : ℝ} (hlambda : 0 < lambda) :
    diagonalModel.dissipativeSkewPair.hMinusEnergy hlambda (diagonalModel.phi 0) +
      diagonalModel.dissipativeSkewPair.hMinusEnergy hlambda (diagonalModel.phi 1) =
      ((1 - 2 / (lambda + 2) : ℝ) * (∑' n : ℕ,
        (2 / (lambda + 2)) ^ n * (n : ℝ))) -
      (1 / 4 : ℝ) * (diagonalModel.dissipativeSkewPair.hMinusEnergy hlambda
          (heightBack diagonalModel 1 - diagonalModel.translateL (-step 0)
            (heightBack diagonalModel 1)) +
        diagonalModel.dissipativeSkewPair.hMinusEnergy hlambda
          (heightBack diagonalModel 0 - diagonalModel.translateL (-step 1)
            (heightBack diagonalModel 0))) := by
  rw [diagonal_two_corrections_zero hlambda, sub_zero]
  exact diagonal_energy_geometric_agreement hlambda

end
end SquareIce.Analysis.AppendixBAudit
