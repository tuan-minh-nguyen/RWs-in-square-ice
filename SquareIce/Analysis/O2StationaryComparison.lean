import SquareIce.Analysis.O2LowFrequency

/-!
# O2: stationary comparison at the actual finite exponent (celproj)

We use the massive Hodge identity as an algebraic identity on the augmented
action at each exponent. The curl corrector needs no new singular multiplier.
The real L2 identification and the cutoff moment estimates are separate
consumers. Pending elaboration and axiom audit.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2StationaryComparison

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2LowFrequency
open InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.MassiveHeat

noncomputable section

variable (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The ordinary difference on the actual augmented Lp space. -/
def differenceLp (a : Lattice) : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) :=
  (translateLp D p a).toContinuousLinearMap - ContinuousLinearMap.id ℂ _

@[simp] theorem differenceLp_apply (a : Lattice) (u : Lp ℂ p (law D)) :
    differenceLp D p a u = translateLp D p a u - u := rfl

theorem translate_walkResolvent_comm {μ : ℝ} (hμ : 0 < μ) (a : Lattice)
    (u : Lp ℂ p (law D)) :
    translateLp D p a (walkResolvent D p μ u) =
      walkResolvent D p μ (translateLp D p a u) := by
  have h := congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L u)
    (convolutionOperator_comp_translate_comm D p a (summable_complexWalkKernel hμ))
  exact h.symm

theorem differenceLp_walkResolvent_comm {μ : ℝ} (hμ : 0 < μ) (a : Lattice)
    (u : Lp ℂ p (law D)) :
    differenceLp D p a (walkResolvent D p μ u) =
      walkResolvent D p μ (differenceLp D p a u) := by
  simp only [differenceLp_apply, map_sub, translate_walkResolvent_comm D p hμ]

/-- All translated differences commute on the original carrier. -/
theorem differenceLp_comm (a b : Lattice) (u : Lp ℂ p (law D)) :
    differenceLp D p a (differenceLp D p b u) =
      differenceLp D p b (differenceLp D p a u) := by
  simp only [differenceLp_apply, map_sub, ← translateLp_add]
  rw [add_comm a b]
  abel

/-- The literal Dirichlet operator is the sum of the two difference squares. -/
theorem phaseDirichlet_eq_differenceLp (u : Lp ℂ p (law D)) :
    phaseDirichlet D p u =
      differenceLp D p (step 0) (differenceLp D p (-step 0) u) +
        differenceLp D p (step 1) (differenceLp D p (-step 1) u) := by
  simp only [phaseDirichlet, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, differenceLp_apply, map_sub,
    ← translateLp_add, neg_add_cancel, translateLp_zero]
  module

/-- The two rows of the massive Hodge identity at an arbitrary exponent.
The two input components are arbitrary Lp observables. -/
theorem massive_hodge_rows {μ : ℝ} (hμ : 0 < μ)
    (Y₀ Y₁ : Lp ℂ p (law D)) :
    let f := differenceLp D p (-step 0) Y₀ + differenceLp D p (-step 1) Y₁
    let g := -differenceLp D p (step 1) Y₀ + differenceLp D p (step 0) Y₁
    let u := walkResolvent D p μ f
    let w := walkResolvent D p μ g
    differenceLp D p (step 0) u - differenceLp D p (-step 1) w =
        Y₀ - (μ : ℂ) • walkResolvent D p μ Y₀ ∧
      differenceLp D p (step 1) u + differenceLp D p (-step 0) w =
        Y₁ - (μ : ℂ) • walkResolvent D p μ Y₁ := by
  dsimp only
  have hres (Y : Lp ℂ p (law D)) :
      walkResolvent D p μ (phaseDirichlet D p Y) =
        Y - (μ : ℂ) • walkResolvent D p μ Y := by
    have h := walkResolvent_phaseMassiveOperator_apply D p hμ Y
    simp only [phaseMassiveOperator, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul] at h
    exact eq_sub_of_add_eq (by simpa only [add_comm] using h)
  constructor
  · rw [differenceLp_walkResolvent_comm D p hμ,
      differenceLp_walkResolvent_comm D p hμ, ← map_sub, ← hres]
    congr 1
    simp only [map_add, map_neg, phaseDirichlet_eq_differenceLp]
    rw [differenceLp_comm D p (step 0) (-step 1) Y₁,
      differenceLp_comm D p (-step 1) (step 1) Y₀]
    abel
  · rw [differenceLp_walkResolvent_comm D p hμ,
      differenceLp_walkResolvent_comm D p hμ, ← map_add, ← hres]
    congr 1
    simp only [map_add, map_neg, phaseDirichlet_eq_differenceLp]
    rw [differenceLp_comm D p (step 1) (-step 0) Y₀,
      differenceLp_comm D p (-step 0) (step 0) Y₁]
    abel

/-- The mass residual is contractive at every exponent used in celproj. -/
theorem norm_mass_walkResolvent_le {μ : ℝ} (hμ : 0 < μ)
    (Y : Lp ℂ p (law D)) :
    ‖(μ : ℂ) • walkResolvent D p μ Y‖ ≤ ‖Y‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]
  calc
    _ ≤ μ * (μ⁻¹ * ‖Y‖) :=
      mul_le_mul_of_nonneg_left (norm_walkResolvent_apply_le_inv hμ D p Y) hμ.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]

/-- The curl source is a centred first difference, hence its resolvent
is controlled by the first-difference heat estimate. -/
theorem norm_centeredCorrector_le {μ : ℝ} (hμ : 0 < μ)
    (i : Fin 2) (ψ : Lp ℂ p (law D)) :
    ‖walkResolvent D p μ (translateLp D p (step i) ψ -
        translateLp D p (-step i) ψ)‖ ≤
      8 * Real.sqrt (Real.pi / μ) * ‖ψ‖ := by
  let v := walkResolvent D p μ ψ
  have hneg : ‖translateLp D p (-step i) v - v‖ ≤
      4 * Real.sqrt (Real.pi / μ) * ‖ψ‖ := by
    fin_cases i
    · exact norm_translate_sub_walkResolvent_le D p hμ CardinalDirection.east ψ
    · exact norm_translate_sub_walkResolvent_le D p hμ CardinalDirection.north ψ
  have hpos := norm_forwardDifference_walkResolvent_le D p hμ i ψ
  rw [map_sub, ← translate_walkResolvent_comm D p hμ,
    ← translate_walkResolvent_comm D p hμ]
  change ‖translateLp D p (step i) v - translateLp D p (-step i) v‖ ≤ _
  rw [show translateLp D p (step i) v - translateLp D p (-step i) v =
    (translateLp D p (step i) v - v) - (translateLp D p (-step i) v - v) by abel]
  exact (norm_sub_le _ _).trans (by linarith only [hpos,hneg])

/-- For both curl rows the Hodge identity and the mass contraction give
a bound in terms of the input current and the forward corrector.
No assumption about independence, periodicity or spectral gaps is used. -/
theorem norm_curl_rows_le {μ : ℝ} (hμ : 0 < μ)
    (Y₀ Y₁ : Lp ℂ p (law D)) :
    let u := walkResolvent D p μ
      (differenceLp D p (-step 0) Y₀ + differenceLp D p (-step 1) Y₁)
    let w := walkResolvent D p μ
      (-differenceLp D p (step 1) Y₀ + differenceLp D p (step 0) Y₁)
    ‖differenceLp D p (-step 1) w‖ ≤ 2 * ‖Y₀‖ + ‖differenceLp D p (step 0) u‖ ∧
      ‖differenceLp D p (-step 0) w‖ ≤ 2 * ‖Y₁‖ + ‖differenceLp D p (step 1) u‖ := by
  dsimp only
  let u := walkResolvent D p μ
    (differenceLp D p (-step 0) Y₀ + differenceLp D p (-step 1) Y₁)
  let w := walkResolvent D p μ
    (-differenceLp D p (step 1) Y₀ + differenceLp D p (step 0) Y₁)
  obtain ⟨h0,h1⟩ := massive_hodge_rows D p hμ Y₀ Y₁
  change differenceLp D p (step 0) u - differenceLp D p (-step 1) w =
    Y₀ - (μ : ℂ) • walkResolvent D p μ Y₀ at h0
  change differenceLp D p (step 1) u + differenceLp D p (-step 0) w =
    Y₁ - (μ : ℂ) • walkResolvent D p μ Y₁ at h1
  change ‖differenceLp D p (-step 1) w‖ ≤ _ ∧ ‖differenceLp D p (-step 0) w‖ ≤ _
  have e0 : differenceLp D p (-step 1) w =
    differenceLp D p (step 0) u - (Y₀ - (μ : ℂ) • walkResolvent D p μ Y₀) := by
    rw [← h0]
    abel
  have e1 : differenceLp D p (-step 0) w =
    (Y₁ - (μ : ℂ) • walkResolvent D p μ Y₁) - differenceLp D p (step 1) u := by
    rw [← h1]
    abel
  have hm0 := norm_mass_walkResolvent_le D p hμ Y₀
  have hm1 := norm_mass_walkResolvent_le D p hμ Y₁
  rw [e0,e1]
  constructor
  · exact (norm_sub_le _ _).trans (by
      linarith only [norm_sub_le Y₀ ((μ : ℂ) • walkResolvent D p μ Y₀),hm0])
  · exact (norm_sub_le _ _).trans (by
      linarith only [norm_sub_le Y₁ ((μ : ℂ) • walkResolvent D p μ Y₁),hm1])

/-- Literal stream current rows at the finite exponent. The constants a,b
are the two entries of the constant vector in celhodge. -/
def currentRowZero (ψ : Lp ℂ p (law D)) (b : ℂ) : Lp ℂ p (law D) :=
  b • (-ψ - translateLp D p (-step 1) ψ)

def currentRowOne (ψ : Lp ℂ p (law D)) (a : ℂ) : Lp ℂ p (law D) :=
  a • (ψ + translateLp D p (-step 0) ψ)

/-- Exact forward source on the two current rows. -/
theorem forwardSource_currentRows (ψ : Lp ℂ p (law D)) (a b : ℂ) :
    differenceLp D p (-step 0) (currentRowZero D p ψ b) +
      differenceLp D p (-step 1) (currentRowOne D p ψ a) =
        a • phaseForcingOne D p ψ + b • phaseForcingTwo D p ψ := by
  simp only [currentRowZero, currentRowOne, map_smul, differenceLp_apply,
    map_sub, map_add, map_neg, ← translateLp_add, phaseForcingOne, phaseForcingTwo,
    sub_apply, add_apply, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  rw [show -step 0 + -step 1 = -(step 0 + step 1) by abel,
    show -step 1 + -step 0 = -(step 0 + step 1) by abel]
  module

/-- Exact centred source of the curl corrector at the same exponent. -/
theorem curlSource_currentRows (ψ : Lp ℂ p (law D)) (a b : ℂ) :
    -differenceLp D p (step 1) (currentRowZero D p ψ b) +
      differenceLp D p (step 0) (currentRowOne D p ψ a) =
        a • (translateLp D p (step 0) ψ - translateLp D p (-step 0) ψ) +
        b • (translateLp D p (step 1) ψ - translateLp D p (-step 1) ψ) := by
  simp only [currentRowZero, currentRowOne, map_smul, differenceLp_apply,
    map_sub, map_add, map_neg, ← translateLp_add, neg_add_cancel, translateLp_zero]
  module

/-- Positive-mass comparison potentials in celproj, with the sign of v
included here. Both are literal resolvents on the augmented Lp space. -/
def comparisonV (μ : ℝ) (ψ : Lp ℂ p (law D)) (a b : ℂ) : Lp ℂ p (law D) :=
  -walkResolvent D p μ
    (a • phaseForcingOne D p ψ + b • phaseForcingTwo D p ψ)

def comparisonW (μ : ℝ) (ψ : Lp ℂ p (law D)) (a b : ℂ) : Lp ℂ p (law D) :=
  walkResolvent D p μ
    (a • (translateLp D p (step 0) ψ - translateLp D p (-step 0) ψ) +
     b • (translateLp D p (step 1) ψ - translateLp D p (-step 1) ψ))

theorem norm_currentRowZero_le (ψ : Lp ℂ p (law D)) (b : ℂ) :
    ‖currentRowZero D p ψ b‖ ≤ 2 * ‖b‖ * ‖ψ‖ := by
  rw [currentRowZero, norm_smul]
  calc
    _ ≤ ‖b‖ * (‖-ψ‖ + ‖translateLp D p (-step 1) ψ‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ = _ := by rw [norm_neg,norm_translateLp]; ring

theorem norm_currentRowOne_le (ψ : Lp ℂ p (law D)) (a : ℂ) :
    ‖currentRowOne D p ψ a‖ ≤ 2 * ‖a‖ * ‖ψ‖ := by
  rw [currentRowOne, norm_smul]
  calc
    _ ≤ ‖a‖ * (‖ψ‖ + ‖translateLp D p (-step 0) ψ‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = _ := by rw [norm_translateLp]; ring

/-- The scalar comparison bounds, before substituting the cutoff moments. -/
theorem norm_comparisonV_le {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ p (law D)) (a b : ℂ) :
    ‖comparisonV D p μ ψ a b‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ * (‖a‖ + ‖b‖) := by
  rw [comparisonV, norm_neg, map_add, map_smul, map_smul]
  change ‖a • streamCorrectorOne D p μ ψ + b • streamCorrectorTwo D p μ ψ‖ ≤ _
  calc
    _ ≤ ‖a • streamCorrectorOne D p μ ψ‖ + ‖b • streamCorrectorTwo D p μ ψ‖ :=
      norm_add_le _ _
    _ ≤ ‖a‖ * ((8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖) +
        ‖b‖ * ((8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖) := by
      simp only [norm_smul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (norm_streamCorrectorOne_le D p hμ ψ) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_streamCorrectorTwo_le D p hμ ψ) (norm_nonneg _))
    _ = _ := by ring

theorem norm_comparisonW_le {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ p (law D)) (a b : ℂ) :
    ‖comparisonW D p μ ψ a b‖ ≤
      8 * Real.sqrt (Real.pi / μ) * ‖ψ‖ * (‖a‖ + ‖b‖) := by
  rw [comparisonW, map_add, map_smul, map_smul]
  calc
    _ ≤ ‖a • walkResolvent D p μ
        (translateLp D p (step 0) ψ - translateLp D p (-step 0) ψ)‖ +
        ‖b • walkResolvent D p μ
        (translateLp D p (step 1) ψ - translateLp D p (-step 1) ψ)‖ := norm_add_le _ _
    _ ≤ ‖a‖ * (8 * Real.sqrt (Real.pi / μ) * ‖ψ‖) +
        ‖b‖ * (8 * Real.sqrt (Real.pi / μ) * ‖ψ‖) := by
      simp only [norm_smul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (norm_centeredCorrector_le D p hμ 0 ψ) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_centeredCorrector_le D p hμ 1 ψ) (norm_nonneg _))
    _ = _ := by ring

/-- Every comparison operator commutes with an arbitrary translated
difference. The derivative estimate is therefore the same norm estimate
applied to the difference of the original stream. -/
theorem differenceLp_comparisonV_comm {μ : ℝ} (hμ : 0 < μ)
    (z : Lattice) (ψ : Lp ℂ p (law D)) (a b : ℂ) :
    differenceLp D p z (comparisonV D p μ ψ a b) =
      comparisonV D p μ (differenceLp D p z ψ) a b := by
  have htrans (x : Lattice) (u : Lp ℂ p (law D)) :
      differenceLp D p z (translateLp D p x u) =
        translateLp D p x (differenceLp D p z u) := by
    simp only [differenceLp_apply, map_sub, ← translateLp_add]
    rw [add_comm x z]
  simp only [comparisonV, map_neg, differenceLp_walkResolvent_comm D p hμ,
    map_add, map_smul, phaseForcingOne, phaseForcingTwo, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap,
    map_sub, htrans]

theorem differenceLp_comparisonW_comm {μ : ℝ} (hμ : 0 < μ)
    (z : Lattice) (ψ : Lp ℂ p (law D)) (a b : ℂ) :
    differenceLp D p z (comparisonW D p μ ψ a b) =
      comparisonW D p μ (differenceLp D p z ψ) a b := by
  have htrans (x : Lattice) (u : Lp ℂ p (law D)) :
      differenceLp D p z (translateLp D p x u) =
        translateLp D p x (differenceLp D p z u) := by
    simp only [differenceLp_apply, map_sub, ← translateLp_add]
    rw [add_comm x z]
  simp only [comparisonW, differenceLp_walkResolvent_comm D p hμ,
    map_add, map_smul, map_sub, htrans]

end

section

variable (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]

/-- The ordinary gradient bound, using the already established uniform
four-face multiplier and the exact two-row identification. -/
theorem norm_difference_comparisonV_le (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ p (law D)) (a b : ℂ) (i : Fin 2) :
    ‖differenceLp D p (step i) (comparisonV D p μ ψ a b)‖ ≤
      ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
        streamGradientMassUniformConstant p * ‖ψ‖ * (‖a‖ + ‖b‖) := by
  rw [comparisonV, map_neg, norm_neg, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  change ‖a • differenceLp D p (step i) (streamCorrectorOne D p μ ψ) +
    b • differenceLp D p (step i) (streamCorrectorTwo D p μ ψ)‖ ≤ _
  have h₁ := (norm_forwardDifference_streamCorrectorOne_le_min D p hp hμ ψ i).trans (min_le_left _ _)
  have h₂ := (norm_forwardDifference_streamCorrectorTwo_le_min D p hp hμ ψ i).trans (min_le_left _ _)
  calc
    _ ≤ ‖a • differenceLp D p (step i) (streamCorrectorOne D p μ ψ)‖ +
        ‖b • differenceLp D p (step i) (streamCorrectorTwo D p μ ψ)‖ := norm_add_le _ _
    _ ≤ ‖a‖ * (‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
        (streamGradientMassUniformConstant p * ‖ψ‖)) +
        ‖b‖ * (‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
        (streamGradientMassUniformConstant p * ‖ψ‖)) := by
      simp only [norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
        (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
    _ = _ := by ring

/-- The two backward curl differences, in the same stationary norm. -/
theorem norm_difference_comparisonW_le (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ p (law D)) (a b : ℂ) (i : Fin 2) :
    ‖differenceLp D p (-step i) (comparisonW D p μ ψ a b)‖ ≤
      (4 + ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
        streamGradientMassUniformConstant p) * ‖ψ‖ * (‖a‖ + ‖b‖) := by
  have h := norm_curl_rows_le D p hμ (currentRowZero D p ψ b) (currentRowOne D p ψ a)
  dsimp only at h
  rw [forwardSource_currentRows, curlSource_currentRows] at h
  have h₀ := norm_difference_comparisonV_le D p hp hμ ψ a b 0
  have h₁ := norm_difference_comparisonV_le D p hp hμ ψ a b 1
  simp only [comparisonV, map_neg, norm_neg] at h₀ h₁
  fin_cases i
  · apply h.2.trans
    have hr := norm_currentRowOne_le D p ψ a
    have hpos : 0 ≤ 4 * ‖ψ‖ * ‖b‖ := by positivity
    nlinarith only [hr,h₁,hpos]
  · apply h.1.trans
    have hr := norm_currentRowZero_le D p ψ b
    have hpos : 0 ≤ 4 * ‖ψ‖ * ‖a‖ := by positivity
    nlinarith only [hr,h₀,hpos]

/-- The two second-difference estimates, with no loss of a power of mass.
The actual regularized-cutoff derivative bounds can be substituted directly. -/
theorem norm_secondDifference_comparison_le (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ p (law D)) (a b : ℂ) (i : Fin 2) (z : Lattice) :
    ‖differenceLp D p z (differenceLp D p (step i) (comparisonV D p μ ψ a b))‖ ≤
      ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant p *
        ‖differenceLp D p z ψ‖ * (‖a‖ + ‖b‖) ∧
    ‖differenceLp D p z (differenceLp D p (-step i) (comparisonW D p μ ψ a b))‖ ≤
      (4 + ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant p) *
        ‖differenceLp D p z ψ‖ * (‖a‖ + ‖b‖) := by
  constructor
  · rw [differenceLp_comm D p z (step i), differenceLp_comparisonV_comm D p hμ]
    exact norm_difference_comparisonV_le D p hp hμ _ a b i
  · rw [differenceLp_comm D p z (-step i), differenceLp_comparisonW_comm D p hμ]
    exact norm_difference_comparisonW_le D p hp hμ _ a b i


end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2StationaryComparison
