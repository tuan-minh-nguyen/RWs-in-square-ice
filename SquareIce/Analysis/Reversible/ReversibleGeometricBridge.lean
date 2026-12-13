import SquareIce.Analysis.Reversible.ReversibleSimpleWalk
import SquareIce.Analysis.Reversible.ReversibleHeightSource
import SquareIce.Analysis.Reversible.ReversibleGeometricLog

/-!
# Bridge from explicit reversible paths to the geometric stopped walk

The finite path space is `Fin n → Axis × Bool`, definitionally the same step
type as `FullPlaneWalk.Choice`.  Expectations against the recursively defined
`simpleWalkLaw` are identified with the existing normalized finite-path sums.
The geometric identity is then transported to the original physical drift.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.Analysis.ReversibleGeometricBridge

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.FullPlaneWalk
open SquareIce.Analysis.ReversibleGeometricLog
open SquareIce.Analysis.ReversibleHeightResolvent
open SquareIce.Analysis.ReversibleHeightResolvent.SimpleWalk
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight

noncomputable section

/-- The full-plane jump and the reversible finite-path step are literally the
same signed nearest-neighbor increment. -/
lemma walkStep_eq_spatialJump (d : Choice) :
    walkStep d = spatialJump d := rfl

/-- The one-step integral in the recursive PMF construction is the existing
four-direction finite-path average. -/
lemma integral_simpleStepMap (V : Lattice → ℝ) (s : Lattice) :
    (∫ z, V z ∂(simpleStepPMF.map (fun u => s + spatialJump u)).toMeasure) =
      walkStepAverage V s := by
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [simpleStepPMF, PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, walkStepAverage, ← walkStep_eq_spatialJump, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [show s + walkStep d = walkStep d + s by abel]
  norm_num

/-- A polynomially growing observable is integrable under each finite walk law. -/
lemma integrable_simpleWalkLaw_of_growth {C : ℝ} (hC : 0 ≤ C)
    {V : Lattice → ℝ} (hV : ∀ z, ‖V z‖ ≤ C * (1 + sqNorm z)) (n : ℕ) :
    Integrable V (simpleWalkLaw n).toMeasure := by
  apply integrable_pmf_of_bound (simpleWalkLaw n) V (C * (1 + (n : ℝ) ^ 2))
  intro z hz
  exact (hV z).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (sqNorm_support_simpleWalkLaw_le hz) 1) hC)

/-- Euclidean squared displacement after one signed nearest-neighbor step has
the elementary parallelogram bound. -/
lemma sqNorm_add_walkStep_le_two (d : Choice) (s : Lattice) :
    sqNorm (walkStep d + s) ≤ 2 * sqNorm s + 2 := by
  have hstep : sqNorm (walkStep d) = 1 := by
    rw [walkStep_eq_spatialJump, sqNorm_spatialJump]
  simp only [sqNorm, Prod.fst_add, Prod.snd_add, Int.cast_add] at hstep ⊢
  nlinarith [sq_nonneg (((walkStep d).1 : ℝ) - (s.1 : ℝ)),
    sq_nonneg (((walkStep d).2 : ℝ) - (s.2 : ℝ))]

/-- Finite-time PMF expectations agree with normalized finite-path
expectations.  Induction generalizes the observable and its growth constant:
the one-step average has bound `3 * C * (1 + sqNorm)`. -/
theorem integral_simpleWalkLaw_eq_walkExpectation_of_growth
    {C : ℝ} (hC : 0 ≤ C) {V : Lattice → ℝ}
    (hV : ∀ z, ‖V z‖ ≤ C * (1 + sqNorm z)) (n : ℕ) :
    (∫ z, V z ∂(simpleWalkLaw n).toMeasure) = walkExpectation V n := by
  induction n generalizing V C with
  | zero =>
      rw [simpleWalkLaw, PMF.toMeasure_pure, integral_dirac, walkExpectation_zero]
  | succ n ih =>
      have hbind := hasSum_integral_pmf_bind (simpleWalkLaw n)
        (fun s => simpleStepPMF.map (fun u => s + spatialJump u)) V
        (integrable_simpleWalkLaw_of_growth hC hV (n + 1))
      simp_rw [integral_simpleStepMap] at hbind
      have havgBound : ∀ s, ‖walkStepAverage V s‖ ≤
          (3 * C) * (1 + sqNorm s) := by
        intro s
        rw [walkStepAverage, norm_mul]
        have hquarter : ‖(1 / 4 : ℝ)‖ = 1 / 4 := by norm_num
        rw [hquarter]
        have hterm (d : Choice) : ‖V (walkStep d + s)‖ ≤
            (3 * C) * (1 + sqNorm s) := by
          calc
            ‖V (walkStep d + s)‖ ≤ C * (1 + sqNorm (walkStep d + s)) := hV _
            _ ≤ C * (1 + (2 * sqNorm s + 2)) := by
              apply mul_le_mul_of_nonneg_left _ hC
              exact add_le_add_right (sqNorm_add_walkStep_le_two d s) 1
            _ ≤ (3 * C) * (1 + sqNorm s) := by
              have hs := sqNorm_nonneg s
              nlinarith [mul_nonneg hC hs]
        calc
          (1 / 4 : ℝ) * ‖∑ d : Choice, V (walkStep d + s)‖ ≤
              (1 / 4 : ℝ) * ∑ d : Choice, ‖V (walkStep d + s)‖ := by
            gcongr
            exact norm_sum_le _ _
          _ ≤ (1 / 4 : ℝ) * ∑ _d : Choice, ((3 * C) * (1 + sqNorm s)) := by
            gcongr with d
            exact hterm d
          _ = (3 * C) * (1 + sqNorm s) := by
            simp [Fintype.card_prod, Axis]
      have havg := hasSum_pmf_integral (simpleWalkLaw n) (walkStepAverage V)
        (integrable_simpleWalkLaw_of_growth (by positivity : 0 ≤ 3 * C) havgBound n)
      have heq := hbind.unique havg
      rw [simpleWalkLaw]
      calc
        (∫ z, V z ∂((simpleWalkLaw n).bind
            (fun s => simpleStepPMF.map (fun u => s + spatialJump u))).toMeasure) =
            ∫ s, walkStepAverage V s ∂(simpleWalkLaw n).toMeasure := heq
        _ = walkExpectation (walkStepAverage V) n := ih (by positivity) havgBound
        _ = walkExpectation V (n + 1) := walkExpectation_walkStepAverage V n

/-- Every signed finite-path step is a nearest-neighbor edge. -/
lemma adjacent_walkStep (d : Choice) (z : Lattice) :
    Adjacent z (walkStep d + z) := by
  rcases d with ⟨i, b⟩
  fin_cases i
  · cases b
    · right; left
      change z = (-(1 : ℤ), 0) + z + (1, 0)
      abel
    · left
      change (1, 0) + z = z + (1, 0)
      abel
  · cases b
    · right; right; right
      change z = (0, -(1 : ℤ)) + z + (0, 1)
      abel
    · right; right; left
      change (0, 1) + z = z + (0, 1)
      abel

/-- Every finite `Axis × Bool` path is an actual nearest-neighbor path. -/
theorem walkEndpointPath {n : ℕ} (p : Fin n → Choice) :
    SimpleWalkPath n 0 (walkEndpoint p) := by
  induction n with
  | zero =>
      convert SimpleWalkPath.zero 0 using 1
      simp [walkEndpoint]
  | succ n ih =>
      rw [← Fin.cons_self_tail p, walkEndpoint_cons]
      exact SimpleWalkPath.cons (ih (Fin.tail p)) (adjacent_walkStep (p 0) _)

/-- The canonical normalized-height second moment has the exact quadratic
bound on every finite path. -/
theorem abs_V_walkEndpoint (D : StationaryModel) {n : ℕ}
    (p : Fin n → Choice) : |V D (walkEndpoint p)| ≤ (n : ℝ) ^ 2 := by
  simpa using abs_V_sub_le_sq_of_simpleWalkPath D (walkEndpointPath p)

/-- Manhattan distance squared is at most twice Euclidean displacement squared
on the integer lattice. -/
lemma l1Distance_sq_le_two_sqNorm (z : Lattice) :
    (l1Distance z 0 : ℝ) ^ 2 ≤ 2 * sqNorm z := by
  simp only [l1Distance, Prod.fst_zero, Prod.snd_zero, sub_zero, Nat.cast_add,
    Nat.cast_natAbs, Int.cast_abs, sqNorm]
  have hx : |(z.1 : ℝ)| ^ 2 = (z.1 : ℝ) ^ 2 := sq_abs _
  have hy : |(z.2 : ℝ)| ^ 2 = (z.2 : ℝ) ^ 2 := sq_abs _
  nlinarith [sq_nonneg (|(z.1 : ℝ)| - |(z.2 : ℝ)|)]

/-- The canonical height moment is globally dominated by twice the Euclidean
squared displacement; no logarithmic height law is assumed. -/
theorem abs_V_le_two_sqNorm (D : StationaryModel) (z : Lattice) :
    |V D z| ≤ 2 * sqNorm z := by
  rw [abs_of_nonneg (V_nonneg D z)]
  exact (V_le_l1Distance_sq D z).trans (l1Distance_sq_le_two_sqNorm z)

/-- The canonical height moment in the stable polynomial-growth form. -/
theorem norm_V_le_two_one_add_sqNorm (D : StationaryModel) (z : Lattice) :
    ‖V D z‖ ≤ 2 * (1 + sqNorm z) := by
  rw [Real.norm_eq_abs]
  exact (abs_V_le_two_sqNorm D z).trans (by nlinarith [sqNorm_nonneg z])

/-- The actual canonical height covariance identity in the finite-path
one-step-average notation. -/
theorem sum_re_inner_b_translate_eq_walkStepAverage (D : StationaryModel)
    (z : Lattice) :
    (∑ j : Axis, re ⟪b D j, D.translateL z (b D j)⟫_ℂ) =
      2 * (walkStepAverage (V D) z - V D z) := by
  rw [walkStepAverage_eq_axis]
  exact sum_re_inner_b_translate D z

/-- Polynomial growth yields stopped-measure integrability.  The geometric
majorant uses the already-proved exact finite-walk second moment. -/
theorem integrable_geometricStoppedWalkMeasure_of_growth
    {lambda : ℝ} (hlambda : 0 < lambda) {C : ℝ} (hC : 0 ≤ C)
    {V : Lattice → ℝ} (hV : ∀ z, ‖V z‖ ≤ C * (1 + sqNorm z)) :
    Integrable V (geometricStoppedWalkMeasure lambda) := by
  let r := reversibleGeometricRatio lambda
  have hr : ‖r‖ < 1 := norm_reversibleGeometricRatio_lt_one hlambda
  have hweight : ∀ n, 0 ≤ geometricWeight r n := fun n =>
    geometricWeight_nonneg (reversibleGeometricRatio_nonneg hlambda)
      (reversibleGeometricRatio_lt_one hlambda).le n
  have hInt : ∀ n, Integrable V (simpleWalkLaw n).toMeasure :=
    integrable_simpleWalkLaw_of_growth hC hV
  rw [geometricStoppedWalkMeasure, integrable_sum_measure_iff]
  refine ⟨fun n => (hInt n).smul_measure (by simp), ?_⟩
  have hs : Summable (fun n : ℕ => C *
      (geometricWeight r n + geometricWeight r n * (n : ℝ))) :=
    ((summable_geometricWeight hr).add (summable_geometricWeight_mul_nat hr)).mul_left C
  apply Summable.of_norm_bounded hs
  intro n
  have hmajorInt : Integrable (fun z => C * (1 + sqNorm z))
      (simpleWalkLaw n).toMeasure :=
    Integrable.const_mul ((integrable_const 1).add (integrable_simpleWalkLaw_sqNorm n)) C
  have hb : (∫ z, ‖V z‖ ∂(simpleWalkLaw n).toMeasure) ≤
      C * (1 + (n : ℝ)) := by
    calc
      (∫ z, ‖V z‖ ∂(simpleWalkLaw n).toMeasure) ≤
          ∫ z, C * (1 + sqNorm z) ∂(simpleWalkLaw n).toMeasure :=
        integral_mono (hInt n).norm hmajorInt hV
      _ = C * (1 + (n : ℝ)) := by
        rw [integral_const_mul, integral_add (integrable_const 1)
          (integrable_simpleWalkLaw_sqNorm n), simpleWalk_second_moment]
        simp
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hweight n), smul_eq_mul]
  calc
    ‖geometricWeight r n * ∫ z, ‖V z‖ ∂(simpleWalkLaw n).toMeasure‖ =
        geometricWeight r n * ∫ z, ‖V z‖ ∂(simpleWalkLaw n).toMeasure := by
      rw [norm_mul, Real.norm_of_nonneg (hweight n),
        Real.norm_of_nonneg (integral_nonneg (fun z => norm_nonneg (V z)))]
    _ ≤ geometricWeight r n * (C * (1 + (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hb (hweight n)
    _ = C * (geometricWeight r n + geometricWeight r n * (n : ℝ)) := by ring

/-- The stopped expectation is the geometric series of finite-time PMF
expectations under the stable polynomial-growth bound. -/
theorem integral_geometricStoppedWalkMeasure_eq_tsum_of_growth
    {lambda : ℝ} (hlambda : 0 < lambda) {C : ℝ} (hC : 0 ≤ C)
    {V : Lattice → ℝ} (hV : ∀ z, ‖V z‖ ≤ C * (1 + sqNorm z)) :
    (∫ z, V z ∂geometricStoppedWalkMeasure lambda) =
      ∑' n : ℕ, geometricWeight (reversibleGeometricRatio lambda) n *
        ∫ z, V z ∂(simpleWalkLaw n).toMeasure := by
  have hint := integrable_geometricStoppedWalkMeasure_of_growth hlambda hC hV
  rw [geometricStoppedWalkMeasure] at hint ⊢
  rw [integral_sum_measure hint]
  apply tsum_congr
  intro n
  rw [integral_smul_measure, ENNReal.toReal_ofReal
    (geometricWeight_nonneg (reversibleGeometricRatio_nonneg hlambda)
      (reversibleGeometricRatio_lt_one hlambda).le n), smul_eq_mul]

/-- Exact bridge from the stopped PMF mixture to the existing finite-path
geometric expectation, with all integral interchanges justified. -/
theorem integral_geometricStoppedWalkMeasure_eq_walkExpectation_of_growth
    {lambda : ℝ} (hlambda : 0 < lambda) {C : ℝ} (hC : 0 ≤ C)
    {V : Lattice → ℝ} (hV : ∀ z, ‖V z‖ ≤ C * (1 + sqNorm z)) :
    (∫ z, V z ∂geometricStoppedWalkMeasure lambda) =
      (1 - geometricRatio lambda) *
        ∑' n : ℕ, geometricRatio lambda ^ n * walkExpectation V n := by
  rw [integral_geometricStoppedWalkMeasure_eq_tsum_of_growth hlambda hC hV,
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [integral_simpleWalkLaw_eq_walkExpectation_of_growth hC hV]
  simp only [geometricWeight, reversibleGeometricRatio, geometricRatio]
  ring

/-- The exact geometric-time identity for the original physical drift,
expressed as an expectation against `geometricStoppedWalkMeasure`.  Both
source signs and both translated corrections are unchanged. -/
theorem sum_phi_hMinusEnergy_eq_stopped_integral_sub_corrections
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) :
    (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) =
      (∫ z, V D z ∂geometricStoppedWalkMeasure lambda) -
        (1 / 4 : ℝ) *
          (D.dissipativeSkewPair.hMinusEnergy hlambda
              (b D 1 - D.translateL (-step 0) (b D 1)) +
           D.dissipativeSkewPair.hMinusEnergy hlambda
              (b D 0 - D.translateL (-step 1) (b D 0))) := by
  have hp0 : D.phi 0 = ((1 / 2 : ℝ) : ℂ) •
      (b D 1 + D.translateL (-step 0) (b D 1)) := by
    simpa only [one_div, Complex.ofReal_inv, Complex.ofReal_one,
      Complex.ofReal_ofNat] using phi_zero_eq_b D
  have hp1 : D.phi 1 = -(((1 / 2 : ℝ) : ℂ) •
      (b D 0 + D.translateL (-step 1) (b D 0))) := by
    simpa only [one_div, Complex.ofReal_inv, Complex.ofReal_one,
      Complex.ofReal_ofNat] using phi_one_eq_b D
  have hpath := sum_phi_hMinusEnergy_eq_walkExpectation_sub_corrections
    D hlambda (b D) (V D) (V_zero D)
    (fun n p => abs_V_walkEndpoint D p)
    (sum_re_inner_b_translate_eq_walkStepAverage D) hp0 hp1
  have hstopped := integral_geometricStoppedWalkMeasure_eq_walkExpectation_of_growth
    (V := V D) hlambda (C := 2) (by norm_num) (norm_V_le_two_one_add_sqNorm D)
  rw [hstopped]
  exact hpath


/-- The finite-path second moment is exactly `n`, transported from the exact
PMF moment through the law bridge. -/
theorem walkExpectation_sqNorm (n : ℕ) :
    walkExpectation sqNorm n = (n : ℝ) := by
  have hV : ∀ z, ‖sqNorm z‖ ≤ (1 : ℝ) * (1 + sqNorm z) := by
    intro z
    rw [Real.norm_of_nonneg (sqNorm_nonneg z)]
    nlinarith [sqNorm_nonneg z]
  rw [← integral_simpleWalkLaw_eq_walkExpectation_of_growth
    (V := sqNorm) (C := 1) (by norm_num) hV n]
  exact simpleWalk_second_moment n

/-- The normalized geometric series of finite-path second moments is exactly
the stopped-walk second moment `2 / lambda`. -/
theorem geometric_walkExpectation_sqNorm {lambda : ℝ} (hlambda : 0 < lambda) :
    (1 - geometricRatio lambda) *
        ∑' n : ℕ, geometricRatio lambda ^ n * walkExpectation sqNorm n =
      2 / lambda := by
  have hV : ∀ z, ‖sqNorm z‖ ≤ (1 : ℝ) * (1 + sqNorm z) := by
    intro z
    rw [Real.norm_of_nonneg (sqNorm_nonneg z)]
    nlinarith [sqNorm_nonneg z]
  calc
    (1 - geometricRatio lambda) *
        ∑' n : ℕ, geometricRatio lambda ^ n * walkExpectation sqNorm n =
        ∫ z, sqNorm z ∂geometricStoppedWalkMeasure lambda :=
      (integral_geometricStoppedWalkMeasure_eq_walkExpectation_of_growth
        hlambda (by norm_num) hV).symm
    _ = 2 / lambda := geometricStoppedWalkMeasure_second_moment hlambda

/-- Both canonical backward height increments have unit norm. -/
lemma norm_b (D : StationaryModel) (j : Axis) : ‖b D j‖ = 1 := by
  have hs := norm_sq_b D j
  have hn := norm_nonneg (b D j)
  nlinarith

/-- The literal correction in the stopped-measure identity lies in `[0,1]`. -/
theorem physical_correction_mem_unit_interval_actual
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) :
    (1 / 4 : ℝ) *
      (D.dissipativeSkewPair.hMinusEnergy hlambda
          (b D 1 - D.translateL (-step 0) (b D 1)) +
       D.dissipativeSkewPair.hMinusEnergy hlambda
          (b D 0 - D.translateL (-step 1) (b D 0))) ∈ Set.Icc (0 : ℝ) 1 := by
  exact physical_correction_mem_unit_interval D hlambda (b D) (norm_b D 0) (norm_b D 1)

/-- Conditional logarithmic transport for the original physical drift.  The
exact identity and its correction are proved here; only the two intended
full-plane logarithmic height bounds remain hypotheses. -/
theorem stationaryModel_actualHeight_log_bounds_on_stoppedWalk
    (D : StationaryModel) {lambda c C : ℝ}
    (hlambda : 0 < lambda) (hlambdaOne : lambda ≤ 1)
    (hc : 0 < c) (hC : 0 < C)
    (hVlower : ∀ z, c * Real.log (1 + stoppedWalkRadius z) ≤ V D z)
    (hVupper : ∀ z, V D z ≤ C * Real.log (1 + stoppedWalkRadius z)) :
    c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) - 1 ≤
        ∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) ∧
      (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) ≤
        C * Real.log (1 + Real.sqrt (2 / lambda)) := by
  let q : ℝ := (1 / 4 : ℝ) *
    (D.dissipativeSkewPair.hMinusEnergy hlambda
        (b D 1 - D.translateL (-step 0) (b D 1)) +
     D.dissipativeSkewPair.hMinusEnergy hlambda
        (b D 0 - D.translateL (-step 1) (b D 0)))
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := physical_correction_mem_unit_interval_actual D hlambda
  have hidentity :
      (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) =
        (∫ z, V D z ∂geometricStoppedWalkMeasure lambda) - q :=
    sum_phi_hMinusEnergy_eq_stopped_integral_sub_corrections D hlambda
  have hVint : Integrable (V D) (geometricStoppedWalkMeasure lambda) :=
    integrable_geometricStoppedWalkMeasure_of_growth hlambda (C := 2)
      (by norm_num) (norm_V_le_two_one_add_sqNorm D)
  exact stationaryModel_sum_hMinusEnergy_log_bounds_of_identity_on_stoppedWalk
    D hlambda hlambdaOne hc hC hq.1 hq.2 hidentity hVint hVlower hVupper

end

end SquareIce.Analysis.ReversibleGeometricBridge
