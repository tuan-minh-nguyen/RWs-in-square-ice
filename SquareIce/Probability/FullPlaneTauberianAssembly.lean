/-
Tauberian assembly for the genuine full-plane annealed second moment.

The probabilistic inputs are those proved in `FullPlaneContinuousMoments`;
no finite-torus moment or replacement path process occurs here.  The response
layer uses the actual local drift and generator through `ActualMassiveResponse`.
The two analytic statements still missing from the development are kept as
explicit hypotheses: the path-Laplace/operator-Green--Kubo identity, and the
small-mass response logarithmic bounds.  Neither is asserted by this file.
-/
import SquareIce.Probability.FullPlaneContinuousMoments
import SquareIce.InfiniteVolume.ActualMassiveResponse

open scoped BigOperators ENNReal Topology
open Set MeasureTheory
open RCLike

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel

noncomputable section

set_option maxHeartbeats 800000

/-- The rate-two clock bound controls a fixed initial time interval, while the
assumed Laplace upper bound controls all later times.  Together they give the
global rough majorant required by `eventual_time_bounds_of_laplace_log_bounds`.
This is exactly the "increase its constant" step in the proof of `thm:main`. -/
theorem fullPlane_rough_of_laplaceLogBounds
    (D : StationaryModel) (start : Lattice) {C lam0 : ℝ}
    (hC : 1 < C) (hlam0 : 0 < lam0)
    (hLaplace : LaplaceLogBounds (fullPlaneAnnealedSecondMoment D start) C lam0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ici (0 : ℝ),
      fullPlaneAnnealedSecondMoment D start s ≤
        A * (1 + s) * Real.sqrt (Real.log (2 + s)) := by
  let T : ℝ := max 2 (1 / lam0)
  let B : ℝ := (4 * T ^ 2 + 2 * T) / Real.sqrt (Real.log 2)
  let A : ℝ := 4 * Real.exp 1 * C + B
  have hC0 : 0 < C := by linarith
  have hT2 : 2 ≤ T := le_max_left _ _
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT2
  have hTinv : 1 / lam0 ≤ T := le_max_right _ _
  have hlog2 : 0 < Real.sqrt (Real.log 2) :=
    Real.sqrt_pos.2 (Real.log_pos (by norm_num))
  have hB0 : 0 ≤ B := by
    apply div_nonneg _ hlog2.le
    positivity
  have ha0 : 0 ≤ 4 * Real.exp 1 * C := by positivity
  refine ⟨A, add_nonneg ha0 hB0, ?_⟩
  intro s hs
  have hs0 : 0 ≤ s := hs
  have hden0 : 0 ≤ (1 + s) * Real.sqrt (Real.log (2 + s)) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  by_cases hTs : T ≤ s
  · have hspos : 0 < s := hT0.trans_le hTs
    have hsmall : 1 / s ≤ lam0 := by
      have hTs' : 1 / lam0 ≤ s := hTinv.trans hTs
      have hm := (div_le_iff₀ hlam0).mp hTs'
      apply (div_le_iff₀ hspos).2
      simpa [mul_comm] using hm
    have hscaled := (hLaplace (1 / s) (by positivity) hsmall).2
    have hDupper := laplace_upper_of_scaled_at_inv
      (fullPlaneAnnealedSecondMoment D start) hspos hscaled
    have hu := moment_upper_of_laplace
      (fullPlaneAnnealedSecondMoment D start) hspos
      (fun u _hu => fullPlaneAnnealedSecondMoment_nonneg D start u)
      (intervalIntegrable_fullPlaneAnnealedSecondMoment D start 0 s)
      (integrableOn_exp_mul_fullPlaneAnnealedSecondMoment D start
        (lam := 1 / s) (by positivity))
      (fun u hu => fullPlaneAnnealedSecondMoment_step D start hu.1 hu.2)
      hDupper
    have hlogmono : Real.sqrt (Real.log s) ≤ Real.sqrt (Real.log (2 + s)) :=
      Real.sqrt_le_sqrt (Real.log_le_log hspos (by linarith))
    have hweight : s * Real.sqrt (Real.log s) ≤
        (1 + s) * Real.sqrt (Real.log (2 + s)) :=
      mul_le_mul (by linarith) hlogmono (Real.sqrt_nonneg _) (by linarith)
    calc
      fullPlaneAnnealedSecondMoment D start s ≤
          (4 * Real.exp 1 * C) * s * Real.sqrt (Real.log s) := hu
      _ = (4 * Real.exp 1 * C) * (s * Real.sqrt (Real.log s)) := by ring
      _ ≤ (4 * Real.exp 1 * C) *
          ((1 + s) * Real.sqrt (Real.log (2 + s))) :=
        mul_le_mul_of_nonneg_left hweight ha0
      _ ≤ A * ((1 + s) * Real.sqrt (Real.log (2 + s))) := by
        apply mul_le_mul_of_nonneg_right _ hden0
        dsimp [A]
        exact le_add_of_nonneg_right hB0
      _ = A * (1 + s) * Real.sqrt (Real.log (2 + s)) := by ring
  · have hsT : s ≤ T := le_of_not_ge hTs
    have hclock := fullPlaneAnnealedSecondMoment_le D start s
    rw [TorusWalk.timeCut_of_nonneg hs0] at hclock
    have hpoly : 4 * s ^ 2 + 2 * s ≤ 4 * T ^ 2 + 2 * T := by
      have hm := mul_nonneg (sub_nonneg.mpr hsT)
        (show 0 ≤ 4 * (T + s) + 2 by positivity)
      nlinarith
    have hlogmono : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (2 + s)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by linarith))
    have hden : Real.sqrt (Real.log 2) ≤
        (1 + s) * Real.sqrt (Real.log (2 + s)) := by
      calc
        Real.sqrt (Real.log 2) = 1 * Real.sqrt (Real.log 2) := by ring
        _ ≤ (1 + s) * Real.sqrt (Real.log (2 + s)) :=
          mul_le_mul (by linarith) hlogmono (Real.sqrt_nonneg _) (by linarith)
    have hBid : B * Real.sqrt (Real.log 2) = 4 * T ^ 2 + 2 * T := by
      dsimp [B]
      field_simp [hlog2.ne']
    calc
      fullPlaneAnnealedSecondMoment D start s ≤ (2 * s) ^ 2 + 2 * s := hclock
      _ = 4 * s ^ 2 + 2 * s := by ring
      _ ≤ 4 * T ^ 2 + 2 * T := hpoly
      _ = B * Real.sqrt (Real.log 2) := hBid.symm
      _ ≤ B * ((1 + s) * Real.sqrt (Real.log (2 + s))) :=
        mul_le_mul_of_nonneg_left hden hB0
      _ ≤ A * ((1 + s) * Real.sqrt (Real.log (2 + s))) := by
        apply mul_le_mul_of_nonneg_right _ hden0
        dsimp [A]
        exact le_add_of_nonneg_left ha0
      _ = A * (1 + s) * Real.sqrt (Real.log (2 + s)) := by ring

/-- Instantiate the deterministic Tauberian theorem with all five actual
full-plane continuous-moment inputs.  Only the small-mass Laplace bounds are
assumed; the rough bound is proved by the preceding theorem. -/
theorem fullPlane_eventual_time_bounds_of_laplaceLogBounds
    (D : StationaryModel) (start : Lattice) {C lam0 : ℝ}
    (hC : 1 < C) (hlam0 : 0 < lam0)
    (hLaplace : LaplaceLogBounds (fullPlaneAnnealedSecondMoment D start) C lam0) :
    ∃ K T : ℝ, 1 < K ∧ ∀ t : ℝ, T ≤ t →
      K⁻¹ * (t * Real.sqrt (Real.log t)) ≤
          fullPlaneAnnealedSecondMoment D start t ∧
        fullPlaneAnnealedSecondMoment D start t ≤
          K * (t * Real.sqrt (Real.log t)) := by
  obtain ⟨A, hA, hrough⟩ :=
    fullPlane_rough_of_laplaceLogBounds D start hC hlam0 hLaplace
  obtain ⟨hnonneg, hint, hDint, hstep, hblock⟩ :=
    fullPlane_tauberian_inputs D start
  exact eventual_time_bounds_of_laplace_log_bounds
    (fullPlaneAnnealedSecondMoment D start) hC hlam0 hA hLaplace
    (fun s _hs => hnonneg s)
    (fun t _ht => hint 0 t)
    hDint
    (fun _t _ht s hs => hstep s _ hs.1 hs.2)
    (fun t ht n s hs => hblock n t s ht.le hs.1)
    hrough

/-- Full moment-only `thm:main` for the actual full-plane walk, reduced to its
literal small-mass Laplace logarithmic bounds.  The time and Laplace constants
are combined by `mainMomentStatement_of_separate_constants`. -/
theorem mainMomentStatement_fullPlane_of_laplaceLogBounds
    (D : StationaryModel) (start : Lattice) {C lam0 : ℝ}
    (hC : 1 < C) (hlam0 : 0 < lam0) (hlam0_half : lam0 ≤ (1 / 2 : ℝ))
    (hLaplace : LaplaceLogBounds (fullPlaneAnnealedSecondMoment D start) C lam0) :
    MainMomentStatement (fullPlaneAnnealedSecondMoment D start) := by
  obtain ⟨K, T, hK, hTime⟩ :=
    fullPlane_eventual_time_bounds_of_laplaceLogBounds D start hC hlam0 hLaplace
  exact mainMomentStatement_of_separate_constants
    (fullPlaneAnnealedSecondMoment D start) hC hK hlam0 hlam0_half hLaplace hTime

/-- The still-missing nonzero-tilt time-moment bridge, stated with the actual
full-plane Laplace transform on the left and the existing genuine operator
characteristic on the right.  No such identity is assumed elsewhere in this
file. -/
def FullPlaneLaplaceGreenKuboIdentity
    (D : StationaryModel) (start : Lattice) : Prop :=
  ∀ lambda : ℝ, 0 < lambda →
    ((lambda ^ 2 * secondMomentLaplace
      (fullPlaneAnnealedSecondMoment D start) lambda : ℝ) : ℂ) =
    (lambda : ℂ) ^ 2 * ∑ i : Axis, (-deriv (deriv fun t =>
      FiniteGreenKubo.multiCharacteristic
        (FiniteGreenKubo.operatorExpectation D.expectation D.one)
        (lambda : ℂ) D.G D.B D.C (Function.update 0 i t)) 0)

/-- Precisely the remaining small-mass trace hypothesis after the accepted
actual massive-response/Green--Kubo identity.  At symmetric coefficient one
and `m = 2*lambda`, `D.massiveResponse hlambda (D.phi i)` is exactly the
paper's `R_{1,i}(m)`, since `F_i = -2*Phi_i`. -/
def SmallMassMassiveResponseLogBounds
    (D : StationaryModel) (C lam0 : ℝ) : Prop :=
  ∀ lambda : ℝ, ∀ hlambda : 0 < lambda, lambda ≤ lam0 →
    C⁻¹ * Real.sqrt (Real.log lambda⁻¹) ≤
        2 + ∑ i : Axis, D.massiveResponse hlambda (D.phi i) ∧
      2 + ∑ i : Axis, D.massiveResponse hlambda (D.phi i) ≤
        C * Real.sqrt (Real.log lambda⁻¹)

/-- Under only the explicitly named path/operator identity, the scaled actual
Laplace moment is the real massive-response trace. -/
theorem fullPlane_scaledLaplace_eq_massiveResponse_trace
    (D : StationaryModel) (start : Lattice)
    (hbridge : FullPlaneLaplaceGreenKuboIdentity D start)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    lambda ^ 2 * secondMomentLaplace
        (fullPlaneAnnealedSecondMoment D start) lambda =
      2 + ∑ i : Axis, D.massiveResponse hlambda (D.phi i) := by
  have h := congrArg re (hbridge lambda hlambda)
  have hreal : re ((lambda ^ 2 * secondMomentLaplace
      (fullPlaneAnnealedSecondMoment D start) lambda : ℝ) : ℂ) =
      lambda ^ 2 * secondMomentLaplace
        (fullPlaneAnnealedSecondMoment D start) lambda := by rfl
  rw [hreal] at h
  exact h.trans (D.greenKubo_re_eq_massiveResponse_trace hlambda)

/-- Reduction of the actual Laplace bounds to the two precisely separated
missing ingredients: the time/operator bridge and small-mass response bounds. -/
theorem laplaceLogBounds_fullPlane_of_massiveResponse
    (D : StationaryModel) (start : Lattice) {C lam0 : ℝ}
    (hbridge : FullPlaneLaplaceGreenKuboIdentity D start)
    (hresponse : SmallMassMassiveResponseLogBounds D C lam0) :
    LaplaceLogBounds (fullPlaneAnnealedSecondMoment D start) C lam0 := by
  intro lambda hlambda hsmall
  rw [fullPlane_scaledLaplace_eq_massiveResponse_trace D start hbridge hlambda]
  exact hresponse lambda hlambda hsmall

/-- Strongest assembled form: the full actual moment statement follows from
exactly the named path/Green--Kubo identity and small-mass response estimates.
This theorem proves neither missing ingredient and constructs no Gibbs law. -/
theorem mainMomentStatement_fullPlane_of_massiveResponse
    (D : StationaryModel) (start : Lattice) {C lam0 : ℝ}
    (hC : 1 < C) (hlam0 : 0 < lam0) (hlam0_half : lam0 ≤ (1 / 2 : ℝ))
    (hbridge : FullPlaneLaplaceGreenKuboIdentity D start)
    (hresponse : SmallMassMassiveResponseLogBounds D C lam0) :
    MainMomentStatement (fullPlaneAnnealedSecondMoment D start) := by
  apply mainMomentStatement_fullPlane_of_laplaceLogBounds
    D start hC hlam0 hlam0_half
  exact laplaceLogBounds_fullPlane_of_massiveResponse D start hbridge hresponse

end
end SquareIce.FullPlaneWalk
