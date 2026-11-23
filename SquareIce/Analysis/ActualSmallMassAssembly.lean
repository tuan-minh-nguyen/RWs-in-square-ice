/-
Actual small-mass assembly for the full-plane second moment.

This file uses the proved nonzero-tilt path/Green--Kubo identity, rather than
keeping `FullPlaneLaplaceGreenKuboIdentity` as a hypothesis. It also fixes the
response ladder to the dyadic masses `(1/2)^n`. Thus the only analytic input
left in the final dyadic theorem is the displayed two-sided estimate for the
actual massive-response trace. No cell asymptotic is asserted here.
-/
import SquareIce.Probability.NonzeroTiltTimeHessian
import SquareIce.Analysis.CellMassiveResidual

open Filter Set
open scoped BigOperators Topology

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel

noncomputable section

/-- The concrete dyadic ladder used for the small-mass response estimates. -/
def dyadicResponseMass (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

lemma dyadicResponseMass_pos (n : ℕ) : 0 < dyadicResponseMass n := by
  unfold dyadicResponseMass
  positivity

lemma dyadicResponseMass_ratio (n : ℕ) :
    (1 / 2 : ℝ) * dyadicResponseMass n = dyadicResponseMass (n + 1) := by
  simp only [dyadicResponseMass, pow_succ]
  ring

lemma tendsto_dyadicResponseMass :
    Tendsto dyadicResponseMass atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)

/-- Restricting a proved response bound to a smaller positive threshold. -/
lemma smallMassMassiveResponseLogBounds_mono_threshold
    (D : StationaryModel) {C lambda0 lambda1 : ℝ}
    (hresponse : SmallMassMassiveResponseLogBounds D C lambda0)
    (hlambda1 : lambda1 ≤ lambda0) :
    SmallMassMassiveResponseLogBounds D C lambda1 := by
  intro lambda hlambda hsmall
  exact hresponse lambda hlambda (hsmall.trans hlambda1)

/-- The actual moment statement needs only the small-mass response estimate:
the formerly separate path/Green--Kubo bridge is proved. -/
theorem mainMomentStatement_fullPlane_of_smallMassResponse_actual
    (D : StationaryModel) (start : Lattice) {C lam0 : ℝ}
    (hC : 1 < C) (hlam0 : 0 < lam0) (hlam0_half : lam0 ≤ (1 / 2 : ℝ))
    (hresponse : SmallMassMassiveResponseLogBounds D C lam0) :
    MainMomentStatement (fullPlaneAnnealedSecondMoment D start) := by
  exact mainMomentStatement_fullPlane_of_massiveResponse D start hC hlam0
    hlam0_half (fullPlaneLaplaceGreenKuboIdentity_proved D start) hresponse

/-- Bridge-free version of the general response-sequence assembly. -/
theorem mainMomentStatement_fullPlane_of_responseSequence_actual
    (D : StationaryModel) (start : Lattice) (m : ℕ → ℝ) (N : ℕ)
    {c C rho : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (hm : ∀ n, 0 < m n)
    (hratio : ∀ n, rho * m n ≤ m (n + 1))
    (hzero : Tendsto m atTop (𝓝 0))
    (hdisc : ∀ n, N ≤ n →
      c * Real.sqrt (Real.log (m n)⁻¹) ≤ massiveResponseTrace D (hm n) ∧
        massiveResponseTrace D (hm n) ≤ C * Real.sqrt (Real.log (m n)⁻¹)) :
    MainMomentStatement (fullPlaneAnnealedSecondMoment D start) := by
  exact mainMomentStatement_fullPlane_of_responseSequence D start m N hc hC
    hrho hrho1 hm hratio hzero (fullPlaneLaplaceGreenKuboIdentity_proved D start) hdisc

/-- Small-mass response bounds from estimates at the explicit dyadic masses. -/
theorem smallMassMassiveResponseLogBounds_of_dyadic
    (D : StationaryModel) (N : ℕ) {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hdisc : ∀ n, N ≤ n →
      c * Real.sqrt (Real.log (dyadicResponseMass n)⁻¹) ≤
          massiveResponseTrace D (dyadicResponseMass_pos n) ∧
        massiveResponseTrace D (dyadicResponseMass_pos n) ≤
          C * Real.sqrt (Real.log (dyadicResponseMass n)⁻¹)) :
    ∃ K lambda0 : ℝ, 1 < K ∧ 0 < lambda0 ∧
      SmallMassMassiveResponseLogBounds D K lambda0 := by
  exact smallMassMassiveResponseLogBounds_of_sequence D dyadicResponseMass N
    hc hC (by norm_num) (by norm_num) dyadicResponseMass_pos
    (fun n => (dyadicResponseMass_ratio n).le) tendsto_dyadicResponseMass hdisc

/-- **Actual final assembly on the dyadic response ladder.**

The sole remaining estimate is `hdisc`: two-sided logarithmic bounds for the
literal actual response trace at all sufficiently large dyadic scales. The
first-crossing interpolation, nonzero-tilt Hessian, Laplace/Green--Kubo
identity and Tauberian/time-moment steps are all instantiated from proved
results. -/
theorem mainMomentStatement_fullPlane_of_dyadicResponse
    (D : StationaryModel) (start : Lattice) (N : ℕ) {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hdisc : ∀ n, N ≤ n →
      c * Real.sqrt (Real.log (dyadicResponseMass n)⁻¹) ≤
          massiveResponseTrace D (dyadicResponseMass_pos n) ∧
        massiveResponseTrace D (dyadicResponseMass_pos n) ≤
          C * Real.sqrt (Real.log (dyadicResponseMass n)⁻¹)) :
    MainMomentStatement (fullPlaneAnnealedSecondMoment D start) := by
  exact mainMomentStatement_fullPlane_of_responseSequence_actual D start
    dyadicResponseMass N hc hC (by norm_num) (by norm_num)
    dyadicResponseMass_pos (fun n => (dyadicResponseMass_ratio n).le)
    tendsto_dyadicResponseMass hdisc

end
end SquareIce.FullPlaneWalk

#print axioms SquareIce.FullPlaneWalk.dyadicResponseMass_ratio
#print axioms SquareIce.FullPlaneWalk.tendsto_dyadicResponseMass
#print axioms SquareIce.FullPlaneWalk.smallMassMassiveResponseLogBounds_mono_threshold
#print axioms SquareIce.FullPlaneWalk.mainMomentStatement_fullPlane_of_smallMassResponse_actual
#print axioms SquareIce.FullPlaneWalk.smallMassMassiveResponseLogBounds_of_dyadic
#print axioms SquareIce.FullPlaneWalk.mainMomentStatement_fullPlane_of_dyadicResponse


open Filter Set MeasureTheory
open scoped BigOperators Topology ENNReal

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel

noncomputable section

/-- Exact logarithmic scale at the dyadic response masses. -/
lemma log_inv_dyadicResponseMass (n : ℕ) :
    Real.log (dyadicResponseMass n)⁻¹ = (n : ℝ) * Real.log 2 := by
  simp [dyadicResponseMass, inv_pow, Real.log_pow]

/-- The local drifts have `L²` norm at most one. -/
lemma norm_phi_le_one (D : StationaryModel) (i : Axis) : ‖D.phi i‖ ≤ 1 := by
  let _ : Nonempty Environment := nonempty_of_isProbabilityMeasure D.π
  have he : eLpNorm (drift i) 2 D.π ≤ ENNReal.ofReal 1 := by
    simpa using eLpNorm_le_of_ae_bound (p := 2) (μ := D.π)
      (ae_of_all _ (norm_drift i))
  rw [StationaryModel.phi, StationaryModel.boundedLp, Lp.norm_toLp]
  simpa using (ENNReal.toReal_mono (by simp) he)

/-- Nonnegativity gives the unconditional lower bound two on the exact trace. -/
lemma two_le_massiveResponseTrace (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    2 ≤ massiveResponseTrace D hlambda := by
  unfold massiveResponseTrace
  have h := Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset Axis)) =>
    D.massiveResponse_nonneg hlambda (D.phi i))
  linarith

/-- Elementary coercive upper bound.  Its `lambda⁻¹` growth is far too large
for the required `sqrt (log lambda⁻¹)` response bound. -/
lemma massiveResponseTrace_le_coarse (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    massiveResponseTrace D hlambda ≤ 2 + 4 * lambda⁻¹ := by
  have hresp (i : Axis) :
      D.massiveResponse hlambda (D.phi i) ≤ 2 * lambda⁻¹ := by
    calc
      D.massiveResponse hlambda (D.phi i) ≤
          2 * lambda⁻¹ * ‖D.phi i‖ ^ 2 :=
        D.massiveResponse_le_inv_mass hlambda (D.phi i)
      _ ≤ 2 * lambda⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (by norm_num) (inv_nonneg.mpr hlambda.le))
        nlinarith [norm_nonneg (D.phi i), norm_phi_le_one D i]
      _ = 2 * lambda⁻¹ := by ring
  unfold massiveResponseTrace
  calc
    2 + ∑ i : Axis, D.massiveResponse hlambda (D.phi i) ≤
        2 + ∑ _i : Axis, (2 * lambda⁻¹) :=
      add_le_add (le_refl 2) (Finset.sum_le_sum
        (fun i (_ : i ∈ (Finset.univ : Finset Axis)) => hresp i))
    _ = 2 + 4 * lambda⁻¹ := by simp; ring

/-- The dyadic criterion with all logarithms evaluated explicitly. -/
theorem mainMomentStatement_fullPlane_of_dyadicResponse_natLog
    (D : StationaryModel) (start : Lattice) (N : ℕ) {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hdisc : ∀ n, N ≤ n →
      c * Real.sqrt ((n : ℝ) * Real.log 2) ≤
          massiveResponseTrace D (dyadicResponseMass_pos n) ∧
        massiveResponseTrace D (dyadicResponseMass_pos n) ≤
          C * Real.sqrt ((n : ℝ) * Real.log 2)) :
    MainMomentStatement (fullPlaneAnnealedSecondMoment D start) := by
  apply mainMomentStatement_fullPlane_of_dyadicResponse D start N hc hC
  intro n hn
  simpa only [log_inv_dyadicResponseMass] using hdisc n hn

/-- The full actual moment theorem from a sequence of trial-residual inputs.
No separate path/Green--Kubo premise remains. -/
theorem mainMomentStatement_fullPlane_of_trialResidual_actual
    (D : StationaryModel) (start : Lattice) (m : ℕ → ℝ) (N : ℕ)
    {eta c C rho : ℝ}
    (hc : 0 < c) (hC : 0 < C) (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hm : ∀ n, 0 < m n)
    (hratio : ∀ n, rho * m n ≤ m (n + 1))
    (hzero : Tendsto m atTop (𝓝 0)) (s : ℕ → ℝ)
    (u : ℕ → Axis → D.H) (e M delta : ℕ → Axis → ℝ)
    (hs1 : ∀ n, N ≤ n → 1 ≤ s n)
    (hs_lower : ∀ n, N ≤ n →
      c * Real.sqrt (Real.log (m n)⁻¹) ≤ s n)
    (hs_upper : ∀ n, N ≤ n →
      s n ≤ C * Real.sqrt (Real.log (m n)⁻¹))
    (hMpos : ∀ n, N ≤ n → ∀ i, 0 < M n i)
    (hdeltapos : ∀ n, N ≤ n → ∀ i, 0 < delta n i)
    (hcell : ∀ n, N ≤ n → ∀ i,
      |2 * D.dissipativeSkewPair.hEnergy (m n) (u n i) - s n| ≤ e n i)
    (hM : ∀ n, N ≤ n → ∀ i,
      2 * D.dissipativeSkewPair.hEnergy (m n) (u n i) ≤ M n i)
    (hdelta : ∀ n, N ≤ n → ∀ i,
      2 * D.dissipativeSkewPair.hMinusEnergy (hm n)
        (D.dissipativeSkewPair.minus (m n) (u n i) - D.phi i) ≤ delta n i)
    (herror : ∀ n, N ≤ n → ∀ i,
      e n i + 2 * Real.sqrt (M n i * delta n i) + delta n i ≤ eta * s n) :
    MainMomentStatement (fullPlaneAnnealedSecondMoment D start) := by
  obtain ⟨K, lambda0, hK, hlambda0, hresponse⟩ :=
    smallMassMassiveResponseLogBounds_of_trialResidual_sequence D m N hc hC
      heta0 heta1 hrho hrho1 hm hratio hzero s u e M delta hs1 hs_lower hs_upper
      hMpos hdeltapos hcell hM hdelta herror
  let lambda1 : ℝ := min lambda0 (1 / 2 : ℝ)
  have hlambda1 : 0 < lambda1 := lt_min hlambda0 (by norm_num)
  have hlambda1_half : lambda1 ≤ (1 / 2 : ℝ) := min_le_right _ _
  have hresponse1 : SmallMassMassiveResponseLogBounds D K lambda1 :=
    smallMassMassiveResponseLogBounds_mono_threshold D hresponse (min_le_left _ _)
  exact mainMomentStatement_fullPlane_of_smallMassResponse_actual D start hK
    hlambda1 hlambda1_half hresponse1

end
end SquareIce.FullPlaneWalk

#print axioms SquareIce.FullPlaneWalk.log_inv_dyadicResponseMass
#print axioms SquareIce.FullPlaneWalk.norm_phi_le_one
#print axioms SquareIce.FullPlaneWalk.two_le_massiveResponseTrace
#print axioms SquareIce.FullPlaneWalk.massiveResponseTrace_le_coarse
#print axioms SquareIce.FullPlaneWalk.mainMomentStatement_fullPlane_of_dyadicResponse_natLog
#print axioms SquareIce.FullPlaneWalk.mainMomentStatement_fullPlane_of_trialResidual_actual
