/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Small-mass logarithmic transfer from unit to scaled symmetric rate.
-/
import SquareIce.InfiniteVolume.JointCelmass2Comparison
import SquareIce.Analysis.ActualSmallMassAssembly

open scoped BigOperators Topology

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel

noncomputable section

/-- The actual massive-response trace with symmetric coefficient `nu`.
At `nu = 1` this is the trace used by the Green--Kubo assembly. -/
def scaledMassiveResponseTrace (D : StationaryModel) {nu : ℝ} (hnu : 0 ≤ nu)
    {lambda : ℝ} (hlambda : 0 < lambda) : ℝ :=
  2 + ∑ i : Axis, D.scaledMassiveResponse hnu hlambda (D.phi i)

/-- Two-sided small-mass logarithmic bounds for the scaled physical response.
No monotonicity of the nonreversible response is included in this definition. -/
def SmallMassScaledMassiveResponseLogBounds (D : StationaryModel)
    {nu : ℝ} (hnu : 0 ≤ nu) (C lambda0 : ℝ) : Prop :=
  ∀ lambda : ℝ, ∀ hlambda : 0 < lambda, lambda ≤ lambda0 →
    C⁻¹ * Real.sqrt (Real.log lambda⁻¹) ≤
        scaledMassiveResponseTrace D hnu hlambda ∧
      scaledMassiveResponseTrace D hnu hlambda ≤
        C * Real.sqrt (Real.log lambda⁻¹)

/-- The scaled trace at symmetric rate one is the original physical trace. -/
theorem scaledMassiveResponseTrace_one (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    scaledMassiveResponseTrace D (show (0 : ℝ) ≤ 1 by norm_num) hlambda =
      massiveResponseTrace D hlambda := by
  unfold scaledMassiveResponseTrace massiveResponseTrace
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact D.scaledMassiveResponse_one hlambda (D.phi i)

/-- At rate one the scaled and original small-mass gates are equivalent. -/
theorem smallMassScaledMassiveResponseLogBounds_one_iff
    (D : StationaryModel) (C lambda0 : ℝ) :
    SmallMassScaledMassiveResponseLogBounds D
        (show (0 : ℝ) ≤ 1 by norm_num) C lambda0 ↔
      SmallMassMassiveResponseLogBounds D C lambda0 := by
  constructor <;> intro h lambda hlambda hsmall
  · simpa only [scaledMassiveResponseTrace_one, massiveResponseTrace] using
      h lambda hlambda hsmall
  · simpa only [scaledMassiveResponseTrace_one, massiveResponseTrace] using
      h lambda hlambda hsmall

/-- Exact logarithm of the inverse quotient for positive numerator and
denominator.  This is the mass change in the symmetric-rate comparison. -/
lemma log_inv_div_of_pos {lambda nu : ℝ} (hlambda : 0 < lambda) (hnu : 0 < nu) :
    Real.log (lambda / nu)⁻¹ = Real.log lambda⁻¹ + Real.log nu := by
  rw [show (lambda / nu)⁻¹ = lambda⁻¹ * nu by field_simp]
  exact Real.log_mul (inv_ne_zero hlambda.ne') hnu.ne'

/-- The threshold `lambda ≤ exp (-1)` makes the inverse logarithm at least
one, without any numerical approximation of `exp`. -/
lemma one_le_log_inv_of_le_exp_neg_one {lambda : ℝ}
    (hlambda : 0 < lambda) (hlambda_exp : lambda ≤ Real.exp (-1)) :
    1 ≤ Real.log lambda⁻¹ := by
  have hlog : Real.log lambda ≤ -1 :=
    (Real.log_le_iff_le_exp hlambda).2 hlambda_exp
  rw [Real.log_inv]
  linarith

/-- Subadditivity of square root, with the additive square-root term absorbed
by a unit lower bound on the other logarithmic scale. -/
lemma sqrt_add_le_one_add_sqrt_mul_sqrt {L t : ℝ}
    (hL : 1 ≤ L) (ht : 0 ≤ t) :
    Real.sqrt (L + t) ≤ (1 + Real.sqrt t) * Real.sqrt L := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hLsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0
  have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  have haddsq : Real.sqrt (L + t) ^ 2 = L + t := Real.sq_sqrt (add_nonneg hL0 ht)
  have hsum0 : 0 ≤ Real.sqrt L + Real.sqrt t :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hprod : 0 ≤ Real.sqrt L * Real.sqrt t :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsub : Real.sqrt (L + t) ≤ Real.sqrt L + Real.sqrt t := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hsum0).1
    nlinarith
  have hLsqrt : 1 ≤ Real.sqrt L := by
    nlinarith [Real.sqrt_nonneg L]
  have htmul : Real.sqrt t ≤ Real.sqrt t * Real.sqrt L := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg L)]
  calc
    Real.sqrt (L + t) ≤ Real.sqrt L + Real.sqrt t := hsub
    _ ≤ Real.sqrt L + Real.sqrt t * Real.sqrt L := by linarith
    _ = (1 + Real.sqrt t) * Real.sqrt L := by ring

/-- Trace form of the exact unit/scaled response comparison.  The free term
`2` is handled separately, so the same factors apply to the whole trace. -/
theorem scaledMassiveResponseTrace_base_sandwich (D : StationaryModel)
    {nu lambda : ℝ} (hnu : 1 ≤ nu) (hlambda : 0 < lambda) :
    let hnu0 : 0 < nu := lt_of_lt_of_le zero_lt_one hnu
    let hmu : 0 < lambda / nu := div_pos hlambda hnu0
    nu⁻¹ * massiveResponseTrace D hmu ≤
        scaledMassiveResponseTrace D hnu0.le hlambda ∧
      scaledMassiveResponseTrace D hnu0.le hlambda ≤
        nu * massiveResponseTrace D hmu := by
  have hnu0 : 0 < nu := lt_of_lt_of_le zero_lt_one hnu
  have hmu : 0 < lambda / nu := div_pos hlambda hnu0
  dsimp only
  have hcmp (i : Axis) := D.scaledMassiveResponse_base_sandwich
    (ν := nu) hnu hlambda (D.phi i)
  have hsumLower : nu⁻¹ * (∑ i : Axis, D.massiveResponse hmu (D.phi i)) ≤
      ∑ i : Axis, D.scaledMassiveResponse hnu0.le hlambda (D.phi i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (hcmp i).1)
  have hsumUpper : (∑ i : Axis, D.scaledMassiveResponse hnu0.le hlambda (D.phi i)) ≤
      nu * ∑ i : Axis, D.massiveResponse hmu (D.phi i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (hcmp i).2)
  have hinv_le : nu⁻¹ ≤ 1 := (inv_le_one₀ hnu0).2 hnu
  have hinv0 : 0 ≤ nu⁻¹ := inv_nonneg.mpr hnu0.le
  have hnu1 : 1 ≤ nu := hnu
  constructor
  · unfold massiveResponseTrace scaledMassiveResponseTrace
    calc
      nu⁻¹ * (2 + ∑ i : Axis, D.massiveResponse hmu (D.phi i)) =
          2 * nu⁻¹ + nu⁻¹ * ∑ i : Axis, D.massiveResponse hmu (D.phi i) := by ring
      _ ≤ 2 + ∑ i : Axis, D.scaledMassiveResponse hnu0.le hlambda (D.phi i) := by
        apply add_le_add _ hsumLower
        nlinarith
  · unfold massiveResponseTrace scaledMassiveResponseTrace
    calc
      2 + ∑ i : Axis, D.scaledMassiveResponse hnu0.le hlambda (D.phi i) ≤
          2 * nu + nu * ∑ i : Axis, D.massiveResponse hmu (D.phi i) := by
        apply add_le_add _ hsumUpper
        nlinarith
      _ = nu * (2 + ∑ i : Axis, D.massiveResponse hmu (D.phi i)) := by ring

/-- Positivity and the unit lower bound on the explicit transferred constant. -/
lemma scaledResponseLogConstant_properties {nu C : ℝ}
    (hnu : 1 ≤ nu) (hC : 1 < C) :
    1 < nu * C * (1 + Real.sqrt (Real.log nu)) ∧
      nu * C ≤ nu * C * (1 + Real.sqrt (Real.log nu)) := by
  have hnu0 : 0 < nu := lt_of_lt_of_le zero_lt_one hnu
  have hlog : 0 ≤ Real.log nu := Real.log_nonneg hnu
  have hfactor : 1 ≤ 1 + Real.sqrt (Real.log nu) := by
    have := Real.sqrt_nonneg (Real.log nu)
    linarith
  have hC0 : 0 < C := zero_lt_one.trans hC
  have hbase : 1 < nu * C := by nlinarith
  have hle : nu * C ≤ nu * C * (1 + Real.sqrt (Real.log nu)) := by
    nlinarith [mul_nonneg (mul_nonneg hnu0.le hC0.le)
      (Real.sqrt_nonneg (Real.log nu))]
  exact ⟨hbase.trans_le hle, hle⟩

/-- **Small-mass transfer from symmetric rate one to any fixed `nu ≥ 1`.**

The input is the genuine unit-rate physical response bound.  The output has
threshold `min lambda0 (exp (-1))` and constant
`nu*C*(1+sqrt(log nu))`.  All response comparisons come from the proved Schur
energy comparison at mass `lambda/nu`; no nonreversible monotonicity,
dual-skew positivity, finite-period response window or reversible-minimizer
identification is assumed. -/
theorem smallMassScaledMassiveResponseLogBounds_of_unit
    (D : StationaryModel) {nu C lambda0 : ℝ}
    (hnu : 1 ≤ nu) (hC : 1 < C) (hlambda0 : 0 < lambda0)
    (hresponse : SmallMassMassiveResponseLogBounds D C lambda0) :
    0 < min lambda0 (Real.exp (-1)) ∧
      SmallMassScaledMassiveResponseLogBounds D
        (lt_of_lt_of_le zero_lt_one hnu).le
        (nu * C * (1 + Real.sqrt (Real.log nu)))
        (min lambda0 (Real.exp (-1))) := by
  refine ⟨lt_min hlambda0 (Real.exp_pos _), ?_⟩
  have hnu0 : 0 < nu := lt_of_lt_of_le zero_lt_one hnu
  have hC0 : 0 < C := zero_lt_one.trans hC
  let K : ℝ := nu * C * (1 + Real.sqrt (Real.log nu))
  have hKprops : 1 < K ∧ nu * C ≤ K := scaledResponseLogConstant_properties hnu hC
  have hK0 : 0 < K := zero_lt_one.trans hKprops.1
  intro lambda hlambda hsmall
  have hsmall_mass : lambda ≤ lambda0 := hsmall.trans (min_le_left _ _)
  have hsmall_exp : lambda ≤ Real.exp (-1) := hsmall.trans (min_le_right _ _)
  have hmu : 0 < lambda / nu := div_pos hlambda hnu0
  have hmu0 : lambda / nu ≤ lambda0 := by
    calc
      lambda / nu ≤ lambda := by
        apply (div_le_iff₀ hnu0).2
        nlinarith [mul_nonneg hlambda.le (sub_nonneg.mpr hnu)]
      _ ≤ lambda0 := hsmall_mass
  have hbase := hresponse (lambda / nu) hmu hmu0
  have hsand := scaledMassiveResponseTrace_base_sandwich D hnu hlambda
  have hL : 1 ≤ Real.log lambda⁻¹ :=
    one_le_log_inv_of_le_exp_neg_one hlambda hsmall_exp
  have hlognu : 0 ≤ Real.log nu := Real.log_nonneg hnu
  have hlogmass : Real.log (lambda / nu)⁻¹ = Real.log lambda⁻¹ + Real.log nu :=
    log_inv_div_of_pos hlambda hnu0
  have hsqrtLower : Real.sqrt (Real.log lambda⁻¹) ≤
      Real.sqrt (Real.log (lambda / nu)⁻¹) := by
    apply Real.sqrt_le_sqrt
    rw [hlogmass]
    linarith
  have hsqrtUpper : Real.sqrt (Real.log (lambda / nu)⁻¹) ≤
      (1 + Real.sqrt (Real.log nu)) * Real.sqrt (Real.log lambda⁻¹) := by
    rw [hlogmass]
    exact sqrt_add_le_one_add_sqrt_mul_sqrt hL hlognu
  have hinvC0 : 0 ≤ C⁻¹ := inv_nonneg.mpr hC0.le
  have hinvnu0 : 0 ≤ nu⁻¹ := inv_nonneg.mpr hnu0.le
  have hKinv_le : K⁻¹ ≤ (nu * C)⁻¹ :=
    (inv_le_inv₀ hK0 (mul_pos hnu0 hC0)).2 hKprops.2
  constructor
  · calc
      K⁻¹ * Real.sqrt (Real.log lambda⁻¹) ≤
          (nu * C)⁻¹ * Real.sqrt (Real.log lambda⁻¹) :=
        mul_le_mul_of_nonneg_right hKinv_le (Real.sqrt_nonneg _)
      _ = nu⁻¹ * (C⁻¹ * Real.sqrt (Real.log lambda⁻¹)) := by
        field_simp
      _ ≤ nu⁻¹ * massiveResponseTrace D hmu := by
        apply mul_le_mul_of_nonneg_left _ hinvnu0
        exact (mul_le_mul_of_nonneg_left hsqrtLower hinvC0).trans hbase.1
      _ ≤ scaledMassiveResponseTrace D hnu0.le hlambda := hsand.1
  · calc
      scaledMassiveResponseTrace D hnu0.le hlambda ≤
          nu * massiveResponseTrace D hmu := hsand.2
      _ ≤ nu * (C * Real.sqrt (Real.log (lambda / nu)⁻¹)) :=
        mul_le_mul_of_nonneg_left hbase.2 hnu0.le
      _ ≤ nu * (C * ((1 + Real.sqrt (Real.log nu)) *
          Real.sqrt (Real.log lambda⁻¹))) := by
        apply mul_le_mul_of_nonneg_left _ hnu0.le
        exact mul_le_mul_of_nonneg_left hsqrtUpper hC0.le
      _ = K * Real.sqrt (Real.log lambda⁻¹) := by
        dsimp [K]
        ring

/-- Logarithm after passing from the base mass `lambda` to the scaled mass
`nu*lambda`. -/
lemma log_inv_mul_of_pos {nu lambda : ℝ} (hnu : 0 < nu) (hlambda : 0 < lambda) :
    Real.log (nu * lambda)⁻¹ = Real.log lambda⁻¹ - Real.log nu := by
  rw [show (nu * lambda)⁻¹ = lambda⁻¹ * nu⁻¹ by field_simp]
  rw [Real.log_mul (inv_ne_zero hlambda.ne') (inv_ne_zero hnu.ne'),
    Real.log_inv, Real.log_inv]
  ring

/-- The exponential threshold for the reverse logarithmic comparison. -/
lemma two_mul_log_le_log_inv_of_le_exp {nu lambda : ℝ}
    (hlambda : 0 < lambda)
    (hlambda_exp : lambda ≤ Real.exp (-(2 * Real.log nu))) :
    2 * Real.log nu ≤ Real.log lambda⁻¹ := by
  have hlog := (Real.log_le_iff_le_exp hlambda).2 hlambda_exp
  rw [Real.log_inv]
  linarith

/-- Reverse logarithmic loss, with the explicit universal factor `sqrt 2`. -/
lemma inv_sqrt_two_mul_sqrt_le_sqrt_sub_log {nu L : ℝ}
    (hlognu : 0 ≤ Real.log nu) (hL : 2 * Real.log nu ≤ L) :
    (Real.sqrt 2)⁻¹ * Real.sqrt L ≤
      Real.sqrt (L - Real.log nu) := by
  have hL0 : 0 ≤ L := by linarith
  have hhalf : L / 2 ≤ L - Real.log nu := by linarith
  have hsqrt := Real.sqrt_le_sqrt hhalf
  have hid : Real.sqrt (L / 2) = (Real.sqrt 2)⁻¹ * Real.sqrt L := by
    rw [Real.sqrt_div hL0, div_eq_mul_inv]
    ring
  rw [← hid]
  exact hsqrt

/-- Properties of the reverse transferred constant `sqrt 2 * nu * C`. -/
lemma scaledResponseReverseLogConstant_properties {nu C : ℝ}
    (hnu : 1 ≤ nu) (hC : 1 < C) :
    1 < Real.sqrt 2 * nu * C ∧ nu * C ≤ Real.sqrt 2 * nu * C := by
  have hsqrt : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
  have hnuC : 1 < nu * C := by nlinarith
  have hnonneg : 0 ≤ nu * C := zero_le_one.trans hnuC.le
  have hle : nu * C ≤ Real.sqrt 2 * (nu * C) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt.le) hnonneg]
  simpa only [mul_assoc] using And.intro (hnuC.trans_le hle) hle

/-- **Return from a fixed scaled symmetric rate to the unit-rate response.**

This is the direction needed when `celmass2` supplies estimates for
`scaledMassiveResponse`.  The threshold forces both `nu*lambda ≤ lambda0`
and `2*log(nu) ≤ log(lambda⁻¹)`.  The resulting unit-rate constant is exactly
`sqrt 2 * nu * C`; in particular it is independent of the mass. -/
theorem smallMassMassiveResponseLogBounds_of_scaled
    (D : StationaryModel) {nu C lambda0 : ℝ}
    (hnu : 1 ≤ nu) (hC : 1 < C) (hlambda0 : 0 < lambda0)
    (hresponse : SmallMassScaledMassiveResponseLogBounds D
      (lt_of_lt_of_le zero_lt_one hnu).le C lambda0) :
    0 < min (lambda0 / nu) (Real.exp (-(2 * Real.log nu))) ∧
      SmallMassMassiveResponseLogBounds D (Real.sqrt 2 * nu * C)
        (min (lambda0 / nu) (Real.exp (-(2 * Real.log nu)))) := by
  have hnu0 : 0 < nu := lt_of_lt_of_le zero_lt_one hnu
  have hC0 : 0 < C := zero_lt_one.trans hC
  let K : ℝ := Real.sqrt 2 * nu * C
  have hKprops : 1 < K ∧ nu * C ≤ K :=
    scaledResponseReverseLogConstant_properties hnu hC
  refine ⟨lt_min (div_pos hlambda0 hnu0) (Real.exp_pos _), ?_⟩
  intro lambda hlambda hsmall
  have hsmall_mass : lambda ≤ lambda0 / nu := hsmall.trans (min_le_left _ _)
  have hsmall_exp : lambda ≤ Real.exp (-(2 * Real.log nu)) :=
    hsmall.trans (min_le_right _ _)
  have hnulambda : 0 < nu * lambda := mul_pos hnu0 hlambda
  have hnulambda0 : nu * lambda ≤ lambda0 := by
    calc
      nu * lambda ≤ nu * (lambda0 / nu) :=
        mul_le_mul_of_nonneg_left hsmall_mass hnu0.le
      _ = lambda0 := by field_simp
  have hbase := hresponse (nu * lambda) hnulambda hnulambda0
  have hsand := scaledMassiveResponseTrace_base_sandwich D hnu hnulambda
  have hmass : nu * lambda / nu = lambda := by field_simp
  simp only [hmass] at hsand
  have hlognu : 0 ≤ Real.log nu := Real.log_nonneg hnu
  have hL : 2 * Real.log nu ≤ Real.log lambda⁻¹ :=
    two_mul_log_le_log_inv_of_le_exp hlambda hsmall_exp
  have hlogmass : Real.log (nu * lambda)⁻¹ =
      Real.log lambda⁻¹ - Real.log nu := log_inv_mul_of_pos hnu0 hlambda
  have hsqrtLower : (Real.sqrt 2)⁻¹ * Real.sqrt (Real.log lambda⁻¹) ≤
      Real.sqrt (Real.log (nu * lambda)⁻¹) := by
    rw [hlogmass]
    exact inv_sqrt_two_mul_sqrt_le_sqrt_sub_log hlognu hL
  have hsqrtUpper : Real.sqrt (Real.log (nu * lambda)⁻¹) ≤
      Real.sqrt (Real.log lambda⁻¹) := by
    apply Real.sqrt_le_sqrt
    rw [hlogmass]
    linarith
  have hinvnu0 : 0 ≤ nu⁻¹ := inv_nonneg.mpr hnu0.le
  have hinvC0 : 0 ≤ C⁻¹ := inv_nonneg.mpr hC0.le
  have hcoeff : K⁻¹ * Real.sqrt (Real.log lambda⁻¹) =
      nu⁻¹ * (C⁻¹ * ((Real.sqrt 2)⁻¹ * Real.sqrt (Real.log lambda⁻¹))) := by
    dsimp [K]
    field_simp [hnu0.ne', hC0.ne', ne_of_gt (Real.sqrt_pos.mpr (by norm_num : 0 < (2 : ℝ)))]
  constructor
  · calc
      K⁻¹ * Real.sqrt (Real.log lambda⁻¹) =
          nu⁻¹ * (C⁻¹ * ((Real.sqrt 2)⁻¹ * Real.sqrt (Real.log lambda⁻¹))) := hcoeff
      _ ≤ nu⁻¹ * (C⁻¹ * Real.sqrt (Real.log (nu * lambda)⁻¹)) := by
        apply mul_le_mul_of_nonneg_left _ hinvnu0
        exact mul_le_mul_of_nonneg_left hsqrtLower hinvC0
      _ ≤ nu⁻¹ * scaledMassiveResponseTrace D hnu0.le hnulambda :=
        mul_le_mul_of_nonneg_left hbase.1 hinvnu0
      _ ≤ nu⁻¹ * (nu * massiveResponseTrace D hlambda) :=
        mul_le_mul_of_nonneg_left hsand.2 hinvnu0
      _ = massiveResponseTrace D hlambda := by field_simp
  · calc
      massiveResponseTrace D hlambda = nu * (nu⁻¹ * massiveResponseTrace D hlambda) := by
        field_simp
      _ ≤ nu * scaledMassiveResponseTrace D hnu0.le hnulambda :=
        mul_le_mul_of_nonneg_left hsand.1 hnu0.le
      _ ≤ nu * (C * Real.sqrt (Real.log (nu * lambda)⁻¹)) :=
        mul_le_mul_of_nonneg_left hbase.2 hnu0.le
      _ ≤ nu * (C * Real.sqrt (Real.log lambda⁻¹)) := by
        apply mul_le_mul_of_nonneg_left _ hnu0.le
        exact mul_le_mul_of_nonneg_left hsqrtUpper hC0.le
      _ = (nu * C) * Real.sqrt (Real.log lambda⁻¹) := by ring
      _ ≤ K * Real.sqrt (Real.log lambda⁻¹) :=
        mul_le_mul_of_nonneg_right hKprops.2 (Real.sqrt_nonneg _)

/-- Actual moment assembly from the scaled small-mass response bounds.  The
remaining input is precisely the physical scaled response gate, not a bound on
a reversible proxy or a finite-period response. -/
theorem mainMomentStatement_fullPlane_of_scaledSmallMassResponse_actual
    (D : StationaryModel) (start : Lattice) {nu C lambda0 : ℝ}
    (hnu : 1 ≤ nu) (hC : 1 < C) (hlambda0 : 0 < lambda0)
    (hresponse : SmallMassScaledMassiveResponseLogBounds D
      (lt_of_lt_of_le zero_lt_one hnu).le C lambda0) :
    MainMomentStatement (fullPlaneAnnealedSecondMoment D start) := by
  obtain ⟨hthreshold, hunit⟩ := smallMassMassiveResponseLogBounds_of_scaled
    D hnu hC hlambda0 hresponse
  let lambda1 : ℝ := min
    (min (lambda0 / nu) (Real.exp (-(2 * Real.log nu)))) (1 / 2 : ℝ)
  have hlambda1 : 0 < lambda1 := lt_min hthreshold (by norm_num)
  have hlambda1_half : lambda1 ≤ (1 / 2 : ℝ) := min_le_right _ _
  have hunit1 : SmallMassMassiveResponseLogBounds D (Real.sqrt 2 * nu * C) lambda1 :=
    smallMassMassiveResponseLogBounds_mono_threshold D hunit (min_le_left _ _)
  have hK : 1 < Real.sqrt 2 * nu * C :=
    (scaledResponseReverseLogConstant_properties hnu hC).1
  exact mainMomentStatement_fullPlane_of_smallMassResponse_actual D start hK
    hlambda1 hlambda1_half hunit1

end

end SquareIce.FullPlaneWalk
