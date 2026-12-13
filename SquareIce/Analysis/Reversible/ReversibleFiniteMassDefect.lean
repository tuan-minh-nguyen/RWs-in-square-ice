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

Exact finite-mass resolvent defects and their physical response consequence.

The two-mass calculation is independent new code.  It uses the coercive
self-adjoint/skew interface whose public provenance is
`nitromannitol/Lattice-Probability` at commit
`0b6994229ccf31047ae7b654ecbec59496594700` (Apache-2.0), together with the
root's proved reversible derivative and actual ice-rule bounds.  The exact
identity quantifies the finite left secant by the `H_mu`-energy of the
difference of the two reversible minimizers.  It supplies a new finite-mass
input to response/ladder analysis, not a small-mass asymptotic.
-/
import SquareIce.Analysis.Reversible.ReversibleResolventConvexity

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct
open Set

noncomputable section

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- The symmetric resolvent equation between two positive masses. -/
lemma H_sub_dualResolvent_apply {lambda mu : ℝ}
    (hlambda : 0 < lambda) (hmu : 0 < mu) (V : E) :
    P.H mu (P.dualResolvent mu V - P.dualResolvent lambda V) =
      ((lambda - mu : ℝ) : ℂ) • P.dualResolvent lambda V := by
  rw [P.dualResolvent_eq_hInverse hmu, P.dualResolvent_eq_hInverse hlambda]
  let x : E := (P.hEquiv hmu).symm V
  let y : E := (P.hEquiv hlambda).symm V
  change P.H mu (x - y) = ((lambda - mu : ℝ) : ℂ) • y
  have hx : P.H mu x = V := P.H_apply_inverse hmu V
  have hy : P.H lambda y = V := P.H_apply_inverse hlambda V
  have hmass : P.H mu y - P.H lambda y = ((mu - lambda : ℝ) : ℂ) • y := by
    simp only [H, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    push_cast
    module
  calc
    P.H mu (x - y) = V - P.H mu y := by rw [map_sub, hx]
    _ = P.H lambda y - P.H mu y := by rw [hy]
    _ = -(P.H mu y - P.H lambda y) := by abel
    _ = -(((mu - lambda : ℝ) : ℂ) • y) := by rw [hmass]
    _ = ((lambda - mu : ℝ) : ℂ) • y := by push_cast; module

/-- Exact two-minimizer form of a reversible energy increment. -/
theorem dualEnergy_sub_eq_mass_mul_cross {lambda mu : ℝ}
    (hlambda : 0 < lambda) (hmu : 0 < mu) (V : E) :
    P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda =
      (lambda - mu) * re ⟪P.dualResolvent lambda V, P.dualResolvent mu V⟫_ℂ := by
  let x : E := P.dualResolvent mu V
  let y : E := P.dualResolvent lambda V
  have hdiff := P.H_sub_dualResolvent_apply hlambda hmu V
  have hx : P.H mu x = V := by
    dsimp [x]
    rw [P.dualResolvent_eq_hInverse hmu]
    exact P.H_apply_inverse hmu V
  change P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda =
    (lambda - mu) * re ⟪y, x⟫_ℂ
  rw [dualEnergyAtMass, dualEnergyAtMass]
  change re ⟪V, x⟫_ℂ - re ⟪V, y⟫_ℂ = (lambda - mu) * re ⟪y, x⟫_ℂ
  calc
    re ⟪V, x⟫_ℂ - re ⟪V, y⟫_ℂ = re ⟪V, x - y⟫_ℂ := by
      rw [inner_sub_right, map_sub]
    _ = re ⟪P.H mu x, x - y⟫_ℂ := by rw [hx]
    _ = re ⟪x, P.H mu (x - y)⟫_ℂ := P.re_inner_H_symm mu x (x - y)
    _ = re ⟪x, ((lambda - mu : ℝ) : ℂ) • y⟫_ℂ := by
      rw [hdiff]
    _ = (lambda - mu) * re ⟪x, y⟫_ℂ := by
      rw [inner_smul_right]
      exact RCLike.re_ofReal_mul (K := ℂ) (lambda - mu) ⟪x, y⟫_ℂ
    _ = (lambda - mu) * re ⟪y, x⟫_ℂ := by rw [inner_re_symm]

/-- The exact finite-mass secant defect.  The second term is a genuine
`H_mu`-energy, hence nonnegative; no differentiation or spectral measure is
used. -/
theorem dualEnergy_sub_eq_mass_mul_norm_sq_add_defect {lambda mu : ℝ}
    (hlambda : 0 < lambda) (hmu : 0 < mu) (V : E) :
    P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda =
      (lambda - mu) * ‖P.dualResolvent lambda V‖ ^ 2 +
        P.hEnergy mu (P.dualResolvent mu V - P.dualResolvent lambda V) := by
  let x : E := P.dualResolvent mu V
  let y : E := P.dualResolvent lambda V
  have hdiff := P.H_sub_dualResolvent_apply hlambda hmu V
  have hcross := P.dualEnergy_sub_eq_mass_mul_cross hlambda hmu V
  change P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda =
    (lambda - mu) * ‖y‖ ^ 2 + P.hEnergy mu (x - y)
  have henergy : P.hEnergy mu (x - y) =
      (lambda - mu) * (re ⟪y, x⟫_ℂ - ‖y‖ ^ 2) := by
    calc
      P.hEnergy mu (x - y) =
          re ⟪((lambda - mu : ℝ) : ℂ) • y, x - y⟫_ℂ := by
        rw [hEnergy]
        change re ⟪P.H mu (x - y), x - y⟫_ℂ = _
        rw [hdiff]
      _ = re ((starRingEnd ℂ) ((lambda - mu : ℝ) : ℂ) * ⟪y, x - y⟫_ℂ) := by
        rw [inner_smul_left]
      _ = (lambda - mu) * re ⟪y, x - y⟫_ℂ := by
        rw [Complex.conj_ofReal]
        exact RCLike.re_ofReal_mul (K := ℂ) (lambda - mu) ⟪y, x - y⟫_ℂ
      _ = (lambda - mu) * (re ⟪y, x⟫_ℂ - re ⟪y, y⟫_ℂ) := by
        rw [inner_sub_right, map_sub]
      _ = (lambda - mu) * (re ⟪y, x⟫_ℂ - ‖y‖ ^ 2) := by
        rw [inner_self_eq_norm_sq]
  rw [henergy]
  change P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda =
    (lambda - mu) * ‖y‖ ^ 2 +
      (lambda - mu) * (re ⟪y, x⟫_ℂ - ‖y‖ ^ 2)
  change P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda =
    (lambda - mu) * re ⟪y, x⟫_ℂ at hcross
  linarith

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- The derivative at the right endpoint is one summand of the exact finite
left increment, rather than merely a convexity bound. -/
theorem dualEnergy_sub_eq_mass_mul_neg_deriv_add_defect {lambda mu : ℝ}
    (hlambda : 0 < lambda) (hmu : 0 < mu) (V : E) :
    P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda =
      (lambda - mu) * (-deriv (fun nu : ℝ => P.dualEnergyAtMass V nu) lambda) +
        P.hEnergy mu (P.dualResolvent mu V - P.dualResolvent lambda V) := by
  rw [P.dualEnergy_sub_eq_mass_mul_norm_sq_add_defect hlambda hmu V,
    P.deriv_dualEnergyAtMass_eq_neg_norm_dualResolvent_sq hlambda V]
  ring

/-- The right-resolvent norm is controlled by the exact finite left secant. -/
theorem mass_mul_norm_dualResolvent_sq_le_dualEnergy_sub {lambda mu : ℝ}
    (hlambda : 0 < lambda) (hmu : 0 < mu) (V : E) :
    (lambda - mu) * ‖P.dualResolvent lambda V‖ ^ 2 ≤
      P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda := by
  rw [P.dualEnergy_sub_eq_mass_mul_norm_sq_add_defect hlambda hmu V]
  exact le_add_of_nonneg_right (P.hEnergy_nonneg hmu.le _)

/-- A secant form of monotonicity of the reversible dual energy. -/
theorem dualEnergyAtMass_le_of_lt {lambda mu : ℝ}
    (hlambda : 0 < lambda) (hmu : 0 < mu) (hmulambda : mu < lambda) (V : E) :
    P.dualEnergyAtMass V lambda ≤ P.dualEnergyAtMass V mu := by
  have hnonneg : 0 ≤ (lambda - mu) * ‖P.dualResolvent lambda V‖ ^ 2 :=
    mul_nonneg (sub_pos.mpr hmulambda).le (sq_nonneg _)
  have hident := P.dualEnergy_sub_eq_mass_mul_norm_sq_add_defect hlambda hmu V
  have henergy : 0 ≤ P.hEnergy mu
      (P.dualResolvent mu V - P.dualResolvent lambda V) :=
    P.hEnergy_nonneg hmu.le _
  linarith

/-- **Mass-scaled dual-skew bound with its exact transition defect.**  No
left-increment window is assumed: the window is an identity of the reversible
resolvent, and only the operator-specific bound `hA` is used. -/
theorem mass_mul_dualSkewEnergy_add_four_defect_le_four_dualEnergy_sub
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu)
    (hmulambda : mu < lambda) (V : E)
    (hA : ∀ v : E, ‖P.A v‖ ^ 2 ≤ 4 * P.hEnergy lambda v) :
    (lambda - mu) * P.dualSkewEnergy hlambda V +
        4 * P.hEnergy mu (P.dualResolvent mu V - P.dualResolvent lambda V) ≤
      4 * (P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda) := by
  have hskew : P.dualSkewEnergy hlambda V ≤
      4 * ‖P.dualResolvent lambda V‖ ^ 2 := by
    rw [P.dualResolvent_eq_hInverse hlambda]
    exact P.dualSkewEnergy_le_four_norm_sq_reversibleMinimizer hlambda V hA
  have hd : 0 ≤ lambda - mu := (sub_pos.mpr hmulambda).le
  have hscaled := mul_le_mul_of_nonneg_left hskew hd
  have hident := P.dualEnergy_sub_eq_mass_mul_norm_sq_add_defect hlambda hmu V
  nlinarith

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

noncomputable section

variable (D : StationaryModel)

/-- The exact transition-defect bound specialized to the literal square-ice
ice-rule estimate. -/
theorem mass_mul_dualSkewEnergy_add_four_defect_le_four_dualEnergy_sub
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu)
    (hmulambda : mu < lambda) (V : D.H) :
    let P := D.dissipativeSkewPair
    (lambda - mu) * P.dualSkewEnergy hlambda V +
        4 * P.hEnergy mu (P.dualResolvent mu V - P.dualResolvent lambda V) ≤
      4 * (P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda) := by
  let P := D.dissipativeSkewPair
  have hskew : P.dualSkewEnergy hlambda V ≤
      4 * ‖P.dualResolvent lambda V‖ ^ 2 := by
    rw [P.dualResolvent_eq_hInverse hlambda]
    exact dualSkewEnergy_le_four_mul_norm_sq_reversibleMinimizer D hlambda V
  have hd : 0 ≤ lambda - mu := (sub_pos.mpr hmulambda).le
  have hscaled := mul_le_mul_of_nonneg_left hskew hd
  have hident := P.dualEnergy_sub_eq_mass_mul_norm_sq_add_defect hlambda hmu V
  dsimp only
  nlinarith

/-- **Two-mass physical response lower bound.**  This is an unconditional
polynomial consequence of the exact Schur trial and the finite-mass resolvent
identity.  It retains the reversible transition defect and has no arbitrary
`K`, no derivative-window premise, and no vanishing-denominator case split in
its statement. -/
theorem two_mass_mul_dualEnergy_sq_le_massiveResponse_mul_twoMassDenominator
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu)
    (hmulambda : mu < lambda) (V : D.H) :
    let P := D.dissipativeSkewPair
    2 * (lambda - mu) * P.hMinusEnergy hlambda V ^ 2 ≤
      D.massiveResponse hlambda V *
        ((lambda - mu) * P.hMinusEnergy hlambda V +
          4 * (P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda) -
          4 * P.hEnergy mu (P.dualResolvent mu V - P.dualResolvent lambda V)) := by
  let P := D.dissipativeSkewPair
  let a : ℝ := P.hMinusEnergy hlambda V
  let s : ℝ := P.dualSkewEnergy hlambda V
  let e : ℝ := P.hEnergy mu (P.dualResolvent mu V - P.dualResolvent lambda V)
  let d : ℝ := lambda - mu
  have ha : 0 ≤ a := P.hMinusEnergy_nonneg hlambda V
  have hs : 0 ≤ s := P.dualSkewEnergy_nonneg hlambda V
  have hR : 0 ≤ D.massiveResponse hlambda V := D.massiveResponse_nonneg hlambda V
  have hd : 0 < d := sub_pos.mpr hmulambda
  have hlower := D.dualEnergy_sq_div_add_dualSkewEnergy_le_massiveResponse hlambda V
  change 2 * (a ^ 2 / (a + s)) ≤ D.massiveResponse hlambda V at hlower
  have hpoly : 2 * a ^ 2 ≤ D.massiveResponse hlambda V * (a + s) := by
    by_cases hzero : a + s = 0
    · have ha0 : a = 0 := by nlinarith
      have hs0 : s = 0 := by nlinarith
      simp [ha0, hs0]
    · have hpos : 0 < a + s := lt_of_le_of_ne (add_nonneg ha hs) (Ne.symm hzero)
      rw [show 2 * (a ^ 2 / (a + s)) = (2 * a ^ 2) / (a + s) by ring] at hlower
      exact (div_le_iff₀ hpos).mp hlower
  have hscaledpoly := mul_le_mul_of_nonneg_left hpoly hd.le
  have hwindow : d * s + 4 * e ≤
      4 * (P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda) := by
    exact D.mass_mul_dualSkewEnergy_add_four_defect_le_four_dualEnergy_sub
      hlambda hmu hmulambda V
  have hden : D.massiveResponse hlambda V * (d * (a + s)) ≤
      D.massiveResponse hlambda V *
        (d * a + 4 * (P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda) - 4 * e) := by
    apply mul_le_mul_of_nonneg_left _ hR
    nlinarith
  change 2 * d * a ^ 2 ≤ D.massiveResponse hlambda V *
    (d * a + 4 * (P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda) - 4 * e)
  calc
    2 * d * a ^ 2 = d * (2 * a ^ 2) := by ring
    _ ≤ d * (D.massiveResponse hlambda V * (a + s)) := hscaledpoly
    _ = D.massiveResponse hlambda V * (d * (a + s)) := by ring
    _ ≤ _ := hden

end

end SquareIce.InfiniteVolume.StationaryModel
