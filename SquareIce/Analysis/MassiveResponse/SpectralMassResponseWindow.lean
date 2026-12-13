/-
Finite spectral windows and a variational lower bound for massive response.

The reversible dual energy `a = hMinusEnergy V` is kept distinct from the
actual nonreversible response.  Finite spectral window estimates bound `a`
from both sides.  The exact Schur trial gives `a^2/(a+S) <= R`; consequently
an additional estimate on the dual skew energy `S` is needed for a square-root
logarithmic lower bound.  No actual upper square-root logarithmic estimate is
proved here.
-/
import SquareIce.Analysis.MassiveResponse.ActualSmallMassAssembly

open scoped BigOperators
open Filter Set

noncomputable section

namespace SquareIce.Analysis.DissipativeSkewPair

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- Dual energy of the skew part applied to the reversible minimizer. -/
def dualSkewEnergy {lambda : ℝ} (hlambda : 0 < lambda) (V : E) : ℝ :=
  P.hMinusEnergy hlambda (P.A ((P.hEquiv hlambda).symm V))

theorem dualSkewEnergy_nonneg {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    0 ≤ P.dualSkewEnergy hlambda V := by
  exact P.hMinusEnergy_nonneg hlambda _

/-- Exact one-dimensional Schur trial in the reversible minimizer direction.
Unlike the familiar upper bound `R <= a`, this gives a lower bound. -/
theorem dualEnergy_sq_div_add_dualSkewEnergy_le_resolventQuadratic
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    P.hMinusEnergy hlambda V ^ 2 /
        (P.hMinusEnergy hlambda V + P.dualSkewEnergy hlambda V) ≤
      P.resolventQuadratic hlambda V := by
  let x : E := (P.hEquiv hlambda).symm V
  let a : ℝ := P.hMinusEnergy hlambda V
  let s : ℝ := P.dualSkewEnergy hlambda V
  have hx : P.H lambda x = V := P.H_apply_inverse hlambda V
  have ha0 : 0 ≤ a := P.hMinusEnergy_nonneg hlambda V
  have hs0 : 0 ≤ s := P.dualSkewEnergy_nonneg hlambda V
  have hV : re ⟪V, x⟫_ℂ = a := rfl
  have hschur : P.schurEnergy hlambda x = a + s := by
    rw [schurEnergy]
    change re ⟪P.H lambda x, x⟫_ℂ + P.dualSkewEnergy hlambda V = a + s
    rw [hx]
    rfl
  rw [P.resolventQuadratic_eq_schurResponse]
  change a ^ 2 / (a + s) ≤ P.schurResponse hlambda V
  by_cases hzero : a + s = 0
  · have ha : a = 0 := by nlinarith
    have hs : s = 0 := by nlinarith
    simpa [ha, hs] using P.schurResponse_nonneg hlambda V
  · have hpos : 0 < a + s := lt_of_le_of_ne (add_nonneg ha0 hs0) (Ne.symm hzero)
    let t : ℝ := a / (a + s)
    have htrial := (P.schurResponse_isGreatest hlambda V).2
      ⟨((t : ℂ) • x), rfl⟩
    rw [P.schurObjective_real_smul, hschur, hV] at htrial
    have hid : 2 * t * a - t ^ 2 * (a + s) = a ^ 2 / (a + s) := by
      dsimp [t]
      field_simp
      ring
    change a ^ 2 / (a + s) ≤ P.schurResponse hlambda V
    rw [← hid]
    exact htrial

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.Analysis.DissipativeSkewPair

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- Consequence of the exact Schur trial when the skew dual energy is at most
`K*a*sqrt(a)`.  This is a lower bound, not an upper response comparison. -/
theorem sqrt_dualEnergy_div_le_resolventQuadratic
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) {K : ℝ}
    (hK : 0 ≤ K) (ha1 : 1 ≤ P.hMinusEnergy hlambda V)
    (hskew : P.dualSkewEnergy hlambda V ≤
      K * P.hMinusEnergy hlambda V * Real.sqrt (P.hMinusEnergy hlambda V)) :
    Real.sqrt (P.hMinusEnergy hlambda V) / (1 + K) ≤
      P.resolventQuadratic hlambda V := by
  let a : ℝ := P.hMinusEnergy hlambda V
  let s : ℝ := P.dualSkewEnergy hlambda V
  have ha0 : 0 ≤ a := by linarith
  have hs0 : 0 ≤ s := P.dualSkewEnergy_nonneg hlambda V
  have hKpos : 0 < 1 + K := by linarith
  have hsqrt0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hsqrt_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0
  have hsqrt1 : 1 ≤ Real.sqrt a := by nlinarith
  have hdenpos : 0 < a + s := by linarith
  have hdenle : a + s ≤ a * (1 + K) * Real.sqrt a := by
    dsimp [a, s] at hskew ⊢
    calc
      a + s ≤ a + K * a * Real.sqrt a := add_le_add_right hskew a
      _ ≤ a * (1 + K) * Real.sqrt a := by nlinarith
  have hlower := P.dualEnergy_sq_div_add_dualSkewEnergy_le_resolventQuadratic
    hlambda V
  change Real.sqrt a / (1 + K) ≤ P.resolventQuadratic hlambda V
  change a ^ 2 / (a + s) ≤ P.resolventQuadratic hlambda V at hlower
  apply le_trans ?_ hlower
  apply (le_div_iff₀ hdenpos).2
  calc
    Real.sqrt a / (1 + K) * (a + s) ≤
        Real.sqrt a / (1 + K) * (a * (1 + K) * Real.sqrt a) :=
      mul_le_mul_of_nonneg_left hdenle (div_nonneg hsqrt0 hKpos.le)
    _ = a ^ 2 := by
      field_simp [ne_of_gt hKpos]
      nlinarith

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.Analysis.SpectralWindow

variable {Θ : Type*}

/-- Finite spectral resolvent sum `sum w(theta)/(mu+Lambda(theta))`.
No spectral measure is constructed or asserted. -/
def resolventSum (T : Finset Θ) (mu : ℝ) (Lambda w : Θ → ℝ) : ℝ :=
  ∑ θ ∈ T, w θ / (mu + Lambda θ)

theorem resolventSum_nonneg (T : Finset Θ) {mu : ℝ} (hmu : 0 < mu)
    (Lambda w : Θ → ℝ) (hLambda : ∀ θ ∈ T, 0 ≤ Lambda θ)
    (hw : ∀ θ ∈ T, 0 ≤ w θ) :
    0 ≤ resolventSum T mu Lambda w := by
  unfold resolventSum
  apply Finset.sum_nonneg
  intro θ hθ
  exact div_nonneg (hw θ hθ) (add_nonneg hmu.le (hLambda θ hθ))

/-- A low spectral window gives a lower bound on the whole resolvent sum. -/
theorem inv_mul_bandMass_le_resolventSum
    (S T : Finset Θ) (hST : S ⊆ T) {mu kappa : ℝ}
    (hmu : 0 < mu) (hkappa : 0 ≤ kappa) (Lambda w : Θ → ℝ)
    (hLambda : ∀ θ ∈ T, 0 ≤ Lambda θ) (hw : ∀ θ ∈ T, 0 ≤ w θ)
    (hband : ∀ θ ∈ S, Lambda θ ≤ kappa * mu) :
    ((1 + kappa) * mu)⁻¹ * (∑ θ ∈ S, w θ) ≤
      resolventSum T mu Lambda w := by
  classical
  have hbig : 0 < (1 + kappa) * mu := mul_pos (by linarith) hmu
  have hpoint (θ : Θ) (hθ : θ ∈ S) :
      ((1 + kappa) * mu)⁻¹ * w θ ≤ w θ / (mu + Lambda θ) := by
    have hT := hST hθ
    have hden : 0 < mu + Lambda θ := add_pos_of_pos_of_nonneg hmu (hLambda θ hT)
    have hle : mu + Lambda θ ≤ (1 + kappa) * mu := by
      have := hband θ hθ
      nlinarith
    have hinv := inv_anti₀ hden hle
    rw [div_eq_mul_inv]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hinv (hw θ hT)
  unfold resolventSum
  calc
    ((1 + kappa) * mu)⁻¹ * (∑ θ ∈ S, w θ) =
        ∑ θ ∈ S, ((1 + kappa) * mu)⁻¹ * w θ := by rw [Finset.mul_sum]
    _ ≤ ∑ θ ∈ S, w θ / (mu + Lambda θ) := Finset.sum_le_sum hpoint
    _ ≤ ∑ θ ∈ T, w θ / (mu + Lambda θ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hST (fun θ hθ _ =>
        div_nonneg (hw θ hθ) (add_nonneg hmu.le (hLambda θ hθ)))

/-- Split at `Lambda = mu`: low mass controls the low part and the inverse
frequency moment controls the high part. -/
theorem resolventSum_le_low_div_add_high_inverse
    (T : Finset Θ) {mu : ℝ} (hmu : 0 < mu) (Lambda w : Θ → ℝ)
    (hLambda : ∀ θ ∈ T, 0 ≤ Lambda θ) (hw : ∀ θ ∈ T, 0 ≤ w θ) :
    resolventSum T mu Lambda w ≤
      (∑ θ ∈ T.filter (fun θ => Lambda θ ≤ mu), w θ / mu) +
        ∑ θ ∈ T.filter (fun θ => ¬ Lambda θ ≤ mu), w θ / Lambda θ := by
  classical
  have hpointLow (θ : Θ) (hθ : θ ∈ T.filter (fun θ => Lambda θ ≤ mu)) :
      w θ / (mu + Lambda θ) ≤ w θ / mu := by
    have hmem := Finset.mem_filter.mp hθ
    exact div_le_div_of_nonneg_left (hw θ hmem.1) hmu
      (le_add_of_nonneg_right (hLambda θ hmem.1))
  have hpointHigh (θ : Θ) (hθ : θ ∈ T.filter (fun θ => ¬ Lambda θ ≤ mu)) :
      w θ / (mu + Lambda θ) ≤ w θ / Lambda θ := by
    have hmem := Finset.mem_filter.mp hθ
    have hpos : 0 < Lambda θ := hmu.trans (lt_of_not_ge hmem.2)
    exact div_le_div_of_nonneg_left (hw θ hmem.1) hpos
      (le_add_of_nonneg_left hmu.le)
  have hsplit := Finset.sum_filter_add_sum_filter_not T
    (fun θ => Lambda θ ≤ mu) (fun θ => w θ / (mu + Lambda θ))
  unfold resolventSum
  rw [← hsplit]
  exact add_le_add (Finset.sum_le_sum hpointLow) (Finset.sum_le_sum hpointHigh)

/-- Two-sided bounds at any positive mass from a low-frequency window and
cumulative-mass/inverse-moment estimates.  `L` is arbitrary; choosing
`L = log(mu⁻¹)` gives the logarithmic formulation without further analysis. -/
theorem resolventSum_sandwich_of_mass_windows
    (S T : Finset Θ) (hST : S ⊆ T) {mu kappa L c C C' : ℝ}
    (hmu : 0 < mu) (hkappa : 0 ≤ kappa) (Lambda w : Θ → ℝ)
    (hLambda : ∀ θ ∈ T, 0 ≤ Lambda θ) (hw : ∀ θ ∈ T, 0 ≤ w θ)
    (hband : ∀ θ ∈ S, Lambda θ ≤ kappa * mu)
    (hlow : c * L * mu ≤ ∑ θ ∈ S, w θ)
    (hcumulative : (∑ θ ∈ T.filter (fun θ => Lambda θ ≤ mu), w θ) ≤
      C * L * mu)
    (hinverse : (∑ θ ∈ T.filter (fun θ => ¬ Lambda θ ≤ mu), w θ / Lambda θ) ≤
      C' * L) :
    (c / (1 + kappa)) * L ≤ resolventSum T mu Lambda w ∧
      resolventSum T mu Lambda w ≤ (C + C') * L := by
  classical
  have hbig : 0 < (1 + kappa) * mu := mul_pos (by linarith) hmu
  have hlower0 := inv_mul_bandMass_le_resolventSum S T hST hmu hkappa
    Lambda w hLambda hw hband
  have hlower1 : (c / (1 + kappa)) * L ≤
      ((1 + kappa) * mu)⁻¹ * (∑ θ ∈ S, w θ) := by
    calc
      (c / (1 + kappa)) * L = ((1 + kappa) * mu)⁻¹ * (c * L * mu) := by
        field_simp [ne_of_gt hmu, ne_of_gt hbig]
      _ ≤ ((1 + kappa) * mu)⁻¹ * (∑ θ ∈ S, w θ) :=
        mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hbig.le)
  have hsplit := resolventSum_le_low_div_add_high_inverse T hmu Lambda w hLambda hw
  have hlowdiv : (∑ θ ∈ T.filter (fun θ => Lambda θ ≤ mu), w θ / mu) ≤
      C * L := by
    calc
      (∑ θ ∈ T.filter (fun θ => Lambda θ ≤ mu), w θ / mu) =
          mu⁻¹ * (∑ θ ∈ T.filter (fun θ => Lambda θ ≤ mu), w θ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro θ hθ
        rw [div_eq_mul_inv, mul_comm]
      _ ≤ mu⁻¹ * (C * L * mu) :=
        mul_le_mul_of_nonneg_left hcumulative (inv_nonneg.mpr hmu.le)
      _ = C * L := by field_simp [ne_of_gt hmu]
  constructor
  · exact hlower1.trans hlower0
  · calc
      resolventSum T mu Lambda w ≤
          (∑ θ ∈ T.filter (fun θ => Lambda θ ≤ mu), w θ / mu) +
            ∑ θ ∈ T.filter (fun θ => ¬ Lambda θ ≤ mu), w θ / Lambda θ := hsplit
      _ ≤ C * L + C' * L := add_le_add hlowdiv hinverse
      _ = (C + C') * L := by ring

end SquareIce.Analysis.SpectralWindow

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair

variable (D : StationaryModel)

/-- Actual-response form of the one-dimensional Schur trial. -/
theorem dualEnergy_sq_div_add_dualSkewEnergy_le_massiveResponse
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    2 * (D.dissipativeSkewPair.hMinusEnergy hlambda V ^ 2 /
      (D.dissipativeSkewPair.hMinusEnergy hlambda V +
        D.dissipativeSkewPair.dualSkewEnergy hlambda V)) ≤
      D.massiveResponse hlambda V := by
  rw [D.massiveResponse_eq_two_schurResponse,
    ← D.dissipativeSkewPair.resolventQuadratic_eq_schurResponse]
  exact mul_le_mul_of_nonneg_left
    (D.dissipativeSkewPair.dualEnergy_sq_div_add_dualSkewEnergy_le_resolventQuadratic
      hlambda V) (by norm_num)

/-- A square-root lower bound for the actual massive response under the
explicit dual-skew-energy hypothesis. -/
theorem sqrt_dualEnergy_div_le_massiveResponse
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) {K : ℝ}
    (hK : 0 ≤ K) (ha1 : 1 ≤ D.dissipativeSkewPair.hMinusEnergy hlambda V)
    (hskew : D.dissipativeSkewPair.dualSkewEnergy hlambda V ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda V *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V)) :
    2 * Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V) / (1 + K) ≤
      D.massiveResponse hlambda V := by
  have h := D.dissipativeSkewPair.sqrt_dualEnergy_div_le_resolventQuadratic
    hlambda V hK ha1 hskew
  rw [D.dissipativeSkewPair.resolventQuadratic_eq_schurResponse] at h
  rw [D.massiveResponse_eq_two_schurResponse]
  calc
    2 * Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V) / (1 + K) =
        2 * (Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V) / (1 + K)) := by
      ring
    _ ≤ 2 * D.dissipativeSkewPair.schurResponse hlambda V :=
      mul_le_mul_of_nonneg_left h (by norm_num)

/-- Arithmetic passage from a lower dual-energy window `c*L <= a` to the
actual response.  Taking `L = log(mu⁻¹)` is the small-mass application. -/
theorem sqrt_mul_le_massiveResponse_of_dualEnergy
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) {c L K : ℝ}
    (hc : 0 ≤ c) (_hL : 0 ≤ L) (hK : 0 ≤ K)
    (ha1 : 1 ≤ D.dissipativeSkewPair.hMinusEnergy hlambda V)
    (hca : c * L ≤ D.dissipativeSkewPair.hMinusEnergy hlambda V)
    (hskew : D.dissipativeSkewPair.dualSkewEnergy hlambda V ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda V *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V)) :
    (2 * Real.sqrt c / (1 + K)) * Real.sqrt L ≤ D.massiveResponse hlambda V := by
  let a : ℝ := D.dissipativeSkewPair.hMinusEnergy hlambda V
  have ha0 : 0 ≤ a := by linarith
  have hKpos : 0 < 1 + K := by linarith
  have hsqrtmono : Real.sqrt (c * L) ≤ Real.sqrt a := Real.sqrt_le_sqrt hca
  have h := D.sqrt_dualEnergy_div_le_massiveResponse hlambda V hK ha1 hskew
  change (2 * Real.sqrt c / (1 + K)) * Real.sqrt L ≤ D.massiveResponse hlambda V
  change 2 * Real.sqrt a / (1 + K) ≤ D.massiveResponse hlambda V at h
  calc
    (2 * Real.sqrt c / (1 + K)) * Real.sqrt L =
        (2 / (1 + K)) * Real.sqrt (c * L) := by
      rw [Real.sqrt_mul hc]
      ring
    _ ≤ (2 / (1 + K)) * Real.sqrt a :=
      mul_le_mul_of_nonneg_left hsqrtmono (div_nonneg (by norm_num) hKpos.le)
    _ = 2 * Real.sqrt a / (1 + K) := by ring
    _ ≤ D.massiveResponse hlambda V := h

open SquareIce.FullPlaneWalk

/-- Two-axis trace lower bound.  The additive `2` is the free term in the
Green--Kubo trace, not a response estimate. -/
theorem sqrt_mul_le_massiveResponseTrace_of_dualEnergy
    {lambda : ℝ} (hlambda : 0 < lambda) {c L K : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (ha1 : ∀ i : Axis, 1 ≤ D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i))
    (hca : ∀ i : Axis, c * L ≤ D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i))
    (hskew : ∀ i : Axis, D.dissipativeSkewPair.dualSkewEnergy hlambda (D.phi i) ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i))) :
    2 + (4 * Real.sqrt c / (1 + K)) * Real.sqrt L ≤
      massiveResponseTrace D hlambda := by
  rw [massiveResponseTrace, Fin.sum_univ_two]
  have h0' := D.sqrt_mul_le_massiveResponse_of_dualEnergy hlambda (D.phi 0)
    hc hL hK (ha1 0) (hca 0) (hskew 0)
  have h1' := D.sqrt_mul_le_massiveResponse_of_dualEnergy hlambda (D.phi 1)
    hc hL hK (ha1 1) (hca 1) (hskew 1)
  calc
    2 + (4 * Real.sqrt c / (1 + K)) * Real.sqrt L =
        2 + ((2 * Real.sqrt c / (1 + K)) * Real.sqrt L +
          (2 * Real.sqrt c / (1 + K)) * Real.sqrt L) := by ring
    _ ≤ 2 + (D.massiveResponse hlambda (D.phi 0) + D.massiveResponse hlambda (D.phi 1)) :=
      add_le_add (le_refl 2) (add_le_add h0' h1')

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair

variable (D : StationaryModel)

/-- The proved coercive upper comparison, transported through a finite
spectral representation.  It is only an upper bound by the reversible proxy. -/
theorem massiveResponse_le_two_mul_resolventSum
    {Θ : Type*} {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H)
    (T : Finset Θ) (Lambda w : Θ → ℝ)
    (hspectral : D.dissipativeSkewPair.hMinusEnergy hlambda V =
      SpectralWindow.resolventSum T lambda Lambda w) :
    D.massiveResponse hlambda V ≤
      2 * SpectralWindow.resolventSum T lambda Lambda w := by
  rw [D.massiveResponse_eq_two_schurResponse,
    ← D.dissipativeSkewPair.resolventQuadratic_eq_schurResponse]
  rw [← hspectral]
  exact mul_le_mul_of_nonneg_left
    (D.dissipativeSkewPair.resolventQuadratic_le_hMinusEnergy hlambda V) (by norm_num)

/-- **Finite-spectral small-mass lower bridge for the actual response.**

The premises are deliberately the unproved physical inputs: an exact finite
spectral representation of the dual energy, the two mass-window estimates,
and control of the dual skew energy at the reversible minimizer.  The result
is only a lower `sqrt(log(lambda⁻¹))` bound; no matching upper bound follows. -/
theorem sqrt_log_le_massiveResponse_of_spectralWindow
    {Θ : Type*} {lambda : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    (i : Axis) (S T : Finset Θ) (hST : S ⊆ T) {kappa c C C' K : ℝ}
    (hkappa : 0 ≤ kappa) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (Lambda w : Θ → ℝ)
    (hLambda : ∀ θ ∈ T, 0 ≤ Lambda θ) (hw : ∀ θ ∈ T, 0 ≤ w θ)
    (hband : ∀ θ ∈ S, Lambda θ ≤ kappa * lambda)
    (hlow : c * Real.log lambda⁻¹ * lambda ≤ ∑ θ ∈ S, w θ)
    (hcumulative : (∑ θ ∈ T.filter (fun θ => Lambda θ ≤ lambda), w θ) ≤
      C * Real.log lambda⁻¹ * lambda)
    (hinverse : (∑ θ ∈ T.filter (fun θ => ¬ Lambda θ ≤ lambda), w θ / Lambda θ) ≤
      C' * Real.log lambda⁻¹)
    (hspectral : D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) =
      SpectralWindow.resolventSum T lambda Lambda w)
    (hscale1 : 1 ≤ (c / (1 + kappa)) * Real.log lambda⁻¹)
    (hskew : D.dissipativeSkewPair.dualSkewEnergy hlambda (D.phi i) ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i))) :
    (2 * Real.sqrt (c / (1 + kappa)) / (1 + K)) *
        Real.sqrt (Real.log lambda⁻¹) ≤ D.massiveResponse hlambda (D.phi i) := by
  classical
  have hwin := SpectralWindow.resolventSum_sandwich_of_mass_windows S T hST
    hlambda hkappa Lambda w hLambda hw hband hlow hcumulative hinverse
  have hca : (c / (1 + kappa)) * Real.log lambda⁻¹ ≤
      D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) := by
    rw [hspectral]
    exact hwin.1
  have ha1 : 1 ≤ D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) :=
    hscale1.trans hca
  have hL : 0 ≤ Real.log lambda⁻¹ := Real.log_nonneg ((one_le_inv₀ hlambda).2 hlambda1)
  have hcoeff : 0 ≤ c / (1 + kappa) := div_nonneg hc (by linarith)
  exact D.sqrt_mul_le_massiveResponse_of_dualEnergy hlambda (D.phi i)
    hcoeff hL hK ha1 hca hskew

end SquareIce.InfiniteVolume.StationaryModel
