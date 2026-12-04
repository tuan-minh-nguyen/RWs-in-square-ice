/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaCenteredWholeInteriorCoupling

/-!
# Protected origin coupling to the exact contiguous-cell rate

The protected finite power and second large-domain resampling are invoked at
the origin. Native translation then produces every centred coupling. The
natural exterior radius `floor (rObs*d/T)` has a proved two-sided denominator
comparison when `2*T ≤ d`, giving tolerance `(2*P*2^α)*(T/d)^α` with no loss of
the protected factor of two.
-/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace SquareIce.RaySpinka.CenteredWholeInteriorCoupling

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.RaySpinka NativeCellCovariance NativeColoringCoupling
open SquareIce.RaySpinka.WholeInteriorLimit
open SquareIce.RaySpinka.WholeInteriorPower
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.SecondLargeDomain.Client

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Increase only the numerical upper bound on the same coupling. -/
def ProperInteriorExteriorCoupling.withTolerance
    {μ : ProbabilityMeasure ProperColoring} {S : Set Lattice}
    {I : Finset Lattice} {ε δ : ℝ}
    (c : ProperInteriorExteriorCoupling μ S I ε) (hε : ε ≤ δ) :
    ProperInteriorExteriorCoupling μ S I δ where
  law := c.law
  map_fst := c.map_fst
  map_snd := c.map_snd
  independent := c.independent
  disagreement_le := c.disagreement_le.trans hε

/-- The exact constant after absorbing the denominator loss. -/
noncomputable def cellProtectedRateConstant (P α : ℝ) : ℝ :=
  2 * P * (2 : ℝ) ^ α

/-- A natural exterior radius compatible with the real contiguous-cell ratio. -/
noncomputable def cellExteriorRadius (rObs : ℕ) (d T : ℝ) : ℕ :=
  Nat.floor ((rObs : ℝ) * d / T)

/-- Choosing `Rext = floor (rObs*d/T)` makes the raw protected ratio at most
`2*T/d`. The same calculation proves the positive natural-radius side
conditions required by the protected theorem. -/
theorem cellExteriorRadius_spec {rObs : ℕ} {d T : ℝ}
    (hrObs : 0 < rObs) (hT : 0 < T) (hd : 0 < d) (hlarge : 2 * T ≤ d) :
    0 < cellExteriorRadius rObs d T ∧
      rObs ≤ cellExteriorRadius rObs d T ∧
      (rObs : ℝ) / (cellExteriorRadius rObs d T : ℕ) ≤ (2 * T) / d := by
  let x : ℝ := (rObs : ℝ) * d / T
  let t : ℕ := cellExteriorRadius rObs d T
  have hr : 0 < (rObs : ℝ) := by exact_mod_cast hrObs
  have hxge : ((2 * rObs : ℕ) : ℝ) ≤ x := by
    have hdT : (2 : ℝ) ≤ d / T := (le_div_iff₀ hT).mpr (by nlinarith)
    calc
      ((2 * rObs : ℕ) : ℝ) = (rObs : ℝ) * 2 := by push_cast; ring
      _ ≤ (rObs : ℝ) * (d / T) :=
        mul_le_mul_of_nonneg_left hdT hr.le
      _ = x := by dsimp [x]; ring
  have ht2 : 2 * rObs ≤ t := by
    exact Nat.le_floor hxge
  have hrt : rObs ≤ t := by omega
  have ht : 0 < t := lt_of_lt_of_le hrObs hrt
  have htr : 0 < (t : ℝ) := by exact_mod_cast ht
  have hxt : x < (t : ℝ) + 1 := by
    exact Nat.lt_floor_add_one x
  have hx2 : x ≤ 2 * (t : ℝ) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hmul : (rObs : ℝ) * d ≤ 2 * (t : ℝ) * T := by
    apply (div_le_iff₀ hT).mp
    simpa only [x] using hx2
  refine ⟨ht, hrt, ?_⟩
  apply (div_le_div_iff₀ htr hd).mpr
  nlinarith

/-- The observation-power radius used for arrow support of radius `r`: its
colour support is contained in the cube of radius `r+1`. -/
def protectedObservationRadius (r : ℕ) : ℕ := r + 1

/-- The associated compatible exterior radius for an arrow-support radius
`r` and a real contiguous-cell ratio `T/d`. -/
noncomputable def compatibleCellExteriorRadius (r : ℕ) (d T : ℝ) : ℕ :=
  cellExteriorRadius (protectedObservationRadius r) d T

/-- The canonical `rObs = r+1` specialization of the floor-radius bounds. -/
theorem compatibleCellExteriorRadius_spec {r : ℕ} {d T : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hlarge : 2 * T ≤ d) :
    0 < compatibleCellExteriorRadius r d T ∧
      protectedObservationRadius r ≤ compatibleCellExteriorRadius r d T ∧
      (protectedObservationRadius r : ℝ) /
        (compatibleCellExteriorRadius r d T : ℕ) ≤ (2 * T) / d := by
  exact cellExteriorRadius_spec (Nat.succ_pos r) hT hd hlarge

/-- Literal absorption of the protected ratio into the exact real ratio
`T/d`. -/
theorem protected_tolerance_le_cell {P α : ℝ} {rObs t : ℕ} {d T : ℝ}
    (hP : 0 ≤ P) (hα : 0 ≤ α) (hrObs : 0 < rObs) (hrt : rObs ≤ t)
    (hT : 0 < T) (hd : 0 < d)
    (hratio : (rObs : ℝ) / (t : ℕ) ≤ (2 * T) / d) :
    2 * (P * ((rObs : ℝ) / t) ^ α) ≤
      cellProtectedRateConstant P α * (T / d) ^ α := by
  have ht : 0 < (t : ℝ) := by
    have : 0 < t := lt_of_lt_of_le hrObs hrt
    exact_mod_cast this
  have hrpow := Real.rpow_le_rpow
    (div_nonneg (by exact_mod_cast hrObs.le) ht.le) hratio hα
  calc
    2 * (P * ((rObs : ℝ) / t) ^ α) ≤
        2 * (P * (((2 * T) / d) ^ α)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrpow hP) (by norm_num)
    _ = cellProtectedRateConstant P α * (T / d) ^ α := by
      rw [show (2 * T) / d = 2 * (T / d) by ring,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg hT.le hd.le)]
      simp only [cellProtectedRateConstant]
      ring

/-- Complete protected/second-resampling/full-plane composition at the origin,
followed by native translation and the exact contiguous-cell tolerance. All
finite adaptive-process, exhaustion and exterior-factorization hypotheses are
the original ones at the literal exterior cube of radius `t-1`. -/
theorem nonempty_centeredFamily_of_protected_secondResampling
    {X Y : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]
    [∀ n, Nonempty (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace (Y n)]
    [∀ n, MeasurableSingletonClass (X n)] [∀ n, MeasurableSingletonClass (Y n)]
    (p : ∀ n, PMF (X n × Y n))
    (pad : ∀ n, X n → Lattice → ZMod 3)
    (hpad : ∀ n, Measurable (pad n)) (cmp : ∀ n, Y n → X n)
    (hproper : ∀ n x, IsProperColoring (pad n x))
    (ℱ : ∀ n, Filtration ℕ (inferInstance : MeasurableSpace (X n × Y n)))
    {prime : ∀ n, ℕ → X n × Y n → Option (Finset Lattice)}
    {success : ∀ n, ℕ → X n × Y n → Prop} {C₀ r : ℕ}
    {state : ∀ n, ℕ → X n × Y n → AdaptiveLoopState 0}
    {high low : ∀ n, ℕ → X n × Y n → (Lattice → ℤ)}
    {rObs t : ℕ} {theta M b epsilon ell K : ℝ}
    (μ : ProbabilityMeasure ProperColoring) (D : ℕ → Set Lattice)
    (hμ : Tendsto (fun n =>
        (pmfProbabilityMeasure ((p n).map Prod.fst)).map (hpad n).aemeasurable)
      atTop (𝓝 (μ.map measurable_subtype_coe.aemeasurable)))
    (hD : ∀ s : Lattice, ∀ᶠ n in atTop, s ∈ D n)
    (hfactor : ∀ n, SecondLargeDomain.ExteriorFactorization (p n)
      (fun x (s : ↥(D n \ (colorCube 0 (t - 1) : Set Lattice))) => pad n x s.1))
    (hprime : ∀ n i ω, (state n i ω).prime = prime n i ω)
    (hsuccess : ∀ n i ω, success n i ω →
      CommonZeroHeightLoop (state n i ω) (high n i ω) (low n i ω))
    (hcolors : ∀ n i ω z,
      ((finiteProtectedColors (pad n) (cmp n) (hproper n) i ω).1.1 z =
        (((commonZeroHeightPair (state n i ω) (high n i ω) (low n i ω)).1 z : ℤ) :
          ZMod 3)) ∧
      ((finiteProtectedColors (pad n) (cmp n) (hproper n) i ω).2.1 z =
        (((commonZeroHeightPair (state n i ω) (high n i ω) (low n i ω)).2 z : ℤ) :
          ZMod 3)))
    (hB : ∀ n j, MeasurableSet[ℱ n (2 * j)]
      (protectedNonSuccessEvent 0 (prime n) (success n) C₀ (r + 1) (2 * j)))
    (hcond : ∀ n j, ∀ᵐ ω ∂((p n).toMeasure.restrict
        (protectedNonSuccessEvent 0 (prime n) (success n) C₀ (r + 1) (2 * j))),
      (condExpKernel (mΩ := inferInstance) (p n).toMeasure (ℱ n (2 * j)) ω).real
        (protectedNonSuccessEvent 0 (prime n) (success n) C₀ (r + 1)
          (2 * (j + 1))) ≤ 1 - b)
    (hscaleExit : ∀ n, (p n).toMeasure.real
      (protectedScaleExitEvent 0 (prime n) (success n) C₀ (r + 1)
        (protectedHorizon epsilon ell)) ≤
      Real.exp (-theta * ell) * M ^ (protectedHorizon epsilon ell))
    (hC : 1 ≤ C₀) (hrObs : 0 < rObs) (hrt : rObs ≤ t)
    (htheta : 0 < theta) (hM : 1 ≤ M)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hepsilon : 0 < epsilon) (hepsM : epsilon * Real.log M ≤ theta / 2)
    (hell : 0 ≤ ell)
    (hscale : -Real.log ((rObs : ℝ) / t) / Real.log 2 ≤ ell + K)
    (htrans : ∀ a : Lattice, MeasurePreserving (nativeColorTranslate (-a)) μ μ)
    {d T : ℝ} (hT : 0 < T) (hd : 0 < d)
    (hratio : (rObs : ℝ) / (t : ℕ) ≤ (2 * T) / d) :
    Nonempty (∀ a : Lattice, ProperInteriorExteriorCoupling μ
      (outsideColorCube a (t - 1)) (observationColorSupport a r)
      (cellProtectedRateConstant (protectedPowerConstant theta b epsilon K)
        (protectedPowerAlpha theta b epsilon) * (T / d) ^
          protectedPowerAlpha theta b epsilon)) := by
  obtain ⟨c₀⟩ : Nonempty (ProperInteriorExteriorCoupling μ
      (Set.univ \ (colorCube 0 (t - 1) : Set Lattice))
      (observationColorSupport 0 r)
      (2 * (protectedPowerConstant theta b epsilon K *
        ((rObs : ℝ) / t) ^ (protectedPowerAlpha theta b epsilon)))) :=
    nonempty_properInteriorExteriorCoupling_of_protected_secondResampling
      p pad hpad cmp hproper ℱ (v := 0) (rObs := rObs) (t := t)
      μ D (colorCube 0 (t - 1) : Set Lattice) hμ hD hfactor
      hprime hsuccess hcolors hB hcond hscaleExit hC hrObs hrt htheta hM
      hb0 hb1 hepsilon hepsM hell hscale
  let base : ProperInteriorExteriorCoupling μ
      (outsideColorCube 0 (t - 1)) (observationColorSupport 0 r)
      (2 * (protectedPowerConstant theta b epsilon K *
        ((rObs : ℝ) / t) ^ (protectedPowerAlpha theta b epsilon))) := by
    simpa only [outsideColorCube_eq_univ_diff] using c₀
  have hP : 0 ≤ protectedPowerConstant theta b epsilon K := by
    unfold protectedPowerConstant
    positivity
  have hα : 0 ≤ protectedPowerAlpha theta b epsilon :=
    (protectedPowerAlpha_pos htheta hb0 hb1 hepsilon).le
  have hε := protected_tolerance_le_cell hP hα hrObs hrt hT hd hratio
  let adjusted := ProperInteriorExteriorCoupling.withTolerance base hε
  exact ⟨fun a => ProperInteriorExteriorCoupling.translateZeroTo a (htrans a) adjusted⟩

end

end SquareIce.RaySpinka.CenteredWholeInteriorCoupling
