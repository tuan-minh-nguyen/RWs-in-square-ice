import SquareIce.Probability.J1.SecondMoment
import SquareIce.Components.Radius.PhysicalCutoffVariance
import SquareIce.TorusLimit.DCHLRRLogConversion

/-!
# The manuscript transverse-energy normalization and the literal QIP scale

For a real-valued transverse-energy function `V`, the manuscript's amplitude is
`sqrt (V r)`, not `V r`.  Its spatial scale is
`sqrt T * sqrt (sqrt (V (sqrt T)))`.  This file identifies that expression
with the literal `paperSpatialScale`, including the squared-scale formula

`(paperSpatialScale (transverseEnergyAmplitude V) T)^2 =
  T * sqrt (V (sqrt T))`.

Consequently the paper's eventual two-sided estimate `V r ≍ log r`, with no
square root on `V`, yields exactly the squared-scale hypotheses consumed by
`QipMainMomentAssembly`.  That geometric/spectral estimate is retained as an
explicit input.  No spectral measure, cutoff field, DCHLRR input, QIP, or
unconditional moment theorem is constructed here.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume SquareIce.FullPlaneWalk

noncomputable section

/-- The scalar `sbar` in the paper: the square root of the transverse energy.
In particular, `transverseEnergyAmplitude V ^ 2 = V` only when `0 ≤ V`. -/
def transverseEnergyAmplitude (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.sqrt (V r)

/-- The manuscript formula `a_T = sqrt T * V(h_{≤ sqrt T})^(1/4)`, with the
fourth root written as two square roots. -/
def manuscriptSpatialScale (V : ℝ → ℝ) (T : ℝ≥0) : ℝ :=
  Real.sqrt (T : ℝ) *
    Real.sqrt (Real.sqrt (V (Real.sqrt (T : ℝ))))

@[simp] theorem transverseEnergyAmplitude_sq {V : ℝ → ℝ} {r : ℝ}
    (hV : 0 ≤ V r) : transverseEnergyAmplitude V r ^ 2 = V r := by
  exact Real.sq_sqrt hV

/-- The native QIP scale at `sqrt V` is literally the manuscript's `a_T`. -/
theorem paperSpatialScale_transverseEnergyAmplitude (V : ℝ → ℝ) (T : ℝ≥0) :
    paperSpatialScale (transverseEnergyAmplitude V) T = manuscriptSpatialScale V T := by
  rw [paperSpatialScale_eq, Real.sqrt_mul (by positivity : 0 ≤ (T : ℝ))]
  rfl

/-- The exact squared-scale identity.  The right side has `sqrt V`, not `V`:
this is the normalization distinction needed for the `t * sqrt (log t)` gate. -/
theorem paperSpatialScale_transverseEnergyAmplitude_sq (V : ℝ → ℝ) (T : ℝ≥0) :
    paperSpatialScale (transverseEnergyAmplitude V) T ^ 2 =
      (T : ℝ) * Real.sqrt (V (Real.sqrt (T : ℝ))) := by
  rw [paperSpatialScale_eq]
  exact Real.sq_sqrt (mul_nonneg (by positivity) (Real.sqrt_nonneg _))

/-- Eventual two-sided logarithmic bounds on the transverse energy give the
precise squared-scale bounds required by `QipMainMomentAssembly`.

The explicit output constants are `sqrt (c/2)` and `sqrt (C/2)`: the factor
`1/2` comes from `log (sqrt t) = (log t) / 2`, and the outer square root comes
from `a_T^2 = T * sqrt V`. -/
theorem eventual_transverseSpatialScale_sq_bounds_of_log
    (V : ℝ → ℝ) {c C R : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hV : ∀ r : ℝ, R ≤ r →
      c * Real.log r ≤ V r ∧ V r ≤ C * Real.log r) :
    ∃ c' C' T₀ : ℝ, 0 < c' ∧ 0 < C' ∧
      ∀ t : ℝ, T₀ ≤ t →
        c' * (t * Real.sqrt (Real.log t)) ≤
            (paperSpatialScale (transverseEnergyAmplitude V)
              (Real.toNNReal t)) ^ 2 ∧
          (paperSpatialScale (transverseEnergyAmplitude V)
              (Real.toNNReal t)) ^ 2 ≤
            C' * (t * Real.sqrt (Real.log t)) := by
  let S : ℝ := max 1 R
  have hS1 : 1 ≤ S := le_max_left _ _
  have hSR : R ≤ S := le_max_right _ _
  have hS : 0 < S := zero_lt_one.trans_le hS1
  refine ⟨Real.sqrt (c / 2), Real.sqrt (C / 2), S ^ 2,
    Real.sqrt_pos.2 (by positivity), Real.sqrt_pos.2 (by positivity), ?_⟩
  intro t ht
  have htSq : 0 < S ^ 2 := sq_pos_of_pos hS
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 1 ≤ t := by
    have hSS : S ≤ S ^ 2 := by nlinarith
    exact (hS1.trans hSS).trans ht
  have hsqrtS : S ≤ Real.sqrt t := by
    have h := Real.sqrt_le_sqrt ht
    rwa [Real.sqrt_sq hS.le] at h
  have hsqrtR : R ≤ Real.sqrt t := hSR.trans hsqrtS
  have hv := hV (Real.sqrt t) hsqrtR
  have hlog : Real.log (Real.sqrt t) = Real.log t / 2 := Real.log_sqrt ht0
  have hlower : (c / 2) * Real.log t ≤ V (Real.sqrt t) := by
    calc
      (c / 2) * Real.log t = c * Real.log (Real.sqrt t) := by rw [hlog]; ring
      _ ≤ V (Real.sqrt t) := hv.1
  have hupper : V (Real.sqrt t) ≤ (C / 2) * Real.log t := by
    calc
      V (Real.sqrt t) ≤ C * Real.log (Real.sqrt t) := hv.2
      _ = (C / 2) * Real.log t := by rw [hlog]; ring
  have hslower := Real.sqrt_le_sqrt hlower
  have hsupper := Real.sqrt_le_sqrt hupper
  have hcl : Real.sqrt ((c / 2) * Real.log t) =
      Real.sqrt (c / 2) * Real.sqrt (Real.log t) :=
    Real.sqrt_mul (by positivity : 0 ≤ c / 2) _
  have hCu : Real.sqrt ((C / 2) * Real.log t) =
      Real.sqrt (C / 2) * Real.sqrt (Real.log t) :=
    Real.sqrt_mul (by positivity : 0 ≤ C / 2) _
  simp only [Real.coe_toNNReal t ht0, paperSpatialScale_transverseEnergyAmplitude_sq]
  constructor
  · calc
      Real.sqrt (c / 2) * (t * Real.sqrt (Real.log t)) =
          t * Real.sqrt ((c / 2) * Real.log t) := by rw [hcl]; ring
      _ ≤ t * Real.sqrt (V (Real.sqrt t)) :=
        mul_le_mul_of_nonneg_left hslower ht0
  · calc
      t * Real.sqrt (V (Real.sqrt t)) ≤
          t * Real.sqrt ((C / 2) * Real.log t) :=
        mul_le_mul_of_nonneg_left hsupper ht0
      _ = Real.sqrt (C / 2) * (t * Real.sqrt (Real.log t)) := by rw [hCu]; ring

/-- Conditional corollary at the manuscript normalization.  Besides `qip`, the
only scale input is the stated eventual `V r ≍ log r` estimate; no comparison
between pointwise cutoff variance and transverse energy is asserted. -/
theorem mainMomentStatement_fullPlane_of_qip_transverseEnergy
    (D : StationaryModel) (V : ℝ → ℝ) {c C R : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hV : ∀ r : ℝ, R ≤ r →
      c * Real.log r ≤ V r ∧ V r ≤ C * Real.log r)
    (hqip : qip D (transverseEnergyAmplitude V)) :
    MainMomentStatement (fullPlaneAnnealedSecondMoment D 0) := by
  obtain ⟨c', C', T₀, hc', hC', hscale⟩ :=
    eventual_transverseSpatialScale_sq_bounds_of_log V hc hC hV
  exact mainMomentStatement_fullPlane_of_qip D (transverseEnergyAmplitude V)
    hc' hC' hscale hqip

/-- The original-height quantity on the right of the paper's `qhcomp`, with its
literal factor two and lattice point `floor r • e₁`. -/
def manuscriptHeightEnergy (μ : Measure Environment) (r : ℝ) : ℝ :=
  2 * SquareIce.TorusLimit.heightSecondMoment μ ((⌊r⌋, 0) : Lattice) 0

private lemma logL1Distance_floor_e1 {r : ℝ} (hr : 0 ≤ r) :
    SquareIce.TorusLimit.logL1Distance ((⌊r⌋, 0) : Lattice) 0 =
      Real.log (1 + (⌊r⌋ : ℝ)) := by
  have hfloor : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr hr
  simp [SquareIce.TorusLimit.logL1Distance, SquareIce.TorusLimit.l1Distance]
  rw [abs_of_nonneg (by exact_mod_cast hfloor : 0 ≤ (⌊r⌋ : ℝ))]

/-- The sourced DCHLRR estimate, transported through the native zero-winding
cluster theorem, gives logarithmic bounds for the exact original-height energy
in `qhcomp`.  This theorem says nothing by itself about a cutoff field or its
transverse energy. -/
theorem manuscriptHeightEnergy_eventual_log_of_dchlrr_zeroWinding
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : Tendsto (SquareIce.TorusLimit.zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (hinput : SquareIce.TorusLimit.PositiveLogTorusDCHLRRInput) :
    ∃ c C R : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, R ≤ r →
      c * Real.log r ≤ manuscriptHeightEnergy (π : Measure Environment) r ∧
        manuscriptHeightEnergy (π : Measure Environment) r ≤ C * Real.log r := by
  obtain ⟨K, hK, hH⟩ :=
    SquareIce.TorusLimit.zeroWinding_log_height_variance_of_dchlrr_of_cluster
      hφ hlim hinput
  refine ⟨2 * K⁻¹, 4 * K, 2, by positivity, by positivity, ?_⟩
  intro r hr
  have hr0 : 0 ≤ r := by linarith
  have hfloor0 : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr hr0
  have hraw := hH ((⌊r⌋, 0) : Lattice) 0
  rw [logL1Distance_floor_e1 hr0] at hraw
  have hfloor_le : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
  have hlog_lower : Real.log r ≤ Real.log (1 + (⌊r⌋ : ℝ)) := by
    apply Real.log_le_log (by linarith)
    simpa only [add_comm] using (Int.lt_floor_add_one r).le
  have hlog_upper : Real.log (1 + (⌊r⌋ : ℝ)) ≤ 2 * Real.log r := by
    have hpos : 0 < 1 + (⌊r⌋ : ℝ) := by exact_mod_cast (by omega : 0 < 1 + ⌊r⌋)
    have hsquare : 1 + (⌊r⌋ : ℝ) ≤ r ^ 2 := by nlinarith
    have h := Real.log_le_log hpos hsquare
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  unfold manuscriptHeightEnergy
  constructor
  · calc
      (2 * K⁻¹) * Real.log r = 2 * (K⁻¹ * Real.log r) := by ring
      _ ≤ 2 * (K⁻¹ * Real.log (1 + (⌊r⌋ : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlog_lower (inv_nonneg.mpr hK.le)) (by norm_num)
      _ ≤ 2 * SquareIce.TorusLimit.heightSecondMoment (π : Measure Environment)
          ((⌊r⌋, 0) : Lattice) 0 := mul_le_mul_of_nonneg_left hraw.1 (by norm_num)
  · calc
      2 * SquareIce.TorusLimit.heightSecondMoment (π : Measure Environment)
          ((⌊r⌋, 0) : Lattice) 0 ≤
          2 * (K * Real.log (1 + (⌊r⌋ : ℝ))) :=
        mul_le_mul_of_nonneg_left hraw.2 (by norm_num)
      _ ≤ 2 * (K * (2 * Real.log r)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlog_upper hK.le) (by norm_num)
      _ = (4 * K) * Real.log r := by ring

/-- DCHLRR alone bounds only the original height energy.  If the paper's
separate `qhcomp` estimate is supplied with an additive constant `K₀`, then
its error is absorbed into the logarithm and gives the exact `qsize` bounds
for transverse energy.  The `qhcomp` premise is the still-missing geometric
identification; it is not proved or treated as a consequence of DCHLRR here. -/
theorem transverseEnergy_eventual_log_of_dchlrr_zeroWinding_of_qhcomp
    (V : ℝ → ℝ) {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : Tendsto (SquareIce.TorusLimit.zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (hinput : SquareIce.TorusLimit.PositiveLogTorusDCHLRRInput)
    {K₀ R : ℝ} (_hK₀ : 0 ≤ K₀)
    (hqhcomp : ∀ r : ℝ, R ≤ r →
      |V r - manuscriptHeightEnergy (π : Measure Environment) r| ≤ K₀) :
    ∃ c C R' : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, R' ≤ r →
      c * Real.log r ≤ V r ∧ V r ≤ C * Real.log r := by
  obtain ⟨c, C, R₀, hc, hC, hH⟩ :=
    manuscriptHeightEnergy_eventual_log_of_dchlrr_zeroWinding hφ hlim hinput
  let S : ℝ := max R (max R₀ (max 2
    (max (Real.exp (2 * K₀ / c)) (Real.exp K₀))))
  refine ⟨c / 2, C + 1, S, by positivity, by positivity, ?_⟩
  intro r hr
  have hR : R ≤ r := (le_max_left _ _).trans hr
  have hR₀ : R₀ ≤ r :=
    (le_max_left _ _).trans ((le_max_right R _).trans hr)
  have hr2 : 2 ≤ r :=
    (le_max_left _ _).trans ((le_max_right R₀ _).trans ((le_max_right R _).trans hr))
  have hexpLower : Real.exp (2 * K₀ / c) ≤ r :=
    (le_max_left _ _).trans ((le_max_right 2 _).trans
      ((le_max_right R₀ _).trans ((le_max_right R _).trans hr)))
  have hexpUpper : Real.exp K₀ ≤ r :=
    (le_max_right _ _).trans ((le_max_right 2 _).trans
      ((le_max_right R₀ _).trans ((le_max_right R _).trans hr)))
  have hrpos : 0 < r := by linarith
  have hlog_nonneg : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hbigLower : 2 * K₀ ≤ c * Real.log r := by
    have h := Real.log_le_log (Real.exp_pos (2 * K₀ / c)) hexpLower
    rw [Real.log_exp] at h
    have hc' : 0 < c⁻¹ := inv_pos.mpr hc
    have hmul := mul_le_mul_of_nonneg_left h hc.le
    calc
      2 * K₀ = c * (2 * K₀ / c) := by field_simp
      _ ≤ c * Real.log r := hmul
  have hbigUpper : K₀ ≤ Real.log r := by
    have h := Real.log_le_log (Real.exp_pos K₀) hexpUpper
    simpa only [Real.log_exp] using h
  have hH' := hH r hR₀
  have hq := abs_le.mp (hqhcomp r hR)
  have hlo : c * Real.log r - K₀ ≤ V r := by linarith
  have hup : V r ≤ C * Real.log r + K₀ := by linarith
  constructor
  · have hcl : c / 2 * Real.log r ≤ c * Real.log r - K₀ := by
      nlinarith [hbigLower, hlog_nonneg, _hK₀]
    exact hcl.trans hlo
  · calc
      V r ≤ C * Real.log r + K₀ := hup
      _ ≤ C * Real.log r + Real.log r := add_le_add (le_refl _) hbigUpper
      _ = (C + 1) * Real.log r := by ring

/-- The complete deterministic bridge at the actual native DCHLRR interface.
The weak-cluster and positive-log torus estimates remain explicit sourced
inputs; `qhcomp` remains the separate native geometric obligation. -/
theorem eventual_transverseSpatialScale_sq_bounds_of_dchlrr_zeroWinding_of_qhcomp
    (V : ℝ → ℝ) {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : Tendsto (SquareIce.TorusLimit.zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (hinput : SquareIce.TorusLimit.PositiveLogTorusDCHLRRInput)
    {K₀ R : ℝ} (hK₀ : 0 ≤ K₀)
    (hqhcomp : ∀ r : ℝ, R ≤ r →
      |V r - manuscriptHeightEnergy (π : Measure Environment) r| ≤ K₀) :
    ∃ c' C' T₀ : ℝ, 0 < c' ∧ 0 < C' ∧
      ∀ t : ℝ, T₀ ≤ t →
        c' * (t * Real.sqrt (Real.log t)) ≤
            (paperSpatialScale (transverseEnergyAmplitude V)
              (Real.toNNReal t)) ^ 2 ∧
          (paperSpatialScale (transverseEnergyAmplitude V)
              (Real.toNNReal t)) ^ 2 ≤
            C' * (t * Real.sqrt (Real.log t)) := by
  obtain ⟨c, C, R', hc, hC, hV⟩ :=
    transverseEnergy_eventual_log_of_dchlrr_zeroWinding_of_qhcomp
      V hφ hlim hinput hK₀ hqhcomp
  exact eventual_transverseSpatialScale_sq_bounds_of_log V hc hC hV

/-- At the manuscript normalization, `qip` plus DCHLRR supplied through a
zero-winding cluster and the separate `qhcomp` comparison yields the literal
moment statement.  No implication `qip ⇒ qhcomp`, no identification of `π`
with `D.π`, and no unconditional physical estimate is asserted. -/
theorem mainMomentStatement_fullPlane_of_qip_transverseEnergy_of_dchlrr_zeroWinding
    (D : StationaryModel) (V : ℝ → ℝ)
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : Tendsto (SquareIce.TorusLimit.zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (hinput : SquareIce.TorusLimit.PositiveLogTorusDCHLRRInput)
    {K₀ R : ℝ} (hK₀ : 0 ≤ K₀)
    (hqhcomp : ∀ r : ℝ, R ≤ r →
      |V r - manuscriptHeightEnergy (π : Measure Environment) r| ≤ K₀)
    (hqip : qip D (transverseEnergyAmplitude V)) :
    MainMomentStatement (fullPlaneAnnealedSecondMoment D 0) := by
  obtain ⟨c, C, T₀, hc, hC, hscale⟩ :=
    eventual_transverseSpatialScale_sq_bounds_of_dchlrr_zeroWinding_of_qhcomp
      V hφ hlim hinput hK₀ hqhcomp
  exact mainMomentStatement_fullPlane_of_qip D (transverseEnergyAmplitude V)
    hc hC hscale hqip

end
end SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.Components.FiniteGeometryLaw

variable {ι A V Ω : Type*} [PseudoMetricSpace A]
variable [Fintype ι] [DecidableEq ι] [Fintype Ω]
variable (Λ : FiniteGeometryLaw ι A V Ω)

/-- The original QIP normalization, evaluated at the physical cutoff amplitude,
retains both square roots and the radius `sqrt T` exactly. -/
theorem paperSpatialScale_physicalSbar (x : V) (T : ℝ≥0) :
    FullPlaneWalk.QuenchedJ1.paperSpatialScale (Λ.physicalSbar x) T =
      Real.sqrt (T : ℝ) *
        Real.sqrt (Real.sqrt (Λ.cutoffVariance (Real.sqrt (T : ℝ)) x)) := by
  rw [FullPlaneWalk.QuenchedJ1.paperSpatialScale_eq,
    Real.sqrt_mul (by positivity : 0 ≤ (T : ℝ))]
  rfl

end SquareIce.Components.FiniteGeometryLaw
