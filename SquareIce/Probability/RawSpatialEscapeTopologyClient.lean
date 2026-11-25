import SquareIce.Probability.RawSpatialEscapeTopology

/-!
# A non-dyadic nonconstant bounded-path range client

On the native horizon `[0,5/7]`, the path `t ↦ t` has exact radius `5/7`.
It reaches the closed threshold `5/7`, does not strictly exceed it, strictly
exceeds `1/2`, and has all values in the open unit ball.  The radius is also
proved not to have the form `z / 2^n` with integer `z`.
-/

open Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace SquareIce.FullPlaneWalk.RawSpatialEscapeTopologyClient

open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.FullPlaneWalk.RawSpatialEscapeTopology

noncomputable section

/-- A real dyadic rational, without silently restricting the integer numerator. -/
def IsDyadicReal (x : ℝ) : Prop := ∃ z : ℤ, ∃ n : ℕ, x = z / (2 : ℝ) ^ n

/-- `5/7` is not dyadic. -/
theorem not_isDyadicReal_five_div_seven : ¬ IsDyadicReal (5 / 7 : ℝ) := by
  rintro ⟨z, n, hzn⟩
  have hp2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hr : (5 : ℝ) * (2 : ℝ) ^ n = z * 7 := by
    exact (div_eq_div_iff (by norm_num) hp2).1 hzn
  have hrZ : (5 : ℤ) * (2 : ℤ) ^ n = z * 7 := by
    exact_mod_cast hr
  have hdZ : (7 : ℤ) ∣ (5 : ℤ) * (2 : ℤ) ^ n := by
    refine ⟨z, ?_⟩
    exact hrZ.trans (mul_comm z 7)
  have hp7 : Prime (7 : ℤ) := by
    rw [Int.prime_iff_natAbs_prime]
    norm_num
  rcases (hp7.dvd_mul).1 hdZ with h5 | hpow
  · norm_num at h5
  · have h2 : (7 : ℤ) ∣ 2 := hp7.dvd_of_dvd_pow hpow
    norm_num at h2

/-- The selected non-dyadic horizon. -/
def nonDyadicHorizon : ℝ≥0 := 5 / 7

/-- The right endpoint of the selected horizon. -/
def nonDyadicEndpoint : Horizon nonDyadicHorizon :=
  ⟨(5 / 7 : ℝ), by norm_num [nonDyadicHorizon]⟩

/-- A nonconstant continuous real path on the selected horizon. -/
def nonconstantPath : ContinuousHorizonPath nonDyadicHorizon ℝ :=
  ⟨fun t => t.1, continuous_subtype_val⟩

@[simp] theorem nonconstantPath_apply (t : Horizon nonDyadicHorizon) :
    nonconstantPath t = t.1 := rfl

@[simp] theorem nonconstantPath_endpoint : nonconstantPath nonDyadicEndpoint = (5 / 7 : ℝ) := by
  rfl

/-- The displayed path is not the constant zero path. -/
theorem nonconstantPath_ne_const_zero :
    nonconstantPath ≠ ContinuousMap.const _ (0 : ℝ) := by
  intro h
  have hend := ContinuousMap.congr_fun h nonDyadicEndpoint
  change (5 / 7 : ℝ) = 0 at hend
  norm_num at hend

/-- The exact continuous-map range radius is the non-dyadic value `5/7`. -/
theorem continuousPathRadius_nonconstantPath :
    continuousPathRadius (0 : ℝ) nonconstantPath = (5 / 7 : ℝ) := by
  apply le_antisymm
  · rw [continuousPathRadius_le_iff]
    intro t
    rw [Real.dist_eq, nonconstantPath_apply, sub_zero, abs_of_nonneg t.2.1]
    simpa [nonDyadicHorizon] using t.2.2
  · have h := dist_le_continuousPathRadius (0 : ℝ) nonconstantPath nonDyadicEndpoint
    change dist (5 / 7 : ℝ) 0 ≤ continuousPathRadius 0 nonconstantPath at h
    norm_num [Real.dist_eq] at h ⊢
    exact h

/-- The selected path strictly escapes radius `1/2`. -/
theorem nonconstantPath_mem_strictEscape_half :
    nonconstantPath ∈ continuousStrictEscapeEvent (0 : ℝ) (1 / 2 : ℝ) := by
  change (1 / 2 : ℝ) < continuousPathRadius 0 nonconstantPath
  rw [continuousPathRadius_nonconstantPath]
  norm_num

/-- It does not strictly escape its exact attained radius. -/
theorem nonconstantPath_not_mem_strictEscape_self :
    nonconstantPath ∉ continuousStrictEscapeEvent (0 : ℝ) (5 / 7 : ℝ) := by
  change ¬ (5 / 7 : ℝ) < continuousPathRadius 0 nonconstantPath
  rw [continuousPathRadius_nonconstantPath]
  exact lt_irrefl _

/-- The same boundary radius belongs to closed nonescape, demonstrating the
strict-versus-closed convention on an attained maximum. -/
theorem nonconstantPath_mem_nonescape_self :
    nonconstantPath ∈ continuousNonescapeEvent (0 : ℝ) (5 / 7 : ℝ) := by
  change continuousPathRadius 0 nonconstantPath ≤ (5 / 7 : ℝ)
  rw [continuousPathRadius_nonconstantPath]

/-- The explicit integer range bound selects `N = 1`. -/
theorem nonconstantPath_range_bound_one (t : Horizon nonDyadicHorizon) :
    dist (nonconstantPath t) 0 < 1 := by
  exact (continuousPathRadius_lt_iff (0 : ℝ) nonconstantPath 1).1
    (by rw [continuousPathRadius_nonconstantPath]; norm_num) t

/-- The non-dyadic horizon is positive. -/
theorem nonDyadicHorizon_pos : 0 < nonDyadicHorizon := by
  norm_num [nonDyadicHorizon]

end
end SquareIce.FullPlaneWalk.RawSpatialEscapeTopologyClient
