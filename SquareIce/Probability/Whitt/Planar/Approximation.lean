import Mathlib.Topology.Metrizable.ContinuousMap
import SquareIce.Probability.Whitt.Planar.Brownian
import SquareIce.Probability.Whitt.Scalar.Approximation
import SquareIce.Probability.J1.CorrectorRemoval

/-! # Approximation in the planar Skorokhod space

We compare the original path and the two interpolated components at identical
times. We choose one sequence of deterministic grids for both components, with
a lower bound on the number of intervals in each row.
-/

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.Whitt.Planar

open Scalar (gridPolygon gridPolygon_error)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem stronglyMeasurable_restoredPolygon
    (T : ℝ≥0) (hT : 0 < T) (H : ℝ≥0) (hle : H ≤ T) (M N : ℝ≥0 → Ω → ℝ)
    (hM : ∀ t, Measurable (M t)) (hN : ∀ t, Measurable (N t)) (k : ℕ) :
    StronglyMeasurable (fun ω =>
      restorePath T hT H hle ((gridPolygon M k ω).prodMk (gridPolygon N k ω))) := by
  have hm : Measurable (gridPolygon M k) :=
    measurable_arrayPolygon k _ fun i => (hM _).sub (hM _)
  have hn : Measurable (gridPolygon N k) :=
    measurable_arrayPolygon k _ fun i => (hN _).sub (hN _)
  exact (continuous_restorePath T hT H hle).comp_stronglyMeasurable
    (continuous_pairPath.measurable.comp (hm.prodMk hn)).stronglyMeasurable

private theorem scaled_error_le {t J ε x y u v : ℝ} (ht : 0 < t) (hJ : 0 ≤ J) (hε : 0 < ε)
    (hx : |x - u| ≤ 2 * √(4 * J + ε / (16 * t)))
    (hy : |y - v| ≤ 2 * √(4 * J + ε / (16 * t))) :
    dist (WithLp.toLp 2 (√t * x, √t * y)) (WithLp.toLp 2 (√t * u, √t * v)) ≤
      √(16 * (2 * t * J) + ε / 2) := by
  apply Real.le_sqrt_of_sq_le
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  change (√t * x - √t * u) ^ 2 + (√t * y - √t * v) ^ 2 ≤ _
  rw [← mul_sub, ← mul_sub, mul_pow, mul_pow, Real.sq_sqrt ht.le, ← sq_abs (x - u),
    ← sq_abs (y - v)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 2) ht.le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy 2) ht.le)).trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  apply le_of_eq
  field_simp
  ring

/-- If both normalized components have squared jumps bounded by an integrable
variable with expectation tending to zero, we can choose one mesh for each row
on which their joint interpolation approximates the original paths in probability.
The same conclusion holds on any finer regular grids. -/
theorem exists_grid_approximation {P : Measure Ω} [IsProbabilityMeasure P]
    (T : ℝ≥0) (hT : 0 < T) (H : ℝ≥0) (hle : H ≤ T)
    (M N : ℕ → ℝ≥0 → Ω → ℝ) (Y : ℕ → Ω → CadlagInterval H (WithLp 2 (ℝ × ℝ)))
    (hY : ∀ n, StronglyMeasurable (Y n))
    (he : ∀ n ω (t : Horizon H), Y n ω t = WithLp.toLp 2
      (√(T : ℝ) * M n ⟨(restoreTime T hT H hle t).1, (restoreTime T hT H hle t).2.1⟩ ω,
       √(T : ℝ) * N n ⟨(restoreTime T hT H hle t).1, (restoreTime T hT H hle t).2.1⟩ ω))
    (hmeasM : ∀ n t, Measurable (M n t)) (hmeasN : ∀ n t, Measurable (N n t))
    (h0M : ∀ n, M n 0 =ᵐ[P] 0) (h0N : ∀ n, N n 0 =ᵐ[P] 0)
    (hrM : ∀ n, ∀ᵐ ω ∂P, ∀ s, ContinuousWithinAt (fun u => M n u ω) (Ioi s) s)
    (hrN : ∀ n, ∀ᵐ ω ∂P, ∀ s, ContinuousWithinAt (fun u => N n u ω) (Ioi s) s)
    (hlM : ∀ n, ∀ᵐ ω ∂P, ∀ s, ∃ l, Tendsto (fun u => M n u ω) (𝓝[<] s) (𝓝 l))
    (hlN : ∀ n, ∀ᵐ ω ∂P, ∀ s, ∃ l, Tendsto (fun u => N n u ω) (𝓝[<] s) (𝓝 l))
    {J : ℕ → Ω → ℝ}
    (hJ : ∀ n, Integrable (J n) P) (hJ0 : ∀ n, 0 ≤ᵐ[P] J n)
    (hjM : ∀ n, ∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ≥0) 1,
      (M n s ω - Function.leftLim (fun u => M n u ω) s) ^ 2 ≤ J n ω)
    (hjN : ∀ n, ∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ≥0) 1,
      (N n s ω - Function.leftLim (fun u => N n u ω) s) ^ 2 ≤ J n ω)
    (hlim : Tendsto (fun n => ∫ ω, J n ω ∂P) atTop (𝓝 0)) :
    ∃ R : ℕ → ℕ, ∀ r : ℕ → ℕ, (∀ n, R n ≤ r n) →
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.real {ω | ε ≤ j1Dist (Y n ω)
        (restorePath T hT H hle
          ((gridPolygon (M n) (r n) ω).prodMk (gridPolygon (N n) (r n) ω)))}) atTop (𝓝 0) := by
  let D n k ω := j1Dist (Y n ω)
    (restorePath T hT H hle ((gridPolygon (M n) k ω).prodMk (gridPolygon (N n) k ω)))
  have ht : 0 < (T : ℝ) := hT
  have hDm n k : Measurable (D n k) :=
    ((hY n).edist (stronglyMeasurable_restoredPolygon T hT H hle (M n) (N n)
      (hmeasM n) (hmeasN n) k)).measurable.ennreal_toReal
  have hD n k ω : D n k ω ∈ Icc (0 : ℝ) 1 := ⟨j1Dist_nonneg _ _, j1Dist_le_one _ _⟩
  refine Scalar.exists_grid_distance (J := fun n ω => 2 * (T : ℝ) * J n ω)
    (fun n => (hJ n).const_mul _) ?_ ?_ D hDm hD ?_
  · intro n
    filter_upwards [hJ0 n] with ω hω
    exact mul_nonneg (by positivity) hω
  · simp only [integral_const_mul]
    simpa using hlim.const_mul (2 * (T : ℝ))
  intro n
  filter_upwards [h0M n, h0N n, hrM n, hrN n, hlM n, hlN n, hJ0 n, hjM n, hjN n]
    with ω hM hN hr hr' hl hl' hpos hj hj'
  intro ε hε
  change 0 ≤ J n ω at hpos
  have hδ : 0 < ε / (16 * (T : ℝ)) := by positivity
  filter_upwards [gridPolygon_error (M := M n) (ω := ω) hM hr hl hpos hj hδ,
    gridPolygon_error (M := N n) (ω := ω) hN hr' hl' hpos hj' hδ] with k hk hk'
  have hb : D n k ω ≤ √(16 * (2 * (T : ℝ) * J n ω) + ε / 2) := by
    refine (j1Dist_le_identityPathDist _ _).trans ?_
    apply ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _)
    refine iSup_le fun t => (min_le_right _ _).trans ?_
    rw [edist_dist, he, OrderIso.refl_apply, restorePath_apply, ContinuousMap.prod_eval]
    exact ENNReal.ofReal_le_ofReal
      (scaled_error_le ht hpos hε (hk (restoreTime T hT H hle t)) (hk' (restoreTime T hT H hle t)))
  have hs := pow_le_pow_left₀ (hD n k ω).1 hb 2
  rw [Real.sq_sqrt (by positivity)] at hs
  exact hs.trans_lt (add_lt_add_right (half_lt_self hε) _)

end SquareIce.Whitt.Planar
