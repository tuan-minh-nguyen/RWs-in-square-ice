import SquareIce.Probability.QuenchedJ1AnnealedEndpointMoments
import Mathlib.Probability.Process.Predictable
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Predictable covariations for the planar martingale limit

We state the jump and convergence conditions in Whitt, Theorem 2.1(ii),
equations (4) and (6), and pass from a deterministic distributional limit
to convergence in probability.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal
open SquareIce.InfiniteVolume SquareIce.FullPlaneWalk

namespace SquareIce.Whitt.Planar

/-- The maximum absolute jump of a real path on `0 < t ≤ T`, using Mathlib's
literal strict left limit. This is Whitt's `J(X,T)`, including the value at an
endpoint discontinuity. -/
noncomputable def realPathMaxJump (X : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ :=
  sSup (Set.range fun t : Set.Ioc (0 : ℝ≥0) T =>
    |X t.1 - Function.leftLim X t.1|)

/-- Expected maximal bracket jumps exist and are asymptotically negligible on
every fixed positive horizon and for every coordinate pair. -/
def CorrectedBracketJumpCondition
    (B : ℕ → Axis → Axis → ℝ≥0 → (RateTwoClockSpace × (ℕ → Choice)) → ℝ)
    (P : Measure (RateTwoClockSpace × (ℕ → Choice))) : Prop :=
  (∀ n i j T, Integrable (fun z => realPathMaxJump (fun t => B n i j t z) T) P) ∧
    ∀ (i j : Axis) (T : ℝ≥0), 0 < T → Tendsto (fun n =>
      ∫ z, realPathMaxJump (fun t => B n i j t z) T ∂P) atTop (𝓝 0)

/-- Convergence of each predictable covariation at every positive time. -/
def CorrectedBracketConvergence
    (B : ℕ → Axis → Axis → ℝ≥0 → (RateTwoClockSpace × (ℕ → Choice)) → ℝ)
    (P : Measure (RateTwoClockSpace × (ℕ → Choice))) [IsProbabilityMeasure P] : Prop :=
  ∀ (i j : Axis) (t : ℝ≥0), 0 < t → TendstoInDistribution
    (fun n z => B n i j t z) atTop
    (fun _ : Unit => if i = j then (t : ℝ) else 0)
    (fun _ => P) (Measure.dirac ())

/-- A deterministic distributional limit of real random variables is also a
limit in probability. -/
theorem tendstoInMeasure_of_tendstoInDistribution_const_real
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (c : ℝ)
    (h : TendstoInDistribution X atTop (fun _ : Unit => c)
      (fun _ => μ) (Measure.dirac ())) :
    TendstoInMeasure μ X atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let F : Set ℝ := {x | ε ≤ dist x c}
  have hF : IsClosed F := isClosed_le (by fun_prop) (by fun_prop)
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
  have hmap (n : ℕ) :
      (μ.map (X n)) F = μ {z | ε ≤ dist (X n z) c} := by
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hF.measurableSet]
    rfl
  have hzero : ((Measure.dirac () : Measure Unit).map (fun _ : Unit => c)) F = 0 := by
    rw [Measure.map_dirac]
    simp [Measure.dirac_apply' _ hF.measurableSet, F, hε, not_le.mpr]
  change Tendsto (fun n => μ {z | ε ≤ dist (X n z) c}) atTop (𝓝 0)
  apply tendsto_of_le_liminf_of_limsup_le zero_le
  have heq : (fun n => (μ.map (X n)) F) =
      (fun n => μ {z | ε ≤ dist (X n z) c}) := funext hmap
  rw [← heq]
  refine hlim.trans_eq ?_
  change ((Measure.dirac () : Measure Unit).map (fun _ : Unit => c)) F = 0
  exact hzero

end SquareIce.Whitt.Planar
