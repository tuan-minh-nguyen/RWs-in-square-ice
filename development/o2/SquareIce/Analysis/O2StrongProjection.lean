import SquareIce.Analysis.O2ProjectionFatou
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# O2: strong convergence of the massive gradient projection

We use the variational identity for the positive-mass normal equation and
density in the closure of the range, without operator-norm convergence or a
spectral gap. The application below uses the actual augmented walk resolvent.
The two-forward-component identification is treated separately.
Pending elaboration and axiom audit.
-/

open scoped InnerProduct InnerProductSpace ComplexConjugate Topology
open InnerProductSpace RCLike Filter

namespace SquareIce.Analysis.O2StrongProjection

noncomputable section

variable {H V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Exact comparison of the regularized least-squares functional at its
normal-equation solution and an arbitrary competitor. -/
theorem normalEquation_energy_identity (A : H →L[ℂ] V)
    (μ : ℝ) (u v : H) (b : V)
    (h : A.adjoint (A u) + (μ : ℂ) • u = A.adjoint b) :
    ‖A v - b‖ ^ 2 + μ * ‖v‖ ^ 2 =
      ‖A u - b‖ ^ 2 + μ * ‖u‖ ^ 2 +
        ‖A (v - u)‖ ^ 2 + μ * ‖v - u‖ ^ 2 := by
  have hn : A.adjoint (A u - b) = ((-μ : ℝ) : ℂ) • u := by
    rw [map_sub, ← h, Complex.ofReal_neg, neg_smul]
    abel
  have hcross : re ⟪A u - b, A (v - u)⟫_ℂ =
      -μ * re ⟪u, v - u⟫_ℂ := by
    rw [← A.adjoint_inner_left, hn, inner_smul_left, Complex.conj_ofReal]
    exact RCLike.re_ofReal_mul (K := ℂ) (-μ) _
  have hv : A v - b = (A u - b) + A (v - u) := by
    rw [map_sub]
    abel
  have hu : v = u + (v - u) := by abel
  calc
    ‖A v - b‖ ^ 2 + μ * ‖v‖ ^ 2 =
      ‖(A u - b) + A (v - u)‖ ^ 2 + μ * ‖u + (v - u)‖ ^ 2 := by
        rw [← hv, ← hu]
    _ = _ := by
      rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), hcross]
      ring

/-- The error in the fitted value is controlled by any single range
approximant and its regularization cost. -/
theorem normalEquation_error_le (A : H →L[ℂ] V)
    {μ : ℝ} (hμ : 0 ≤ μ) (u v : H) (b : V)
    (h : A.adjoint (A u) + (μ : ℂ) • u = A.adjoint b) :
    ‖A u - b‖ ^ 2 ≤ ‖A v - b‖ ^ 2 + μ * ‖v‖ ^ 2 := by
  rw [normalEquation_energy_identity A μ u v b h]
  linarith only [mul_nonneg hμ (sq_nonneg ‖u‖), sq_nonneg ‖A (v - u)‖,
    mul_nonneg hμ (sq_nonneg ‖v - u‖)]

/-- Strong convergence to a point in the closure of the range, under the
actual normal equations along any positive sequence of masses tending to zero. -/
theorem tendsto_normalEquation_fittedValue (A : H →L[ℂ] V)
    (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n) (hm0 : Tendsto m atTop (𝓝 0))
    (u : ℕ → H) (b : V) (hb : b ∈ closure (Set.range A))
    (hu : ∀ n, A.adjoint (A (u n)) + (m n : ℂ) • u n = A.adjoint b) :
    Tendsto (fun n => A (u n)) atTop (𝓝 b) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨v, hv⟩ := Metric.mem_closure_range_iff.mp hb (ε / 2) (by positivity)
  rw [dist_eq_norm, norm_sub_rev] at hv
  have hcost : Tendsto (fun n => m n * ‖v‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using hm0.mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ‖v‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hcost (ε ^ 2 / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hc := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hm n) (sq_nonneg _))] at hc
  have hv2 : ‖A v - b‖ ^ 2 < (ε / 2) ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (by positivity)).2 hv
  have herror := normalEquation_error_le A (hm n) (u n) v b (hu n)
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).1
  nlinarith only [herror, hv2, hc, sq_pos_of_pos hε]

/-- A normal equation with arbitrary datum converges to its actual
orthogonal projection onto the closed range subspace. -/
theorem tendsto_normalEquation_projection (A : H →L[ℂ] V)
    (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n) (hm0 : Tendsto m atTop (𝓝 0))
    (u : ℕ → H) (Y : V)
    (hu : ∀ n, A.adjoint (A (u n)) + (m n : ℂ) • u n = A.adjoint Y) :
    Tendsto (fun n => A (u n)) atTop
      (𝓝 (A.range.topologicalClosure.starProjection Y)) := by
  let K := A.range.topologicalClosure
  let b := K.starProjection Y
  have hbK : b ∈ K := K.starProjection_apply_mem Y
  have hb : b ∈ closure (Set.range A) := hbK
  have horth : Y - b ∈ Kᗮ := K.sub_starProjection_mem_orthogonal Y
  have horth' : Y - b ∈ A.rangeᗮ := by
    intro w hw
    exact horth w (A.range.le_topologicalClosure hw)
  rw [A.orthogonal_range] at horth'
  have he : A.adjoint Y = A.adjoint b := by
    have hz : A.adjoint (Y - b) = 0 := horth'
    rw [map_sub, sub_eq_zero] at hz
    exact hz
  exact tendsto_normalEquation_fittedValue A m hm hm0 u b hb
    (fun n => (hu n).trans he)

/-- Strong convergence of the fitted values identifies the limiting dual
energy with the squared norm of the actual orthogonal projection. This is
the Hilbert-space part of the energy identity in celmult. -/
theorem tendsto_projectionEnergy_of_tendsto_fittedValue
    (A : H →L[ℂ] V) (u : ℕ → H) (Y : V)
    (hfit : Tendsto (fun n => A (u n)) atTop
      (𝓝 (A.range.topologicalClosure.starProjection Y))) :
    Tendsto (fun n => re ⟪A.adjoint Y, u n⟫_ℂ) atTop
      (𝓝 (‖A.range.topologicalClosure.starProjection Y‖ ^ 2)) := by
  let K := A.range.topologicalClosure
  let B := K.starProjection Y
  have hb : B ∈ K := K.starProjection_apply_mem Y
  have horth : ⟪Y - B, B⟫_ℂ = 0 :=
    K.starProjection_inner_eq_zero Y B hb
  rw [inner_sub_left, sub_eq_zero] at horth
  have he : re ⟪Y, B⟫_ℂ = ‖B‖ ^ 2 := by
    rw [horth, inner_self_eq_norm_sq]
  have hconst : Tendsto (fun _ : ℕ => Y) atTop (𝓝 Y) := tendsto_const_nhds
  have hlim : Tendsto (fun n => ⟪Y, A (u n)⟫_ℂ) atTop (𝓝 ⟪Y, B⟫_ℂ) :=
    hconst.inner hfit
  have hre := (Complex.continuous_re.tendsto ⟪Y, B⟫_ℂ).comp hlim
  change Tendsto (fun n => re ⟪Y, A (u n)⟫_ℂ) atTop (𝓝 (re ⟪Y, B⟫_ℂ)) at hre
  rw [he] at hre
  simpa only [Function.comp_apply, ContinuousLinearMap.adjoint_inner_left] using hre

end

end SquareIce.Analysis.O2StrongProjection

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2StrongProjection

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect
open SquareIce.Analysis.O2StrongProjection

noncomputable section

/-- The actual four-face massive gradient resolvent converges strongly to
the projection onto the closure of its range. No periodicity is assumed. -/
theorem tendsto_phaseFace_projection (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (Y : PiLp 2 (fun _ : Fin 4 => phaseH D)) :
    Tendsto (fun n => phaseFaceMap D
      (walkResolvent D 2 (m n) ((phaseFaceMap D).adjoint Y))) atTop
      (𝓝 ((phaseFaceMap D).range.topologicalClosure.starProjection Y)) := by
  apply tendsto_normalEquation_projection (phaseFaceMap D) m (fun n => (hm n).le) hm0
  intro n
  have h : phaseFaceMassiveOperator D (m n)
      (walkResolvent D 2 (m n) ((phaseFaceMap D).adjoint Y)) = (phaseFaceMap D).adjoint Y := by
    rw [phaseFaceMassiveOperator_eq]
    exact phaseMassiveOperator_walkResolvent_apply D 2 (hm n) _
  change (m n : ℂ) • walkResolvent D 2 (m n) ((phaseFaceMap D).adjoint Y) +
    (phaseFaceMap D).adjoint
      (phaseFaceMap D (walkResolvent D 2 (m n) ((phaseFaceMap D).adjoint Y))) =
    (phaseFaceMap D).adjoint Y at h
  rw [add_comm]
  exact h

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2StrongProjection
