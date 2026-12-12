import SquareIce.Probability.Whitt.Planar.Approximation
import SquareIce.Probability.Whitt.Planar.Sampling
import SquareIce.Probability.Whitt.Planar.Scaling
import SquareIce.Probability.Whitt.Scalar.Endpoint
import SquareIce.Probability.QuenchedJ1StrongCorrectorRemoval

/-! # Joint convergence on a bounded time interval

We apply the martingale array theorem on one sequence of deterministic
partitions for both components. After reversing the Brownian scaling,
we compare the original paths with their linear interpolations in the
Skorokhod topology.
-/

open MeasureTheory Filter Set Topology
open scoped NNReal
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.Whitt.Planar

/-- We take the normalized processes on the unit interval and the original
càdlàg process on a possibly shorter interval of length `H ≤ T`. -/
theorem tendsto_paths {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (W : StandardPlanarBrownianModel) (T : ℝ≥0) (hT : 0 < T) (H : ℝ≥0) (hle : H ≤ T)
    (X : Fin 2 → ℕ → ℝ≥0 → Ω → ℝ) (F : ℕ → Filtration ℝ≥0 m)
    (hM : ∀ i n, Martingale (X i n) (F n) P) (h2 : ∀ i n s, MemLp (X i n s) 2 P)
    {B C D : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : Bracket P F (X 0) B 1) (hC : Bracket P F (X 1) C 1)
    (hD : Bracket P F (X 0 + X 1) D 2)
    (h0 : ∀ i n ω, X i n 0 ω = 0)
    {J : ℕ → Ω → ℝ} (hJ : ∀ n, Integrable (J n) P)
    (hJ0 : ∀ n ω, 0 ≤ J n ω)
    (hlim : Tendsto (fun n => ∫ ω, J n ω ∂P) atTop (𝓝 0))
    (hpaths : ∀ i n ω,
      (∀ t, ContinuousWithinAt (fun s => X i n s ω) (Ioi t) t) ∧
      (∀ t, ∃ l, Tendsto (fun s => X i n s ω) (𝓝[<] t) (𝓝 l)) ∧
      ∀ t ∈ Ioc (0 : ℝ≥0) 1, (X i n t ω - Function.leftLim (fun s => X i n s ω) t)^2 ≤ J n ω)
    (Y : ℕ → Ω → CadlagInterval H (WithLp 2 (ℝ × ℝ))) (hY : ∀ n, StronglyMeasurable (Y n))
    (he : ∀ n ω (t : Horizon H), Y n ω t = WithLp.toLp 2
      (√(T : ℝ) * X 0 n ⟨(restoreTime T hT H hle t).1, (restoreTime T hT H hle t).2.1⟩ ω,
       √(T : ℝ) * X 1 n ⟨(restoreTime T hT H hle t).1, (restoreTime T hT H hle t).2.1⟩ ω)) :
    TendstoInDistribution Y atTop (W.path H) (fun _ => P) W.P := by
  have hm i n t : Measurable (X i n t) :=
    ((hM i n).stronglyMeasurable t).measurable.mono ((F n).le _) le_rfl
  have hz i n : X i n 0 =ᵐ[P] 0 := ae_of_all _ (h0 i n)
  have hnn n : 0 ≤ᵐ[P] J n := ae_of_all _ (hJ0 n)
  have hr i n := ae_of_all P fun ω => (hpaths i n ω).1
  have hl i n := ae_of_all P fun ω => (hpaths i n ω).2.1
  have hj i n := ae_of_all P fun ω => (hpaths i n ω).2.2
  have hL i := Scalar.exists_regularGrid_lindeberg (T := 1) (hM i) (h2 i) (hr i)
    (hl i) hJ hnn (hj i) hlim
  obtain ⟨R, hR⟩ := exists_grid_tendsto (X 0) (X 1) F P (hM 0) (h2 0) (hM 1) (h2 1)
    hB hC hD (hL 0) (hL 1) (aemeasurable_unitBrownian T W)
    (gaussian_unitBrownian T W) (mean_unitBrownian T W) (covariance_unitBrownian T hT W)
  obtain ⟨S, hS⟩ := exists_grid_approximation T hT H hle (X 0) (X 1) Y hY he
    (hm 0) (hm 1) (hz 0) (hz 1) (hr 0) (hr 1) (hl 0) (hl 1) hJ hnn (hj 0) (hj 1) hlim
  let r n := max (R n) (S n)
  have ht := (hR r (fun _ => le_max_left _ _)).continuous_comp (continuous_restorePath T hT H hle)
  rw [restorePath_unitBrownian] at ht
  exact tendstoInDistribution_j1_of_tendstoDistInMeasure_of_aestronglyMeasurable Y _ ht
    (hS r (fun _ => le_max_right _ _))
    (fun n => (stronglyMeasurable_restoredPolygon T hT H hle (X 0 n) (X 1 n)
      (hm 0 n) (hm 1 n) (r n)).aestronglyMeasurable)
    (fun n => (hY n).aestronglyMeasurable)

end SquareIce.Whitt.Planar
