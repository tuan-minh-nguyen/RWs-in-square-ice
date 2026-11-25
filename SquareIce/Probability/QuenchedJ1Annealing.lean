import SquareIce.Probability.QuenchedJ1BoundedLaw

/-!
# Quenched-to-annealed mixing for bounded-horizon J1 convergence

The annealed law is reconstructed as the environment mixture of the exact
quenched clock/skeleton products. Bounded continuous test-function
expectations can then be integrated against the environment law. Joint
strong measurability of the actual scaled paths is kept as an explicit
regularity hypothesis; no convergence, independence, bracket or covariance
statement is added to the quenched hypothesis.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology ProbabilityTheory BoundedContinuousFunction

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume

noncomputable section

/-- Forget the recorded environment in the annealed clock/environment/skeleton
sample, retaining exactly the input of the quenched clock/skeleton path. -/
def dropAnnealedEnvironment :
    RateTwoClockSpace × (Environment × (ℕ → Choice)) →
      RateTwoClockSpace × (ℕ → Choice) :=
  fun z => (z.1, z.2.2)

@[simp] lemma dropAnnealedEnvironment_apply
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) :
    dropAnnealedEnvironment z = (z.1, z.2.2) := rfl

lemma measurable_dropAnnealedEnvironment : Measurable dropAnnealedEnvironment :=
  measurable_fst.prodMk (measurable_snd.comp measurable_snd)

/-- The quenched independent clock/skeleton products, packaged as a Markov
kernel in the environment. -/
noncomputable def quenchedClockSkeletonKernel (start : Lattice) :
    Kernel Environment (RateTwoClockSpace × (ℕ → Choice)) :=
  (Kernel.const Environment rateTwoGapLaw) ×ₖ skeletonKernel start

instance quenchedClockSkeletonKernel_isMarkov (start : Lattice) :
    IsMarkovKernel (quenchedClockSkeletonKernel start) := by
  unfold quenchedClockSkeletonKernel
  infer_instance

@[simp] lemma quenchedClockSkeletonKernel_apply (ω : Environment) (start : Lattice) :
    quenchedClockSkeletonKernel start ω = independentQuenchedLaw ω start := by
  rw [quenchedClockSkeletonKernel, Kernel.prod_apply]
  rfl

lemma lintegral_quenchedClockSkeletonKernel_apply (ω : Environment) (start : Lattice)
    (F : RateTwoClockSpace × (ℕ → Choice) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z ∂quenchedClockSkeletonKernel start ω =
      ∫⁻ g, ∫⁻ C, F (g, C) ∂skeletonLaw ω start ∂rateTwoGapLaw := by
  rw [quenchedClockSkeletonKernel_apply]
  exact lintegral_prod _ hF.aemeasurable

/-- Forgetting the recorded environment in the actual annealed product gives
exactly the environment mixture of the quenched independent products. -/
theorem map_dropAnnealedEnvironment_independentAnnealedLaw
    (D : StationaryModel) (start : Lattice) :
    (independentAnnealedLaw D start).map dropAnnealedEnvironment =
      quenchedClockSkeletonKernel start ∘ₘ D.π := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF measurable_dropAnnealedEnvironment]
  have hcomp : Measurable (fun z => F (dropAnnealedEnvironment z)) := by
    simpa only [Function.comp_def] using hF.comp measurable_dropAnnealedEnvironment
  unfold independentAnnealedLaw
  rw [lintegral_prod _ hcomp.aemeasurable]
  simp_rw [dropAnnealedEnvironment, annealedSkeletonLaw]
  have htonelli (g : RateTwoClockSpace) :
      (∫⁻ x : Environment × (ℕ → Choice), F (g, x.2)
          ∂D.π ⊗ₘ skeletonKernel start) =
        ∫⁻ ω, ∫⁻ C, F (g, C) ∂skeletonLaw ω start ∂D.π := by
    exact Measure.lintegral_compProd (by fun_prop)
  simp_rw [htonelli]
  rw [Measure.comp_eq_comp_const_apply, Kernel.lintegral_comp _ _ _ hF]
  simp only [Kernel.const_apply]
  simp_rw [lintegral_quenchedClockSkeletonKernel_apply _ _ F hF]
  let H : RateTwoClockSpace × Environment → ℝ≥0∞ := fun q =>
    ∫⁻ C, F (q.1, C) ∂skeletonLaw q.2 start
  have hinner : Measurable (fun q : (RateTwoClockSpace × Environment) × (ℕ → Choice) =>
      F (q.1.1, q.2)) :=
    hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hH : Measurable H := by
    exact Measurable.lintegral_kernel_prod_right
      (κ := (skeletonKernel start).prodMkLeft RateTwoClockSpace) hinner
  change (∫⁻ g, ∫⁻ ω, H (g, ω) ∂D.π ∂rateTwoGapLaw) =
    ∫⁻ ω, ∫⁻ g, H (g, ω) ∂rateTwoGapLaw ∂D.π
  rw [← lintegral_prod H hH.aemeasurable,
    lintegral_prod_symm H hH.aemeasurable]

/-- The annealed bounded-test expectation is exactly the environment average
of the quenched bounded-test expectations. -/
theorem integral_annealed_scaledPath_test
    (D : StationaryModel) (sbar : ℝ → ℝ) (U T : ℝ≥0)
    (f : CadlagInterval U (WithLp 2 (ℝ × ℝ)) →ᵇ ℝ)
    (hpath : StronglyMeasurable
      (scaledSquareIcePath U T (paperSpatialScale sbar T) 0)) :
    (∫ z, f (scaledSquareIcePath U T (paperSpatialScale sbar T) 0
        (dropAnnealedEnvironment z)) ∂independentAnnealedLaw D 0) =
      ∫ ω, ∫ z, f (scaledSquareIcePath U T (paperSpatialScale sbar T) 0 z)
        ∂independentQuenchedLaw ω 0 ∂D.π := by
  let Φ : RateTwoClockSpace × (ℕ → Choice) → ℝ := fun z =>
    f (scaledSquareIcePath U T (paperSpatialScale sbar T) 0 z)
  have hΦ : StronglyMeasurable Φ :=
    f.continuous.stronglyMeasurable.comp_measurable hpath.measurable
  have hInt (μ : Measure (RateTwoClockSpace × (ℕ → Choice)))
      [IsFiniteMeasure μ] : Integrable Φ μ :=
    Integrable.of_bound hΦ.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun z => f.norm_coe_le_norm _)
  change (∫ z, Φ (dropAnnealedEnvironment z) ∂independentAnnealedLaw D 0) = _
  rw [← integral_map measurable_dropAnnealedEnvironment.aemeasurable
    hΦ.aestronglyMeasurable]
  rw [map_dropAnnealedEnvironment_independentAnnealedLaw]
  rw [Measure.comp_eq_comp_const_apply]
  rw [Kernel.integral_comp (hInt _)]
  simp only [Kernel.const_apply, quenchedClockSkeletonKernel_apply, Φ]

private lemma tendsto_quenched_scaledPath_test
    (D : StationaryModel) (sbar : ℝ → ℝ) (M : StandardPlanarBrownianModel)
    (ω : Environment) (U : ℝ≥0)
    (f : CadlagInterval U (WithLp 2 (ℝ × ℝ)) →ᵇ ℝ)
    (h : QuenchedLocalJ1Convergence D sbar M ω 0) :
    Tendsto (fun T : ℝ≥0 => ∫ z,
      f (scaledSquareIcePath U T (paperSpatialScale sbar T) 0 z)
        ∂independentQuenchedLaw ω 0) atTop
      (𝓝 (∫ b, f (M.path U b) ∂M.P)) := by
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (h U).tendsto f
  have hmap (T : ℝ≥0) :
      (∫ x, f x ∂(independentQuenchedLaw ω 0).map
        (scaledSquareIcePath U T (paperSpatialScale sbar T) 0)) =
        ∫ z, f (scaledSquareIcePath U T (paperSpatialScale sbar T) 0 z)
          ∂independentQuenchedLaw ω 0 :=
    integral_map ((h U).forall_aemeasurable T)
      f.continuous.stronglyMeasurable.aestronglyMeasurable
  simp only [ProbabilityMeasure.coe_mk] at ht
  simp_rw [hmap] at ht
  have hlimit : (∫ x, f x ∂M.P.map (M.path U)) = ∫ b, f (M.path U b) ∂M.P :=
    integral_map (M.aemeasurable_path U)
      f.continuous.stronglyMeasurable.aestronglyMeasurable
  rwa [hlimit] at ht

/-- Almost-everywhere quenched bounded-horizon J1 convergence mixes to the
literal annealed statement. Strong measurability of each actual scaled path is
the only extra regularity premise; it is not a hypothesis about convergence. -/
theorem annealedLocalJ1Convergence_of_ae_quenched
    (D : StationaryModel) (sbar : ℝ → ℝ) (M : StandardPlanarBrownianModel)
    (hpath : ∀ (U T : ℝ≥0), StronglyMeasurable
      (scaledSquareIcePath U T (paperSpatialScale sbar T) 0))
    (hquenched : ∀ᵐ ω ∂D.π, QuenchedLocalJ1Convergence D sbar M ω 0) :
    AnnealedLocalJ1Convergence D sbar M 0 := by
  intro U
  have hmeas (T : ℝ≥0) : AEMeasurable
      (fun z => scaledSquareIcePath U T (paperSpatialScale sbar T) 0
        (z.1, z.2.2)) (independentAnnealedLaw D 0) :=
    (hpath U T).comp_measurable measurable_dropAnnealedEnvironment |>.aemeasurable
  refine ⟨hmeas, M.aemeasurable_path U, ?_⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let Φ : ℝ≥0 → (RateTwoClockSpace × (ℕ → Choice)) → ℝ := fun T z =>
    f (scaledSquareIcePath U T (paperSpatialScale sbar T) 0 z)
  let L : ℝ := ∫ b, f (M.path U b) ∂M.P
  have hΦ (T : ℝ≥0) : StronglyMeasurable (Φ T) :=
    f.continuous.stronglyMeasurable.comp_measurable (hpath U T).measurable
  have houter (T : ℝ≥0) : AEStronglyMeasurable
      (fun ω => ∫ z, Φ T z ∂independentQuenchedLaw ω 0) D.π := by
    have hi := (hΦ T).integral_kernel (κ := quenchedClockSkeletonKernel 0)
    simpa only [quenchedClockSkeletonKernel_apply] using hi.aestronglyMeasurable
  have hbound (T : ℝ≥0) (ω : Environment) :
      ‖∫ z, Φ T z ∂independentQuenchedLaw ω 0‖ ≤ ‖f‖ := by
    calc
      ‖∫ z, Φ T z ∂independentQuenchedLaw ω 0‖ ≤
          ‖f‖ * (independentQuenchedLaw ω 0).real Set.univ :=
        norm_integral_le_of_norm_le_const
          (ae_of_all _ fun z => f.norm_coe_le_norm _)
      _ = ‖f‖ := by simp
  have hdct : Tendsto (fun T : ℝ≥0 => ∫ ω, ∫ z, Φ T z
      ∂independentQuenchedLaw ω 0 ∂D.π) atTop (𝓝 L) := by
    have ht := tendsto_integral_filter_of_dominated_convergence
      (μ := D.π) (l := atTop) (F := fun T ω => ∫ z, Φ T z
        ∂independentQuenchedLaw ω 0) (f := fun _ : Environment => L)
      (fun _ => ‖f‖) (Eventually.of_forall houter)
      (Eventually.of_forall fun T => Eventually.of_forall (hbound T))
      (integrable_const ‖f‖) (by
        filter_upwards [hquenched] with ω hω
        exact tendsto_quenched_scaledPath_test D sbar M ω U f hω)
    simpa [Φ, L] using ht
  have hmap (T : ℝ≥0) :
      (∫ x, f x ∂(independentAnnealedLaw D 0).map
        (fun z => scaledSquareIcePath U T (paperSpatialScale sbar T) 0
          (z.1, z.2.2))) =
        ∫ ω, ∫ z, Φ T z ∂independentQuenchedLaw ω 0 ∂D.π := by
    rw [integral_map (hmeas T) f.continuous.stronglyMeasurable.aestronglyMeasurable]
    exact integral_annealed_scaledPath_test D sbar U T f (hpath U T)
  simp only [ProbabilityMeasure.coe_mk]
  simp_rw [hmap]
  have hlimit : (∫ x, f x ∂M.P.map (M.path U)) = L :=
    integral_map (M.aemeasurable_path U)
      f.continuous.stronglyMeasurable.aestronglyMeasurable
  rwa [hlimit]

end
end SquareIce.FullPlaneWalk.QuenchedJ1
