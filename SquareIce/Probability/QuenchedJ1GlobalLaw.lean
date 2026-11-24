import SquareIce.Probability.QuenchedJ1Restriction
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# The all-time product law of standard planar Brownian motion

The bounded-horizon `J₁` statement uses a Brownian process supplied on one
sample space.  This file gives that process its literal all-time trajectory law
on the product measurable space `(Axis × ℝ≥0) → ℝ`.  The finite-dimensional
laws are shown to depend only on the standard Brownian mean and covariance;
in particular no independence of the two axes is separately assumed.  The
trajectory law is their projective limit and is therefore canonical across all
models satisfying `IsStandardPlanarBrownian`.

This is a product-cylinder path law, not a new `J₁` convergence or tightness
theorem.  It does not assert weak convergence from finite-dimensional
convergence alone.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology RealInnerProductSpace

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume

noncomputable section

/-- Time and spatial index of the supplied joint planar Brownian process. -/
abbrev PlanarBrownianIndex := Axis × ℝ≥0

/-- The whole two-axis Brownian trajectory as a real-valued process on its
literal joint time/axis index. -/
def StandardPlanarBrownianModel.jointTrajectory (M : StandardPlanarBrownianModel) :
    M.Ω → PlanarBrownianIndex → ℝ :=
  fun ω p => M.B p.1 p.2 ω

/-- The joint trajectory restricted to a finite set of axis/time coordinates. -/
def StandardPlanarBrownianModel.finiteTrajectory
    (M : StandardPlanarBrownianModel) (I : Finset PlanarBrownianIndex) : M.Ω → I → ℝ :=
  fun ω => I.restrict (M.jointTrajectory ω)

/-- The exact finite-cylinder law of the supplied planar Brownian process. -/
noncomputable def StandardPlanarBrownianModel.jointFiniteLaw
    (M : StandardPlanarBrownianModel) (I : Finset PlanarBrownianIndex) : Measure (I → ℝ) :=
  M.P.map (M.finiteTrajectory I)

/-- The all-time Brownian trajectory law on the product measurable space. -/
noncomputable def StandardPlanarBrownianModel.jointPathLaw
    (M : StandardPlanarBrownianModel) : Measure (PlanarBrownianIndex → ℝ) :=
  M.P.map M.jointTrajectory

/-- A sequence-valued version of the supplied Brownian coordinate, chosen
measurably at each axis/time index. -/
noncomputable def StandardPlanarBrownianModel.measurableCoordinate
    (M : StandardPlanarBrownianModel) (p : PlanarBrownianIndex) : M.Ω → ℝ :=
  (M.isStandard.gaussian.aemeasurable p).mk (M.B p.1 p.2)

lemma StandardPlanarBrownianModel.measurable_measurableCoordinate
    (M : StandardPlanarBrownianModel) (p : PlanarBrownianIndex) :
    Measurable (M.measurableCoordinate p) :=
  (M.isStandard.gaussian.aemeasurable p).measurable_mk

lemma StandardPlanarBrownianModel.measurableCoordinate_ae_eq
    (M : StandardPlanarBrownianModel) (p : PlanarBrownianIndex) :
    M.measurableCoordinate p =ᵐ[M.P] M.B p.1 p.2 :=
  (M.isStandard.gaussian.aemeasurable p).ae_eq_mk.symm

/-- Every nonnegative real time is a limit of a sequence drawn from the fixed
countable dense sequence in `ℝ≥0`. -/
lemma exists_denseNNReal_sequence_tendsto (t : ℝ≥0) :
    ∃ k : ℕ → ℕ, Tendsto (fun n => TopologicalSpace.denseSeq ℝ≥0 (k n))
      atTop (𝓝 t) := by
  have ht : t ∈ closure (range (TopologicalSpace.denseSeq ℝ≥0)) := by
    rw [(TopologicalSpace.denseRange_denseSeq ℝ≥0).closure_range]
    exact mem_univ t
  obtain ⟨v, hv, hvt⟩ := mem_closure_iff_seq_limit.mp ht
  choose k hk using hv
  exact ⟨k, by simpa only [hk] using hvt⟩

/-- The chosen indices of a dense sequence converging to `t`. -/
noncomputable def denseNNRealIndexSequence (t : ℝ≥0) : ℕ → ℕ :=
  Classical.choose (exists_denseNNReal_sequence_tendsto t)

lemma tendsto_denseNNRealIndexSequence (t : ℝ≥0) :
    Tendsto (fun n => TopologicalSpace.denseSeq ℝ≥0 (denseNNRealIndexSequence t n))
      atTop (𝓝 t) :=
  Classical.choose_spec (exists_denseNNReal_sequence_tendsto t)

/-- A single measurable version of the whole uncountably indexed trajectory.
At each coordinate it is the total sequential limit of the measurable dense-
time versions.  Path continuity identifies it with the original process almost
surely, which is why no uncountable `AEMeasurable` product assumption is used. -/
noncomputable def StandardPlanarBrownianModel.measurableTrajectory
    (M : StandardPlanarBrownianModel) : M.Ω → PlanarBrownianIndex → ℝ :=
  fun ω p => limUnder atTop (fun n => M.measurableCoordinate
    (p.1, TopologicalSpace.denseSeq ℝ≥0 (denseNNRealIndexSequence p.2 n)) ω)

lemma StandardPlanarBrownianModel.measurable_measurableTrajectory_coordinate
    (M : StandardPlanarBrownianModel) (p : PlanarBrownianIndex) :
    Measurable (fun ω => M.measurableTrajectory ω p) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  exact (M.measurable_measurableCoordinate _).stronglyMeasurable

lemma StandardPlanarBrownianModel.measurable_measurableTrajectory
    (M : StandardPlanarBrownianModel) : Measurable M.measurableTrajectory := by
  exact measurable_pi_lambda _ M.measurable_measurableTrajectory_coordinate

lemma StandardPlanarBrownianModel.measurableTrajectory_ae_eq
    (M : StandardPlanarBrownianModel) :
    M.measurableTrajectory =ᵐ[M.P] M.jointTrajectory := by
  have hgood : ∀ᵐ ω ∂M.P, ∀ q : Axis × ℕ,
      M.measurableCoordinate
        (q.1, TopologicalSpace.denseSeq ℝ≥0 q.2) ω =
        M.B q.1 (TopologicalSpace.denseSeq ℝ≥0 q.2) ω :=
    ae_all_iff.mpr fun q => M.measurableCoordinate_ae_eq _
  filter_upwards [hgood] with ω hω
  funext p
  have hlim : Tendsto (fun n => M.measurableCoordinate
      (p.1, TopologicalSpace.denseSeq ℝ≥0 (denseNNRealIndexSequence p.2 n)) ω)
      atTop (𝓝 (M.B p.1 p.2 ω)) := by
    have heq : (fun n => M.measurableCoordinate
        (p.1, TopologicalSpace.denseSeq ℝ≥0 (denseNNRealIndexSequence p.2 n)) ω) =
        (fun n => M.B p.1
          (TopologicalSpace.denseSeq ℝ≥0 (denseNNRealIndexSequence p.2 n)) ω) :=
      funext fun n => hω (p.1, denseNNRealIndexSequence p.2 n)
    rw [heq]
    exact (M.isStandard.cont ω p.1).continuousAt.tendsto.comp
      (tendsto_denseNNRealIndexSequence p.2)
  exact hlim.limUnder_eq

lemma StandardPlanarBrownianModel.aemeasurable_jointTrajectory
    (M : StandardPlanarBrownianModel) : AEMeasurable M.jointTrajectory M.P := by
  exact M.measurable_measurableTrajectory.aemeasurable.congr M.measurableTrajectory_ae_eq

lemma StandardPlanarBrownianModel.aemeasurable_finiteTrajectory
    (M : StandardPlanarBrownianModel) (I : Finset PlanarBrownianIndex) :
    AEMeasurable (M.finiteTrajectory I) M.P := by
  exact (M.isStandard.gaussian.hasGaussianLaw I).aemeasurable

instance StandardPlanarBrownianModel.isProbabilityMeasure_jointFiniteLaw
    (M : StandardPlanarBrownianModel) (I : Finset PlanarBrownianIndex) :
    IsProbabilityMeasure (M.jointFiniteLaw I) :=
  M.P.isProbabilityMeasure_map (M.aemeasurable_finiteTrajectory I)

instance StandardPlanarBrownianModel.isProbabilityMeasure_jointPathLaw
    (M : StandardPlanarBrownianModel) : IsProbabilityMeasure M.jointPathLaw :=
  M.P.isProbabilityMeasure_map M.aemeasurable_jointTrajectory

/-- The actual finite-dimensional laws are a projective family, with no
additional consistency hypothesis on the Brownian model. -/
theorem StandardPlanarBrownianModel.isProjectiveMeasureFamily_jointFiniteLaw
    (M : StandardPlanarBrownianModel) :
    IsProjectiveMeasureFamily (α := fun _ : PlanarBrownianIndex => ℝ) M.jointFiniteLaw := by
  exact isProjectiveMeasureFamily_map_restrict
    (fun p => M.isStandard.gaussian.aemeasurable p)

/-- The standard mean and covariance determine every finite joint two-axis
law.  The proof is genuinely joint: cross-axis covariances enter the Euclidean
covariance form, with no separate independence hypothesis. -/
theorem StandardPlanarBrownianModel.jointFiniteLaw_eq
    (M N : StandardPlanarBrownianModel) (I : Finset PlanarBrownianIndex) :
    M.jointFiniteLaw I = N.jointFiniteLaw I := by
  let hM := M.isStandard.gaussian.hasGaussianLaw I
  let hN := N.isStandard.gaussian.hasGaussianLaw I
  let _ : IsGaussian (M.P.map (M.finiteTrajectory I)) := hM.isGaussian_map
  let _ : IsGaussian (N.P.map (N.finiteTrajectory I)) := hN.isGaussian_map
  apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)]
  simp only [StandardPlanarBrownianModel.jointFiniteLaw]
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (M.aemeasurable_finiteTrajectory I),
    AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (N.aemeasurable_finiteTrajectory I)]
  have heM : AEMeasurable
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm ∘ M.finiteTrajectory I) M.P :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.continuous.measurable.aemeasurable.comp_aemeasurable
      (M.aemeasurable_finiteTrajectory I)
  have heN : AEMeasurable
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm ∘ N.finiteTrajectory I) N.P :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.continuous.measurable.aemeasurable.comp_aemeasurable
      (N.aemeasurable_finiteTrajectory I)
  let _ : IsGaussian (M.P.map
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm ∘ M.finiteTrajectory I)) := by
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (M.aemeasurable_finiteTrajectory I)]
    exact isGaussian_map_of_measurable
      (L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.toContinuousLinearMap)
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : I => ℝ)).symm.toContinuousLinearMap.continuous.measurable
  let _ : IsGaussian (N.P.map
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm ∘ N.finiteTrajectory I)) := by
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (N.aemeasurable_finiteTrajectory I)]
    exact isGaussian_map_of_measurable
      (L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.toContinuousLinearMap)
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : I => ℝ)).symm.toContinuousLinearMap.continuous.measurable
  apply IsGaussian.ext
  · rw [integral_map heM (by fun_prop), integral_map heN (by fun_prop)]
    · simp only [id_eq, Function.comp_def]
      rw [ContinuousLinearEquiv.integral_comp_comm,
        ContinuousLinearEquiv.integral_comp_comm]
      congr 1
      ext p
      rw [eval_integral, eval_integral]
      · exact (M.isStandard.mean p.1.1 p.1.2).trans (N.isStandard.mean p.1.1 p.1.2).symm
      · exact fun p => (N.isStandard.gaussian.hasGaussianLaw_eval p).integrable
      · exact fun p => (M.isStandard.gaussian.hasGaussianLaw_eval p).integrable
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x => ?_
    simp only [PiLp.coe_symm_continuousLinearEquiv 2 ℝ (fun _ : I => ℝ),
      Function.comp_def, StandardPlanarBrownianModel.finiteTrajectory,
      StandardPlanarBrownianModel.jointTrajectory, Finset.restrict_def]
    change ((covarianceBilin (M.P.map (fun ω => WithLp.toLp 2
      (fun p : I => M.B p.1.1 p.1.2 ω)))) x) x =
      ((covarianceBilin (N.P.map (fun ω => WithLp.toLp 2
      (fun p : I => N.B p.1.1 p.1.2 ω)))) x) x
    rw [covarianceBilin_apply_pi, covarianceBilin_apply_pi]
    · congrm ∑ i, ∑ j, _ * ?_
      exact M.isStandard.covariance i.1.1 j.1.1 i.1.2 j.1.2 |>.trans
        (N.isStandard.covariance i.1.1 j.1.1 i.1.2 j.1.2).symm
    · exact fun p => (N.isStandard.gaussian.hasGaussianLaw_eval p).memLp_two
    · exact fun p => (M.isStandard.gaussian.hasGaussianLaw_eval p).memLp_two

/-- The all-time trajectory law has exactly the supplied finite-dimensional
Brownian marginals. -/
theorem StandardPlanarBrownianModel.isProjectiveLimit_jointPathLaw
    (M : StandardPlanarBrownianModel) :
    IsProjectiveLimit M.jointPathLaw M.jointFiniteLaw := by
  exact isProjectiveLimit_map M.aemeasurable_jointTrajectory

/-- Any process law having these finite-dimensional Brownian marginals is
necessarily the trajectory law of the supplied model. -/
theorem StandardPlanarBrownianModel.eq_jointPathLaw_of_isProjectiveLimit
    (M : StandardPlanarBrownianModel) {μ : Measure (PlanarBrownianIndex → ℝ)}
    (hμ : IsProjectiveLimit μ M.jointFiniteLaw) : μ = M.jointPathLaw := by
  exact hμ.unique M.isProjectiveLimit_jointPathLaw

/-- Two standard planar Brownian models have the same all-time joint
trajectory law, not merely the same one-axis or fixed-time marginals. -/
theorem StandardPlanarBrownianModel.jointPathLaw_eq
    (M N : StandardPlanarBrownianModel) : M.jointPathLaw = N.jointPathLaw := by
  apply M.isProjectiveLimit_jointPathLaw.unique
  intro I
  rw [N.isProjectiveLimit_jointPathLaw I, N.jointFiniteLaw_eq M I]

/-- Exact mass of an arbitrary measurable finite-coordinate cylinder. -/
theorem StandardPlanarBrownianModel.jointPathLaw_cylinder
    (M : StandardPlanarBrownianModel) (I : Finset PlanarBrownianIndex)
    {S : Set (I → ℝ)} (hS : MeasurableSet S) :
    M.jointPathLaw (cylinder I S) = M.jointFiniteLaw I S := by
  exact M.isProjectiveLimit_jointPathLaw.measure_cylinder I hS

/-- The all-time path law has the literal standard Brownian coordinate laws,
including the exact time variance. -/
theorem StandardPlanarBrownianModel.jointPathLaw_map_eval
    (M : StandardPlanarBrownianModel) (p : PlanarBrownianIndex) :
    M.jointPathLaw.map (fun x => x p) = gaussianReal 0 p.2 := by
  simp only [StandardPlanarBrownianModel.jointPathLaw]
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply p).aemeasurable
    M.aemeasurable_jointTrajectory]
  exact (M.isStandard.isBrownianReal p.1).hasLaw_eval p.2 |>.map_eq

end
end SquareIce.FullPlaneWalk.QuenchedJ1
