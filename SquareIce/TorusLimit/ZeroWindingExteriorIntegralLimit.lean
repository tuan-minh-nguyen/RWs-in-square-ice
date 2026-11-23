import SquareIce.TorusLimit.ZeroWindingExteriorLocalLimits

/-!
# Exterior-conditioned observables in zero-winding torus limits

The uniform exterior-height fibre identity has a multiplicative form: an
observable which is constant on a fibre can be tested against the fibre
conditional expectation of any other observable.  We prove this first for the
actual finite zero-winding kernels, then pass the identity to a weak cluster
point after the original periodic lift.

The limit theorem explicitly requires one common bounded continuous
representative of the finite fibre expectations.  It does not construct that
representative, prove uniqueness of a cluster point, or assert the full
infinite-volume DLR equations.  The domain is arbitrary; no reduction to
`D = Set.univ` or reversal symmetry is used.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Integration against a stationary uniform-fibre resampling fixes the
product of a fibre expectation with any exterior-invariant observable. -/
lemma integral_relationFiberExpectation_mul_right_of_constOnFiber
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) {r : α → α → Prop} (hr_refl : ∀ x, r x x)
    (hp : p.bind (uniformRelationFiberLaw r hr_refl) = p)
    (f g : α → ℝ) (hg : ∀ x {y}, r x y → g y = g x) :
    ∫ x, relationFiberExpectation r hr_refl f x * g x ∂p.toMeasure =
      ∫ x, f x * g x ∂p.toMeasure := by
  rw [← integral_relationFiberExpectation_of_bind p hr_refl hp
    (fun x => f x * g x)]
  apply integral_congr_ae
  filter_upwards with x
  exact (relationFiberExpectation_mul_right_of_constOnFiber
    hr_refl f g x (hg x)).symm

/-- **Exact finite exterior-conditioned product identity for original square
ice.**  The kernel is the uniform law on the actual normalized-height exterior
fibre, and `g` is required to be constant on each such fibre. -/
theorem zeroWindingExteriorExpectation_integral_mul_eq
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (D : Set Lattice) (f g : ZeroWindingEnvironment n → ℝ)
    (hg : ∀ ω {η}, SameZeroWindingExterior D ω η → g η = g ω) :
    ∫ ω, zeroWindingExteriorExpectation n D f ω * g ω ∂zeroWindingMeasure n =
      ∫ ω, f ω * g ω ∂zeroWindingMeasure n := by
  exact integral_relationFiberExpectation_mul_right_of_constOnFiber
    (PMF.uniformOfFintype (ZeroWindingEnvironment n))
    (sameZeroWindingExterior_refl D)
    (zeroWindingMeasure_bind_exteriorConditionalLaw n D) f g hg

/-- Product integration commutes with the original periodic lift. -/
lemma integral_zeroWindingMeasure_lift_mul
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (u v : Environment →ᵇ ℝ) :
    ∫ ω, u (periodicLift ω.1) * v (periodicLift ω.1) ∂zeroWindingMeasure n =
      ∫ x, u x * v x ∂zeroWindingFiniteVolumeMeasure n := by
  unfold zeroWindingFiniteVolumeMeasure
  symm
  exact integral_map (measurable_zeroWindingLift n).aemeasurable
    (u.continuous.mul v.continuous).aestronglyMeasurable

/-- **Exterior observables retain their conditional-product law at a weak
cluster point.**  Here `F` is one common full-plane representative of the
finite `D`-exterior fibre expectations of `f`, and `g` is invariant on those
same fibres.  No convergence of varying exterior kernels is hidden in the
proof: the finite identity is proved at every positive even torus size and is
then passed through the two fixed bounded continuous products `F * g` and
`f * g`. -/
theorem zeroWinding_cluster_exterior_integral_mul_eq
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (D : Set Lattice) (f F g : Environment →ᵇ ℝ)
    (hF : ∀ (k : ℕ) (ω : ZeroWindingEnvironment (2 * (k + 1))),
      F (periodicLift ω.1) =
        zeroWindingExteriorExpectation (2 * (k + 1)) D
          (fun η => f (periodicLift η.1)) ω)
    (hg : ∀ (k : ℕ) (ω : ZeroWindingEnvironment (2 * (k + 1)))
      {η : ZeroWindingEnvironment (2 * (k + 1))},
      SameZeroWindingExterior D ω η →
        g (periodicLift η.1) = g (periodicLift ω.1)) :
    ∫ x, F x * g x ∂(π : Measure Environment) =
      ∫ x, f x * g x ∂(π : Measure Environment) := by
  have hfinite (k : ℕ) :
      ∫ x, F x * g x ∂zeroWindingFiniteVolumeMeasure (2 * (k + 1)) =
        ∫ x, f x * g x ∂zeroWindingFiniteVolumeMeasure (2 * (k + 1)) := by
    rw [← integral_zeroWindingMeasure_lift_mul (2 * (k + 1)) F g,
      ← integral_zeroWindingMeasure_lift_mul (2 * (k + 1)) f g]
    simp_rw [hF k]
    exact zeroWindingExteriorExpectation_integral_mul_eq
      (2 * (k + 1)) D (fun ω => f (periodicLift ω.1))
        (fun ω => g (periodicLift ω.1)) (hg k)
  have hFg := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) (F * g)
  have hfg := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) (f * g)
  have hFg' : Tendsto
      (fun k => ∫ x, F x * g x
        ∂zeroWindingFiniteVolumeMeasure (2 * (φ k + 1))) atTop
      (𝓝 (∫ x, F x * g x ∂(π : Measure Environment))) := by
    exact hFg
  have hfg' : Tendsto
      (fun k => ∫ x, f x * g x
        ∂zeroWindingFiniteVolumeMeasure (2 * (φ k + 1))) atTop
      (𝓝 (∫ x, f x * g x ∂(π : Measure Environment))) := by
    exact hfg
  apply tendsto_nhds_unique hFg'
  have hseq :
      (fun k => ∫ x, F x * g x
        ∂zeroWindingFiniteVolumeMeasure (2 * (φ k + 1))) =
      (fun k => ∫ x, f x * g x
        ∂zeroWindingFiniteVolumeMeasure (2 * (φ k + 1))) := by
    funext k
    exact hfinite (φ k)
  rw [hseq]
  exact hfg'

end
end SquareIce.TorusLimit
