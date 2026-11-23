import SquareIce.TorusLimit.AdaptedProfileConnectivity
import SquareIce.TorusLimit.AdaptedRawSupportedConvergence
import SquareIce.TorusLimit.FinitePeriodicSchedule

/-!
# Concrete-schedule supported adapted CBC assembly

`SupportedAdaptedLocalCBC` keeps the genuinely local input explicit: it contains
both the literal nonnegative boundary order (same constrained set, nested
`Bpos`, ordered nonnegative lower endpoints and ordered upper endpoints) and an
ordered raw fibre coupling at every supported ordered source pair.

Geometric connectivity is supplied by maximal-coordinate lowering and the
schedule is the concrete periodic round-robin enumeration of all torus
vertices. The supported convergence and comparison theorems then give their
conclusions without separate periodicity, fairness, or connectivity premises.
No constructor for `SupportedAdaptedLocalCBC` is asserted here; consequently
the comparison theorems are conditional local-to-global assembly results, not
an existence proof of global CBC.
-/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance adaptedProfileSupportedCBCPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The exact remaining local input for ordered adapted CBC. The order fields
are literal, not restated numerical proxy bounds. `coupling` is required only
at actual supported ordered pairs and uses the actual raw fibre kernels. -/
structure SupportedAdaptedLocalCBC {n : ℕ} [NeZero n]
    (D D' : AdaptedBoundaryData n) where
  order : AdaptedBoundaryNonnegativeOrder D D'
  coupling : ∀ v : Vertex n, ∀ ξ η : NonnegativeTorusHeight n,
    AbsoluteAdaptedCondition D ξ → AbsoluteAdaptedCondition D' η → ξ ≤ η →
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ η

/-- Literal raw point-mass convergence with all geometric and scheduling
hypotheses instantiated. The limit is the normalized raw expectation on the
exact adapted support; no off-support stationary mass is introduced. -/
theorem tendsto_adaptedRaw_pointMass_sum_mul_vertexRoundRobin
    {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)]
    (x : AdaptedProfile n D) (F : NonnegativeTorusHeight n → ℝ) :
    Tendsto (fun k => ∑ ξ,
      iterateUpdates (adaptedRawWeight D) (fun v => AdaptedSameOutside v)
        (vertexRoundRobin n) (pointMass x.1) k ξ * F ξ)
      atTop (𝓝 ((∑ ξ, adaptedRawWeight D ξ * F ξ) /
        ∑ ξ, adaptedRawWeight D ξ)) := by
  exact tendsto_adaptedRaw_pointMass_sum_mul_of_period_of_updateConnected D
    (vertexRoundRobin_card_pos n) (vertexRoundRobin_period n)
    (vertexRoundRobin_cofinal n) (adaptedProfile_updateConnected D) x F

/-- Conditional normalized raw CBC for the concrete vertex schedule. Local
couplings are supplied only at supported ordered pairs; support conservation
and two-sided convergence supply the rest. -/
theorem adaptedRaw_normalized_sum_mul_le_vertexRoundRobin_of_supportedLocalCBC
    {n : ℕ} [NeZero n] (D D' : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] [Nonempty (AdaptedProfile n D')]
    (L : SupportedAdaptedLocalCBC D D')
    (x : AdaptedProfile n D) (y : AdaptedProfile n D') (hxy : x.1 ≤ y.1)
    {F : NonnegativeTorusHeight n → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b) :
    (∑ ξ, adaptedRawWeight D ξ * F ξ) / (∑ ξ, adaptedRawWeight D ξ) ≤
      (∑ ξ, adaptedRawWeight D' ξ * F ξ) / ∑ ξ, adaptedRawWeight D' ξ := by
  exact adaptedRaw_normalized_sum_mul_le_of_period_of_updateConnected D D'
    L.coupling (vertexRoundRobin_card_pos n) (vertexRoundRobin_period n)
    (vertexRoundRobin_cofinal n) (adaptedProfile_updateConnected D)
    (adaptedProfile_updateConnected D') x y hxy hF

/-- The same conditional comparison with both normalizations written directly
on the literal adapted-profile subtypes. This is not a claim that the required
local-coupling structure has already been constructed. -/
theorem adaptedProfile_normalized_sum_mul_le_vertexRoundRobin_of_supportedLocalCBC
    {n : ℕ} [NeZero n] (D D' : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] [Nonempty (AdaptedProfile n D')]
    (L : SupportedAdaptedLocalCBC D D')
    (x : AdaptedProfile n D) (y : AdaptedProfile n D') (hxy : x.1 ≤ y.1)
    {F : NonnegativeTorusHeight n → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b) :
    (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * F ξ.1) /
        (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ) ≤
      (∑ ξ : AdaptedProfile n D', adaptedProfileWeight ξ * F ξ.1) /
        ∑ ξ : AdaptedProfile n D', adaptedProfileWeight ξ := by
  exact adaptedProfile_normalized_sum_mul_le_of_period_of_updateConnected D D'
    L.coupling (vertexRoundRobin_card_pos n) (vertexRoundRobin_period n)
    (vertexRoundRobin_cofinal n) (adaptedProfile_updateConnected D)
    (adaptedProfile_updateConnected D') x y hxy hF

/-- Conditional increasing-observable comparison for the actual normalized
uniform measures on compatible zero-winding environments. All boundary-order
and local-coupling data remain fields of `L`; this theorem does not discharge
those local premises. -/
theorem adaptedZeroWinding_abs_integral_le_vertexRoundRobin_of_supportedLocalCBC
    {n : ℕ} [NeZero n] (D D' : AdaptedBoundaryData n)
    [Nonempty (AdaptedZeroWindingEnvironment n D)]
    [Nonempty (AdaptedZeroWindingEnvironment n D')]
    (L : SupportedAdaptedLocalCBC D D')
    (x : AdaptedProfile n D) (y : AdaptedProfile n D') (hxy : x.1 ≤ y.1)
    {F : NonnegativeTorusHeight n → ℝ} (hF : Monotone F) :
    (∫ ω, F (adaptedEnvironmentAbsoluteHeight ω) ∂adaptedZeroWindingMeasure n D) ≤
      ∫ ω, F (adaptedEnvironmentAbsoluteHeight ω) ∂adaptedZeroWindingMeasure n D' := by
  rw [integral_adaptedZeroWinding_abs n D F, integral_adaptedZeroWinding_abs n D' F]
  exact adaptedProfile_normalized_sum_mul_le_vertexRoundRobin_of_supportedLocalCBC
    D D' L x y hxy (fun {a b} h => hF h)

end
end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.SupportedAdaptedLocalCBC
#print axioms SquareIce.TorusLimit.tendsto_adaptedRaw_pointMass_sum_mul_vertexRoundRobin
#print axioms SquareIce.TorusLimit.adaptedRaw_normalized_sum_mul_le_vertexRoundRobin_of_supportedLocalCBC
#print axioms SquareIce.TorusLimit.adaptedProfile_normalized_sum_mul_le_vertexRoundRobin_of_supportedLocalCBC
#print axioms SquareIce.TorusLimit.adaptedZeroWinding_abs_integral_le_vertexRoundRobin_of_supportedLocalCBC
