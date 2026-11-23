import SquareIce.TorusLimit.SupportedCrossDOrderedComparison

/-!
# Literal cross-`D` supported heat-bath convergence and comparison

The two common-ambient weights are `adaptedRawWeight D` and
`adaptedRawWeight D'`.  Their supports are the two literal adapted-profile
predicates.  Every update uses the original raw one-coordinate fibre kernel.
Nonempty support is an explicit instance assumption; no mass is constructed
for an empty adapted fibre.  The last comparison theorem is conditional on
an all-pairs ordered local coupling and supported irreducibility, and is not
an assertion that either geometric input has already been constructed.
-/

open scoped BigOperators ENNReal Topology
open Filter
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance adaptedRawSupportedConvergencePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The exact exterior relation is symmetric and transitive on the common
ambient profile type. -/
lemma AdaptedSameOutside.symm {n : ℕ} [NeZero n] {v : Vertex n}
    {ξ ζ : NonnegativeTorusHeight n} (h : AdaptedSameOutside v ξ ζ) :
    AdaptedSameOutside v ζ ξ := fun w hw => (h w hw).symm

lemma AdaptedSameOutside.trans {n : ℕ} [NeZero n] {v : Vertex n}
    {ξ η ζ : NonnegativeTorusHeight n}
    (hξη : AdaptedSameOutside v ξ η) (hηζ : AdaptedSameOutside v η ζ) :
    AdaptedSameOutside v ξ ζ := fun w hw => (hξη w hw).trans (hηζ w hw)

/-- The literal raw `2^k` weight as a supported finite law on the common
ambient type.  Its off-support values are definitionally zero through
`adaptedRawWeight`, not replacements of an existing positive law. -/
def adaptedRawSupportedFiniteLaw {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n) :
    SupportedFiniteLaw (NonnegativeTorusHeight n) where
  weight := adaptedRawWeight D
  support ξ := AbsoluteAdaptedCondition D ξ
  weight_nonneg := adaptedRawWeight_nonneg D
  weight_pos ξ hξ := (adaptedRawWeight_pos_iff D ξ).mpr hξ
  weight_eq_zero ξ hξ := (adaptedRawWeight_eq_zero_iff D ξ).mpr hξ

@[simp] lemma adaptedRawSupportedFiniteLaw_weight {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (ξ : NonnegativeTorusHeight n) :
    (adaptedRawSupportedFiniteLaw D).weight ξ = adaptedRawWeight D ξ := rfl

@[simp] lemma adaptedRawSupportedFiniteLaw_support {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (ξ : NonnegativeTorusHeight n) :
    (adaptedRawSupportedFiniteLaw D).support ξ = AbsoluteAdaptedCondition D ξ := rfl

/-- Supported states of the raw law are definitionally the already existing
adapted-profile subtype. -/
example {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n) :
    SupportedFiniteLaw.State (adaptedRawSupportedFiniteLaw D) = AdaptedProfile n D := rfl

/-- Transport an existing nonempty adapted fibre to the supported-state
interface.  This instance is unavailable when the adapted fibre is empty. -/
instance adaptedRawSupportedFiniteLaw_nonemptyState {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) [Nonempty (AdaptedProfile n D)] :
    Nonempty (SupportedFiniteLaw.State (adaptedRawSupportedFiniteLaw D)) :=
  inferInstanceAs (Nonempty (AdaptedProfile n D))

/-- Exact raw point-mass convergence on all nonnegative profiles.  The only
reachability input is irreducibility on the actual adapted support. -/
theorem tendsto_adaptedRaw_pointMass_sum_mul_of_period_of_irreducible
    {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)]
    {schedule : ℕ → Vertex n} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hirr : UpdateIrreducible schedule (AdaptedProfileSameOutside D))
    (x : AdaptedProfile n D) (F : NonnegativeTorusHeight n → ℝ) :
    Tendsto (fun k => ∑ ξ,
      iterateUpdates (adaptedRawWeight D) (fun v => AdaptedSameOutside v)
        schedule (pointMass x.1) k ξ * F ξ)
      atTop (𝓝 ((∑ ξ, adaptedRawWeight D ξ * F ξ) /
        ∑ ξ, adaptedRawWeight D ξ)) := by
  exact SupportedFiniteLaw.tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_irreducible
    (adaptedRawSupportedFiniteLaw D) (fun v => AdaptedSameOutside v)
    (fun v ξ => AdaptedSameOutside.refl v ξ)
    (fun v {ξ ζ} h => AdaptedSameOutside.symm (v := v) h)
    (fun v {ξ η ζ} hxy hyz => AdaptedSameOutside.trans (v := v) hxy hyz)
    hT hperiod hirr x F

/-- The common-ambient normalized raw expectation is literally the normalized
expectation on the adapted-profile subtype. -/
lemma adaptedRaw_normalized_expectation {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (F : NonnegativeTorusHeight n → ℝ) :
    (∑ ξ, adaptedRawWeight D ξ * F ξ) / (∑ ξ, adaptedRawWeight D ξ) =
      (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * F ξ.1) /
        ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ := by
  rw [sum_adaptedRawWeight D F]
  have hden := sum_adaptedRawWeight D (fun _ => (1 : ℝ))
  simp only [mul_one] at hden
  rw [hden]

/-- The normalized raw limit can equivalently be written as the actual
adapted-profile expectation. -/
theorem tendsto_adaptedRaw_pointMass_sum_mul_of_period_of_irreducible_subtypeLimit
    {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)]
    {schedule : ℕ → Vertex n} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hirr : UpdateIrreducible schedule (AdaptedProfileSameOutside D))
    (x : AdaptedProfile n D) (F : NonnegativeTorusHeight n → ℝ) :
    Tendsto (fun k => ∑ ξ,
      iterateUpdates (adaptedRawWeight D) (fun v => AdaptedSameOutside v)
        schedule (pointMass x.1) k ξ * F ξ)
      atTop (𝓝 ((∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * F ξ.1) /
        ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ)) := by
  rw [← adaptedRaw_normalized_expectation D F]
  exact tendsto_adaptedRaw_pointMass_sum_mul_of_period_of_irreducible
    D hT hperiod hirr x F

/-- **Conditional cross-`D` theorem.**  If every supported ordered pair has
an exact raw ordered local coupling and both supported chains are irreducible
for one periodic schedule, then normalized increasing expectations compare
in the same order.  Both sides use the original common-ambient raw laws. -/
theorem adaptedRaw_normalized_sum_mul_le_of_period_of_irreducible
    {n : ℕ} [NeZero n] (D D' : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] [Nonempty (AdaptedProfile n D')]
    (C : ∀ v : Vertex n, ∀ ξ η : NonnegativeTorusHeight n,
      AbsoluteAdaptedCondition D ξ → AbsoluteAdaptedCondition D' η → ξ ≤ η →
      LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
        (AdaptedSameOutside v) (AdaptedSameOutside v) ξ η)
    {schedule : ℕ → Vertex n} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hirrD : UpdateIrreducible schedule (AdaptedProfileSameOutside D))
    (hirrD' : UpdateIrreducible schedule (AdaptedProfileSameOutside D'))
    (x : AdaptedProfile n D) (y : AdaptedProfile n D') (hxy : x.1 ≤ y.1)
    {F : NonnegativeTorusHeight n → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b) :
    (∑ ξ, adaptedRawWeight D ξ * F ξ) / (∑ ξ, adaptedRawWeight D ξ) ≤
      (∑ ξ, adaptedRawWeight D' ξ * F ξ) / ∑ ξ, adaptedRawWeight D' ξ := by
  exact SupportedFiniteLaw.normalized_sum_mul_le_of_period_of_irreducible
    (adaptedRawSupportedFiniteLaw D) (adaptedRawSupportedFiniteLaw D')
    (fun v => AdaptedSameOutside v)
    (fun v ξ => AdaptedSameOutside.refl v ξ)
    (fun v {ξ ζ} h => AdaptedSameOutside.symm (v := v) h)
    (fun v {ξ η ζ} hxy hyz => AdaptedSameOutside.trans (v := v) hxy hyz)
    (fun v p hp hporder => C v p.1 p.2 hp.1 hp.2 hporder)
    hT hperiod hirrD hirrD' x y hxy hF

/-- The same cross-`D` comparison written with the actual adapted-profile
normalizations rather than their equal common-ambient raw forms. -/
theorem adaptedProfile_normalized_sum_mul_le_of_period_of_irreducible
    {n : ℕ} [NeZero n] (D D' : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] [Nonempty (AdaptedProfile n D')]
    (C : ∀ v : Vertex n, ∀ ξ η : NonnegativeTorusHeight n,
      AbsoluteAdaptedCondition D ξ → AbsoluteAdaptedCondition D' η → ξ ≤ η →
      LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
        (AdaptedSameOutside v) (AdaptedSameOutside v) ξ η)
    {schedule : ℕ → Vertex n} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hirrD : UpdateIrreducible schedule (AdaptedProfileSameOutside D))
    (hirrD' : UpdateIrreducible schedule (AdaptedProfileSameOutside D'))
    (x : AdaptedProfile n D) (y : AdaptedProfile n D') (hxy : x.1 ≤ y.1)
    {F : NonnegativeTorusHeight n → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b) :
    (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * F ξ.1) /
        (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ) ≤
      (∑ ξ : AdaptedProfile n D', adaptedProfileWeight ξ * F ξ.1) /
        ∑ ξ : AdaptedProfile n D', adaptedProfileWeight ξ := by
  rw [← adaptedRaw_normalized_expectation D F, ← adaptedRaw_normalized_expectation D' F]
  exact adaptedRaw_normalized_sum_mul_le_of_period_of_irreducible
    D D' C hT hperiod hirrD hirrD' x y hxy hF

/-- Connectivity form of literal raw convergence, for direct use with a
geometric `UpdateConnected` proof on the adapted support. -/
theorem tendsto_adaptedRaw_pointMass_sum_mul_of_period_of_updateConnected
    {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)]
    {schedule : ℕ → Vertex n} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hfair : CofinalSchedule schedule)
    (hconn : UpdateConnected (AdaptedProfileSameOutside D))
    (x : AdaptedProfile n D) (F : NonnegativeTorusHeight n → ℝ) :
    Tendsto (fun k => ∑ ξ,
      iterateUpdates (adaptedRawWeight D) (fun v => AdaptedSameOutside v)
        schedule (pointMass x.1) k ξ * F ξ)
      atTop (𝓝 ((∑ ξ, adaptedRawWeight D ξ * F ξ) /
        ∑ ξ, adaptedRawWeight D ξ)) := by
  exact SupportedFiniteLaw.tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_updateConnected
    (adaptedRawSupportedFiniteLaw D) (fun v => AdaptedSameOutside v)
    (fun v ξ => AdaptedSameOutside.refl v ξ)
    (fun v {ξ ζ} h => AdaptedSameOutside.symm (v := v) h)
    (fun v {ξ η ζ} hxy hyz => AdaptedSameOutside.trans (v := v) hxy hyz)
    hT hperiod hfair hconn x F

/-- Connectivity form of the conditional cross-`D` comparison. -/
theorem adaptedRaw_normalized_sum_mul_le_of_period_of_updateConnected
    {n : ℕ} [NeZero n] (D D' : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] [Nonempty (AdaptedProfile n D')]
    (C : ∀ v : Vertex n, ∀ ξ η : NonnegativeTorusHeight n,
      AbsoluteAdaptedCondition D ξ → AbsoluteAdaptedCondition D' η → ξ ≤ η →
      LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
        (AdaptedSameOutside v) (AdaptedSameOutside v) ξ η)
    {schedule : ℕ → Vertex n} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hfair : CofinalSchedule schedule)
    (hconnD : UpdateConnected (AdaptedProfileSameOutside D))
    (hconnD' : UpdateConnected (AdaptedProfileSameOutside D'))
    (x : AdaptedProfile n D) (y : AdaptedProfile n D') (hxy : x.1 ≤ y.1)
    {F : NonnegativeTorusHeight n → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b) :
    (∑ ξ, adaptedRawWeight D ξ * F ξ) / (∑ ξ, adaptedRawWeight D ξ) ≤
      (∑ ξ, adaptedRawWeight D' ξ * F ξ) / ∑ ξ, adaptedRawWeight D' ξ := by
  exact SupportedFiniteLaw.normalized_sum_mul_le_of_period_of_updateConnected
    (adaptedRawSupportedFiniteLaw D) (adaptedRawSupportedFiniteLaw D')
    (fun v => AdaptedSameOutside v)
    (fun v ξ => AdaptedSameOutside.refl v ξ)
    (fun v {ξ ζ} h => AdaptedSameOutside.symm (v := v) h)
    (fun v {ξ η ζ} hxy hyz => AdaptedSameOutside.trans (v := v) hxy hyz)
    (fun v p hp hporder => C v p.1 p.2 hp.1 hp.2 hporder)
    hT hperiod hfair hconnD hconnD' x y hxy hF

/-- The connected-support comparison written with actual adapted-profile
normalizations. -/
theorem adaptedProfile_normalized_sum_mul_le_of_period_of_updateConnected
    {n : ℕ} [NeZero n] (D D' : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] [Nonempty (AdaptedProfile n D')]
    (C : ∀ v : Vertex n, ∀ ξ η : NonnegativeTorusHeight n,
      AbsoluteAdaptedCondition D ξ → AbsoluteAdaptedCondition D' η → ξ ≤ η →
      LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
        (AdaptedSameOutside v) (AdaptedSameOutside v) ξ η)
    {schedule : ℕ → Vertex n} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hfair : CofinalSchedule schedule)
    (hconnD : UpdateConnected (AdaptedProfileSameOutside D))
    (hconnD' : UpdateConnected (AdaptedProfileSameOutside D'))
    (x : AdaptedProfile n D) (y : AdaptedProfile n D') (hxy : x.1 ≤ y.1)
    {F : NonnegativeTorusHeight n → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b) :
    (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * F ξ.1) /
        (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ) ≤
      (∑ ξ : AdaptedProfile n D', adaptedProfileWeight ξ * F ξ.1) /
        ∑ ξ : AdaptedProfile n D', adaptedProfileWeight ξ := by
  rw [← adaptedRaw_normalized_expectation D F, ← adaptedRaw_normalized_expectation D' F]
  exact adaptedRaw_normalized_sum_mul_le_of_period_of_updateConnected
    D D' C hT hperiod hfair hconnD hconnD' x y hxy hF

end
end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.adaptedRawSupportedFiniteLaw
#print axioms SquareIce.TorusLimit.tendsto_adaptedRaw_pointMass_sum_mul_of_period_of_irreducible
#print axioms SquareIce.TorusLimit.adaptedRaw_normalized_sum_mul_le_of_period_of_irreducible
#print axioms SquareIce.TorusLimit.adaptedProfile_normalized_sum_mul_le_of_period_of_irreducible
#print axioms SquareIce.TorusLimit.tendsto_adaptedRaw_pointMass_sum_mul_of_period_of_updateConnected
#print axioms SquareIce.TorusLimit.adaptedRaw_normalized_sum_mul_le_of_period_of_updateConnected
#print axioms SquareIce.TorusLimit.adaptedProfile_normalized_sum_mul_le_of_period_of_updateConnected
