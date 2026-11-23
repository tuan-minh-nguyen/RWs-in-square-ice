import SquareIce.TorusLimit.AbsoluteProfileHeatBathConvergence
import SquareIce.TorusLimit.AdaptedProfileCrossFibers
import SquareIce.TorusLimit.AdaptedAbsoluteProfileFKG

/-!
# Heat-bath convergence for literal adapted absolute-profile laws

The normalized `2^k` weight on the compatible absolute-profile subtype is made
into the finite positive law consumed by the generic convergence theorem.
Thus irreducibility of a periodic schedule of the literal one-coordinate
fibres implies convergence from point masses to the actual normalized adapted
expectations, and hence to expectations under `adaptedZeroWindingMeasure`.
This file does not prove that geometric irreducibility, an ordered coupling,
or CBC between two different boundary data sets.
-/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance adaptedProfileConvergencePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1200000

/-- Actual-environment admissibility supplies profile admissibility. -/
noncomputable instance adaptedProfile_nonempty_of_zeroWinding
    {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedZeroWindingEnvironment n D)] : Nonempty (AdaptedProfile n D) := by
  letI : Nonempty (AdaptedHeight n D) :=
    (zeroWindingAdaptedEquiv n D).nonempty_congr.mp inferInstance
  exact (nonempty_adaptedHeight_iff n D).mp inferInstance

/-- Exact one-coordinate exterior relation on the compatible adapted subtype. -/
def AdaptedProfileSameOutside {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (v : Vertex n) :
    AdaptedProfile n D → AdaptedProfile n D → Prop :=
  fun ξ ζ => AdaptedSameOutside v ξ.1 ζ.1

lemma AdaptedProfileSameOutside.refl {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (v : Vertex n) (ξ : AdaptedProfile n D) :
    AdaptedProfileSameOutside D v ξ ξ := fun _ _ => rfl

lemma AdaptedProfileSameOutside.symm {n : ℕ} [NeZero n]
    {D : AdaptedBoundaryData n} {v : Vertex n} {ξ ζ : AdaptedProfile n D}
    (h : AdaptedProfileSameOutside D v ξ ζ) :
    AdaptedProfileSameOutside D v ζ ξ := fun w hw => (h w hw).symm

lemma AdaptedProfileSameOutside.trans {n : ℕ} [NeZero n]
    {D : AdaptedBoundaryData n} {v : Vertex n} {ξ η ζ : AdaptedProfile n D}
    (hξη : AdaptedProfileSameOutside D v ξ η)
    (hηζ : AdaptedProfileSameOutside D v η ζ) :
    AdaptedProfileSameOutside D v ξ ζ := fun w hw => (hξη w hw).trans (hηζ w hw)

/-- The literal normalized `2^k` law as a `PositiveFiniteLaw`. -/
def adaptedPositiveFiniteLaw {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] : PositiveFiniteLaw (AdaptedProfile n D) where
  weight ξ := adaptedProfileWeight ξ / ∑ η : AdaptedProfile n D, adaptedProfileWeight η
  weight_pos ξ := div_pos (adaptedProfileWeight_pos ξ) (adaptedProfileWeight_sum_pos n D)
  sum_weight := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (adaptedProfileWeight_sum_pos n D))

lemma adaptedPositiveFiniteLaw_expectation {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) [Nonempty (AdaptedProfile n D)]
    (F : AdaptedProfile n D → ℝ) :
    (∑ ξ, (adaptedPositiveFiniteLaw D).weight ξ * F ξ) =
      (∑ ξ, adaptedProfileWeight ξ * F ξ) /
        ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ := by
  change (∑ ξ, (adaptedProfileWeight ξ /
    ∑ η : AdaptedProfile n D, adaptedProfileWeight η) * F ξ) = _
  calc
    (∑ ξ, (adaptedProfileWeight ξ /
        ∑ η : AdaptedProfile n D, adaptedProfileWeight η) * F ξ) =
        ∑ ξ, adaptedProfileWeight ξ * F ξ /
          ∑ η : AdaptedProfile n D, adaptedProfileWeight η := by
      apply Finset.sum_congr rfl
      intro ξ _
      ring
    _ = _ := (Finset.sum_div _ _ _).symm

/-- Exact adapted-profile specialization of irreducible periodic convergence.
The only graph hypothesis is the actual `UpdateReachable` relation of the
literal one-coordinate fibres. -/
theorem tendsto_adaptedProfile_pointMass_sum_mul_of_period_of_irreducible
    {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)]
    {schedule : ℕ → Vertex n} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hirr : UpdateIrreducible schedule (AdaptedProfileSameOutside D))
    (x : AdaptedProfile n D) (F : AdaptedProfile n D → ℝ) :
    Tendsto (fun k => ∑ ξ,
      iterateUpdates (adaptedPositiveFiniteLaw D).weight
        (AdaptedProfileSameOutside D) schedule (pointMass x) k ξ * F ξ)
      atTop (𝓝 ((∑ ξ, adaptedProfileWeight ξ * F ξ) /
        ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ)) := by
  rw [← adaptedPositiveFiniteLaw_expectation D F]
  exact tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_irreducible
    (adaptedPositiveFiniteLaw D) (AdaptedProfileSameOutside.refl D)
    (fun _ => AdaptedProfileSameOutside.symm)
    (fun _ => AdaptedProfileSameOutside.trans) hT hperiod hirr x F

/-- The same convergence with its limit written as an integral under the
actual uniform measure on compatible zero-winding environments. -/
theorem tendsto_adaptedZeroWinding_pointMass_sum_mul_of_period_of_irreducible
    {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedZeroWindingEnvironment n D)]
    {schedule : ℕ → Vertex n} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hirr : UpdateIrreducible schedule (AdaptedProfileSameOutside D))
    (x : AdaptedProfile n D) (F : NonnegativeTorusHeight n → ℝ) :
    Tendsto (fun k => ∑ ξ,
      iterateUpdates (adaptedPositiveFiniteLaw D).weight
        (AdaptedProfileSameOutside D) schedule (pointMass x) k ξ * F ξ.1)
      atTop (𝓝 (∫ ω, F (adaptedEnvironmentAbsoluteHeight ω)
        ∂adaptedZeroWindingMeasure n D)) := by
  rw [integral_adaptedZeroWinding_abs]
  exact tendsto_adaptedProfile_pointMass_sum_mul_of_period_of_irreducible
    D hT hperiod hirr x (fun ξ => F ξ.1)

end
end SquareIce.TorusLimit
