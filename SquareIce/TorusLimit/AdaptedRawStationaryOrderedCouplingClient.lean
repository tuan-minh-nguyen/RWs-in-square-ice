import SquareIce.TorusLimit.AdaptedRawStationaryOrderedCoupling

/-!
# Concrete client: free adapted data on the actual two-torus

This is not a one-point finite test. The ambient profiles come from the actual
zero-winding two-torus library. Empty positive wiring still leaves the full
family of nonnegative absolute profiles and its literal `2 ^ k` weights.
-/

open scoped BigOperators Topology
open MeasureTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.RaySpinkaM2.Client

open SquareIce.TorusLimit SquareIce.TorusLimit.RaySpinkaM2
open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance : Nonempty (ZeroWindingEnvironment 2) :=
  zeroWindingEnvironment_nonempty 0

local instance : MeasurableSpace (NonnegativeTorusHeight 2) := ⊤

/-- The adapted data with no constrained vertices, on the actual two-torus. -/
def freeData : AdaptedBoundaryData 2 := positiveWiringData ∅

/-- The free adapted profile family is inhabited by every nonnegative torus
profile, in particular by the profile of the explicit checker environment. -/
noncomputable instance freeDataProfileNonempty : Nonempty (AdaptedProfile 2 freeData) := by
  let ξ := Classical.arbitrary (NonnegativeTorusHeight 2)
  refine ⟨⟨ξ, ?_⟩⟩
  intro v hv
  change v ∈ (positiveWiringData (∅ : Set (Vertex 2))).boundary at hv
  rw [positiveWiring_boundary] at hv
  exact hv.elim

/-- Reflexive nonnegative boundary order on the free data. -/
theorem freeDataOrder : AdaptedBoundaryNonnegativeOrder freeData freeData where
  same_boundary := rfl
  Bpos_nested := Set.Subset.rfl
  lower_le := fun _ _ => le_rfl
  upper_le := fun _ _ => le_rfl

/-- The genuinely constructed product probability mass in the concrete client. -/
noncomputable def freeCoupling : NormalizedOrderedCoupling
    (adaptedRawSupportedFiniteLaw freeData) (adaptedRawSupportedFiniteLaw freeData) :=
  adaptedRawNormalizedOrderedCoupling freeData freeData freeDataOrder

/-- The constructed client mass is normalized. -/
theorem freeCoupling_sum_weight : ∑ p, freeCoupling.weight p = 1 :=
  freeCoupling.sum_weight

/-- Every atom of positive client mass is ordered. -/
theorem freeCoupling_ordered (p : NonnegativeTorusHeight 2 × NonnegativeTorusHeight 2)
    (hp : freeCoupling.weight p ≠ 0) : p.1 ≤ p.2 :=
  freeCoupling.ordered p hp

/-- The first marginal is the exact normalized raw adapted law, not an
expectation-level surrogate. -/
theorem freeCoupling_fst_margin (ξ : NonnegativeTorusHeight 2) :
    (∑ η, freeCoupling.weight (ξ, η)) =
      adaptedRawWeight freeData ξ / ∑ ζ, adaptedRawWeight freeData ζ :=
  freeCoupling.fst_margin ξ

/-- The second marginal is likewise exact. -/
theorem freeCoupling_snd_margin (η : NonnegativeTorusHeight 2) :
    (∑ ξ, freeCoupling.weight (ξ, η)) =
      adaptedRawWeight freeData η / ∑ ζ, adaptedRawWeight freeData ζ :=
  freeCoupling.snd_margin η

/-- The cross-lattice initialization is inhabited and ordered in the concrete
client, with no supplied profile pair. -/
theorem freeData_minimum_le_maximum :
    (adaptedProfileMinimum freeData).1 ≤ (adaptedProfileMaximum freeData).1 :=
  adaptedProfileMinimum_le_maximum_of_nonnegativeOrder freeData freeData freeDataOrder

/-- The final coupling route also proves the concrete self-comparison for an
arbitrary increasing real observable. -/
theorem freeData_cbc {F : NonnegativeTorusHeight 2 → ℝ}
    (hF : ∀ {a b}, a ≤ b → F a ≤ F b) :
    (∑ ξ, adaptedRawWeight freeData ξ * F ξ) / (∑ ξ, adaptedRawWeight freeData ξ) ≤
      (∑ ξ, adaptedRawWeight freeData ξ * F ξ) / ∑ ξ, adaptedRawWeight freeData ξ :=
  adaptedRaw_normalized_sum_mul_le_of_orderedCoupling freeData freeData freeDataOrder hF

/-- The standard PMF-to-measure construction is a probability measure. -/
theorem freeCoupling_pmf_isProbability : IsProbabilityMeasure freeCoupling.toPMF.toMeasure :=
  inferInstance

/-- The concrete product PMF has ordered support. -/
theorem freeCoupling_pmf_ordered {p : NonnegativeTorusHeight 2 × NonnegativeTorusHeight 2}
    (hp : p ∈ freeCoupling.toPMF.support) : p.1 ≤ p.2 :=
  freeCoupling.ordered_of_mem_support hp

/-- The first product-PMF coordinate is exactly the normalized raw PMF. -/
theorem freeCoupling_map_fst :
    freeCoupling.toPMF.map Prod.fst =
      normalizedSupportedPMF (adaptedRawSupportedFiniteLaw freeData) :=
  freeCoupling.map_fst

/-- The second product-PMF coordinate is exactly the normalized raw PMF. -/
theorem freeCoupling_map_snd :
    freeCoupling.toPMF.map Prod.snd =
      normalizedSupportedPMF (adaptedRawSupportedFiniteLaw freeData) :=
  freeCoupling.map_snd

end
end SquareIce.TorusLimit.RaySpinkaM2.Client

#check @SquareIce.TorusLimit.RaySpinkaM2.Client.freeData
#check @SquareIce.TorusLimit.RaySpinkaM2.Client.freeDataProfileNonempty
#check @SquareIce.TorusLimit.RaySpinkaM2.Client.freeDataOrder
#check @SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling
#check @SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling_sum_weight
#check @SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling_ordered
#check @SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling_fst_margin
#check @SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling_snd_margin
#check @SquareIce.TorusLimit.RaySpinkaM2.Client.freeData_minimum_le_maximum
#check @SquareIce.TorusLimit.RaySpinkaM2.Client.freeData_cbc
#print axioms SquareIce.TorusLimit.RaySpinkaM2.Client.freeData
#print axioms SquareIce.TorusLimit.RaySpinkaM2.Client.freeDataProfileNonempty
#print axioms SquareIce.TorusLimit.RaySpinkaM2.Client.freeDataOrder
#print axioms SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling
#print axioms SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling_sum_weight
#print axioms SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling_ordered
#print axioms SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling_fst_margin
#print axioms SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling_snd_margin
#print axioms SquareIce.TorusLimit.RaySpinkaM2.Client.freeData_minimum_le_maximum
#print axioms SquareIce.TorusLimit.RaySpinkaM2.Client.freeData_cbc

#check @SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling_pmf_isProbability
#check @SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling_pmf_ordered
#print axioms SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling_pmf_isProbability
#print axioms SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling_pmf_ordered

#check @SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling_map_fst
#check @SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling_map_snd
#print axioms SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling_map_fst
#print axioms SquareIce.TorusLimit.RaySpinkaM2.Client.freeCoupling_map_snd
