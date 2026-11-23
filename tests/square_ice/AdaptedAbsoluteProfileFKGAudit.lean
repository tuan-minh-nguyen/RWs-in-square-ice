import SquareIce.TorusLimit.AdaptedAbsoluteProfileFKG

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit
open InfiniteVolume

noncomputable section
local instance auditPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

#print axioms weighted_fkg_of_monotone_of_nonneg_version
#print axioms adaptedProfileSublattice
#print axioms adaptedProfileDistribLattice
#print axioms adaptedProfile_sup_apply
#print axioms adaptedProfile_inf_apply
#print axioms adaptedProfileWeight_holley
#print axioms adaptedProfile_weighted_fkg
#print axioms adaptedProfile_normalized_fkg
#print axioms adaptedZeroWinding_abs_fkg_integral
#print axioms adaptedProfile_weighted_fkg_of_monotone
#print axioms adaptedProfile_normalized_fkg_of_monotone
#print axioms adaptedZeroWinding_abs_fkg_integral_of_monotone

#check adaptedProfileWeight_holley
#check adaptedProfile_weighted_fkg
#check adaptedProfile_normalized_fkg
#check adaptedZeroWinding_abs_fkg_integral
#check adaptedProfile_weighted_fkg_of_monotone
#check adaptedProfile_normalized_fkg_of_monotone
#check adaptedZeroWinding_abs_fkg_integral_of_monotone

/-- Source-fidelity check: closure really concerns the constrained union,
with both the lower and upper extended-integer bounds, rather than only
positive wiring. -/
example {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    (ξ η : AdaptedProfile n D) (v : Vertex n) (hv : v ∈ D.Bpos ∪ D.Bsym) :
    torusHeightAt (ξ ⊔ η).1.1 v ∈ D.κ v ∧
      torusHeightAt (ξ ⊓ η).1.1 v ∈ D.κ v := by
  exact ⟨(ξ ⊔ η).2 v hv, (ξ ⊓ η).2 v hv⟩

/-- The Holley conclusion retains the changing free-component counts at all
four profiles, with no numerical approximation of the powers of two. -/
example {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    (ξ η : AdaptedProfile n D) :
    (2 : ℝ) ^ Fintype.card (FreeComponent ξ.1 D.Bpos) *
        (2 : ℝ) ^ Fintype.card (FreeComponent η.1 D.Bpos) ≤
      (2 : ℝ) ^ Fintype.card (FreeComponent (ξ ⊓ η).1 D.Bpos) *
        (2 : ℝ) ^ Fintype.card (FreeComponent (ξ ⊔ η).1 D.Bpos) :=
  adaptedProfileWeight_holley D ξ η

end
end SquareIce.TorusLimit
