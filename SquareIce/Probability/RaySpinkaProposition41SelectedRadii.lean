import SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii
import SquareIce.Probability.RaySpinkaStoppedProposition41

set_option warningAsError true

/-!
# Canonical selected rightmost crossings of finite essential loops

Every certified loop around the origin has a nonnegative east-axis circuit
vertex: a cardinal east-axis path from the enclosed origin to a finite exterior
point must meet the circuit.  The finite set of all such radii therefore has a
maximum.  This constructs the unique radius required by
`RightmostEastCrossing`, instead of assuming a rightmost-radius assignment.

On a circuit certified to be the complete boundary of its diamond enclosure,
the selected radius is exactly the diamond radius.  No simplicity, probability,
or stopped-history premise is used.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Proposition41SelectedRadii

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.StoppedProposition41
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open SquareIce.RaySpinka.Proposition41AnnulusGeometry
open SquareIce.RaySpinka.Proposition41NativeAnnulus
open SquareIce.RaySpinka.Proposition41ContemporaryRadii
open LoopGeometry

noncomputable section

local instance selectedRadiiPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The finite set of nonnegative east-axis radii occurring on a literal
circuit list. -/
private def eastCrossingRadii (C : List (ℤ × ℤ)) : Finset ℕ :=
  (C.toFinset.filter fun z => z.2 = 0 ∧ 0 ≤ z.1).image fun z => z.1.toNat

/-- Membership in `eastCrossingRadii` is exactly literal nonnegative east-axis
membership in the source circuit. -/
private theorem mem_eastCrossingRadii_iff {C : List (ℤ × ℤ)} {r : ℕ} :
    r ∈ eastCrossingRadii C ↔ (((r : ℤ), 0) : ℤ × ℤ) ∈ C := by
  constructor
  · intro hr
    simp only [eastCrossingRadii, Finset.mem_image, Finset.mem_filter,
      List.mem_toFinset] at hr
    obtain ⟨z, ⟨hzC, hz0, hznonneg⟩, hzr⟩ := hr
    have hfst : ((z.1.toNat : ℕ) : ℤ) = z.1 := Int.toNat_of_nonneg hznonneg
    have hz : z = (((r : ℤ), 0) : ℤ × ℤ) := by
      apply Prod.ext
      · rw [← hzr]
        exact hfst.symm
      · exact hz0
    rwa [← hz]
  · intro hr
    apply Finset.mem_image.mpr
    refine ⟨((r : ℤ), 0), ?_, ?_⟩
    · simp only [Finset.mem_filter, List.mem_toFinset]
      exact ⟨hr, by simp⟩
    · exact Int.toNat_natCast r

/-- A finite circuit with one nonnegative east-axis vertex has a rightmost
nonnegative east-axis crossing. -/
private theorem exists_rightmostEastCrossing_of_mem {C : List (ℤ × ℤ)} {r : ℕ}
    (hr : (((r : ℤ), 0) : ℤ × ℤ) ∈ C) :
    ∃ ℓ : ℕ, RightmostEastCrossing C ℓ := by
  let S := eastCrossingRadii C
  have hS : S.Nonempty := ⟨r, mem_eastCrossingRadii_iff.mpr hr⟩
  obtain ⟨ℓ, hℓS, hmax⟩ := S.exists_max_image (fun x => x) hS
  refine ⟨ℓ, mem_eastCrossingRadii_iff.mp hℓS, ?_⟩
  intro s hs
  exact hmax s (mem_eastCrossingRadii_iff.mpr hs)

/-- Jordan separation supplies a nonnegative east-axis vertex on every
certified loop around the origin. -/
private theorem exists_nonnegative_east_circuit {h : ℤ × ℤ → ℤ} {q : ℤ}
    (γ : CertifiedLevelLoop h 0 q) :
    ∃ r : ℕ, (((r : ℤ), 0) : ℤ × ℤ) ∈ γ.circuit := by
  obtain ⟨B, h0B, hBD⟩ := exists_east_not_mem_enclosed γ 0
  have haS : (0 : ℤ × ℤ) ∈ EastOf 0 := by
    exact ⟨rfl, by simp⟩
  have hp : CardinalPathWithin (EastOf 0) (0 : ℤ × ℤ) ((B : ℤ), 0) := by
    have hzero : (((0 : ℕ) : ℤ), 0) = (0 : ℤ × ℤ) := by
      ext <;> simp
    rw [← hzero]
    exact cardinalPathWithin_east h0B
  obtain ⟨c, hcC, hcS⟩ := exists_circuit_mem_of_cardinalPathWithin
    γ γ.target_mem hBD haS hp
  have hcnonneg : (0 : ℤ) ≤ c.1 := hcS.2
  refine ⟨c.1.toNat, ?_⟩
  have hfst : ((c.1.toNat : ℕ) : ℤ) = c.1 := Int.toNat_of_nonneg hcnonneg
  have hsnd : (0 : ℤ) = c.2 := hcS.1.symm
  simpa only [hfst, hsnd] using hcC

/-- Every actual certified essential loop around the origin has a rightmost
nonnegative east-axis crossing. -/
theorem exists_rightmostEastCrossing {h : ℤ × ℤ → ℤ} {q : ℤ}
    (γ : CertifiedLevelLoop h 0 q) :
    ∃ ℓ : ℕ, RightmostEastCrossing γ.circuit ℓ := by
  obtain ⟨r, hr⟩ := exists_nonnegative_east_circuit γ
  exact exists_rightmostEastCrossing_of_mem hr

/-- The canonical selected rightmost nonnegative east-axis radius of an
actual essential loop.  Uniqueness of the rightmost crossing makes this
selection independent of the choice used in its definition. -/
noncomputable def selectedEastRadius {h : ℤ × ℤ → ℤ}
    (γ : EssentialLoopDatum h 0) : ℕ :=
  Classical.choose (exists_rightmostEastCrossing γ.certificate)

/-- The selected radius is a literal rightmost circuit crossing. -/
theorem selectedEastRadius_spec {h : ℤ × ℤ → ℤ}
    (γ : EssentialLoopDatum h 0) :
    RightmostEastCrossing γ.certificate.circuit (selectedEastRadius γ) :=
  Classical.choose_spec (exists_rightmostEastCrossing γ.certificate)

/-- Any proved rightmost crossing computes the canonical selected radius. -/
theorem selectedEastRadius_eq {h : ℤ × ℤ → ℤ}
    {γ : EssentialLoopDatum h 0} {ℓ : ℕ}
    (hℓ : RightmostEastCrossing γ.certificate.circuit ℓ) :
    selectedEastRadius γ = ℓ :=
  rightmostEastCrossing_unique (selectedEastRadius_spec γ) hℓ

/-- A complete diamond-boundary certificate gives its rightmost crossing. -/
private theorem rightmostEastCrossing_of_diamond_certificate {h : ℤ × ℤ → ℤ}
    {γ : EssentialLoopDatum h 0} {n : ℕ}
    (hdom : γ.certificate.enclosed = diamond n)
    (hcircuit : ∀ z ∈ γ.certificate.circuit, z ∈ repeatedCircuit n) :
    RightmostEastCrossing γ.certificate.circuit n := by
  apply rightmostEastCrossing_of_mem_iff_repeatedCircuit
  intro z
  exact ⟨hcircuit z,
    mem_certified_circuit_of_mem_repeatedCircuit hdom hcircuit⟩

/-- On a complete diamond-boundary certificate, canonical selection returns
exactly the source diamond radius. -/
theorem selectedEastRadius_eq_of_diamond_certificate {h : ℤ × ℤ → ℤ}
    {γ : EssentialLoopDatum h 0} {n : ℕ}
    (hdom : γ.certificate.enclosed = diamond n)
    (hcircuit : ∀ z ∈ γ.certificate.circuit, z ∈ repeatedCircuit n) :
    selectedEastRadius γ = n :=
  selectedEastRadius_eq (rightmostEastCrossing_of_diamond_certificate hdom hcircuit)

/-- The selected radii on a root-augmented genuine essential trace form a
nonincreasing chain, with no separate rightmost-radius premise. -/
theorem genuineEssentialTrace_isChain_selectedEastRadius
    {h : ℤ × ℤ → ℤ} (fuel : ℕ) (parent : EssentialLoopDatum h 0) :
    (parent :: genuineEssentialTrace fuel parent).IsChain
      (fun γ δ => selectedEastRadius δ ≤ selectedEastRadius γ) := by
  apply genuineEssentialTrace_isChain_rightmostEastCrossing
  intro γ _hγ
  exact selectedEastRadius_spec γ

end
end SquareIce.RaySpinka.Proposition41SelectedRadii
