import SquareIce.Components.PhysicalComponentConditionalMoments
import SquareIce.Components.NonSingletonActualComponentSignsClient

/-!
# Client: coherent same-component marks and original dyadic moments

The first theorem applies the exact physical-component second-moment transport
to the original full measure.  The second is a concrete non-singleton native
square-ice calculation: two distinct odd-face marks of the four-point defect
component have one shared sign, so their conditional second moment is the
square of their sum.  It is not a two-seed independent-fair-bit model.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality CompatibleO1

noncomputable section

/-- Full-measure form of the original signed same-scale moment formula. -/
theorem integral_originalSameScaleMoment_univ
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x y : Lattice) :
    (∫ ω,
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω *
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) y ω
        ∂D.π) =
      ∫ ω, physicalSameScaleMoment D hfinite n x y ω ∂D.π := by
  simpa only [Measure.restrict_univ] using
    integral_originalSameScaleMoment S hfinite n x y Set.univ MeasurableSet.univ

end
end SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments

namespace SquareIce.FiniteOrbitExample

open Components ComponentBandBridge ComponentTranslation InfiniteVolume TorusLimit
open ComponentBandBridge.ComponentNormalized
open ComponentBandBridge.ComponentConditionalOrthogonality
open ComponentBandBridge.PhysicalComponentConditionalMoments
open CrossingFirstMoment.OrbitFiniteEnergy
open CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

/-- The first marked face of the exact four-point component. -/
def defectSeedMark : OddFaceIndex := ⟨seed, odd_seed⟩

/-- A distinct second marked face of the same exact physical component. -/
def defectOuterMark : OddFaceIndex :=
  ⟨(3, 0), by
    change Odd ((3 : ℤ) + 0)
    norm_num⟩

/-- A two-mark cylinder genuinely contained in one non-singleton component. -/
def defectTwoMarks : Finset OddFaceIndex := {defectSeedMark, defectOuterMark}

private lemma defectSeedMark_ne_defectOuterMark : defectSeedMark ≠ defectOuterMark := by
  intro h
  have hcoord := congrArg (fun i : OddFaceIndex => i.1) h
  norm_num [defectSeedMark, defectOuterMark, seed] at hcoord

private def defectSeedInMarks : defectTwoMarks :=
  ⟨defectSeedMark, by simp [defectTwoMarks]⟩

private def defectOuterInMarks : defectTwoMarks :=
  ⟨defectOuterMark, by simp [defectTwoMarks]⟩

private lemma defect_outer_mem {ω : Environment} (hω : ω ∈ defectCylinder) :
    (3, 0) ∈ complementComponent (normalizedHeight ω) seed := by
  rw [complementComponent_eq_envelope_of_mem_defectCylinder hω]
  simp +decide

private lemma defect_outer_finite {ω : Environment} (hω : ω ∈ defectCylinder) :
    FiniteComponentAt (3, 0) ω := by
  change (complementComponent (normalizedHeight ω) (3, 0)).Finite
  rw [SaturatedActualPhase.complementComponent_eq_of_mem (defect_outer_mem hω)]
  exact finiteComponent_of_mem_defectCylinder hω

/-- Both literal odd-face marks have finite components on the non-singleton
finite-height sector. -/
theorem goodSeeds_defectTwoMarks {ω : Environment} (hω : ω ∈ defectCylinder) :
    GoodSeeds defectTwoMarks ω := by
  intro i hi
  have hi' : i = defectSeedMark ∨ i = defectOuterMark := by
    simpa only [defectTwoMarks, Finset.mem_insert, Finset.mem_singleton] using hi
  rcases hi' with rfl | rfl
  · exact finiteComponent_of_mem_defectCylinder hω
  · exact defect_outer_finite hω

private lemma componentSeeds_eq_of_mem {h : Lattice → ℤ} {seed v : Lattice}
    (hseed : OddFace seed) (hv : OddFace v)
    (hmem : v ∈ complementComponent h seed)
    (hCv : (complementComponent h v).Finite)
    (hCs : (complementComponent h seed).Finite) :
    SaturatedActualPhase.componentSeeds hv hCv =
      SaturatedActualPhase.componentSeeds hseed hCs := by
  apply Finset.ext
  intro j
  rw [SaturatedActualPhase.mem_componentSeeds,
    SaturatedActualPhase.mem_componentSeeds]
  rw [SaturatedActualPhase.complementComponent_eq_of_mem hmem]

private lemma defect_physicalComponent_outer {ω : Environment}
    (hω : ω ∈ defectCylinder) (hgood : GoodSeeds defectTwoMarks ω) :
    physicalComponent hgood defectOuterInMarks = physicalComponent hgood defectSeedInMarks := by
  exact componentSeeds_eq_of_mem odd_seed defectOuterMark.2 (defect_outer_mem hω)
    (hgood defectOuterMark defectOuterInMarks.2)
    (hgood defectSeedMark defectSeedInMarks.2)

/-- **Non-singleton multiplicity client.**  On the actual four-point defect
sector, conditioning two distinct marked seeds on their shared physical sign
adds the two inverse-multiplicity-normalized terms before squaring.  Every
radius activity mask and every face `x` is retained. -/
theorem expect_defectTwoMarks_conditionalNormalizedBand_sq
    {ω : Environment} (hω : ω ∈ defectCylinder) (t : ℝ) (x : Lattice) :
    (𝔼 ε : physicalComponents defectTwoMarks (goodSeeds_defectTwoMarks hω) → Bool,
      (conditionalNormalizedBand t defectTwoMarks (goodSeeds_defectTwoMarks hω) x ε) ^ 2) =
      (markedTerm t defectSeedMark x ω + markedTerm t defectOuterMark x ω) ^ 2 := by
  classical
  have hsame : ∀ i : defectTwoMarks,
      physicalComponent (goodSeeds_defectTwoMarks hω) i =
        physicalComponent (goodSeeds_defectTwoMarks hω) defectSeedInMarks := by
    intro i
    have hi0 : i.1 = defectSeedMark ∨ i.1 = defectOuterMark := by
      simpa only [defectTwoMarks, Finset.mem_insert, Finset.mem_singleton] using i.2
    have hi : i = defectSeedInMarks ∨ i = defectOuterInMarks := by
      rcases hi0 with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    rcases hi with rfl | rfl
    · rfl
    · exact defect_physicalComponent_outer hω (goodSeeds_defectTwoMarks hω)
  rw [expect_conditionalNormalizedBand_sq_of_sameComponent t defectTwoMarks
    (goodSeeds_defectTwoMarks hω) defectSeedInMarks hsame x]
  congr 1
  have hnot : defectSeedMark ∉ ({defectOuterMark} : Finset OddFaceIndex) := by
    simp [defectSeedMark_ne_defectOuterMark]
  calc
    (∑ i : defectTwoMarks, markedTerm t i.1 x ω) =
        ∑ i ∈ defectTwoMarks, markedTerm t i x ω :=
      Finset.sum_coe_sort defectTwoMarks (fun i => markedTerm t i x ω)
    _ = markedTerm t defectSeedMark x ω + markedTerm t defectOuterMark x ω := by
      change (∑ i ∈ ({defectSeedMark, defectOuterMark} : Finset OddFaceIndex),
        markedTerm t i x ω) = _
      rw [Finset.sum_insert hnot, Finset.sum_singleton]

end
end SquareIce.FiniteOrbitExample
