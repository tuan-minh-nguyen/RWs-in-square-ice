import SquareIce.Components.Heights.ActualFullPlaneComponentStatistics
import SquareIce.Components.Geometry.ExternalBoundaryNesting
import SquareIce.Components.Crossings.OrderedRectangleCrossings

/-!
# Duplicate-free same-scale counts and the rectangle-crossing interface

This module makes two separate deterministic steps on the actual full-plane
height. First, for seed-complete actual band data, the source count is the
number of *distinct complementary components* represented by the active marked
seeds. The image under `complementComponent` removes duplicate marks without
changing the source quotient convention. No all-environment finiteness
assumption is needed: activity itself carries a finite-component witness.

Second, an ordered family of actual signed-agreement paths of length exactly
`sourceSameScaleCount` gives the required estimate for the literal
`actualOrderedCrossingZ`, including deletion of at most two end crossings.
Summing over the four rectangles and identifying `E.Z` with this counter gives
an `ActualSameScaleCrossingInterface`. The ordered-path premise is the still
missing circuit-to-rectangle geometry; it is not proved here. In particular,
no full O1 realization, probability tail, radius theorem, or E4 nesting input
is manufactured.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open SquareIce Environment

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge OrderedRectangleCrossings

noncomputable section

/-- Actual-band activity is exactly rooted activity on the same component,
with the same face and the same radius interval. -/
theorem isActiveAt_iff_rootedActive
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (i : ι) (x : Lattice) (ω : Environment) :
    B.IsActiveAt i x ω ↔
      RootedActive (normalizedHeight ω) (B.seed i) x B.scale (2 * B.scale) := by
  unfold AEActualBandData.IsActiveAt
  exact rootedActive_iff.symm

/-- **Marked-active seeds to physical source components.** If every odd face
is marked, then the source quotient count is exactly the cardinality of the
set of complementary components represented by active marked seeds. In
particular, two active seeds in one component contribute only once, just as in
`sourceSameScaleCount`. -/
theorem sourceSameScaleCount_eq_card_component_image
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (hcomplete : B.SeedComplete) (x : Lattice) (ω : Environment) :
    sourceSameScaleCount (normalizedHeight ω) x B.scale =
      ((B.components x ω).image (fun i =>
        complementComponent (normalizedHeight ω) (B.seed i))).card := by
  classical
  let A := {c : RootedComponentClass (normalizedHeight ω)
      (rootedSeedCandidates x (2 * B.scale)) //
    RootedClassActive (normalizedHeight ω) (rootedSeedCandidates x (2 * B.scale))
      c x B.scale (2 * B.scale)}
  let physical := (B.components x ω).image (fun i =>
    complementComponent (normalizedHeight ω) (B.seed i))
  let toPhysical : A → ↥physical := fun c => ⟨
    complementComponent (normalizedHeight ω) (rootedClassRepresentative c.1), by
      apply Finset.mem_image.mpr
      have hodd : OddFace (rootedClassRepresentative c.1) :=
        (mem_rootedSeedCandidates.mp (Quotient.out c.1).2).2
      obtain ⟨i, hi⟩ := hcomplete _ hodd
      refine ⟨i, ?_, ?_⟩
      · apply B.mem_components.mpr
        apply (isActiveAt_iff_rootedActive B i x ω).mpr
        rw [hi]
        exact c.2
      · rw [hi]⟩
  have hinj : Function.Injective toPhysical := by
    intro c d hcd
    apply Subtype.ext
    rw [← Quotient.out_eq c.1, ← Quotient.out_eq d.1]
    apply Quotient.sound
    exact congrArg Subtype.val hcd
  have hsurj : Function.Surjective toPhysical := by
    intro z
    obtain ⟨i, hi, hzi⟩ := Finset.mem_image.mp z.2
    have hactive : RootedActive (normalizedHeight ω) (B.seed i) x
        B.scale (2 * B.scale) :=
      (isActiveAt_iff_rootedActive B i x ω).mp (B.mem_components.mp hi)
    obtain ⟨a, hcomp, hclass⟩ := exists_rooted_candidate_class_of_active
      (B.oddSeed i) hactive
    let c : A := ⟨Quotient.mk _ a, hclass⟩
    refine ⟨c, ?_⟩
    apply Subtype.ext
    exact hcomp.trans hzi
  let e : A ≃ ↥physical := Equiv.ofBijective toPhysical ⟨hinj, hsurj⟩
  change Fintype.card A = physical.card
  simpa only [Fintype.card_coe] using Fintype.card_congr e

/-- Deleting at most two end paths turns an arbitrary initial-sign ordered
family into the published positive-initial-sign rectangle count. -/
theorem sourceSameScaleCount_le_two_add_actualOrderedCrossingZ_of_hasOrderedCrossings
    (ω : Environment) (x : Lattice) (t : ℝ) {d : Fin 4} {sign : ℤ}
    (hsign : sign = 1 ∨ sign = -1)
    (hpaths : HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d sign
      (sourceSameScaleCount (normalizedHeight ω) x t)) :
    sourceSameScaleCount (normalizedHeight ω) x t ≤
      2 + actualOrderedCrossingZ ω x t d := by
  change sourceSameScaleCount (normalizedHeight ω) x t ≤
    2 + orderedCrossingCount (normalizedHeight ω) x (crossingN t) d
  exact le_two_add_orderedCrossingCount hsign hpaths

/-- One of the four rectangles controls the source count as soon as it carries
an ordered path family indexed by that count. This isolates the exact missing
geometric input; it does not assert that such a family has been constructed. -/
theorem sourceSameScaleCount_le_two_add_sum_actualOrderedCrossingZ
    (ω : Environment) (x : Lattice) (t : ℝ)
    (hpaths : ∃ (d : Fin 4) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
      HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d sign
        (sourceSameScaleCount (normalizedHeight ω) x t)) :
    sourceSameScaleCount (normalizedHeight ω) x t ≤
      2 + ∑ d, actualOrderedCrossingZ ω x t d := by
  obtain ⟨d, sign, hsign, hpaths⟩ := hpaths
  have hd := sourceSameScaleCount_le_two_add_actualOrderedCrossingZ_of_hasOrderedCrossings
    ω x t hsign hpaths
  have hsum : actualOrderedCrossingZ ω x t d ≤
      ∑ d', actualOrderedCrossingZ ω x t d' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
  exact hd.trans (Nat.add_le_add_left hsum 2)

/-- **Conditional literal interface assembly.** The first premise identifies
`E.Z` with the actual ordered rectangle counter, not with zero or with an
unrelated arm/radius count. The second is the outstanding deterministic
circuit-to-path extraction at every real environment, face and scale `t≥32`.
Neither premise is the numerical interface conclusion. -/
theorem actualSameScaleCrossingInterface_of_ordered_paths
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hZ : ∀ (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4),
      E.Z ω x t d = actualOrderedCrossingZ ω x t d)
    (hpaths : ∀ (ω : Environment) (x : Lattice) (t : ℝ), 32 ≤ t →
      ∃ (d : Fin 4) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
        HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d sign
          (sourceSameScaleCount (normalizedHeight ω) x t)) :
    ActualSameScaleCrossingInterface D E := by
  intro ω x t ht
  calc
    sourceSameScaleCount (normalizedHeight ω) x t ≤
        2 + ∑ d, actualOrderedCrossingZ ω x t d :=
      sourceSameScaleCount_le_two_add_sum_actualOrderedCrossingZ
        ω x t (hpaths ω x t ht)
    _ = 2 + ∑ d, E.Z ω x t d := by
      apply congrArg (2 + ·)
      apply Finset.sum_congr rfl
      intro d _hd
      exact (hZ ω x t d).symm

end
end SquareIce.TorusLimit
