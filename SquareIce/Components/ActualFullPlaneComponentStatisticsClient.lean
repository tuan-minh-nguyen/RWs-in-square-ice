import SquareIce.Components.ActualFullPlaneComponentStatistics
import SquareIce.Components.ZeroEvenCircuit
import SquareIce.Components.NonSingletonActualComponentSigns
import SquareIce.Components.ComponentNormalizedSaturatedBand

/-!
# Explicit clients for actual full-plane component statistics

A zero-even singleton component gives a nonvacuous active quotient: its
same-scale physical count is one and its squared-potential energy is one.
Separately, the defect four-torus sample has marked multiplicity four. These
finite checks are not presented as validations of a global component law.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

private lemma zeroEven_rootedActive_self {seed : Lattice} (hseed : OddFace seed) :
    RootedActive (zeroEvenHeight seed false) seed seed (1 / 2 : ℝ) 1 := by
  have hC := complementComponent_zeroEven_finite hseed false
  rw [rootedActive_iff]
  refine ⟨hC, componentPotential_zeroEven_seed_ne_zero hseed false hC, ?_, ?_⟩ <;>
    rw [dualRadius_zeroEvenHeight hseed false hC] <;> norm_num

private lemma zeroEven_representative_eq_of_active {seed : Lattice}
    (hseed : OddFace seed) (U R L : ℝ)
    (c : RootedComponentClass (zeroEvenHeight seed false)
      (rootedSeedCandidates seed U))
    (hc : RootedClassActive (zeroEvenHeight seed false)
      (rootedSeedCandidates seed U) c seed R L) :
    rootedClassRepresentative c = seed := by
  have hrep : OddFace (rootedClassRepresentative c) :=
    (mem_rootedSeedCandidates.mp (Quotient.out c).2).2
  change RootedActive (zeroEvenHeight seed false)
    (rootedClassRepresentative c) seed R L at hc
  have hp := hc.1
  have hC := finite_of_componentPotentialOrZero_ne_zero hp
  rw [componentPotentialOrZero_of_finite hC] at hp
  exact (eq_of_componentPotential_zeroEven_ne_zero seed hrep false hC hp).symm

private lemma zeroEven_active_subsingleton {seed : Lattice}
    (hseed : OddFace seed) (U R L : ℝ) :
    Subsingleton {c : RootedComponentClass (zeroEvenHeight seed false)
      (rootedSeedCandidates seed U) //
      RootedClassActive (zeroEvenHeight seed false)
        (rootedSeedCandidates seed U) c seed R L} := by
  constructor
  intro c d
  apply Subtype.ext
  rw [← Quotient.out_eq c.1, ← Quotient.out_eq d.1]
  apply Quotient.sound
  change complementComponent (zeroEvenHeight seed false)
      (rootedClassRepresentative c.1) =
    complementComponent (zeroEvenHeight seed false)
      (rootedClassRepresentative d.1)
  rw [zeroEven_representative_eq_of_active hseed U R L c.1 c.2,
    zeroEven_representative_eq_of_active hseed U R L d.1 d.2]

private noncomputable def zeroEvenActiveClass {seed : Lattice}
    (hseed : OddFace seed) :
    {c : RootedComponentClass (zeroEvenHeight seed false)
      (rootedSeedCandidates seed 1) //
      RootedClassActive (zeroEvenHeight seed false)
        (rootedSeedCandidates seed 1) c seed (1 / 2 : ℝ) 1} := by
  let a : ↥(rootedSeedCandidates seed 1) := ⟨seed,
    mem_rootedSeedCandidates.mpr ⟨by simp [centeredFaceBox], hseed⟩⟩
  exact ⟨Quotient.mk _ a,
    (rootedClassActive_mk a seed (1 / 2 : ℝ) 1).mpr
      (zeroEven_rootedActive_self hseed)⟩

/-- The explicit singleton shell has exactly one physical component class. -/
theorem zeroEven_rootedShellCount_eq_one {seed : Lattice} (hseed : OddFace seed) :
    rootedShellCount (zeroEvenHeight seed false) (rootedSeedCandidates seed 1)
      seed (1 / 2 : ℝ) 1 = 1 := by
  classical
  letI := zeroEven_active_subsingleton hseed 1 (1 / 2 : ℝ) 1
  letI : Unique {c : RootedComponentClass (zeroEvenHeight seed false)
      (rootedSeedCandidates seed 1) //
      RootedClassActive (zeroEvenHeight seed false)
        (rootedSeedCandidates seed 1) c seed (1 / 2 : ℝ) 1} := {
    default := zeroEvenActiveClass hseed
    uniq := fun _ => Subsingleton.elim _ _ }
  exact Fintype.card_unique

/-- The literal source count at scale one half is one, not the number of odd
marks used by a saturated family. -/
theorem zeroEven_sourceSameScaleCount_eq_one {seed : Lattice} (hseed : OddFace seed) :
    sourceSameScaleCount (zeroEvenHeight seed false) seed (1 / 2 : ℝ) = 1 := by
  simpa only [sourceSameScaleCount, show 2 * (1 / 2 : ℝ) = 1 by norm_num] using
    zeroEven_rootedShellCount_eq_one hseed

/-- The same explicit shell has unit squared-potential energy. -/
theorem zeroEven_rootedShellEnergy_eq_one {seed : Lattice} (hseed : OddFace seed) :
    rootedShellEnergy (zeroEvenHeight seed false) (rootedSeedCandidates seed 1)
      seed (1 / 2 : ℝ) 1 = 1 := by
  classical
  letI := zeroEven_active_subsingleton hseed 1 (1 / 2 : ℝ) 1
  let c0 := zeroEvenActiveClass hseed
  have hc0 (c : RootedComponentClass (zeroEvenHeight seed false)
      (rootedSeedCandidates seed 1))
      (hc : RootedClassActive (zeroEvenHeight seed false)
        (rootedSeedCandidates seed 1) c seed (1 / 2 : ℝ) 1) : c = c0.1 :=
    congrArg Subtype.val (Subsingleton.elim ⟨c, hc⟩ c0)
  unfold rootedShellEnergy
  rw [Finset.sum_eq_single c0.1]
  · rw [if_pos c0.2]
    have hr := zeroEven_representative_eq_of_active hseed 1 (1 / 2 : ℝ) 1 c0.1 c0.2
    rw [hr]
    have hC := complementComponent_zeroEven_finite hseed false
    rw [componentPotentialOrZero_of_finite hC,
      componentPotential_zeroEvenHeight hseed false hC]
    norm_num [zeroEvenPotential]
  · intro c _hc hne
    rw [if_neg]
    intro hc
    exact hne (hc0 c hc)
  · intro h
    simp at h

/-- The accepted four-point defect sample is a non-singleton marked client.
Its marked multiplicity is four; this is deliberately not identified with a
physical count of four components. -/
theorem defect_sample_componentMultiplicity_eq_four :
    ComponentNormalized.componentMultiplicity
      (normalizedHeight (FiniteOrbitExample.sampleEnv (0 : Vertex 4)))
        FiniteOrbitExample.seed = 4 := by
  exact FiniteOrbitExample.ncard_component_of_mem_defectCylinder
    FiniteOrbitExample.sampleEnv_zero_mem_defectCylinder

end
end SquareIce.TorusLimit
