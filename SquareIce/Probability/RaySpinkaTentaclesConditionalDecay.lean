import SquareIce.Probability.RaySpinkaSignedCrossingSign
import SquareIce.Probability.RaySpinkaFiniteExploration
import SquareIce.TorusLimit.OrderedBalancedSliceEstimate

set_option warningAsError true

/-!
# Conditional exponential decay for Ray--Spinka tentacles

This module works on the genuine finite planar uniform signed-height law,
transported to the common ambient type of planar heights.  Its declared
crossings use the exact internal boundaries of two boxes and literal diagonal
(the paper's `×`) paths at height exactly two, with every path vertex in the
source domain.  The dyadic wrapper uses the paper's `+10`/`−10` radii.
The generic annulus-restricted crossing is included in its enclosing version.
The separate conversion from the source's `Λ^e` convention is not asserted.

The probability theorem has one quantitative premise: after every initial
string of declared tentacle crossings, the next crossing fails with conditional
probability at least `ε`.  It then proves the source-shaped bound `exp (-ε * n)`
for the intersection of the first `n` declared events.  An arbitrary event
contained in that intersection has the same bound; this is the precise way in
which a close-pair geometric inclusion can be used later.  Neither the uniform
blocking bound nor that close-pair inclusion is proved here, and no
`exp (-d*r)` close-pair premise occurs.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka

namespace SquareIce.RaySpinka.TentaclesConditionalDecay

open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.TorusLimit.OrderedBalancedSliceEstimate

noncomputable section

/-- The common ambient height type is discrete.  This permits direct
comparison of laws associated with different boundary data on the same
finite vertex domain. -/
noncomputable instance tentaclePlanarHeightMeasurableSpace (D : Set Lattice) :
    MeasurableSpace (PlanarHeight D) := ⊤

instance tentaclePlanarHeightMeasurableSingletonClass (D : Set Lattice) :
    MeasurableSingletonClass (PlanarHeight D) := ⟨fun _ => trivial⟩

/-- The actual finite uniform signed law for `C`, viewed on the common
ambient planar-height type. -/
noncomputable def ambientPlanarHeightLaw {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] : Measure (PlanarHeight D) :=
  Measure.map (fun h : SignedHom C => h.1) (planarSignedUniformMeasure C)

instance ambientPlanarHeightLaw_isProbability {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] :
    IsProbabilityMeasure (ambientPlanarHeightLaw C) :=
  Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable

/-- Exact probability dictionary between the ambient and original finite
source laws. -/
theorem ambientPlanarHeightLaw_real {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (E : Set (PlanarHeight D)) :
    (ambientPlanarHeightLaw C).real E =
      (planarSignedUniformMeasure C).real ((fun h : SignedHom C => h.1) ⁻¹' E) := by
  rw [Measure.real_def, Measure.real_def, ambientPlanarHeightLaw,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]

/-- Diagonal adjacency on the source-domain subtype. -/
def TentacleDiagonalAdjacent {D : Set Lattice} (u v : D) : Prop :=
  SquareIce.DiagonalAdjacent u.1 v.1

/-- The existing graph-theoretic internal boundary, viewed on the ambient
square lattice rather than on the box subtype. -/
def TentacleInternalBoundary (v : Lattice) (r : ℕ) : Set Lattice :=
  {z | ∃ w : vertexBox v r,
    w ∈ internalBoundary (vertexBox v r) ∧ w.1 = z}

/-- The source annulus with its inner internal boundary adjoined.  Omitting
an even-sublattice restriction only enlarges the set and is safe for the
upper-bound implications below. -/
def TentacleAnnulus (v : Lattice) (inner outer : ℕ) : Set Lattice :=
  {z | (z ∈ vertexBox v outer ∧ z ∉ vertexBox v inner) ∨
    z ∈ TentacleInternalBoundary v inner}

/-- Height-two diagonal crossing between exact internal box boundaries, with
no annulus restriction.  Every restricted crossing below belongs here. -/
def tentacleEnclosingCrossingEvent (D : Set Lattice) (v : Lattice)
    (inner outer : ℕ) : Set (PlanarHeight D) :=
  {h | Crossing Set.univ
    {z : D | z.1 ∈ TentacleInternalBoundary v inner}
    {z : D | z.1 ∈ TentacleInternalBoundary v outer}
    TentacleDiagonalAdjacent (fun z => h.1 z = 2)}

/-- The corresponding crossing whose whole path is restricted to the source
annulus and the source domain. -/
def tentacleAnnulusCrossingEvent (D : Set Lattice) (v : Lattice)
    (inner outer : ℕ) : Set (PlanarHeight D) :=
  {h | Crossing {z : D | z.1 ∈ TentacleAnnulus v inner outer}
    {z : D | z.1 ∈ TentacleInternalBoundary v inner}
    {z : D | z.1 ∈ TentacleInternalBoundary v outer}
    TentacleDiagonalAdjacent (fun z => h.1 z = 2)}

/-- Restricting an annulus crossing is stronger than retaining only its
endpoints, height and steps. -/
theorem tentacleAnnulusCrossing_subset_enclosing {D : Set Lattice}
    (v : Lattice) (inner outer : ℕ) :
    tentacleAnnulusCrossingEvent D v inner outer ⊆
      tentacleEnclosingCrossingEvent D v inner outer := by
  rintro h ⟨γ, hne, hhead, hlast, hmem, hchain⟩
  exact ⟨γ, hne, hhead, hlast,
    fun z hz => ⟨Set.mem_univ _, (hmem z hz).2⟩, hchain⟩

private lemma signedAbsoluteProbability_eq_uniform_real {D : Set Lattice}
    [Fintype D] (C : PlanarBoundaryData D) [Admissible C]
    (A : Set (AbsoluteHom C)) :
    AbsoluteCrossingSelection.signedAbsoluteProbability C A =
      (planarSignedUniformMeasure C).real
        ((RaySpinkaPlanarFKG.absoluteOfSignedHom C) ⁻¹' A) := by
  classical
  unfold AbsoluteCrossingSelection.signedAbsoluteProbability
  rw [planarSignedUniformMeasure_real]

private lemma signedAbsoluteProbability_compl {D : Set Lattice}
    [Fintype D] (C : PlanarBoundaryData D) [Admissible C]
    (A : Set (AbsoluteHom C)) :
    AbsoluteCrossingSelection.signedAbsoluteProbability C Aᶜ =
      1 - AbsoluteCrossingSelection.signedAbsoluteProbability C A := by
  rw [signedAbsoluteProbability_eq_uniform_real,
    signedAbsoluteProbability_eq_uniform_real, Set.preimage_compl,
    measureReal_compl MeasurableSet.of_discrete, probReal_univ]

/-- **Tentacles FKG orientation on the actual finite signed law.**  Ordered
adapted boundary data have the reverse comparison for noncrossing
complements.  This is the complement form of the existing genuine absolute-
height CBC theorem, not an additional domination premise. -/
theorem signedAbsolute_noncrossing_probability_antimono
    {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : RaySpinkaPlanarFKG.BoundaryOrder C C')
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) :
    AbsoluteCrossingSelection.signedAbsoluteProbability C'
        (AbsoluteCrossingSelection.profileCrossingEvent C' S A B r m)ᶜ ≤
      AbsoluteCrossingSelection.signedAbsoluteProbability C
        (AbsoluteCrossingSelection.profileCrossingEvent C S A B r m)ᶜ := by
  have hmono := AbsoluteCrossingSelection.signedAbsolute_crossing_probability_mono
    C C' hCC' S A B r m
  rw [signedAbsoluteProbability_compl, signedAbsoluteProbability_compl]
  linarith

/-- The enclosing height-two crossing used at dyadic scale `i ≥ 1`.  Its
inner radius is `2^(i-1)k+10` and its outer radius is `2^i k-10`, matching
the paper's padded thinning; the ambient annulus need not contain only even
vertices because that omission can only enlarge the event. -/
def tentacleCrossingEvent (D : Set Lattice) (v : Lattice) (k i : ℕ) :
    Set (PlanarHeight D) :=
  tentacleEnclosingCrossingEvent D v
    (2 ^ (i - 1) * k + 10) (2 ^ i * k - 10)

/-- Failure of the `i+1`-st tentacle crossing, the blocking event used in
the conditional slice estimate. -/
def tentacleBlockingEvent (D : Set Lattice) (v : Lattice) (k i : ℕ) :
    Set (PlanarHeight D) :=
  (tentacleCrossingEvent D v k (i + 1))ᶜ

private lemma tentacleBlocking_measurable {D : Set Lattice} (v : Lattice)
    (k i : ℕ) : MeasurableSet (tentacleBlockingEvent D v k i) :=
  MeasurableSet.of_discrete

private lemma sliceUnion_tentacleBlocking_compl {D : Set Lattice}
    (v : Lattice) (k n : ℕ) :
    (sliceUnion (tentacleBlockingEvent D v k) n)ᶜ =
      AbsoluteCrossingSelection.finiteInter (Finset.range n)
        (fun i => tentacleCrossingEvent D v k (i + 1)) := by
  ext h
  simp [sliceUnion, tentacleBlockingEvent,
    AbsoluteCrossingSelection.finiteInter]

/-- Conditional scale products give the exponential tentacles estimate.
The quantified blocking premise concerns one next scale at a time, not the
final `n`-scale probability. -/
theorem tentacleCrossing_le_exp_of_conditional_blocking
    {D : Set Lattice} [Fintype D] (C : PlanarBoundaryData D) [Admissible C]
    (v : Lattice) (k n : ℕ) {ε : ℝ} (hε : ε ≤ 1)
    (hblock : ∀ j < n,
      ε ≤ ((ambientPlanarHeightLaw C)[|
        (sliceUnion (tentacleBlockingEvent D v k) j)ᶜ]).real
          (tentacleBlockingEvent D v k j)) :
    (ambientPlanarHeightLaw C).real
        (AbsoluteCrossingSelection.finiteInter (Finset.range n)
          (fun i => tentacleCrossingEvent D v k (i + 1))) ≤
      Real.exp (-ε * (n : ℝ)) := by
  have hpow := measureReal_compl_sliceUnion_le
    (ambientPlanarHeightLaw C) (tentacleBlockingEvent D v k)
    (tentacleBlocking_measurable v k) hε n hblock
  rw [sliceUnion_tentacleBlocking_compl v k n] at hpow
  calc
    _ ≤ (1 - ε) ^ n := hpow
    _ ≤ (Real.exp (-ε)) ^ n :=
      pow_le_pow_left₀ (sub_nonneg.mpr hε) (Real.one_sub_le_exp_neg ε) n
    _ = Real.exp (-ε * (n : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- Uniform conditional blocking at every finite prefix provides one
universal positive rate for all dyadic depths.  The source-scale restriction
`100 ≤ k` is retained explicitly, although the general probability algebra
also applies at smaller scales. -/
theorem exists_tentacle_decay_of_uniform_conditional_blocking
    {D : Set Lattice} [Fintype D] (C : PlanarBoundaryData D) [Admissible C]
    (v : Lattice) {k : ℕ} (_hk : 100 ≤ k) {ε : ℝ}
    (hεpos : 0 < ε) (hε : ε ≤ 1)
    (hblock : ∀ j : ℕ,
      ε ≤ ((ambientPlanarHeightLaw C)[|
        (sliceUnion (tentacleBlockingEvent D v k) j)ᶜ]).real
          (tentacleBlockingEvent D v k j)) :
    ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ,
      (ambientPlanarHeightLaw C).real
          (AbsoluteCrossingSelection.finiteInter (Finset.range n)
            (fun i => tentacleCrossingEvent D v k (i + 1))) ≤
        Real.exp (-d * (n : ℝ)) := by
  refine ⟨ε, hεpos, fun n => ?_⟩
  exact tentacleCrossing_le_exp_of_conditional_blocking C v k n hε
    (fun j _ => hblock j)

/-- Close-pair consequence, with the geometric inclusion left as the exact
remaining obligation.  `B` is not required to be a close-pair event by
definition; a client must prove its intended close-pair event is contained
in the literal tentacle intersection. -/
theorem closePair_le_exp_of_tentacle_inclusion
    {D : Set Lattice} [Fintype D] (C : PlanarBoundaryData D) [Admissible C]
    (v : Lattice) (k r : ℕ) {ε : ℝ} (hε : ε ≤ 1)
    (B : Set (PlanarHeight D))
    (hB : B ⊆ AbsoluteCrossingSelection.finiteInter (Finset.range r)
      (fun i => tentacleCrossingEvent D v k (i + 1)))
    (hblock : ∀ j < r,
      ε ≤ ((ambientPlanarHeightLaw C)[|
        (sliceUnion (tentacleBlockingEvent D v k) j)ᶜ]).real
          (tentacleBlockingEvent D v k j)) :
    (ambientPlanarHeightLaw C).real B ≤ Real.exp (-ε * (r : ℝ)) := by
  exact (measureReal_mono hB (measure_ne_top _ _)).trans
    (tentacleCrossing_le_exp_of_conditional_blocking C v k r hε hblock)

end
end SquareIce.RaySpinka.TentaclesConditionalDecay
