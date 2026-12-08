import SquareIce.Components.ConditionalOrderedNextPairRefinement
import SquareIce.TorusLimit.CanonicalBelowPathStability
import SquareIce.TorusLimit.DefectBlocker

set_option autoImplicit false
set_option warningAsError true

/-!
# An exact blocker estimate on a literal canonical path cell

The period-64 exposed two-defect fibre has a particularly rigid width-one
geometry. Its retained upper path is the canonical oriented-minimum
self-avoiding representative, independently of all unrevealed heights. The
older `topPathPresent` fibre is therefore exactly a cell of
`canonicalPrefixPathEvent` for the singleton highest-start list `[1]`.

The legal exposed-start flip preserves this literal cell and reverses its
actual adaptive blocker. We prove the resulting exact one-half mass identity
on every flip-invariant subevent, and deduce the next-even ordered-pair ratio
with the same positive denominator. This is a bounded one-cell statement, not
an all-path or successive-pair recursion.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus
open scoped Classical

namespace SquareIce.TorusLimit.DKKLMCanonicalPathBlocker

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit
open SquareIce.TorusLimit.ExposedDomainStabilityObstruction
open SquareIce.TorusLimit.ExposedStartFibreObstruction
open SquareIce.TorusLimit.AdaptiveStartSideBlocking
open SquareIce.TorusLimit.OrderedPairDecrement
open SquareIce.TorusLimit.DKKLMPolarExplored
open SquareIce.TorusLimit.ExposedDefectUniformBlocker
open SquareIce.CrossingFirstMoment.OrderedNextPair.CanonicalRefinement

noncomputable section

local instance twoDefectNonemptyClient : Nonempty (ZeroWindingEnvironment 64) :=
  ⟨twoDefectState⟩

/-- A fibre-restricted involution reversing `B` on `C` and preserving both
`C` and `E` puts exactly half of the `C ∩ E` mass in `B`. Unlike the
full-fibre half theorem, this retains a nontrivial invariant subevent and its
actual mass. -/
theorem measureReal_uniformRelationFiberLaw_inter_eq_half_mul_of_involutive
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {r : α → α → Prop} (hrefl : ∀ x, r x x) (T : α → α)
    (hT : Function.Involutive T) (x : α)
    (hrel : ∀ {y}, r x y → r x (T y)) (C B E : Set α)
    (hC : ∀ {y}, r x y → (T y ∈ C ↔ y ∈ C))
    (hE : ∀ {y}, r x y → (T y ∈ E ↔ y ∈ E))
    (hB : ∀ {y}, r x y → y ∈ C → (T y ∈ B ↔ y ∉ B)) :
    (uniformRelationFiberLaw r hrefl x).toMeasure.real (B ∩ (C ∩ E)) =
      (1 : ℝ) / 2 * (uniformRelationFiberLaw r hrefl x).toMeasure.real (C ∩ E) := by
  let f : α → ℝ := fun y =>
    @ite ℝ (y ∈ B ∩ (C ∩ E)) (Classical.propDecidable _) 1 0
  let g : α → ℝ := fun y =>
    @ite ℝ (y ∈ C ∩ E) (Classical.propDecidable _) 1 0
  have hcomp := relationFiberExpectation_comp_involutive hrefl T hT x hrel f
  have hcongr :
      relationFiberExpectation r hrefl (fun y => f (T y)) x =
        relationFiberExpectation r hrefl (fun y => g y - f y) x := by
    apply relationFiberExpectation_congr_of_related hrefl x
    intro y hy
    have hTC := hC hy
    have hTE := hE hy
    by_cases hyC : y ∈ C
    · have hTB := hB hy hyC
      by_cases hyE : y ∈ E
      · have hTC' : T y ∈ C := hTC.mpr hyC
        have hTE' : T y ∈ E := hTE.mpr hyE
        by_cases hyB : y ∈ B
        · have hTB' : T y ∉ B := fun h => hTB.mp h hyB
          simp [f, g, hyB, hyC, hyE, hTB', hTC', hTE']
        · have hTB' : T y ∈ B := hTB.mpr hyB
          simp [f, g, hyB, hyC, hyE, hTB', hTC', hTE']
      · have hTE' : T y ∉ E := fun h => hyE (hTE.mp h)
        simp [f, g, hyC, hyE, hTE']
    · have hTC' : T y ∉ C := fun h => hyC (hTC.mp h)
      simp [f, g, hyC, hTC']
  have heq : relationFiberExpectation r hrefl f x =
      relationFiberExpectation r hrefl (fun y => g y - f y) x :=
    hcomp.symm.trans hcongr
  have halgebra : relationFiberExpectation r hrefl (fun y => g y - f y) x =
      relationFiberExpectation r hrefl g x - relationFiberExpectation r hrefl f x := by
    unfold relationFiberExpectation
    rw [integral_sub MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite]
  rw [halgebra] at heq
  let A : ℝ := relationFiberExpectation r hrefl f x
  let G : ℝ := relationFiberExpectation r hrefl g x
  have heqAG : A = G - A := heq
  have hmb : (uniformRelationFiberLaw r hrefl x).toMeasure.real (B ∩ (C ∩ E)) = A := by
    unfold A
    simpa only [f] using measureReal_uniformRelationFiberLaw_eq_relationFiberExpectation
      r hrefl x (B ∩ (C ∩ E))
  have hmg : (uniformRelationFiberLaw r hrefl x).toMeasure.real (C ∩ E) = G := by
    unfold G
    simpa only [g] using measureReal_uniformRelationFiberLaw_eq_relationFiberExpectation
      r hrefl x (C ∩ E)
  rw [hmb, hmg]
  linarith

/-- The prescribed geometric family at the nonempty bounded start list `[1]`.
It is the actual upper crossing, not an arbitrary unselected representative. -/
def widthOneTopPathFamily : Fin ([1] : List ℕ).length → List Lattice :=
  fun _ => flatOddTopPath

/-- The literal canonical highest-start/path cell pulled back to the actual
period-64 both-zero-winding carrier. -/
def widthOneCanonicalPathCell : Set (ZeroWindingEnvironment 64) :=
  (fun ω : ZeroWindingEnvironment 64 => periodicLift ω.1) ⁻¹'
    canonicalPrefixPathEvent 0 1 0 1 [1] widthOneTopPathFamily

/-- At width one, presence of the upper path already forces it to be the
canonical self-avoiding path. Hence the new literal path cell is exactly the
old retained path fibre; no height equality away from the path is needed. -/
theorem widthOneCanonicalPathCell_eq_topPath :
    widthOneCanonicalPathCell = {ω | topPathPresent ω} := by
  ext η
  constructor
  · intro hc
    change IsCanonicalPrefixPathFamily (normalizedHeight (periodicLift η.1))
      0 1 0 1 [1] widthOneTopPathFamily at hc
    have hd := highestStartPrefixPathData_of_isCanonical hc
    have hp := hd.2 (⟨0, by simp⟩ : Fin ([1] : List ℕ).length)
    change HasPathCrossingAtStartIndex (normalizedHeight (periodicLift η.1))
      0 1 0 1 1 flatOddTopPath
    simpa [widthOneTopPathFamily] using hp
  · intro hp
    change topPathPresent η at hp
    have hpref := highestStartPrefix_singleton_of_topPathPresent hp
    have hself : SelfAvoidingPathCrossingAtStartIndex
        (normalizedHeight (periodicLift η.1)) 0 1 0 1 1 flatOddTopPath :=
      ⟨hp, by decide⟩
    change IsCanonicalPrefixPathFamily (normalizedHeight (periodicLift η.1))
      0 1 0 1 [1] widthOneTopPathFamily
    refine ⟨hpref, ?_⟩
    funext i
    fin_cases i
    simpa [widthOneTopPathFamily, canonicalPrefixPaths] using
      flatOddTopPath_eq_canonical_of_selfAvoiding hself

/-- The flat height is a witness that the displayed unboxed family is its
canonical `[1]`-prefix family. -/
theorem flatOdd_isCanonical_widthOneTopPathFamily :
    IsCanonicalPrefixPathFamily flatOddHeight 0 1 0 1 [1] widthOneTopPathFamily := by
  refine ⟨flatOdd_highestStartPrefix_singleton, ?_⟩
  funext i
  fin_cases i
  simpa [widthOneTopPathFamily, canonicalPrefixPaths] using
    flatOddTopPath_eq_canonical_of_selfAvoiding flatOddTopPath_selfAvoiding

/-- The same canonical path, packaged in the finite rectangle catalogue used
by the disjoint boxed-cell and all-start-list decompositions. -/
def widthOneTopBoxedPathFamily : BoxedPrefixPathFamily 0 1 [1] :=
  Classical.choose (exists_boxedCanonicalPrefixPathFamily
    (h := flatOddHeight) (x := 0) (n := 1) (d := 0) (sign := 1)
    flatOdd_highestStartPrefix_singleton)

/-- Unboxing the finite catalogue representative recovers the displayed upper
path, by uniqueness of canonical path data. -/
theorem unbox_widthOneTopBoxedPathFamily :
    unboxPrefixPaths widthOneTopBoxedPathFamily = widthOneTopPathFamily := by
  apply isCanonicalPrefixPathFamily_unique
  · exact Classical.choose_spec (exists_boxedCanonicalPrefixPathFamily
      (h := flatOddHeight) (x := 0) (n := 1) (d := 0) (sign := 1)
      flatOdd_highestStartPrefix_singleton)
  · exact flatOdd_isCanonical_widthOneTopPathFamily

/-- The finite boxed path cell on the both-zero-winding carrier. -/
def widthOneBoxedCanonicalPathCell : Set (ZeroWindingEnvironment 64) :=
  (fun ω : ZeroWindingEnvironment 64 => periodicLift ω.1) ⁻¹'
    boxedCanonicalPrefixPathEvent 0 1 0 1 [1] widthOneTopBoxedPathFamily

/-- The boxed and unboxed presentations are literally the same cell. -/
theorem widthOneBoxedCanonicalPathCell_eq :
    widthOneBoxedCanonicalPathCell = widthOneCanonicalPathCell := by
  ext η
  change IsCanonicalPrefixPathFamily (normalizedHeight (periodicLift η.1))
      0 1 0 1 [1] (unboxPrefixPaths widthOneTopBoxedPathFamily) ↔
    IsCanonicalPrefixPathFamily (normalizedHeight (periodicLift η.1))
      0 1 0 1 [1] widthOneTopPathFamily
  rw [unbox_widthOneTopBoxedPathFamily]

/-- The legal exposed-start flip preserves the literal canonical cell on the
retained two-defect exterior fibre. -/
theorem exposedStartEnvironmentFlip_mem_widthOneCanonicalPathCell_iff
    {η : ZeroWindingEnvironment 64}
    (hrel : SameZeroWindingExterior defectDomain twoDefectState η) :
    exposedStartEnvironmentFlip η ∈ widthOneCanonicalPathCell ↔
      η ∈ widthOneCanonicalPathCell := by
  rw [widthOneCanonicalPathCell_eq_topPath]
  exact topPathPresent_exposedStartEnvironmentFlip_iff_of_legal
    (legalCenter_exposedStart_of_sameTwoDefectExterior hrel)

/-- Exact blocker mass on the literal canonical path cell, restricted by any
flip-invariant subevent. The coefficient multiplies that subevent's own mass,
so a non-full restriction is not silently normalized to one. -/
theorem measureReal_blocker_inter_widthOneCanonicalPathCell_inter
    (E : Set (ZeroWindingEnvironment 64))
    (hE : ∀ {η}, SameZeroWindingExterior defectDomain twoDefectState η →
      (exposedStartEnvironmentFlip η ∈ E ↔ η ∈ E)) :
    (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩
          (widthOneCanonicalPathCell ∩ E)) =
      (1 : ℝ) / 2 *
        (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
          (widthOneCanonicalPathCell ∩ E) := by
  apply measureReal_uniformRelationFiberLaw_inter_eq_half_mul_of_involutive
    (sameZeroWindingExterior_refl defectDomain) exposedStartEnvironmentFlip
    exposedStartEnvironmentFlip_involutive twoDefectState
  · intro η hrel
    exact sameTwoDefectExterior_exposedStartEnvironmentFlip hrel
  · intro η hrel
    exact exposedStartEnvironmentFlip_mem_widthOneCanonicalPathCell_iff hrel
  · intro η hrel
    exact hE hrel
  · intro η hrel _
    exact exposedStartEnvironmentFlip_blocker_iff_not hrel

/-- Positive-denominator conditional blocker ratio on each invariant
restriction of the actual canonical path cell. -/
theorem blocker_inter_widthOneCanonicalPathCell_inter_div_eq_half
    (E : Set (ZeroWindingEnvironment 64))
    (hE : ∀ {η}, SameZeroWindingExterior defectDomain twoDefectState η →
      (exposedStartEnvironmentFlip η ∈ E ↔ η ∈ E))
    (hden : 0 <
      (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (widthOneCanonicalPathCell ∩ E)) :
    (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩
          (widthOneCanonicalPathCell ∩ E)) /
      (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (widthOneCanonicalPathCell ∩ E) = (1 : ℝ) / 2 := by
  rw [measureReal_blocker_inter_widthOneCanonicalPathCell_inter E hE]
  calc
    (1 : ℝ) / 2 *
        (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
          (widthOneCanonicalPathCell ∩ E) /
        (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
          (widthOneCanonicalPathCell ∩ E) =
      (1 : ℝ) / 2 *
        ((zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
          (widthOneCanonicalPathCell ∩ E) /
        (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
          (widthOneCanonicalPathCell ∩ E)) := by ring
    _ = (1 : ℝ) / 2 := by rw [div_self hden.ne', mul_one]

/-- Every charged member of the two-defect fibre lies in the literal canonical
path cell, so that cell has full conditional mass. -/
theorem measureReal_widthOneCanonicalPathCell_twoDefect_eq_one :
    (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
      widthOneCanonicalPathCell = 1 := by
  have hm : (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure
      widthOneCanonicalPathCell = 1 := by
    apply (PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete).2
    intro η hη
    have hrel := sameZeroWindingExterior_of_mem_support_conditionalLaw
      64 defectDomain twoDefectState η hη
    rw [widthOneCanonicalPathCell_eq_topPath]
    exact topPathPresent_of_sameExterior hrel topPathPresent_twoDefectState
  simp [Measure.real, hm]

/-- The second ordered crossing has conditional ratio at most one half on the
literal canonical cell and every positive-mass flip-invariant restriction.
The denominator is exactly that restricted cell, not `Set.univ`. -/
theorem next_inter_widthOneCanonicalPathCell_inter_div_le_half
    (E : Set (ZeroWindingEnvironment 64))
    (hE : ∀ {η}, SameZeroWindingExterior defectDomain twoDefectState η →
      (exposedStartEnvironmentFlip η ∈ E ↔ η ∈ E))
    (hden : 0 <
      (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (widthOneCanonicalPathCell ∩ E)) :
    (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2 ∩
          (widthOneCanonicalPathCell ∩ E)) /
      (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (widthOneCanonicalPathCell ∩ E) ≤ (1 : ℝ) / 2 := by
  let μ := (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure
  let O := torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1
  let N := torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2
  let B := zeroWindingAdaptiveStartSideBlock 64 0 8 0 0
  let D := widthOneCanonicalPathCell ∩ E
  change μ.real (N ∩ D) / μ.real D ≤ (1 : ℝ) / 2
  change 0 < μ.real D at hden
  have hCO : widthOneCanonicalPathCell ⊆ O := by
    intro η hη
    have hp' : η ∈ {ω : ZeroWindingEnvironment 64 | topPathPresent ω} := by
      rw [← widthOneCanonicalPathCell_eq_topPath]
      exact hη
    have hp : topPathPresent η := hp'
    have hpref := highestStartPrefix_singleton_of_topPathPresent hp
    change HasOrderedCrossingsOn (TorusSignedAgreementPath η) 0 (crossingN 8) 0 1 1
    rw [torusHasOrderedCrossings_iff η 0 0 1 1 (by norm_num [crossingN])]
    simpa [crossingN] using hasOrderedCrossings_of_highestStartPrefixFrom hpref
  have hNO : N ⊆ O := by
    intro η hη
    change HasOrderedCrossingsOn (TorusSignedAgreementPath η) 0 (crossingN 8) 0 1 2 at hη
    change HasOrderedCrossingsOn (TorusSignedAgreementPath η) 0 (crossingN 8) 0 1 1
    rw [torusHasOrderedCrossings_iff η 0 0 1 1 (by norm_num [crossingN])]
    apply HasOrderedCrossings.prefix (show 1 ≤ 2 by omega)
    exact (torusHasOrderedCrossings_iff η 0 0 1 2 (by norm_num [crossingN])).mp hη
  have haccounting := measureReal_odd_inter_eq_next_add_residual μ O N D hNO
    MeasurableSet.of_discrete MeasurableSet.of_discrete MeasurableSet.of_discrete
  have hsub : B ∩ D ⊆ O ∩ D :=
    zeroWindingAdaptiveStartSideBlock_inter_subset_odd_inter
      0 8 0 0 D (by norm_num [crossingN])
  have hdis : Disjoint (B ∩ D) N := by
    simpa [B, N] using
      (disjoint_zeroWindingAdaptiveStartSideBlock_inter_next
        0 8 0 0 D (by norm_num [crossingN]))
  have hbres : B ∩ D ⊆ (O ∩ D) \ N := by
    intro η hη
    exact ⟨hsub hη, fun hηN => Set.disjoint_left.mp hdis hη hηN⟩
  have hb := measureReal_mono hbres (measure_ne_top μ ((O ∩ D) \ N))
  have hB : μ.real (B ∩ D) = (1 : ℝ) / 2 * μ.real D := by
    simpa only [μ, B, D] using
      measureReal_blocker_inter_widthOneCanonicalPathCell_inter E hE
  have hOD : O ∩ D = D := by
    ext η
    constructor
    · intro hη
      exact hη.2
    · intro hη
      exact ⟨hCO hη.1, hη⟩
  rw [hOD] at haccounting hb
  change μ.real D = μ.real (N ∩ D) + μ.real (D \ N) at haccounting
  change μ.real (B ∩ D) ≤ μ.real (D \ N) at hb
  apply (div_le_iff₀ hden).2
  linarith

/-- Unrestricted form of the canonical-cell blocker ratio. -/
theorem blocker_inter_widthOneCanonicalPathCell_div_eq_half :
    (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩ widthOneCanonicalPathCell) /
      (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        widthOneCanonicalPathCell = (1 : ℝ) / 2 := by
  have hE : ∀ {η : ZeroWindingEnvironment 64},
      SameZeroWindingExterior defectDomain twoDefectState η →
        (exposedStartEnvironmentFlip η ∈ (Set.univ : Set (ZeroWindingEnvironment 64)) ↔
          η ∈ Set.univ) := by
    intro η _hrel
    simp
  have hden : 0 <
      (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (widthOneCanonicalPathCell ∩ Set.univ) := by
    rw [Set.inter_univ, measureReal_widthOneCanonicalPathCell_twoDefect_eq_one]
    norm_num
  simpa using blocker_inter_widthOneCanonicalPathCell_inter_div_eq_half
    Set.univ hE hden

end
end SquareIce.TorusLimit.DKKLMCanonicalPathBlocker
