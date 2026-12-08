import SquareIce.TorusLimit.VerticalHighestBelowTranslation
import SquareIce.TorusLimit.VerticalHighestBelowClient

set_option warningAsError true

/-!
# Actual normalized-height clients for translation covariance

The first client shifts the existing arbitrary-backtracking model by the
nonzero even vector `(-2,0)`, whose opposite-anchor gauge is positive.  Its
actual selected path retains the complete vertical-maximal specification.
The supplied finite highest-start history is shown nonempty before it is
transported.

The second client shifts by `(2,0)`.  The gauge is then negative and the
translate of `clientHigh` is not a positive signed path.  Thus the gauge-one
hypothesis in the general covariance theorem is necessary, even on the same
zero-normalized one-Lipschitz square-ice height.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.Translation.Client

open Components InfiniteVolume OrderedRectangleCrossings
open SquareIce.ComponentTranslation
open SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.Client
open SquareIce.TorusLimit.DKKLMPolarExplored
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.BacktrackingLowerEnvelope

/-- A nonzero even translation with positive gauge at the opposite anchor. -/
def goodShift : Lattice := (-2, 0)

lemma goodShift_even : EvenFace goodShift := by
  norm_num [goodShift, EvenFace, Int.even_iff]

lemma goodShift_gauge : evenSpin clientHeight (-goodShift) = 1 := by
  change evenSpin clientHeight (2, 0) = 1
  apply evenSpin_clientHeight_eq_one_of_mem
  norm_num [clientPositiveVertices]

lemma normalized_goodShift_gauge :
    evenSpin (normalizedHeight clientState) (-goodShift) = 1 := by
  rw [normalizedHeight_clientState]
  exact goodShift_gauge

/-- The previous actual selection, translated left by two, satisfies the full
selection specification at the translated centre and negative path. -/
theorem clientSelected_goodShift_spec :
    PositiveCrossingBelow (normalizedHeight (translate (-goodShift) clientState))
        ((0 : Lattice) + goodShift) 2 (translatePath goodShift clientNegative)
        (translatePath goodShift clientSelected) ∧
      ∀ δ, PositiveCrossingBelow (normalizedHeight (translate (-goodShift) clientState))
        ((0 : Lattice) + goodShift) 2 (translatePath goodShift clientNegative) δ →
        VerticalDominated (translatePath goodShift clientSelected) δ →
        VerticalDominated δ (translatePath goodShift clientSelected) := by
  have hs := verticalHighestBelow_translatePath_spec
    (normalizedHeight_zero clientState) (normalizedHeight_oneLipschitz clientState)
    goodShift_even normalized_goodShift_gauge clientHigh_positiveCrossingBelow_normalized
  simpa only [← normalizedHeight_translate_as_translatedHeight, clientSelected] using hs

/-- The same actual model has a positive signed crossing, so its canonical
positive-first highest-start history has a first revealed stage. -/
lemma clientHigh_crossesFromOnPath_normalized :
    CrossesFromOnPath (normalizedHeight clientState) 0 2 0 1 (2, 2) clientHigh := by
  rw [normalizedHeight_clientState]
  exact clientHigh_crossesFromOnPath

lemma client_ordered_one : HasOrderedCrossings (normalizedHeight clientState) 0 2 0 1 1 := by
  refine ⟨fun _ => (2, 2), ?_, ?_⟩
  · intro i j hij
    fin_cases i
    fin_cases j
    omega
  · intro i
    have hc := (crossesFrom_iff_exists_onPath (normalizedHeight clientState)
      0 (2, 2) 2 0 _).mpr ⟨clientHigh, clientHigh_crossesFromOnPath_normalized⟩
    fin_cases i
    simpa using hc

lemma client_highestStartObservation_nonempty :
    1 ≤ (highestStartObservation (normalizedHeight clientState) 0 2 0 1).length :=
  (le_length_highestStartObservation_iff (normalizedHeight clientState)
    0 2 0 1 1).mpr client_ordered_one

/-- A nonempty supplied path-valued history on the actual model transports
with exactly the same start indices and a translated path at every stage. -/
theorem client_nonempty_history_goodShift :
    ∃ (l : List ℕ) (paths : Fin l.length → List Lattice),
      1 ≤ l.length ∧
      HighestStartPathObservation (normalizedHeight clientState) 0 2 0 1 l paths ∧
      HighestStartPathObservation (normalizedHeight (translate (-goodShift) clientState))
        ((0 : Lattice) + goodShift) 2 0 1 l
        (fun i => translatePath goodShift (paths i)) := by
  obtain ⟨l, paths, hp⟩ := exists_highestStartPathObservation
    (normalizedHeight clientState) 0 2 0 1
  have hl : 1 ≤ l.length := by
    rw [← hp.1]
    exact client_highestStartObservation_nonempty
  have ht := highestStartPathObservation_translatePath
    (normalizedHeight_zero clientState) (normalizedHeight_oneLipschitz clientState)
    goodShift_even normalized_goodShift_gauge hp
  rw [← normalizedHeight_translate_as_translatedHeight] at ht
  exact ⟨l, paths, hl, hp, ht⟩

/-- The translated lower-envelope finite set of the explicit high path is
exactly its pointwise image, with no replacement by a monotone path. -/
theorem clientHigh_lowerEnvelope_goodShift :
    belowBacktrackingPathRegion ((2, -48) + goodShift) 2 (48 * 2)
        (translatePath goodShift clientHigh) =
      (belowBacktrackingPathRegion (2, -48) 2 (48 * 2) clientHigh).image
        (· + goodShift) :=
  belowBacktrackingPathRegion_translatePath goodShift_even clientHigh

/-- The opposite nonzero translation has negative gauge. -/
def badShift : Lattice := (2, 0)

lemma badShift_even : EvenFace badShift := by
  norm_num [badShift, EvenFace, Int.even_iff]

lemma badShift_gauge : evenSpin clientHeight (-badShift) = -1 := by
  change evenSpin clientHeight (-2, 0) = -1
  change evenSpin (finiteEvenSpinHeight (insert 0 clientPositiveVertices)) (-2, 0) = -1
  rw [evenSpin_finiteEvenSpinHeight (by norm_num [EvenFace, Int.even_iff])]
  have hn : (-2, 0) ∉ insert 0 clientPositiveVertices := by
    norm_num [clientPositiveVertices]
  simp only [hn, if_false]

lemma clientHigh_head_mem : (2, 2) ∈ clientPositiveVertices := by
  norm_num [clientPositiveVertices]

/-- At the first vertex, the purported positive translate has negative spin. -/
lemma clientHigh_badShift_head_spin :
    evenSpin (translatedHeight clientHeight (-badShift))
      ((2, 2) + badShift) = -1 := by
  have hu : EvenFace (2, 2) := evenFace_of_mem_clientPositiveVertices clientHigh_head_mem
  rw [evenSpin_translatedHeight clientHeight_zero clientHeight_oneLipschitz
    (evenFace_neg badShift_even) ((evenFace_add_iff badShift_even).2 hu), badShift_gauge]
  simp only [add_neg_cancel_right]
  rw [evenSpin_clientHeight_eq_one_of_mem clientHigh_head_mem]
  norm_num

/-- The gauge-one condition cannot simply be deleted: on the same actual
normalized one-Lipschitz model, the other nonzero translate of `clientHigh` is
not a positive signed path. -/
theorem clientHigh_badShift_not_positive :
    ¬ SignedAgreementPath (normalizedHeight (translate (-badShift) clientState)) 1
      (translatePath badShift clientHigh) := by
  rw [normalizedHeight_translate_as_translatedHeight, normalizedHeight_clientState]
  intro hp
  have hm : (2, 2) + badShift ∈ translatePath badShift clientHigh :=
    mem_translatePath.mpr ⟨(2, 2), by norm_num [clientHigh], rfl⟩
  have hs := evenSpin_mem_signedAgreementPath hp hm
  rw [clientHigh_badShift_head_spin] at hs
  norm_num at hs

end SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.Translation.Client
