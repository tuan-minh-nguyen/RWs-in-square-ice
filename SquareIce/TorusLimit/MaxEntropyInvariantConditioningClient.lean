import SquareIce.TorusLimit.MaxEntropyInvariantConditioning
import SquareIce.TorusLimit.EvenTorusFiniteBoxEntropyObstruction

set_option autoImplicit false
set_option warningAsError true

/-!
# Actual-carrier clients for invariant-event maximal entropy

The first client checks exact reconstruction on a non-universal cylinder of
an actual independently shifted torus colouring law.  The origin-zero event
has mass `1/3`, so both conditional denominators are nonzero.

The main client applies invariant conditional maximality to an unrestricted
positive-even square raw cluster.  A final application records the invariant
zero-one law only under an explicit extremality premise; no extremality or raw
convergence is asserted for that cluster.
-/

open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus
open unitInterval

namespace SquareIce.TorusLimit.M7.InvariantConditioningClient

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.M7.InvariantConditioning
open SquareIce.TorusLimit.CommonLimit.RawConvergence

noncomputable section

/-- A genuine finite-coordinate event on full proper colourings. -/
def originColourZeroEvent : Set ProperColoring :=
  {c | c.1 (0, 0) = 0}

lemma measurableSet_originColourZeroEvent : MeasurableSet originColourZeroEvent := by
  change MeasurableSet ((fun c : ProperColoring => c.1 (0, 0)) ⁻¹' {0})
  exact (measurableSet_singleton 0).preimage
    ((measurable_pi_apply (0, 0)).comp measurable_subtype_coe)

/-- The actual independently shifted colour at the origin makes the selected
cylinder mass exactly `1/3`. -/
lemma shiftedColoringLaw_originColourZeroEvent_mass
    (π : ProbabilityMeasure Environment) :
    (shiftedColoringLaw π : Measure ProperColoring) originColourZeroEvent = 1 / 3 := by
  have horigin : Measurable (fun c : ProperColoring => c.1 (0, 0)) :=
    (measurable_pi_apply (0, 0)).comp measurable_subtype_coe
  have hmap := congrArg ProbabilityMeasure.toMeasure
    (originColorLaw_shiftedColoringLaw π)
  change Measure.map (fun c : ProperColoring => c.1 (0, 0))
    (shiftedColoringLaw π : Measure ProperColoring) = uniformShiftMeasure at hmap
  rw [show originColourZeroEvent =
      (fun c : ProperColoring => c.1 (0, 0)) ⁻¹' {0} from rfl,
    ← Measure.map_apply horigin (measurableSet_singleton 0), hmap,
    uniformShiftMeasure_apply]
  simp

/-- Its complement therefore has the exact positive mass `2/3`. -/
lemma shiftedColoringLaw_originColourZeroEvent_compl_mass
    (π : ProbabilityMeasure Environment) :
    (shiftedColoringLaw π : Measure ProperColoring) originColourZeroEventᶜ = 2 / 3 := by
  rw [prob_compl_eq_one_sub measurableSet_originColourZeroEvent,
    shiftedColoringLaw_originColourZeroEvent_mass,
    ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num

lemma shiftedColoringLaw_originColourZeroEvent_ne_zero
    (π : ProbabilityMeasure Environment) :
    (shiftedColoringLaw π : Measure ProperColoring) originColourZeroEvent ≠ 0 := by
  rw [shiftedColoringLaw_originColourZeroEvent_mass]
  norm_num

lemma shiftedColoringLaw_originColourZeroEvent_compl_ne_zero
    (π : ProbabilityMeasure Environment) :
    (shiftedColoringLaw π : Measure ProperColoring) originColourZeroEventᶜ ≠ 0 := by
  rw [shiftedColoringLaw_originColourZeroEvent_compl_mass]
  norm_num

/-- **Non-universal normalization client.**  The two exact conditional
probability laws recombine with weights `1/3` and `2/3` to the actual shifted
torus colouring law.  No translation invariance of this cylinder is claimed. -/
theorem shiftedColoringLaw_originColourZeroEvent_reconstruction
    (π : ProbabilityMeasure Environment) :
    probabilityMix
      (massUnitInterval (shiftedColoringLaw π) originColourZeroEvent)
      (probabilityCond (shiftedColoringLaw π) originColourZeroEvent
        (shiftedColoringLaw_originColourZeroEvent_ne_zero π))
      (probabilityCond (shiftedColoringLaw π) originColourZeroEventᶜ
        (shiftedColoringLaw_originColourZeroEvent_compl_ne_zero π)) =
      shiftedColoringLaw π :=
  probabilityMix_probabilityCond (shiftedColoringLaw π)
    measurableSet_originColourZeroEvent
    (shiftedColoringLaw_originColourZeroEvent_ne_zero π)
    (shiftedColoringLaw_originColourZeroEvent_compl_ne_zero π)

/-- There is an actual unrestricted even-square raw cluster for which every
nontrivial translation-invariant measurable event has two maximal conditional
components with the intended entropy density.  The event must satisfy both
positive-denominator hypotheses; this does not manufacture such an event or
assert that the raw sequence converges. -/
theorem exists_evenTorus_cluster_with_maximal_invariant_conditionals :
    ∃ (ρ : ProbabilityMeasure Environment) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 ρ) ∧
      IsMaxEntropyColoringLaw boxTopologicalEntropy (shiftedColoringLaw ρ) ∧
      ∀ {s : Set ProperColoring} (_hs : MeasurableSet s)
        (_hinv : IsTranslationInvariantEvent s)
        (hs₀ : (shiftedColoringLaw ρ : Measure ProperColoring) s ≠ 0)
        (hsc₀ : (shiftedColoringLaw ρ : Measure ProperColoring) sᶜ ≠ 0),
        (IsMaxEntropyColoringLaw boxTopologicalEntropy
            (probabilityCond (shiftedColoringLaw ρ) s hs₀) ∧
          IsMaxEntropyColoringLaw boxTopologicalEntropy
            (probabilityCond (shiftedColoringLaw ρ) sᶜ hsc₀)) ∧
        (Tendsto (fun m => probabilityEntropy
              (boxLaw (probabilityCond (shiftedColoringLaw ρ) s hs₀) m) /
            (((m + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 boxTopologicalEntropy) ∧
          Tendsto (fun m => probabilityEntropy
              (boxLaw (probabilityCond (shiftedColoringLaw ρ) sᶜ hsc₀) m) /
            (((m + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 boxTopologicalEntropy)) := by
  obtain ⟨ρ, φ, hφ, hρ⟩ := SeqCompactSpace.tendsto_subseq evenTorusProbability
  have hmax : IsMaxEntropyColoringLaw boxTopologicalEntropy (shiftedColoringLaw ρ) :=
    isMaxEntropyColoringLaw_shifted_evenTorus_cluster hφ hρ
  refine ⟨ρ, φ, hφ, hρ, hmax, ?_⟩
  intro s hs hinv hs₀ hsc₀
  exact ⟨isMaxEntropyColoringLaw_probabilityCond_pair hmax hs hinv hs₀ hsc₀,
    tendsto_boxEntropyDensity_probabilityCond_pair hmax hs hinv hs₀ hsc₀⟩

/-- On every actual unrestricted raw cluster, the invariant zero-one
conclusion is conditional on the existing extremality predicate. -/
theorem evenTorus_cluster_invariant_zeroOne_of_extremal
    {ρ : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hρ : Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 ρ))
    (hext : IsExtremalStationaryColoringLaw (shiftedColoringLaw ρ))
    {s : Set ProperColoring} (hs : MeasurableSet s)
    (hinv : IsTranslationInvariantEvent s) :
    (shiftedColoringLaw ρ : Measure ProperColoring).real s = 0 ∨
      (shiftedColoringLaw ρ : Measure ProperColoring).real s = 1 :=
  measureReal_eq_zero_or_one_of_isExtremalStationaryColoringLaw
    (isMaxEntropyColoringLaw_shifted_evenTorus_cluster hφ hρ) hext hs hinv

end
end SquareIce.TorusLimit.M7.InvariantConditioningClient
