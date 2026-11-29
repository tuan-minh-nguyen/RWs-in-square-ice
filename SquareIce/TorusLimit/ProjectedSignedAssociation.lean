import SquareIce.TorusLimit.ProjectedSignedLaw
import SquareIce.TorusLimit.DKKLMLemma18_5Transport

/-!
# Association for the actual reveal-conditioned projected signed law

The normalized even-spin representatives are the ambient spin lattice. The
fixed-spin reveal supplies the inner sublattice on which the conditional
tower is stochastically monotone. No odd-spin collapse or raw unrestricted
law is substituted for the actual projected law.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedSignedLaw

open InfiniteVolume OddSpinCompletion
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.Lemma18_5Transport

noncomputable section

/-- The fixed-spin reveal, viewed inside the normalized even-spin lattice. -/
def revealFixedNormalizedEvenSpinSublattice {L : ℕ} [NeZero L]
    (R : EvenSpinReveal L) : Sublattice (normalizedEvenSpinSublattice L) where
  carrier := {σ | ∀ x ∈ R.spinSupport, σ.1 x = R.spinValue x}
  supClosed' := by
    intro σ hσ τ hτ x hx
    change (σ.1 ⊔ τ.1) x = R.spinValue x
    simp only [Pi.sup_apply, hσ x hx, hτ x hx, sup_idem]
  infClosed' := by
    intro σ hσ τ hτ x hx
    change (σ.1 ⊓ τ.1) x = R.spinValue x
    simp only [Pi.inf_apply, hσ x hx, hτ x hx, inf_idem]

/-- Conditional-tower association for the literal normalized-representative
weight. Positive normalization is the only analytic side condition. -/
theorem normalizedMoment_spinRestrict_torusSignedJointWeight_mul_le
    {L : ℕ} [NeZero L] (hL : Even L) {c : ℝ} (hc : 1 ≤ c)
    (R : EvenSpinReveal L)
    (hpositive : 0 < totalMass (spinRestrictWeight (normalizedEvenSpinSublattice L)
      (torusSignedJointWeight hL c R.spinSupport R.edgeSupport R.positiveEdges
        R.negativeEdges R.spinValue)))
    (F G : ProjectedSignedState L → ℝ) (hF : Monotone F) (hG : Monotone G) :
    normalizedMoment (spinRestrictWeight (normalizedEvenSpinSublattice L)
      (torusSignedJointWeight hL c R.spinSupport R.edgeSupport R.positiveEdges
        R.negativeEdges R.spinValue)) F *
        normalizedMoment (spinRestrictWeight (normalizedEvenSpinSublattice L)
          (torusSignedJointWeight hL c R.spinSupport R.edgeSupport R.positiveEdges
            R.negativeEdges R.spinValue)) G ≤
      normalizedMoment (spinRestrictWeight (normalizedEvenSpinSublattice L)
        (torusSignedJointWeight hL c R.spinSupport R.edgeSupport R.positiveEdges
          R.negativeEdges R.spinValue)) (fun z => F z * G z) := by
  classical
  let w := torusSignedJointWeight hL c R.spinSupport R.edgeSupport R.positiveEdges
    R.negativeEdges R.spinValue
  let wr := spinRestrictWeight (normalizedEvenSpinSublattice L) w
  let U := revealFixedNormalizedEvenSpinSublattice R
  apply normalizedMoment_mul_le_of_conditional_sublattice
    (w := wr) (T := U) (fun z => torusSignedJointWeight_nonneg hL hc
      R.spinSupport R.edgeSupport R.positiveEdges R.negativeEdges R.spinValue _)
    hpositive
  · intro σ hσ
    have hσ' : σ.1 ∉ fixedEvenSpinSublattice R.spinSupport R.spinValue := by
      intro hmem
      apply hσ
      exact fixedEvenSpinSublattice_mem.mp hmem
    change fibreMass w σ.1 = 0
    exact fibreMass_torusSignedJointWeight_eq_zero_of_notMem hL c R.spinSupport
      R.edgeSupport R.positiveEdges R.negativeEdges hσ'
  · intro σ τ
    change fibreMass w σ.1 * fibreMass w τ.1 ≤
      fibreMass w (σ.1 ⊓ τ.1) * fibreMass w (σ.1 ⊔ τ.1)
    simp only [w, fibreMass_torusSignedJointWeight]
    exact torusFactorizedEvenSpinWeight_lattice hL c hc R.spinSupport R.edgeSupport
      R.positiveEdges R.negativeEdges R.spinValue σ.1 τ.1
  · intro σ hσ f g hf hg hf_mono hg_mono
    change fibreMoment w σ.1 f * fibreMoment w σ.1 g ≤
      fibreMass w σ.1 * fibreMoment w σ.1 (fun z => f z * g z)
    exact torusSignedJointWeight_fibre_fkg hL hc R.spinSupport R.edgeSupport
      R.positiveEdges R.negativeEdges R.spinValue σ.1 hσ f g hf hg hf_mono hg_mono
  · intro f hf hf_mono σ hσ τ hτ hστ
    change fibreExpectation w σ.1 f ≤ fibreExpectation w τ.1 f
    exact torusSignedJointWeight_expectation_le hL hc R.spinSupport R.edgeSupport
      R.positiveEdges R.negativeEdges (fixedEvenSpinSublattice_mem.mpr hσ)
      (fixedEvenSpinSublattice_mem.mpr hτ) hστ f hf hf_mono
  · exact hF
  · exact hG

/-- Expectation under the actual normalized subtype PMF is the normalized
moment of its literal subtype weight. -/
theorem pmfExpectation_normalizedProjectedSignedSubtypePMF
    (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (F : ProjectedSignedState L → ℝ) :
    pmfExpectation (normalizedProjectedSignedSubtypePMF L hL c hc R h) F =
      normalizedMoment (spinRestrictWeight (normalizedEvenSpinSublattice L)
        (torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
          R.negativeEdges R.spinValue)) F := by
  classical
  let W := spinRestrictWeight (normalizedEvenSpinSublattice L)
    (torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
      R.negativeEdges R.spinValue)
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hW : 0 ≤ W := fun z => torusSignedJointWeight_nonneg hL hc' R.spinSupport
    R.edgeSupport R.positiveEdges R.negativeEdges R.spinValue
      (projectedSignedStateInclusion z)
  change pmfExpectation (normalizedProjectedSignedSubtypePMF L hL c hc R h) F =
    normalizedMoment W F
  unfold pmfExpectation normalizedMoment totalMoment
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _hz
  rw [normalizedProjectedSignedSubtypePMF_apply L hL c hc R h,
    ENNReal.toReal_ofReal (div_nonneg (hW z) (totalMass_nonneg hW)),
    div_mul_eq_mul_div]

/-- The mapped reveal-filtered law has exactly the normalized moments of the
actual subtype weight. -/
theorem pmfExpectation_map_filter_reveal (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (F : ProjectedSignedState L → ℝ) :
    pmfExpectation (((spinPMF L c hc).filter R.event h).map toProjectedSignedState) F =
      normalizedMoment (spinRestrictWeight (normalizedEvenSpinSublattice L)
        (torusSignedJointWeight hL (c : ℝ) R.spinSupport R.edgeSupport R.positiveEdges
          R.negativeEdges R.spinValue)) F := by
  rw [map_filter_reveal_eq_normalizedProjectedSignedSubtypePMF L hL c hc R h]
  exact pmfExpectation_normalizedProjectedSignedSubtypePMF L hL c hc R h F

/-- Actual reveal-conditioned association for two ○-increasing observables on
the signed state, restricted to the duplicate-free projected carrier. -/
theorem map_filter_reveal_pmfExpectation_mul_le_of_evenSignedMonotone
    (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (F G : TorusSignedState L → ℝ)
    (hF : EvenSignedMonotone F) (hG : EvenSignedMonotone G) :
    let T := normalizedEvenSpinSublattice L
    let p := ((spinPMF L c hc).filter R.event h).map toProjectedSignedState
    pmfExpectation p (spinRestrictObservable T F) *
        pmfExpectation p (spinRestrictObservable T G) ≤
      pmfExpectation p (fun z => spinRestrictObservable T F z *
        spinRestrictObservable T G z) := by
  dsimp only
  simp_rw [pmfExpectation_map_filter_reveal L hL c hc R h]
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  exact normalizedMoment_spinRestrict_torusSignedJointWeight_mul_le hL hc' R
    (totalMass_spinRestrict_projected_pos L hL c hc R h) _ _
    (monotone_spinRestrictObservable _ (monotone_of_evenSignedMonotone hF))
    (monotone_spinRestrictObservable _ (monotone_of_evenSignedMonotone hG))

end

end SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedSignedLaw
