import SquareIce.Analysis.PhysicalDyadicSourceBand
import SquareIce.Analysis.PhysicalSourceSkewGapControl
import SquareIce.Analysis.AugmentedCutoffSpectral

/-!
# The zero atom of the physical reversible-minimizer source

For a periodically translation-invariant square-ice model, the ice rule makes
the skew part vanish on the zero translation mode. Skew-adjointness then puts
every skew-part field in the orthogonal complement of that mode. Consequently
the source `A H_λ⁻¹ V` has no zero-frequency atom for any forcing `V`.

This removes only the exceptional `q = 0` term from the physical low-frequency
resolvent. It gives no positive gap for the remaining modes, no nonperiodic
spectral statement, and no three-halves or small-mass response estimate.
-/

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.Analysis.PeriodicPhysicalSpectral

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.StationaryModel
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open InfiniteVolume.StationaryModel.ActualDualSkew
open TranslationPeriod

/-- The physical Laplacian eigenvalue at the zero frequency is exactly zero. -/
theorem spectralLambda_zero_eq {n : ℕ} [NeZero n] :
    spectralLambda (0 : Freq n) = 0 := by
  simp [spectralLambda, frequencyCharacter]

namespace TranslationPeriod

variable {D : StationaryModel} {n : ℕ} [NeZero n]

/-- The ice rule kills the literal skew part on the zero translation mode.
Neither ergodicity nor a zero-winding sector is needed. -/
theorem skewPart_modeOperator_zero_eq_zero (P : TranslationPeriod D n) (V : D.H) :
    modeOperator D (0 : Freq n) (D.skewPart V) = 0 := by
  let u : D.H := modeOperator D (0 : Freq n) (D.skewPart V)
  have hS : D.symmetricPart u = 0 := by
    dsimp only [u]
    rw [P.symmetricPart_modeOperator, spectralLambda_zero_eq]
    simp
  have hdir : D.dirichletEnergy u = 0 := by
    have h := D.re_inner_symmetricPart u
    rw [hS] at h
    simpa using h.symm
  have hAu : D.skewPart u = 0 := by
    have hice := norm_sq_skewPart_le_four_dirichletEnergy D u
    rw [hdir] at hice
    have hsq : ‖D.skewPart u‖ ^ 2 = 0 := by
      exact le_antisymm (by simpa using hice) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hpair := D.skewPart.adjoint_inner_right u V
  rw [D.skewAdjoint_skewPart] at hpair
  have hre : re ⟪u, D.skewPart V⟫_ℂ = 0 := by
    have h := congrArg re hpair
    simpa [hAu] using h
  have hweight := P.inner_modeOperator (0 : Freq n) (D.skewPart V)
  change re ⟪D.skewPart V, u⟫_ℂ = ‖u‖ ^ 2 at hweight
  have hsq : ‖u‖ ^ 2 = 0 := by
    calc
      ‖u‖ ^ 2 = re ⟪D.skewPart V, u⟫_ℂ := hweight.symm
      _ = re ⟪u, D.skewPart V⟫_ℂ := inner_re_symm _ _
      _ = 0 := hre
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- In particular, the literal reversible-minimizer source has zero zero mode
for every source vector and every positive mass. -/
theorem reversibleSourceField_modeOperator_zero_eq_zero
    (P : TranslationPeriod D n) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    modeOperator D (0 : Freq n) (reversibleSourceField D hlambda V) = 0 := by
  exact P.skewPart_modeOperator_zero_eq_zero
    ((D.dissipativeSkewPair.hEquiv hlambda).symm V)

/-- The physical source has no zero-frequency spectral atom. This is an
exact operator statement, not an assertion that its expectation alone vanishes. -/
theorem sourceSpectralWeight_at_zero_eq_zero
    (P : TranslationPeriod D n) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    sourceSpectralWeight (n := n) D hlambda 0 V = 0 := by
  unfold sourceSpectralWeight spectralWeight
  rw [P.reversibleSourceField_modeOperator_zero_eq_zero hlambda]
  simp

/-- The low physical source window can be evaluated after erasing its zero
frequency. All other frequencies and every mass factor are unchanged. -/
theorem lowWindow_source_resolventSum_eq_erase_zero
    (P : TranslationPeriod D n) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    SpectralWindow.resolventSum (lowFrequencyWindow (n := n) lambda) lambda spectralLambda
        (fun q => sourceSpectralWeight D hlambda q V) =
      SpectralWindow.resolventSum ((lowFrequencyWindow (n := n) lambda).erase 0)
        lambda spectralLambda (fun q => sourceSpectralWeight D hlambda q V) := by
  have hmem : (0 : Freq n) ∈ lowFrequencyWindow (n := n) lambda := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by rw [spectralLambda_zero_eq]; exact hlambda.le⟩
  unfold SpectralWindow.resolventSum
  rw [← Finset.sum_erase_add _ _ hmem]
  simp [P.sourceSpectralWeight_at_zero_eq_zero hlambda]

/-- Exact physical source-energy resolution on the nonzero frequencies. The
`q = 0, λ⁻¹` channel is absent; no lower bound on nonzero frequencies is
claimed. -/
theorem dualSkewEnergy_eq_nonzeroFrequency_resolventSum
    (P : TranslationPeriod D n) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.dissipativeSkewPair.dualSkewEnergy hlambda V =
      SpectralWindow.resolventSum
        (Finset.univ.filter (fun q : Freq n => q ≠ 0)) lambda spectralLambda
        (fun q => sourceSpectralWeight D hlambda q V) := by
  rw [P.dualSkewEnergy_eq_source_resolventSum hlambda]
  unfold SpectralWindow.resolventSum
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q _hq hq
  have hq0 : q = 0 := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hq
  subst q
  simp [P.sourceSpectralWeight_at_zero_eq_zero hlambda]

/-- The manuscript's real drift source has no zero atom.  The full massive
response uses this same `driftXi` at augmented stream mass `2 * lambda`;
the present theorem does not itself estimate that response. -/
theorem driftXi_sourceSpectralWeight_at_zero_eq_zero
    (P : TranslationPeriod D n) {lambda : ℝ} (hlambda : 0 < lambda)
    (xi : Axis → ℝ) :
    sourceSpectralWeight (n := n) D hlambda 0 (D.driftXi xi) = 0 := by
  exact P.sourceSpectralWeight_at_zero_eq_zero hlambda (D.driftXi xi)

/-- A finite-scale extinction criterion for the complete low source window.
The separation is required only on nonzero frequencies; zero is already
covered by the ice-rule theorem above. -/
theorem lowWindow_source_resolventSum_eq_zero_of_lt_nonzero
    (P : TranslationPeriod D n) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H)
    (hgap : ∀ q : Freq n, q ≠ 0 → lambda < spectralLambda q) :
    SpectralWindow.resolventSum (lowFrequencyWindow (n := n) lambda) lambda spectralLambda
        (fun q => sourceSpectralWeight D hlambda q V) = 0 := by
  rw [P.lowWindow_source_resolventSum_eq_erase_zero hlambda]
  have hempty : (lowFrequencyWindow (n := n) lambda).erase 0 = ∅ := by
    ext q
    simp only [Finset.mem_erase]
    constructor
    · intro hq
      exfalso
      have hq0 : q ≠ 0 := hq.1
      have hle : spectralLambda q ≤ lambda := (Finset.mem_filter.mp hq.2).2
      exact (not_lt_of_ge hle) (hgap q hq0)
    · intro hq
      simp at hq
  rw [hempty]
  simp [SpectralWindow.resolventSum]

/-- Every fixed finite period has a positive mass cutoff below which its
complete low source window vanishes.  The cutoff is the smallest nonzero
physical eigenvalue (or one in the vacuous period-one case); it is not asserted
to be uniform in `n` or to survive the nonperiodic limit. -/
theorem exists_positive_lowWindow_source_extinction_cutoff
    (P : TranslationPeriod D n) (V : D.H) :
    ∃ cutoff : ℝ, 0 < cutoff ∧ ∀ {lambda : ℝ} (hlambda : 0 < lambda),
      lambda < cutoff →
      SpectralWindow.resolventSum (lowFrequencyWindow (n := n) lambda) lambda spectralLambda
          (fun q => sourceSpectralWeight D hlambda q V) = 0 := by
  classical
  let S : Finset (Freq n) := Finset.univ.filter (fun q => q ≠ 0)
  have hpos (q : Freq n) (hq : q ≠ 0) : 0 < spectralLambda q := by
    have hne : spectralLambda q ≠ 0 := by
      intro hzero
      exact hq (AugmentedCutoffSpectral.spectralLambda_eq_zero_iff q |>.mp hzero)
    exact lt_of_le_of_ne (spectralLambda_nonneg q) (Ne.symm hne)
  by_cases hS : S.Nonempty
  · let himage : (S.image spectralLambda).Nonempty := hS.image _
    let cutoff : ℝ := (S.image spectralLambda).min' himage
    have hc_mem : cutoff ∈ S.image spectralLambda := by
      exact Finset.min'_mem _ _
    obtain ⟨q, hqS, hqc⟩ := Finset.mem_image.mp hc_mem
    have hq0 : q ≠ 0 := (Finset.mem_filter.mp hqS).2
    refine ⟨cutoff, ?_, ?_⟩
    · rw [← hqc]
      exact hpos q hq0
    · intro lambda hlambda hlcut
      apply P.lowWindow_source_resolventSum_eq_zero_of_lt_nonzero hlambda V
      intro r hr0
      have hrS : r ∈ S := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, hr0⟩
      have hrimage : spectralLambda r ∈ S.image spectralLambda := by
        exact Finset.mem_image.mpr ⟨r, hrS, rfl⟩
      have hle : cutoff ≤ spectralLambda r := by
        exact Finset.min'_le _ _ hrimage
      exact hlcut.trans_le hle
  · refine ⟨1, by norm_num, ?_⟩
    intro lambda hlambda _hlambda1
    apply P.lowWindow_source_resolventSum_eq_zero_of_lt_nonzero hlambda V
    intro q hq0
    exfalso
    apply hS
    refine ⟨q, ?_⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hq0⟩

end TranslationPeriod
end SquareIce.Analysis.PeriodicPhysicalSpectral
