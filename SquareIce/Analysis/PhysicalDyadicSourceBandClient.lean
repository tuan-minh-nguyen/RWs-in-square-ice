/- Nontrivial actual-carrier client for the physical dyadic source bands. -/
import SquareIce.Analysis.PhysicalDyadicSourceBand
import SquareIce.Analysis.ReversibleSourceLargeMassFloor

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.Analysis.PhysicalDyadicSourceBandClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.StationaryModel
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod
open SquareIce.Analysis.ReversibleSourceLargeMass

set_option maxHeartbeats 800000 in
/-- On the actual uniform `3 × 3` lifted law, sufficiently large masses have a
strictly positive **low physical source-window mass**, not merely a nonzero
vector somewhere outside the window.  This retained source mass forces positive
dual-skew energy and strict actual response amplitude for `phi 0`. -/
theorem finiteVolume_three_eventual_lowWindow_source_and_response_pos :
    ∃ Lambda : ℝ, 0 < Lambda ∧ ∀ {lambda : ℝ} (hlambda : 0 < lambda),
      Lambda ≤ lambda →
      (0 < ∑ q ∈ lowFrequencyWindow (n := 3) lambda,
          sourceSpectralWeight (finiteVolumeStationaryModel 3) hlambda q
            ((finiteVolumeStationaryModel 3).phi 0)) ∧
      (0 < (finiteVolumeStationaryModel 3).dissipativeSkewPair.dualSkewEnergy
          hlambda ((finiteVolumeStationaryModel 3).phi 0)) ∧
      (0 < 2 * (finiteVolumeStationaryModel 3).dissipativeSkewPair.hMinusEnergy
          hlambda ((finiteVolumeStationaryModel 3).phi 0) /
        (finiteVolumeStationaryModel 3).massiveResponse hlambda
          ((finiteVolumeStationaryModel 3).phi 0) - 1) := by
  classical
  obtain ⟨Lambda, hLambda, hmode⟩ := finiteVolume_three_exists_large_mass_phi_sourceMode
  refine ⟨max Lambda 4, hLambda.trans_le (le_max_left _ _), ?_⟩
  intro lambda hlambda hlarge
  have hlarge' : Lambda ≤ lambda := (le_max_left _ _).trans hlarge
  have hfour : 4 ≤ lambda := (le_max_right _ _).trans hlarge
  obtain ⟨q, hq⟩ := hmode hlambda hlarge'
  have hw : 0 < sourceSpectralWeight (finiteVolumeStationaryModel 3) hlambda q
      ((finiteVolumeStationaryModel 3).phi 0) := by
    rw [Ne, ← sourceSpectralWeight_eq_zero_iff] at hq
    exact lt_of_le_of_ne (sourceSpectralWeight_nonneg _ _ _ _) (Ne.symm hq)
  have hqmem : q ∈ lowFrequencyWindow (n := 3) lambda := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ q, (spectralLambda_le_four q).trans hfour⟩
  have hmass : 0 < ∑ r ∈ lowFrequencyWindow (n := 3) lambda,
      sourceSpectralWeight (finiteVolumeStationaryModel 3) hlambda r
        ((finiteVolumeStationaryModel 3).phi 0) := by
    apply Finset.sum_pos'
    · intro r hr
      exact sourceSpectralWeight_nonneg _ _ _ _
    · exact ⟨q, hqmem, hw⟩
  have hweighted : 0 < (2 * lambda)⁻¹ *
      (∑ r ∈ lowFrequencyWindow (n := 3) lambda,
        sourceSpectralWeight (finiteVolumeStationaryModel 3) hlambda r
          ((finiteVolumeStationaryModel 3).phi 0)) :=
    mul_pos (inv_pos.mpr (mul_pos (by norm_num) hlambda)) hmass
  have hskew : 0 < (finiteVolumeStationaryModel 3).dissipativeSkewPair.dualSkewEnergy
      hlambda ((finiteVolumeStationaryModel 3).phi 0) :=
    hweighted.trans_le
      (finiteVolumeTranslationPeriod.lowFrequencyWindow_mass_le_dualSkewEnergy
        hlambda ((finiteVolumeStationaryModel 3).phi 0))
  have hphi : (finiteVolumeStationaryModel 3).phi 0 ≠ 0 := by
    intro hzero
    apply finiteVolume_three_skewPart_phi_zero_ne_zero
    simpa only [hzero] using (map_zero (finiteVolumeStationaryModel 3).skewPart)
  exact ⟨hmass, hskew,
    (finiteVolumeStationaryModel 3).dualEnergy_responseAmplitude_pos_of_dualSkewEnergy_pos
      hlambda hphi hskew⟩

end SquareIce.Analysis.PhysicalDyadicSourceBandClient

#print axioms SquareIce.Analysis.PhysicalDyadicSourceBandClient.finiteVolume_three_eventual_lowWindow_source_and_response_pos
