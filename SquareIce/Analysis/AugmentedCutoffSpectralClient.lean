import SquareIce.Analysis.AugmentedCutoffSpectral

/-!
# A nonconstant checkerboard-phase spectral client

The phase observable takes values `1` and `-1` and has unit `L²` norm on every
actual augmented law.  Specializing Parseval at the lifted two-torus law shows
that the periodic augmented spectrum is inhabited and nonconstant.  This is a
client of the spectral mechanism, not a square-ice cutoff statistic.
-/

open scoped BigOperators ENNReal ComplexConjugate InnerProduct
open MeasureTheory

namespace SquareIce.Analysis.AugmentedCutoffSpectral

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.ComponentBandBridge
open SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod

noncomputable section

/-- The nonconstant fair checkerboard observable. -/
def phaseSign : PhaseAugmented.Ω → ℂ := fun a => if a.2 = 0 then 1 else -1

@[simp] lemma phaseSign_zero (ω : Environment) : phaseSign (ω, 0) = 1 := by
  simp [phaseSign]

@[simp] lemma phaseSign_one (ω : Environment) : phaseSign (ω, 1) = -1 := by
  simp [phaseSign]

lemma norm_phaseSign (a : PhaseAugmented.Ω) : ‖phaseSign a‖ = 1 := by
  by_cases h : a.2 = 0 <;> simp [phaseSign, h]

lemma measurable_phaseSign : Measurable phaseSign := by
  apply Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
  · exact measurable_const
  · exact measurable_const

lemma memLp_phaseSign (D : StationaryModel) : MemLp phaseSign 2 (PhaseAugmented.law D) := by
  apply MemLp.of_bound measurable_phaseSign.aestronglyMeasurable 1
  exact ae_of_all _ fun a => by rw [norm_phaseSign]

/-- The unit-nonzero `L²` representative of the nonconstant phase observable. -/
noncomputable def phaseObservable (D : StationaryModel) : H D :=
  (memLp_phaseSign D).toLp phaseSign

lemma coeFn_phaseObservable (D : StationaryModel) :
    phaseObservable D =ᵐ[PhaseAugmented.law D] phaseSign := by
  exact MemLp.coeFn_toLp _

@[simp] lemma norm_phaseObservable (D : StationaryModel) : ‖phaseObservable D‖ = 1 := by
  unfold phaseObservable
  rw [Lp.norm_toLp]
  have he : eLpNorm phaseSign 2 (PhaseAugmented.law D) = 1 := by
    calc
      eLpNorm phaseSign 2 (PhaseAugmented.law D) =
          eLpNorm (fun _ : PhaseAugmented.Ω => (1 : ℂ)) 2 (PhaseAugmented.law D) := by
        apply eLpNorm_congr_norm_ae
        exact ae_of_all _ fun a => by simp [norm_phaseSign]
      _ = 1 := by
        rw [eLpNorm_const (1 : ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (NeZero.ne (PhaseAugmented.law D))]
        simp [measure_univ]
  rw [he]
  exact ENNReal.toReal_one

/-- The nonconstant client is nonzero as an `L²` vector. -/
theorem phaseObservable_ne_zero (D : StationaryModel) : phaseObservable D ≠ 0 := by
  intro h
  have hn := norm_phaseObservable D
  rw [h, norm_zero] at hn
  norm_num at hn

/-- Parseval at the actual lifted two-torus law: total augmented spectral mass
of this nonconstant client is exactly one, with the zero mode still present in
the sum rather than removed by assumption. -/
theorem twoTorus_phaseObservable_spectral_mass :
    (∑ q : Freq 2, spectralWeight (finiteVolumeStationaryModel 2) q
      (phaseObservable (finiteVolumeStationaryModel 2))) = 1 := by
  rw [finiteVolumeTranslationPeriod_of_even (n := 2) (by decide) |>.sum_spectralWeight]
  rw [norm_phaseObservable]
  norm_num

end
end SquareIce.Analysis.AugmentedCutoffSpectral
