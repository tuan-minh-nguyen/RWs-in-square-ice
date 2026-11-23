import SquareIce.Components.DihedralCellAveraging

/-!
# Quantitative obstruction to identifying the original and dihedral cell laws

The zero translate of the genuine sixteen-sample orbit has a transpose outside
that orbit. This file upgrades the corresponding range statement to statements
about the actual measures. At the transposed sample the original law has mass
zero, its transpose pushforward has mass at least `1/16`, and the full eightfold
dihedral augmentation has mass at least `1/128`. Consequently neither the
transpose pushforward nor the dihedral augmentation is equal to the original
law. These are unconditional, infinite-environment, finite-orbit law results;
they are not assertions about `thm:main`, `qip`, or the full-plane Gibbs law.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.FiniteOrbitExample.LawObstruction

open InfiniteVolume TorusLimit
open SquareIce.CelisoTranspose.DihedralObservable

noncomputable section

local notation "T" => TorusLimit.transposeEnvironment
local notation "ω₀" => T (FiniteOrbitExample.sampleEnv 0)

/-- The uniform torus law gives the zero translate exactly one sixteenth of
its mass. -/
lemma orbitUniform_zero_singleton :
    FiniteOrbitExample.orbitUniform {0} = (16 : ℝ≥0∞)⁻¹ := by
  unfold FiniteOrbitExample.orbitUniform
  rw [PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton 0)]
  norm_num

/-- The transposed zero sample is a measurable null singleton for the genuine
original law, not merely a point absent from its sample range. -/
theorem original_transposeWitness_singleton_eq_zero :
    FiniteOrbitExample.model.π {ω₀} = 0 := by
  change FiniteOrbitExample.orbitMeasure {ω₀} = 0
  rw [FiniteOrbitExample.orbitMeasure,
    Measure.map_apply FiniteOrbitExample.measurable_sampleEnv
      (measurableSet_singleton ω₀)]
  have hpre : FiniteOrbitExample.sampleEnv ⁻¹' {ω₀} = ∅ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false]
    intro hz
    exact transpose_sampleEnv_zero_not_mem_range ⟨z, hz⟩
  rw [hpre, measure_empty]

/-- Transposition moves at least the mass of the zero translate onto `ω₀`.
Collisions with other translates can only increase this lower bound. -/
theorem map_transpose_original_transposeWitness_mass_lower_bound :
    (16 : ℝ≥0∞)⁻¹ ≤ (Measure.map T FiniteOrbitExample.model.π) {ω₀} := by
  change (16 : ℝ≥0∞)⁻¹ ≤
    (Measure.map T FiniteOrbitExample.orbitMeasure) {ω₀}
  rw [FiniteOrbitExample.orbitMeasure,
    Measure.map_map measurable_transposeEnvironment
      FiniteOrbitExample.measurable_sampleEnv,
    Measure.map_apply
      (measurable_transposeEnvironment.comp FiniteOrbitExample.measurable_sampleEnv)
      (measurableSet_singleton ω₀)]
  calc
    (16 : ℝ≥0∞)⁻¹ = FiniteOrbitExample.orbitUniform {0} :=
      orbitUniform_zero_singleton.symm
    _ ≤ FiniteOrbitExample.orbitUniform ((T ∘ FiniteOrbitExample.sampleEnv) ⁻¹' {ω₀}) := by
      apply measure_mono
      simp

/-- A general lower bound transported from the transposition summand to the
whole eightfold average. No group invariance or law identification is used. -/
lemma dihedralAverage_mass_lower_bound {μ : Measure Environment}
    {s : Set Environment} {c : ℝ≥0∞}
    (hc : c ≤ (Measure.map T μ) s) :
    (8 : ℝ≥0∞)⁻¹ * c ≤ dihedralAverage μ s := by
  let R := CelisoReflection.reflectEnvironment
  let S : Measure Environment := μ + Measure.map R μ + Measure.map T μ +
    Measure.map (R ∘ T) μ + Measure.map (T ∘ R) μ +
    Measure.map ((R ∘ T) ∘ R) μ + Measure.map ((T ∘ R) ∘ T) μ +
    Measure.map (((R ∘ T) ∘ R) ∘ T) μ
  have hmeasure : Measure.map T μ ≤ S := by
    calc
      Measure.map T μ ≤ μ + Measure.map R μ + Measure.map T μ :=
        le_add_of_nonneg_left (by exact bot_le)
      _ ≤ μ + Measure.map R μ + Measure.map T μ + Measure.map (R ∘ T) μ :=
        le_add_of_nonneg_right (by exact bot_le)
      _ ≤ μ + Measure.map R μ + Measure.map T μ + Measure.map (R ∘ T) μ +
          Measure.map (T ∘ R) μ := le_add_of_nonneg_right (by exact bot_le)
      _ ≤ μ + Measure.map R μ + Measure.map T μ + Measure.map (R ∘ T) μ +
          Measure.map (T ∘ R) μ + Measure.map ((R ∘ T) ∘ R) μ :=
        le_add_of_nonneg_right (by exact bot_le)
      _ ≤ μ + Measure.map R μ + Measure.map T μ + Measure.map (R ∘ T) μ +
          Measure.map (T ∘ R) μ + Measure.map ((R ∘ T) ∘ R) μ +
          Measure.map ((T ∘ R) ∘ T) μ := le_add_of_nonneg_right (by exact bot_le)
      _ ≤ μ + Measure.map R μ + Measure.map T μ + Measure.map (R ∘ T) μ +
          Measure.map (T ∘ R) μ + Measure.map ((R ∘ T) ∘ R) μ +
          Measure.map ((T ∘ R) ∘ T) μ + Measure.map (((R ∘ T) ∘ R) ∘ T) μ :=
        le_add_of_nonneg_right (by exact bot_le)
      _ = S := rfl
  have hterm : (Measure.map T μ) s ≤ S s := hmeasure s
  calc
    (8 : ℝ≥0∞)⁻¹ * c ≤ (8 : ℝ≥0∞)⁻¹ * (Measure.map T μ) s := by gcongr
    _ ≤ (8 : ℝ≥0∞)⁻¹ * S s := by gcongr
    _ = dihedralAverage μ s := by
      simp [dihedralAverage, S, R, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      ring

/-- The dihedral law gives the explicit exterior witness positive mass at
least `1/128`. The coefficient is the one-eighth augmentation weight times
the one-sixteenth uniform-orbit lower bound. -/
theorem finiteOrbitDihedralLaw_transposeWitness_mass_lower_bound :
    (128 : ℝ≥0∞)⁻¹ ≤ finiteOrbitDihedralLaw {ω₀} := by
  calc
    (128 : ℝ≥0∞)⁻¹ = (8 : ℝ≥0∞)⁻¹ * (16 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv] <;> norm_num
    _ ≤ finiteOrbitDihedralLaw {ω₀} := by
      unfold finiteOrbitDihedralLaw
      exact dihedralAverage_mass_lower_bound
        map_transpose_original_transposeWitness_mass_lower_bound

/-- The original unaugmented finite-orbit law is not transpose invariant. -/
theorem original_map_transpose_ne :
    Measure.map T FiniteOrbitExample.model.π ≠ FiniteOrbitExample.model.π := by
  intro h
  have hmass := map_transpose_original_transposeWitness_mass_lower_bound
  rw [h, original_transposeWitness_singleton_eq_zero] at hmass
  norm_num at hmass

/-- In particular, the original law cannot supply the transposition premise
used by the centre-response covariance theorem. -/
theorem not_measurePreserving_transpose_original :
    ¬ MeasurePreserving T FiniteOrbitExample.model.π FiniteOrbitExample.model.π := by
  intro h
  exact original_map_transpose_ne h.map_eq

/-- The full dihedral augmentation is genuinely a different environment law.
This rules out identifying its scalar averaged response with the original
unaugmented cell response merely by renaming the measure. -/
theorem finiteOrbitDihedralLaw_ne_original :
    finiteOrbitDihedralLaw ≠ FiniteOrbitExample.model.π := by
  intro h
  have hmass := finiteOrbitDihedralLaw_transposeWitness_mass_lower_bound
  rw [h, original_transposeWitness_singleton_eq_zero] at hmass
  norm_num at hmass

end
end SquareIce.FiniteOrbitExample.LawObstruction
