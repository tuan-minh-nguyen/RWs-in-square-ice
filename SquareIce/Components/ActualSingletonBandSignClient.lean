import SquareIce.Components.ActualSingletonBandSign
import SquareIce.Components.ActualFiniteOrbitBand
import SquareIce.Components.AEPhaseCellReversal

/-!
# A charged signed law on the genuine finite-orbit AE band

On the sixteen-sample actual square-ice translation orbit, twelve marked
components lie in the strict zeroth dyadic band.  The singleton-edge formula
computes their signed law exactly: seven are positive and five negative.
Thus the charged conditional mean is `1/6`, its second moment is `1`, and its
centred second moment is `35/36`.  The unconditional signed mean is `1/8`.

This is an actual height-sign computation, not the projective auxiliary fair
sign model.  In particular the original finite-orbit model is not reversal
invariant and cannot be used as a customer of reversal-based cancellation
without a further proof.  No Gibbs/DKKLM identification or global sign law is
asserted.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.FiniteOrbitExample

open Components ComponentBandBridge ComponentTranslation InfiniteVolume TorusLimit
open Environment Environment.Torus
open CrossingFirstMoment.OrbitFiniteEnergy
open CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

/-- The forward geometric implication used to compute the active fibre. -/
private lemma isActiveAt_seed_of_not_nonSingleton {z : Vertex 4} (hz : ¬ nonSingleton z) :
    actualBand.IsActiveAt () seed (sampleEnv z) := by
  let hC := component_finite_sampleEnv z
  have hcomp : complementComponent (normalizedHeight (sampleEnv z)) seed = {seed} := by
    rw [normalizedHeight_sampleEnv]
    exact component_eq_singleton_of_not_nonSingleton hz
  have hr : dualRadius (normalizedHeight (sampleEnv z)) seed hC = 1 :=
    SingletonComponent.dualRadius_singleton odd_seed hcomp hC
  have hp : componentPotential (normalizedHeight (sampleEnv z)) seed hC seed ≠ 0 := by
    have ho := odd_componentPotential_of_mem (normalizedHeight (sampleEnv z))
      odd_seed hC (seed_mem_complementComponent _ _)
    intro hzero
    rw [hzero] at ho
    norm_num at ho
  refine ⟨hC, hp, ?_, ?_⟩
  · change (1 / 2 : ℝ) < dualRadius (normalizedHeight (sampleEnv z)) seed hC
    rw [hr]
    norm_num
  · change dualRadius (normalizedHeight (sampleEnv z)) seed hC ≤ 2 * (1 / 2 : ℝ)
    rw [hr]
    norm_num

/-- The charged band event is exactly the twelve-sample singleton sector. -/
theorem isActiveAt_seed_iff_not_nonSingleton (z : Vertex 4) :
    actualBand.IsActiveAt () seed (sampleEnv z) ↔ ¬ nonSingleton z := by
  constructor
  · intro ha hn
    exact actualBand.value_unit_ne_zero_of_active seed (sampleEnv z) ha
      (value_eq_zero_of_nonSingleton hn)
  · exact isActiveAt_seed_of_not_nonSingleton

/-- Every raw band value is zero on the exceptional samples and the literal
signed height edge on the singleton samples. -/
lemma value_sampleEnv_eq_heightEdge (z : Vertex 4) :
    actualBand.value seed (sampleEnv z) =
      if nonSingleton z then 0 else
        (((sampleHeight z seed - sampleHeight z (eastFace seed)) : ℤ) : ℝ) := by
  by_cases hz : nonSingleton z
  · rw [if_pos hz, value_eq_zero_of_nonSingleton hz]
  · rw [if_neg hz]
    let hC := component_finite_sampleEnv z
    have hcomp : complementComponent (normalizedHeight (sampleEnv z)) seed = {seed} := by
      rw [normalizedHeight_sampleEnv]
      exact component_eq_singleton_of_not_nonSingleton hz
    have hcomponents : actualBand.components seed (sampleEnv z) = {()} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨actualBand.mem_components.mpr (isActiveAt_seed_of_not_nonSingleton hz), ?_⟩
      intro i hi
      exact Subsingleton.elim i ()
    simpa only [actualBand_seed, normalizedHeight_sampleEnv] using
      actualBand.value_eq_heightEdge_of_components_singleton () (sampleEnv z)
        hC hcomp hcomponents

/-- The charged geometric subpopulation of the finite orbit. -/
abbrev SingletonOrbit := {z : Vertex 4 // ¬ nonSingleton z}

private instance singletonOrbitNonempty : Nonempty SingletonOrbit :=
  ⟨⟨(0, 1), by decide +kernel⟩⟩

lemma singletonOrbit_card : Fintype.card SingletonOrbit = 12 := by decide +kernel

lemma singletonOrbit_sum_heightEdge :
    (∑ z : SingletonOrbit, (sampleHeight (z : Vertex 4) seed -
      sampleHeight (z : Vertex 4) (eastFace seed))) = 2 := by decide +kernel

/-- The charged conditional mean of the actual band value. -/
theorem expect_band_value_singletonOrbit :
    (𝔼 z : SingletonOrbit, actualBand.value seed (sampleEnv z.1)) = 1 / 6 := by
  rw [Fintype.expect_eq_sum_div_card, singletonOrbit_card]
  have hsumR : (∑ z : SingletonOrbit,
      (((sampleHeight (z : Vertex 4) seed -
        sampleHeight (z : Vertex 4) (eastFace seed)) : ℤ) : ℝ)) = 2 := by
    exact_mod_cast singletonOrbit_sum_heightEdge
  calc
    (∑ z : SingletonOrbit, actualBand.value seed (sampleEnv z.1)) / (12 : ℝ) =
        (∑ z : SingletonOrbit, (((sampleHeight (z : Vertex 4) seed -
          sampleHeight (z : Vertex 4) (eastFace seed)) : ℤ) : ℝ)) / (12 : ℝ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro z hz
      rw [value_sampleEnv_eq_heightEdge, if_neg z.2]
    _ = 1 / 6 := by rw [hsumR]; norm_num

/-- The positive charged sign has exact conditional mass `7/12`. -/
theorem expect_band_value_eq_one_singletonOrbit :
    (𝔼 z : SingletonOrbit,
      if actualBand.value seed (sampleEnv z.1) = 1 then (1 : ℝ) else 0) = 7 / 12 := by
  rw [Fintype.expect_eq_sum_div_card, singletonOrbit_card]
  have hsumZ : (∑ z : SingletonOrbit, (if sampleHeight (z : Vertex 4) seed -
      sampleHeight (z : Vertex 4) (eastFace seed) = 1 then 1 else 0)) = 7 := by
    decide +kernel
  have hsumR : (∑ z : SingletonOrbit, (if sampleHeight (z : Vertex 4) seed -
      sampleHeight (z : Vertex 4) (eastFace seed) = 1 then (1 : ℝ) else 0)) = 7 := by
    exact_mod_cast hsumZ
  calc
    (∑ z : SingletonOrbit,
      if actualBand.value seed (sampleEnv z.1) = 1 then (1 : ℝ) else 0) / (12 : ℝ) =
      (∑ z : SingletonOrbit, (if sampleHeight (z : Vertex 4) seed -
        sampleHeight (z : Vertex 4) (eastFace seed) = 1 then (1 : ℝ) else 0)) /
        (12 : ℝ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro z hz
      rw [value_sampleEnv_eq_heightEdge, if_neg z.2]
      norm_cast
    _ = 7 / 12 := by rw [hsumR]

/-- The negative charged sign has exact conditional mass `5/12`. -/
theorem expect_band_value_eq_neg_one_singletonOrbit :
    (𝔼 z : SingletonOrbit,
      if actualBand.value seed (sampleEnv z.1) = -1 then (1 : ℝ) else 0) = 5 / 12 := by
  rw [Fintype.expect_eq_sum_div_card, singletonOrbit_card]
  have hsumZ : (∑ z : SingletonOrbit, (if sampleHeight (z : Vertex 4) seed -
      sampleHeight (z : Vertex 4) (eastFace seed) = -1 then 1 else 0)) = 5 := by
    decide +kernel
  have hsumR : (∑ z : SingletonOrbit, (if sampleHeight (z : Vertex 4) seed -
      sampleHeight (z : Vertex 4) (eastFace seed) = -1 then (1 : ℝ) else 0)) = 5 := by
    exact_mod_cast hsumZ
  calc
    (∑ z : SingletonOrbit,
      if actualBand.value seed (sampleEnv z.1) = -1 then (1 : ℝ) else 0) / (12 : ℝ) =
      (∑ z : SingletonOrbit, (if sampleHeight (z : Vertex 4) seed -
        sampleHeight (z : Vertex 4) (eastFace seed) = -1 then (1 : ℝ) else 0)) /
        (12 : ℝ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro z hz
      rw [value_sampleEnv_eq_heightEdge, if_neg z.2]
      norm_cast
    _ = 5 / 12 := by rw [hsumR]

/-- Every charged band value really is one of the two observed signs. -/
theorem band_value_eq_one_or_neg_one_of_not_nonSingleton {z : Vertex 4}
    (hz : ¬ nonSingleton z) :
    actualBand.value seed (sampleEnv z) = 1 ∨
      actualBand.value seed (sampleEnv z) = -1 := by
  rw [← sq_eq_one_iff]
  exact value_sq_of_not_nonSingleton hz

/-- The charged conditional second moment is one. -/
theorem expect_band_value_sq_singletonOrbit :
    (𝔼 z : SingletonOrbit, (actualBand.value seed (sampleEnv z.1)) ^ 2) = 1 := by
  calc
    _ = 𝔼 _z : SingletonOrbit, (1 : ℝ) := by
      apply Finset.expect_congr rfl
      intro z hz
      exact value_sq_of_not_nonSingleton z.2
    _ = 1 := Fintype.expect_const _

/-- Sign asymmetry leaves a strictly positive conditional centred moment. -/
theorem expect_centered_band_value_sq_singletonOrbit :
    (𝔼 z : SingletonOrbit,
      (actualBand.value seed (sampleEnv z.1) - 1 / 6) ^ 2) = 35 / 36 := by
  have hexpand (z : SingletonOrbit) :
      (actualBand.value seed (sampleEnv z.1) - 1 / 6) ^ 2 =
        (actualBand.value seed (sampleEnv z.1)) ^ 2 -
          2 * (1 / 6) * actualBand.value seed (sampleEnv z.1) + (1 / 6) ^ 2 := by
    ring
  simp_rw [hexpand]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.mul_expect, Fintype.expect_const,
    expect_band_value_sq_singletonOrbit, expect_band_value_singletonOrbit]
  norm_num

lemma sum_orbit_heightEdge :
    (∑ z : Vertex 4, (if nonSingleton z then 0 else
      sampleHeight z seed - sampleHeight z (eastFace seed))) = 2 := by decide +kernel

/-- The actual charged event has mass `12/16 = 3/4`. -/
theorem expect_isActiveAt_seed_orbit :
    (𝔼 z : Vertex 4,
      if actualBand.IsActiveAt () seed (sampleEnv z) then (1 : ℝ) else 0) = 3 / 4 := by
  rw [Fintype.expect_eq_sum_div_card]
  have hsumZ : (∑ z : Vertex 4, if nonSingleton z then 0 else 1) = 12 := by
    decide +kernel
  have hsumR : (∑ z : Vertex 4, if nonSingleton z then (0 : ℝ) else 1) = 12 := by
    exact_mod_cast hsumZ
  have heq : (fun z : Vertex 4 =>
      if actualBand.IsActiveAt () seed (sampleEnv z) then (1 : ℝ) else 0) =
      (fun z => if nonSingleton z then 0 else 1) := by
    funext z
    by_cases hz : nonSingleton z
    · have ha := (isActiveAt_seed_iff_not_nonSingleton z).not.mpr (not_not_intro hz)
      simp [hz, ha]
    · have ha := (isActiveAt_seed_iff_not_nonSingleton z).mpr hz
      simp [hz, ha]
  rw [heq, hsumR]
  norm_num

/-- The literal signed band is not centered on the original finite-orbit law. -/
theorem integral_band_value_eq_one_eight :
    ∫ ω, actualBand.value seed ω ∂model.π = 1 / 8 := by
  change ∫ ω, actualBand.value seed ω ∂orbitMeasure = 1 / 8
  have hm : AEStronglyMeasurable (fun ω : Environment => actualBand.value seed ω)
      orbitMeasure := (actualBand.measurable_value seed).aestronglyMeasurable
  rw [orbitMeasure, integral_map measurable_sampleEnv.aemeasurable hm]
  unfold orbitUniform
  rw [integral_uniformPmfMeasure]
  simp_rw [value_sampleEnv_eq_heightEdge]
  have hsumR : (∑ z : Vertex 4, (if nonSingleton z then (0 : ℝ) else
      (((sampleHeight z seed - sampleHeight z (eastFace seed)) : ℤ) : ℝ))) = 2 := by
    exact_mod_cast sum_orbit_heightEdge
  rw [hsumR]
  norm_num

/-- Consequently the original law cannot feed reversal-based band cancellation. -/
theorem not_measurePreserving_reverse_model :
    ¬ MeasurePreserving SquareIce.reverse model.π model.π := by
  intro hrev
  have hz : ∫ ω, actualBand.value seed ω ∂model.π = 0 := by
    apply CelisoSignSymmetry.integral_eq_zero_of_sign InfiniteVolume.reverseEquiv hrev
    intro ω
    rw [show InfiniteVolume.reverseEquiv ω = SquareIce.reverse ω from rfl]
    exact actualBand.value_reverse seed ω
  rw [integral_band_value_eq_one_eight] at hz
  norm_num at hz

end
end SquareIce.FiniteOrbitExample
