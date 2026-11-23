import SquareIce.Components.SingletonComponent
import SquareIce.Components.OddOpenStepCorners
import SquareIce.Components.FourTorusEnumeration
import SquareIce.Components.ComponentTranslation
import SquareIce.TorusLimit.FiniteExpectation
import SquareIce.Components.AlmostEverywhereActualBand
import SquareIce.TorusLimit.ActualComponentPotentialValues

/-!
# A nondegenerate almost-everywhere actual band on a finite torus orbit

One even-face defect on the four-torus gives sixteen translated actual
zero-winding square-ice environments.  At the marked odd face `(1,0)`, every
lifted component is finite: four translates have a four-point closed
component and the other twelve have singleton components.  The law is the
uniform law on the literal translation orbit, not an independent sign model.
The strict band `(1/2,1]` retains exactly the twelve singleton cases.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce
namespace FiniteOrbitExample

open Components ComponentBandBridge ComponentTranslation InfiniteVolume TorusLimit Environment Environment.Torus
open CrossingFirstMoment.OrbitFiniteEnergy
open CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

/-- The only nonzero defect is `e20 = -2`; every odd value is `-1`. -/
def defectData : FourData where
  o10 := -1; o30 := -1; o01 := -1; o21 := -1
  o03 := -1; o23 := -1; o12 := -1; o32 := -1
  e00 := 0; e20 := -2; e02 := 0; e22 := 0
  e11 := 0; e31 := 0; e13 := 0; e33 := 0

lemma defectData_valid : Valid defectData := by
  apply valid_of_allCenters
  norm_num [AllCentersValid, centerValid, defectData]

/-- An actual normalized periodic four-torus height. -/
def defectHeight : TorusHeight 4 := height defectData defectData_valid

/-- The marked odd face. -/
def seed : Lattice := (1, 0)

lemma odd_seed : OddFace seed := by
  change Odd ((1 : ℤ) + 0)
  norm_num

/-- The actual environment obtained by translating the defect torus. -/
def sampleEnv (z : Vertex 4) : Environment :=
  periodicLift (z +ᵥ torusHeightIceEnvironment 4 defectHeight)

/-- The normalized height in the corresponding translated environment. -/
def sampleHeight (z : Vertex 4) : Lattice → ℤ :=
  translatedHeight defectHeight.1.1 (planeRepresentative z)

lemma sampleEnv_eq_translate (z : Vertex 4) :
    sampleEnv z = translate (planeRepresentative z)
      (torusHeightEnvironment defectHeight) := by
  rw [sampleEnv, ← torusHeightEnvironment_eq_periodicLift]
  rw [← periodicLift_translate]
  simp

lemma normalizedHeight_sampleEnv (z : Vertex 4) :
    normalizedHeight (sampleEnv z) = sampleHeight z := by
  rw [sampleEnv_eq_translate, normalizedHeight_translate_as_translatedHeight,
    normalizedHeight_torusHeightEnvironment]
  rfl

/-- The four translates for which the marked component is not a singleton. -/
def nonSingleton (z : Vertex 4) : Prop :=
  z = (0, 0) ∨ z = (1, 1) ∨ z = (1, 3) ∨ z = (2, 0)

instance (z : Vertex 4) : Decidable (nonSingleton z) := by
  unfold nonSingleton
  infer_instance

/-- A proved closed finite envelope, rather than a truncation of the actual
component. -/
def envelope (z : Vertex 4) : Finset Lattice :=
  if z = (0, 0) then {(1, 0), (2, -1), (2, 1), (3, 0)}
  else if z = (1, 1) then {(0, -1), (1, -2), (1, 0), (2, -1)}
  else if z = (1, 3) then {(0, 1), (1, 0), (1, 2), (2, 1)}
  else if z = (2, 0) then {(-1, 0), (0, -1), (0, 1), (1, 0)}
  else {seed}

lemma seed_mem_envelope (z : Vertex 4) : seed ∈ envelope z := by
  fin_cases z <;> simp +decide [envelope, seed]

/-- Closed envelopes contain every point reachable by an actual open-step
path. -/
lemma complement_subset_of_closed {h : Lattice → ℤ} {s : Finset Lattice}
    {r : Lattice} (hr : r ∈ s)
    (hclosed : ∀ v ∈ s, ∀ w, OddOpenStep h v w → w ∈ s) :
    complementComponent h r ⊆ s := by
  have aux : ∀ {x y : Lattice}, Relation.EqvGen (OddOpenStep h) x y →
      (x ∈ s ↔ y ∈ s) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
        by_cases hx : x ∈ s
        · have hy := hclosed x hx y hxy
          simp [hx, hy]
        · have hy : y ∉ s := fun hy =>
            hx (hclosed y hy x (oddOpenStep_symm hxy))
          simp [hx, hy]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ihxy ihyz => exact ihxy.trans ihyz
  intro w hw
  exact (aux hw).mp hr

lemma complementComponent_sampleHeight_subset (z : Vertex 4) :
    complementComponent (sampleHeight z) seed ⊆ envelope z := by
  apply complement_subset_of_closed (seed_mem_envelope z)
  intro v hv w hstep
  have hvodd := hstep.2.1
  rcases hstep.1 with rfl | rfl | rfl | rfl
  · rw [oddOpenStep_add_one_one_iff hvodd] at hstep
    fin_cases z <;> simp +decide [envelope, seed] at hv ⊢
    all_goals rcases hv with rfl | rfl | rfl | rfl
    all_goals simp +decide [sampleHeight, translatedHeight, defectHeight, height,
      preHeight, defectData, value, vertexMod, planeRepresentative,
      evenSpin, signPow, seed] at hstep ⊢
  · rw [oddOpenStep_sub_one_one_iff hvodd] at hstep
    fin_cases z <;> simp +decide [envelope, seed] at hv ⊢
    all_goals rcases hv with rfl | rfl | rfl | rfl
    all_goals simp +decide [sampleHeight, translatedHeight, defectHeight, height,
      preHeight, defectData, value, vertexMod, planeRepresentative,
      evenSpin, signPow, seed] at hstep ⊢
  · rw [oddOpenStep_add_one_neg_one_iff hvodd] at hstep
    fin_cases z <;> simp +decide [envelope, seed] at hv ⊢
    all_goals rcases hv with rfl | rfl | rfl | rfl
    all_goals simp +decide [sampleHeight, translatedHeight, defectHeight, height,
      preHeight, defectData, value, vertexMod, planeRepresentative,
      evenSpin, signPow, seed] at hstep ⊢
  · rw [oddOpenStep_sub_one_neg_one_iff hvodd] at hstep
    fin_cases z <;> simp +decide [envelope, seed] at hv ⊢
    all_goals rcases hv with rfl | rfl | rfl | rfl
    all_goals simp +decide [sampleHeight, translatedHeight, defectHeight, height,
      preHeight, defectData, value, vertexMod, planeRepresentative,
      evenSpin, signPow, seed] at hstep ⊢

/-- Every marked component in the orbit is genuinely finite. -/
theorem finiteComponent_sampleHeight (z : Vertex 4) :
    (complementComponent (sampleHeight z) seed).Finite :=
  (envelope z).finite_toSet.subset (complementComponent_sampleHeight_subset z)

lemma component_eq_singleton_of_not_nonSingleton {z : Vertex 4}
    (hz : ¬ nonSingleton z) : complementComponent (sampleHeight z) seed = {seed} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨seed_mem_complementComponent _ _, ?_⟩
  intro w hw
  have hw' := complementComponent_sampleHeight_subset z hw
  fin_cases z <;> simp_all +decide [nonSingleton, envelope, seed]

/-- An explicit second component point in each of the four exceptional
translates. -/
lemma exists_ne_mem_of_nonSingleton {z : Vertex 4} (hz : nonSingleton z) :
    ∃ w ∈ complementComponent (sampleHeight z) seed, w ≠ seed := by
  rcases hz with rfl | rfl | rfl | rfl
  · refine ⟨(2, 1), oddOpenStep_connected ?_, by norm_num [seed]⟩
    change OddOpenStep (sampleHeight (0, 0)) seed (seed + (1, 1))
    rw [oddOpenStep_add_one_one_iff odd_seed]
    simp +decide [sampleHeight, translatedHeight, defectHeight, height,
      preHeight, defectData, value, vertexMod, planeRepresentative,
      evenSpin, signPow, seed]
  · refine ⟨(2, -1), oddOpenStep_connected ?_, by norm_num [seed]⟩
    change OddOpenStep (sampleHeight (1, 1)) seed (seed + (1, -1))
    rw [oddOpenStep_add_one_neg_one_iff odd_seed]
    simp +decide [sampleHeight, translatedHeight, defectHeight, height,
      preHeight, defectData, value, vertexMod, planeRepresentative,
      evenSpin, signPow, seed]
  · refine ⟨(2, 1), oddOpenStep_connected ?_, by norm_num [seed]⟩
    change OddOpenStep (sampleHeight (1, 3)) seed (seed + (1, 1))
    rw [oddOpenStep_add_one_one_iff odd_seed]
    simp +decide [sampleHeight, translatedHeight, defectHeight, height,
      preHeight, defectData, value, vertexMod, planeRepresentative,
      evenSpin, signPow, seed]
  · refine ⟨(0, 1), oddOpenStep_connected ?_, by norm_num [seed]⟩
    change OddOpenStep (sampleHeight (2, 0)) seed (seed - (1, -1))
    rw [oddOpenStep_sub_one_neg_one_iff odd_seed]
    simp +decide [sampleHeight, translatedHeight, defectHeight, height,
      preHeight, defectData, value, vertexMod, planeRepresentative,
      evenSpin, signPow, seed]

/-- The finite group law used for the translation orbit. -/
noncomputable def orbitUniform : Measure (Vertex 4) :=
  (PMF.uniformOfFintype _).toMeasure

instance orbitUniform_isProbability : IsProbabilityMeasure orbitUniform := by
  unfold orbitUniform
  infer_instance

lemma measurable_sampleEnv : Measurable sampleEnv :=
  (measurable_periodicLift 4).comp Measurable.of_discrete

/-- The actual pushforward law of the torus translation orbit. -/
noncomputable def orbitMeasure : Measure Environment :=
  Measure.map sampleEnv orbitUniform

instance orbitMeasure_isProbability : IsProbabilityMeasure orbitMeasure :=
  Measure.isProbabilityMeasure_map measurable_sampleEnv.aemeasurable

lemma orbitMeasure_map_translate (w : Lattice) :
    Measure.map (translate w) orbitMeasure = orbitMeasure := by
  have hpoint (z : Vertex 4) :
      translate w (sampleEnv z) = sampleEnv (vertexMod 4 w + z) := by
    simpa only [sampleEnv, add_vadd] using
      (periodicLift_translate 4 (z +ᵥ torusHeightIceEnvironment 4 defectHeight) w).symm
  unfold orbitMeasure
  rw [Measure.map_map (InfiniteVolume.measurable_translate w) measurable_sampleEnv]
  simp only [Function.comp_def, hpoint]
  calc
    Measure.map (fun z => sampleEnv (vertexMod 4 w + z)) orbitUniform =
        Measure.map sampleEnv
          (Measure.map (fun z => vertexMod 4 w + z) orbitUniform) := by
      rw [Measure.map_map measurable_sampleEnv Measurable.of_discrete]
      rfl
    _ = Measure.map sampleEnv orbitUniform := by
      let e : Vertex 4 ≃ Vertex 4 :=
        { toFun := fun z => vertexMod 4 w + z
          invFun := fun z => -(vertexMod 4 w) + z
          left_inv := by intro z; dsimp; simp
          right_inv := by intro z; dsimp; simp }
      exact congrArg (Measure.map sampleEnv) (uniformPmfMeasure_map_equiv e)

/-- A concrete stationary full-plane model, with no unproved Gibbs input. -/
noncomputable def model : StationaryModel where
  π := orbitMeasure
  probability := orbitMeasure_isProbability
  stationary w := ⟨InfiniteVolume.measurable_translate w, orbitMeasure_map_translate w⟩

/-- The literal marked almost-everywhere actual band data on that model. -/
noncomputable def actualBand : ComponentBandBridge.AEActualBandData model Unit where
  seed := fun _ => seed
  oddSeed := fun _ => odd_seed
  seed_injective := fun _ _ _ => Subsingleton.elim _ _
  scale := 1 / 2
  finiteComponent_ae := by
    intro i
    change ∀ᵐ ω ∂orbitMeasure, FiniteComponentAt seed ω
    rw [orbitMeasure, ae_map_iff measurable_sampleEnv.aemeasurable
      (measurableSet_finiteComponentAt seed)]
    exact ae_of_all _ (fun z => by
      change (complementComponent (normalizedHeight (sampleEnv z)) seed).Finite
      rw [normalizedHeight_sampleEnv]
      exact finiteComponent_sampleHeight z)

@[simp] lemma actualBand_seed : actualBand.seed () = seed := rfl
@[simp] lemma actualBand_scale : actualBand.scale = 1 / 2 := rfl

theorem component_finite_sampleEnv (z : Vertex 4) :
    FiniteComponentAt seed (sampleEnv z) := by
  change (complementComponent (normalizedHeight (sampleEnv z)) seed).Finite
  rw [normalizedHeight_sampleEnv]
  exact finiteComponent_sampleHeight z

lemma value_sq_of_not_nonSingleton {z : Vertex 4} (hz : ¬ nonSingleton z) :
    (actualBand.value seed (sampleEnv z)) ^ 2 = 1 := by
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
  have hactive : actualBand.IsActiveAt () seed (sampleEnv z) := by
    refine ⟨hC, hp, ?_, ?_⟩
    · change (1 / 2 : ℝ) < dualRadius (normalizedHeight (sampleEnv z)) seed hC
      rw [hr]
      norm_num
    · change dualRadius (normalizedHeight (sampleEnv z)) seed hC ≤ 2 * (1 / 2 : ℝ)
      rw [hr]
      norm_num
  rw [ComponentBandBridge.AEActualBandData.value_unit_eq_of_active actualBand
    seed (sampleEnv z) hactive]
  simp only [actualBand_seed]
  rw [componentPotentialOrZero_of_finite hC]
  rcases oddSpin_eq_or (normalizedHeight (sampleEnv z)) seed with hs | hs <;>
    rcases componentPotential_seed_eq_one_or_neg_one
      (normalizedHeight (sampleEnv z)) odd_seed hC with hpv | hpv <;>
    simp [hs, hpv]

lemma value_eq_zero_of_nonSingleton {z : Vertex 4} (hz : nonSingleton z) :
    actualBand.value seed (sampleEnv z) = 0 := by
  obtain ⟨w, hw, hne⟩ := exists_ne_mem_of_nonSingleton hz
  let hC := component_finite_sampleEnv z
  have hr : 1 < dualRadius (normalizedHeight (sampleEnv z)) seed hC := by
    apply SingletonComponent.one_lt_dualRadius_of_mem_ne odd_seed hC
    · rwa [normalizedHeight_sampleEnv]
    · exact hne
  have hnot : ¬ actualBand.IsActiveAt () seed (sampleEnv z) := by
    rintro ⟨hC', hp, hlow, hupp⟩
    change dualRadius (normalizedHeight (sampleEnv z)) seed hC' ≤ 2 * (1 / 2 : ℝ) at hupp
    have hr' : 1 < dualRadius (normalizedHeight (sampleEnv z)) seed hC' := by
      apply SingletonComponent.one_lt_dualRadius_of_mem_ne odd_seed hC'
      · rwa [normalizedHeight_sampleEnv]
      · exact hne
    norm_num at hupp
    linarith
  have hempty : actualBand.components seed (sampleEnv z) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    apply hnot
    exact actualBand.mem_components.mp hi
  rw [ComponentBandBridge.AEActualBandData.value, hempty]
  simp

lemma value_sq_sampleEnv (z : Vertex 4) :
    (actualBand.value seed (sampleEnv z)) ^ 2 =
      if nonSingleton z then 0 else 1 := by
  by_cases hz : nonSingleton z
  · rw [if_pos hz, value_eq_zero_of_nonSingleton hz]
    norm_num
  · rw [if_neg hz]
    exact value_sq_of_not_nonSingleton hz

/-- **Exact band second moment.**  The strict same-scale band is active on
exactly twelve of the sixteen actual torus translations. -/
theorem integral_band_value_sq : ∫ ω, (actualBand.value seed ω) ^ 2 ∂model.π =
    3 / 4 := by
  change ∫ ω, (actualBand.value seed ω) ^ 2 ∂orbitMeasure = 3 / 4
  have hm : AEStronglyMeasurable (fun ω : Environment =>
      (actualBand.value seed ω) ^ 2) orbitMeasure :=
    ((actualBand.measurable_value seed).pow_const 2).aestronglyMeasurable
  rw [orbitMeasure, integral_map measurable_sampleEnv.aemeasurable hm]
  unfold orbitUniform
  rw [integral_uniformPmfMeasure]
  simp_rw [value_sq_sampleEnv]
  have hcount : (∑ z : Vertex 4, if nonSingleton z then 0 else 1) = (12 : ℕ) := by
    decide +kernel
  norm_cast at hcount ⊢
  rw [hcount]
  norm_num

end
end FiniteOrbitExample
end SquareIce
