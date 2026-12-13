import SquareIce.Components.CellSymmetry.AEFourfoldMeanCellAssembly
import SquareIce.Components.Geometry.OddOpenStepCorners
import SquareIce.Components.FiniteEnergy.FourTorusEnumeration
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
  fin_cases z <;> simp +decide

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
  all_goals
    first
    | rw [oddOpenStep_add_one_one_iff hvodd] at hstep
    | rw [oddOpenStep_sub_one_one_iff hvodd] at hstep
    | rw [oddOpenStep_add_one_neg_one_iff hvodd] at hstep
    | rw [oddOpenStep_sub_one_neg_one_iff hvodd] at hstep
    fin_cases z <;> simp +decide [envelope, seed] at hv ⊢
    all_goals rcases hv with rfl | rfl | rfl | rfl
    all_goals simp +decide at hstep ⊢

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
  fin_cases z <;> simp_all +decide [envelope, seed]

/-- An explicit second component point in each of the four exceptional
translates. -/
lemma exists_ne_mem_of_nonSingleton {z : Vertex 4} (hz : nonSingleton z) :
    ∃ w ∈ complementComponent (sampleHeight z) seed, w ≠ seed := by
  rcases hz with rfl | rfl | rfl | rfl
  · refine ⟨(2, 1), oddOpenStep_connected ?_, by norm_num [seed]⟩
    change OddOpenStep (sampleHeight (0, 0)) seed (seed + (1, 1))
    rw [oddOpenStep_add_one_one_iff odd_seed]
    simp +decide
  · refine ⟨(2, -1), oddOpenStep_connected ?_, by norm_num [seed]⟩
    change OddOpenStep (sampleHeight (1, 1)) seed (seed + (1, -1))
    rw [oddOpenStep_add_one_neg_one_iff odd_seed]
    simp +decide
  · refine ⟨(2, 1), oddOpenStep_connected ?_, by norm_num [seed]⟩
    change OddOpenStep (sampleHeight (1, 3)) seed (seed + (1, 1))
    rw [oddOpenStep_add_one_one_iff odd_seed]
    simp +decide
  · refine ⟨(0, 1), oddOpenStep_connected ?_, by norm_num [seed]⟩
    change OddOpenStep (sampleHeight (2, 0)) seed (seed - (1, -1))
    rw [oddOpenStep_sub_one_neg_one_iff odd_seed]
    simp +decide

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

set_option maxHeartbeats 800000
open scoped BigOperators ENNReal InnerProductSpace Matrix

/-!
## Reflection on the sixteen translates of the defect height

The single nonzero even defect lies on the vertical reflection axis.  Hence
reflection fixes the underlying four-torus height and permutes its sixteen
translates.  The proof below keeps this fact separate from the generic cell
argument; it is not inferred from finite-volume uniform-square-ice counts.
-/

namespace SquareIce.FiniteOrbitExample.AEReflection

open Components ComponentBandBridge ComponentTranslation InfiniteVolume TorusLimit
open Environment Environment.Torus CelisoReflection
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open CrossingFirstMoment.OrbitFiniteEnergy
open CrossingFirstMoment.OrbitFiniteEnergy.FourData
open MeasureTheory ProbabilityTheory
open SquareIce.CelisoReflection.AEObservableResponse

noncomputable section

/-- Normalized heights determine all arrows by their defining difference
relations. -/
lemma environment_eq_of_normalizedHeight_eq {ω η : Environment}
    (h : normalizedHeight ω = normalizedHeight η) : ω = η := by
  apply Environment.ext
  · funext x
    have hω := (normalizedHeight_rep ω x).1
    have hη := (normalizedHeight_rep η x).1
    calc
      ω.omega1 x = normalizedHeight ω x - normalizedHeight ω (x - (0, 1)) := hω
      _ = normalizedHeight η x - normalizedHeight η (x - (0, 1)) := by rw [h]
      _ = η.omega1 x := hη.symm
  · funext x
    have hω := (normalizedHeight_rep ω x).2
    have hη := (normalizedHeight_rep η x).2
    calc
      ω.omega2 x = normalizedHeight ω (x - (1, 0)) - normalizedHeight ω x := hω
      _ = normalizedHeight η (x - (1, 0)) - normalizedHeight η x := by rw [h]
      _ = η.omega2 x := hη.symm

/-- The defect at `(2,0)` is fixed by reflection modulo four. -/
lemma defectData_value_reflect (z : Vertex 4) :
    defectData.value (reflectVertex 4 z) = defectData.value z := by
  fin_cases z <;> decide +kernel

/-- The full periodic defect height is fixed by one-axis reflection. -/
lemma defectHeight_reflectPoint (x : Lattice) :
    defectHeight.1.1 (reflectPoint x) = defectHeight.1.1 x := by
  change defectData.value (vertexMod 4 (reflectPoint x)) =
    defectData.value (vertexMod 4 x)
  rw [vertexMod_reflectPoint]
  exact defectData_value_reflect _

/-- Reflection permutes the translated normalized heights, including the
normalization subtraction. -/
lemma sampleHeight_reflect (z : Vertex 4) (x : Lattice) :
    sampleHeight (reflectVertex 4 z) x = sampleHeight z (reflectPoint x) := by
  unfold sampleHeight translatedHeight
  have hmod₁ : vertexMod 4 (x + planeRepresentative (reflectVertex 4 z)) =
      vertexMod 4 (x + reflectPoint (planeRepresentative z)) := by
    rw [vertexMod_add, vertexMod_add, vertexMod_planeRepresentative,
      vertexMod_reflectPoint, vertexMod_planeRepresentative]
  have hmod₂ : vertexMod 4 (planeRepresentative (reflectVertex 4 z)) =
      vertexMod 4 (reflectPoint (planeRepresentative z)) := by
    rw [vertexMod_planeRepresentative, vertexMod_reflectPoint,
      vertexMod_planeRepresentative]
  rw [torusHeight_apply_of_vertexMod_eq (h := defectHeight) 4 hmod₁,
    torusHeight_apply_of_vertexMod_eq (h := defectHeight) 4 hmod₂]
  have hpoint : reflectPoint (reflectPoint x + planeRepresentative z) =
      x + reflectPoint (planeRepresentative z) := by
    apply Prod.ext <;> simp [reflectPoint, add_comm]
  calc
    defectHeight.1.1 (x + reflectPoint (planeRepresentative z)) -
        defectHeight.1.1 (reflectPoint (planeRepresentative z)) =
      defectHeight.1.1 (reflectPoint (reflectPoint x + planeRepresentative z)) -
        defectHeight.1.1 (reflectPoint (planeRepresentative z)) := by rw [hpoint]
    _ = defectHeight.1.1 (reflectPoint x + planeRepresentative z) -
        defectHeight.1.1 (planeRepresentative z) := by
      rw [defectHeight_reflectPoint, defectHeight_reflectPoint]

/-- The actual sampled normalized heights have the same reflection law. -/
lemma normalizedHeight_sampleEnv_reflect (z : Vertex 4) (x : Lattice) :
    normalizedHeight (reflectEnvironment (sampleEnv z)) x =
      normalizedHeight (sampleEnv (reflectVertex 4 z)) x := by
  rw [normalizedHeight_reflectEnvironment, normalizedHeight_sampleEnv,
    normalizedHeight_sampleEnv, sampleHeight_reflect]

/-- Reflection literally permutes the sixteen actual environments. -/
theorem reflect_sampleEnv (z : Vertex 4) :
    reflectEnvironment (sampleEnv z) = sampleEnv (reflectVertex 4 z) := by
  apply environment_eq_of_normalizedHeight_eq
  funext x
  exact normalizedHeight_sampleEnv_reflect z x

/-- The finite-orbit law is invariant under the oriented one-axis reflection. -/
theorem orbitMeasure_map_reflect :
    Measure.map reflectEnvironment orbitMeasure = orbitMeasure := by
  unfold orbitMeasure
  rw [Measure.map_map measurable_reflectEnvironment measurable_sampleEnv]
  simp only [Function.comp_def]
  simp_rw [reflect_sampleEnv]
  calc
    Measure.map (fun z => sampleEnv (reflectVertex 4 z)) orbitUniform =
        Measure.map sampleEnv (Measure.map (reflectVertex 4) orbitUniform) := by
      rw [Measure.map_map measurable_sampleEnv Measurable.of_discrete]
      rfl
    _ = Measure.map sampleEnv orbitUniform := by
      let e : Vertex 4 ≃ Vertex 4 :=
        { toFun := reflectVertex 4
          invFun := reflectVertex 4
          left_inv := reflectVertex_involutive 4
          right_inv := reflectVertex_involutive 4 }
      exact congrArg (Measure.map sampleEnv) (uniformPmfMeasure_map_equiv e)

/-- Reflection invariance as a `MeasurePreserving` field on the supplied model. -/
theorem measurePreserving_reflect_model :
    MeasurePreserving reflectEnvironment model.π model.π :=
  ⟨measurable_reflectEnvironment, orbitMeasure_map_reflect⟩

/-- The genuine Unit-indexed AE band has zero pp off-diagonal response after
averaging the original and reflected observables.  Both checkerboard phases,
all square sizes and all positive cell weights are included. -/
theorem actualBand_reflectionMean_pp01_zero
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    reflectionMean model.π (phaseObservable actualBand σ) hN ν hν
      (pair e0 0) (pair e1 0) = 0 :=
  reflectionMean_pp01_zero _ measurePreserving_reflect_model hN ν hν

/-- The corresponding exact qq off-diagonal cancellation on the same genuine
finite-orbit AE instance. -/
theorem actualBand_reflectionMean_qq01_zero
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    reflectionMean model.π (phaseObservable actualBand σ) hN ν hν
      (pair 0 e0) (pair 0 e1) = 0 :=
  reflectionMean_qq01_zero _ measurePreserving_reflect_model hN ν hν

/-- The reverse pp off-diagonal entry on the actual AE instance. -/
theorem actualBand_reflectionMean_pp10_zero
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    reflectionMean model.π (phaseObservable actualBand σ) hN ν hν
      (pair e1 0) (pair e0 0) = 0 :=
  reflectionMean_pp10_zero _ measurePreserving_reflect_model hN ν hν

/-- The reverse qq off-diagonal entry on the actual AE instance. -/
theorem actualBand_reflectionMean_qq10_zero
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    reflectionMean model.π (phaseObservable actualBand σ) hN ν hν
      (pair 0 e1) (pair 0 e0) = 0 :=
  reflectionMean_qq10_zero _ measurePreserving_reflect_model hN ν hν

end
end SquareIce.FiniteOrbitExample.AEReflection

namespace SquareIce.CelisoTranspose.DihedralObservable

open InfiniteVolume _root_.SquareIce.CelisoTranspose.ComponentBandBridge Components TorusLimit
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open CrossingFirstMoment.OrbitFiniteEnergy CrossingFirstMoment.OrbitFiniteEnergy.FourData
open Environment.Torus
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoTranspose.BandResponse
open SquareIce.CelisoReflection.GridTranspose

noncomputable section

/-- The concrete full dihedral augmentation of the genuine sixteen-sample
Unit-orbit law. -/
noncomputable def finiteOrbitDihedralLaw : Measure Environment :=
  dihedralAverage FiniteOrbitExample.model.π

instance finiteOrbitDihedralLaw_isProbability : IsProbabilityMeasure finiteOrbitDihedralLaw := by
  unfold finiteOrbitDihedralLaw
  infer_instance

/-- Concrete scalar pp block for the genuine AE band on the fully augmented
law, for every checkerboard phase, square size, and positive cell weight. -/
theorem actualBand_dihedral_ppMatrix_eq_scalar
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    ppObservableOrbitMatrix finiteOrbitDihedralLaw
      (phaseObservable FiniteOrbitExample.actualBand σ) hN ν hν =
    ppObservableOrbitMatrix finiteOrbitDihedralLaw
      (phaseObservable FiniteOrbitExample.actualBand σ) hN ν hν 0 0 •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  exact ppObservableOrbitMatrix_eq_scalar _
    (measurePreserving_reflect_dihedralAverage _)
    (measurePreserving_transpose_dihedralAverage _) hN ν hν

/-- Concrete scalar qq block on the same augmented law. -/
theorem actualBand_dihedral_qqMatrix_eq_scalar
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    qqObservableOrbitMatrix finiteOrbitDihedralLaw
      (phaseObservable FiniteOrbitExample.actualBand σ) hN ν hν =
    qqObservableOrbitMatrix finiteOrbitDihedralLaw
      (phaseObservable FiniteOrbitExample.actualBand σ) hN ν hν 0 0 •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  exact qqObservableOrbitMatrix_eq_scalar _
    (measurePreserving_reflect_dihedralAverage _)
    (measurePreserving_transpose_dihedralAverage _) hN ν hν

/-- Exact pointwise obstruction to identifying the transposed zero translate
with any original sixteen-sample environment. -/
theorem transpose_sampleEnv_zero_not_mem_range :
    transposeEnvironment (FiniteOrbitExample.sampleEnv 0) ∉
      Set.range FiniteOrbitExample.sampleEnv := by
  open FiniteOrbitExample in
    rintro ⟨w, hw⟩
  have hn : FiniteOrbitExample.sampleHeight w =
      fun x => -FiniteOrbitExample.sampleHeight 0 (swapPoint x) := by
    calc
      FiniteOrbitExample.sampleHeight w =
          normalizedHeight (FiniteOrbitExample.sampleEnv w) :=
        (FiniteOrbitExample.normalizedHeight_sampleEnv w).symm
      _ = normalizedHeight (transposeEnvironment (FiniteOrbitExample.sampleEnv 0)) :=
        congrArg normalizedHeight hw
      _ = _ := by
        funext x
        rw [CelisoSymmetry.normalizedHeight_transpose,
          FiniteOrbitExample.normalizedHeight_sampleEnv]
  have h02 := congrFun hn (0, 2)
  have h20 := congrFun hn (2, 0)
  fin_cases w <;> simp +decide at h02 h20

end
end SquareIce.CelisoTranspose.DihedralObservable

namespace SquareIce.CelisoDuality.AEFourfoldMeanCell

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoTranspose.DihedralObservable
open TorusLimit

noncomputable section

/-- The concrete law is invariant under all three native involutions. -/
noncomputable def finiteOrbitSymmetricLaw : Measure Environment :=
  reversalAverage finiteOrbitDihedralLaw

instance finiteOrbitSymmetricLaw_isProbability :
    IsProbabilityMeasure finiteOrbitSymmetricLaw := by
  unfold finiteOrbitSymmetricLaw
  infer_instance

lemma measurePreserving_reverse_finiteOrbitSymmetricLaw :
    MeasurePreserving SquareIce.reverse finiteOrbitSymmetricLaw
      finiteOrbitSymmetricLaw :=
  measurePreserving_reverse_reversalAverage _

lemma measurePreserving_reflect_finiteOrbitSymmetricLaw :
    MeasurePreserving reflectEnvironment finiteOrbitSymmetricLaw
      finiteOrbitSymmetricLaw := by
  refine ⟨measurable_reflectEnvironment, ?_⟩
  exact map_reversalAverage_of_commute measurable_reflectEnvironment
    reflect_reverse_commute (map_reflect_dihedralAverage _)

lemma measurePreserving_transpose_finiteOrbitSymmetricLaw :
    MeasurePreserving transposeEnvironment finiteOrbitSymmetricLaw
      finiteOrbitSymmetricLaw := by
  refine ⟨measurable_transposeEnvironment, ?_⟩
  exact map_reversalAverage_of_commute measurable_transposeEnvironment
    transpose_reverse_commute (map_transpose_dihedralAverage _)

end
end SquareIce.CelisoDuality.AEFourfoldMeanCell
