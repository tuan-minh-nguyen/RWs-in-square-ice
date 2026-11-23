import SquareIce.Components.ActualFiniteOrbitBand
import SquareIce.Components.AEPhaseCellReversal
import SquareIce.Components.ZeroEvenCellLaw
import SquareIce.Analysis.CellIsotropicFiniteTrial

/-!
# Exact original-cell anisotropy on the genuine sixteen-sample band

At phase zero and the seed-anchored `2 × 2` cell, the twelve singleton samples
of the genuine Unit-indexed finite-orbit AE band have a signed corner stream.
The other four samples have zero stream.  Their zero-stream coarse operator is
the base diagonal operator, not the zero operator.  Consequently each original
within-block entry is exactly one quarter of the base entry plus three quarters
of the corner entry.  In particular the original pp and qq off-diagonal entries
are nonzero, although the environment law is the one used in the reflection
module.  This is an original-cell calculation, not a reflection-average claim.
-/

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.FiniteOrbitExample.OriginalCell

open Components ComponentBandBridge ComponentTranslation InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial
open Environment Environment.Torus CelisoReflection
open CrossingFirstMoment.OrbitFiniteEnergy
open CrossingFirstMoment.OrbitFiniteEnergy.FourData
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.CelisoCorner FiniteCell.CellIsotropy
open SquareIce.CelisoReversal.AEPhaseResponse

noncomputable section

/-- Every exceptional sample has zero band value at every face, not just at the
marked seed: its only component is too large for the strict scale band. -/
lemma value_eq_zero_of_nonSingleton_at {z : Vertex 4} (hz : nonSingleton z)
    (x : Lattice) : actualBand.value x (sampleEnv z) = 0 := by
  obtain ⟨w, hw, hne⟩ := exists_ne_mem_of_nonSingleton hz
  have hnot : ¬ actualBand.IsActiveAt () x (sampleEnv z) := by
    rintro ⟨hC', hp, hlow, hupp⟩
    change dualRadius (normalizedHeight (sampleEnv z)) seed hC' ≤
      2 * (1 / 2 : ℝ) at hupp
    have hr' : 1 < dualRadius (normalizedHeight (sampleEnv z)) seed hC' := by
      apply SingletonComponent.one_lt_dualRadius_of_mem_ne odd_seed hC'
      · rwa [normalizedHeight_sampleEnv]
      · exact hne
    norm_num at hupp
    linarith
  have hempty : actualBand.components x (sampleEnv z) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    apply hnot
    exact actualBand.mem_components.mp hi
  rw [AEActualBandData.value, hempty]
  simp

/-- The exact signed seed potential on a sample.  No sign distribution is
assumed; only its square will be used in the pp/qq response. -/
noncomputable def sampleSign (z : Vertex 4) : ℝ :=
  (oddSpin (normalizedHeight (sampleEnv z)) seed : ℝ) *
    (componentPotential (normalizedHeight (sampleEnv z)) seed
      (component_finite_sampleEnv z) seed : ℝ)

lemma sampleSign_eq_or (z : Vertex 4) : sampleSign z = 1 ∨ sampleSign z = -1 := by
  unfold sampleSign
  rcases oddSpin_eq_or (normalizedHeight (sampleEnv z)) seed with hs | hs <;>
    rcases componentPotential_seed_eq_one_or_neg_one
      (normalizedHeight (sampleEnv z)) odd_seed (component_finite_sampleEnv z) with hp | hp <;>
    simp [hs, hp]

/-- On a singleton sample the literal band value is the signed indicator of
its marked component. -/
lemma value_of_not_nonSingleton {z : Vertex 4} (hz : ¬ nonSingleton z)
    (x : Lattice) : actualBand.value x (sampleEnv z) =
      sampleSign z * (zeroEvenPotential seed x : ℝ) := by
  let hC := component_finite_sampleEnv z
  have hcomp : complementComponent (normalizedHeight (sampleEnv z)) seed = {seed} := by
    rw [normalizedHeight_sampleEnv]
    exact component_eq_singleton_of_not_nonSingleton hz
  by_cases hx : x = seed
  · subst x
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
    rw [AEActualBandData.value_unit_eq_of_active actualBand seed (sampleEnv z) hactive]
    simp only [actualBand_seed]
    rw [componentPotentialOrZero_of_finite hC]
    simp [sampleSign, zeroEvenPotential]
  · have hpzero : componentPotential (normalizedHeight (sampleEnv z)) seed hC x = 0 := by
      by_contra hp
      have hxmem := mem_dualFill_of_componentPotential_ne_zero hC hp
      rw [SingletonComponent.dualFill_singleton odd_seed hcomp hC] at hxmem
      exact hx (by simpa using hxmem)
    calc
      actualBand.value x (sampleEnv z) = 0 := by
        rw [AEActualBandData.value]
        apply Finset.sum_eq_zero
        intro i hi
        have hiunit : i = () := Subsingleton.elim _ _
        subst i
        simp only [actualBand_seed]
        rw [componentPotentialOrZero_of_finite hC, hpzero]
        simp
      _ = sampleSign z * (zeroEvenPotential seed x : ℝ) := by
        simp [zeroEvenPotential, hx]

/-- All sixteen raw phase-zero values in one piecewise formula. -/
lemma value_sampleEnv (z : Vertex 4) (x : Lattice) :
    actualBand.value x (sampleEnv z) = if nonSingleton z then 0 else
      sampleSign z * (zeroEvenPotential seed x : ℝ) := by
  by_cases hz : nonSingleton z
  · rw [if_pos hz, value_eq_zero_of_nonSingleton_at hz]
  · rw [if_neg hz]
    exact value_of_not_nonSingleton hz x


/-- The literal phase-zero cell data are zero or a signed corner stream at
`ZeroEvenCellLaw.seedOffset`, which anchors the cell at the marked seed. -/
lemma phaseZeroCellData_sampleEnv (z : Vertex 4) :
    phaseCellFaceData actualBand 0 cell22 ZeroEvenCellLaw.seedOffset seed
        (sampleEnv z) =
      if nonSingleton z then (0 : Rect.Face cell22 → ℝ) else
        sampleSign z • cornerHeight := by
  unfold phaseCellFaceData
  have hfun : (fun y => actualBand.phaseValue 0 y (sampleEnv z)) =
      (fun y => if nonSingleton z then 0 else
        sampleSign z * (zeroEvenPotential seed y : ℝ)) := by
    funext y
    rw [AEActualBandData.phaseValue_zero, value_sampleEnv]
  rw [hfun]
  by_cases hz : nonSingleton z
  · simp only [if_pos hz]
    funext f
    rfl
  · simp only [if_neg hz]
    calc
      cellFaceData cell22 ZeroEvenCellLaw.seedOffset seed
          (fun y => sampleSign z * (zeroEvenPotential seed y : ℝ)) =
        sampleSign z • cellFaceData cell22 ZeroEvenCellLaw.seedOffset seed
          (fun y => (zeroEvenPotential seed y : ℝ)) := by rfl
      _ = sampleSign z • cornerHeight := by
        rw [show seed = ZeroEvenCellLaw.seed from rfl, ZeroEvenCellLaw.potentialCellData]

/-- One original-cell entry, evaluated at an indexed member of the actual
translation orbit. -/
def originalEntry (P Q : Datum2) (z : Vertex 4) : ℝ :=
  inner ℝ P (phaseBandCoarse actualBand 0 cell22 1 one_pos
    ZeroEvenCellLaw.seedOffset seed (sampleEnv z) Q)

/-- The original pp block is the base inner product on exceptional samples and
the signed-corner pp response on singleton samples. -/
lemma originalEntry_pp_sampleEnv (p p' : Fin 2 → ℝ) (z : Vertex 4) :
    originalEntry (potentialDatum p) (potentialDatum p') z =
      if nonSingleton z then
        inner ℝ (WithLp.toLp 2 p) (WithLp.toLp 2 p') else
        cornerEntry (potentialDatum p) (potentialDatum p') := by
  unfold originalEntry phaseBandCoarse
  rw [phaseZeroCellData_sampleEnv]
  by_cases hz : nonSingleton z
  · simp only [if_pos hz]
    change inner ℝ (potentialDatum p)
      (coarseOperator 1 one_pos
        (Rect.streamOperator cell22 (fun _ => 0)) (datumConstant cell22)
        (Rect.potZero cell22) (Rect.solZero cell22) (potentialDatum p')) = _
    rw [grid_coarseOperator_zero]
    simp [potentialDatum]
  · simp only [if_neg hz]
    rcases sampleSign_eq_or z with hs | hs
    · rw [hs, one_smul]
      rfl
    · rw [hs, neg_one_smul, FiniteCell.SignSymmetry.Grid.streamOperator_neg]
      exact negCorner_pp p p'

/-- The original qq block has the same sample decomposition. -/
lemma originalEntry_qq_sampleEnv (q q' : Fin 2 → ℝ) (z : Vertex 4) :
    originalEntry (fluxDatum q) (fluxDatum q') z =
      if nonSingleton z then
        inner ℝ (WithLp.toLp 2 q) (WithLp.toLp 2 q') else
        cornerEntry (fluxDatum q) (fluxDatum q') := by
  unfold originalEntry phaseBandCoarse
  rw [phaseZeroCellData_sampleEnv]
  by_cases hz : nonSingleton z
  · simp only [if_pos hz]
    change inner ℝ (fluxDatum q)
      (coarseOperator 1 one_pos
        (Rect.streamOperator cell22 (fun _ => 0)) (datumConstant cell22)
        (Rect.potZero cell22) (Rect.solZero cell22) (fluxDatum q')) = _
    rw [grid_coarseOperator_zero]
    simp [fluxDatum]
  · simp only [if_neg hz]
    rcases sampleSign_eq_or z with hs | hs
    · rw [hs, one_smul]
      rfl
    · rw [hs, neg_one_smul, FiniteCell.SignSymmetry.Grid.streamOperator_neg]
      exact negCorner_qq q q'

/-- The finite range of the actual sample map is measurable. -/
lemma orbitRange_finite : (Set.range sampleEnv).Finite := Set.finite_range _

lemma ae_mem_orbitRange : ∀ᵐ ω ∂orbitMeasure, ω ∈ Set.range sampleEnv := by
  rw [orbitMeasure]
  apply (ae_map_iff measurable_sampleEnv.aemeasurable orbitRange_finite.measurableSet).2
  exact ae_of_all _ (fun z => ⟨z, rfl⟩)

/-- An arbitrary real function patched to zero outside the finite orbit range
is measurable: every one of its nontrivial fibres is a subset of a finite set. -/
lemma measurable_orbitPatch (F : Environment → ℝ) :
    Measurable ((Set.range sampleEnv).piecewise F (fun _ => 0)) := by
  intro s hs
  let R := Set.range sampleEnv
  have hleft : (R ∩ F ⁻¹' s).Finite :=
    orbitRange_finite.subset Set.inter_subset_left
  have heq : R.piecewise F (fun _ => 0) ⁻¹' s =
      (R ∩ F ⁻¹' s) ∪ (if (0 : ℝ) ∈ s then Rᶜ else ∅) := by
    ext ω
    by_cases hω : ω ∈ R <;> by_cases h0 : (0 : ℝ) ∈ s <;>
      simp [Set.piecewise, hω, h0]
  change MeasurableSet (R.piecewise F (fun _ => 0) ⁻¹' s)
  rw [heq]
  apply hleft.measurableSet.union
  split_ifs
  · exact orbitRange_finite.measurableSet.compl
  · exact MeasurableSet.empty

/-- Pushforward through the finite orbit makes every scalar response almost
everywhere strongly measurable, without asserting measurability off the orbit. -/
lemma orbit_aestronglyMeasurable (F : Environment → ℝ) :
    AEStronglyMeasurable F orbitMeasure := by
  let G := (Set.range sampleEnv).piecewise F (fun _ => 0)
  have hG : Measurable G := measurable_orbitPatch F
  have hFG : F =ᵐ[orbitMeasure] G := by
    filter_upwards [ae_mem_orbitRange] with ω hω
    simp [G, hω]
  exact hG.aestronglyMeasurable.congr hFG.symm

/-- Exact sixteen-sample sum with four exceptional and twelve singleton
indices; real values of the two branches are arbitrary. -/
lemma sum_nonSingleton_piecewise (a b : ℝ) :
    (∑ z : Vertex 4, if nonSingleton z then a else b) = 4 * a + 12 * b := by
  have hnon : (∑ z : Vertex 4, if nonSingleton z then 1 else 0) = (4 : ℕ) := by
    decide +kernel
  have hret : (∑ z : Vertex 4, if nonSingleton z then 0 else 1) = (12 : ℕ) := by
    decide +kernel
  have hnonR : (∑ z : Vertex 4, if nonSingleton z then (1 : ℝ) else 0) = 4 := by
    exact_mod_cast hnon
  have hretR : (∑ z : Vertex 4, if nonSingleton z then (0 : ℝ) else 1) = 12 := by
    exact_mod_cast hret
  calc
    (∑ z : Vertex 4, if nonSingleton z then a else b) =
        (∑ z : Vertex 4, if nonSingleton z then (1 : ℝ) else 0) * a +
        (∑ z : Vertex 4, if nonSingleton z then (0 : ℝ) else 1) * b := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      by_cases h : nonSingleton z <;> simp [h]
    _ = 4 * a + 12 * b := by rw [hnonR, hretR]


/-- The same entry as a scalar function on the environment. -/
def originalEnvironmentEntry (P Q : Datum2) (ω : Environment) : ℝ :=
  inner ℝ P (phaseBandCoarse actualBand 0 cell22 1 one_pos
    ZeroEvenCellLaw.seedOffset seed ω Q)

/-- The original pp expectation on the genuine stationary finite-orbit model.
The two displayed coefficients are `4/16` and `12/16`, respectively. -/
theorem integral_original_pp (p p' : Fin 2 → ℝ) :
    (∫ ω, originalEnvironmentEntry (potentialDatum p) (potentialDatum p') ω
      ∂model.π) =
      (1 / 4 : ℝ) * inner ℝ (WithLp.toLp 2 p) (WithLp.toLp 2 p') +
      (3 / 4 : ℝ) * cornerEntry (potentialDatum p) (potentialDatum p') := by
  change (∫ ω, originalEnvironmentEntry (potentialDatum p) (potentialDatum p') ω
    ∂orbitMeasure) = _
  rw [orbitMeasure, integral_map measurable_sampleEnv.aemeasurable
    (orbit_aestronglyMeasurable _)]
  change (∫ z, originalEntry (potentialDatum p) (potentialDatum p') z
    ∂orbitUniform) = _
  simp_rw [originalEntry_pp_sampleEnv]
  unfold orbitUniform
  rw [integral_uniformPmfMeasure, sum_nonSingleton_piecewise]
  norm_num
  ring

/-- The original qq expectation on the same model. -/
theorem integral_original_qq (q q' : Fin 2 → ℝ) :
    (∫ ω, originalEnvironmentEntry (fluxDatum q) (fluxDatum q') ω ∂model.π) =
      (1 / 4 : ℝ) * inner ℝ (WithLp.toLp 2 q) (WithLp.toLp 2 q') +
      (3 / 4 : ℝ) * cornerEntry (fluxDatum q) (fluxDatum q') := by
  change (∫ ω, originalEnvironmentEntry (fluxDatum q) (fluxDatum q') ω
    ∂orbitMeasure) = _
  rw [orbitMeasure, integral_map measurable_sampleEnv.aemeasurable
    (orbit_aestronglyMeasurable _)]
  change (∫ z, originalEntry (fluxDatum q) (fluxDatum q') z ∂orbitUniform) = _
  simp_rw [originalEntry_qq_sampleEnv]
  unfold orbitUniform
  rw [integral_uniformPmfMeasure, sum_nonSingleton_piecewise]
  norm_num
  ring

lemma inner_e0_e1 : inner ℝ
    (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))
    (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)) = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

lemma inner_e1_e0 : inner ℝ
    (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ))
    (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

lemma inner_e0_e0 : inner ℝ
    (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))
    (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) = 1 := by
  simp
  left
  norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_two]

lemma inner_e1_e1 : inner ℝ
    (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ))
    (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)) = 1 := by
  simp
  left
  norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- Exact original pp01 response before any reflection augmentation. -/
theorem original_pp01 :
    (∫ ω, originalEnvironmentEntry (potentialDatum ![1, 0])
      (potentialDatum ![0, 1]) ω ∂model.π) = -191 / 1984 := by
  rw [integral_original_pp, inner_e0_e1, corner_p0_p1]
  norm_num

/-- Exact original pp10 response before any reflection augmentation. -/
theorem original_pp10 :
    (∫ ω, originalEnvironmentEntry (potentialDatum ![0, 1])
      (potentialDatum ![1, 0]) ω ∂model.π) = -191 / 1984 := by
  rw [integral_original_pp, inner_e1_e0, corner_p1_p0]
  norm_num

/-- Exact original pp00 response, including the nonzero zero-stream base term. -/
theorem original_pp00 :
    (∫ ω, originalEnvironmentEntry (potentialDatum ![1, 0])
      (potentialDatum ![1, 0]) ω ∂model.π) = 2847 / 1984 := by
  rw [integral_original_pp, inner_e0_e0, corner_p0_p0]
  norm_num

/-- Exact original pp11 response. -/
theorem original_pp11 :
    (∫ ω, originalEnvironmentEntry (potentialDatum ![0, 1])
      (potentialDatum ![0, 1]) ω ∂model.π) = 2847 / 1984 := by
  rw [integral_original_pp, inner_e1_e1, corner_p1_p1]
  norm_num

/-- Exact original qq01 response before any reflection augmentation. -/
theorem original_qq01 :
    (∫ ω, originalEnvironmentEntry (fluxDatum ![1, 0])
      (fluxDatum ![0, 1]) ω ∂model.π) = 9 / 248 := by
  rw [integral_original_qq, inner_e0_e1, corner_q0_q1]
  norm_num

/-- Exact original qq10 response before any reflection augmentation. -/
theorem original_qq10 :
    (∫ ω, originalEnvironmentEntry (fluxDatum ![0, 1])
      (fluxDatum ![1, 0]) ω ∂model.π) = 9 / 248 := by
  rw [integral_original_qq, inner_e1_e0, corner_q1_q0]
  norm_num

/-- Exact original qq00 response, including the zero-stream base term. -/
theorem original_qq00 :
    (∫ ω, originalEnvironmentEntry (fluxDatum ![1, 0])
      (fluxDatum ![1, 0]) ω ∂model.π) = 239 / 248 := by
  rw [integral_original_qq, inner_e0_e0, corner_q0_q0]
  norm_num

/-- Exact original qq11 response. -/
theorem original_qq11 :
    (∫ ω, originalEnvironmentEntry (fluxDatum ![0, 1])
      (fluxDatum ![0, 1]) ω ∂model.π) = 239 / 248 := by
  rw [integral_original_qq, inner_e1_e1, corner_q1_q1]
  norm_num

/-- The individual original pp cell is not diagonal. -/
theorem original_pp01_ne_zero :
    (∫ ω, originalEnvironmentEntry (potentialDatum ![1, 0])
      (potentialDatum ![0, 1]) ω ∂model.π) ≠ 0 := by
  rw [original_pp01]
  norm_num

/-- The individual original qq cell is not diagonal. -/
theorem original_qq01_ne_zero :
    (∫ ω, originalEnvironmentEntry (fluxDatum ![1, 0])
      (fluxDatum ![0, 1]) ω ∂model.π) ≠ 0 := by
  rw [original_qq01]
  norm_num

end
end SquareIce.FiniteOrbitExample.OriginalCell
