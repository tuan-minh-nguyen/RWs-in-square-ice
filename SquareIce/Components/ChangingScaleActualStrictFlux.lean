import SquareIce.Components.ChangingScaleEquatorTwoScaleClient
import SquareIce.InfiniteVolume.NativeCumulativePhaseFourierClient
import SquareIce.Components.OriginalCellAnisotropy

/-!
# Strict changing-scale flux response on an actual cumulative field
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ChangingScaleActualStrictFlux

open SquareIce.Environment SquareIce.Environment.Torus Components ComponentBandBridge ComponentTranslation InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.TorusLimit SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData
open Classical
open SquareIce.FiniteOrbitExample
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.CellGrid SquareIce.FiniteCell SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse SquareIce.CelisoReflection.GridTranspose
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.Client
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect.TwoScaleEquator
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.FiniteCell.CellIsotropy
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand

noncomputable section

/-- Zeroth-band active values can only be rooted at odd faces. -/
theorem normalizedValue_dyadic_zero_eq_zero_of_even
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (x : Lattice) (hx : EvenFace x) (ω : Environment) :
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite 0) x ω = 0 := by
  unfold AEActualBandData.normalizedValue
  apply Finset.sum_eq_zero
  intro i hi
  have hface := face_eq_seed_of_isActiveAt_dyadic_zero
    ((AEActualBandData.dyadicBand D hfinite 0).mem_components.mp hi)
  have ho : OddFace x := by rw [hface]; exact i.2
  exact (not_oddFace_of_evenFace hx ho).elim

/-- At the marked face, the canonical all-seed zeroth band agrees with the
original one-mark band on every sample of the finite orbit. -/
theorem normalizedValue_dyadic_zero_seed_sample (z : Vertex 4) :
    AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 0)
      seed (sampleEnv z) = actualBand.value seed (sampleEnv z) := by
  let B := AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 0
  have hactive_iff : B.IsActiveAt ⟨seed, odd_seed⟩ seed (sampleEnv z) ↔
      actualBand.IsActiveAt () seed (sampleEnv z) := by
    constructor
    · rintro ⟨hC, hp, hl, hu⟩
      refine ⟨hC, hp, ?_, ?_⟩
      · simpa only [B, AEActualBandData.dyadicBand_scale, AEActualBandData.dyadicBand,
        AEActualBandData.saturated, AEActualBandData.saturated_seed, dyadicScale_zero, actualBand_scale, actualBand_seed] using hl
      · simpa only [B, AEActualBandData.dyadicBand_scale, AEActualBandData.dyadicBand,
        AEActualBandData.saturated, AEActualBandData.saturated_seed, dyadicScale_zero, actualBand_scale, actualBand_seed] using hu
    · rintro ⟨hC, hp, hl, hu⟩
      refine ⟨hC, hp, ?_, ?_⟩
      · change dyadicScale 0 < dualRadius (normalizedHeight (sampleEnv z)) seed hC
        rw [dyadicScale_zero]
        exact hl
      · change dualRadius (normalizedHeight (sampleEnv z)) seed hC ≤ 2 * dyadicScale 0
        rw [dyadicScale_zero]
        exact hu
  by_cases hz : nonSingleton z
  · have hna : ¬ B.IsActiveAt ⟨seed, odd_seed⟩ seed (sampleEnv z) := by
      rw [hactive_iff, isActiveAt_seed_iff_not_nonSingleton]
      exact not_not_intro hz
    rw [value_eq_zero_of_nonSingleton hz]
    unfold AEActualBandData.normalizedValue
    apply Finset.sum_eq_zero
    intro i hi
    have hface := face_eq_seed_of_isActiveAt_dyadic_zero (B.mem_components.mp hi)
    have hi' : i = ⟨seed, odd_seed⟩ := by
      apply Subtype.ext
      exact hface.symm
    subst i
    exact (hna (B.mem_components.mp hi)).elim
  · have ha : B.IsActiveAt ⟨seed, odd_seed⟩ seed (sampleEnv z) :=
      hactive_iff.mpr ((isActiveAt_seed_iff_not_nonSingleton z).mpr hz)
    rw [normalizedValue_dyadic_zero_of_isActiveAt odd_seed ha]
    have hC := component_finite_sampleEnv z
    have hcomp : complementComponent (normalizedHeight (sampleEnv z)) seed = {seed} := by
      rw [normalizedHeight_sampleEnv]
      exact component_eq_singleton_of_not_nonSingleton hz
    have hmult : componentMultiplicity (normalizedHeight (sampleEnv z)) seed = 1 := by
      unfold componentMultiplicity
      rw [hcomp]
      simp
    rw [AEActualBandData.value_unit_eq_of_active actualBand seed (sampleEnv z)
      ((isActiveAt_seed_iff_not_nonSingleton z).mpr hz)]
    simp only [actualBand_seed]
    unfold normalizedSummand AEActualBandData.saturatedSummand
    rw [hmult]
    norm_num

/-- Translation of the finite-orbit samples, with the four-torus modulus made
explicit rather than hidden in a stationarity assertion. -/
theorem translate_sampleEnv_actual (w : Lattice) (z : Vertex 4) :
    translate w (sampleEnv z) = sampleEnv (vertexMod 4 w + z) := by
  simpa only [sampleEnv, add_vadd] using
    (periodicLift_translate 4 (z +ᵥ torusHeightIceEnvironment 4 defectHeight) w).symm

/-- Pointwise phase-zero cutoff-zero cumulative values on the genuine orbit,
including the all-seed normalization and the original sample multiplicity. -/
theorem cumulative_zero_sample_value (z : Vertex 4) (x : Lattice) :
    (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 0).toFun
        0 (sampleEnv z) x =
      if OddFace x then actualBand.value seed
        (sampleEnv (vertexMod 4 (x - seed) + z)) else 0 := by
  by_cases hx : OddFace x
  · rw [if_pos hx]
    let w := x - seed
    let z' := vertexMod 4 w + z
    have hw : EvenFace w := evenFace_sub_of_oddFace hx odd_seed
    change (∑ n ∈ Finset.range (0 + 1), normalizedPhaseValue
      (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField n)
      0 x (sampleEnv z)) = _
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      normalizedPhaseValue_zero]
    have hcov := normalizedValue_translate_of_isSeedSaturated
      (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 0)
      (AEActualBandData.saturated_isSeedSaturated FiniteOrbitExample.model
        (dyadicScale 0) orbitOddFiniteField) w hw seed (sampleEnv z)
    rw [translate_sampleEnv_actual] at hcov
    have hface : seed + w = x := by dsimp only [w]; abel
    rw [hface] at hcov
    rw [← hcov]
    exact normalizedValue_dyadic_zero_seed_sample z'
  · have he : EvenFace x := (evenFace_or_oddFace x).resolve_right hx
    rw [if_neg hx]
    change (∑ n ∈ Finset.range (0 + 1), normalizedPhaseValue
      (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField n)
      0 x (sampleEnv z)) = 0
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      normalizedPhaseValue_zero]
    exact normalizedValue_dyadic_zero_eq_zero_of_even
      FiniteOrbitExample.model orbitOddFiniteField x he (sampleEnv z)


/-- The observable wrapper used by the normalized mean-cell matrix is the same
pointwise cutoff-zero field evaluated above. -/
theorem cumulative_phaseObservable_zero_sample (z : Vertex 4) (x : Lattice) :
    cumulativeNormalizedPhaseObservable FiniteOrbitExample.model orbitOddFiniteField 0 0
        x (sampleEnv z) =
      if OddFace x then actualBand.value seed
        (sampleEnv (vertexMod 4 (x - seed) + z)) else 0 := by
  exact cumulative_zero_sample_value z x

/-- A positive-probability centre cell whose literal normalized cumulative data
are a signed corner.  The active and inactive odd faces are kept distinct. -/
theorem cumulative_cellData_signed_corner :
    let h2 : 0 < 2 := by decide
    let θ : GridOffset (squareRect 2 h2) := (1, 0)
    let a := actualBand.value seed (sampleEnv (3, 3))
    cellFaceData (squareRect 2 h2) θ 0
      (fun y => cumulativeNormalizedPhaseObservable FiniteOrbitExample.model
        orbitOddFiniteField 0 0 y (sampleEnv (1, 3))) = a • FiniteCell.CelisoCorner.cornerHeight := by
  dsimp only
  let a := actualBand.value seed (sampleEnv (3, 3))
  have h00 : cumulativeNormalizedPhaseObservable FiniteOrbitExample.model orbitOddFiniteField
      0 0 (-1, 0) (sampleEnv (1, 3)) = a := by
    rw [cumulative_phaseObservable_zero_sample]
    norm_num [a, OddFace, Int.odd_iff, vertexMod, seed]
    congr 2
  have h11 : cumulativeNormalizedPhaseObservable FiniteOrbitExample.model orbitOddFiniteField
      0 0 (0, 1) (sampleEnv (1, 3)) = 0 := by
    rw [cumulative_phaseObservable_zero_sample]
    have hz : nonSingleton (0, 0) := by decide +kernel
    norm_num [OddFace, Int.odd_iff, vertexMod, seed]
    rw [show ((0, 4) : Vertex 4) = (0, 0) by decide +kernel]
    exact value_eq_zero_of_nonSingleton hz
  have h01 : cumulativeNormalizedPhaseObservable FiniteOrbitExample.model orbitOddFiniteField
      0 0 (-1, 1) (sampleEnv (1, 3)) = 0 := by
    rw [cumulative_phaseObservable_zero_sample]
    norm_num [OddFace, Int.odd_iff]
  have h10 : cumulativeNormalizedPhaseObservable FiniteOrbitExample.model orbitOddFiniteField
      0 0 (0, 0) (sampleEnv (1, 3)) = 0 := by
    rw [cumulative_phaseObservable_zero_sample]
    norm_num [OddFace, Int.odd_iff]
  have hAnchor : cellAnchor (squareRect 2 (by decide : 0 < 2)) (1, 0) 0 = (-1, 0) := by
    apply Prod.ext
    · change (0 : ℤ) - (((0 : ℤ) : ZMod 2) - 1).val = -1
      rw [show ((0 : ℤ) : ZMod 2) - 1 = -1 by ring, ZMod.val_neg_one]
      norm_num
    · change (0 : ℤ) - (((0 : ℤ) : ZMod 2) - 0).val = 0
      norm_num
  funext f
  rcases f with ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · change _ = a * FiniteCell.CelisoCorner.cornerHeight (0, 0)
    simp only [cellFaceData, hAnchor]
    norm_num
    rw [h00]
    norm_num [FiniteCell.CelisoCorner.cornerHeight]
  · change _ = a * FiniteCell.CelisoCorner.cornerHeight (0, 1)
    simp only [cellFaceData, hAnchor]
    norm_num
    rw [h01]
    norm_num [FiniteCell.CelisoCorner.cornerHeight]
  · change _ = a * FiniteCell.CelisoCorner.cornerHeight (1, 0)
    simp only [cellFaceData, hAnchor]
    norm_num
    rw [h10]
    norm_num [FiniteCell.CelisoCorner.cornerHeight]
  · change _ = a * FiniteCell.CelisoCorner.cornerHeight (1, 1)
    simp only [cellFaceData, hAnchor]
    norm_num
    rw [h11]
    norm_num [FiniteCell.CelisoCorner.cornerHeight]


/-- The distinguished normalized cumulative cell has flux response exactly
`59/62`, for both possible actual height signs. -/
theorem cumulative_observable_signed_corner_qq :
    let h2 : 0 < 2 := by decide
    let θ : GridOffset (squareRect 2 h2) := (1, 0)
    inner ℝ (FiniteCell.CelisoCorner.fluxDatum ![1, 0])
      (observableCoarse
        (cumulativeNormalizedPhaseObservable FiniteOrbitExample.model orbitOddFiniteField 0 0)
        (squareRect 2 h2) 1 one_pos θ 0 (sampleEnv (1, 3))
        (FiniteCell.CelisoCorner.fluxDatum ![1, 0])) = 59 / 62 := by
  dsimp only
  have hd := cumulative_cellData_signed_corner
  dsimp only at hd
  rw [observableCoarse, hd]
  rcases band_value_eq_one_or_neg_one_of_not_nonSingleton
    (show ¬ nonSingleton (3, 3) by decide +kernel) with ha | ha
  · rw [ha, one_smul]
    exact FiniteCell.CelisoCorner.corner_q0_q0
  · rw [ha, neg_one_smul]
    have hstream := FiniteCell.SignSymmetry.Grid.streamOperator_neg
      (squareRect 2 (by decide : 0 < 2)) FiniteCell.CelisoCorner.cornerHeight
    have hresp := congrArg (fun K => inner ℝ (FiniteCell.CelisoCorner.fluxDatum ![1, 0])
      (coarseOperator 1 one_pos K (datumConstant (squareRect 2 (by decide : 0 < 2)))
        (Rect.potZero (squareRect 2 (by decide : 0 < 2)))
        (Rect.solZero (squareRect 2 (by decide : 0 < 2)))
        (FiniteCell.CelisoCorner.fluxDatum ![1, 0]))) hstream
    exact hresp.trans ((FiniteCell.CelisoCorner.negCorner_qq ![1, 0] ![1, 0]).trans
      FiniteCell.CelisoCorner.corner_q0_q0)

/-- The zero trial controls every individual local pure-flux response. -/
theorem observableCoarse_flux_le_one
    (H : FaceObservable) {N : ℕ} (hN : 0 < N)
    (θ : GridOffset (squareRect N hN)) (ω : Environment) :
    inner ℝ (pair 0 (SquareIce.CelisoTranspose.SquareOrbit.e0))
      (observableCoarse H (squareRect N hN) 1 one_pos θ 0 ω
        (pair 0 (SquareIce.CelisoTranspose.SquareOrbit.e0))) ≤ 1 := by
  have h := cellCoarse_zeroTrial_qq_le (squareRect N hN)
    (cellFaceData (squareRect N hN) θ 0 (fun y => H y ω)) 1 one_pos
    (SquareIce.CelisoTranspose.SquareOrbit.e0)
  simpa only [observableCoarse, norm_native_e0, one_div, inv_one, one_pow,
    mul_one] using h


/-- The exact uniform finite-orbit/zero-trial bound at the old size-two cell.
The exceptional atom is one among sixteen samples and four grid offsets. -/
theorem cumulativeNormalized_cutoffZero_twoByTwo_qq_le (h2 : 0 < 2) :
    meanCellQQ00 (cumulativeNormalizedMeanCellMatrix FiniteOrbitExample.model
      orbitOddFiniteField 0 0 h2 1 one_pos) ≤ 3965 / 3968 := by
  let U := squareRect 2 h2
  let Q : Datum2 := pair 0 (SquareIce.CelisoTranspose.SquareOrbit.e0)
  let H := cumulativeNormalizedPhaseObservable FiniteOrbitExample.model orbitOddFiniteField 0 0
  let f := fun (θ : GridOffset U) (ω : Environment) =>
    inner ℝ Q (observableCoarse H U 1 one_pos θ 0 ω Q)
  let θ₀ : GridOffset U := (1, 0)
  let z₀ : Vertex 4 := (1, 3)
  letI : NeZero U.m := ⟨by dsimp [U, squareRect]; exact h2.ne'⟩
  letI : NeZero U.n := ⟨by dsimp [U, squareRect]; exact h2.ne'⟩
  letI : Fintype (GridOffset U) := by
    change Fintype (ZMod U.m × ZMod U.n)
    infer_instance
  have hupper (θ : GridOffset U) (z : Vertex 4) : f θ (sampleEnv z) ≤ 1 := by
    exact observableCoarse_flux_le_one H h2 θ (sampleEnv z)
  have hlocal : f θ₀ (sampleEnv z₀) = 59 / 62 := by
    simpa only [f, Q, H, θ₀, z₀, U, SquareIce.CelisoTranspose.SquareOrbit.e0,
      FiniteCell.CelisoCorner.fluxDatum,
      SquareIce.CelisoReflection.AEObservableResponse.e0] using
      cumulative_observable_signed_corner_qq
  have hmap (θ : GridOffset U) :
      (∫ ω, f θ ω ∂FiniteOrbitExample.model.π) =
        ∫ z, f θ (sampleEnv z) ∂orbitUniform := by
    change (∫ ω, f θ ω ∂orbitMeasure) = _
    rw [orbitMeasure, integral_map measurable_sampleEnv.aemeasurable
      (FiniteOrbitExample.OriginalCell.orbit_aestronglyMeasurable _)]
  change (∫ θ, ∫ ω, f θ ω ∂FiniteOrbitExample.model.π ∂offsetLaw U) ≤ 3965 / 3968
  simp_rw [hmap]
  unfold orbitUniform
  simp_rw [integral_uniformPmfMeasure]
  unfold offsetLaw
  rw [integral_uniformPmfMeasure]
  norm_num only [Fintype.card_prod, ZMod.card, Nat.cast_ofNat]
  have hsum (θ : GridOffset U) : (∑ z : Vertex 4, f θ (sampleEnv z)) ≤ 16 := by
    calc
      _ ≤ ∑ _z : Vertex 4, (1 : ℝ) := Finset.sum_le_sum (fun z _hz => hupper θ z)
      _ = 16 := by simp
  have hsum₀ : (∑ z : Vertex 4, f θ₀ (sampleEnv z)) ≤ 989 / 62 := by
    calc
      _ = f θ₀ (sampleEnv z₀) +
          ∑ z ∈ Finset.univ.erase z₀, f θ₀ (sampleEnv z) := by
            exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀)).symm
      _ ≤ 59 / 62 + ∑ _z ∈ Finset.univ.erase z₀, (1 : ℝ) := by
            rw [hlocal]
            exact add_le_add (le_refl _) (Finset.sum_le_sum (fun z _hz => hupper θ₀ z))
      _ = 989 / 62 := by norm_num
  have hθ (θ : GridOffset U) :
      (∑ z : Vertex 4, f θ (sampleEnv z)) / 16 ≤ 1 := by
    have hs := hsum θ
    linarith
  have hθ₀ : (∑ z : Vertex 4, f θ₀ (sampleEnv z)) / 16 ≤ 989 / 992 := by
    have hs := hsum₀
    norm_num at hs ⊢
    linarith
  have houter : (∑ θ : GridOffset U,
      (∑ z : Vertex 4, f θ (sampleEnv z)) / 16) ≤ 3965 / 992 := by
    calc
      _ = (∑ z : Vertex 4, f θ₀ (sampleEnv z)) / 16 +
          ∑ θ ∈ Finset.univ.erase θ₀,
            (∑ z : Vertex 4, f θ (sampleEnv z)) / 16 := by
              exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ θ₀)).symm
      _ ≤ 989 / 992 + ∑ _θ ∈ Finset.univ.erase θ₀, (1 : ℝ) := by
            exact add_le_add hθ₀ (Finset.sum_le_sum (fun θ _hθ => hθ θ))
      _ = 3965 / 992 := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ θ₀)]
        norm_num [U, squareRect]
  norm_num [U, squareRect] at ⊢
  calc
    _ ≤ (3965 / 992) / 4 := div_le_div_of_nonneg_right houter (by norm_num)
    _ = 3965 / 3968 := by norm_num


/-- Every zero-boundary potential on a one-by-one square vanishes. -/
theorem potZero_oneByOne_eq_bot (h1 : 0 < 1) :
    Rect.potZero (squareRect 1 h1) = ⊥ := by
  rw [eq_bot_iff]
  intro F hF
  change F = 0
  rcases hF with ⟨u, rfl⟩
  have hu : u.1 = 0 := by
    funext x
    apply u.2 x
    rcases x with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [Rect.onBoundary, squareRect]
  change Rect.gradient (squareRect 1 h1) u.1 = 0
  rw [hu, map_zero]

/-- A pure-flux minimizer is constant whenever zero-boundary potential
variations are trivial, regardless of the actual stream. -/
theorem grid_primalMinimizer_flux_of_potZero_eq_bot
    (U : Rect) (hU : Rect.potZero U = ⊥) (h : Rect.Face U → ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    primalMinimizer 1 one_pos (Rect.streamOperator U h) (datumConstant U)
      (Rect.potZero U) (Rect.solZero U) (pair 0 q) =
    constantMap (datumConstant U) (pair 0 q) := by
  unfold primalMinimizer transportedMinimizer
  have hproj :
      ((pairSubspace (Rect.potZero U) (Rect.solZero U)).map
        (residualTransform 1 one_pos (Rect.streamOperator U h)).toLinearMap).starProjection
        (residualTransform 1 one_pos (Rect.streamOperator U h)
          (constantMap (datumConstant U) (pair 0 q))) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    rintro y ⟨v, hv, rfl⟩
    rw [real_inner_comm]
    change inner ℝ
      (residualTransform 1 one_pos (Rect.streamOperator U h)
        (constantMap (datumConstant U) (pair 0 q)))
      (residualTransform 1 one_pos (Rect.streamOperator U h) v) = 0
    have hT (x : PairSpace (Rect.EdgeField U)) :
        residualTransform 1 one_pos (Rect.streamOperator U h) x =
          pair (WithLp.fst x) (WithLp.snd x - Rect.streamOperator U h (WithLp.fst x)) := by
      apply pair_ext <;> simp [residualTransform]
    have hu : WithLp.fst v = 0 := by
      have hm : WithLp.fst v ∈ (⊥ : Submodule ℝ (Rect.EdgeField U)) := by
        rw [← hU]
        exact hv.1
      exact (Submodule.mem_bot ℝ).mp hm
    have hj := datumConstant_inner_solZero U q (WithLp.snd v) hv.2
    rw [hT, hT]
    simp only [constantMap_fst, constantMap_snd, withLp_fst_pair, withLp_snd_pair,
      inner_pair, map_zero, sub_zero, inner_zero_left, zero_add, hu]
    simpa using hj
  rw [hproj, map_zero, sub_zero]

/-- The literal size-one pure-flux response is exactly one, with no zero-field
or zero-stream assumption. -/
theorem observableCoarse_oneByOne_flux_eq_one
    (H : FaceObservable) (h1 : 0 < 1) (θ : GridOffset (squareRect 1 h1))
    (ω : Environment) :
    inner ℝ (pair 0 (SquareIce.CelisoTranspose.SquareOrbit.e0))
      (observableCoarse H (squareRect 1 h1) 1 one_pos θ 0 ω
        (pair 0 (SquareIce.CelisoTranspose.SquareOrbit.e0))) = 1 := by
  rw [observableCoarse, coarseOperator_inner_constant,
    grid_primalMinimizer_flux_of_potZero_eq_bot _ (potZero_oneByOne_eq_bot h1)]
  change inner ℝ (pair (datumConstant (squareRect 1 h1) 0)
      (datumConstant (squareRect 1 h1) (SquareIce.CelisoTranspose.SquareOrbit.e0)))
    (cellOperator 1 (Rect.streamOperator (squareRect 1 h1)
      (cellFaceData (squareRect 1 h1) θ 0 (fun y => H y ω)))
      (constantMap (datumConstant (squareRect 1 h1))
        (pair 0 (SquareIce.CelisoTranspose.SquareOrbit.e0)))) = 1
  have hcell : cellOperator 1 (Rect.streamOperator (squareRect 1 h1)
      (cellFaceData (squareRect 1 h1) θ 0 (fun y => H y ω)))
      (constantMap (datumConstant (squareRect 1 h1))
        (pair 0 (SquareIce.CelisoTranspose.SquareOrbit.e0))) =
      pair (WithLp.fst (cellOperator 1 (Rect.streamOperator (squareRect 1 h1)
        (cellFaceData (squareRect 1 h1) θ 0 (fun y => H y ω)))
        (constantMap (datumConstant (squareRect 1 h1))
          (pair 0 (SquareIce.CelisoTranspose.SquareOrbit.e0)))))
      (datumConstant (squareRect 1 h1) (SquareIce.CelisoTranspose.SquareOrbit.e0)) := by
    apply pair_ext
    · rfl
    · simp [cellOperator]
  rw [hcell, inner_pair]
  simp [datumConstant_norm_sq, norm_native_e0]

/-- Cutoff and stream independence of the literal size-one normalized mean-cell
flux coefficient. -/
theorem cumulativeNormalized_oneByOne_qq_eq_one
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (h1 : 0 < 1) :
    meanCellQQ00 (cumulativeNormalizedMeanCellMatrix D hfinite N σ h1 1 one_pos) = 1 := by
  letI : IsProbabilityMeasure (offsetLaw (squareRect 1 h1)) := by
    unfold offsetLaw
    infer_instance
  unfold meanCellQQ00 cumulativeNormalizedMeanCellMatrix centreResponse
  simp only [nativeMeanCellBasis, Matrix.cons_val_zero]
  rw [integral_congr_ae (ae_of_all _ (fun θ =>
    integral_congr_ae (ae_of_all _ (fun ω =>
      observableCoarse_oneByOne_flux_eq_one
        (cumulativeNormalizedPhaseObservable D hfinite N σ) h1 θ ω))))]
  simp


/-- **Actual unequal-cutoff/cell-size response.**  On the original normalized
cumulative finite orbit, cutoffs zero and one and cells two and one have
nonzero current mismatch, with explicit lower bounds.  No value or smallness
of the new potential coefficient or defect is assumed. -/
theorem actual_two_scale_flux_current_and_equator (h2 : 0 < 2) (h1 : 0 < 1) :
    let M₀ := cumulativeNormalizedMeanCellMatrix FiniteOrbitExample.model
      orbitOddFiniteField 0 0 h2 1 one_pos
    let M := cumulativeNormalizedMeanCellMatrix FiniteOrbitExample.model
      orbitOddFiniteField 1 0 h1 1 one_pos
    meanCellQQ00 M = 1 ∧
    meanCellQQ00 M₀ ≤ 3965 / 3968 ∧
    oldScaleFlux M₀ M = (meanCellQQ00 M₀)⁻¹ ∧
    3968 / 3965 ≤ oldScaleFlux M₀ M ∧
    oldScaleCurrentResidual M₀ M = (1 - meanCellQQ00 M₀) / meanCellQQ00 M₀ ∧
    3 / 3965 ≤ oldScaleCurrentResidual M₀ M ∧
    0 < oldScaleEquatorResidual M₀ M := by
  dsimp only
  let M₀ := cumulativeNormalizedMeanCellMatrix FiniteOrbitExample.model
    orbitOddFiniteField 0 0 h2 1 one_pos
  let M := cumulativeNormalizedMeanCellMatrix FiniteOrbitExample.model
    orbitOddFiniteField 1 0 h1 1 one_pos
  have hnew : meanCellQQ00 M = 1 := by
    exact cumulativeNormalized_oneByOne_qq_eq_one FiniteOrbitExample.model
      orbitOddFiniteField 1 0 h1
  have hqle : meanCellQQ00 M₀ ≤ 3965 / 3968 := by
    exact cumulativeNormalized_cutoffZero_twoByTwo_qq_le h2
  have hqpos : 0 < meanCellQQ00 M₀ := by
    exact cumulativeNormalizedMeanCellMatrix_qq00_pos FiniteOrbitExample.model
      orbitOddFiniteField 0 0 h2 1 one_pos
  have hflux : oldScaleFlux M₀ M = (meanCellQQ00 M₀)⁻¹ := by
    unfold oldScaleFlux
    rw [hnew, one_div]
  have hb : 3968 / 3965 ≤ oldScaleFlux M₀ M := by
    rw [hflux]
    apply (le_inv_comm₀ (by norm_num : (0 : ℝ) < 3968 / 3965) hqpos).2
    norm_num
    exact hqle
  have hc : oldScaleCurrentResidual M₀ M =
      (1 - meanCellQQ00 M₀) / meanCellQQ00 M₀ := by
    unfold oldScaleCurrentResidual oldScaleFlux
    rw [hnew]
    field_simp [hqpos.ne']
  have hcpos : 0 < oldScaleCurrentResidual M₀ M := by
    unfold oldScaleCurrentResidual
    have hbpos : 0 < oldScaleFlux M₀ M := by
      rw [hflux]
      exact inv_pos.mpr hqpos
    have hbgt : 1 < oldScaleFlux M₀ M := by
      rw [hflux]
      exact (one_lt_inv₀ hqpos).2 (by nlinarith [hqle])
    linarith
  have hclower : 3 / 3965 ≤ oldScaleCurrentResidual M₀ M := by
    unfold oldScaleCurrentResidual
    linarith [hb]
  have hd : 0 ≤ meanCellDefect M := by
    exact cumulativeNormalizedMeanCellDefect_nonneg FiniteOrbitExample.model
      orbitOddFiniteField 1 0 h1 1 one_pos
  have hbpos : 0 < oldScaleFlux M₀ M := by
    rw [hflux]
    exact inv_pos.mpr hqpos
  have hepos : 0 < oldScaleEquatorResidual M₀ M := by
    rw [oldScaleEquatorResidual_eq_defect_add_current_sq_div_flux
      M₀ M hqpos.ne' hbpos.ne']
    exact div_pos
      (add_pos_of_nonneg_of_pos (div_nonneg hd (by norm_num)) (sq_pos_of_pos hcpos)) hbpos
  exact ⟨hnew, hqle, hflux, hb, hc, hclower, hepos⟩

/-- The sign on the distinguished corner is genuinely one of the two units. -/
theorem cumulative_cellData_corner_sign :
    actualBand.value seed (sampleEnv (3, 3)) = 1 ∨
      actualBand.value seed (sampleEnv (3, 3)) = -1 := by
  exact band_value_eq_one_or_neg_one_of_not_nonSingleton (by decide +kernel)

end
end SquareIce.ChangingScaleActualStrictFlux
