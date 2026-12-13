import SquareIce.InfiniteVolume.NativeAbsoluteBandKhintchineRate
import SquareIce.Components.Residuals.CumulativeFairResidual
import SquareIce.Analysis.HeightSpectrum.CumulativeSpectralGradient
import SquareIce.Analysis.JoinedCell.LocalEnergyMoments
import SquareIce.Analysis.JoinedCell.PhysicalSource

/-!
# Native O3 local moments on the common fair-phase law

The original cumulative field is split into the exact (1,2^N] band and
its initial level. All powers use the physical-component sign law. The
same cumulative augmented field, not a new finite-range whole-plane
carrier, is used for the cell moment and masked-gradient estimates.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.NativeO3LocalMoments

open SquareIce SquareIce.Environment SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.TorusLimit SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.NativeAbsoluteBandKhintchineRate
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativeSpectralGradient
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance o3NeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance o3NeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance o3OffsetProbability (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- All even moments of the literal cumulative normalized height, with the
logarithmic cutoff order N^p. This extends the existing fourth-order result
using its very same exact interval identity and its level-zero contribution. -/
theorem exists_cumulativeOriginalNormalizedValue_even_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x : Lattice),
      (∫ ω, cumulativeOriginalNormalizedValue D
        (actualOddFiniteField D E hradius) N x ω ^ (2 * p) ∂D.π) ≤
        C * (N + 1 : ℝ) ^ p := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨Cp, hCp, hbound⟩ :=
    exists_uniform_normalizedBandBetween_moment_bound D E hradius hcross S p hp
  let c : ℝ := 2 ^ (2 * p - 1)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * (Cp * 2 ^ p + 1), by positivity, ?_⟩
  intro N x
  let Y : Environment → ℝ := fun ω => normalizedBandBetween 1 ((2 : ℝ) ^ N)
    (intervalCylinder D hfinite 1 ((2 : ℝ) ^ N) x) x ω
  let Z : Environment → ℝ := fun ω => AEActualBandData.normalizedValue
    (AEActualBandData.dyadicBand D hfinite 0) x ω
  have hY : Integrable (fun ω => Y ω ^ (2 * p)) D.π :=
    integrable_normalizedBandBetween_pow_two_mul D 1 ((2 : ℝ) ^ N)
      (intervalCylinder D hfinite 1 ((2 : ℝ) ^ N) x) x p
  have hZ : Integrable (fun ω => Z ω ^ (2 * p)) D.π :=
    integrable_originalNormalizedValue_pow D hfinite 0 (2 * p) x
  have htail : (∫ ω, Y ω ^ (2 * p) ∂D.π) ≤ Cp * (N + 2 : ℝ) ^ p := by
    have h := (hbound 1 ((2 : ℝ) ^ N) (by norm_num) x).2
    simpa only [Y, hfinite, bandJ_one_pow, Nat.cast_add, Nat.cast_ofNat] using h
  have hzeroPoint (ω : Environment) : Z ω ^ (2 * p) ≤ 1 := by
    have ha := AEActualBandData.abs_normalizedValue_le_sameScaleValueBound
      (AEActualBandData.dyadicBand D hfinite 0) x ω
    rw [dyadicBand_sameScaleValueBound_zero] at ha
    have h := pow_le_pow_left₀ (abs_nonneg (Z ω)) ha (2 * p)
    rw [BandMoments.abs_pow_two_mul, one_pow] at h
    exact h
  have hzero : (∫ ω, Z ω ^ (2 * p) ∂D.π) ≤ 1 := by
    calc
      _ ≤ ∫ _ : Environment, (1 : ℝ) ∂D.π :=
        integral_mono hZ (integrable_const 1) hzeroPoint
      _ = _ := by simp
  have heq (ω : Environment) : cumulativeOriginalNormalizedValue D hfinite N x ω =
      Y ω + Z ω := cumulativeOriginalNormalizedValue_eq_interval_add_zero D hfinite N x ω
  have hpoint (ω : Environment) : (Y ω + Z ω) ^ (2 * p) ≤
      c * (Y ω ^ (2 * p) + Z ω ^ (2 * p)) := by
    have h := (pow_le_pow_left₀ (abs_nonneg (Y ω + Z ω))
      (abs_add_le (Y ω) (Z ω)) (2 * p)).trans
        (add_pow_le (abs_nonneg (Y ω)) (abs_nonneg (Z ω)) (2 * p))
    simpa only [BandMoments.abs_pow_two_mul, c] using h
  have hmeas : Measurable (fun ω => (Y ω + Z ω) ^ (2 * p)) := by
    exact ((measurable_normalizedBandBetween 1 ((2 : ℝ) ^ N)
      (intervalCylinder D hfinite 1 ((2 : ℝ) ^ N) x) x).add
      (AEActualBandData.measurable_normalizedValue
        (AEActualBandData.dyadicBand D hfinite 0) x)).pow_const _
  have hsum : Integrable (fun ω => (Y ω + Z ω) ^ (2 * p)) D.π := by
    apply ((hY.add hZ).const_mul c).mono' hmeas.aestronglyMeasurable
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_pow, BandMoments.abs_pow_two_mul]
    exact hpoint ω
  calc
    _ = ∫ ω, (Y ω + Z ω) ^ (2 * p) ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => congrArg (fun t : ℝ => t ^ (2 * p)) (heq ω)
    _ ≤ ∫ ω, c * (Y ω ^ (2 * p) + Z ω ^ (2 * p)) ∂D.π :=
      integral_mono hsum ((hY.add hZ).const_mul c) hpoint
    _ = c * ((∫ ω, Y ω ^ (2 * p) ∂D.π) + ∫ ω, Z ω ^ (2 * p) ∂D.π) := by
      rw [integral_const_mul, integral_add hY hZ]
    _ ≤ c * (Cp * (N + 2 : ℝ) ^ p + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add htail hzero) hc.le
    _ ≤ c * (Cp * 2 ^ p + 1) * (N + 1 : ℝ) ^ p := by
      have hn : (1 : ℝ) ≤ (N + 1 : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hN : (N + 2 : ℝ) ≤ 2 * (N + 1 : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (N + 2 : ℝ)) hN p
      rw [mul_pow] at hpow
      have hh := mul_le_mul_of_nonneg_left hpow hCp.le
      have h1 : 1 ≤ (N + 1 : ℝ) ^ p := one_le_pow₀ hn
      calc
        _ ≤ c * (Cp * (2 ^ p * (N + 1 : ℝ) ^ p) + (N + 1 : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_left (add_le_add hh h1) hc.le
        _ = _ := by ring

/-- The same all-even moment bound at either checkerboard phase. -/
theorem integral_cumulativePhase_even_eq_original (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) (p : ℕ) :
    (∫ ω, ((cumulativeNormalizedPhaseField D hfinite N).toFun σ ω x) ^ (2 * p)
      ∂D.π) = ∫ ω, cumulativeOriginalNormalizedValue D hfinite N
        (x - phaseAnchor σ) ω ^ (2 * p) ∂D.π := by
  let z := phaseAnchor σ
  let f : Environment → ℝ := fun ω =>
    cumulativeOriginalNormalizedValue D hfinite N (x - z) ω ^ (2 * p)
  have htrans : (∫ ω, f (translate z ω) ∂D.π) = ∫ ω, f ω ∂D.π :=
    MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) f
  simpa only [cumulativeNormalizedPhaseField_apply_eq_cumulativeOriginal, f, z] using htrans

/-- The original cumulative field has all local face moments on the actual
joint environment/fair-phase/grid-offset carrier, uniformly in the cell. -/
theorem exists_nativeCellFace_even_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (z : Face U),
      (∫ a, augmentedCellFaceData
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N)
          U a 0 z ^ (2 * p) ∂(law D).prod (offsetLaw U)) ≤
        C * (N + 1 : ℝ) ^ p := by
  obtain ⟨C,hC,hbound⟩ :=
    exists_cumulativeOriginalNormalizedValue_even_bound D E hradius hcross S p hp
  refine ⟨C,hC,?_⟩
  intro N U z
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  apply integral_joint_le_of_env_sections D U
  · exact (augmentedJointCellDataMapOfFiniteRange G hrange U 0).integrable_comp
      (fun g => g z ^ (2 * p))
  · intro θ
    exact (augmentedCellDataFixedMapOfFiniteRange G hrange U θ 0).integrable_comp
      (fun g => g z ^ (2 * p))
  · intro σ θ
    change (∫ ω, ((cumulativeNormalizedPhaseField D hfinite N).toFun σ ω
      (cellAnchor U θ 0 + ((z.1.val : ℤ),(z.2.val : ℤ)))) ^ (2 * p) ∂D.π) ≤ _
    rw [integral_cumulativePhase_even_eq_original]
    exact hbound N _

/-- Uniform local minimizing energy moments on precisely the common native
carrier. The natural scale condition N+1 <= s² is explicit. -/
theorem exists_nativeLocalEnergy_even_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ),
      1 ≤ s → (N + 1 : ℝ) ≤ s ^ 2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2 * s →
      (∫ a, localCellEnergy U (augmentedCellFaceData
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) U a 0)
        P ^ (k + 1) ∂(law D).prod (offsetLaw U)) ≤ C * s ^ (2 * (k + 1)) := by
  obtain ⟨C,hC,hbound⟩ := exists_nativeCellFace_even_bound D E hradius hcross S
    (k+1) (by omega)
  let c : ℝ := 32 ^ (k + 1) * 2 ^ k
  refine ⟨c * (1+C), by positivity, ?_⟩
  intro N U P s hs hN hp hq
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  have h := integral_localCellEnergy_pow_le_of_faceMoments
    ((law D).prod (offsetLaw U)) U (augmentedJointCellDataMapOfFiniteRange G hrange U 0)
    P hs hp hq k (fun z => hbound N U z)
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (N+1 : ℝ)) hN (k+1)
  rw [← pow_mul] at hpow
  calc
    _ ≤ c * (s ^ (2 * (k+1)) + C * (N+1 : ℝ) ^ (k+1)) := h
    _ ≤ c * (s ^ (2 * (k+1)) + C * s ^ (2 * (k+1))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hpow hC.le)) (by positivity)
    _ = _ := by ring

/-- The cell-energy moment bound with the manuscript's arbitrary fixed
constant in the upper cutoff range. -/
theorem exists_nativeLocalEnergy_even_bound_of_scale
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ),
      1 ≤ s → (N + 1 : ℝ) ≤ L * s ^ 2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2 * s →
      (∫ a, localCellEnergy U (augmentedCellFaceData
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) U a 0)
        P ^ (k + 1) ∂(law D).prod (offsetLaw U)) ≤ C * s ^ (2 * (k + 1)) := by
  obtain ⟨C,hC,hbound⟩ := exists_nativeCellFace_even_bound D E hradius hcross S
    (k+1) (by omega)
  let c : ℝ := 32 ^ (k + 1) * 2 ^ k
  refine ⟨c * (1+C * L ^ (k+1)), by positivity, ?_⟩
  intro N U P s hs hN hp hq
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  have h := integral_localCellEnergy_pow_le_of_faceMoments
    ((law D).prod (offsetLaw U)) U (augmentedJointCellDataMapOfFiniteRange G hrange U 0)
    P hs hp hq k (fun z => hbound N U z)
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (N+1 : ℝ)) hN (k+1)
  rw [mul_pow, ← pow_mul] at hpow
  calc
    _ ≤ c * (s ^ (2 * (k+1)) + C * (N+1 : ℝ) ^ (k+1)) := h
    _ ≤ c * (s ^ (2 * (k+1)) + C * (L ^ (k+1) * s ^ (2 * (k+1)))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hpow hC.le)) (by positivity)
    _ = _ := by ring

/-- Simultaneous unit increments at all adjacent full-plane faces, on one
event for each phase. The verified masked-gradient identity is reused
without any new bound on the absolute height. -/
theorem ae_cumulativePhase_adjacent_abs_le_one (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) :
    ∀ᵐ ω ∂D.π, ∀ u v : Lattice, Adjacent u v →
      |cumulativePhaseValue D hfinite N σ v ω -
        cumulativePhaseValue D hfinite N σ u ω| ≤ 1 := by
  have hfin : ∀ᵐ ω ∂D.π, ∀ seed : OddFaceIndex,
      FiniteComponentAt seed.1 (translate (phaseAnchor σ) ω) :=
    (D.stationary (phaseAnchor σ)).quasiMeasurePreserving.tendsto_ae.eventually
      (ae_all_iff.mpr hfinite)
  filter_upwards [hfin] with ω hω
  intro u v huv
  rw [cumulativePhaseValue_sub_eq_cumulativeFaceGradient D hfinite N σ huv ω hω]
  exact abs_cumulativeFaceGradient_le_one N
    (by simpa only [sub_eq_add_neg] using
      SquareIce.ComponentTranslation.adjacent_add (-phaseAnchor σ) huv)
    (translate (phaseAnchor σ) ω) hω

/-- The very same field satisfies the finite-cell conductance hypothesis at
every actual offset, on the full fair environment/phase law. -/
theorem ae_nativeCellFace_adjacent_abs_le_one (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) :
    ∀ᵐ a ∂law D, ∀ θ : GridOffset U, ∀ z w : Face U,
      (z.1 = w.1 ∧ z.2.val + 1 = w.2.val) ∨
      (z.2 = w.2 ∧ z.1.val + 1 = w.1.val) →
      |augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N)
          U (a,θ) 0 w -
        augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N)
          U (a,θ) 0 z| ≤ 1 := by
  have htwo : ∀ᵐ ω ∂D.π, ∀ σ : Phase, ∀ u v : Lattice, Adjacent u v →
      |cumulativePhaseValue D hfinite N σ v ω -
        cumulativePhaseValue D hfinite N σ u ω| ≤ 1 := by
    filter_upwards [ae_cumulativePhase_adjacent_abs_le_one D hfinite N 0,
      ae_cumulativePhase_adjacent_abs_le_one D hfinite N 1] with ω h0 h1
    intro σ
    rcases phase_anchor_eq_zero_or_one σ with rfl | rfl
    · exact h0
    · exact h1
  have hprod : ∀ᵐ a ∂law D, ∀ σ : Phase, ∀ u v : Lattice, Adjacent u v →
      |cumulativePhaseValue D hfinite N σ v a.1 -
        cumulativePhaseValue D hfinite N σ u a.1| ≤ 1 :=
    MeasureTheory.Measure.quasiMeasurePreserving_fst.ae htwo
  filter_upwards [hprod] with a ha
  intro θ z w hz
  exact cellFaceData_adjacent_bound U θ 0
    ((cumulativeAugmentedFaceField D hfinite N).toFun a) (ha a.2) z w hz

private lemma add_scaled_le_add_scaled {a b c : ℝ} (d : ℝ)
    (hab : a ≤ b) (hc : 0 ≤ c) : d + c * a ≤ d + c * b :=
  add_le_add (le_refl d) (mul_le_mul_of_nonneg_left hab hc)

/-- The normalized rough quadratic response has a second moment of order
s² under the fourth face-moment bound. The area cancels exactly. -/
theorem integral_normalizedCoarse_sq_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (U : Rect)
    (A : FiniteRangeMap α (Face U → ℝ)) (ν s : ℝ)
    (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hp : ‖WithLp.fst P‖^2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖^2 ≤ s)
    {C : ℝ} (hC : ∀ z : Face U, (∫ a, A.toFun a z ^ 4 ∂μ) ≤ C) :
    (∫ a, (inner ℝ P (CelisoDuality.cellCoarse U (A.toFun a) ν
      (by linarith) P))^2 ∂μ) ≤ 18*s^2+128*(s⁻¹)^2*C := by
  have hν0 : 0 < ν := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le hν0 hνs
  let Q := fun g : Face U → ℝ => inner ℝ P (CelisoDuality.cellCoarse U g ν hν0 P)
  let T := fun g : Face U → ℝ => (area U)⁻¹ * ∑ z : Face U, g z^4
  let c := 128*(s⁻¹)^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpoint (g : Face U → ℝ) : Q g ^ 2 ≤ 18*s^2+c*T g := by
    have h0 : 0 ≤ Q g := CelisoDuality.cellCoarse_quadratic_nonneg U g ν hν0 P
    have h1 := cellCoarse_normalized_le_rough U g ν s hν hνs P hp hq
    have h2 : 0 ≤ 3*s+8*s⁻¹*cellFaceMeanSq U g :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) (cellFaceMeanSq_nonneg U g))
    have h3 := (sq_le_sq₀ h0 h2).mpr h1
    have h4 : Q g ^ 2 ≤ 18*s^2+c*(cellFaceMeanSq U g)^2 := by
      dsimp only [c]
      nlinarith only [h3,sq_nonneg (3*s-8*s⁻¹*cellFaceMeanSq U g)]
    have h5 : cellFaceMeanSq U g ^ 2 ≤ T g := by
      simpa only [T,show (1:ℕ)+1=2 by decide,show (2:ℕ)*2=4 by decide] using
        cellFaceMeanSq_pow_le_mean_even U g 1
    exact h4.trans (add_scaled_le_add_scaled (18*s^2) h5 hc)
  have hcard : (Fintype.card (Face U) : ℝ) = area U := by
    simp [Face,area,Fintype.card_prod]
  have hT : (∫ a, T (A.toFun a) ∂μ) ≤ C := by
    dsimp only [T]
    rw [integral_const_mul,integral_finsetSum Finset.univ]
    · calc
        _ ≤ (area U)⁻¹ * ∑ _z : Face U, C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hC z)
            (inv_nonneg.mpr (area_pos U).le)
        _ = C := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
          field_simp [area_ne_zero U]
    · intro z _
      exact A.integrable_comp (fun g => g z^4)
  change (∫ a, Q (A.toFun a)^2 ∂μ) ≤ _
  calc
    _ ≤ ∫ a, 18*s^2+c*T (A.toFun a) ∂μ :=
      integral_mono (A.integrable_comp fun g => Q g^2)
        (A.integrable_comp fun g => 18*s^2+c*T g) (fun a => hpoint (A.toFun a))
    _ = 18*s^2+c*(∫ a, T (A.toFun a) ∂μ) := by
      rw [integral_add (integrable_const _) (A.integrable_comp fun g => c*T g),
        integral_const_mul,integral_const]
      simp
      rw [integral_const_mul]
    _ ≤ _ := add_scaled_le_add_scaled (18*s^2) hT hc

/-- Uniform normalized rough second moment on the original fixed-phase,
fixed-offset cell field. The fourth face moments are those of the same
physical-component sign law; no independence assumption is imposed. -/
theorem exists_nativeFixedPhase_normalizedCoarse_sq_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (σ : Phase) (U : Rect)
      (θ : GridOffset U) (x : Lattice) (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s)
      (P : Datum2), (N+1 : ℝ) ≤ L*s^2 →
      ‖WithLp.fst P‖^2 ≤ s⁻¹ → ‖WithLp.snd P‖^2 ≤ s →
      (∫ ω, (inner ℝ P (CelisoDuality.cellCoarse U
        (augmentedCellFaceData (cumulativeAugmentedFaceField D
          (actualOddFiniteField D E hradius) N) U ((ω,σ),θ) x)
        ν (by linarith) P))^2 ∂D.π) ≤ C*s^2 := by
  obtain ⟨C,hC,hbound⟩ :=
    exists_cumulativeOriginalNormalizedValue_even_bound D E hradius hcross S 2 (by norm_num)
  refine ⟨18+128*C*L^2,by positivity,?_⟩
  intro N σ U θ x ν s hν hνs P hN hp hq
  have hs0 : 0 < s := by linarith
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  let A := phaseCellDataFixedMapOfFiniteRange G hrange σ U θ x
  have hface (z : Face U) : (∫ ω, A.toFun ω z^4 ∂D.π) ≤ C*(N+1:ℝ)^2 := by
    change (∫ ω, ((cumulativeNormalizedPhaseField D hfinite N).toFun σ ω
      (cellAnchor U θ x+((z.1.val:ℤ),(z.2.val:ℤ))))^(2*2) ∂D.π) ≤ _
    rw [integral_cumulativePhase_even_eq_original]
    exact hbound N _
  have h := integral_normalizedCoarse_sq_le D.π U A ν s hν hνs P hp hq hface
  have hN2 : (N+1:ℝ)^2 ≤ (L*s^2)^2 :=
    (sq_le_sq₀ (by positivity) (mul_nonneg hL (sq_nonneg s))).mpr hN
  have hc : 0 ≤ 128*(s⁻¹)^2*C := by positivity
  calc
    _ ≤ 18*s^2+128*(s⁻¹)^2*(C*(N+1:ℝ)^2) := h
    _ ≤ 18*s^2+128*(s⁻¹)^2*(C*(L*s^2)^2) := by
      exact add_scaled_le_add_scaled (18*s^2)
        (mul_le_mul_of_nonneg_left hN2 hC.le) (by positivity)
    _ = _ := by field_simp [hs0.ne']


end
end SquareIce.InfiniteVolume.NativeO3LocalMoments
