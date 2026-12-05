import SquareIce.Analysis.O2CoherentBandMoments
import SquareIce.Components.ActualOrderedCrossingStatistics

set_option warningAsError true
set_option maxHeartbeats 800000

/-! Development candidate. The deterministic component geometry need
hold only on the common probability-one finite-component event.
All conclusions refer to the original actual count and band fields. -/

open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open SquareIce Environment

namespace SquareIce.TorusLimit.O1AECount

open InfiniteVolume ComponentBandBridge
open SquareIce.OrderedRectangleCrossings
noncomputable section

def AEInterface (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π) : Prop :=
  ∀ (x : Lattice) (t : ℝ), 32 ≤ t →
    ∀ᵐ ω ∂D.π, sourceSameScaleCount (normalizedHeight ω) x t ≤
      2 + ∑ d, E.Z ω x t d

/-- A pointwise-bounded representative equal to the original count a.e.
The original field itself is not changed. -/
def countData (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π) :
    ComponentCountData Environment Lattice Lattice D.π where
  toCrossingArmTails := E
  N := fun ω x t =>
    if 32 ≤ t then min (sourceSameScaleCount (normalizedHeight ω) x t)
      (2 + ∑ d, E.Z ω x t d)
    else sourceSameScaleCount (normalizedHeight ω) x t
  smallScaleBound := sourceSmallScaleBound
  large_scale_interface := by
    intro ω x t ht
    simp only [if_pos ht]
    exact min_le_right _ _
  small_scale_interface := by
    intro ω x t ht hts
    simp only [if_neg (not_le.mpr hts)]
    exact sourceSameScaleCount_le_small (normalizedHeight ω) x ht hts

theorem countData_ae_eq (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : AEInterface D E) (x : Lattice) (t : ℝ) :
    (fun ω => (countData D E).N ω x t) =ᵐ[D.π]
      fun ω => sourceSameScaleCount (normalizedHeight ω) x t := by
  by_cases ht : 32 ≤ t
  · filter_upwards [hcross x t ht] with ω hw
    simp [countData, ht, min_eq_left hw]
  · exact ae_of_all _ (fun ω => by simp [countData, ht])

/-- The actual count tail transfers by a.e. equality, so no measurability
assumption is needed on the representative used for the pointwise bound. -/
theorem measure_sourceSameScaleCount_ge_le_exp (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : AEInterface D E)
    (x : Lattice) {t : ℝ} (ht : 1 ≤ t) (m : ℕ) :
    D.π {ω | m ≤ sourceSameScaleCount (normalizedHeight ω) x t} ≤
      ENNReal.ofReal (ComponentCountData.uniformTailPrefactor
          (countData D E) *
        Real.exp (-ComponentCountData.countRate
          (countData D E) * (m : ℝ))) := by
  have heq : {ω | m ≤ sourceSameScaleCount (normalizedHeight ω) x t} =ᵐ[D.π]
      {ω | m ≤ (countData D E).N ω x t} := by
    filter_upwards [countData_ae_eq D E hcross x t] with ω hw
    apply propext
    change m ≤ sourceSameScaleCount (normalizedHeight ω) x t ↔
      m ≤ (countData D E).N ω x t
    rw [hw]
  rw [measure_congr heq]
  exact (countData D E).measure_count_ge_le_exp x ht m

theorem exists_uniform_sourceSameScaleCount_momentBound (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : AEInterface D E) (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (t : ℝ), 1 ≤ t →
      (∫ ω, (sourceSameScaleCount (normalizedHeight ω) x t : ℝ)^p ∂D.π) ≤ Cp := by
  let A := countData D E
  let C := ComponentCountData.uniformTailPrefactor A
  let c := ComponentCountData.countRate A
  let T (x : Lattice) (t : ℝ) (ht : 1 ≤ t) : NatExponentialTail Environment D.π := {
    N := fun ω => sourceSameScaleCount (normalizedHeight ω) x t
    measurable_N := measurable_sourceSameScaleCount x t
    C := C
    c := c
    C_pos := ComponentCountData.uniformTailPrefactor_pos A
    c_pos := ComponentCountData.countRate_pos A
    tail := fun m => measure_sourceSameScaleCount_ge_le_exp D E hcross x ht m }
  -- The bound is a function only of the two tail constants, not of x,t.
  refine ⟨(T 0 1 le_rfl).momentBound p,
    (T 0 1 le_rfl).momentBound_pos p, ?_⟩
  intro x t ht
  exact (T x t ht).integral_moment_le p

theorem exists_uniform_sourceDyadicEnergy_momentBound (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : AEInterface D E) (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (j : ℕ),
      (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p ∂D.π) ≤ Cp := by
  obtain ⟨Cn, hCn, hmoment⟩ :=
    exists_uniform_sourceSameScaleCount_momentBound D E hcross p
  refine ⟨(36 : ℝ) ^ p + (4 : ℝ) ^ p * Cn, by positivity, ?_⟩
  intro x j
  cases j with
  | zero =>
      have hpoint (ω : Environment) :
          (sourceDyadicEnergy (normalizedHeight ω) x 0) ^ p ≤ (36 : ℝ) ^ p :=
        pow_le_pow_left₀ (sourceDyadicEnergy_nonneg _ _ _)
          (sourceDyadicEnergy_zero_le_thirtySix _ _) p
      calc
        (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x 0) ^ p ∂D.π) ≤
            ∫ _ω : Environment, (36 : ℝ) ^ p ∂D.π :=
          integral_mono_of_nonneg
            (ae_of_all _ (fun ω => pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _))
            (integrable_const _) (ae_of_all _ hpoint)
        _ = (36 : ℝ) ^ p := by simp
        _ ≤ (36 : ℝ) ^ p + (4 : ℝ) ^ p * Cn :=
          le_add_of_nonneg_right (mul_nonneg (by positivity) hCn.le)
  | succ j =>
      have ht : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
      let A := countData D E
      let T : NatExponentialTail Environment D.π := {
        N := fun ω => sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1))
        measurable_N := measurable_sourceSameScaleCount x _
        C := ComponentCountData.uniformTailPrefactor A
        c := ComponentCountData.countRate A
        C_pos := ComponentCountData.uniformTailPrefactor_pos A
        c_pos := ComponentCountData.countRate_pos A
        tail := by
          intro m
          exact measure_sourceSameScaleCount_ge_le_exp D E hcross x ht m }
      have hNi : Integrable (fun ω =>
          (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p) D.π :=
        T.integrable_moment p
      have hpoint (ω : Environment) :
          (sourceDyadicEnergy (normalizedHeight ω) x (j + 1)) ^ p ≤
            (4 : ℝ) ^ p *
              (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p := by
        have hp := pow_le_pow_left₀ (sourceDyadicEnergy_nonneg _ _ _)
          (sourceDyadicEnergy_succ_le_four_mul_sourceSameScaleCount
            (normalizedHeight ω) x j) p
        simpa only [mul_pow] using hp
      have hg : Integrable (fun ω => (4 : ℝ) ^ p *
          (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p) D.π :=
        hNi.const_mul _
      calc
        (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x (j + 1)) ^ p ∂D.π) ≤
            ∫ ω, (4 : ℝ) ^ p *
              (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p ∂D.π :=
          integral_mono_of_nonneg
            (ae_of_all _ (fun ω => pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _))
            hg (ae_of_all _ hpoint)
        _ = (4 : ℝ) ^ p * ∫ ω,
              (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p ∂D.π :=
          integral_const_mul _ _
        _ ≤ (4 : ℝ) ^ p * Cn := by
          exact mul_le_mul_of_nonneg_left (hmoment x _ ht) (by positivity)
        _ ≤ (36 : ℝ) ^ p + (4 : ℝ) ^ p * Cn :=
          le_add_of_nonneg_left (by positivity)


theorem integrable_sourceDyadicEnergy_pow (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : AEInterface D E)
    (x : Lattice) (j p : ℕ) :
    Integrable (fun ω => (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p) D.π := by
  have hmeas : AEStronglyMeasurable
      (fun ω => (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p) D.π :=
    ((measurable_sourceDyadicEnergy x j).pow_const p).aestronglyMeasurable
  cases j with
  | zero =>
      apply Integrable.of_bound hmeas ((36 : ℝ) ^ p)
      filter_upwards [] with ω
      rw [Real.norm_eq_abs, abs_of_nonneg
        (pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _)]
      exact pow_le_pow_left₀ (sourceDyadicEnergy_nonneg _ _ _)
        (sourceDyadicEnergy_zero_le_thirtySix _ _) p
  | succ j =>
      have ht : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
      let A := countData D E
      let T : NatExponentialTail Environment D.π := {
        N := fun ω => sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1))
        measurable_N := measurable_sourceSameScaleCount x _
        C := ComponentCountData.uniformTailPrefactor A
        c := ComponentCountData.countRate A
        C_pos := ComponentCountData.uniformTailPrefactor_pos A
        c_pos := ComponentCountData.countRate_pos A
        tail := by
          intro m
          exact measure_sourceSameScaleCount_ge_le_exp D E hcross x ht m }
      have hNi : Integrable (fun ω =>
          (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p) D.π :=
        T.integrable_moment p
      have hg : Integrable (fun ω => (4 : ℝ) ^ p *
          (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p) D.π :=
        hNi.const_mul _
      apply Integrable.mono' hg hmeas
      filter_upwards [] with ω
      rw [Real.norm_eq_abs, abs_of_nonneg
        (pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _)]
      have hpow := pow_le_pow_left₀ (sourceDyadicEnergy_nonneg _ _ _)
        (sourceDyadicEnergy_succ_le_four_mul_sourceSameScaleCount
          (normalizedHeight ω) x j) p
      simpa only [mul_pow] using hpow


end
end SquareIce.TorusLimit.O1AECount

namespace SquareIce.Analysis.O2CoherentBandMoments

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.CumulativePhysicalCovarianceRange

noncomputable section

theorem coherent_integral_originalEvenMoment_add_two_le_ae
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (p j : ℕ) (x : Lattice) :
    0 ≤ (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite (j + 2)) x ω) ^ (2 * p) ∂D.π) ∧
    (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite (j + 2)) x ω) ^ (2 * p) ∂D.π) ≤
      (ComponentSigns.oddDF p : ℝ) *
        ∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x (j + 1)) ^ p ∂D.π := by
  classical
  let n := j + 2
  let B := AEActualBandData.dyadicBand D hfinite n
  let s := commonDyadicCylinder D hfinite n n x x
  let C := (s.card : ℝ) * (2 * |dyadicScale n|)
  let K := C ^ (2 * p)
  let F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ := fun {ω} h =>
    fun ε => conditionalNormalizedBand (dyadicScale n) s h x ε ^ (2 * p)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hbound : ∀ {ω : Environment} (h : GoodSeeds s ω) ε, |F h ε| ≤ K := by
    intro ω h ε
    dsimp only [F, K]
    rw [abs_of_nonneg (Even.pow_nonneg ⟨p, by omega⟩ _)]
    simpa only [BandMoments.abs_pow_two_mul, C] using pow_le_pow_left₀ (abs_nonneg _)
      (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le
        (dyadicScale n) s h x ε) (2 * p)
  have hleft (ω : Environment) (hgood : GoodSeeds s ω) :
      (if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0) =
        (AEActualBandData.normalizedValue B x ω) ^ (2 * p) := by
    rw [dif_pos hgood]
    dsimp only [F, B, s]
    rw [conditionalNormalizedBand_actual_eq_normalizedValue_left
      D hfinite n n x x hgood]
  have hleft_ae : (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) =ᵐ[D.π]
      fun ω => (AEActualBandData.normalizedValue B x ω) ^ (2 * p) := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hgood
    exact hleft ω hgood
  have hprod : Integrable (fun ω =>
      (AEActualBandData.normalizedValue B x ω) ^ (2 * p)) D.π := by
    apply Integrable.of_bound
      ((AEActualBandData.measurable_normalizedValue B x).pow_const
        (2 * p)).aestronglyMeasurable (B.sameScaleValueBound ^ (2 * p))
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg ⟨p, by omega⟩ _)]
    simpa only [BandMoments.abs_pow_two_mul] using pow_le_pow_left₀ (abs_nonneg _)
      (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B x ω) (2 * p)
  have hint : Integrable (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) D.π := hprod.congr hleft_ae.symm
  have hcoherent : SelectedFieldCoherent F := by
    intro ω ζ hω hζ hgeom ε
    dsimp only [F]
    exact congrArg (fun v : ℝ => v ^ (2 * p))
      (selectedFieldCoherent_conditionalNormalizedBand (dyadicScale n) s x
        hω hζ hgeom ε)
  let G : SelectedSignObservable s K := ⟨F, hbound, hcoherent⟩
  have hfair := S.fair_sign_observable s K G Set.univ
    MeasurableSet.univ (by simpa only [Measure.restrict_univ] using hint)
  rw [Measure.restrict_univ] at hfair
  change (∫ ω, if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0 ∂D.π) =
    ∫ ω, if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool, F h ε) else 0 ∂D.π at hfair
  have hsource := ae_physicalSameScaleMoment_add_two_eq_sourceDyadicEnergy_succ
    D hfinite j x
  have hright_le (ω : Environment) :
      (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F h ε) else 0) ≤
      (ComponentSigns.oddDF p : ℝ) *
        (physicalSameScaleMoment D hfinite n x x ω) ^ p := by
    by_cases hgood : GoodSeeds s ω
    · rw [dif_pos hgood, physicalSameScaleMoment_of_good D hfinite n x x hgood]
      exact expect_conditionalNormalizedBand_pow_two_mul_le
        (dyadicScale n) s hgood x p
    · rw [dif_neg hgood]
      unfold physicalSameScaleMoment
      dsimp only [s] at hgood ⊢
      rw [dif_neg hgood]
      positivity
  have hright_nonneg (ω : Environment) : 0 ≤
      (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F h ε) else 0) := by
    by_cases hgood : GoodSeeds s ω
    · rw [dif_pos hgood]
      exact Finset.expect_nonneg (fun ε _ => Even.pow_nonneg ⟨p, by omega⟩ _)
    · rw [dif_neg hgood]
  have hright_int : Integrable (fun ω => (ComponentSigns.oddDF p : ℝ) *
      (physicalSameScaleMoment D hfinite n x x ω) ^ p) D.π := by
    apply Integrable.congr
      ((SquareIce.TorusLimit.O1AECount.integrable_sourceDyadicEnergy_pow D E hcross x (j + 1) p).const_mul
        (ComponentSigns.oddDF p : ℝ))
    filter_upwards [hsource] with ω hω
    change (ComponentSigns.oddDF p : ℝ) *
      (sourceDyadicEnergy (normalizedHeight ω) x (j + 1)) ^ p = _
    dsimp only [n]
    rw [hω]
  have hmoment : (∫ ω, (AEActualBandData.normalizedValue B x ω) ^ (2 * p) ∂D.π) =
      ∫ ω, (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F h ε) else 0) ∂D.π := by
    calc
      _ = ∫ ω, (if h : GoodSeeds s ω then
          F h (actualComponentSigns h) else 0) ∂D.π := integral_congr_ae hleft_ae.symm
      _ = _ := hfair
  have hzero : 0 ≤ ∫ ω, (AEActualBandData.normalizedValue B x ω) ^ (2 * p) ∂D.π :=
    integral_nonneg (fun ω => Even.pow_nonneg ⟨p, by omega⟩ _)
  refine ⟨hzero, ?_⟩
  rw [hmoment]
  calc
    _ ≤ ∫ ω, (ComponentSigns.oddDF p : ℝ) *
        (physicalSameScaleMoment D hfinite n x x ω) ^ p ∂D.π :=
      integral_mono_of_nonneg (ae_of_all _ hright_nonneg) hright_int
        (ae_of_all _ hright_le)
    _ = (ComponentSigns.oddDF p : ℝ) *
        ∫ ω, (physicalSameScaleMoment D hfinite n x x ω) ^ p ∂D.π :=
      integral_const_mul _ _
    _ = (ComponentSigns.oddDF p : ℝ) *
        ∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x (j + 1)) ^ p ∂D.π := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hsource] with ω hω
      rw [hω]


/-- The E5 source-energy moment bound becomes a uniform bound on every actual
positive native band moment, with the explicit Khintchine factor. -/
theorem coherent_exists_uniform_originalEvenMoment_add_two_bound_ae
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D) (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (j : ℕ),
      0 ≤ (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) (j + 2))
          x ω) ^ (2 * p) ∂D.π) ∧
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) (j + 2))
          x ω) ^ (2 * p) ∂D.π) ≤ Cp := by
  obtain ⟨Cs, hCs, hsource⟩ := SquareIce.TorusLimit.O1AECount.exists_uniform_sourceDyadicEnergy_momentBound
    D E hcross p
  let hfinite := actualOddFiniteField D E hradius
  refine ⟨(ComponentSigns.oddDF p : ℝ) * Cs,
    mul_pos (by exact_mod_cast ComponentSigns.oddDF_pos p) hCs, fun x j => ?_⟩
  have hmain := coherent_integral_originalEvenMoment_add_two_le_ae D E hcross S hfinite p j x
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hsource x (j + 1)) (by positivity)

theorem coherent_exists_uniform_originalEvenMoment_allLevels_bound_ae
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D) (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (n : ℕ) (x : Lattice),
      0 ≤ (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) n)
          x ω) ^ (2 * p) ∂D.π) ∧
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) n)
          x ω) ^ (2 * p) ∂D.π) ≤ Cp := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨Cs, hCs, hbound⟩ := coherent_exists_uniform_originalEvenMoment_add_two_bound_ae
    D E hradius hcross S p
  let K0 := (AEActualBandData.dyadicBand D hfinite 0).sameScaleValueBound ^ (2 * p)
  let K1 := (AEActualBandData.dyadicBand D hfinite 1).sameScaleValueBound ^ (2 * p)
  have hK0 : 0 ≤ K0 := by
    dsimp only [K0]
    exact pow_nonneg (AEActualBandData.dyadicBand D hfinite 0).sameScaleValueBound_nonneg _
  have hK1 : 0 ≤ K1 := by
    dsimp only [K1]
    exact pow_nonneg (AEActualBandData.dyadicBand D hfinite 1).sameScaleValueBound_nonneg _
  refine ⟨K0 + K1 + Cs, by positivity, fun n x => ?_⟩
  rcases n with _ | _ | j
  · have h := integral_originalEvenMoment_le_sameScaleValueBound_pow D hfinite 0 p x
    exact ⟨h.1, h.2.trans (by dsimp only [K0, K1, hfinite]; linarith)⟩
  · have h := integral_originalEvenMoment_le_sameScaleValueBound_pow D hfinite 1 p x
    exact ⟨h.1, h.2.trans (by dsimp only [K0, K1, hfinite]; linarith)⟩
  · have h := hbound x j
    exact ⟨h.1, h.2.trans (by dsimp only [K0, K1, hfinite]; linarith)⟩


end
end SquareIce.Analysis.O2CoherentBandMoments
