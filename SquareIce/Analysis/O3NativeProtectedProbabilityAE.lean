import SquareIce.Analysis.O3ProtectedCellEvent
import SquareIce.Analysis.CumulativeQaddUpper
import SquareIce.Analysis.RealRadiusCumulativeBridge
import SquareIce.Components.RealPlanarRadiusCutoff
import SquareIce.Components.O1PhysicalCrossingInterface
import SquareIce.Components.O1UnpinnedContinuousNesting

set_option warningAsError true
set_option autoImplicit false

/-! # Protected changing-cell probability under the unpinned source -/

open scoped ENNReal ProbabilityTheory
open MeasureTheory Set

namespace SquareIce.ComponentBandBridge.O3NativeProtectedProbability

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CompatibleO1.CoherentConsumer ComponentNormalized ComponentNormalized.ProtectiveTail
open CumulativeChangingCellGauge CumulativeChangingCellFirstDefect O3ChangingCellRecursion
open SquareIce.Analysis.O2CoherentBandMoments SquareIce.Analysis.CumulativeQaddUpper
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid
open SquareIce.UnpinnedDKKLM

noncomputable section

/-- We bound the squared interval at one phase and one point using the
single-band bounds and the vanishing cross moments of distinct bands. -/
theorem integrable_and_integral_cumulativeIntervalPhaseValue_sq_le
    (D : StationaryModel) (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (M N : ℕ) (σ : Phase) (x : Lattice) {K : ℝ}
    (hsecond : ∀ (n : ℕ) (y : Lattice),
      (∫ ω, AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) y ω ^ 2 ∂D.π) ≤ K) :
    Integrable (fun ω => cumulativeIntervalPhaseValue D hfinite M N σ x ω ^ 2) D.π ∧
      (∫ ω, cumulativeIntervalPhaseValue D hfinite M N σ x ω ^ 2 ∂D.π) ≤
        ((N - M : ℕ) : ℝ) * K := by
  let I := Finset.Ico (M + 1) (N + 1)
  let f (n : ℕ) (ω : Environment) :=
    normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ x ω
  have hLp (n : ℕ) : MemLp (f n) 2 D.π :=
    memLp_normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ x 2
  have hprod (m n : ℕ) : Integrable (fun ω => f m ω * f n ω) D.π :=
    (hLp m).integrable_mul (hLp n)
  have hsum (m : ℕ) : Integrable (fun ω => ∑ n ∈ I, f m ω * f n ω) D.π :=
    integrable_finsetSum I (fun n _ => hprod m n)
  have hpoint (ω : Environment) :
      cumulativeIntervalPhaseValue D hfinite M N σ x ω ^ 2 =
        ∑ m ∈ I, ∑ n ∈ I, f m ω * f n ω := by
    change (∑ n ∈ I, f n ω) ^ 2 = _
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  refine ⟨(integrable_finsetSum I (fun m _ => hsum m)).congr
    (ae_of_all _ fun ω => (hpoint ω).symm), ?_⟩
  calc
    _ = ∫ ω, (∑ m ∈ I, ∑ n ∈ I, f m ω * f n ω) ∂D.π :=
      integral_congr_ae (ae_of_all _ hpoint)
    _ = ∑ m ∈ I, ∑ n ∈ I, ∫ ω, f m ω * f n ω ∂D.π := by
      rw [integral_finsetSum I (fun m _ => hsum m)]
      exact Finset.sum_congr rfl fun m _ => integral_finsetSum I (fun n _ => hprod m n)
    _ = ∑ m ∈ I, ∫ ω, f m ω ^ 2 ∂D.π := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.sum_eq_single_of_mem m hm (fun n _ hnm =>
        coherent_integral_originalPhaseCrossMoment_of_ne S hfinite hnm.symm σ x x)]
      simp only [pow_two, f]
    _ ≤ ∑ _m ∈ I, K := by
      refine Finset.sum_le_sum fun n _ => ?_
      let z := phaseAnchor σ
      let g (ω : Environment) :=
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
          (x - z) ω ^ 2
      calc
        _ = ∫ ω, g (SquareIce.translate z ω) ∂D.π := rfl
        _ = ∫ ω, g ω ∂D.π :=
          MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) g
        _ ≤ K := hsecond n (x - z)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, I, Nat.card_Ico]
      rw [Nat.add_sub_add_right]

/-- We combine circuit protection with the interval second-moment bound
under the stationary law with its checkerboard phase. -/
theorem measureReal_cumulativeOuterConstantCapEvent_compl_le_of_firstDefect_coherent
    (D : StationaryModel) (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (M N : ℕ) (U : Rect) {K : ℝ}
    (hsecond : ∀ (n : ℕ) (y : Lattice),
      (∫ ω, AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) y ω ^ 2 ∂D.π) ≤ K)
    {β R r : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β))
    (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1))
    {κ : ℝ} (hκ : 0 < κ) :
    (law D).real (cumulativeOuterConstantCapEvent D hfinite M N U κ)ᶜ ≤
      2 * (r / R) ^ β + (((N - M : ℕ) : ℝ) * K) / κ ^ 2 := by
  apply measureReal_cumulativeOuterConstantCapEvent_compl_le_of_phase D hfinite M N U κ
  intro σ
  have hfloor : ⌊r⌋₊ ≤ ⌊R⌋₊ := Nat.floor_mono (by linarith)
  have hgeom := measureReal_cumulativeCellConstantBetween_compl_le_of_firstDefect
    D hfinite M N σ U 0 0 hβ hfirst hr hrR hmr hnr (hmr.trans hfloor) (hnr.trans hfloor) hscale
  have hmom := integrable_and_integral_cumulativeIntervalPhaseValue_sq_le
    D S hfinite M N σ (cellAnchor U 0 0) hsecond
  exact measureReal_compl_inter_abs_le D.π _ _ hgeom hmom.1 hmom.2 hκ

/-- We obtain the failure bound with one second-moment constant for all
cutoffs, cells and caps under the same unpinned source law. -/
theorem exists_measureReal_cumulativeOuterConstantCapEvent_compl_le_of_source
    {Ωs : Type*} [MeasurableSpace Ωs] {D : StationaryModel} {μ : Measure Ωs}
    {arrows : Ωs → Environment} {height : Ωs → Lattice → ℤ}
    (A : SourceInput D μ arrows height) (S : CoherentE3Input D) :
    let hfinite := actualOddFiniteField D (toCrossingArmTails A)
      (actualRadiusCircuitInterface_of_source A)
    ∃ K : ℝ, 0 < K ∧ ∀ (M N : ℕ) (U : Rect) {R r : ℝ},
      4 ≤ r → r ≤ R / 2 → U.m ≤ ⌊r⌋₊ → U.n ≤ ⌊r⌋₊ →
      1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1) → ∀ {κ : ℝ}, 0 < κ →
      (law D).real (cumulativeOuterConstantCapEvent D hfinite M N U κ)ᶜ ≤
        2 * (r / R) ^ A.beta + (((N - M : ℕ) : ℝ) * K) / κ ^ 2 := by
  let E := toCrossingArmTails A
  let hradius := actualRadiusCircuitInterface_of_source A
  let hfinite := actualOddFiniteField D E hradius
  have hcross : O1AECount.AEInterface D E :=
    O1PhysicalNesting.CommonPlane.UnpinnedSource.aeInterface A hfinite
  obtain ⟨K, hK, hsecond⟩ := coherent_exists_uniform_originalEvenMoment_allLevels_bound_ae
    D E hradius hcross S 1
  refine ⟨K, hK, fun M N U _ _ hr hrR hmr hnr hscale _ hκ => ?_⟩
  exact measureReal_cumulativeOuterConstantCapEvent_compl_le_of_firstDefect_coherent
    D S hfinite M N U (fun n y => by simpa only [mul_one] using (hsecond n y).2)
    A.beta_pos (fun a _ _ hi ho => measure_twoOrientationNestedCircuit_compl_le_of_source A a hi ho)
    hr hrR hmr hnr hscale hκ

/-- We choose the inner radius from the side lengths and the outer radius
from the lower cutoff scale, retaining the explicit dependence on the cap. -/
theorem exists_measureReal_cumulativeOuterConstantCapEvent_compl_le_at_scale_of_source
    {Ωs : Type*} [MeasurableSpace Ωs] {D : StationaryModel} {μ : Measure Ωs}
    {arrows : Ωs → Environment} {height : Ωs → Lattice → ℤ}
    (A : SourceInput D μ arrows height) (S : CoherentE3Input D) :
    let hfinite := actualOddFiniteField D (toCrossingArmTails A)
      (actualRadiusCircuitInterface_of_source A)
    ∃ K : ℝ, 0 < K ∧ ∀ (M N : ℕ) (U : Rect),
      let r := max 4 (max (U.m : ℝ) (U.n : ℝ))
      let R := dyadicScale (M + 1) / 8
      r ≤ R / 2 → ∀ {κ : ℝ}, 0 < κ →
      (law D).real (cumulativeOuterConstantCapEvent D hfinite M N U κ)ᶜ ≤
        2 * (r / R) ^ A.beta + (((N - M : ℕ) : ℝ) * K) / κ ^ 2 := by
  obtain ⟨K, hK, hprob⟩ := exists_measureReal_cumulativeOuterConstantCapEvent_compl_le_of_source A S
  refine ⟨K, hK, fun M N U => ?_⟩
  dsimp only
  let r := max 4 (max (U.m : ℝ) (U.n : ℝ))
  let R := dyadicScale (M + 1) / 8
  intro hrR κ hκ
  change r ≤ R / 2 at hrR
  have hr : 4 ≤ r := le_max_left _ _
  have hR : 0 < R := by linarith
  have hr₀ : 0 ≤ r := by linarith
  have hmr : U.m ≤ ⌊r⌋₊ := (Nat.le_floor_iff hr₀).2 ((le_max_left _ _).trans (le_max_right _ _))
  have hnr : U.n ≤ ⌊r⌋₊ := (Nat.le_floor_iff hr₀).2 ((le_max_right _ _).trans (le_max_right _ _))
  have hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1) := by
    have hfloor := Nat.floor_le hR.le
    have hR_eq : 8 * R = dyadicScale (M + 1) := by
      dsimp only [R]
      ring
    linarith
  exact hprob M N U hr hrR hmr hnr hscale hκ

/-- We obtain a uniform positive probability of protection using the
crossing and circuit estimates furnished by the same unpinned source. -/
theorem exists_one_quarter_le_measureReal_cumulativeOuterConstantCapEvent_of_source
    {Ωs : Type*} [MeasurableSpace Ωs] {D : StationaryModel} {μ : Measure Ωs}
    {arrows : Ωs → Environment} {height : Ωs → Lattice → ℤ}
    (A : SourceInput D μ arrows height) (S : CoherentE3Input D) :
    let hfinite := actualOddFiniteField D (toCrossingArmTails A)
      (actualRadiusCircuitInterface_of_source A)
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ {M N : ℕ}, M ≤ N → ∀ (U : Rect) {R r : ℝ},
      4 ≤ r → r ≤ R / 2 → U.m ≤ ⌊r⌋₊ → U.n ≤ ⌊r⌋₊ →
      1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1) →
      2 * (r / R) ^ A.beta ≤ 1 / 2 →
      1 / 4 ≤ (law D).real (cumulativeOuterConstantCapEvent D hfinite M N U
        (protectedPositiveCap Cs M N)) := by
  let hfinite := actualOddFiniteField D (toCrossingArmTails A)
    (actualRadiusCircuitInterface_of_source A)
  obtain ⟨K, hK, hbound⟩ := exists_measureReal_cumulativeOuterConstantCapEvent_compl_le_of_source A S
  let Cs := K / (ComponentSigns.oddDF 1 : ℝ)
  have hCs : 0 < Cs := div_pos hK oddDF_one_pos_real
  refine ⟨Cs, hCs, ?_⟩
  intro M N hMN U R r hr hrR hmr hnr hscale hgeom
  let κ := protectedPositiveCap Cs M N
  let good := cumulativeOuterConstantCapEvent D hfinite M N U κ
  have hprob := hbound M N U hr hrR hmr hnr hscale (protectedPositiveCap_pos hCs M N)
  have hJ : N - M ≤ BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) := by
    rw [BandMoments.bandJ, logb_two_pow_div_two_pow, ← Nat.cast_sub hMN, Nat.ceil_natCast]
    omega
  have hK_eq : (ComponentSigns.oddDF 1 : ℝ) * Cs = K := by
    dsimp only [Cs]
    field_simp [oddDF_one_pos_real.ne']
  have hcap : (((N - M : ℕ) : ℝ) * K) / κ ^ 2 ≤ 1 / 4 := by
    rw [← protectedPositiveCap_div_sq hCs M N]
    apply div_le_div_of_nonneg_right _ (sq_nonneg κ)
    rw [hK_eq, mul_comm ((N - M : ℕ) : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hJ) hK.le
  have hbad : (law D).real goodᶜ ≤ 3 / 4 := by
    exact hprob.trans (by linarith)
  have hmass : (law D).real good = 1 - (law D).real goodᶜ := by
    rw [measureReal_compl (measurableSet_cumulativeOuterConstantCapEvent D hfinite M N U κ),
      probReal_univ]
    ring
  change 1 / 4 ≤ (law D).real good
  linarith

/-- For cells whose side lengths are at most a fixed fraction of the lower
cutoff scale, we choose the circuit radii uniformly over both cutoffs. -/
theorem exists_one_quarter_le_measureReal_cumulativeOuterConstantCapEvent_at_scale_of_source
    {Ωs : Type*} [MeasurableSpace Ωs] {D : StationaryModel} {μ : Measure Ωs}
    {arrows : Ωs → Environment} {height : Ωs → Lattice → ℤ}
    (A : SourceInput D μ arrows height) (S : CoherentE3Input D) :
    let hfinite := actualOddFiniteField D (toCrossingArmTails A)
      (actualRadiusCircuitInterface_of_source A)
    ∃ c Cs : ℝ, 0 < c ∧ 0 < Cs ∧ ∀ {M N : ℕ}, M ≤ N → ∀ (U : Rect),
      max 4 (max (U.m : ℝ) (U.n : ℝ)) ≤ c * dyadicScale (M + 1) →
      1 / 4 ≤ (law D).real (cumulativeOuterConstantCapEvent D hfinite M N U
        (protectedPositiveCap Cs M N)) := by
  obtain ⟨Cs, hCs, hprob⟩ :=
    exists_one_quarter_le_measureReal_cumulativeOuterConstantCapEvent_of_source A S
  let J : ℝ := max 2 ((4 : ℝ) ^ A.beta⁻¹)
  have hJ₂ : 2 ≤ J := le_max_left _ _
  have hJ : 0 < J := by linarith
  have hpow : 4 ≤ J ^ A.beta := by
    calc
      (4 : ℝ) = ((4 : ℝ) ^ A.beta⁻¹) ^ A.beta :=
        (Real.rpow_inv_rpow (by norm_num) A.beta_pos.ne').symm
      _ ≤ J ^ A.beta := Real.rpow_le_rpow (by positivity) (le_max_right _ _) A.beta_pos.le
  let c : ℝ := 1 / (8 * J)
  have hc : 0 < c := by positivity
  refine ⟨c, Cs, hc, hCs, ?_⟩
  intro M N hMN U hsize
  let R := dyadicScale (M + 1) / 8
  let r := R / J
  have hR : 0 < R := div_pos (dyadicScale_pos _) (by norm_num)
  have hr₀ : 0 < r := div_pos hR hJ
  have hr_eq : r = c * dyadicScale (M + 1) := by
    dsimp only [r, R, c]
    field_simp [hJ.ne']
  have hmax : max 4 (max (U.m : ℝ) (U.n : ℝ)) ≤ r := hr_eq ▸ hsize
  have hr : 4 ≤ r := (le_max_left _ _).trans hmax
  have hrR : r ≤ R / 2 := div_le_div_of_nonneg_left hR.le (by norm_num) hJ₂
  have hmr : U.m ≤ ⌊r⌋₊ := (Nat.le_floor_iff hr₀.le).2
    ((le_max_left _ _).trans ((le_max_right _ _).trans hmax))
  have hnr : U.n ≤ ⌊r⌋₊ := (Nat.le_floor_iff hr₀.le).2
    ((le_max_right _ _).trans ((le_max_right _ _).trans hmax))
  have hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1) := by
    have hfloor := Nat.floor_le hR.le
    have hR_eq : 8 * R = dyadicScale (M + 1) := by
      dsimp only [R]
      ring
    linarith
  have hratio : r / R = J⁻¹ := by
    dsimp only [r]
    field_simp [hR.ne', hJ.ne']
  have hgeom : 2 * (r / R) ^ A.beta ≤ 1 / 2 := by
    rw [hratio, Real.inv_rpow hJ.le, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hJ _)).2
    linarith
  exact hprob hMN U hr hrR hmr hnr hscale hgeom

/-- We choose a cell-to-cutoff ratio and a cap for any positive tolerance.
The second-moment constant is uniform in the tolerance and both cutoffs. -/
theorem exists_measureReal_cumulativeOuterConstantCapEvent_compl_le_tolerance_of_source
    {Ωs : Type*} [MeasurableSpace Ωs] {D : StationaryModel} {μ : Measure Ωs}
    {arrows : Ωs → Environment} {height : Ωs → Lattice → ℤ}
    (A : SourceInput D μ arrows height) (S : CoherentE3Input D) :
    let hfinite := actualOddFiniteField D (toCrossingArmTails A)
      (actualRadiusCircuitInterface_of_source A)
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ (M N : ℕ) (U : Rect),
        max 4 (max (U.m : ℝ) (U.n : ℝ)) ≤ c * dyadicScale (M + 1) →
        (law D).real (cumulativeOuterConstantCapEvent D hfinite M N U
          (Real.sqrt (2 * K * (((N - M : ℕ) : ℝ) + 1) / ε)))ᶜ ≤ ε := by
  obtain ⟨K, hK, hprob⟩ :=
    exists_measureReal_cumulativeOuterConstantCapEvent_compl_le_at_scale_of_source A S
  refine ⟨K, hK, fun ε hε => ?_⟩
  let J : ℝ := max 2 ((4 / ε) ^ A.beta⁻¹)
  have hJ₂ : 2 ≤ J := le_max_left _ _
  have hJ : 0 < J := by linarith
  have hpow : 4 / ε ≤ J ^ A.beta := by
    calc
      _ = ((4 / ε) ^ A.beta⁻¹) ^ A.beta :=
        (Real.rpow_inv_rpow (by positivity) A.beta_pos.ne').symm
      _ ≤ J ^ A.beta := Real.rpow_le_rpow (by positivity) (le_max_right _ _) A.beta_pos.le
  let c : ℝ := 1 / (8 * J)
  refine ⟨c, by positivity, fun M N U hsize => ?_⟩
  let r := max 4 (max (U.m : ℝ) (U.n : ℝ))
  let R := dyadicScale (M + 1) / 8
  have hR : 0 < R := div_pos (dyadicScale_pos _) (by norm_num)
  have hr₀ : 0 ≤ r := le_trans (by norm_num : (0 : ℝ) ≤ 4) (le_max_left _ _)
  have hrJ : r ≤ R / J := by
    calc
      _ ≤ c * dyadicScale (M + 1) := hsize
      _ = _ := by
        dsimp only [c, R]
        field_simp [hJ.ne']
  have hrR : r ≤ R / 2 := hrJ.trans (div_le_div_of_nonneg_left hR.le (by norm_num) hJ₂)
  have hratio : r / R ≤ J⁻¹ := (div_le_iff₀ hR).2
    (by simpa only [div_eq_mul_inv, mul_comm] using hrJ)
  have hgeom : 2 * (r / R) ^ A.beta ≤ ε / 2 := by
    calc
      _ ≤ 2 * J⁻¹ ^ A.beta := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg hr₀ hR.le) hratio A.beta_pos.le) (by norm_num)
      _ = 2 / (J ^ A.beta) := by rw [Real.inv_rpow hJ.le, div_eq_mul_inv]
      _ ≤ ε / 2 := (div_le_iff₀ (Real.rpow_pos_of_pos hJ _)).2 (by
        calc
          (2 : ℝ) = ε / 2 * (4 / ε) := by
            field_simp [hε.ne']
            norm_num
          _ ≤ ε / 2 * J ^ A.beta := mul_le_mul_of_nonneg_left hpow (by positivity))
  let n : ℝ := ((N - M : ℕ) : ℝ)
  let κ := Real.sqrt (2 * K * (n + 1) / ε)
  have hn : 0 ≤ n := by positivity
  have hκ₂ : 0 < 2 * K * (n + 1) / ε := by positivity
  have hκ : 0 < κ := Real.sqrt_pos.2 hκ₂
  have hcap : n * K / κ ^ 2 ≤ ε / 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hκ)).2
    rw [show κ ^ 2 = 2 * K * (n + 1) / ε from Real.sq_sqrt hκ₂.le]
    calc
      _ ≤ K * (n + 1) := by nlinarith
      _ = _ := by field_simp [hε.ne']
  refine (hprob M N U hrR hκ).trans ?_
  change 2 * (r / R) ^ A.beta + n * K / κ ^ 2 ≤ ε
  linarith only [hgeom, hcap]

/-- The planar interval between the two shifted dyadic endpoints has exactly
the added value used by the changing-cell condition. -/
theorem planarIntervalPhaseField_eq_cumulativeIntervalPhaseValue
    (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {M N B : ℕ} (hMN : M ≤ N) (hbox : (2 : ℝ) ^ N ≤ (B : ℝ) + 1)
    (σ : Phase) (ω : Environment) (x : Lattice) :
    let I := Ioc ((2 : ℝ) ^ M + 2) ((2 : ℝ) ^ N + 2)
    let hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((B : ℝ) + 1) := by
      dsimp only [I]
      rw [RealPlanarRadiusCutoff.preimage_add_two_Ioc]
      simp only [add_sub_cancel_right]
      exact fun _ h => h.2.trans hbox
    (RealPlanarRadiusCutoff.phaseField I B hI).toFun σ ω x =
      cumulativeIntervalPhaseValue D hfinite M N σ x ω := by
  dsimp only
  rw [RealPlanarRadiusCutoff.phaseField_apply_eq_cylinder,
    RealPlanarRadiusCutoff.cylinder_Ioc_eq_dual]
  simp only [add_sub_cancel_right]
  let y := x - phaseAnchor σ
  let ω' := SquareIce.translate (phaseAnchor σ) ω
  have hcut : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hMN
  have hsplit : RealRadiusCutoff.value (Iic ((2 : ℝ) ^ N)) B y ω' =
      RealRadiusCutoff.value (Iic ((2 : ℝ) ^ M)) B y ω' +
        RealRadiusCutoff.value (Ioc ((2 : ℝ) ^ M) ((2 : ℝ) ^ N)) B y ω' :=
    RealRadiusCutoff.cylinder_Iic_union_Ioc hcut (RealRadiusCutoff.candidates B y) y ω'
  rw [SquareIce.Analysis.RealRadiusCumulativeBridge.value_Iic_two_pow_eq_sum D hfinite hbox,
    SquareIce.Analysis.RealRadiusCumulativeBridge.value_Iic_two_pow_eq_sum D hfinite
      (hcut.trans hbox)] at hsplit
  change RealRadiusCutoff.value (Ioc ((2 : ℝ) ^ M) ((2 : ℝ) ^ N)) B y ω' =
    ∑ n ∈ Finset.Ico (M + 1) (N + 1),
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) y ω'
  rw [Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hMN)]
  linarith only [hsplit]

/-- We transfer any protected-event failure bound to the event that the
literal planar interval field is constant on the cell and satisfies the cap. -/
theorem measureReal_planarIntervalConstantCapEvent_compl_le
    (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {M N B : ℕ} (hMN : M ≤ N) (hbox : (2 : ℝ) ^ N ≤ (B : ℝ) + 1)
    (U : Rect) (κ : ℝ) :
    let I := Ioc ((2 : ℝ) ^ M + 2) ((2 : ℝ) ^ N + 2)
    let hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((B : ℝ) + 1) := by
      dsimp only [I]
      rw [RealPlanarRadiusCutoff.preimage_add_two_Ioc]
      simp only [add_sub_cancel_right]
      exact fun _ h => h.2.trans hbox
    let F := RealPlanarRadiusCutoff.phaseField I B hI
    (law D).real {a : Ω | (∀ f : Rect.Face U,
      F.toFun a.2 a.1 (cellAnchor U 0 0 + ((f.1.val : ℤ), (f.2.val : ℤ))) =
        F.toFun a.2 a.1 (cellAnchor U 0 0)) ∧ |F.toFun a.2 a.1 (cellAnchor U 0 0)| ≤ κ}ᶜ ≤
      (law D).real (cumulativeOuterConstantCapEvent D hfinite M N U κ)ᶜ := by
  dsimp only
  refine measureReal_mono ?_ (measure_ne_top _ _)
  apply Set.compl_subset_compl.mpr
  intro a ha
  have hfield := planarIntervalPhaseField_eq_cumulativeIntervalPhaseValue D hfinite hMN hbox a.2 a.1
  constructor
  · intro f
    simp_rw [hfield]
    unfold cumulativeIntervalPhaseValue
    apply Finset.sum_congr rfl
    intro n hn
    exact normalizedPhaseValue_eq_of_phaseShellConstantBetween _ (ha.1 n hn f)
  · rw [hfield]
    exact ha.2

end
end SquareIce.ComponentBandBridge.O3NativeProtectedProbability
