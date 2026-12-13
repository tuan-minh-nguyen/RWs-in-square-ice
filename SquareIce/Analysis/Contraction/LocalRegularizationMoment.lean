import Mathlib.MeasureTheory.Integral.Bochner.Set
import SquareIce.Analysis.Contraction.LocalRadiusScales
import SquareIce.Components.Annuli.ContinuousArmSourceProbability
import SquareIce.Components.Geometry.ComponentTranslation

/-!
# Moments of the local regularization error

If the error vanishes on the event that a circuit protects the averaging
region, its moment is controlled by the failure probability and a moment
of twice the order.
-/

open MeasureTheory
open scoped BigOperators ENNReal

namespace SquareIce.Analysis

open LocalRadiusScales

/-- Hölder's inequality on the complement of the event of local constancy. -/
theorem integral_norm_pow_le_of_zero_on
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E}
    (p : ℕ) (hp : 0 < p) (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ)
    {G : Set Ω} (hG : MeasurableSet G) (hzero : ∀ᵐ ω ∂μ, ω ∈ G → f ω = 0) :
    (∫ ω, ‖f ω‖ ^ p ∂μ) ≤
      Real.sqrt (∫ ω, ‖f ω‖ ^ (2 * p) ∂μ) * Real.sqrt (μ.real Gᶜ) := by
  let F : Ω → ℝ := fun ω => ‖f ω‖ ^ p
  let I : Ω → ℝ := Gᶜ.indicator (fun _ => 1)
  have hp₀ : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  have hp_top : (p : ℝ≥0∞) ≠ ∞ := by simp
  have h₂ : MemLp F 2 μ := by
    have h := hf.norm_rpow_div (p : ℝ≥0∞)
    rw [Nat.cast_mul, ENNReal.mul_div_cancel_right hp₀ hp_top] at h
    simpa only [F, Nat.cast_ofNat, ENNReal.toReal_natCast, Real.rpow_natCast] using h
  have hI : MemLp I 2 μ := (memLp_const (1 : ℝ)).indicator hG.compl
  have hI0 : 0 ≤ᵐ[μ] I := ae_of_all μ fun ω => by
    by_cases hw : ω ∈ G <;> simp [I, hw]
  have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (f := F) (g := I) (ae_of_all μ fun _ => pow_nonneg (norm_nonneg _) _)
    hI0 (by simpa only [ENNReal.ofReal_ofNat] using h₂)
    (by simpa only [ENNReal.ofReal_ofNat] using hI)
  have hprod : (fun ω => F ω * I ω) =ᵐ[μ] F := by
    filter_upwards [hzero] with ω hω
    by_cases hw : ω ∈ G
    · simp [F, I, hw, hω hw, hp.ne']
    · simp [I, hw]
  have hpowI : (fun ω => I ω ^ (2 : ℝ)) = I := by
    funext ω
    by_cases hw : ω ∈ G <;> simp [I, hw]
  have hint : (∫ ω, I ω ∂μ) = μ.real Gᶜ := integral_indicator_one hG.compl
  rw [integral_congr_ae hprod, hpowI, hint, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  simpa only [F, Real.rpow_two, ← pow_mul, mul_comm p 2] using h

/-- For a positive integer order, the power of the norm equals the
corresponding integral. -/
theorem norm_Lp_pow_eq_integral
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℕ} (hp : 0 < p) (f : Lp E (p : ℝ≥0∞) μ) :
    ‖f‖ ^ p = ∫ ω, ‖f ω‖ ^ p ∂μ := by
  have hp₀ : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  have hpℝ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm hp₀ (by simp)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  let I := ∫ ω, ‖f ω‖ ^ p ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  change (ENNReal.ofReal (I ^ (p : ℝ)⁻¹)).toReal ^ p = I
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), ← Real.rpow_natCast,
    ← Real.rpow_mul hI, inv_mul_cancel₀ hpℝ, Real.rpow_one]

/-- A local error supported on the complement of a measurable event is
bounded in the stated order by the doubled moment and the failure
probability. -/
theorem norm_Lp_le_of_zero_on
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p : ℕ} (hp : 0 < p)
    (f : Lp E (p : ℝ≥0∞) μ) {G : Set Ω} (hG : MeasurableSet G)
    {M P : ℝ} (hf : MemLp (fun ω => f ω) ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hfM : (∫ ω, ‖f ω‖ ^ (2 * p) ∂μ) ≤ M)
    (hP : μ.real Gᶜ ≤ P) (hzero : ∀ᵐ ω ∂μ, ω ∈ G → f ω = 0) :
    ‖f‖ ≤ (Real.sqrt M * Real.sqrt P) ^ (p : ℝ)⁻¹ := by
  letI : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  have hpℝ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  apply (pow_le_pow_iff_left₀ (norm_nonneg f) (by positivity) hp.ne').mp
  rw [norm_Lp_pow_eq_integral hp, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    inv_mul_cancel₀ hpℝ, Real.rpow_one]
  apply (integral_norm_pow_le_of_zero_on p hp hf hG hzero).trans
  exact mul_le_mul (Real.sqrt_le_sqrt hfM) (Real.sqrt_le_sqrt hP)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem norm_Lp_two_eq_sqrt_integral
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} (f : Lp E 2 μ) :
    ‖f‖ = Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) := by
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm
    two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Sum the local regularization errors of finitely many dyadic bands.
At each level a single event protects all the translated observables
in the support of the averaging weights. -/
theorem exists_norm_sum_averaged_sub_le
    {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsFiniteMeasure μ] (a : ℕ) (ha : 1 ≤ a)
    {β M : ℝ} (hβ : 0 < β) (hpower : 8 ≤ (a : ℝ) * β) (hM : 0 < M)
    (S : ℕ → Finset ι) (η : ℕ → ι → ℝ)
    (X : ℕ → Lp E 2 μ) (Y : ℕ → ι → Lp E 2 μ) (G : ℕ → Set Ω) (N₀ : ℕ)
    (hη : ∀ j ≥ N₀, ∀ z ∈ S j, 0 ≤ η j z)
    (hsum : ∀ j ≥ N₀, ∑ z ∈ S j, η j z = 1)
    (hG : ∀ j, MeasurableSet (G j))
    (hfail : ∀ j ≥ N₀, μ.real (G j)ᶜ ≤
      2 * (((2 : ℝ) ^ j / ((j : ℝ) + 1) ^ a) / ((2 : ℝ) ^ j / 8)) ^ β)
    (hfour : ∀ j ≥ N₀, ∀ z ∈ S j,
      MemLp (fun ω => (Y j z - X j) ω) 4 μ ∧
        (∫ ω, ‖(Y j z - X j) ω‖ ^ 4 ∂μ) ≤ M)
    (hzero : ∀ j ≥ N₀, ∀ z ∈ S j, ∀ᵐ ω ∂μ, ω ∈ G j → (Y j z - X j) ω = 0) :
    ∃ C > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ m ≥ n,
      ‖(∑ j ∈ Finset.Ico n m, ∑ z ∈ S j, η j z • Y j z) -
        ∑ j ∈ Finset.Ico n m, X j‖ ≤ C / (n : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := eventually_averaging_radii a ha hβ hpower
  let C := Real.sqrt (Real.sqrt M * Real.sqrt 2) * (8 : ℝ) ^ (β / 4)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, max N₀ (max N₁ 1), by omega, ?_⟩
  intro n hn m hnm
  have hband (j : ℕ) (hj : n ≤ j) :
      ‖(∑ z ∈ S j, η j z • Y j z) - X j‖ ≤ C / ((j : ℝ) + 1) ^ 2 := by
    have hj₀ : N₀ ≤ j := by omega
    obtain ⟨_, _, _, hrate⟩ := hN₁ j (by omega)
    let t := ((2 : ℝ) ^ j / ((j : ℝ) + 1) ^ a) / ((2 : ℝ) ^ j / 8)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have htranslate (z : ι) (hz : z ∈ S j) :
        ‖Y j z - X j‖ ≤ C / ((j : ℝ) + 1) ^ 2 := by
      obtain ⟨hf, hMbound⟩ := hfour j hj₀ z hz
      have hf' : MemLp (fun ω => (Y j z - X j) ω) ((2 * 2 : ℕ) : ℝ≥0∞) μ := by
        norm_num
        exact hf
      have h := integral_norm_pow_le_of_zero_on 2 (by decide) hf' (hG j) (hzero j hj₀ z hz)
      rw [norm_Lp_two_eq_sqrt_integral]
      calc
        _ ≤ Real.sqrt (Real.sqrt M * Real.sqrt (2 * t ^ β)) := by
          apply Real.sqrt_le_sqrt
          exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hMbound)
            (Real.sqrt_le_sqrt (hfail j hj₀)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = Real.sqrt (Real.sqrt M * Real.sqrt 2) * t ^ (β / 4) := by
          rw [Real.sqrt_mul (show 0 ≤ (2 : ℝ) by norm_num),
            ← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ Real.sqrt M * Real.sqrt 2)]
          congr 1
          rw [Real.sqrt_eq_rpow (t ^ β), ← Real.rpow_mul ht,
            Real.sqrt_eq_rpow (t ^ (β * (1 / 2))), ← Real.rpow_mul ht]
          congr 1
          ring
        _ ≤ _ := by
          unfold C
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hrate (Real.sqrt_nonneg _)
    have hbase : (∑ z ∈ S j, η j z • X j) = X j := by rw [← Finset.sum_smul, hsum j hj₀, one_smul]
    rw [← hbase, ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]
    calc
      _ ≤ ∑ z ∈ S j, ‖η j z • (Y j z - X j)‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ S j, η j z * (C / ((j : ℝ) + 1) ^ 2) := by
        apply Finset.sum_le_sum
        intro z hz
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη j hj₀ z hz)]
        exact mul_le_mul_of_nonneg_left (htranslate z hz) (hη j hj₀ z hz)
      _ = _ := by rw [← Finset.sum_mul, hsum j hj₀, one_mul]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.Ico n m, C / ((j : ℝ) + 1) ^ 2 :=
      Finset.sum_le_sum fun j hj => hband j (Finset.mem_Ico.mp hj).1
    _ ≤ C / (n : ℝ) := by
      simp only [div_eq_mul_inv, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_Ico_inv_succ_sq_le (by omega) hnm) hC.le

section PlanarRadius

open scoped Classical
open Set Metric Components TorusLimit InfiniteVolume PhaseAugmented ComponentBandBridge

/-- For the actual planar radius test on the augmented phase law, the
continuous first-defect bound gives the summable averaging error. -/
theorem exists_norm_planarAverages_sub_le_of_masked_height
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (a : ℕ) (ha : 1 ≤ a) (hpower : 8 ≤ (a : ℝ) * S.beta)
    (K : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ) (N₀ : ℕ)
    (F : ℕ → Environment → Lattice → ℝ) (V : ℕ → Lp ℂ 2 (law D))
    (hη : ∀ j ≥ N₀, ∀ z ∈ K j, 0 ≤ η j z)
    (hsum : ∀ j ≥ N₀, ∑ z ∈ K j, η j z = 1)
    (hsupport : ∀ j ≥ N₀, ∀ z ∈ K j,
      z ∈ centeredFaceBox 0 ⌊(2 : ℝ) ^ j / ((j : ℝ) + 1) ^ a⌋₊)
    (hfield : ∀ j z, translateLp D 2 z (V j) =ᵐ[law D]
      fun b => (F j (translate (phaseAnchor b.2) b.1) (z - phaseAnchor b.2) : ℂ))
    (hmask : ∀ j, ∀ᵐ b ∂law D,
      let ω := translate (phaseAnchor b.2) b.1
      ∀ {v w : Lattice}, Adjacent v w → EvenFace v →
        F j ω w - F j ω v =
          if 1 + diam (filledPlanarRegion (connectedComponentIn
            (embeddedAgreementEdges (normalizedHeight ω))ᶜ (Pick.toReal w))) ∈
              Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1)) then
            ((normalizedHeight ω w - normalizedHeight ω v : ℤ) : ℝ)
          else 0)
    {M : ℝ} (hM : 0 < M)
    (hfour : ∀ j ≥ N₀, ∀ z ∈ K j,
      MemLp (fun b => (translateLp D 2 z (V j) - V j) b) 4 (law D) ∧
        (∫ b, ‖(translateLp D 2 z (V j) - V j) b‖ ^ 4 ∂law D) ≤ M) :
    ∃ C > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ m ≥ n,
      ‖(∑ j ∈ Finset.Ico n m, ∑ z ∈ K j, η j z • translateLp D 2 z (V j)) -
        ∑ j ∈ Finset.Ico n m, V j‖ ≤ C / (n : ℝ) := by
  let r (j : ℕ) : ℝ := (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ a
  let R (j : ℕ) : ℝ := (2 : ℝ) ^ j / 8
  let G (j : ℕ) := phaseProtectiveEvent 0 (⌊r j⌋₊ : ℝ) (R j)
  obtain ⟨N₁, hN₁⟩ := eventually_averaging_radii a ha S.beta_pos hpower
  refine exists_norm_sum_averaged_sub_le a ha S.beta_pos hpower hM K η V
    (fun j z => translateLp D 2 z (V j)) G (max N₀ N₁)
    (fun j hj => hη j ((le_max_left _ _).trans hj))
    (fun j hj => hsum j ((le_max_left _ _).trans hj))
    (fun j => measurableSet_phaseProtectiveEvent 0 _ _) ?_
    (fun j hj => hfour j ((le_max_left _ _).trans hj)) ?_
  · intro j hj
    obtain ⟨hr, hrR, _, _⟩ := hN₁ j ((le_max_right _ _).trans hj)
    have hr₀ : 0 ≤ r j := by positivity
    have hR₀ : 0 ≤ R j := by positivity
    have hfloor := Nat.floor_le hr₀
    have hq : 4 ≤ (⌊r j⌋₊ : ℝ) := by
      exact_mod_cast (Nat.le_floor hr : 4 ≤ ⌊r j⌋₊)
    have hm := measure_phaseProtectiveEvent_compl_le_of_source S 0 hq (hfloor.trans hrR)
    have hm' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (by positivity)] at hm'
    refine hm'.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hfloor hR₀) S.beta_pos.le
  · intro j hj z hz
    obtain ⟨_, _, hR, _⟩ := hN₁ j ((le_max_right _ _).trans hj)
    have hR₀ : 0 ≤ R j := by positivity
    change 1 + 4 * R j ≤ (2 : ℝ) ^ j - 2 at hR
    have hjL : 1 + 2 * R j ≤ (2 : ℝ) ^ j := by linarith
    have hzbox : z ∈ centeredFaceBox 0 ⌊r j⌋₊ :=
      hsupport j ((le_max_left _ _).trans hj) z hz
    have h0 := hfield j (0 : Lattice)
    rw [translateLp_zero] at h0
    filter_upwards [Lp.coeFn_sub (translateLp D 2 z (V j)) (V j), hfield j z, h0, hmask j]
      with b hsub hzb h0b hmb hb
    rw [hsub, Pi.sub_apply, hzb, h0b, ← Complex.ofReal_sub, Complex.ofReal_eq_zero,
      sub_eq_zero]
    let s := phaseAnchor b.2
    have hmem : z - s ∈ centeredFaceBox (0 - s) ⌊r j⌋₊ := by
      rw [mem_centeredFaceBox] at hzbox ⊢
      simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, Prod.fst_sub, Prod.snd_sub] at hzbox ⊢
      omega
    exact eq_of_mem_protectiveEvent_of_masked_increment hb hR₀ hjL hmem _ hmb

/-- Masking a height increment by its planar radius preserves the bound
of one on each nearest-neighbour difference in the stationary space. -/
theorem norm_translateLp_sub_le_one_of_masked_height
    (D : StationaryModel) (I : Set ℝ) (F : Environment → Lattice → ℝ)
    (V : Lp ℂ 2 (law D))
    (hfield : ∀ z, translateLp D 2 z V =ᵐ[law D]
      fun b => (F (translate (phaseAnchor b.2) b.1) (z - phaseAnchor b.2) : ℂ))
    (hmask : ∀ᵐ b ∂law D,
      let ω := translate (phaseAnchor b.2) b.1
      ∀ {v w : Lattice}, Adjacent v w → EvenFace v →
        F ω w - F ω v =
          if 1 + diam (filledPlanarRegion (connectedComponentIn
            (embeddedAgreementEdges (normalizedHeight ω))ᶜ (Pick.toReal w))) ∈ I then
            ((normalizedHeight ω w - normalizedHeight ω v : ℤ) : ℝ)
          else 0)
    {z : Lattice} (hz : Adjacent 0 z) :
    ‖translateLp D 2 z V - V‖ ≤ 1 := by
  have h0 := hfield (0 : Lattice)
  rw [translateLp_zero] at h0
  have hdiff : ∀ᵐ b ∂law D, ‖(translateLp D 2 z V - V) b‖ ≤ 1 := by
    filter_upwards [Lp.coeFn_sub (translateLp D 2 z V) V, hfield z, h0, hmask]
      with b hsub hzb h0b hmb
    rw [hsub, Pi.sub_apply, hzb, h0b, ← Complex.ofReal_sub, Complex.norm_real]
    let s := phaseAnchor b.2
    let ω := translate s b.1
    have hz' : Adjacent (0 - s) (z - s) := by
      simpa only [sub_eq_add_neg] using ComponentTranslation.adjacent_add (-s) hz
    have hstep {v w : Lattice} (hvw : Adjacent v w) (hv : EvenFace v) :
        ‖F ω w - F ω v‖ ≤ 1 := by
      rw [hmb hvw hv]
      split_ifs
      · rw [Real.norm_eq_abs]
        exact_mod_cast (normalizedHeight_oneLipschitz ω w v (adjacent_symm hvw)).le
      · norm_num
    rcases evenFace_or_oddFace (0 - s) with he | ho
    · exact hstep hz' he
    · rw [norm_sub_rev]
      exact hstep (adjacent_symm hz') (evenFace_of_odd_adjacent (adjacent_symm hz') ho)
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (by norm_num : 0 ≤ (1 : ℝ)) hdiff

end PlanarRadius

/-- A bound on the change of the stream in L² transfers upper and lower
energy bounds through the two bounded linear maps defining the transverse
projection. -/
theorem transverseEnergy_bounds_of_approximation
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (P Q : E →L[𝕜] F) (u v : E) {ε : ℝ} (hclose : ‖u - v‖ ≤ ε) :
    (‖P u‖ ^ 2 + ‖Q u‖ ^ 2) / 2 - (‖P‖ ^ 2 + ‖Q‖ ^ 2) * ε ^ 2 ≤
      ‖P v‖ ^ 2 + ‖Q v‖ ^ 2 ∧
    ‖P v‖ ^ 2 + ‖Q v‖ ^ 2 ≤
      2 * (‖P u‖ ^ 2 + ‖Q u‖ ^ 2) + 2 * (‖P‖ ^ 2 + ‖Q‖ ^ 2) * ε ^ 2 := by
  have hnorm (T : E →L[𝕜] F) (x y : E) (hxy : ‖x - y‖ ≤ ε) :
      ‖T x‖ ^ 2 ≤ 2 * ‖T y‖ ^ 2 + 2 * ‖T‖ ^ 2 * ε ^ 2 := by
    have h₁ := (T.le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_left hxy (norm_nonneg T))
    rw [map_sub] at h₁
    have h₂ : ‖T x‖ ≤ ‖T y‖ + ‖T‖ * ε := by
      calc
        ‖T x‖ = ‖T y + (T x - T y)‖ := by rw [← add_sub_assoc, add_sub_cancel_left]
        _ ≤ ‖T y‖ + ‖T x - T y‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (le_refl _) h₁
    have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    nlinarith only [h₃, sq_nonneg (‖T y‖ - ‖T‖ * ε)]
  have hrev : ‖v - u‖ ≤ ε := by rwa [norm_sub_rev]
  constructor
  · nlinarith only [hnorm P u v hclose, hnorm Q u v hclose]
  · nlinarith only [hnorm P v u hrev, hnorm Q v u hrev]

end SquareIce.Analysis
