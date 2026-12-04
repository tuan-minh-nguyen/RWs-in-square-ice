import SquareIce.Analysis.O3CelnewGoodEventClient
import SquareIce.Analysis.O2RegularizedHigherMoments
import SquareIce.Components.O3FiniteSetMaximum

/-!
# Quantitative maxima of the actual regularized dyadic field

The pointwise regularized moment theorem is combined with the explicit
factorial source-energy envelope before applying the finite-set maximum
argument. Thus the constant in `celregmx` is uniform in the moment order;
fixed-order `MemLp` wrappers are not used as a substitute.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter
open Finset

namespace SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum

open SquareIce Components InfiniteVolume Environment
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open ActualNormalizedArbitraryBandMoments
open ActualNormalizedSourceEnergy ActualNormalizedHigherBandMoments
open CompatibleO1 CompatibleO1.CoherentE3 CompatibleO1.CoherentConsumer
open SquareIce.TorusLimit
open SquareIce.Analysis.O2RegularizedHigherMoments
open SquareIce.ComponentBandBridge.O3QuantitativeBandMoments
open SquareIce.ComponentBandBridge.O3FiniteSetMaximum
open SquareIce.InfiniteVolume.NativeO3MaximumMoments
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The actual regularized finite interval has an explicit factorial envelope
at every even order. The factor `I.card ^ p` gives a square-root band-count
loss after taking the `2p`-th root. -/
theorem exists_originalRegularizedValue_factorial_bound
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (p : ℕ), 1 ≤ p →
      ∀ (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ) (x : Lattice),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      (∫ ω, originalRegularizedValue D hfinite I s η x ω ^ (2 * p) ∂D.π) ≤
        A * (B * (I.card : ℝ)) ^ p * ((2 * p).factorial : ℝ) := by
  obtain ⟨A, B, hA, hB, hsource⟩ := exists_sourceDyadicEnergy_factorial_bound D E hcross
  refine ⟨A, B, hA, hB, ?_⟩
  intro p hp I s η x hI hη hsum
  have hpq : p - 1 + 1 = p := by omega
  have hK : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) y j) ^ (p - 1 + 1) ∂D.π) ≤
        A * B ^ p * (p.factorial : ℝ) := by
    intro y j
    simpa only [hpq] using hsource p y j
  have h := integral_originalRegularizedValue_even_le D S E hcross hfinite I s η x
    (p - 1) hI hη hsum (A * B ^ p * (p.factorial : ℝ)) hK
  simp only [hpq] at h
  have hfactor : (p.factorial : ℝ) * (ComponentSigns.oddDF p : ℝ) ≤
      ((2 * p).factorial : ℝ) := by
    have hf := ComponentSigns.factorial_two_mul_cast p (by omega)
    have htwo : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    calc
      _ = 1 * ((p.factorial : ℝ) * (ComponentSigns.oddDF p : ℝ)) := by ring
      _ ≤ 2 ^ p * ((p.factorial : ℝ) * (ComponentSigns.oddDF p : ℝ)) :=
        mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = _ := by rw [hf]; ring
  calc
    _ ≤ (ComponentSigns.oddDF p : ℝ) * (I.card : ℝ) ^ p *
        (A * B ^ p * (p.factorial : ℝ)) := h
    _ = (A * (B * (I.card : ℝ)) ^ p) *
        ((p.factorial : ℝ) * (ComponentSigns.oddDF p : ℝ)) := by
      rw [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfactor (by positivity)

/-- A deterministic every-configuration amplitude cap for the same actual
regularized interval. -/
noncomputable def originalRegularizedValueCap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ) : ℝ :=
  ∑ j ∈ I, ∑ z ∈ s j, |η j z| *
    (AEActualBandData.dyadicBand D hfinite j).sameScaleValueBound

lemma originalRegularizedValueCap_nonneg
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ) :
    0 ≤ originalRegularizedValueCap D hfinite I s η := by
  unfold originalRegularizedValueCap
  apply Finset.sum_nonneg
  intro j hj
  apply Finset.sum_nonneg
  intro z hz
  exact mul_nonneg (abs_nonneg _)
    (AEActualBandData.dyadicBand D hfinite j).sameScaleValueBound_nonneg

lemma abs_originalRegularizedValue_le_cap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x : Lattice) (ω : Environment) :
    |originalRegularizedValue D hfinite I s η x ω| ≤
      originalRegularizedValueCap D hfinite I s η := by
  unfold originalRegularizedValue originalRegularizedValueCap
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro z hz
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound _ _ _) (abs_nonneg _)

lemma measurable_originalRegularizedValue
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x : Lattice) :
    Measurable (originalRegularizedValue D hfinite I s η x) := by
  unfold originalRegularizedValue
  apply Finset.measurable_sum
  intro j hj
  apply Finset.measurable_sum
  intro z hz
  exact measurable_const.mul
    (AEActualBandData.measurable_normalizedValue
      (AEActualBandData.dyadicBand D hfinite j) (x - z))

lemma integrable_originalRegularizedValue_pow
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x : Lattice) (k : ℕ) :
    Integrable (fun ω => originalRegularizedValue D hfinite I s η x ω ^ k) D.π := by
  apply Integrable.of_bound
    ((measurable_originalRegularizedValue D hfinite I s η x).pow_const k).aestronglyMeasurable
    (originalRegularizedValueCap D hfinite I s η ^ k)
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_originalRegularizedValue_le_cap D hfinite I s η x ω) k

/-- Quantitative `celregmx` at every even order on an arbitrary finite region.
No independence or enlargement by the averaging supports is used. -/
theorem exists_originalRegularizedValue_finiteSetMaxSq_pow_bound
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ (I : Finset ℕ), I.Nonempty →
      ∀ (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      ∀ (V : Finset Lattice) (hV : V.Nonempty),
      (∫ ω, finiteSetMaxSq V hV
        (fun x => originalRegularizedValue D hfinite I s η x) ω ^ k ∂D.π) ≤
        A * (B * (I.card : ℝ)) ^ k *
          ((k : ℝ) + 1 + Real.logb 2 (2 + (V.card : ℝ))) ^ (2 * k) := by
  obtain ⟨A, B, hA, hB, hbound⟩ :=
    exists_originalRegularizedValue_factorial_bound D S E hcross hfinite
  refine ⟨1 + A, 16 * B, by linarith, by nlinarith, ?_⟩
  intro k hk I hI_nonempty s η hI hη hsum V hV
  obtain ⟨p, hkp, hp, hcard, hpmax⟩ := exists_finiteSetMomentOrder V k hk
  let X := fun x => originalRegularizedValue D hfinite I s η x
  let J : ℝ := I.card
  let K := B * J * (2 * (p : ℝ)) ^ 2
  have hJ : 0 < J := by
    dsimp [J]
    exact_mod_cast Finset.card_pos.mpr hI_nonempty
  have hK : 0 < K := by
    have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    dsimp [K]
    positivity
  have hpoint (x : Lattice) (hx : x ∈ V) :
      (∫ ω, X x ω ^ (2 * p) ∂D.π) ≤ A * K ^ p := by
    have h := hbound p hp I s η x hI hη hsum
    change (∫ ω, X x ω ^ (2 * p) ∂D.π) ≤
      A * (B * J) ^ p * ((2 * p).factorial : ℝ) at h
    calc
      _ ≤ _ := h
      _ ≤ A * (B * J) ^ p * (2 * (p : ℝ)) ^ (2 * p) :=
        mul_le_mul_of_nonneg_left (by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using
            factorial_cast_le_self_pow (2 * p)) (by positivity)
      _ = _ := by
        dsimp [K]
        rw [mul_pow (B * J) ((2 * (p : ℝ)) ^ 2) p, ← pow_mul]
        ring
  have hm := integral_finiteSetMaxSq_pow_le D.π V hV X
    (fun x _ => measurable_originalRegularizedValue D hfinite I s η x)
    (fun x _ n => integrable_originalRegularizedValue_pow D hfinite I s η x (2 * n))
    hkp hA.le hK hcard hpoint
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have he := pow_le_pow_left₀ hp0 hpmax (2 * k)
  calc
    _ ≤ (1 + A) * (4 * K) ^ k := hm
    _ = (1 + A) * (16 * B * J) ^ k * (p : ℝ) ^ (2 * k) := by
      have hh : 4 * K = (16 * B * J) * (p : ℝ) ^ 2 := by dsimp [K]; ring
      rw [hh, mul_pow, ← pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

/-- The literal maximum absolute regularized height on a finite region. -/
noncomputable def originalRegularizedHeight
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (V : Finset Lattice) (hV : V.Nonempty) (ω : Environment) : ℝ :=
  Real.sqrt (finiteSetMaxSq V hV
    (fun x => originalRegularizedValue D hfinite I s η x) ω)

lemma originalRegularizedHeight_nonneg
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (V : Finset Lattice) (hV : V.Nonempty) (ω : Environment) :
    0 ≤ originalRegularizedHeight D hfinite I s η V hV ω :=
  Real.sqrt_nonneg _

lemma originalRegularizedHeight_sq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (V : Finset Lattice) (hV : V.Nonempty) (ω : Environment) :
    originalRegularizedHeight D hfinite I s η V hV ω ^ 2 =
      finiteSetMaxSq V hV (fun x => originalRegularizedValue D hfinite I s η x) ω :=
  Real.sq_sqrt (finiteSetMaxSq_nonneg V hV _ _)

lemma abs_originalRegularizedValue_le_height
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (V : Finset Lattice) (hV : V.Nonempty) (x : Lattice) (hx : x ∈ V)
    (ω : Environment) :
    |originalRegularizedValue D hfinite I s η x ω| ≤
      originalRegularizedHeight D hfinite I s η V hV ω := by
  apply (sq_le_sq₀ (abs_nonneg _) (originalRegularizedHeight_nonneg
    D hfinite I s η V hV ω)).mp
  rw [sq_abs, originalRegularizedHeight_sq]
  unfold finiteSetMaxSq
  exact Finset.le_sup' (fun y => originalRegularizedValue D hfinite I s η y ω ^ 2) hx

lemma measurable_originalRegularizedHeight
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (V : Finset Lattice) (hV : V.Nonempty) :
    Measurable (originalRegularizedHeight D hfinite I s η V hV) := by
  let X := fun x => originalRegularizedValue D hfinite I s η x
  have hm : Measurable (V.sup' hV (fun x => fun ω => X x ω ^ 2)) := by
    apply Finset.measurable_sup'
    intro x hx
    exact (measurable_originalRegularizedValue D hfinite I s η x).pow_const _
  have hm' : Measurable (fun ω => V.sup' hV (fun x => X x ω ^ 2)) := by
    convert hm using 1
    ext ω
    simp only [Finset.sup'_apply]
  change Measurable (fun ω => Real.sqrt (V.sup' hV (fun x => X x ω ^ 2)))
  exact Real.continuous_sqrt.measurable.comp hm'

lemma originalRegularizedHeight_le_cap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (V : Finset Lattice) (hV : V.Nonempty) (ω : Environment) :
    originalRegularizedHeight D hfinite I s η V hV ω ≤
      originalRegularizedValueCap D hfinite I s η := by
  let C := originalRegularizedValueCap D hfinite I s η
  have hC : 0 ≤ C := originalRegularizedValueCap_nonneg D hfinite I s η
  have hs : finiteSetMaxSq V hV
      (fun x => originalRegularizedValue D hfinite I s η x) ω ≤ C ^ 2 := by
    unfold finiteSetMaxSq
    apply Finset.sup'_le
    intro x hx
    have h := abs_originalRegularizedValue_le_cap D hfinite I s η x ω
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsqrt := Real.sqrt_le_sqrt hs
  rwa [Real.sqrt_sq hC] at hsqrt

lemma integrable_originalRegularizedHeight_pow
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (V : Finset Lattice) (hV : V.Nonempty) (k : ℕ) :
    Integrable (fun ω => originalRegularizedHeight D hfinite I s η V hV ω ^ k) D.π := by
  apply Integrable.of_bound
    ((measurable_originalRegularizedHeight D hfinite I s η V hV).pow_const k).aestronglyMeasurable
    (originalRegularizedValueCap D hfinite I s η ^ k)
  filter_upwards with ω
  have hH := originalRegularizedHeight_nonneg D hfinite I s η V hV ω
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hH k)]
  exact pow_le_pow_left₀ hH (originalRegularizedHeight_le_cap D hfinite I s η V hV ω) k

/-- Strict-threshold real-measure Markov estimate at an arbitrary natural
moment order. -/
lemma measureReal_gt_le_integral_pow {α : Type*} [MeasurableSpace α]
    {f : α → ℝ} (μ : Measure α) [IsProbabilityMeasure μ]
    (hf0 : ∀ ω, 0 ≤ f ω) (n : ℕ)
    (hf : Integrable (fun ω => f ω ^ n) μ) {x : ℝ} (hx : 0 < x) :
    μ.real {ω | x < f ω} ≤ (∫ ω, f ω ^ n ∂μ) / x ^ n := by
  have hsubset : {ω | x < f ω} ⊆ {ω | x ^ n ≤ f ω ^ n} := by
    intro ω hω
    exact pow_le_pow_left₀ hx.le hω.le n
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω => f ω ^ n)
    (ae_of_all _ fun ω => pow_nonneg (hf0 ω) n) hf (x ^ n)
  have hmain : x ^ n * μ.real {ω | x < f ω} ≤ ∫ ω, f ω ^ n ∂μ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsubset) (pow_nonneg hx.le n)).trans hmark
  apply (le_div_iff₀ (pow_pos hx n)).2
  nlinarith

/-- Probability form of the regularized maximum estimate at the same even
moment order. -/
lemma measureReal_originalRegularizedHeight_gt_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (V : Finset Lattice) (hV : V.Nonempty) (k : ℕ) {T : ℝ} (hT : 0 < T) :
    (D.π.real {ω | T < originalRegularizedHeight D hfinite I s η V hV ω}) ≤
      (∫ ω, originalRegularizedHeight D hfinite I s η V hV ω ^ (2 * k) ∂D.π) /
        T ^ (2 * k) := by
  exact measureReal_gt_le_integral_pow D.π
    (originalRegularizedHeight_nonneg D hfinite I s η V hV) (2 * k)
    (integrable_originalRegularizedHeight_pow D hfinite I s η V hV (2 * k)) hT

lemma originalRegularizedHeight_pow_two_mul
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (V : Finset Lattice) (hV : V.Nonempty) (k : ℕ) (ω : Environment) :
    originalRegularizedHeight D hfinite I s η V hV ω ^ (2 * k) =
      finiteSetMaxSq V hV (fun x => originalRegularizedValue D hfinite I s η x) ω ^ k := by
  rw [pow_mul, originalRegularizedHeight_sq]

/-- The regularized maximum estimate written for the literal height
observable used by `celnewGoodEvent`. -/
theorem exists_originalRegularizedHeight_pow_two_mul_bound
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ (I : Finset ℕ), I.Nonempty →
      ∀ (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      ∀ (V : Finset Lattice) (hV : V.Nonempty),
      (∫ ω, originalRegularizedHeight D hfinite I s η V hV ω ^ (2 * k) ∂D.π) ≤
        A * (B * (I.card : ℝ)) ^ k *
          ((k : ℝ) + 1 + Real.logb 2 (2 + (V.card : ℝ))) ^ (2 * k) := by
  obtain ⟨A, B, hA, hB, hmax⟩ :=
    exists_originalRegularizedValue_finiteSetMaxSq_pow_bound D S E hcross hfinite
  refine ⟨A, B, hA, hB, ?_⟩
  intro k hk I hI_nonempty s η hI hη hsum V hV
  simp_rw [originalRegularizedHeight_pow_two_mul]
  exact hmax k hk I hI_nonempty s η hI hη hsum V hV

/-- The factorial maximum estimate yields a logarithmic-exponential tail at
an explicit cubic logarithmic cap.  The proof uses `k = ceil ((1+log s)^2)`;
no independence and no extra fixed-moment assumption is required. -/
theorem exists_originalRegularizedHeight_exp_log_sq_tail
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (CI CV : ℝ) (hCI : 1 ≤ CI) (hCV : 1 ≤ CV) :
    ∃ CT CH c : ℝ, 0 < CT ∧ 0 ≤ CH ∧ 0 < c ∧ ∀ (r : ℝ), 1 ≤ r →
      ∀ (I : Finset ℕ), I.Nonempty →
      ∀ (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      ∀ (V : Finset Lattice) (hV : V.Nonempty),
      (I.card : ℝ) ≤ CI * (1 + Real.log r) →
      Real.logb 2 (2 + (V.card : ℝ)) ≤ CV * (1 + Real.log r) →
      D.π.real {ω | CT * (1 + Real.log r) ^ 3 <
        originalRegularizedHeight D hfinite I s η V hV ω} ≤
        CH * Real.exp (-c * (Real.log r) ^ 2) := by
  obtain ⟨A, B, hA, hB, hmom⟩ :=
    exists_originalRegularizedHeight_pow_two_mul_bound D S E hcross hfinite
  let Cq : ℝ := CV + 4
  let C0 : ℝ := B * CI * Cq ^ 2
  let CT : ℝ := Real.sqrt (2 * C0)
  have hCq : 0 < Cq := by dsimp [Cq]; linarith
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hCT : 0 < CT := Real.sqrt_pos.mpr (by positivity)
  have hCTsq : CT ^ 2 = 2 * C0 := Real.sq_sqrt (by positivity)
  refine ⟨CT, A, Real.log 2, hCT, hA.le, Real.log_pos (by norm_num), ?_⟩
  intro r hr I hI_nonempty s η hI hη hsum V hV hIcard hVlog
  let u : ℝ := 1 + Real.log r
  let k : ℕ := ⌈u ^ 2⌉₊
  let Q : ℝ := (k : ℝ) + 1 + Real.logb 2 (2 + (V.card : ℝ))
  let T : ℝ := CT * u ^ 3
  have hL : 0 ≤ Real.log r := Real.log_nonneg hr
  have hu : 1 ≤ u := by dsimp [u]; linarith
  have hu0 : 0 < u := by linarith
  have hk_le : (k : ℝ) ≤ u ^ 2 + 1 := by
    have h := (Nat.ceil_lt_add_one (sq_nonneg u)).le
    exact_mod_cast h
  have hku : u ^ 2 ≤ (k : ℝ) := by
    dsimp [k]
    exact Nat.le_ceil _
  have hk : 1 ≤ k := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by
      have hu2 : (1 : ℝ) ≤ u ^ 2 := by nlinarith
      exact hu2.trans hku
    exact_mod_cast hkR
  have hlog0 : 0 ≤ Real.logb 2 (2 + (V.card : ℝ)) := by
    apply Real.logb_nonneg (by norm_num)
    have hc : 1 ≤ V.card := Finset.card_pos.mpr hV
    exact_mod_cast (by omega : 1 ≤ 2 + V.card)
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hQ : Q ≤ Cq * u ^ 2 := by
    have hu_sq : u ≤ u ^ 2 := by nlinarith
    have hCVu : CV * u ≤ CV * u ^ 2 := by nlinarith
    have hlogu : Real.logb 2 (2 + (V.card : ℝ)) ≤ CV * u := by
      exact hVlog.trans_eq rfl
    dsimp [Q, Cq]
    nlinarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hnum : (B * (I.card : ℝ)) * Q ^ 2 ≤ C0 * u ^ 5 := by
    have hBI : B * (I.card : ℝ) ≤ B * (CI * u) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact hIcard.trans_eq rfl
    have hQpow : Q ^ 2 ≤ (Cq * u ^ 2) ^ 2 := pow_le_pow_left₀ hQ0 hQ 2
    calc
      _ ≤ (B * (CI * u)) * (Cq * u ^ 2) ^ 2 := by
        exact mul_le_mul hBI hQpow (sq_nonneg Q) (by positivity)
      _ = _ := by dsimp [C0]; ring
  have hq : (B * (I.card : ℝ)) * Q ^ 2 / T ^ 2 ≤ 1 / (2 * u) := by
    apply (div_le_iff₀ (sq_pos_of_pos hT)).2
    have hrhs : (1 / (2 * u)) * T ^ 2 = C0 * u ^ 5 := by
      dsimp [T]
      rw [mul_pow, hCTsq]
      field_simp [hu0.ne', hC0.ne']
    rw [hrhs]
    exact hnum
  have hq0 : 0 ≤ (B * (I.card : ℝ)) * Q ^ 2 / T ^ 2 := by positivity
  have hqhalf : (B * (I.card : ℝ)) * Q ^ 2 / T ^ 2 ≤ 1 / 2 := by
    apply hq.trans
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * u)
      (by norm_num : (0 : ℝ) < 2)).2
    nlinarith
  have htail := measureReal_originalRegularizedHeight_gt_le D hfinite I s η V hV k hT
  have hmb := hmom k hk I hI_nonempty s η hI hη hsum V hV
  have hraw : D.π.real {ω | T < originalRegularizedHeight D hfinite I s η V hV ω} ≤
      A * ((B * (I.card : ℝ)) * Q ^ 2 / T ^ 2) ^ k := by
    apply htail.trans
    calc
      _ ≤ (A * (B * (I.card : ℝ)) ^ k * Q ^ (2 * k)) / T ^ (2 * k) :=
        div_le_div_of_nonneg_right hmb (by positivity)
      _ = _ := by
        rw [div_pow, pow_mul, pow_mul]
        ring
  have hpow : ((B * (I.card : ℝ)) * Q ^ 2 / T ^ 2) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ hq0 hqhalf k
  have hLk : (Real.log r) ^ 2 ≤ (k : ℝ) := by
    have hLu : Real.log r ≤ u := by dsimp [u]; linarith
    have hLs : (Real.log r) ^ 2 ≤ u ^ 2 := by nlinarith
    exact hLs.trans hku
  have hhalf : (1 / 2 : ℝ) ^ k = Real.exp (-Real.log 2 * (k : ℝ)) := by
    have he : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    calc
      _ = (Real.exp (-Real.log 2)) ^ k := by rw [he]
      _ = Real.exp ((k : ℝ) * (-Real.log 2)) := by rw [Real.exp_nat_mul]
      _ = _ := by congr 1; ring
  change D.π.real {ω | T < originalRegularizedHeight D hfinite I s η V hV ω} ≤ _
  calc
    _ ≤ A * ((B * (I.card : ℝ)) * Q ^ 2 / T ^ 2) ^ k := hraw
    _ ≤ A * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hpow hA.le
    _ = A * Real.exp (-Real.log 2 * (k : ℝ)) := by rw [hhalf]
    _ ≤ A * Real.exp (-Real.log 2 * (Real.log r) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hLk (neg_nonpos.mpr (Real.log_pos (by norm_num)).le)

/-- Translation of a finite lattice region, represented by a map so its
cardinality and nonemptiness are unchanged. -/
def shiftedLatticeRegion (V : Finset Lattice) (z : Lattice) : Finset Lattice :=
  V.map (Equiv.subRight z).toEmbedding

lemma shiftedLatticeRegion_nonempty {V : Finset Lattice} (hV : V.Nonempty)
    (z : Lattice) : (shiftedLatticeRegion V z).Nonempty := by
  exact hV.map

@[simp] lemma card_shiftedLatticeRegion (V : Finset Lattice) (z : Lattice) :
    (shiftedLatticeRegion V z).card = V.card := by
  simp [shiftedLatticeRegion]

lemma mem_shiftedLatticeRegion {V : Finset Lattice} {x : Lattice}
    (z : Lattice) : x ∈ shiftedLatticeRegion V z ↔ x + z ∈ V := by
  simp [shiftedLatticeRegion]

/-- The regularized field at an arbitrary lattice point on a fixed checkerboard
phase.  At the origin this is the previously established L2 representative. -/
noncomputable def phaseRegularizedValueAt
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (σ : Phase) (x : Lattice) (ω : Environment) : ℝ :=
  ∑ j ∈ I, ∑ z ∈ s j, η j z * ComponentNormalized.normalizedPhaseValue
    (AEActualBandData.dyadicBand D hfinite j) σ (x - z) ω

lemma phaseRegularizedValueAt_eq_original
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (σ : Phase) (x : Lattice) (ω : Environment) :
    phaseRegularizedValueAt D hfinite I s η σ x ω =
      originalRegularizedValue D hfinite I s η (x - phaseAnchor σ)
        (translate (phaseAnchor σ) ω) := by
  unfold phaseRegularizedValueAt originalRegularizedValue
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro z hz
  simp only [ComponentNormalized.normalizedPhaseValue]
  congr 2
  abel

/-- The original-phase height evaluated after one of the two phase shifts. -/
noncomputable def shiftedOriginalRegularizedHeight
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (z : Lattice) (V : Finset Lattice) (hV : V.Nonempty) (ω : Environment) : ℝ :=
  originalRegularizedHeight D hfinite I s η (shiftedLatticeRegion V z)
    (shiftedLatticeRegion_nonempty hV z) (translate z ω)

/-- One environment-level height dominating both checkerboard phases. -/
noncomputable def phaseRegularizedHeight
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (V : Finset Lattice) (hV : V.Nonempty) (ω : Environment) : ℝ :=
  max (shiftedOriginalRegularizedHeight D hfinite I s η 0 V hV ω)
    (shiftedOriginalRegularizedHeight D hfinite I s η phaseOneAnchor V hV ω)

lemma measurable_shiftedOriginalRegularizedHeight
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (z : Lattice) (V : Finset Lattice) (hV : V.Nonempty) :
    Measurable (shiftedOriginalRegularizedHeight D hfinite I s η z V hV) := by
  exact (measurable_originalRegularizedHeight D hfinite I s η
    (shiftedLatticeRegion V z) (shiftedLatticeRegion_nonempty hV z)).comp
      (InfiniteVolume.measurable_translate z)

lemma measurable_phaseRegularizedHeight
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (V : Finset Lattice) (hV : V.Nonempty) :
    Measurable (phaseRegularizedHeight D hfinite I s η V hV) := by
  exact (measurable_shiftedOriginalRegularizedHeight D hfinite I s η 0 V hV).max
    (measurable_shiftedOriginalRegularizedHeight D hfinite I s η phaseOneAnchor V hV)

lemma abs_phaseRegularizedValueAt_le_height
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (σ : Phase) (x : Lattice) (V : Finset Lattice) (hV : V.Nonempty)
    (hx : x ∈ V) (ω : Environment) :
    |phaseRegularizedValueAt D hfinite I s η σ x ω| ≤
      phaseRegularizedHeight D hfinite I s η V hV ω := by
  have hmem : x - phaseAnchor σ ∈ shiftedLatticeRegion V (phaseAnchor σ) := by
    rw [mem_shiftedLatticeRegion]
    simpa only [sub_add_cancel] using hx
  have h := abs_originalRegularizedValue_le_height D hfinite I s η
    (shiftedLatticeRegion V (phaseAnchor σ)) (shiftedLatticeRegion_nonempty hV _)
    (x - phaseAnchor σ) hmem (translate (phaseAnchor σ) ω)
  rw [← phaseRegularizedValueAt_eq_original] at h
  rcases phase_anchor_eq_zero_or_one σ with hσ | hσ
  · rw [hσ] at h ⊢
    exact h.trans (le_max_left _ _)
  · rw [hσ] at h ⊢
    exact h.trans (le_max_right _ _)

lemma measureReal_shiftedOriginalRegularizedHeight_le_of_bound
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (z : Lattice) (V : Finset Lattice) (hV : V.Nonempty) (T B : ℝ)
    (hB : D.π.real {ω | T < originalRegularizedHeight D hfinite I s η
      (shiftedLatticeRegion V z) (shiftedLatticeRegion_nonempty hV z) ω} ≤ B) :
    D.π.real {ω | T < shiftedOriginalRegularizedHeight D hfinite I s η z V hV ω} ≤ B := by
  have hm : MeasurableSet {ω | T < originalRegularizedHeight D hfinite I s η
      (shiftedLatticeRegion V z) (shiftedLatticeRegion_nonempty hV z) ω} :=
    measurableSet_lt measurable_const (measurable_originalRegularizedHeight D hfinite I s η
      (shiftedLatticeRegion V z) (shiftedLatticeRegion_nonempty hV z))
  change D.π.real (translate z ⁻¹' {ω | T < originalRegularizedHeight D hfinite I s η
    (shiftedLatticeRegion V z) (shiftedLatticeRegion_nonempty hV z) ω}) ≤ B
  rw [(D.stationary z).measureReal_preimage hm.nullMeasurableSet]
  exact hB

/-- The logarithmic tail on the actual fair-phase law.  The factor two comes
only from taking one environment-level maximum over the two phase shifts. -/
theorem exists_phaseRegularizedHeight_exp_log_sq_tail
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (CI CV : ℝ) (hCI : 1 ≤ CI) (hCV : 1 ≤ CV) :
    ∃ CT CH c : ℝ, 0 < CT ∧ 0 ≤ CH ∧ 0 < c ∧ ∀ (r : ℝ), 1 ≤ r →
      ∀ (I : Finset ℕ), I.Nonempty →
      ∀ (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      ∀ (V : Finset Lattice) (hV : V.Nonempty),
      (I.card : ℝ) ≤ CI * (1 + Real.log r) →
      Real.logb 2 (2 + (V.card : ℝ)) ≤ CV * (1 + Real.log r) →
      (law D).real {a | CT * (1 + Real.log r) ^ 3 <
        phaseRegularizedHeight D hfinite I s η V hV a.1} ≤
        CH * Real.exp (-c * (Real.log r) ^ 2) := by
  obtain ⟨CT, CH, c, hCT, hCH, hc, htail⟩ :=
    exists_originalRegularizedHeight_exp_log_sq_tail D S E hcross hfinite CI CV hCI hCV
  refine ⟨2 * CT, 2 * CH, c, mul_pos (by norm_num) hCT, mul_nonneg (by norm_num) hCH,
    hc, ?_⟩
  intro r hr I hI_nonempty s η hI hη hsum V hV hIcard hVlog
  let T : ℝ := CT * (1 + Real.log r) ^ 3
  let X : Set Environment := {ω | 2 * T < phaseRegularizedHeight D hfinite I s η V hV ω}
  let X₀ : Set Environment := {ω | T < shiftedOriginalRegularizedHeight
    D hfinite I s η 0 V hV ω}
  let X₁ : Set Environment := {ω | T < shiftedOriginalRegularizedHeight
    D hfinite I s η phaseOneAnchor V hV ω}
  have hu : 1 ≤ 1 + Real.log r := by
    have := Real.log_nonneg hr
    linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hXsub : X ⊆ X₀ ∪ X₁ := by
    intro ω hω
    change 2 * T < max (shiftedOriginalRegularizedHeight D hfinite I s η 0 V hV ω)
      (shiftedOriginalRegularizedHeight D hfinite I s η phaseOneAnchor V hV ω) at hω
    rcases lt_max_iff.mp hω with h0 | h1
    · exact Or.inl (lt_of_le_of_lt (by nlinarith) h0)
    · exact Or.inr (lt_of_le_of_lt (by nlinarith) h1)
  have hz (z : Lattice) : D.π.real {ω | T < shiftedOriginalRegularizedHeight
      D hfinite I s η z V hV ω} ≤ CH * Real.exp (-c * (Real.log r) ^ 2) := by
    apply measureReal_shiftedOriginalRegularizedHeight_le_of_bound D hfinite I s η z V hV
    apply htail r hr I hI_nonempty s η hI hη hsum (shiftedLatticeRegion V z)
      (shiftedLatticeRegion_nonempty hV z)
    · simpa only [card_shiftedLatticeRegion] using hIcard
    · simpa only [card_shiftedLatticeRegion] using hVlog
  have h0 : D.π.real X₀ ≤ CH * Real.exp (-c * (Real.log r) ^ 2) := hz 0
  have h1 : D.π.real X₁ ≤ CH * Real.exp (-c * (Real.log r) ^ 2) := hz phaseOneAnchor
  have hπ : D.π.real X ≤ 2 * CH * Real.exp (-c * (Real.log r) ^ 2) := by
    calc
      _ ≤ D.π.real X₀ + D.π.real X₁ := (measureReal_mono hXsub).trans (measureReal_union_le _ _)
      _ ≤ CH * Real.exp (-c * (Real.log r) ^ 2) +
          CH * Real.exp (-c * (Real.log r) ^ 2) := add_le_add h0 h1
      _ = _ := by ring
  have hset : {a : Ω | 2 * T < phaseRegularizedHeight D hfinite I s η V hV a.1} =
      X ×ˢ (Set.univ : Set Phase) := by
    ext a
    simp [X]
  rw [show 2 * CT * (1 + Real.log r) ^ 3 = 2 * T by dsimp [T]; ring,
    hset, measureReal_prod_prod]
  simpa only [probReal_univ, mul_one] using hπ

namespace Client

open SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.Client
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData

/-- Actual regularized centres at a declared family of lattice positions in
the nested changed-cell partition. -/
noncomputable def phaseRegularizedCentres
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    {N M a : ℕ}
    (point : ((Fin N × Fin N) × (Fin M × Fin M)) → (Fin a × Fin a) → Lattice) :
    (Fin N × Fin N) → (Fin M × Fin M) → (Fin a × Fin a) → Ω → ℝ :=
  fun q j z a => phaseRegularizedValueAt D hfinite I s η a.2 (point (q, j) z) a.1

/-- Exact global-height domination for the actual nested family, once its
centre positions are in the finite region used to define the maximum. -/
theorem actualNested_phaseRegularized_cutoffHeight_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r)
    (point : ((Fin N × Fin N) × (Fin M × Fin M)) → (Fin a × Fin a) → Lattice)
    (V : Finset Lattice) (hV : V.Nonempty)
    (hpoint : ∀ qj z, point qj z ∈ V) :
    ∀ ω qj, (actualNestedChangedCellFamily D hfinite oldCut newCut N M a r
      hN hM ha hr (phaseRegularizedCentres D hfinite I s η point) qj ω).cutoffHeight ≤
        phaseRegularizedHeight D hfinite I s η V hV ω.1 := by
  let _ : NeZero a := ⟨ha.ne'⟩
  intro ω qj
  unfold SquareIce.FiniteCell.ShortInterval.ChangedCellTileData.cutoffHeight
  apply Finset.sup'_le
  intro z hz
  change |phaseRegularizedValueAt D hfinite I s η ω.2 (point qj z) ω.1| ≤ _
  exact abs_phaseRegularizedValueAt_le_height D hfinite I s η ω.2 (point qj z)
    V hV (hpoint qj z) ω.1

lemma measurable_phaseRegularizedHeight_comp_fst
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (V : Finset Lattice) (hV : V.Nonempty) :
    Measurable (fun a : Ω => phaseRegularizedHeight D hfinite I s η V hV a.1) :=
  (measurable_phaseRegularizedHeight D hfinite I s η V hV).comp measurable_fst

end Client
end
end SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum
