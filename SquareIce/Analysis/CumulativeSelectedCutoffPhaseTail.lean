import SquareIce.Components.O1UnpinnedFirstDefectClient
import SquareIce.Analysis.CumulativeNonperiodicQhcomp
import Mathlib.Data.Nat.Log

set_option autoImplicit false
set_option warningAsError true

/-!
# Scale-relative small-exponent phase tails

On an east-axis endpoint of radius `n ≥ 4`, an explicit horizontal rooted
carrier makes the protective delay at most `Nat.log 2 n + 7`. The two adjacent
phase anchors increase this uniform gap to eight. Choosing the cutoff
`Nat.log 2 n` therefore satisfies covariance separation and replaces the
endpoint-dependent `ρ^{-K}` loss by a uniform `ρ^{-7}` loss.

The main results are a uniform phase-tail bound at this scale-relative cutoff
and a uniform integer-radius original-height finite-cutoff comparison. Neither
is an all-level/all-endpoint replacement for `crossingArmPhaseTailBound`; they
do not prove full `qheight`, O1, `qip`, or a native `SourceInput`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set UnitAddTorus RCLike InnerProductSpace
open SquareIce Environment

namespace SquareIce.Analysis.CumulativeSelectedCutoffPhaseTail

open InfiniteVolume Components ComponentBandBridge ComponentNormalized
open InfiniteVolume.PhaseAugmented
open SquareIce.TorusLimit
open ComponentBandBridge.CompatibleO1
open ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2CoherentBandMoments
open SquareIce.Analysis.CumulativeNormalizedGeneration
open ComponentBandBridge.ComponentNormalized.ProtectiveTail
open ComponentBandBridge.O1O3ProtectiveBatch
open SquareIce.Analysis.CumulativePhaseCorrectedMass
open SquareIce.Analysis.CumulativeNonperiodicQhcomp
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.CumulativeQaddUpper
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2SpectralTraceLimit
open SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

/-- The second-moment rate obtained by taking a square root of the
first-defect failure mass. -/
private noncomputable def smallExponentSecondRate (β : ℝ) : ℝ :=
  Real.sqrt ((2⁻¹ : ℝ) ^ β)

private lemma smallExponentSecondRate_nonneg (β : ℝ) :
    0 ≤ smallExponentSecondRate β :=
  Real.sqrt_nonneg _

private lemma smallExponentSecondRate_pos (β : ℝ) :
    0 < smallExponentSecondRate β := by
  unfold smallExponentSecondRate
  exact Real.sqrt_pos.2 (Real.rpow_pos_of_pos (by norm_num) β)

private lemma smallExponentSecondRate_lt_one {β : ℝ} (hβ : 0 < β) :
    smallExponentSecondRate β < 1 := by
  have hr0 : 0 ≤ (2⁻¹ : ℝ) ^ β := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2⁻¹ : ℝ) ^ β < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  simpa only [smallExponentSecondRate, Real.sqrt_one] using
    Real.sqrt_lt_sqrt hr0 hr1

private lemma smallExponentSecondRate_le_one {β : ℝ} (hβ : 0 < β) :
    smallExponentSecondRate β ≤ 1 :=
  (smallExponentSecondRate_lt_one hβ).le

private lemma sqrt_nat_pow {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    Real.sqrt (r ^ n) = (Real.sqrt r) ^ n := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]
  congr 1
  ring

private lemma two_pow_clog_le_two_mul {a : ℕ} (ha : 1 ≤ a) :
    2 ^ Nat.clog 2 a ≤ 2 * a := by
  let k := Nat.clog 2 a
  change 2 ^ k ≤ 2 * a
  by_cases hk : k = 0
  · rw [hk, pow_zero]
    omega
  · have hprev : k - 1 < Nat.clog 2 a := by
      change k - 1 < k
      omega
    have hp : 2 ^ (k - 1) < a := Nat.pow_lt_of_lt_clog hprev
    calc
      2 ^ k = 2 ^ (k - 1 + 1) := by congr 1; omega
      _ = 2 ^ (k - 1) * 2 := pow_succ _ _
      _ ≤ 2 * a := by omega

/-- Logarithmically delayed protective failure. This is the same enclosing
circuit argument as `exists_geometric_dyadicProtection_tail_of_firstDefect`,
with `K = clog₂(2q)` rather than the coarse `K = 2q`. The returned bounds make
clear that only the delay, not the late failure prefactor, grows with `q`. -/
private theorem exists_log_dyadicProtection_tail_of_firstDefect
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (x : Lattice) {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β)) :
    ∃ q : ℕ, ∃ K : ℕ, ∃ C : ℝ, 4 ≤ q ∧ K = Nat.clog 2 (2 * q) ∧
      0 ≤ C ∧ C ≤ 2 * ((2⁻¹ : ℝ) ^ β) ∧ (2 : ℕ) ^ K ≤ 4 * q ∧ ∀ n : ℕ,
      D.π.real {ω | ShellConstantAt
        (AEActualBandData.dyadicBand D hfinite (n + (K + 4))) x ω}ᶜ ≤
        C * ((2⁻¹ : ℝ) ^ β) ^ n := by
  obtain ⟨q, hq, T, hx, hinner, hroot⟩ := exists_rootedCarrier_of_facePath
    (facePath_to_actual (0 : Lattice) x)
  let K : ℕ := Nat.clog 2 (2 * q)
  have hK : 2 * q ≤ (2 : ℕ) ^ K := by
    dsimp [K]
    exact Nat.le_pow_clog Nat.one_lt_two (2 * q)
  have hKupper : (2 : ℕ) ^ K ≤ 4 * q := by
    calc
      (2 : ℕ) ^ K = 2 ^ Nat.clog 2 (2 * q) := rfl
      _ ≤ 2 * (2 * q) := two_pow_clog_le_two_mul (by omega)
      _ = 4 * q := by omega
  have hqratio : (q : ℝ) / (2 : ℝ) ^ K ≤ 2⁻¹ := by
    have hh : 2 * (q : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hK
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)).2
    linarith
  have hCupper : 2 * ((q : ℝ) / (2 : ℝ) ^ K) ^ β ≤
      2 * ((2⁻¹ : ℝ) ^ β) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hqratio hβ.le) (by norm_num)
  refine ⟨q, K, 2 * ((q : ℝ) / (2 : ℝ) ^ K) ^ β,
    hq, rfl, by positivity, hCupper, hKupper, ?_⟩
  intro n
  let R : ℕ := 2 ^ (n + K)
  let j : ℕ := n + (K + 4)
  let B := AEActualBandData.dyadicBand D hfinite j
  have hR : 1 ≤ R := by
    dsimp [R]
    exact Nat.one_le_pow _ _ (by norm_num)
  have hqR : 2 * q ≤ R := hK.trans (by
    dsimp [R]
    exact Nat.pow_le_pow_right (by decide) (by omega))
  have hqR' : (q : ℝ) ≤ (R : ℝ) / 2 := by
    have hh : (2 * q : ℕ) ≤ R := hqR
    have ht : 2 * (q : ℝ) ≤ (R : ℝ) := by exact_mod_cast hh
    linarith
  have houter (w : Lattice) (hw : w ∈ T) : w ∈ centeredFaceBox 0 R := by
    have h := hinner w hw
    have hh : (q : ℤ) ≤ (R : ℤ) := by exact_mod_cast (show q ≤ R by omega)
    rw [mem_centeredFaceBox] at h ⊢
    omega
  have hscale : 1 + 4 * (R : ℝ) ≤ B.scale := by
    rw [show B.scale = dyadicScale j by rfl]
    unfold dyadicScale
    have he : j = (n + K) + 4 := by dsimp [j]; omega
    rw [he, pow_add]
    norm_num
    have hR' : (1 : ℝ) ≤ (2 : ℝ) ^ (n + K) := one_le_pow₀ (by norm_num)
    dsimp [R]
    push_cast
    linarith
  have hg := hfirst 0 (q : ℝ) (R : ℝ) (by exact_mod_cast hq) hqR'
  simp only [Nat.floor_natCast] at hg
  have hb := measure_protective_compl_le_of_twoOrientation_failure B T
    hinner (Nat.lt_succ_self q) houter hroot (hroot x hx) hscale hg
  have hset : {ω | ShellConstantBetween B 0 x ω} =
      {ω | ShellConstantAt B x ω} := by
    ext ω
    unfold ShellConstantBetween ShellConstantAt
    constructor <;> intro h i hi
    · exact (h i hi.symm).symm
    · exact (h i hi.symm).symm
  rw [hset] at hb
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  change D.π.real {ω | ShellConstantAt B x ω}ᶜ ≤ _
  apply hr.trans
  have hpow : (R : ℝ) = (2 : ℝ) ^ K * (2 : ℝ) ^ n := by
    dsimp [R]
    push_cast
    rw [pow_add, mul_comm]
  have hbase : (q : ℝ) / (R : ℝ) =
      ((q : ℝ) / (2 : ℝ) ^ K) * (2⁻¹ : ℝ) ^ n := by
    rw [hpow, inv_pow]
    field_simp
  rw [hbase, Real.mul_rpow (by positivity) (by positivity)]
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    mul_comm (n : ℝ) β, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    Real.rpow_natCast]
  simp only [mul_assoc, le_refl]

/-- Quantitative form of the small-exponent L2 argument. The existing
`summable_integral_dyadicIncrement_sq_of_small_arm_exponent` follows from this
shifted geometric bound, but its statement alone would not recover it. -/
private theorem exists_shifted_geometric_dyadicIncrement_sq_of_firstDefect
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D) (x : Lattice) {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β)) :
    ∃ J : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∫ ω, dyadicIncrement D (actualOddFiniteField D E hradius)
        (n + J) x ω ^ 2 ∂D.π) ≤ C * smallExponentSecondRate β ^ n := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨M, _hM, hfour⟩ := exists_uniform_dyadicIncrement_evenMoment_of_physical_count
    D E hradius hcross S 1
  obtain ⟨_q, K, C, _hq, _hKdef, hC, _hCupper, _hKupper, hfail⟩ :=
    exists_log_dyadicProtection_tail_of_firstDefect D hfinite x hβ hfirst
  let J := K + 4
  let r : ℝ := (2⁻¹ : ℝ) ^ β
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  refine ⟨J, Real.sqrt M * Real.sqrt C, mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  intro n
  let B := AEActualBandData.dyadicBand D hfinite (n + J)
  calc
    (∫ ω, dyadicIncrement D hfinite (n + J) x ω ^ 2 ∂D.π) ≤
        Real.sqrt M * Real.sqrt (C * r ^ n) :=
      integral_normalizedIncrement_sq_le_of_bounds B x
        (measurableSet_shellConstantAt B x) Subset.rfl
        (by simpa [B, dyadicIncrement] using hfour (n + J) x) (hfail n)
    _ = (Real.sqrt M * Real.sqrt C) * smallExponentSecondRate β ^ n := by
      rw [Real.sqrt_mul hC, sqrt_nat_pow hr0]
      simp only [smallExponentSecondRate, r, mul_assoc]

/-- Delaying a shifted geometric majorant weakens only its initial segment:
no extra constant is needed because `ρ ≤ 1`. -/
private lemma le_of_shifted_geometric_of_le_shift
    {f : ℕ → ℝ} {ρ C : ℝ} {J K : ℕ}
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hJK : J ≤ K)
    (h : ∀ n : ℕ, f (n + J) ≤ C * ρ ^ n) (n : ℕ) :
    f (n + K) ≤ C * ρ ^ n := by
  calc
    f (n + K) = f ((n + (K - J)) + J) := congrArg f (by omega)
    _ ≤ C * ρ ^ (n + (K - J)) := h (n + (K - J))
    _ = (C * ρ ^ n) * ρ ^ (K - J) := by rw [pow_add]; ring
    _ ≤ (C * ρ ^ n) * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0 hρ1)
        (mul_nonneg hC (pow_nonneg hρ0 n))
    _ = C * ρ ^ n := mul_one _

private lemma integrable_normalizedIncrement_sq
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι) (x : Lattice) :
    Integrable (fun ω => normalizedIncrement B x ω ^ 2) D.π :=
  ((memLp_normalizedIncrement_four B x).mono_exponent
    (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq

private lemma integral_normalizedIncrementBetween_sq_le_two
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x y : Lattice) :
    (∫ ω, normalizedIncrementBetween B x y ω ^ 2 ∂D.π) ≤
      2 * (∫ ω, normalizedIncrement B x ω ^ 2 ∂D.π) +
        2 * (∫ ω, normalizedIncrement B y ω ^ 2 ∂D.π) := by
  have hix := integrable_normalizedIncrement_sq B x
  have hiy := integrable_normalizedIncrement_sq B y
  have hi : Integrable (fun ω => normalizedIncrementBetween B x y ω ^ 2) D.π :=
    ((memLp_normalizedValue B x 2).sub (memLp_normalizedValue B y 2)).integrable_sq
  calc
    (∫ ω, normalizedIncrementBetween B x y ω ^ 2 ∂D.π) ≤
        ∫ ω, (2 * normalizedIncrement B x ω ^ 2 +
          2 * normalizedIncrement B y ω ^ 2) ∂D.π := by
      apply integral_mono hi ((hix.const_mul 2).add (hiy.const_mul 2))
      intro ω
      simp only [Pi.add_apply]
      rw [show normalizedIncrementBetween B x y ω =
        normalizedIncrement B x ω - normalizedIncrement B y ω by
        unfold normalizedIncrementBetween normalizedIncrement
        ring]
      nlinarith [sq_nonneg (normalizedIncrement B x ω + normalizedIncrement B y ω)]
    _ = 2 * (∫ ω, normalizedIncrement B x ω ^ 2 ∂D.π) +
        2 * (∫ ω, normalizedIncrement B y ω ^ 2 ∂D.π) := by
      rw [integral_add (hix.const_mul 2) (hiy.const_mul 2),
        integral_const_mul, integral_const_mul]

/-- One fixed phase combines its two shifted origin-increment majorants. -/
private lemma fixedPhaseShellEnergy_shifted_geometric
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (J : Lattice → ℕ) (C : Lattice → ℝ)
    (hC : ∀ z, 0 ≤ C z)
    (hbound : ∀ (z : Lattice) (n : ℕ),
      (∫ ω, dyadicIncrement D hfinite (n + J z) z ω ^ 2 ∂D.π) ≤ C z * ρ ^ n)
    (σ : Phase) (x : Lattice) :
    let K := max (J (x - phaseAnchor σ)) (J (0 - phaseAnchor σ))
    let A := 2 * (C (x - phaseAnchor σ) + C (0 - phaseAnchor σ))
    0 ≤ A ∧ ∀ n : ℕ,
      fixedPhaseShellEnergy D hfinite σ (n + K) x ≤ A * ρ ^ n := by
  let u := x - phaseAnchor σ
  let v := 0 - phaseAnchor σ
  let K := max (J u) (J v)
  let A := 2 * (C u + C v)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (by norm_num) (add_nonneg (hC u) (hC v))
  refine ⟨hA, ?_⟩
  intro n
  have hu : (∫ ω, dyadicIncrement D hfinite (n + K) u ω ^ 2 ∂D.π) ≤
      C u * ρ ^ n :=
    le_of_shifted_geometric_of_le_shift
      (f := fun j => ∫ ω, dyadicIncrement D hfinite j u ω ^ 2 ∂D.π)
      (J := J u) (K := K) (hC u) hρ0 hρ1
      (Nat.le_max_left _ _) (hbound u) n
  have hv : (∫ ω, dyadicIncrement D hfinite (n + K) v ω ^ 2 ∂D.π) ≤
      C v * ρ ^ n :=
    le_of_shifted_geometric_of_le_shift
      (f := fun j => ∫ ω, dyadicIncrement D hfinite j v ω ^ 2 ∂D.π)
      (J := J v) (K := K) (hC v) hρ0 hρ1
      (Nat.le_max_right _ _) (hbound v) n
  change fixedPhaseShellEnergy D hfinite σ (n + K) x ≤ A * ρ ^ n
  unfold fixedPhaseShellEnergy
  rw [integral_normalizedPhaseIncrement_sq_eq_originalBetween]
  change (∫ ω, normalizedIncrementBetween
    (AEActualBandData.dyadicBand D hfinite (n + K)) u v ω ^ 2 ∂D.π) ≤ _
  calc
    _ ≤ 2 * (∫ ω, normalizedIncrement
          (AEActualBandData.dyadicBand D hfinite (n + K)) u ω ^ 2 ∂D.π) +
        2 * (∫ ω, normalizedIncrement
          (AEActualBandData.dyadicBand D hfinite (n + K)) v ω ^ 2 ∂D.π) :=
      integral_normalizedIncrementBetween_sq_le_two _ _ _
    _ ≤ 2 * (C u * ρ ^ n) + 2 * (C v * ρ ^ n) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hu (by norm_num))
        (mul_le_mul_of_nonneg_left hv (by norm_num))
    _ = A * ρ ^ n := by dsimp [A]; ring

/-- A quantitative augmented-shell majorant after a common shift. The four
origin endpoints are the two anchored endpoints for each checkerboard phase. -/
private theorem exists_shifted_geometric_phaseShellEnergy_of_firstDefect
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D) (x : Lattice) {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β)) :
    let hfinite := actualOddFiniteField D E hradius
    let ρ := smallExponentSecondRate β
    ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
      phaseShellEnergy D hfinite (n + K) x ≤ A * ρ ^ n := by
  let hfinite := actualOddFiniteField D E hradius
  let ρ := smallExponentSecondRate β
  have hρ0 : 0 ≤ ρ := smallExponentSecondRate_nonneg β
  have hρ1 : ρ ≤ 1 := smallExponentSecondRate_le_one hβ
  have hpoint : ∀ z : Lattice, ∃ J : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∫ ω, dyadicIncrement D hfinite (n + J) z ω ^ 2 ∂D.π) ≤
        C * ρ ^ n := by
    intro z
    exact exists_shifted_geometric_dyadicIncrement_sq_of_firstDefect
      D E hradius hcross S z hβ hfirst
  choose J C hC hbound using hpoint
  let K0 := max (J (x - phaseAnchor 0)) (J (0 - phaseAnchor 0))
  let K1 := max (J (x - phaseAnchor 1)) (J (0 - phaseAnchor 1))
  let A0 := 2 * (C (x - phaseAnchor 0) + C (0 - phaseAnchor 0))
  let A1 := 2 * (C (x - phaseAnchor 1) + C (0 - phaseAnchor 1))
  obtain ⟨hA0, h0⟩ := fixedPhaseShellEnergy_shifted_geometric
    D hfinite ρ hρ0 hρ1 J C hC hbound 0 x
  obtain ⟨hA1, h1⟩ := fixedPhaseShellEnergy_shifted_geometric
    D hfinite ρ hρ0 hρ1 J C hC hbound 1 x
  change 0 ≤ A0 at hA0
  change 0 ≤ A1 at hA1
  change ∀ n, fixedPhaseShellEnergy D hfinite 0 (n + K0) x ≤ A0 * ρ ^ n at h0
  change ∀ n, fixedPhaseShellEnergy D hfinite 1 (n + K1) x ≤ A1 * ρ ^ n at h1
  let K := max K0 K1
  let A := (A0 + A1) / 2
  refine ⟨K, A, div_nonneg (add_nonneg hA0 hA1) (by norm_num), ?_⟩
  intro n
  have h0' := le_of_shifted_geometric_of_le_shift
    (f := fun j => fixedPhaseShellEnergy D hfinite 0 j x)
    (J := K0) (K := K) hA0 hρ0 hρ1 (Nat.le_max_left _ _) h0 n
  have h1' := le_of_shifted_geometric_of_le_shift
    (f := fun j => fixedPhaseShellEnergy D hfinite 1 j x)
    (J := K1) (K := K) hA1 hρ0 hρ1 (Nat.le_max_right _ _) h1 n
  rw [phaseShellEnergy_eq_average]
  change (fixedPhaseShellEnergy D hfinite 0 (n + K) x +
    fixedPhaseShellEnergy D hfinite 1 (n + K) x) / 2 ≤ A * ρ ^ n
  calc
    _ ≤ (A0 * ρ ^ n + A1 * ρ ^ n) / 2 := by linarith
    _ = A * ρ ^ n := by dsimp [A]; ring

/-- A global-in-level shell bound also controls the finite initial segment,
which the shifted first-defect estimate deliberately does not discuss. -/
private lemma phaseShellEnergy_le_of_uniform_secondMoment
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M : ℝ)
    (hsecond : ∀ (j : ℕ) (z : Lattice),
      (∫ ω, dyadicIncrement D hfinite j z ω ^ 2 ∂D.π) ≤ M)
    (j : ℕ) (x : Lattice) :
    phaseShellEnergy D hfinite j x ≤ 4 * M := by
  have hfixed (σ : Phase) : fixedPhaseShellEnergy D hfinite σ j x ≤ 4 * M := by
    unfold fixedPhaseShellEnergy
    rw [integral_normalizedPhaseIncrement_sq_eq_originalBetween]
    calc
      _ ≤ 2 * (∫ ω, normalizedIncrement
            (AEActualBandData.dyadicBand D hfinite j)
            (x - phaseAnchor σ) ω ^ 2 ∂D.π) +
          2 * (∫ ω, normalizedIncrement
            (AEActualBandData.dyadicBand D hfinite j)
            (0 - phaseAnchor σ) ω ^ 2 ∂D.π) :=
        integral_normalizedIncrementBetween_sq_le_two _ _ _
      _ ≤ 2 * M + 2 * M :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hsecond j (x - phaseAnchor σ)) (by norm_num))
          (mul_le_mul_of_nonneg_left (hsecond j (0 - phaseAnchor σ)) (by norm_num))
      _ = 4 * M := by ring
  rw [phaseShellEnergy_eq_average]
  linarith [hfixed 0, hfixed 1]

/-- A uniform cap and a geometric bound after `K` combine into one geometric
bound at every index. Delaying costs exactly the factor `ρ⁻¹ ^ K`. -/
private lemma geometric_of_cap_and_shift
    {f : ℕ → ℝ} {ρ U A : ℝ} {K : ℕ}
    (hU : 0 ≤ U) (hA : 0 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hcap : ∀ j : ℕ, f j ≤ U)
    (hshift : ∀ n : ℕ, f (n + K) ≤ A * ρ ^ n) :
    0 ≤ (U + A) / ρ ^ K ∧ ∀ j : ℕ,
      f j ≤ ((U + A) / ρ ^ K) * ρ ^ j := by
  have hρ0' : 0 ≤ ρ := hρ0.le
  have hρpow : 0 < ρ ^ K := pow_pos hρ0 K
  refine ⟨div_nonneg (add_nonneg hU hA) hρpow.le, ?_⟩
  intro j
  by_cases hj : j < K
  · calc
      f j ≤ U := hcap j
      _ ≤ U + A := le_add_of_nonneg_right hA
      _ = ((U + A) / ρ ^ K) * ρ ^ K := by field_simp [hρpow.ne']
      _ ≤ ((U + A) / ρ ^ K) * ρ ^ j :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hρ0' hρ1 (Nat.le_of_lt hj))
          (div_nonneg (add_nonneg hU hA) hρpow.le)
  · have hKj : K ≤ j := Nat.le_of_not_gt hj
    calc
      f j = f ((j - K) + K) := congrArg f (by omega)
      _ ≤ A * ρ ^ (j - K) := hshift (j - K)
      _ ≤ (U + A) * ρ ^ (j - K) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hU) (pow_nonneg hρ0' _)
      _ = ((U + A) / ρ ^ K) * ρ ^ j := by
        have hpow : ρ ^ j = ρ ^ (j - K) * ρ ^ K := by
          calc
            ρ ^ j = ρ ^ ((j - K) + K) := congrArg (fun n : ℕ => ρ ^ n) (by omega)
            _ = ρ ^ (j - K) * ρ ^ K := pow_add _ _ _
        rw [hpow]
        field_simp [hρpow.ne']

/-- The horizontal segment joining the origin to `(k,0)`. -/
private def eastSegment (k : ℤ) : Set Lattice :=
  {w | w.2 = 0 ∧ min 0 k ≤ w.1 ∧ w.1 ≤ max 0 k}

/-- Its explicit enclosing radius, with the source's minimum radius four. -/
private def eastCarrierRadius (k : ℤ) : ℕ := max 4 k.natAbs

private lemma eastCarrierRadius_ge_four (k : ℤ) : 4 ≤ eastCarrierRadius k :=
  le_max_left _ _

private lemma east_mem_eastSegment (k : ℤ) : (k, 0) ∈ eastSegment k := by
  simp [eastSegment]

private lemma eastSegment_subset_box {k : ℤ} {w : Lattice}
    (hw : w ∈ eastSegment k) : w ∈ centeredFaceBox 0 (eastCarrierRadius k) := by
  rcases hw with ⟨hw2, hlo, hhi⟩
  have habs : |w.1| ≤ |k| := by
    rcases le_total 0 k with hk | hk
    · have hw0 : 0 ≤ w.1 := by simpa [min_eq_left hk] using hlo
      have hwk : w.1 ≤ k := by simpa [max_eq_right hk] using hhi
      rw [abs_of_nonneg hw0, abs_of_nonneg hk]
      exact hwk
    · have hw0 : w.1 ≤ 0 := by simpa [max_eq_left hk] using hhi
      have hkw : k ≤ w.1 := by simpa [min_eq_right hk] using hlo
      rw [abs_of_nonpos hw0, abs_of_nonpos hk]
      omega
  have hknat : k.natAbs ≤ eastCarrierRadius k := le_max_right _ _
  have hkint : |k| ≤ (eastCarrierRadius k : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hknat
  have hwint : |w.1| ≤ (eastCarrierRadius k : ℤ) := habs.trans hkint
  rw [mem_centeredFaceBox]
  exact ⟨by simpa using abs_le.mp hwint, by simp [hw2]⟩

private lemma rtc_east_segment (k : ℤ) (N : ℕ) (hN : (N : ℤ) ≤ k) :
    Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ eastSegment k ∧ v ∈ eastSegment k)
      (0, 0) ((N : ℤ), 0) := by
  induction N with
  | zero => exact Relation.ReflTransGen.refl
  | succ N ih =>
      have hNk : (N : ℤ) ≤ k := by push_cast at hN ⊢; omega
      have hmem (n : ℕ) (hn : (n : ℤ) ≤ k) : ((n : ℤ), 0) ∈ eastSegment k := by
        refine ⟨rfl, ?_, ?_⟩ <;> dsimp <;> omega
      exact (ih hNk).tail ⟨by
        rw [adjacent_iff_coords]
        left
        constructor
        · push_cast
          ring
        · rfl, hmem N hNk, hmem (N + 1) hN⟩

private lemma rtc_west_segment (k : ℤ) (N : ℕ) (hN : k ≤ -(N : ℤ)) :
    Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ eastSegment k ∧ v ∈ eastSegment k)
      (0, 0) (-(N : ℤ), 0) := by
  induction N with
  | zero => exact Relation.ReflTransGen.refl
  | succ N ih =>
      have hNk : k ≤ -(N : ℤ) := by push_cast at hN ⊢; omega
      have hmem (n : ℕ) (hn : k ≤ -(n : ℤ)) : (-(n : ℤ), 0) ∈ eastSegment k := by
        refine ⟨rfl, ?_, ?_⟩ <;> dsimp <;> omega
      exact (ih hNk).tail ⟨by
        rw [adjacent_iff_coords]
        right
        left
        constructor
        · push_cast
          ring
        · rfl, hmem N hNk, hmem (N + 1) hN⟩

private lemma rooted_eastSegment {k : ℤ} {w : Lattice} (hw : w ∈ eastSegment k) :
    Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ eastSegment k ∧ v ∈ eastSegment k)
      0 w := by
  rcases hw with ⟨hw2, hlo, hhi⟩
  rcases le_total 0 k with hk | hk
  · have hw0 : 0 ≤ w.1 := by simpa [min_eq_left hk] using hlo
    have hwk : w.1 ≤ k := by simpa [max_eq_right hk] using hhi
    let N := w.1.natAbs
    have hNw : (N : ℤ) = w.1 := by dsimp [N]; omega
    have hNk : (N : ℤ) ≤ k := hNw.trans_le hwk
    have hp := rtc_east_segment k N hNk
    have heq : ((N : ℤ), 0) = w := by ext <;> simp [hNw, hw2]
    rw [← heq]
    exact hp
  · have hw0 : w.1 ≤ 0 := by simpa [max_eq_left hk] using hhi
    have hkw : k ≤ w.1 := by simpa [min_eq_right hk] using hlo
    let N := w.1.natAbs
    have hNw : -(N : ℤ) = w.1 := by dsimp [N]; omega
    have hNk : k ≤ -(N : ℤ) := hNw ▸ hkw
    have hp := rtc_west_segment k N hNk
    have heq : (-(N : ℤ), 0) = w := by ext <;> simp [hNw, hw2]
    rw [← heq]
    exact hp

private lemma exists_explicit_eastCarrier (k : ℤ) :
    ∃ q : ℕ, q = eastCarrierRadius k ∧ 4 ≤ q ∧ ∃ T : Set Lattice,
      (k, 0) ∈ T ∧ (∀ w ∈ T, w ∈ centeredFaceBox 0 q) ∧
      (∀ w ∈ T, Relation.ReflTransGen
        (fun u v : Lattice => Adjacent u v ∧ u ∈ T ∧ v ∈ T) 0 w) := by
  refine ⟨eastCarrierRadius k, rfl, eastCarrierRadius_ge_four k,
    eastSegment k, east_mem_eastSegment k, ?_, ?_⟩
  · intro w hw
    exact eastSegment_subset_box hw
  · intro w hw
    exact rooted_eastSegment hw

private lemma eastCarrierRadius_le_two_mul {k : ℤ} (hk : 4 ≤ k.natAbs) :
    eastCarrierRadius k ≤ 2 * k.natAbs := by
  unfold eastCarrierRadius
  rw [max_eq_right hk]
  omega

private lemma eastDelay_le_log_add_seven {k : ℤ} (hk : 4 ≤ k.natAbs) :
    Nat.clog 2 (2 * eastCarrierRadius k) + 4 ≤ Nat.log 2 k.natAbs + 7 := by
  have hq : 2 * eastCarrierRadius k ≤ 4 * k.natAbs := by
    have := eastCarrierRadius_le_two_mul hk
    omega
  have hn : k.natAbs < 2 ^ (Nat.log 2 k.natAbs + 1) := by
    simpa only [Nat.succ_eq_add_one] using
      Nat.lt_pow_succ_log_self Nat.one_lt_two k.natAbs
  have hpow : 2 * eastCarrierRadius k ≤ 2 ^ (Nat.log 2 k.natAbs + 3) := by
    have hmul : 4 * k.natAbs < 4 * 2 ^ (Nat.log 2 k.natAbs + 1) :=
      Nat.mul_lt_mul_of_pos_left hn (by decide)
    have heq : 4 * 2 ^ (Nat.log 2 k.natAbs + 1) =
        2 ^ (Nat.log 2 k.natAbs + 3) := by
      calc
        4 * 2 ^ (Nat.log 2 k.natAbs + 1) =
            2 ^ (Nat.log 2 k.natAbs + 1) * 2 ^ 2 := by ring
        _ = 2 ^ ((Nat.log 2 k.natAbs + 1) + 2) := (pow_add _ _ _).symm
        _ = 2 ^ (Nat.log 2 k.natAbs + 3) := by congr 1
    omega
  have hclog : Nat.clog 2 (2 * eastCarrierRadius k) ≤ Nat.log 2 k.natAbs + 3 :=
    Nat.clog_le_of_le_pow hpow
  omega

/-- The delay of the quantitative second-moment estimate on the east axis. -/
private def eastSecondDelay (k : ℤ) : ℕ :=
  Nat.clog 2 (2 * eastCarrierRadius k) + 4

private lemma eastSecondDelay_le_log_add_eight_of_natAbs_le_two_mul
    {m : ℤ} {n : ℕ} (hn : 4 ≤ n) (hm : m.natAbs ≤ 2 * n) :
    eastSecondDelay m ≤ Nat.log 2 n + 8 := by
  by_cases hm4 : 4 ≤ m.natAbs
  · have h := eastDelay_le_log_add_seven hm4
    have hlog : Nat.log 2 m.natAbs ≤ Nat.log 2 n + 1 := by
      calc
        Nat.log 2 m.natAbs ≤ Nat.log 2 (2 * n) := Nat.log_mono_right hm
        _ = Nat.log 2 (n * 2) := by rw [Nat.mul_comm]
        _ = Nat.log 2 n + 1 := Nat.log_mul_base Nat.one_lt_two (by omega)
    dsimp only [eastSecondDelay]
    omega
  · have hm4' : m.natAbs ≤ 4 := by omega
    have hq : eastCarrierRadius m = 4 := max_eq_left hm4'
    have hc : Nat.clog 2 (2 * eastCarrierRadius m) ≤ 3 :=
      Nat.clog_le_of_le_pow (by norm_num [hq])
    dsimp only [eastSecondDelay]
    omega

/-- The logarithmically delayed protective estimate with its radius made
explicit on a horizontal carrier. -/
private theorem exists_east_log_dyadicProtection_tail_of_firstDefect
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (k : ℤ) {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β)) :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ 2 * ((2⁻¹ : ℝ) ^ β) ∧ ∀ n : ℕ,
      D.π.real {ω | ShellConstantAt
        (AEActualBandData.dyadicBand D hfinite (n + eastSecondDelay k))
          ((k, 0) : Lattice) ω}ᶜ ≤ C * ((2⁻¹ : ℝ) ^ β) ^ n := by
  let q := eastCarrierRadius k
  let T := eastSegment k
  have hq : 4 ≤ q := eastCarrierRadius_ge_four k
  have hx : ((k, 0) : Lattice) ∈ T := east_mem_eastSegment k
  have hinner : ∀ w ∈ T, w ∈ centeredFaceBox 0 q := by
    intro w hw
    exact eastSegment_subset_box hw
  have hroot : ∀ w ∈ T, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ T ∧ v ∈ T) 0 w := by
    intro w hw
    exact rooted_eastSegment hw
  let K : ℕ := Nat.clog 2 (2 * q)
  have hK : 2 * q ≤ (2 : ℕ) ^ K := by
    dsimp [K]
    exact Nat.le_pow_clog Nat.one_lt_two (2 * q)
  have hqratio : (q : ℝ) / (2 : ℝ) ^ K ≤ 2⁻¹ := by
    have hh : 2 * (q : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hK
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)).2
    linarith
  have hCupper : 2 * ((q : ℝ) / (2 : ℝ) ^ K) ^ β ≤
      2 * ((2⁻¹ : ℝ) ^ β) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hqratio hβ.le) (by norm_num)
  refine ⟨2 * ((q : ℝ) / (2 : ℝ) ^ K) ^ β, by positivity, hCupper, ?_⟩
  intro n
  let R : ℕ := 2 ^ (n + K)
  let j : ℕ := n + (K + 4)
  let B := AEActualBandData.dyadicBand D hfinite j
  have hqR : 2 * q ≤ R := hK.trans (by
    dsimp [R]
    exact Nat.pow_le_pow_right (by decide) (by omega))
  have hqR' : (q : ℝ) ≤ (R : ℝ) / 2 := by
    have hh : (2 * q : ℕ) ≤ R := hqR
    have ht : 2 * (q : ℝ) ≤ (R : ℝ) := by exact_mod_cast hh
    linarith
  have houter (w : Lattice) (hw : w ∈ T) : w ∈ centeredFaceBox 0 R := by
    have h := hinner w hw
    have hh : (q : ℤ) ≤ (R : ℤ) := by exact_mod_cast (show q ≤ R by omega)
    rw [mem_centeredFaceBox] at h ⊢
    omega
  have hscale : 1 + 4 * (R : ℝ) ≤ B.scale := by
    rw [show B.scale = dyadicScale j by rfl]
    unfold dyadicScale
    have he : j = (n + K) + 4 := by dsimp [j]; omega
    rw [he, pow_add]
    norm_num
    have hR' : (1 : ℝ) ≤ (2 : ℝ) ^ (n + K) := one_le_pow₀ (by norm_num)
    dsimp [R]
    push_cast
    linarith
  have hg := hfirst 0 (q : ℝ) (R : ℝ) (by exact_mod_cast hq) hqR'
  simp only [Nat.floor_natCast] at hg
  have hb := measure_protective_compl_le_of_twoOrientation_failure B T
    hinner (Nat.lt_succ_self q) houter hroot (hroot _ hx) hscale hg
  have hset : {ω | ShellConstantBetween B 0 ((k, 0) : Lattice) ω} =
      {ω | ShellConstantAt B ((k, 0) : Lattice) ω} := by
    ext ω
    unfold ShellConstantBetween ShellConstantAt
    constructor <;> intro h i hi
    · exact (h i hi.symm).symm
    · exact (h i hi.symm).symm
  rw [hset] at hb
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  change D.π.real {ω | ShellConstantAt B ((k, 0) : Lattice) ω}ᶜ ≤ _
  apply hr.trans
  have hpow : (R : ℝ) = (2 : ℝ) ^ K * (2 : ℝ) ^ n := by
    dsimp [R]
    push_cast
    rw [pow_add, mul_comm]
  have hbase : (q : ℝ) / (R : ℝ) =
      ((q : ℝ) / (2 : ℝ) ^ K) * (2⁻¹ : ℝ) ^ n := by
    rw [hpow, inv_pow]
    field_simp
  rw [hbase, Real.mul_rpow (by positivity) (by positivity)]
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    mul_comm (n : ℝ) β, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    Real.rpow_natCast]
  simp only [mul_assoc, le_refl]

/-- East-axis second moments after the explicit delay, with one common
prefactor cap supplied by the uniform fourth moment. -/
private theorem exists_east_shifted_geometric_dyadicIncrement_sq_of_firstDefect
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (M : ℝ)
    (hfour : ∀ j z, (∫ ω, dyadicIncrement D
      (actualOddFiniteField D E hradius) j z ω ^ 4 ∂D.π) ≤ M)
    (k : ℤ) {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β)) :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ Real.sqrt M * Real.sqrt 2 ∧ ∀ n : ℕ,
      (∫ ω, dyadicIncrement D (actualOddFiniteField D E hradius)
        (n + eastSecondDelay k) ((k, 0) : Lattice) ω ^ 2 ∂D.π) ≤
          C * smallExponentSecondRate β ^ n := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨C, hC, hCupper, hfail⟩ :=
    exists_east_log_dyadicProtection_tail_of_firstDefect D hfinite k hβ hfirst
  let r : ℝ := (2⁻¹ : ℝ) ^ β
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hCtwo : C ≤ 2 := hCupper.trans (by dsimp [r] at hr1 ⊢; linarith)
  refine ⟨Real.sqrt M * Real.sqrt C,
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hCtwo) (Real.sqrt_nonneg _)
  · intro n
    let B := AEActualBandData.dyadicBand D hfinite (n + eastSecondDelay k)
    calc
      (∫ ω, dyadicIncrement D hfinite (n + eastSecondDelay k)
          ((k, 0) : Lattice) ω ^ 2 ∂D.π) ≤
          Real.sqrt M * Real.sqrt (C * r ^ n) :=
        integral_normalizedIncrement_sq_le_of_bounds B ((k, 0) : Lattice)
          (measurableSet_shellConstantAt B _) Subset.rfl
          (by simpa [B, dyadicIncrement] using hfour (n + eastSecondDelay k) ((k, 0) : Lattice))
          (hfail n)
      _ = (Real.sqrt M * Real.sqrt C) * smallExponentSecondRate β ^ n := by
        rw [Real.sqrt_mul hC, sqrt_nat_pow hr0]
        simp only [smallExponentSecondRate, r, mul_assoc]

/-- The fair-phase assembly with an arbitrary supplied family of one-point
majorants. The definitions of the common delay and prefactor remain exposed. -/
private theorem shifted_phaseShellEnergy_of_pointwise
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (J : Lattice → ℕ) (C : Lattice → ℝ)
    (hC : ∀ z, 0 ≤ C z)
    (hbound : ∀ (z : Lattice) (n : ℕ),
      (∫ ω, dyadicIncrement D hfinite (n + J z) z ω ^ 2 ∂D.π) ≤ C z * ρ ^ n)
    (x : Lattice) :
    ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      K = max (max (J (x - phaseAnchor 0)) (J (0 - phaseAnchor 0)))
        (max (J (x - phaseAnchor 1)) (J (0 - phaseAnchor 1))) ∧
      A = (2 * (C (x - phaseAnchor 0) + C (0 - phaseAnchor 0)) +
        2 * (C (x - phaseAnchor 1) + C (0 - phaseAnchor 1))) / 2 ∧
      ∀ n : ℕ, phaseShellEnergy D hfinite (n + K) x ≤ A * ρ ^ n := by
  let K0 := max (J (x - phaseAnchor 0)) (J (0 - phaseAnchor 0))
  let K1 := max (J (x - phaseAnchor 1)) (J (0 - phaseAnchor 1))
  let A0 := 2 * (C (x - phaseAnchor 0) + C (0 - phaseAnchor 0))
  let A1 := 2 * (C (x - phaseAnchor 1) + C (0 - phaseAnchor 1))
  obtain ⟨hA0, h0⟩ := fixedPhaseShellEnergy_shifted_geometric
    D hfinite ρ hρ0 hρ1 J C hC hbound 0 x
  obtain ⟨hA1, h1⟩ := fixedPhaseShellEnergy_shifted_geometric
    D hfinite ρ hρ0 hρ1 J C hC hbound 1 x
  change 0 ≤ A0 at hA0
  change 0 ≤ A1 at hA1
  change ∀ n, fixedPhaseShellEnergy D hfinite 0 (n + K0) x ≤ A0 * ρ ^ n at h0
  change ∀ n, fixedPhaseShellEnergy D hfinite 1 (n + K1) x ≤ A1 * ρ ^ n at h1
  let K := max K0 K1
  let A := (A0 + A1) / 2
  refine ⟨K, A, div_nonneg (add_nonneg hA0 hA1) (by norm_num), rfl, rfl, ?_⟩
  intro n
  have h0' := le_of_shifted_geometric_of_le_shift
    (f := fun j => fixedPhaseShellEnergy D hfinite 0 j x)
    (J := K0) (K := K) hA0 hρ0 hρ1 (Nat.le_max_left _ _) h0 n
  have h1' := le_of_shifted_geometric_of_le_shift
    (f := fun j => fixedPhaseShellEnergy D hfinite 1 j x)
    (J := K1) (K := K) hA1 hρ0 hρ1 (Nat.le_max_right _ _) h1 n
  rw [phaseShellEnergy_eq_average]
  change (fixedPhaseShellEnergy D hfinite 0 (n + K) x +
    fixedPhaseShellEnergy D hfinite 1 (n + K) x) / 2 ≤ A * ρ ^ n
  calc
    _ ≤ (A0 * ρ ^ n + A1 * ρ ^ n) / 2 := by linarith
    _ = A * ρ ^ n := by dsimp [A]; ring

/-- On the east axis, both the delay gap at the logarithmic cutoff and the
late prefactor are bounded independently of the endpoint. -/
private theorem exists_east_shifted_phaseShellEnergy_bounded
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D)
    (M : ℝ)
    (hfour : ∀ j z, (∫ ω, dyadicIncrement D
      (actualOddFiniteField D E hradius) j z ω ^ 4 ∂D.π) ≤ M)
    (k : ℤ) (hk : 4 ≤ k.natAbs) {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β)) :
    let hfinite := actualOddFiniteField D E hradius
    let ρ := smallExponentSecondRate β
    ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ K ≤ Nat.log 2 k.natAbs + 8 ∧
      A ≤ 4 * (Real.sqrt M * Real.sqrt 2) ∧ ∀ n : ℕ,
        phaseShellEnergy D hfinite (n + K) ((k, 0) : Lattice) ≤ A * ρ ^ n := by
  let hfinite := actualOddFiniteField D E hradius
  let ρ := smallExponentSecondRate β
  have hρ0 : 0 ≤ ρ := smallExponentSecondRate_nonneg β
  have hρ1 : ρ ≤ 1 := smallExponentSecondRate_le_one hβ
  have heast (m : ℤ) : ∃ C : ℝ, 0 ≤ C ∧ C ≤ Real.sqrt M * Real.sqrt 2 ∧
      ∀ n : ℕ, (∫ ω, dyadicIncrement D hfinite (n + eastSecondDelay m)
        ((m, 0) : Lattice) ω ^ 2 ∂D.π) ≤ C * ρ ^ n := by
    exact exists_east_shifted_geometric_dyadicIncrement_sq_of_firstDefect
      D E hradius M hfour m hβ hfirst
  choose Ce hCe0 hCeCap hCeBound using heast
  have hgeneric : ∀ z : Lattice, ∃ J : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∫ ω, dyadicIncrement D hfinite (n + J) z ω ^ 2 ∂D.π) ≤ C * ρ ^ n := by
    intro z
    exact exists_shifted_geometric_dyadicIncrement_sq_of_firstDefect
      D E hradius hcross S z hβ hfirst
  choose J0 C0 hC00 hbound0 using hgeneric
  let J : Lattice → ℕ := fun z => if z.2 = 0 then eastSecondDelay z.1 else J0 z
  let C : Lattice → ℝ := fun z => if z.2 = 0 then Ce z.1 else C0 z
  have hC : ∀ z, 0 ≤ C z := by
    intro z
    dsimp [C]
    split_ifs with hz
    · exact hCe0 z.1
    · exact hC00 z
  have hbound : ∀ (z : Lattice) (n : ℕ),
      (∫ ω, dyadicIncrement D hfinite (n + J z) z ω ^ 2 ∂D.π) ≤ C z * ρ ^ n := by
    intro z n
    by_cases hz : z.2 = 0
    · have heq : ((z.1, 0) : Lattice) = z := by ext <;> simp [hz]
      rw [← heq]
      simpa [J, C] using hCeBound z.1 n
    · simpa [J, C, hz] using hbound0 z n
  obtain ⟨K, A, hA, hKdef, hAdef, hpoint⟩ := shifted_phaseShellEnergy_of_pointwise
    D hfinite ρ hρ0 hρ1 J C hC hbound ((k, 0) : Lattice)
  have hd0 : J (((k, 0) : Lattice) - phaseAnchor 0) = eastSecondDelay k := by
    simp [J, phaseAnchor_zero]
  have hd0' : J ((0 : Lattice) - phaseAnchor 0) = eastSecondDelay 0 := by
    simp [J, phaseAnchor_zero]
  have hd1 : J (((k, 0) : Lattice) - phaseAnchor 1) = eastSecondDelay (k - 1) := by
    simp [J, phaseAnchor_one, phaseOneAnchor]
  have hd1' : J ((0 : Lattice) - phaseAnchor 1) = eastSecondDelay (-1) := by
    simp [J, phaseAnchor_one, phaseOneAnchor]
  have hnat (m : ℤ) (hm : m.natAbs ≤ 2 * k.natAbs) :
      eastSecondDelay m ≤ Nat.log 2 k.natAbs + 8 :=
    eastSecondDelay_le_log_add_eight_of_natAbs_le_two_mul hk hm
  have hk0 : eastSecondDelay k ≤ Nat.log 2 k.natAbs + 8 := hnat k (by omega)
  have hzero : eastSecondDelay 0 ≤ Nat.log 2 k.natAbs + 8 := hnat 0 (by simp)
  have hkm : (k - 1).natAbs ≤ 2 * k.natAbs := by
    have ht := Int.natAbs_sub_le k 1
    norm_num at ht ⊢
    omega
  have hk1 : eastSecondDelay (k - 1) ≤ Nat.log 2 k.natAbs + 8 := hnat _ hkm
  have hone : eastSecondDelay (-1) ≤ Nat.log 2 k.natAbs + 8 := hnat (-1) (by
    norm_num
    omega)
  have hK : K ≤ Nat.log 2 k.natAbs + 8 := by
    rw [hKdef, hd0, hd0', hd1, hd1']
    exact max_le (max_le hk0 hzero) (max_le hk1 hone)
  have hcap0 : C (((k, 0) : Lattice) - phaseAnchor 0) ≤ Real.sqrt M * Real.sqrt 2 := by
    simpa [C, phaseAnchor_zero] using hCeCap k
  have hcap0' : C ((0 : Lattice) - phaseAnchor 0) ≤ Real.sqrt M * Real.sqrt 2 := by
    simpa [C, phaseAnchor_zero] using hCeCap 0
  have hcap1 : C (((k, 0) : Lattice) - phaseAnchor 1) ≤ Real.sqrt M * Real.sqrt 2 := by
    simpa [C, phaseAnchor_one, phaseOneAnchor] using hCeCap (k - 1)
  have hcap1' : C ((0 : Lattice) - phaseAnchor 1) ≤ Real.sqrt M * Real.sqrt 2 := by
    simpa [C, phaseAnchor_one, phaseOneAnchor] using hCeCap (-1)
  have hAcap : A ≤ 4 * (Real.sqrt M * Real.sqrt 2) := by
    rw [hAdef]
    linarith
  exact ⟨K, A, hA, hK, hAcap, hpoint⟩

private lemma phaseTailEnergy_le_of_global_geometric
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {ρ B : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (level : ℕ) (x : Lattice)
    (hpoint : ∀ j : ℕ, phaseShellEnergy D hfinite j x ≤ B * ρ ^ j) :
    phaseTailEnergy D hfinite level x ≤ B * ρ ^ (level + 1) / (1 - ρ) := by
  let T := B * ρ ^ (level + 1)
  have hs : Summable (fun j : ℕ => T * ρ ^ j) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left T
  have hterm (j : ℕ) : phaseShellEnergy D hfinite (level + 1 + j) x ≤ T * ρ ^ j := by
    calc
      phaseShellEnergy D hfinite (level + 1 + j) x ≤ B * ρ ^ (level + 1 + j) :=
        hpoint _
      _ = T * ρ ^ j := by dsimp [T]; rw [pow_add]; ring
  have hf : Summable (fun j : ℕ => phaseShellEnergy D hfinite
      (level + 1 + j) x) :=
    Summable.of_nonneg_of_le (fun _ => phaseShellEnergy_nonneg D hfinite _ x) hterm hs
  have hsum := hf.tsum_le_tsum hterm hs
  have hgeom : (∑' j : ℕ, T * ρ ^ j) = T / (1 - ρ) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
  change (∑' j : ℕ, phaseShellEnergy D hfinite (level + 1 + j) x) ≤ _ at hsum
  rw [hgeom] at hsum
  exact hsum

/-- **Uniform small-exponent tail at the scale-relative cutoff.** One constant
works for every east-axis endpoint of radius at least four. The cutoff is the
literal `Nat.log 2 |k|`, not an endpoint-dependent existential index. Only the
actual positive first-defect exponent is required. -/
theorem exists_uniform_phaseTailEnergy_east_log
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D) {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β)) :
    let hfinite := actualOddFiniteField D E hradius
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, 4 ≤ k.natAbs →
      phaseTailEnergy D hfinite (Nat.log 2 k.natAbs) ((k, 0) : Lattice) ≤ C := by
  let hfinite := actualOddFiniteField D E hradius
  let ρ := smallExponentSecondRate β
  obtain ⟨M4, _hM4, hfour0⟩ := exists_uniform_dyadicIncrement_evenMoment_of_physical_count
    D E hradius hcross S 1
  obtain ⟨M2, hM2, hsecond0⟩ := exists_uniform_dyadicIncrement_evenMoment_of_physical_count
    D E hradius hcross S 0
  have hfour : ∀ j z, (∫ ω, dyadicIncrement D hfinite j z ω ^ 4 ∂D.π) ≤ M4 := by
    intro j z
    simpa [hfinite] using hfour0 j z
  have hsecond : ∀ j z, (∫ ω, dyadicIncrement D hfinite j z ω ^ 2 ∂D.π) ≤ M2 := by
    intro j z
    simpa [hfinite] using hsecond0 j z
  let U : ℝ := 4 * M2
  let V : ℝ := 4 * (Real.sqrt M4 * Real.sqrt 2)
  let C : ℝ := (U + V) / (ρ ^ 7 * (1 - ρ))
  have hρpos : 0 < ρ := smallExponentSecondRate_pos β
  have hρ0 : 0 ≤ ρ := hρpos.le
  have hρ1 : ρ < 1 := smallExponentSecondRate_lt_one hβ
  have hρle : ρ ≤ 1 := hρ1.le
  have hU : 0 ≤ U := mul_nonneg (by norm_num) hM2.le
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (add_nonneg hU hV) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro k hk
  obtain ⟨K, A, hA, hK, hAcap, hlate⟩ := exists_east_shifted_phaseShellEnergy_bounded
    D E hradius hcross S M4 hfour k hk hβ hfirst
  have hcap (j : ℕ) : phaseShellEnergy D hfinite j ((k, 0) : Lattice) ≤ U := by
    dsimp [U]
    exact phaseShellEnergy_le_of_uniform_secondMoment D hfinite M2 hsecond j _
  let B : ℝ := (U + A) / ρ ^ K
  obtain ⟨_hB, hglobal⟩ := geometric_of_cap_and_shift
    (f := fun j => phaseShellEnergy D hfinite j ((k, 0) : Lattice))
    (ρ := ρ) (U := U) (A := A) (K := K) hU hA hρpos hρle hcap hlate
  let ℓ := Nat.log 2 k.natAbs
  have htail := phaseTailEnergy_le_of_global_geometric D hfinite hρ0 hρ1 ℓ
    ((k, 0) : Lattice) (by
      intro j
      exact hglobal j)
  change phaseTailEnergy D hfinite ℓ ((k, 0) : Lattice) ≤
    B * ρ ^ (ℓ + 1) / (1 - ρ) at htail
  have hKpow : ρ ^ (ℓ + 8) ≤ ρ ^ K :=
    pow_le_pow_of_le_one hρ0 hρle (by dsimp [ℓ] at hK ⊢; exact hK)
  have hloss : (U + A) * ρ ^ (ℓ + 1) / ρ ^ K ≤ (U + V) / ρ ^ 7 := by
    calc
      (U + A) * ρ ^ (ℓ + 1) / ρ ^ K ≤ (U + V) * ρ ^ (ℓ + 1) / ρ ^ K := by
        gcongr
      _ ≤ (U + V) * ρ ^ (ℓ + 1) / ρ ^ (ℓ + 8) := by
        gcongr
      _ = (U + V) / ρ ^ 7 := by
        conv_lhs =>
          rhs
          rw [show ℓ + 8 = (ℓ + 1) + 7 by omega, pow_add]
        field_simp [pow_ne_zero _ hρpos.ne']
  change phaseTailEnergy D hfinite (Nat.log 2 k.natAbs) ((k, 0) : Lattice) ≤ C
  apply htail.trans
  calc
    B * ρ ^ (ℓ + 1) / (1 - ρ) =
        ((U + A) * ρ ^ (ℓ + 1) / ρ ^ K) / (1 - ρ) := by
      dsimp [B]
      ring
    _ ≤ ((U + V) / ρ ^ 7) / (1 - ρ) := by gcongr
    _ = C := by dsimp [C]; rw [div_div]

private lemma two_pow_log_le_eastDist {k : ℤ} (hk : k ≠ 0) :
    (2 : ℝ) ^ Nat.log 2 k.natAbs ≤ lInfinityDist ((k, 0) : Lattice) 0 := by
  have hn : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
  have h := Nat.pow_log_le_self 2 hn
  have hc : ((2 ^ Nat.log 2 k.natAbs : ℕ) : ℝ) ≤ (k.natAbs : ℝ) := by
    exact_mod_cast h
  simpa [lInfinityDist, Int.cast_abs] using hc

/-- Uniform original-height comparison at integer east-axis radii. The cutoff
is the same logarithmic index as in `exists_uniform_phaseTailEnergy_east_log`.
The additive constant is uniform in the integer radius. Legacy Parseval/E3 is
an explicit additional input; no large arm exponent is assumed. -/
theorem exists_uniform_nonperiodic_qhcomp_east_nat
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D) (SL : E3PhysicalComponentSignInput D)
    {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β)) :
    let hfinite := actualOddFiniteField D E hradius
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n →
      ∀ _p : ComponentFacePath 0 ((n : ℤ), 0),
      ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
        (∀ z : Lattice, (∫ x, character z x ∂ν) =
          ⟪cumulativeObservable D hfinite (Nat.log 2 n),
            translateLp D 2 z (cumulativeObservable D hfinite (Nat.log 2 n))⟫_ℂ) ∧
        ν {0} = 0 ∧
        |(∫ x, transverseSymbol x ∂ν) - manuscriptHeightEnergy D.π (n : ℝ)| ≤ C := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨T, hT0, htail⟩ := exists_uniform_phaseTailEnergy_east_log
    D E hradius hcross S hβ hfirst
  obtain ⟨K, _hKpos, hKbound⟩ := coherent_exists_uniform_originalEvenMoment_allLevels_bound_ae
    D E hradius hcross S 1
  have hK : ∀ n, ‖dyadicObservable D hfinite n‖ ^ 2 ≤ K := by
    intro n
    apply dyadic_norm_sq_le_of_originalSecondMoment_bound
    intro x
    simpa only [mul_one] using (hKbound n x).2
  have hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π) := by
    intro z
    exact summable_integral_dyadicIncrement_sq_of_small_arm_exponent
      D E hradius hcross S z hβ hfirst
  let C : ℝ := 1 + 2 * T
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n hn p
  have hp : ComponentFacePath 0 ((⌊(n : ℝ)⌋, 0) : Lattice) := by
    norm_num
    exact p
  have hsep : (2 : ℝ) ^ Nat.log 2 n ≤
      lInfinityDist ((⌊(n : ℝ)⌋, 0) : Lattice) 0 := by
    have hk : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h := two_pow_log_le_eastDist hk
    norm_num at h ⊢
    exact h
  obtain ⟨ν, hνfin, hchar, hzero, hmain⟩ := exists_cumulative_nonperiodic_qhcomp
    D hfinite S SL (Nat.log 2 n) K hK hsecond (n : ℝ) hp hsep
  refine ⟨ν, hνfin, hchar, hzero, hmain.trans ?_⟩
  have hk4 : 4 ≤ (n : ℤ).natAbs := by norm_num; omega
  have ht := htail n hk4
  norm_num at ht ⊢
  dsimp [C]
  linarith

/-- The normalized first-defect package supplies the uniform scale-relative
phase tail without constructing a source ensemble. -/
theorem inputs_exists_uniform_phaseTailEnergy_east_log
    {D : StationaryModel} (A : O1FirstDefect.Inputs D)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D A.toAuxiliaryTails)
    (S : CoherentE3Input D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, 4 ≤ k.natAbs →
      phaseTailEnergy D (actualOddFiniteField D A.toAuxiliaryTails A.radiusInterface)
        (Nat.log 2 k.natAbs) ((k, 0) : Lattice) ≤ C := by
  exact exists_uniform_phaseTailEnergy_east_log
    D A.toAuxiliaryTails A.radiusInterface hcross S A.beta_pos
      (fun a r R hr hrR => A.firstDefect a R r hr hrR)

/-- A genuine supplied `SourceInput` reaches the same result through its
actual `toFirstDefectInputs`; this theorem constructs no such inhabitant. -/
theorem source_exists_uniform_phaseTailEnergy_east_log
    {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
    {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (S0 : UnpinnedDKKLM.SourceInput D μ arrows height)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D
      S0.toFirstDefectInputs.toAuxiliaryTails)
    (S : CoherentE3Input D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, 4 ≤ k.natAbs →
      phaseTailEnergy D (actualOddFiniteField D
        S0.toFirstDefectInputs.toAuxiliaryTails S0.toFirstDefectInputs.radiusInterface)
        (Nat.log 2 k.natAbs) ((k, 0) : Lattice) ≤ C := by
  exact inputs_exists_uniform_phaseTailEnergy_east_log S0.toFirstDefectInputs hcross S

/-- The corresponding original-height comparison for an existing normalized
first-defect package. -/
theorem inputs_exists_uniform_nonperiodic_qhcomp_east_nat
    {D : StationaryModel} (A : O1FirstDefect.Inputs D)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D A.toAuxiliaryTails)
    (S : CoherentE3Input D) (SL : E3PhysicalComponentSignInput D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n →
      ∀ _p : ComponentFacePath 0 ((n : ℤ), 0),
      ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
        (∀ z : Lattice, (∫ x, character z x ∂ν) =
          ⟪cumulativeObservable D (actualOddFiniteField D A.toAuxiliaryTails A.radiusInterface)
            (Nat.log 2 n), translateLp D 2 z (cumulativeObservable D
              (actualOddFiniteField D A.toAuxiliaryTails A.radiusInterface)
                (Nat.log 2 n))⟫_ℂ) ∧
        ν {0} = 0 ∧
        |(∫ x, transverseSymbol x ∂ν) - manuscriptHeightEnergy D.π (n : ℝ)| ≤ C := by
  exact exists_uniform_nonperiodic_qhcomp_east_nat
    D A.toAuxiliaryTails A.radiusInterface hcross S SL A.beta_pos
      (fun a r R hr hrR => A.firstDefect a R r hr hrR)

end
end SquareIce.Analysis.CumulativeSelectedCutoffPhaseTail
