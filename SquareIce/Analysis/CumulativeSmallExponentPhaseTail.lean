import SquareIce.Components.O1FirstDefect
import SquareIce.Analysis.CumulativePhaseCorrectedMass
import Mathlib.Data.Nat.Log

set_option autoImplicit false
set_option warningAsError true

/-!
# Shifted small-exponent phase tails

The normalized first-defect estimate gives a geometric second-moment bound
for every positive arm exponent, after a shift determined by a finite rooted
carrier. Combining the four anchored estimates gives a geometric augmented
phase-tail bound after a common shift. Both the shift and its prefactor may
depend on the observation point.

This is stronger than the named conclusion `Summable`, but it is not an
endpoint-uniform replacement for `crossingArmPhaseTailBound`.
It does not prove uniform `qheight`, O1, `qip`, or a native `SourceInput`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set
open SquareIce Environment

namespace SquareIce.Analysis.CumulativeSmallExponentPhaseTail

open InfiniteVolume Components ComponentBandBridge ComponentNormalized
open InfiniteVolume.PhaseAugmented
open SquareIce.TorusLimit
open ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2CoherentBandMoments
open ComponentBandBridge.ComponentNormalized.ProtectiveTail
open ComponentBandBridge.O1O3ProtectiveBatch
open SquareIce.Analysis.CumulativePhaseCorrectedMass

noncomputable section

/-- The second-moment rate obtained by taking a square root of the
first-defect failure mass. -/
noncomputable def smallExponentSecondRate (β : ℝ) : ℝ :=
  Real.sqrt ((2⁻¹ : ℝ) ^ β)

lemma smallExponentSecondRate_nonneg (β : ℝ) :
    0 ≤ smallExponentSecondRate β :=
  Real.sqrt_nonneg _

lemma smallExponentSecondRate_pos (β : ℝ) :
    0 < smallExponentSecondRate β := by
  unfold smallExponentSecondRate
  exact Real.sqrt_pos.2 (Real.rpow_pos_of_pos (by norm_num) β)

lemma smallExponentSecondRate_lt_one {β : ℝ} (hβ : 0 < β) :
    smallExponentSecondRate β < 1 := by
  have hr0 : 0 ≤ (2⁻¹ : ℝ) ^ β := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2⁻¹ : ℝ) ^ β < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  simpa only [smallExponentSecondRate, Real.sqrt_one] using
    Real.sqrt_lt_sqrt hr0 hr1

lemma smallExponentSecondRate_le_one {β : ℝ} (hβ : 0 < β) :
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
theorem exists_log_dyadicProtection_tail_of_firstDefect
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
theorem exists_shifted_geometric_dyadicIncrement_sq_of_firstDefect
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
theorem exists_shifted_geometric_phaseShellEnergy_of_firstDefect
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

/-- Explicit small-exponent phase-tail rate after an endpoint-dependent shift.
This is uniform over the displayed remaining levels, not over all endpoints. -/
theorem exists_shifted_geometric_phaseTailEnergy_of_firstDefect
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
    ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ level : ℕ,
      phaseTailEnergy D hfinite (K + level) x ≤
        A * ρ ^ (level + 1) / (1 - ρ) := by
  let hfinite := actualOddFiniteField D E hradius
  let ρ := smallExponentSecondRate β
  obtain ⟨K, A, hA, hpoint⟩ := exists_shifted_geometric_phaseShellEnergy_of_firstDefect
    D E hradius hcross S x hβ hfirst
  change ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ level : ℕ,
    phaseTailEnergy D hfinite (K + level) x ≤ A * ρ ^ (level + 1) / (1 - ρ)
  refine ⟨K, A, hA, ?_⟩
  have hρ0 : 0 ≤ ρ := smallExponentSecondRate_nonneg β
  have hρ1 : ρ < 1 := smallExponentSecondRate_lt_one hβ
  intro level
  let B := A * ρ ^ (level + 1)
  have hs : Summable (fun j : ℕ => B * ρ ^ j) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left B
  have hterm (j : ℕ) : phaseShellEnergy D hfinite (K + level + 1 + j) x ≤
      B * ρ ^ j := by
    calc
      phaseShellEnergy D hfinite (K + level + 1 + j) x =
          phaseShellEnergy D hfinite ((level + 1 + j) + K) x :=
        congrArg (fun n : ℕ => phaseShellEnergy D hfinite n x) (by omega)
      _ ≤ A * ρ ^ (level + 1 + j) := hpoint (level + 1 + j)
      _ = B * ρ ^ j := by dsimp [B]; rw [pow_add]; ring
  have hf : Summable (fun j : ℕ => phaseShellEnergy D hfinite
      (K + level + 1 + j) x) :=
    Summable.of_nonneg_of_le (fun _ => phaseShellEnergy_nonneg D hfinite _ x) hterm hs
  have hsum := hf.tsum_le_tsum hterm hs
  have hgeom : (∑' j : ℕ, B * ρ ^ j) = B / (1 - ρ) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
  change (∑' j : ℕ, phaseShellEnergy D hfinite (K + level + 1 + j) x) ≤ _
    at hsum
  rw [hgeom] at hsum
  exact hsum

/-- Unshifted fixed-endpoint form. The constant is endpoint-dependent because
it includes the carrier shift; no uniform constant over `x` is asserted. -/
theorem exists_geometric_phaseTailEnergy_of_firstDefect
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ level : ℕ,
      phaseTailEnergy D hfinite level x ≤ C * ρ ^ (level + 1) / (1 - ρ) := by
  let hfinite := actualOddFiniteField D E hradius
  let ρ := smallExponentSecondRate β
  obtain ⟨K, A, hA, hshift⟩ := exists_shifted_geometric_phaseShellEnergy_of_firstDefect
    D E hradius hcross S x hβ hfirst
  obtain ⟨M, hM, hsecond⟩ := exists_uniform_dyadicIncrement_evenMoment_of_physical_count
    D E hradius hcross S 0
  have hsecond' : ∀ (j : ℕ) (z : Lattice),
      (∫ ω, dyadicIncrement D hfinite j z ω ^ 2 ∂D.π) ≤ M := by
    intro j z
    simpa using hsecond j z
  have hcap (j : ℕ) : phaseShellEnergy D hfinite j x ≤ 4 * M :=
    phaseShellEnergy_le_of_uniform_secondMoment D hfinite M hsecond' j x
  have hρ0 : 0 < ρ := smallExponentSecondRate_pos β
  have hρ0' : 0 ≤ ρ := hρ0.le
  have hρ1 : ρ ≤ 1 := smallExponentSecondRate_le_one hβ
  obtain ⟨hB, hpoint⟩ := geometric_of_cap_and_shift
    (f := fun j => phaseShellEnergy D hfinite j x)
    (ρ := ρ) (U := 4 * M) (A := A) (K := K)
    (mul_nonneg (by norm_num) hM.le) hA hρ0 hρ1 hcap (by exact hshift)
  let B := (4 * M + A) / ρ ^ K
  change 0 ≤ B at hB
  change ∀ j : ℕ, phaseShellEnergy D hfinite j x ≤ B * ρ ^ j at hpoint
  change ∃ C : ℝ, 0 ≤ C ∧ ∀ level : ℕ,
    phaseTailEnergy D hfinite level x ≤ C * ρ ^ (level + 1) / (1 - ρ)
  refine ⟨B, hB, ?_⟩
  have hρ1' : ρ < 1 := smallExponentSecondRate_lt_one hβ
  intro level
  let T := B * ρ ^ (level + 1)
  have hs : Summable (fun j : ℕ => T * ρ ^ j) :=
    (summable_geometric_of_lt_one hρ0' hρ1').mul_left T
  have hterm (j : ℕ) : phaseShellEnergy D hfinite (level + 1 + j) x ≤
      T * ρ ^ j := by
    calc
      phaseShellEnergy D hfinite (level + 1 + j) x ≤ B * ρ ^ (level + 1 + j) :=
        hpoint (level + 1 + j)
      _ = T * ρ ^ j := by dsimp [T]; rw [pow_add]; ring
  have hf : Summable (fun j : ℕ => phaseShellEnergy D hfinite
      (level + 1 + j) x) :=
    Summable.of_nonneg_of_le (fun _ => phaseShellEnergy_nonneg D hfinite _ x) hterm hs
  have hsum := hf.tsum_le_tsum hterm hs
  have hgeom : (∑' j : ℕ, T * ρ ^ j) = T / (1 - ρ) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0' hρ1', div_eq_mul_inv]
  change (∑' j : ℕ, phaseShellEnergy D hfinite (level + 1 + j) x) ≤ _ at hsum
  rw [hgeom] at hsum
  exact hsum

/-- The normalized first-defect package supplies the same fixed-endpoint rate
without any large-exponent premise. It still constructs no `SourceInput`. -/
theorem inputs_exists_geometric_phaseTailEnergy
    {D : StationaryModel} (A : O1FirstDefect.Inputs D)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D A.toAuxiliaryTails)
    (S : CoherentE3Input D) (x : Lattice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ level : ℕ,
      phaseTailEnergy D (actualOddFiniteField D A.toAuxiliaryTails A.radiusInterface)
        level x ≤
        C * smallExponentSecondRate A.beta ^ (level + 1) /
          (1 - smallExponentSecondRate A.beta) :=
  exists_geometric_phaseTailEnergy_of_firstDefect
    D A.toAuxiliaryTails A.radiusInterface hcross S x A.beta_pos
      (fun a r R hr hrR => A.firstDefect a R r hr hrR)

end
end SquareIce.Analysis.CumulativeSmallExponentPhaseTail
