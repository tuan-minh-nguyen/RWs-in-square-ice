import SquareIce.Components.O1UnpinnedFirstDefectClient
import SquareIce.Analysis.CumulativeSmallExponentPhaseTail
import Mathlib.Data.Nat.Log

set_option autoImplicit false
set_option warningAsError true

/-!
# All-endpoint scale-relative small-exponent phase tails

An explicit square rooted carrier gives the same logarithmic delay at every
lattice endpoint, not only on the east axis.  The resulting single constant
controls `phaseTailEnergy` at the literal integer
`ℓ∞`-radius logarithm.  This is not an all-level bound, a real-radius
original-height comparison, full `qheight`, O1, QIP, or a source-law
construction.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set
open SquareIce Environment

namespace SquareIce.Analysis.CumulativeAllEndpointPhaseTail

open InfiniteVolume Components ComponentBandBridge ComponentNormalized
open InfiniteVolume.PhaseAugmented
open SquareIce.TorusLimit
open ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2CoherentBandMoments
open ComponentBandBridge.ComponentNormalized.ProtectiveTail
open ComponentBandBridge.O1O3ProtectiveBatch
open SquareIce.Analysis.CumulativePhaseCorrectedMass
open SquareIce.Analysis.CumulativeSmallExponentPhaseTail

noncomputable section

/-- The natural `ℓ∞` radius used by the endpoint cutoff. -/
private def endpointRadius (x : Lattice) : ℕ := max x.1.natAbs x.2.natAbs

/-- Minimum radius four is part of the actual first-defect hypothesis. -/
private def endpointCarrierRadius (x : Lattice) : ℕ := max 4 (endpointRadius x)

private lemma endpointCarrierRadius_ge_four (x : Lattice) :
    4 ≤ endpointCarrierRadius x := le_max_left _ _

private lemma endpointRadius_le_carrier (x : Lattice) :
    endpointRadius x ≤ endpointCarrierRadius x := le_max_right _ _

/-- Nearest-neighbour paths in a fixed centred square. -/
private lemma rtc_with_mem_of_nat_chain (P : Lattice → Prop) (f : ℕ → Lattice)
    (N : ℕ) (hadj : ∀ n < N, Adjacent (f n) (f (n + 1)))
    (hmem : ∀ n ≤ N, P (f n)) :
    Relation.ReflTransGen (fun u v => Adjacent u v ∧ P u ∧ P v) (f 0) (f N) := by
  induction N with
  | zero => exact Relation.ReflTransGen.refl
  | succ N ih =>
    have hprev : Relation.ReflTransGen (fun u v => Adjacent u v ∧ P u ∧ P v)
        (f 0) (f N) := by
      apply ih (fun n hn => hadj n (by omega)) (fun n hn => hmem n (by omega))
    exact hprev.tail ⟨hadj N (by omega), hmem N (by omega), hmem (N + 1) (by omega)⟩

private lemma box_path_x (a : Lattice) {q : ℕ} {x y t : ℤ}
    (hstart : (x, t) ∈ centeredFaceBox a q) (hend : (y, t) ∈ centeredFaceBox a q) :
    Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ centeredFaceBox a q ∧
        v ∈ centeredFaceBox a q) (x, t) (y, t) := by
  by_cases hxy : x ≤ y
  · let N := (y - x).natAbs
    have hN : y = x + (N : ℤ) := by dsimp [N]; omega
    rw [hN] at hend ⊢
    have hp := rtc_with_mem_of_nat_chain (fun z => z ∈ centeredFaceBox a q)
      (fun n => (x + (n : ℤ), t)) N
      (fun n _hn => by
        rw [adjacent_iff_coords]
        left
        constructor
        · push_cast
          ring
        · rfl)
      (fun n hn => by
        rw [mem_centeredFaceBox] at hstart hend ⊢
        simp only at hstart hend ⊢
        have hn' : (n : ℤ) ≤ (N : ℤ) := by exact_mod_cast hn
        constructor <;> omega)
    simpa only [Nat.cast_zero, add_zero] using hp
  · have hyx : y ≤ x := by omega
    let N := (x - y).natAbs
    have hN : x = y + (N : ℤ) := by dsimp [N]; omega
    have hEnd : y = x - (N : ℤ) := by omega
    rw [hEnd]
    have hp := rtc_with_mem_of_nat_chain (fun z => z ∈ centeredFaceBox a q)
      (fun n => (x - (n : ℤ), t)) N
      (fun n _hn => by
        rw [adjacent_iff_coords]
        right
        left
        constructor
        · push_cast
          ring
        · rfl)
      (fun n hn => by
        rw [mem_centeredFaceBox] at hstart hend ⊢
        simp only at hstart hend ⊢
        have hn' : (n : ℤ) ≤ (N : ℤ) := by exact_mod_cast hn
        constructor <;> omega)
    simpa only [Nat.cast_zero, sub_zero] using hp

private lemma box_path_y (a : Lattice) {q : ℕ} {x y t : ℤ}
    (hstart : (t, x) ∈ centeredFaceBox a q) (hend : (t, y) ∈ centeredFaceBox a q) :
    Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ centeredFaceBox a q ∧
        v ∈ centeredFaceBox a q) (t, x) (t, y) := by
  by_cases hxy : x ≤ y
  · let N := (y - x).natAbs
    have hN : y = x + (N : ℤ) := by dsimp [N]; omega
    rw [hN] at hend ⊢
    have hp := rtc_with_mem_of_nat_chain (fun z => z ∈ centeredFaceBox a q)
      (fun n => (t, x + (n : ℤ))) N
      (fun n _hn => by
        rw [adjacent_iff_coords]
        right
        right
        left
        constructor
        · rfl
        · push_cast
          ring)
      (fun n hn => by
        rw [mem_centeredFaceBox] at hstart hend ⊢
        simp only at hstart hend ⊢
        have hn' : (n : ℤ) ≤ (N : ℤ) := by exact_mod_cast hn
        constructor <;> omega)
    simpa only [Nat.cast_zero, add_zero] using hp
  · have hyx : y ≤ x := by omega
    let N := (x - y).natAbs
    have hN : x = y + (N : ℤ) := by dsimp [N]; omega
    have hEnd : y = x - (N : ℤ) := by omega
    rw [hEnd]
    have hp := rtc_with_mem_of_nat_chain (fun z => z ∈ centeredFaceBox a q)
      (fun n => (t, x - (n : ℤ))) N
      (fun n _hn => by
        rw [adjacent_iff_coords]
        right
        right
        right
        constructor
        · rfl
        · push_cast
          ring)
      (fun n hn => by
        rw [mem_centeredFaceBox] at hstart hend ⊢
        simp only at hstart hend ⊢
        have hn' : (n : ℤ) ≤ (N : ℤ) := by exact_mod_cast hn
        constructor <;> omega)
    simpa only [Nat.cast_zero, sub_zero] using hp

private lemma box_path (a : Lattice) {q : ℕ} {x z : Lattice}
    (hx : x ∈ centeredFaceBox a q) (hz : z ∈ centeredFaceBox a q) :
    Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ centeredFaceBox a q ∧
        v ∈ centeredFaceBox a q) x z := by
  have hmid : (z.1, x.2) ∈ centeredFaceBox a q := by
    rw [mem_centeredFaceBox] at hx hz ⊢
    exact ⟨hz.1, hx.2⟩
  have hx' : (x.1, x.2) ∈ centeredFaceBox a q := hx
  have hz' : (z.1, z.2) ∈ centeredFaceBox a q := hz
  exact (box_path_x a hx' hmid).trans (box_path_y a hmid hz')

private lemma endpoint_mem_carrierBox (x : Lattice) :
    x ∈ centeredFaceBox 0 (endpointCarrierRadius x) := by
  have h1 : x.1.natAbs ≤ endpointCarrierRadius x :=
    (le_max_left x.1.natAbs x.2.natAbs).trans (endpointRadius_le_carrier x)
  have h2 : x.2.natAbs ≤ endpointCarrierRadius x :=
    (le_max_right x.1.natAbs x.2.natAbs).trans (endpointRadius_le_carrier x)
  have h1' : |x.1| ≤ (endpointCarrierRadius x : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  have h2' : |x.2| ≤ (endpointCarrierRadius x : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h2
  rw [mem_centeredFaceBox]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
  rw [abs_le] at h1' h2'
  omega

private lemma zero_mem_carrierBox (x : Lattice) :
    (0 : Lattice) ∈ centeredFaceBox 0 (endpointCarrierRadius x) := by
  rw [mem_centeredFaceBox]
  simp

private lemma rooted_endpointCarrierBox {x w : Lattice}
    (hw : w ∈ centeredFaceBox 0 (endpointCarrierRadius x)) :
    Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧
        u ∈ centeredFaceBox 0 (endpointCarrierRadius x) ∧
        v ∈ centeredFaceBox 0 (endpointCarrierRadius x)) 0 w :=
  box_path 0 (zero_mem_carrierBox x) hw

/-- The explicit delay at an arbitrary lattice endpoint. -/
private def endpointSecondDelay (x : Lattice) : ℕ :=
  Nat.clog 2 (2 * endpointCarrierRadius x) + 4

private lemma endpointCarrierRadius_le_two_mul {x : Lattice}
    (hx : 4 ≤ endpointRadius x) : endpointCarrierRadius x ≤ 2 * endpointRadius x := by
  unfold endpointCarrierRadius
  rw [max_eq_right hx]
  omega

private lemma endpointDelay_le_log_add_seven {x : Lattice}
    (hx : 4 ≤ endpointRadius x) :
    endpointSecondDelay x ≤ Nat.log 2 (endpointRadius x) + 7 := by
  have hq : 2 * endpointCarrierRadius x ≤ 4 * endpointRadius x := by
    have := endpointCarrierRadius_le_two_mul hx
    omega
  have hn : endpointRadius x < 2 ^ (Nat.log 2 (endpointRadius x) + 1) := by
    simpa only [Nat.succ_eq_add_one] using
      Nat.lt_pow_succ_log_self Nat.one_lt_two (endpointRadius x)
  have hpow : 2 * endpointCarrierRadius x ≤
      2 ^ (Nat.log 2 (endpointRadius x) + 3) := by
    have hmul : 4 * endpointRadius x <
        4 * 2 ^ (Nat.log 2 (endpointRadius x) + 1) :=
      Nat.mul_lt_mul_of_pos_left hn (by decide)
    have heq : 4 * 2 ^ (Nat.log 2 (endpointRadius x) + 1) =
        2 ^ (Nat.log 2 (endpointRadius x) + 3) := by
      calc
        4 * 2 ^ (Nat.log 2 (endpointRadius x) + 1) =
            2 ^ (Nat.log 2 (endpointRadius x) + 1) * 2 ^ 2 := by ring
        _ = 2 ^ ((Nat.log 2 (endpointRadius x) + 1) + 2) := (pow_add _ _ _).symm
        _ = 2 ^ (Nat.log 2 (endpointRadius x) + 3) := by congr 1
    omega
  have hclog : Nat.clog 2 (2 * endpointCarrierRadius x) ≤
      Nat.log 2 (endpointRadius x) + 3 := Nat.clog_le_of_le_pow hpow
  dsimp only [endpointSecondDelay]
  omega

private lemma endpointSecondDelay_le_log_add_eight_of_radius_le_two_mul
    {x : Lattice} {n : ℕ} (hn : 4 ≤ n) (hx : endpointRadius x ≤ 2 * n) :
    endpointSecondDelay x ≤ Nat.log 2 n + 8 := by
  by_cases hx4 : 4 ≤ endpointRadius x
  · have h := endpointDelay_le_log_add_seven hx4
    have hlog : Nat.log 2 (endpointRadius x) ≤ Nat.log 2 n + 1 := by
      calc
        Nat.log 2 (endpointRadius x) ≤ Nat.log 2 (2 * n) := Nat.log_mono_right hx
        _ = Nat.log 2 (n * 2) := by rw [Nat.mul_comm]
        _ = Nat.log 2 n + 1 := Nat.log_mul_base Nat.one_lt_two (by omega)
    omega
  · have hx4' : endpointRadius x ≤ 4 := by omega
    have hq : endpointCarrierRadius x = 4 := max_eq_left hx4'
    have hc : Nat.clog 2 (2 * endpointCarrierRadius x) ≤ 3 :=
      Nat.clog_le_of_le_pow (by norm_num [hq])
    dsimp only [endpointSecondDelay]
    omega

private lemma sqrt_nat_pow {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    Real.sqrt (r ^ n) = (Real.sqrt r) ^ n := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]
  congr 1
  ring

/-- Logarithmically delayed protection on the explicit square carrier. -/
private theorem exists_endpoint_log_dyadicProtection_tail_of_firstDefect
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (x : Lattice) {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β)) :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ 2 * ((2⁻¹ : ℝ) ^ β) ∧ ∀ n : ℕ,
      D.π.real {ω | ShellConstantAt
        (AEActualBandData.dyadicBand D hfinite (n + endpointSecondDelay x)) x ω}ᶜ ≤
          C * ((2⁻¹ : ℝ) ^ β) ^ n := by
  let q := endpointCarrierRadius x
  let T : Set Lattice := centeredFaceBox 0 q
  have hq : 4 ≤ q := endpointCarrierRadius_ge_four x
  have hx : x ∈ T := endpoint_mem_carrierBox x
  have hinner : ∀ w ∈ T, w ∈ centeredFaceBox 0 q := by
    intro w hw
    exact hw
  have hroot : ∀ w ∈ T, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ T ∧ v ∈ T) 0 w := by
    intro w hw
    exact rooted_endpointCarrierBox hw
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

/-- One-point second moments have an endpoint-independent late prefactor. -/
private theorem exists_endpoint_shifted_geometric_dyadicIncrement_sq_of_firstDefect
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (M : ℝ)
    (hfour : ∀ j z, (∫ ω, dyadicIncrement D
      (actualOddFiniteField D E hradius) j z ω ^ 4 ∂D.π) ≤ M)
    (x : Lattice) {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β)) :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ Real.sqrt M * Real.sqrt 2 ∧ ∀ n : ℕ,
      (∫ ω, dyadicIncrement D (actualOddFiniteField D E hradius)
        (n + endpointSecondDelay x) x ω ^ 2 ∂D.π) ≤
          C * smallExponentSecondRate β ^ n := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨C, hC, hCupper, hfail⟩ :=
    exists_endpoint_log_dyadicProtection_tail_of_firstDefect D hfinite x hβ hfirst
  let r : ℝ := (2⁻¹ : ℝ) ^ β
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hCtwo : C ≤ 2 := hCupper.trans (by dsimp [r] at hr1 ⊢; linarith)
  refine ⟨Real.sqrt M * Real.sqrt C,
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hCtwo) (Real.sqrt_nonneg _)
  · intro n
    let B := AEActualBandData.dyadicBand D hfinite (n + endpointSecondDelay x)
    calc
      (∫ ω, dyadicIncrement D hfinite (n + endpointSecondDelay x)
          x ω ^ 2 ∂D.π) ≤
          Real.sqrt M * Real.sqrt (C * r ^ n) :=
        integral_normalizedIncrement_sq_le_of_bounds B x
          (measurableSet_shellConstantAt B _) Subset.rfl
          (by simpa [B, dyadicIncrement] using
            hfour (n + endpointSecondDelay x) x) (hfail n)
      _ = (Real.sqrt M * Real.sqrt C) * smallExponentSecondRate β ^ n := by
        rw [Real.sqrt_mul hC, sqrt_nat_pow hr0]
        simp only [smallExponentSecondRate, r, mul_assoc]

/-- Delaying a shifted geometric majorant weakens only its initial segment. -/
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

/-- The two-phase assembly, retaining the exact common delay and prefactor. -/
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

/-- A uniform moment cap controls every initial shell. -/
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

/-- A cap and a shifted geometric bound combine at every index. -/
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

private lemma endpointRadius_sub_one_le_two_mul (x : Lattice) {n : ℕ}
    (hn : 1 ≤ n) (hx : endpointRadius x ≤ n) :
    endpointRadius (x - (1, 0)) ≤ 2 * n := by
  have hx1 : x.1.natAbs ≤ n := (le_max_left _ _).trans hx
  have hx2 : x.2.natAbs ≤ n := (le_max_right _ _).trans hx
  have hsub := Int.natAbs_sub_le x.1 1
  norm_num at hsub
  simp only [endpointRadius, Prod.fst_sub, Prod.snd_sub]
  exact max_le (by omega) (by omega)

/-- Both the delay gap and the late prefactor are uniform at every endpoint. -/
private theorem exists_endpoint_shifted_phaseShellEnergy_bounded
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (M : ℝ)
    (hfour : ∀ j z, (∫ ω, dyadicIncrement D
      (actualOddFiniteField D E hradius) j z ω ^ 4 ∂D.π) ≤ M)
    (x : Lattice) (hx : 4 ≤ endpointRadius x) {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β)) :
    let hfinite := actualOddFiniteField D E hradius
    let ρ := smallExponentSecondRate β
    ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ K ≤ Nat.log 2 (endpointRadius x) + 8 ∧
      A ≤ 4 * (Real.sqrt M * Real.sqrt 2) ∧ ∀ n : ℕ,
        phaseShellEnergy D hfinite (n + K) x ≤ A * ρ ^ n := by
  let hfinite := actualOddFiniteField D E hradius
  let ρ := smallExponentSecondRate β
  have hρ0 : 0 ≤ ρ := smallExponentSecondRate_nonneg β
  have hρ1 : ρ ≤ 1 := smallExponentSecondRate_le_one hβ
  have hendpoint (z : Lattice) : ∃ C : ℝ, 0 ≤ C ∧
      C ≤ Real.sqrt M * Real.sqrt 2 ∧ ∀ n : ℕ,
        (∫ ω, dyadicIncrement D hfinite (n + endpointSecondDelay z) z ω ^ 2 ∂D.π) ≤
          C * ρ ^ n := by
    exact exists_endpoint_shifted_geometric_dyadicIncrement_sq_of_firstDefect
      D E hradius M hfour z hβ hfirst
  choose C hC0 hCcap hbound using hendpoint
  let J : Lattice → ℕ := endpointSecondDelay
  have hbound' : ∀ (z : Lattice) (n : ℕ),
      (∫ ω, dyadicIncrement D hfinite (n + J z) z ω ^ 2 ∂D.π) ≤ C z * ρ ^ n := by
    intro z n
    exact hbound z n
  obtain ⟨K, A, hA, hKdef, hAdef, hpoint⟩ := shifted_phaseShellEnergy_of_pointwise
    D hfinite ρ hρ0 hρ1 J C hC0 hbound' x
  have hd0 : J (x - phaseAnchor 0) = endpointSecondDelay x := by
    simp [J, phaseAnchor_zero]
  have hd0' : J ((0 : Lattice) - phaseAnchor 0) = endpointSecondDelay 0 := by
    simp [J, phaseAnchor_zero]
  have hd1 : J (x - phaseAnchor 1) = endpointSecondDelay (x - phaseOneAnchor) := by
    simp [J, phaseAnchor_one, phaseOneAnchor]
  have hd1' : J ((0 : Lattice) - phaseAnchor 1) =
      endpointSecondDelay (0 - phaseOneAnchor) := by
    simp [J, phaseAnchor_one, phaseOneAnchor]
  have hnat (z : Lattice) (hz : endpointRadius z ≤ 2 * endpointRadius x) :
      endpointSecondDelay z ≤ Nat.log 2 (endpointRadius x) + 8 :=
    endpointSecondDelay_le_log_add_eight_of_radius_le_two_mul hx hz
  have hxrad : endpointRadius x ≤ 2 * endpointRadius x := by omega
  have hzerorad : endpointRadius (0 : Lattice) ≤ 2 * endpointRadius x := by
    norm_num [endpointRadius]
  have hxonerad : endpointRadius (x - phaseOneAnchor) ≤ 2 * endpointRadius x := by
    rw [phaseOneAnchor]
    exact endpointRadius_sub_one_le_two_mul x (by omega) (le_rfl)
  have honerad : endpointRadius ((0 : Lattice) - phaseOneAnchor) ≤
      2 * endpointRadius x := by
    have heq : ((0 : Lattice) - phaseOneAnchor) = (-1, 0) := by
      norm_num [phaseOneAnchor]
    rw [heq]
    norm_num [endpointRadius]
    have hx' : 4 ≤ max x.1.natAbs x.2.natAbs := by
      simpa [endpointRadius] using hx
    omega
  have hK : K ≤ Nat.log 2 (endpointRadius x) + 8 := by
    rw [hKdef, hd0, hd0', hd1, hd1']
    exact max_le (max_le (hnat x hxrad) (hnat 0 hzerorad))
      (max_le (hnat _ hxonerad) (hnat _ honerad))
  have hAcap : A ≤ 4 * (Real.sqrt M * Real.sqrt 2) := by
    rw [hAdef]
    linarith [hCcap (x - phaseAnchor 0), hCcap (0 - phaseAnchor 0),
      hCcap (x - phaseAnchor 1), hCcap (0 - phaseAnchor 1)]
  exact ⟨K, A, hA, hK, hAcap, hpoint⟩

/-- **Uniform small-exponent decay below every all-endpoint scale cutoff.**
One constant works for every lattice endpoint of natural `ℓ∞` radius at least
four and every additional `level`: the cutoff is that radius's literal
`Nat.log 2` plus `level`, and the bound gains `smallExponentSecondRate β ^ level`.
No large arm exponent is assumed. -/
theorem exists_uniform_phaseTailEnergy_all_endpoints_log_decay
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D) {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β)) :
    let hfinite := actualOddFiniteField D E hradius
    let ρ := smallExponentSecondRate β
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Lattice) (_hx : 4 ≤ max x.1.natAbs x.2.natAbs)
      (level : ℕ),
      phaseTailEnergy D hfinite (Nat.log 2 (max x.1.natAbs x.2.natAbs) + level) x ≤
        C * ρ ^ level := by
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
  intro x hx level
  have hx' : 4 ≤ endpointRadius x := by simpa [endpointRadius] using hx
  obtain ⟨K, A, hA, hK, hAcap, hlate⟩ := exists_endpoint_shifted_phaseShellEnergy_bounded
    D E hradius M4 hfour x hx' hβ hfirst
  have hcap (j : ℕ) : phaseShellEnergy D hfinite j x ≤ U := by
    dsimp [U]
    exact phaseShellEnergy_le_of_uniform_secondMoment D hfinite M2 hsecond j x
  let B : ℝ := (U + A) / ρ ^ K
  obtain ⟨_hB, hglobal⟩ := geometric_of_cap_and_shift
    (f := fun j => phaseShellEnergy D hfinite j x)
    (ρ := ρ) (U := U) (A := A) (K := K) hU hA hρpos hρle hcap hlate
  let ℓ := Nat.log 2 (endpointRadius x)
  have htail := phaseTailEnergy_le_of_global_geometric D hfinite hρ0 hρ1 (ℓ + level) x
    (by intro j; exact hglobal j)
  change phaseTailEnergy D hfinite (ℓ + level) x ≤
    B * ρ ^ (ℓ + level + 1) / (1 - ρ) at htail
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
  have hbase : B * ρ ^ (ℓ + 1) / (1 - ρ) ≤ C := by
    calc
      B * ρ ^ (ℓ + 1) / (1 - ρ) =
          ((U + A) * ρ ^ (ℓ + 1) / ρ ^ K) / (1 - ρ) := by
        dsimp [B]
        ring
      _ ≤ ((U + V) / ρ ^ 7) / (1 - ρ) := by gcongr
      _ = C := by dsimp [C]; rw [div_div]
  have hresult : phaseTailEnergy D hfinite
      (Nat.log 2 (endpointRadius x) + level) x ≤ C * ρ ^ level := by
    change phaseTailEnergy D hfinite (ℓ + level) x ≤ C * ρ ^ level
    calc
      phaseTailEnergy D hfinite (ℓ + level) x ≤
          B * ρ ^ (ℓ + level + 1) / (1 - ρ) := htail
      _ = (B * ρ ^ (ℓ + 1) / (1 - ρ)) * ρ ^ level := by
        rw [show ℓ + level + 1 = (ℓ + 1) + level by omega, pow_add]
        ring
      _ ≤ C * ρ ^ level :=
        mul_le_mul_of_nonneg_right hbase (pow_nonneg hρ0 level)
  simpa only [endpointRadius] using hresult

/-- Boundedness at the logarithmic cutoff is the zero-depth specialization of
the explicit decay estimate. -/
theorem exists_uniform_phaseTailEnergy_all_endpoints_log
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D) {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β)) :
    let hfinite := actualOddFiniteField D E hradius
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Lattice, 4 ≤ max x.1.natAbs x.2.natAbs →
      phaseTailEnergy D hfinite (Nat.log 2 (max x.1.natAbs x.2.natAbs)) x ≤ C := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨C, hC, h⟩ := exists_uniform_phaseTailEnergy_all_endpoints_log_decay
    D E hradius hcross S hβ hfirst
  refine ⟨C, hC, ?_⟩
  intro x hx
  simpa using h x hx 0

/-- The normalized first-defect package supplies the all-endpoint uniform
scale-relative tail; it does not construct a source ensemble. -/
theorem inputs_exists_uniform_phaseTailEnergy_all_endpoints_log
    {D : StationaryModel} (A : O1FirstDefect.Inputs D)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D A.toAuxiliaryTails)
    (S : CoherentE3Input D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Lattice, 4 ≤ max x.1.natAbs x.2.natAbs →
      phaseTailEnergy D (actualOddFiniteField D A.toAuxiliaryTails A.radiusInterface)
        (Nat.log 2 (max x.1.natAbs x.2.natAbs)) x ≤ C := by
  exact exists_uniform_phaseTailEnergy_all_endpoints_log
    D A.toAuxiliaryTails A.radiusInterface hcross S A.beta_pos
      (fun a r R hr hrR => A.firstDefect a R r hr hrR)

/-- A genuine supplied `SourceInput` reaches the all-endpoint result through
its actual `toFirstDefectInputs`; this theorem constructs no such inhabitant. -/
theorem source_exists_uniform_phaseTailEnergy_all_endpoints_log
    {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
    {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (S0 : UnpinnedDKKLM.SourceInput D μ arrows height)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D
      S0.toFirstDefectInputs.toAuxiliaryTails)
    (S : CoherentE3Input D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Lattice, 4 ≤ max x.1.natAbs x.2.natAbs →
      phaseTailEnergy D (actualOddFiniteField D
        S0.toFirstDefectInputs.toAuxiliaryTails S0.toFirstDefectInputs.radiusInterface)
        (Nat.log 2 (max x.1.natAbs x.2.natAbs)) x ≤ C := by
  exact inputs_exists_uniform_phaseTailEnergy_all_endpoints_log
    S0.toFirstDefectInputs hcross S

/-- The first-defect package also supplies the explicit deeper-cutoff rate. -/
theorem inputs_exists_uniform_phaseTailEnergy_all_endpoints_log_decay
    {D : StationaryModel} (A : O1FirstDefect.Inputs D)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D A.toAuxiliaryTails)
    (S : CoherentE3Input D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Lattice) (_hx : 4 ≤ max x.1.natAbs x.2.natAbs)
      (level : ℕ),
      phaseTailEnergy D (actualOddFiniteField D A.toAuxiliaryTails A.radiusInterface)
        (Nat.log 2 (max x.1.natAbs x.2.natAbs) + level) x ≤
          C * smallExponentSecondRate A.beta ^ level := by
  exact exists_uniform_phaseTailEnergy_all_endpoints_log_decay
    D A.toAuxiliaryTails A.radiusInterface hcross S A.beta_pos
      (fun a r R hr hrR => A.firstDefect a R r hr hrR)

/-- The actual `SourceInput.toFirstDefectInputs` interface gives the same
explicit all-endpoint rate, conditional on its supplied AE/coherent inputs. -/
theorem source_exists_uniform_phaseTailEnergy_all_endpoints_log_decay
    {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
    {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (S0 : UnpinnedDKKLM.SourceInput D μ arrows height)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D
      S0.toFirstDefectInputs.toAuxiliaryTails)
    (S : CoherentE3Input D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Lattice) (_hx : 4 ≤ max x.1.natAbs x.2.natAbs)
      (level : ℕ),
      phaseTailEnergy D (actualOddFiniteField D
        S0.toFirstDefectInputs.toAuxiliaryTails S0.toFirstDefectInputs.radiusInterface)
        (Nat.log 2 (max x.1.natAbs x.2.natAbs) + level) x ≤
          C * smallExponentSecondRate S0.toFirstDefectInputs.beta ^ level := by
  exact inputs_exists_uniform_phaseTailEnergy_all_endpoints_log_decay
    S0.toFirstDefectInputs hcross S

end
end SquareIce.Analysis.CumulativeAllEndpointPhaseTail
