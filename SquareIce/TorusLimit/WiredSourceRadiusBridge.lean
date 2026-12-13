import Mathlib.MeasureTheory.Order.Group.Lattice
import SquareIce.InfiniteVolume.ActualBandOmittedBridge
import SquareIce.TorusLimit.WiredRadiusWeakMoment

/-!
# Deterministic source-band to capped-radius bridge
The literal signed actual band is bounded by the sum of the capped radii of
its fixed geometric candidate seeds.  Finite-sum Jensen converts a supplied
per-seed capped-radius moment into a source-band moment.  Infinite components
retain the literal conventions: zero potential and the cap as radius.
No radius tail, moment bound, or omitted-tail sum is proved here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment
namespace SquareIce.ComponentBandBridge

open Components InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

/-- On a finite component below the cap, the capped top-valued radius is
exactly the literal dual radius. -/
lemma cappedComponentRadius_eq_dualRadius_of_le
    {ω : Environment} {seed : Lattice}
    (hC : (complementComponent (normalizedHeight ω) seed).Finite)
    {K : ℝ} (hr : dualRadius (normalizedHeight ω) seed hC ≤ K) :
    cappedComponentRadius seed K ω = dualRadius (normalizedHeight ω) seed hC := by
  have hr0 : 0 ≤ dualRadius (normalizedHeight ω) seed hC :=
    zero_le_one.trans (one_le_dualRadius _ _ hC)
  unfold cappedComponentRadius
  rw [componentRadiusTop_of_finite hC, min_eq_left (ENNReal.ofReal_le_ofReal hr),
    ENNReal.toReal_ofReal hr0]

namespace AEActualBandData

variable {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)

/-- The literal source same-scale amplitude written with per-seed capped
radii, rather than with the crude deterministic potential bound `2*scale`. -/
noncomputable def sourceSameScaleValueBound (x : Lattice) (ω : Environment) : ℝ :=
  ∑ i ∈ B.seedBoxCandidates x,
    cappedComponentRadius (B.seed i) (2 * B.scale) ω

lemma sourceSameScaleValueBound_nonneg (x : Lattice) (ω : Environment) :
    0 ≤ B.sourceSameScaleValueBound x ω := by
  unfold sourceSameScaleValueBound
  exact Finset.sum_nonneg fun i _hi => cappedComponentRadius_nonneg _ _ _

/-- Every literal active odd-spin/potential term is bounded by its own capped
radius.  Inactive and infinite-component terms require no finiteness input. -/
theorem abs_value_le_sourceSameScaleValueBound (x : Lattice) (ω : Environment) :
    |B.value x ω| ≤ B.sourceSameScaleValueBound x ω := by
  classical
  rw [B.value_eq_sum_seedBoxCandidates]
  unfold sourceSameScaleValueBound
  calc
    |∑ i ∈ B.seedBoxCandidates x,
        if B.IsActiveAt i x ω then
          (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
            (componentPotentialOrZero (normalizedHeight ω) (B.seed i) x : ℝ)
        else 0| ≤
      ∑ i ∈ B.seedBoxCandidates x,
        |if B.IsActiveAt i x ω then
          (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
            (componentPotentialOrZero (normalizedHeight ω) (B.seed i) x : ℝ)
        else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ B.seedBoxCandidates x,
        cappedComponentRadius (B.seed i) (2 * B.scale) ω := by
      apply Finset.sum_le_sum
      intro i _hi
      by_cases hactive : B.IsActiveAt i x ω
      · simp only [hactive, if_true]
        obtain ⟨hC, _hp, _hl, hr⟩ := hactive
        rw [componentPotentialOrZero_of_finite hC]
        have hs : |(oddSpin (normalizedHeight ω) (B.seed i) : ℝ)| = 1 := by
          rcases oddSpin_eq_or (normalizedHeight ω) (B.seed i) with hs | hs <;>
            simp [hs]
        rw [abs_mul, hs, one_mul]
        calc
          |(componentPotential (normalizedHeight ω) (B.seed i) hC x : ℝ)| ≤
              dualRadius (normalizedHeight ω) (B.seed i) hC :=
            abs_componentPotential_le_dualRadius _ _ _ _
          _ = cappedComponentRadius (B.seed i) (2 * B.scale) ω := by
            symm
            exact cappedComponentRadius_eq_dualRadius_of_le hC hr
      · simp only [hactive, if_false, abs_zero]
        exact cappedComponentRadius_nonneg _ _ _

/-- The exact finite-candidate Jensen comparison for every positive natural
moment. -/
theorem sourceSameScaleValueBound_pow_le (x : Lattice) (ω : Environment) (n : ℕ) :
    B.sourceSameScaleValueBound x ω ^ (n + 1) ≤
      ((B.seedBoxCandidates x).card : ℝ) ^ n *
        ∑ i ∈ B.seedBoxCandidates x,
          (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1) := by
  exact pow_sum_le_card_mul_sum_pow
    (fun i _hi => cappedComponentRadius_nonneg (B.seed i) (2 * B.scale) ω) n

/-- The candidate set injects into the explicit centred face box. -/
theorem card_seedBoxCandidates_le_box (x : Lattice) :
    (B.seedBoxCandidates x).card ≤
      (2 * ⌈2 * B.scale - 1⌉₊ + 1) ^ 2 := by
  rw [← card_centeredFaceBox x ⌈2 * B.scale - 1⌉₊]
  apply Finset.card_le_card_of_injOn B.seed
  · intro i hi
    exact B.mem_seedBoxCandidates.mp hi
  · intro i _hi j _hj hij
    exact B.seed_injective hij

lemma integrable_cappedRadius_pow (seed : Lattice) (hseed : OddFace seed)
    (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    Integrable (fun ω => (cappedComponentRadius seed K ω) ^ (n + 1)) D.π := by
  apply Integrable.of_bound
    ((measurable_cappedComponentRadius seed hseed K).pow_const (n + 1)).aestronglyMeasurable
    (K ^ (n + 1))
  filter_upwards [] with ω
  rw [Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (cappedComponentRadius_nonneg seed K ω) _)]
  exact pow_le_pow_left₀ (cappedComponentRadius_nonneg seed K ω)
    (cappedComponentRadius_le seed hK ω) _

lemma integrable_abs_value_pow (x : Lattice) (n : ℕ) :
    Integrable (fun ω => |B.value x ω| ^ (n + 1)) D.π := by
  apply Integrable.of_bound
    ((B.measurable_value x).abs.pow_const (n + 1)).aestronglyMeasurable
    (B.sameScaleValueBound ^ (n + 1))
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  exact pow_le_pow_left₀ (abs_nonneg _) (B.abs_value_le_sameScaleValueBound x ω) _

/-- **Per-seed deterministic-to-probabilistic bridge.**  A separate genuine
capped-radius moment bound may be supplied for every fixed candidate.  No
uniformity in seed is assumed in this statement. -/
theorem integral_abs_value_pow_le_card_mul_sum
    (x : Lattice) (n : ℕ) (hscale : 0 ≤ B.scale) :
    (∫ ω, |B.value x ω| ^ (n + 1) ∂D.π) ≤
      ((B.seedBoxCandidates x).card : ℝ) ^ n *
        ∑ i ∈ B.seedBoxCandidates x,
          ∫ ω, (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1) ∂D.π := by
  have hcap (i : ι) : Integrable
      (fun ω => (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1)) D.π :=
    integrable_cappedRadius_pow (D := D) (B.seed i) (B.oddSeed i) (2 * B.scale)
      (by linarith) n
  have hright : Integrable (fun ω =>
      ((B.seedBoxCandidates x).card : ℝ) ^ n *
        ∑ i ∈ B.seedBoxCandidates x,
          (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1)) D.π :=
    (integrable_finsetSum _ (fun i _hi => hcap i)).const_mul _
  calc
    (∫ ω, |B.value x ω| ^ (n + 1) ∂D.π) ≤
        ∫ ω, ((B.seedBoxCandidates x).card : ℝ) ^ n *
          ∑ i ∈ B.seedBoxCandidates x,
            (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1) ∂D.π := by
      apply integral_mono (B.integrable_abs_value_pow x n) hright
      intro ω
      exact (pow_le_pow_left₀ (abs_nonneg _)
        (B.abs_value_le_sourceSameScaleValueBound x ω) _).trans
          (B.sourceSameScaleValueBound_pow_le x ω n)
    _ = ((B.seedBoxCandidates x).card : ℝ) ^ n *
          ∑ i ∈ B.seedBoxCandidates x,
            ∫ ω, (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1) ∂D.π := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _hi => hcap i)]

/-- Uniform supplied per-candidate moment form, with the exact candidate
cardinality raised to the full moment order. -/
theorem integral_abs_value_pow_le_card_pow_mul
    (x : Lattice) (n : ℕ) (hscale : 0 ≤ B.scale) (M : ℝ)
    (hM : ∀ i ∈ B.seedBoxCandidates x,
      (∫ ω, (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1) ∂D.π) ≤ M) :
    (∫ ω, |B.value x ω| ^ (n + 1) ∂D.π) ≤
      ((B.seedBoxCandidates x).card : ℝ) ^ (n + 1) * M := by
  calc
    _ ≤ ((B.seedBoxCandidates x).card : ℝ) ^ n *
        ∑ i ∈ B.seedBoxCandidates x,
          ∫ ω, (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1) ∂D.π :=
      B.integral_abs_value_pow_le_card_mul_sum x n hscale
    _ ≤ ((B.seedBoxCandidates x).card : ℝ) ^ n *
        ∑ _i ∈ B.seedBoxCandidates x, M := by
      gcongr with i hi
      exact hM i hi
    _ = ((B.seedBoxCandidates x).card : ℝ) ^ (n + 1) * M := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [pow_succ]
      ring

/-- The same estimate with the literal centred-face-box cardinality. -/
theorem integral_abs_value_pow_le_box_pow_mul
    (x : Lattice) (n : ℕ) (hscale : 0 ≤ B.scale) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i ∈ B.seedBoxCandidates x,
      (∫ ω, (cappedComponentRadius (B.seed i) (2 * B.scale) ω) ^ (n + 1) ∂D.π) ≤ M) :
    (∫ ω, |B.value x ω| ^ (n + 1) ∂D.π) ≤
      (((2 * ⌈2 * B.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ) ^ (n + 1) * M := by
  apply (B.integral_abs_value_pow_le_card_pow_mul x n hscale M hM).trans
  apply mul_le_mul_of_nonneg_right _ hM0
  apply pow_le_pow_left₀ (by positivity) _ _
  exact_mod_cast B.card_seedBoxCandidates_le_box x


end AEActualBandData

/-- The exact odd dyadic face-box side length: at scale `2^j`, it is
`2^(j+2)-1`, including `j = 0`. -/
lemma dyadic_candidateBox_side_eq (j : ℕ) :
    2 * ⌈2 * (2 : ℝ) ^ j - 1⌉₊ + 1 = 2 ^ (j + 2) - 1 := by
  have hcast : 2 * (2 : ℝ) ^ j = ((2 ^ (j + 1) : ℕ) : ℝ) := by
    calc
      2 * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 1) := by ring
      _ = ((2 ^ (j + 1) : ℕ) : ℝ) := by norm_num
  rw [hcast, Nat.ceil_sub_one, Nat.ceil_natCast]
  have hpos : 0 < 2 ^ (j + 1) := pow_pos (by omega) _
  have hpow : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by
    rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
    omega
  omega

/-- At scale `2^j`, the centred face box has exactly `(2^(j+2)-1)^2`
faces. -/
lemma dyadic_candidateBox_card_eq (j : ℕ) :
    (2 * ⌈2 * (2 : ℝ) ^ j - 1⌉₊ + 1) ^ 2 = (2 ^ (j + 2) - 1) ^ 2 := by
  rw [dyadic_candidateBox_side_eq]

namespace ActualBandData

variable {D : StationaryModel} {ι : Type*} (A : ActualBandData ι)

/-- Transport of the source radius-moment bridge to the all-environment
`ActualBandData` interface, with its literal signed value unchanged. -/
theorem integral_abs_value_pow_le_box_pow_mul
    (x : Lattice) (n : ℕ) (hscale : 0 ≤ A.scale) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i ∈ A.seedBoxCandidates x,
      (∫ ω, (cappedComponentRadius (A.seed i) (2 * A.scale) ω) ^ (n + 1) ∂D.π) ≤ M) :
    (∫ ω, |A.value x ω| ^ (n + 1) ∂D.π) ≤
      (((2 * ⌈2 * A.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ) ^ (n + 1) * M := by
  simpa only [← AEActualBandData.value_ofActualBandData D A,
    AEActualBandData.ofActualBandData_scale,
    AEActualBandData.seedBoxCandidates_ofActualBandData] using
    (AEActualBandData.integral_abs_value_pow_le_box_pow_mul
      (AEActualBandData.ofActualBandData D A) x n hscale hM0 hM)

/-- Explicit dyadic form: a uniform supplied radius `p = n+1` moment controls
the literal band moment by `((2^(j+2)-1)^2)^p * M`. -/
theorem integral_abs_value_pow_le_dyadic_box_pow_mul
    (x : Lattice) (j n : ℕ) (hscale : A.scale = (2 : ℝ) ^ j)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i ∈ A.seedBoxCandidates x,
      (∫ ω, (cappedComponentRadius (A.seed i) (2 * A.scale) ω) ^ (n + 1) ∂D.π) ≤ M) :
    (∫ ω, |A.value x ω| ^ (n + 1) ∂D.π) ≤
      (((2 ^ (j + 2) - 1) ^ 2 : ℕ) : ℝ) ^ (n + 1) * M := by
  have hscale0 : 0 ≤ A.scale := by rw [hscale]; positivity
  have h := A.integral_abs_value_pow_le_box_pow_mul x n hscale0 hM0 hM
  rw [hscale, dyadic_candidateBox_card_eq] at h
  exact h

end ActualBandData

namespace ActualCutoffBand

variable {D : StationaryModel} {ι : Type*} {A : ActualBandData ι}
  (C : ActualCutoffBand A)

/-- **Actual omitted-band coefficient moment.**  The literal complex
increment of the cutoff-band stream face is controlled by genuine per-seed
capped-radius moments.  The displayed constant is exactly
`2^(n+1) * boxCard^(n+1) * M`; there is no omitted diagonal or tail term. -/
theorem integral_norm_face_increment_pow_le_box_pow_mul
    (z : Lattice) (n : ℕ) (hscale : 0 ≤ A.scale) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (y : Lattice) (i : ι), i ∈ A.seedBoxCandidates y →
      (∫ ω, (cappedComponentRadius (A.seed i) (2 * A.scale) ω) ^ (n + 1) ∂D.π) ≤ M) :
    (∫ ω, ‖((C.face D).increment z).complex ω‖ ^ (n + 1) ∂D.π) ≤
      (2 : ℝ) ^ (n + 1) *
        (((2 * ⌈2 * A.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ) ^ (n + 1) * M := by
  let B := AEActualBandData.ofActualBandData D A
  let N : ℝ := (((2 * ⌈2 * A.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ)
  have hleft : Integrable
      (fun ω => ‖((C.face D).increment z).complex ω‖ ^ (n + 1)) D.π := by
    apply Integrable.of_bound
      (((C.face D).increment z).measurable_complex.norm.pow_const
        (n + 1)).aestronglyMeasurable
      ((2 * (C.face D).bound) ^ (n + 1))
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((C.face D).increment z).norm_complex_le ω) _
  have hz : Integrable (fun ω => |B.value z ω| ^ (n + 1)) D.π :=
    B.integrable_abs_value_pow z n
  have h0 : Integrable (fun ω => |B.value 0 ω| ^ (n + 1)) D.π :=
    B.integrable_abs_value_pow 0 n
  have hright : Integrable (fun ω =>
      (2 : ℝ) ^ n * (|B.value z ω| ^ (n + 1) + |B.value 0 ω| ^ (n + 1))) D.π :=
    (hz.add h0).const_mul _
  have hsingle (y : Lattice) :
      (∫ ω, |B.value y ω| ^ (n + 1) ∂D.π) ≤ N ^ (n + 1) * M := by
    exact B.integral_abs_value_pow_le_box_pow_mul y n hscale hM0
      (fun i hi => hM y i hi)
  calc
    (∫ ω, ‖((C.face D).increment z).complex ω‖ ^ (n + 1) ∂D.π) ≤
        ∫ ω, (2 : ℝ) ^ n *
          (|B.value z ω| ^ (n + 1) + |B.value 0 ω| ^ (n + 1)) ∂D.π := by
      apply integral_mono hleft hright
      intro ω
      change ‖((C.face D).increment z).complex ω‖ ^ (n + 1) ≤
        (2 : ℝ) ^ n * (|B.value z ω| ^ (n + 1) + |B.value 0 ω| ^ (n + 1))
      have heq : ‖((C.face D).increment z).complex ω‖ =
          |B.value z ω - B.value 0 ω| := by
        rw [StreamBoundedFace.complex_increment, C.face_translate, C.face_apply,
          ← Complex.ofReal_sub, Complex.norm_real,
          AEActualBandData.value_ofActualBandData,
          AEActualBandData.value_ofActualBandData]
        rfl
      rw [heq]
      calc
        |B.value z ω - B.value 0 ω| ^ (n + 1) ≤
            (|B.value z ω| + |B.value 0 ω|) ^ (n + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) _
        _ ≤ (2 : ℝ) ^ ((n + 1) - 1) *
            (|B.value z ω| ^ (n + 1) + |B.value 0 ω| ^ (n + 1)) :=
          add_pow_le (abs_nonneg _) (abs_nonneg _) _
        _ = (2 : ℝ) ^ n *
            (|B.value z ω| ^ (n + 1) + |B.value 0 ω| ^ (n + 1)) := by
          simp
    _ = (2 : ℝ) ^ n *
        ((∫ ω, |B.value z ω| ^ (n + 1) ∂D.π) +
          ∫ ω, |B.value 0 ω| ^ (n + 1) ∂D.π) := by
      rw [integral_const_mul, integral_add hz h0]
    _ ≤ (2 : ℝ) ^ n * (N ^ (n + 1) * M + N ^ (n + 1) * M) := by
      gcongr
      · exact hsingle z
      · exact hsingle 0
    _ = (2 : ℝ) ^ (n + 1) * N ^ (n + 1) * M := by
      rw [pow_succ]
      ring
    _ = (2 : ℝ) ^ (n + 1) *
        (((2 * ⌈2 * A.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ) ^ (n + 1) * M := rfl

/-- Dyadic omitted-band coefficient form with the same explicit two-face
factor and exact odd box side length. -/
theorem integral_norm_face_increment_pow_le_dyadic_box_pow_mul
    (z : Lattice) (j n : ℕ) (hscale : A.scale = (2 : ℝ) ^ j)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (y : Lattice) (i : ι), i ∈ A.seedBoxCandidates y →
      (∫ ω, (cappedComponentRadius (A.seed i) (2 * A.scale) ω) ^ (n + 1) ∂D.π) ≤ M) :
    (∫ ω, ‖((C.face D).increment z).complex ω‖ ^ (n + 1) ∂D.π) ≤
      (2 : ℝ) ^ (n + 1) * (((2 ^ (j + 2) - 1) ^ 2 : ℕ) : ℝ) ^ (n + 1) * M := by
  have hscale0 : 0 ≤ A.scale := by rw [hscale]; positivity
  have h := integral_norm_face_increment_pow_le_box_pow_mul (C := C) (D := D) z n hscale0 hM0 hM
  rw [hscale, dyadic_candidateBox_card_eq] at h
  exact h

end ActualCutoffBand
end
end SquareIce.ComponentBandBridge
