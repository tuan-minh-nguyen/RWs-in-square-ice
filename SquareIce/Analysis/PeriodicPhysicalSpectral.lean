import SquareIce.Analysis.ActualDualSkewLowWeight
import SquareIce.Analysis.SpectralMassResponseWindow
import SquareIce.Components.AEPhaseCellReversal
import Mathlib.Analysis.Fourier.ZMod

/-!
# An exact physical Fourier resolution for a periodic full-plane model

The probability space is the full-plane environment with the literal lifted
finite-torus law.  Periodicity gives a finite Fourier resolution of the actual
translation representation and its nearest-neighbor symmetric generator.
No full-plane Gibbs identification or nonperiodic low-mass asymptotic is
asserted.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.Analysis.PeriodicPhysicalSpectral

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.StationaryModel
open SquareIce.Analysis.DissipativeSkewPair

noncomputable section

/-- Frequency and residue indices for a two-dimensional period-`n` law. -/
abbrev Freq (n : ℕ) := ZMod n × ZMod n

/-- The product additive character, with frequency in the first argument. -/
def frequencyCharacter {n : ℕ} [NeZero n] (q a : Freq n) : ℂ :=
  ZMod.stdAddChar (q.1 * a.1) * ZMod.stdAddChar (q.2 * a.2)

@[simp] lemma frequencyCharacter_zero {n : ℕ} [NeZero n] (q : Freq n) :
    frequencyCharacter q 0 = 1 := by
  simp [frequencyCharacter]

lemma frequencyCharacter_add {n : ℕ} [NeZero n] (q a b : Freq n) :
    frequencyCharacter q (a + b) =
      frequencyCharacter q a * frequencyCharacter q b := by
  simp only [frequencyCharacter, Prod.fst_add, Prod.snd_add, mul_add,
    AddChar.map_add_eq_mul]
  ring

lemma frequencyCharacter_neg {n : ℕ} [NeZero n] (q a : Freq n) :
    frequencyCharacter q (-a) = conj (frequencyCharacter q a) := by
  have hnorm (x : ZMod n) : ‖ZMod.stdAddChar x‖ = 1 := by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  simp only [frequencyCharacter, Prod.fst_neg, Prod.snd_neg, mul_neg,
    AddChar.map_neg_eq_inv, map_mul]
  rw [RCLike.inv_eq_conj (hnorm _), RCLike.inv_eq_conj (hnorm _)]

lemma frequencyCharacter_mul_neg {n : ℕ} [NeZero n] (q a : Freq n) :
    frequencyCharacter q a * frequencyCharacter q (-a) = 1 := by
  rw [← frequencyCharacter_add, add_neg_cancel, frequencyCharacter_zero]

@[simp] lemma norm_frequencyCharacter {n : ℕ} [NeZero n] (q a : Freq n) :
    ‖frequencyCharacter q a‖ = 1 := by
  simp [frequencyCharacter, AddChar.norm_apply]

/-- One-dimensional character orthogonality in the frequency variable. -/
lemma sum_stdAddChar_mul {n : ℕ} [NeZero n] (t : ZMod n) :
    (∑ q : ZMod n, ZMod.stdAddChar (q * t)) =
      if t = 0 then (n : ℂ) else 0 := by
  by_cases ht : t = 0
  · subst t
    simp
  · rw [if_neg ht]
    have hne : ZMod.stdAddChar.mulShift t ≠ 1 :=
      ZMod.isPrimitive_stdAddChar n ht
    have hs := AddChar.sum_eq_zero_of_ne_one hne
    simpa only [AddChar.mulShift_apply, mul_comm] using hs

/-- Two-dimensional character orthogonality in the frequency variable. -/
lemma sum_frequencyCharacter {n : ℕ} [NeZero n] (a : Freq n) :
    (∑ q : Freq n, frequencyCharacter q a) =
      if a = 0 then (n : ℂ) * (n : ℂ) else 0 := by
  rcases a with ⟨a₁, a₂⟩
  rw [Fintype.sum_prod_type]
  simp only [frequencyCharacter]
  rw [← Finset.sum_mul_sum, sum_stdAddChar_mul, sum_stdAddChar_mul]
  by_cases h₁ : a₁ = 0 <;> by_cases h₂ : a₂ = 0 <;>
    simp [h₁, h₂, Prod.ext_iff]

/-- The full-plane translation group has the specified coordinate period.
This is an operator identity on the actual `L²` space, not merely an identity
of finite-torus configurations. -/
structure TranslationPeriod (D : StationaryModel) (n : ℕ) [NeZero n] : Prop where
  apply : ∀ z : Lattice, vertexMod n z = 0 → ∀ V : D.H, D.translateL z V = V

namespace TranslationPeriod

variable {D : StationaryModel} {n : ℕ} [NeZero n]

/-- A representative of a residue class, viewed as a full-plane vertex. -/
def point (a : Freq n) : Lattice := ((a.1.val : ℤ), (a.2.val : ℤ))

@[simp] lemma vertexMod_point (a : Freq n) : vertexMod n (point a) = a := by
  apply Prod.ext <;> simp [point, vertexMod, ZMod.natCast_val]

lemma translateL_eq_of_vertexMod_eq (P : TranslationPeriod D n)
    {x y : Lattice} (hxy : vertexMod n x = vertexMod n y) (V : D.H) :
    D.translateL x V = D.translateL y V := by
  have hp := P.apply (x - y) (by rw [vertexMod_sub, hxy, sub_self])
    (D.translateL y V)
  rw [D.translateL_apply_translateL] at hp
  simpa only [sub_add_cancel] using hp

/-- The translation representation descends to the residue-indexed orbit. -/
lemma translateL_point_add (P : TranslationPeriod D n) (b : Lattice)
    (a : Freq n) (V : D.H) :
    D.translateL b (D.translateL (point a) V) =
      D.translateL (point (vertexMod n b + a)) V := by
  rw [D.translateL_apply_translateL]
  apply P.translateL_eq_of_vertexMod_eq
  rw [vertexMod_add, vertexMod_point, vertexMod_point]

end TranslationPeriod

/-- Translation by a full-plane vector in a residue class is the identity
almost everywhere under the lifted finite-volume law. -/
lemma translate_ae_of_vertexMod_eq_zero {n : ℕ} [NeZero n]
    {z : Lattice} (hz : vertexMod n z = 0) :
    translate z =ᵐ[finiteVolumeMeasure n] id := by
  change ∀ᵐ ω ∂finiteVolumeMeasure n, translate z ω = id ω
  rw [finiteVolumeMeasure, ae_map_iff (measurable_periodicLift n).aemeasurable
    (measurableSet_eq_fun (InfiniteVolume.measurable_translate z) measurable_id)]
  filter_upwards [] with ω
  change translate z (periodicLift ω) = periodicLift ω
  rw [← periodicLift_translate n ω z, hz, zero_vadd]

/-- The actual lifted finite-volume `L²` translation has period `n`. -/
theorem finiteVolume_translateL_of_vertexMod_eq_zero {n : ℕ} [NeZero n]
    {z : Lattice} (hz : vertexMod n z = 0) (V : (finiteVolumeStationaryModel n).H) :
    (finiteVolumeStationaryModel n).translateL z V = V := by
  apply Lp.ext
  filter_upwards [(finiteVolumeStationaryModel n).coeFn_translateL z V,
    translate_ae_of_vertexMod_eq_zero hz] with ω hV hω
  rw [hV, hω]
  rfl

/-- The concrete full-plane stationary lifted law satisfies the period
relation used by the Fourier construction. -/
theorem finiteVolumeTranslationPeriod {n : ℕ} [NeZero n] :
    TranslationPeriod (finiteVolumeStationaryModel n) n where
  apply _z hz V := finiteVolume_translateL_of_vertexMod_eq_zero (n := n) hz V


namespace TranslationPeriod

variable {D : StationaryModel} {n : ℕ} [NeZero n]

/-- The finite Fourier mode operator of the actual full-plane translation
representation. -/
def modeOperator (D : StationaryModel) (q : Freq n) : D.H →L[ℂ] D.H :=
  ((n : ℂ) * (n : ℂ))⁻¹ • ∑ a : Freq n,
    frequencyCharacter q (-a) • D.translateL (point a)

@[simp] lemma modeOperator_apply (D : StationaryModel) (q : Freq n) (V : D.H) :
    modeOperator D q V = ((n : ℂ) * (n : ℂ))⁻¹ •
      ∑ a : Freq n, frequencyCharacter q (-a) • D.translateL (point a) V := by
  simp [modeOperator]

/-- Every residue-indexed translation acts by its scalar character on a mode. -/
theorem translateL_modeOperator (P : TranslationPeriod D n) (b : Lattice)
    (q : Freq n) (V : D.H) :
    D.translateL b (modeOperator D q V) =
      frequencyCharacter q (vertexMod n b) • modeOperator D q V := by
  let m : Freq n := vertexMod n b
  have hchar (a : Freq n) :
      frequencyCharacter q m * frequencyCharacter q (-(m + a)) =
        frequencyCharacter q (-a) := by
    rw [← frequencyCharacter_add]
    congr 1
    abel
  have hsum :
      (∑ a : Freq n, frequencyCharacter q (-a) •
        D.translateL (point (m + a)) V) =
      frequencyCharacter q m • ∑ a : Freq n,
        frequencyCharacter q (-a) • D.translateL (point a) V := by
    rw [Finset.smul_sum]
    apply Fintype.sum_equiv (Equiv.addLeft m)
    intro a
    change frequencyCharacter q (-a) • D.translateL (point (m + a)) V =
      frequencyCharacter q m •
        (frequencyCharacter q (-(m + a)) • D.translateL (point (m + a)) V)
    rw [← mul_smul, hchar]
  rw [modeOperator_apply, map_smul, map_sum]
  simp_rw [map_smul, P.translateL_point_add b]
  change ((n : ℂ) * (n : ℂ))⁻¹ •
      (∑ a : Freq n, frequencyCharacter q (-a) •
        D.translateL (point (m + a)) V) =
    frequencyCharacter q m • ((n : ℂ) * (n : ℂ))⁻¹ •
      ∑ a : Freq n, frequencyCharacter q (-a) • D.translateL (point a) V
  rw [hsum, smul_smul, smul_smul, mul_comm]


lemma translateL_neg_point (P : TranslationPeriod D n) (a : Freq n) (V : D.H) :
    D.translateL (-point a) V = D.translateL (point (-a)) V := by
  apply P.translateL_eq_of_vertexMod_eq
  apply Prod.ext <;> simp [vertexMod, point]

/-- Each mode operator is self-adjoint on the genuine physical Hilbert space. -/
theorem isSelfAdjoint_modeOperator (P : TranslationPeriod D n) (q : Freq n) :
    IsSelfAdjoint (modeOperator D q) := by
  rw [IsSelfAdjoint]
  change (modeOperator D q)† = modeOperator D q
  apply ContinuousLinearMap.ext
  intro V
  have hconj (a : Freq n) :
      conj (frequencyCharacter q (-a)) = frequencyCharacter q a := by
    rw [← frequencyCharacter_neg, neg_neg]
  simp only [modeOperator, map_smulₛₗ _, map_sum, D.adjoint_translateL,
    map_inv₀, map_mul, Complex.conj_natCast, hconj,
    smul_apply, sum_apply]
  apply congrArg (((n : ℂ) * (n : ℂ))⁻¹ • ·)
  apply Fintype.sum_equiv (Equiv.neg (Freq n))
  intro a
  simp only [Equiv.neg_apply, neg_neg]
  change frequencyCharacter q a • D.translateL (-point a) V =
    frequencyCharacter q a • D.translateL (point (-a)) V
  rw [P.translateL_neg_point]


/-- Each mode is idempotent, hence an orthogonal projection by the preceding
self-adjointness theorem. -/
theorem modeOperator_modeOperator (P : TranslationPeriod D n) (q : Freq n)
    (V : D.H) : modeOperator D q (modeOperator D q V) = modeOperator D q V := by
  rw [modeOperator_apply]
  simp_rw [P.translateL_modeOperator, vertexMod_point]
  have hsum :
      (∑ a : Freq n, frequencyCharacter q (-a) •
        (frequencyCharacter q a • modeOperator D q V)) =
        ((n : ℂ) * (n : ℂ)) • modeOperator D q V := by
    calc
      _ = ∑ _a : Freq n, modeOperator D q V := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [smul_smul, mul_comm, frequencyCharacter_mul_neg, one_smul]
      _ = (n * n : ℕ) • modeOperator D q V := by simp
      _ = ((n : ℂ) * (n : ℂ)) • modeOperator D q V := by
        rw [← Nat.cast_mul, Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul]
  have hn : ((n : ℂ) * (n : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))
      (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [inv_mul_cancel₀ hn, one_smul]

/-- The spectral weight of an actual observable in one physical translation
mode. -/
def spectralWeight (D : StationaryModel) (q : Freq n) (V : D.H) : ℝ :=
  ‖modeOperator D q V‖ ^ 2

@[simp] lemma spectralWeight_nonneg (D : StationaryModel) (q : Freq n) (V : D.H) :
    0 ≤ spectralWeight D q V := sq_nonneg _



/-- The quadratic pairing with a mode is exactly its positive spectral weight. -/
theorem inner_modeOperator (P : TranslationPeriod D n) (q : Freq n) (V : D.H) :
    re ⟪V, modeOperator D q V⟫_ℂ = spectralWeight D q V := by
  have h := ContinuousLinearMap.adjoint_inner_right (modeOperator D q) V
    (modeOperator D q V)
  rw [(P.isSelfAdjoint_modeOperator q).adjoint_eq,
    P.modeOperator_modeOperator] at h
  calc
    re ⟪V, modeOperator D q V⟫_ℂ =
        re ⟪modeOperator D q V, modeOperator D q V⟫_ℂ := congrArg re h
    _ = ‖modeOperator D q V‖ ^ 2 := inner_self_eq_norm_sq _
    _ = spectralWeight D q V := rfl

omit [NeZero n] in
@[simp] lemma vertexMod_neg (z : Lattice) :
    vertexMod n (-z) = -vertexMod n z := by
  rw [show -z = 0 - z by abel, vertexMod_sub]
  simp [vertexMod]

/-- The nonnegative Laplacian eigenvalue attached to a translation frequency. -/
def spectralLambda (q : Freq n) : ℝ :=
  (1 - re (frequencyCharacter q (vertexMod n (InfiniteVolume.step 0)))) +
    (1 - re (frequencyCharacter q (vertexMod n (InfiniteVolume.step 1))))

lemma spectralLambda_nonneg (q : Freq n) : 0 ≤ spectralLambda q := by
  have h₀ := Complex.re_le_norm
    (frequencyCharacter q (vertexMod n (InfiniteVolume.step 0)))
  have h₁ := Complex.re_le_norm
    (frequencyCharacter q (vertexMod n (InfiniteVolume.step 1)))
  rw [norm_frequencyCharacter] at h₀ h₁
  dsimp only [spectralLambda]
  simp only [RCLike.re_eq_complex_re]
  linarith


/-- The mode operators resolve the identity on the entire physical `L²`
space, with no finite-dimensional hypothesis on that space. -/
theorem sum_modeOperator (D : StationaryModel) (V : D.H) :
    (∑ q : Freq n, modeOperator D q V) = V := by
  simp only [modeOperator_apply, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_frequencyCharacter]
  simp only [neg_eq_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, point, Prod.fst_zero, Prod.snd_zero, ZMod.val_zero,
    Nat.cast_zero, Prod.mk_zero_zero, D.translateL_zero]
  have hn : ((n : ℂ) * (n : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))
      (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Parseval's identity for the constructed physical spectral weights. -/
theorem sum_spectralWeight (P : TranslationPeriod D n) (V : D.H) :
    (∑ q : Freq n, spectralWeight D q V) = ‖V‖ ^ 2 := by
  calc
    _ = ∑ q : Freq n, re ⟪V, modeOperator D q V⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro q hq
      exact (P.inner_modeOperator q V).symm
    _ = re ⟪V, ∑ q : Freq n, modeOperator D q V⟫_ℂ := by
      rw [inner_sum, map_sum]
    _ = re ⟪V, V⟫_ℂ := by rw [sum_modeOperator]
    _ = ‖V‖ ^ 2 := inner_self_eq_norm_sq _




/-- The explicit nearest-neighbor symmetric generator acts diagonally in the
constructed Fourier basis of modes. -/
theorem symmetricPart_modeOperator_raw (P : TranslationPeriod D n) (q : Freq n)
    (V : D.H) :
    D.symmetricPart (modeOperator D q V) =
      ((2 : ℂ)⁻¹ * ∑ i : Axis,
        (frequencyCharacter q (vertexMod n (InfiniteVolume.step i)) +
          conj (frequencyCharacter q (vertexMod n (InfiniteVolume.step i))) -
            (2 : ℂ))) • modeOperator D q V := by
  rw [D.symmetricPart_eq_explicit]
  unfold explicitSymmetric
  simp only [smul_apply, sum_apply, sub_apply, add_apply,
    ContinuousLinearMap.id_apply]
  simp_rw [P.translateL_modeOperator, vertexMod_neg, frequencyCharacter_neg]
  simp only [mul_smul, Finset.smul_sum, Finset.sum_smul, add_smul, sub_smul]

/-- Its scalar is exactly minus the nonnegative Laplacian eigenvalue. -/
theorem symmetricPart_modeOperator (P : TranslationPeriod D n) (q : Freq n)
    (V : D.H) :
    D.symmetricPart (modeOperator D q V) =
      (-(spectralLambda q : ℂ)) • modeOperator D q V := by
  rw [P.symmetricPart_modeOperator_raw]
  congr 1
  rw [Fin.sum_univ_two]
  simp only [Complex.add_conj]
  dsimp only [spectralLambda]
  simp only [RCLike.re_eq_complex_re]
  push_cast
  ring

/-- The literal coercive reversible operator `lambda I - S` has the stated
physical eigenvalue on every mode. -/
theorem h_apply_modeOperator (P : TranslationPeriod D n) (lambda : ℝ)
    (q : Freq n) (V : D.H) :
    D.dissipativeSkewPair.H lambda (modeOperator D q V) =
      ((lambda + spectralLambda q : ℝ) : ℂ) • modeOperator D q V := by
  change (lambda : ℂ) • modeOperator D q V -
    D.symmetricPart (modeOperator D q V) = _
  rw [P.symmetricPart_modeOperator, ← sub_smul]
  congr 1
  push_cast
  ring



/-- The coercive reversible inverse acts by inverse Laplacian multipliers. -/
theorem hInverse_modeOperator (P : TranslationPeriod D n) {lambda : ℝ}
    (hlambda : 0 < lambda) (q : Freq n) (V : D.H) :
    (D.dissipativeSkewPair.hEquiv hlambda).symm (modeOperator D q V) =
      ((lambda + spectralLambda q : ℝ) : ℂ)⁻¹ • modeOperator D q V := by
  apply (D.dissipativeSkewPair.H_bijective hlambda).injective
  rw [D.dissipativeSkewPair.H_apply_inverse hlambda, map_smul,
    P.h_apply_modeOperator, smul_smul]
  have hpos : 0 < lambda + spectralLambda q :=
    add_pos_of_pos_of_nonneg hlambda (spectralLambda_nonneg q)
  rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)), one_smul]

/-- The resolvent expansion of an arbitrary physical observable. -/
theorem hInverse_eq_sum_modes (P : TranslationPeriod D n) {lambda : ℝ}
    (hlambda : 0 < lambda) (V : D.H) :
    (D.dissipativeSkewPair.hEquiv hlambda).symm V =
      ∑ q : Freq n, ((lambda + spectralLambda q : ℝ) : ℂ)⁻¹ •
        modeOperator D q V := by
  calc
    _ = (D.dissipativeSkewPair.hEquiv hlambda).symm
        (∑ q : Freq n, modeOperator D q V) := by rw [sum_modeOperator]
    _ = ∑ q : Freq n, (D.dissipativeSkewPair.hEquiv hlambda).symm
        (modeOperator D q V) := map_sum _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      exact P.hInverse_modeOperator hlambda q V

lemma re_inner_inv_modeOperator (P : TranslationPeriod D n) (lambda : ℝ)
    (q : Freq n) (V : D.H) :
    re ⟪V, ((lambda + spectralLambda q : ℝ) : ℂ)⁻¹ • modeOperator D q V⟫_ℂ =
      spectralWeight D q V / (lambda + spectralLambda q) := by
  rw [inner_smul_right, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, RCLike.re_eq_complex_re]
  have hw := P.inner_modeOperator q V
  simp only [RCLike.re_eq_complex_re] at hw
  rw [hw, div_eq_mul_inv, mul_comm]

/-- **Exact physical spectral representation of the reversible dual energy.**
The right side is literally the existing finite-spectral-window resolvent sum. -/
theorem dualEnergyAtMass_eq_physical_resolventSum (P : TranslationPeriod D n)
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.dissipativeSkewPair.dualEnergyAtMass V lambda =
      SpectralWindow.resolventSum (Finset.univ : Finset (Freq n)) lambda
        (spectralLambda (n := n)) (fun q => spectralWeight D q V) := by
  rw [D.dissipativeSkewPair.dualEnergyAtMass_eq_hMinusEnergy hlambda V]
  change re ⟪V, (D.dissipativeSkewPair.hEquiv hlambda).symm V⟫_ℂ = _
  rw [P.hInverse_eq_sum_modes hlambda]
  unfold SpectralWindow.resolventSum
  rw [inner_sum, map_sum]
  apply Finset.sum_congr rfl
  intro q hq
  exact P.re_inner_inv_modeOperator lambda q V



/-- The square of the reversible inverse on one physical mode. -/
theorem hInverse_twice_modeOperator (P : TranslationPeriod D n) {lambda : ℝ}
    (hlambda : 0 < lambda) (q : Freq n) (V : D.H) :
    (D.dissipativeSkewPair.hEquiv hlambda).symm
      ((D.dissipativeSkewPair.hEquiv hlambda).symm (modeOperator D q V)) =
      (((lambda + spectralLambda q : ℝ) : ℂ) ^ 2)⁻¹ • modeOperator D q V := by
  rw [P.hInverse_modeOperator hlambda, map_smul, P.hInverse_modeOperator hlambda,
    smul_smul, ← mul_inv, ← pow_two]

/-- The squared-resolvent expansion of an arbitrary physical observable. -/
theorem hInverse_twice_eq_sum_modes (P : TranslationPeriod D n) {lambda : ℝ}
    (hlambda : 0 < lambda) (V : D.H) :
    (D.dissipativeSkewPair.hEquiv hlambda).symm
      ((D.dissipativeSkewPair.hEquiv hlambda).symm V) =
      ∑ q : Freq n, (((lambda + spectralLambda q : ℝ) : ℂ) ^ 2)⁻¹ •
        modeOperator D q V := by
  calc
    _ = (D.dissipativeSkewPair.hEquiv hlambda).symm
        ((D.dissipativeSkewPair.hEquiv hlambda).symm
          (∑ q : Freq n, modeOperator D q V)) := by rw [sum_modeOperator]
    _ = ∑ q : Freq n, (D.dissipativeSkewPair.hEquiv hlambda).symm
        ((D.dissipativeSkewPair.hEquiv hlambda).symm (modeOperator D q V)) := by
      rw [map_sum, map_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      exact P.hInverse_twice_modeOperator hlambda q V

lemma re_inner_inv_sq_modeOperator (P : TranslationPeriod D n) (lambda : ℝ)
    (q : Freq n) (V : D.H) :
    re ⟪V, (((lambda + spectralLambda q : ℝ) : ℂ) ^ 2)⁻¹ •
      modeOperator D q V⟫_ℂ =
      spectralWeight D q V / (lambda + spectralLambda q) ^ 2 := by
  have hc : (((lambda + spectralLambda q : ℝ) : ℂ) ^ 2)⁻¹ =
      (((lambda + spectralLambda q) ^ 2 : ℝ)⁻¹ : ℂ) := by
    norm_cast
  rw [inner_smul_right, hc, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, RCLike.re_eq_complex_re]
  have hw := P.inner_modeOperator q V
  simp only [RCLike.re_eq_complex_re] at hw
  rw [hw, div_eq_mul_inv, mul_comm]

/-- The squared resolvent norm is the second inverse-frequency spectral moment. -/
theorem norm_hInverse_sq_eq_sum_modes (P : TranslationPeriod D n) {lambda : ℝ}
    (hlambda : 0 < lambda) (V : D.H) :
    ‖(D.dissipativeSkewPair.hEquiv hlambda).symm V‖ ^ 2 =
      ∑ q : Freq n, spectralWeight D q V / (lambda + spectralLambda q) ^ 2 := by
  calc
    _ = re ⟪(D.dissipativeSkewPair.hEquiv hlambda).symm V,
        (D.dissipativeSkewPair.hEquiv hlambda).symm V⟫_ℂ :=
      (inner_self_eq_norm_sq _).symm
    _ = re ⟪V, (D.dissipativeSkewPair.hEquiv hlambda).symm
        ((D.dissipativeSkewPair.hEquiv hlambda).symm V)⟫_ℂ :=
      (D.dissipativeSkewPair.re_inner_hInverse_symm hlambda V
        ((D.dissipativeSkewPair.hEquiv hlambda).symm V)).symm
    _ = _ := by
      rw [P.hInverse_twice_eq_sum_modes hlambda, inner_sum, map_sum]
      apply Finset.sum_congr rfl
      intro q hq
      exact P.re_inner_inv_sq_modeOperator lambda q V

/-- **Actual mass derivative through the physical Fourier spectral weights.** -/
theorem deriv_dualEnergyAtMass_eq_physical_sum (P : TranslationPeriod D n)
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    deriv (fun mu : ℝ => D.dissipativeSkewPair.dualEnergyAtMass V mu) lambda =
      -∑ q : Freq n, spectralWeight D q V / (lambda + spectralLambda q) ^ 2 := by
  rw [D.dissipativeSkewPair.deriv_dualEnergyAtMass hlambda V,
    P.norm_hInverse_sq_eq_sum_modes hlambda]



/-- The same construction discharges the original module's `hspectral`
premise, stated directly for `hMinusEnergy`. -/
theorem hMinusEnergy_eq_physical_resolventSum (P : TranslationPeriod D n)
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.dissipativeSkewPair.hMinusEnergy hlambda V =
      SpectralWindow.resolventSum (Finset.univ : Finset (Freq n)) lambda
        (spectralLambda (n := n)) (fun q => spectralWeight D q V) := by
  rw [← D.dissipativeSkewPair.dualEnergyAtMass_eq_hMinusEnergy hlambda V]
  exact P.dualEnergyAtMass_eq_physical_resolventSum hlambda V

/-- Any genuine low-frequency mass window gives a lower bound for the actual
reversible dual energy; no spectral representation premise remains. -/
theorem inv_mul_bandMass_le_hMinusEnergy (P : TranslationPeriod D n)
    {lambda kappa : ℝ} (hlambda : 0 < lambda) (hkappa : 0 ≤ kappa)
    (S : Finset (Freq n))
    (hband : ∀ q ∈ S, spectralLambda q ≤ kappa * lambda) (V : D.H) :
    ((1 + kappa) * lambda)⁻¹ * (∑ q ∈ S, spectralWeight D q V) ≤
      D.dissipativeSkewPair.hMinusEnergy hlambda V := by
  rw [P.hMinusEnergy_eq_physical_resolventSum hlambda]
  exact SpectralWindow.inv_mul_bandMass_le_resolventSum S Finset.univ
    (Finset.subset_univ S) hlambda hkappa spectralLambda
    (fun q => spectralWeight D q V)
    (fun q hq => spectralLambda_nonneg q)
    (fun q hq => spectralWeight_nonneg D q V) hband

/-- **Actual nonreversible response from a physical Fourier mass window.**
The band/cumulative/inverse-moment, scale and dual-skew estimates are all
explicit remaining inputs.  The spectral representation itself is proved and
is not an argument to this theorem. -/
theorem sqrt_log_le_massiveResponse_of_physicalWindow (P : TranslationPeriod D n)
    {lambda : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    (i : Axis) (S : Finset (Freq n)) {kappa c C C' K : ℝ}
    (hkappa : 0 ≤ kappa) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hband : ∀ q ∈ S, spectralLambda q ≤ kappa * lambda)
    (hlow : c * Real.log lambda⁻¹ * lambda ≤ ∑ q ∈ S, spectralWeight D q (D.phi i))
    (hcumulative : (∑ q ∈ Finset.univ.filter
        (fun q : Freq n => spectralLambda q ≤ lambda), spectralWeight D q (D.phi i)) ≤
      C * Real.log lambda⁻¹ * lambda)
    (hinverse : (∑ q ∈ Finset.univ.filter
        (fun q : Freq n => ¬ spectralLambda q ≤ lambda),
        spectralWeight D q (D.phi i) / spectralLambda q) ≤
      C' * Real.log lambda⁻¹)
    (hscale1 : 1 ≤ (c / (1 + kappa)) * Real.log lambda⁻¹)
    (hskew : D.dissipativeSkewPair.dualSkewEnergy hlambda (D.phi i) ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i))) :
    (2 * Real.sqrt (c / (1 + kappa)) / (1 + K)) *
      Real.sqrt (Real.log lambda⁻¹) ≤ D.massiveResponse hlambda (D.phi i) := by
  exact D.sqrt_log_le_massiveResponse_of_spectralWindow hlambda hlambda1 i S
    Finset.univ (Finset.subset_univ S) hkappa hc hK spectralLambda
    (fun q => spectralWeight D q (D.phi i))
    (fun q hq => spectralLambda_nonneg q)
    (fun q hq => spectralWeight_nonneg D q (D.phi i)) hband hlow hcumulative
    hinverse (P.hMinusEnergy_eq_physical_resolventSum hlambda (D.phi i))
    hscale1 hskew

end TranslationPeriod

open TranslationPeriod

/-- Concrete full-plane lifted-law spectral representation.  The model is a
 stationary probability law on `Environment`, not an abstract stationary
 input and not an asserted full-plane Gibbs limit. -/
theorem finiteVolume_hMinusEnergy_eq_resolventSum {n : ℕ} [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda)
    (V : (finiteVolumeStationaryModel n).H) :
    (finiteVolumeStationaryModel n).dissipativeSkewPair.hMinusEnergy hlambda V =
      SpectralWindow.resolventSum (Finset.univ : Finset (Freq n)) lambda
        (spectralLambda (n := n))
        (fun q => spectralWeight (finiteVolumeStationaryModel n) q V) :=
  finiteVolumeTranslationPeriod.hMinusEnergy_eq_physical_resolventSum hlambda V

/-- Concrete full-plane lifted-law second inverse-frequency spectral moment. -/
theorem finiteVolume_deriv_dualEnergyAtMass {n : ℕ} [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda)
    (V : (finiteVolumeStationaryModel n).H) :
    deriv (fun mu : ℝ =>
      (finiteVolumeStationaryModel n).dissipativeSkewPair.dualEnergyAtMass V mu)
      lambda = -∑ q : Freq n,
        spectralWeight (finiteVolumeStationaryModel n) q V /
          (lambda + spectralLambda q) ^ 2 :=
  finiteVolumeTranslationPeriod.deriv_dualEnergyAtMass_eq_physical_sum hlambda V



/-- Concrete actual nonreversible response bound for the lifted full-plane
stationary law.  Every unresolved physical mass-window/dual-skew estimate is
visible; this is not a weak-limit or full-plane Gibbs theorem. -/
theorem finiteVolume_sqrt_log_le_massiveResponse_of_physicalWindow
    {n : ℕ} [NeZero n] {lambda : ℝ} (hlambda : 0 < lambda)
    (hlambda1 : lambda ≤ 1) (i : Axis) (S : Finset (Freq n))
    {kappa c C C' K : ℝ} (hkappa : 0 ≤ kappa) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hband : ∀ q ∈ S, spectralLambda q ≤ kappa * lambda)
    (hlow : c * Real.log lambda⁻¹ * lambda ≤ ∑ q ∈ S,
      spectralWeight (finiteVolumeStationaryModel n) q
        ((finiteVolumeStationaryModel n).phi i))
    (hcumulative : (∑ q ∈ Finset.univ.filter
        (fun q : Freq n => spectralLambda q ≤ lambda),
        spectralWeight (finiteVolumeStationaryModel n) q
          ((finiteVolumeStationaryModel n).phi i)) ≤
      C * Real.log lambda⁻¹ * lambda)
    (hinverse : (∑ q ∈ Finset.univ.filter
        (fun q : Freq n => ¬ spectralLambda q ≤ lambda),
        spectralWeight (finiteVolumeStationaryModel n) q
          ((finiteVolumeStationaryModel n).phi i) / spectralLambda q) ≤
      C' * Real.log lambda⁻¹)
    (hscale1 : 1 ≤ (c / (1 + kappa)) * Real.log lambda⁻¹)
    (hskew : (finiteVolumeStationaryModel n).dissipativeSkewPair.dualSkewEnergy
        hlambda ((finiteVolumeStationaryModel n).phi i) ≤
      K * (finiteVolumeStationaryModel n).dissipativeSkewPair.hMinusEnergy
        hlambda ((finiteVolumeStationaryModel n).phi i) *
        Real.sqrt ((finiteVolumeStationaryModel n).dissipativeSkewPair.hMinusEnergy
          hlambda ((finiteVolumeStationaryModel n).phi i))) :
    (2 * Real.sqrt (c / (1 + kappa)) / (1 + K)) *
      Real.sqrt (Real.log lambda⁻¹) ≤
      (finiteVolumeStationaryModel n).massiveResponse hlambda
        ((finiteVolumeStationaryModel n).phi i) :=
  finiteVolumeTranslationPeriod.sqrt_log_le_massiveResponse_of_physicalWindow
    hlambda hlambda1 i S hkappa hc hK hband hlow hcumulative hinverse hscale1 hskew


end
end SquareIce.Analysis.PeriodicPhysicalSpectral
