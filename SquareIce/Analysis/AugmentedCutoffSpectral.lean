import SquareIce.Analysis.PeriodicPhysicalSpectral
import SquareIce.Components.SaturatedActualPhaseReconstruction
import SquareIce.Components.PhysicalCutoffZeroMode

/-!
# Periodic spectral resolution on the checkerboard-augmented physical law

This is the augmented-action counterpart of `PeriodicPhysicalSpectral`.  The
Hilbert space is literally `L² (D.π.prod phaseLaw)`, and translations are the
checkerboard action `PhaseAugmented.translateLp`.  A finite period gives an
orthogonal mode resolution with the zero mode retained.  Evaluation at zero
identifies the translated observable of an actual bounded covariant component
field with its value at the translated face.

The construction is periodic and does not construct the nonperiodic full-plane
spectral measure.  The application to `dyadicPhaseField` concerns one saturated
dyadic band, not the cumulative, multiplicity-free cutoff `h_{≤L}`.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.Analysis.AugmentedCutoffSpectral

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.ComponentBandBridge
open SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod

noncomputable section

/-- The actual augmented physical Hilbert space. -/
noncomputable abbrev H (D : StationaryModel) := Lp ℂ 2 (PhaseAugmented.law D)

/-- A coordinate period for the literal augmented translation representation. -/
structure TranslationPeriod (D : StationaryModel) (n : ℕ) [NeZero n] : Prop where
  apply : ∀ z : Lattice, vertexMod n z = 0 → ∀ V : H D,
    PhaseAugmented.translateLp D 2 z V = V

private lemma translateLp_apply_translateLp (D : StationaryModel)
    (z w : Lattice) (V : H D) :
    PhaseAugmented.translateLp D 2 z (PhaseAugmented.translateLp D 2 w V) =
      PhaseAugmented.translateLp D 2 (z + w) V := by
  rw [add_comm, PhaseAugmented.translateLp_add]

private lemma translateLp_apply_neg (D : StationaryModel) (z : Lattice) (V : H D) :
    PhaseAugmented.translateLp D 2 z (PhaseAugmented.translateLp D 2 (-z) V) = V := by
  rw [translateLp_apply_translateLp, add_neg_cancel, PhaseAugmented.translateLp_zero]

private lemma translateLp_surjective (D : StationaryModel) (z : Lattice) :
    Function.Surjective (PhaseAugmented.translateLp D 2 z) := by
  intro V
  exact ⟨PhaseAugmented.translateLp D 2 (-z) V, translateLp_apply_neg D z V⟩

/-- The augmented translation as a unitary equivalence. -/
private noncomputable def translateUnitary (D : StationaryModel) (z : Lattice) :
    H D ≃ₗᵢ[ℂ] H D :=
  LinearIsometryEquiv.ofSurjective (PhaseAugmented.translateLp D 2 z)
    (translateLp_surjective D z)

private lemma adjoint_translateLp (D : StationaryModel) (z : Lattice) :
    (PhaseAugmented.translateLp D 2 z).toContinuousLinearMap† =
      (PhaseAugmented.translateLp D 2 (-z)).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro V
  have h := congrArg (fun T : H D →L[ℂ] H D => T V)
    (translateUnitary D z).adjoint_eq_symm
  have hsymm : (translateUnitary D z).symm V =
      PhaseAugmented.translateLp D 2 (-z) V := by
    apply (translateUnitary D z).injective
    rw [(translateUnitary D z).apply_symm_apply]
    symm
    exact translateLp_apply_neg D z V
  change (((PhaseAugmented.translateLp D 2 z).toContinuousLinearMap)†) V =
    PhaseAugmented.translateLp D 2 (-z) V
  rw [← hsymm]
  exact h

namespace TranslationPeriod

variable {D : StationaryModel} {n : ℕ} [NeZero n]

private lemma translateLp_eq_of_vertexMod_eq (P : TranslationPeriod D n)
    {x y : Lattice} (hxy : vertexMod n x = vertexMod n y) (V : H D) :
    PhaseAugmented.translateLp D 2 x V = PhaseAugmented.translateLp D 2 y V := by
  have hp := P.apply (x - y) (by rw [vertexMod_sub, hxy, sub_self])
    (PhaseAugmented.translateLp D 2 y V)
  rw [translateLp_apply_translateLp, sub_add_cancel] at hp
  exact hp

private lemma translateLp_point_add (P : TranslationPeriod D n) (b : Lattice)
    (a : Freq n) (V : H D) :
    PhaseAugmented.translateLp D 2 b
        (PhaseAugmented.translateLp D 2 (point a) V) =
      PhaseAugmented.translateLp D 2 (point (vertexMod n b + a)) V := by
  rw [translateLp_apply_translateLp]
  apply P.translateLp_eq_of_vertexMod_eq
  rw [vertexMod_add, vertexMod_point, vertexMod_point]

/-- The finite Fourier projection for the actual augmented action. -/
noncomputable def modeOperator (D : StationaryModel) (q : Freq n) : H D →L[ℂ] H D :=
  ((n : ℂ) * (n : ℂ))⁻¹ • ∑ a : Freq n,
    frequencyCharacter q (-a) •
      (PhaseAugmented.translateLp D 2 (point a)).toContinuousLinearMap

@[simp] lemma modeOperator_apply (D : StationaryModel) (q : Freq n) (V : H D) :
    modeOperator D q V = ((n : ℂ) * (n : ℂ))⁻¹ •
      ∑ a : Freq n, frequencyCharacter q (-a) •
        PhaseAugmented.translateLp D 2 (point a) V := by
  simp [modeOperator]

/-- Every residue translation is scalar on its augmented Fourier mode. -/
theorem translateLp_modeOperator (P : TranslationPeriod D n) (b : Lattice)
    (q : Freq n) (V : H D) :
    PhaseAugmented.translateLp D 2 b (modeOperator D q V) =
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
        PhaseAugmented.translateLp D 2 (point (m + a)) V) =
      frequencyCharacter q m • ∑ a : Freq n,
        frequencyCharacter q (-a) • PhaseAugmented.translateLp D 2 (point a) V := by
    rw [Finset.smul_sum]
    apply Fintype.sum_equiv (Equiv.addLeft m)
    intro a
    change frequencyCharacter q (-a) •
        PhaseAugmented.translateLp D 2 (point (m + a)) V =
      frequencyCharacter q m • (frequencyCharacter q (-(m + a)) •
        PhaseAugmented.translateLp D 2 (point (m + a)) V)
    rw [← mul_smul, hchar]
  rw [modeOperator_apply, map_smul, map_sum]
  simp_rw [map_smul, P.translateLp_point_add b]
  change ((n : ℂ) * (n : ℂ))⁻¹ •
      (∑ a : Freq n, frequencyCharacter q (-a) •
        PhaseAugmented.translateLp D 2 (point (m + a)) V) =
    frequencyCharacter q m • ((n : ℂ) * (n : ℂ))⁻¹ •
      ∑ a : Freq n, frequencyCharacter q (-a) •
        PhaseAugmented.translateLp D 2 (point a) V
  rw [hsum, smul_smul, smul_smul, mul_comm]

private lemma translateLp_neg_point (P : TranslationPeriod D n)
    (a : Freq n) (V : H D) :
    PhaseAugmented.translateLp D 2 (-point a) V =
      PhaseAugmented.translateLp D 2 (point (-a)) V := by
  apply P.translateLp_eq_of_vertexMod_eq
  apply Prod.ext <;> simp [vertexMod, point]

/-- The augmented mode projections are self-adjoint. -/
theorem isSelfAdjoint_modeOperator (P : TranslationPeriod D n) (q : Freq n) :
    IsSelfAdjoint (modeOperator D q) := by
  rw [IsSelfAdjoint]
  change (modeOperator D q)† = modeOperator D q
  apply ContinuousLinearMap.ext
  intro V
  have hconj (a : Freq n) :
      conj (frequencyCharacter q (-a)) = frequencyCharacter q a := by
    rw [← frequencyCharacter_neg, neg_neg]
  simp only [modeOperator, map_smulₛₗ _, map_sum, adjoint_translateLp,
    map_inv₀, map_mul, Complex.conj_natCast, hconj, smul_apply, sum_apply]
  apply congrArg (((n : ℂ) * (n : ℂ))⁻¹ • ·)
  apply Fintype.sum_equiv (Equiv.neg (Freq n))
  intro a
  simp only [Equiv.neg_apply, neg_neg]
  change frequencyCharacter q a • PhaseAugmented.translateLp D 2 (-point a) V =
    frequencyCharacter q a • PhaseAugmented.translateLp D 2 (point (-a)) V
  rw [P.translateLp_neg_point]

/-- The augmented mode operators are idempotent. -/
theorem modeOperator_modeOperator (P : TranslationPeriod D n) (q : Freq n)
    (V : H D) : modeOperator D q (modeOperator D q V) = modeOperator D q V := by
  rw [modeOperator_apply]
  simp_rw [P.translateLp_modeOperator, vertexMod_point]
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

/-- The nonnegative spectral weight, including at `q = 0`. -/
def spectralWeight (D : StationaryModel) (q : Freq n) (V : H D) : ℝ :=
  ‖modeOperator D q V‖ ^ 2

@[simp] lemma spectralWeight_nonneg (D : StationaryModel) (q : Freq n) (V : H D) :
    0 ≤ spectralWeight D q V := sq_nonneg _

/-- The exact zero-frequency atom; it is not discarded or assumed to vanish. -/
def zeroAtom (D : StationaryModel) (n : ℕ) [NeZero n] (V : H D) : ℝ :=
  spectralWeight D (0 : Freq n) V

@[simp] lemma zeroAtom_nonneg (D : StationaryModel) (n : ℕ) [NeZero n] (V : H D) :
    0 ≤ zeroAtom D n V := spectralWeight_nonneg D 0 V

/-- Pairing with a mode is its spectral weight. -/
theorem inner_modeOperator (P : TranslationPeriod D n) (q : Freq n) (V : H D) :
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

/-- The augmented mode operators resolve the identity on the whole physical
augmented `L²` space. -/
theorem sum_modeOperator (D : StationaryModel) (V : H D) :
    (∑ q : Freq n, modeOperator D q V) = V := by
  simp only [modeOperator_apply, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_frequencyCharacter]
  simp only [neg_eq_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, point, Prod.fst_zero, Prod.snd_zero, ZMod.val_zero,
    Nat.cast_zero, Prod.mk_zero_zero, PhaseAugmented.translateLp_zero]
  have hn : ((n : ℂ) * (n : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))
      (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Parseval for the periodic augmented physical spectrum. -/
theorem sum_spectralWeight (P : TranslationPeriod D n) (V : H D) :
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

/-- Removing the zero atom gives exactly the nonconstant spectral mass. -/
theorem sum_spectralWeight_sub_zeroAtom (P : TranslationPeriod D n) (V : H D) :
    (∑ q ∈ (Finset.univ : Finset (Freq n)).filter (fun q => q ≠ 0),
      spectralWeight D q V) = ‖V‖ ^ 2 - zeroAtom D n V := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Freq n)) (fun q => q = 0)
    (fun q => spectralWeight D q V)
  have hz : (∑ q ∈ Finset.univ.filter (fun q : Freq n => q = 0),
      spectralWeight D q V) = zeroAtom D n V := by simp [zeroAtom, Finset.filter_eq']
  rw [hz, P.sum_spectralWeight] at hsplit
  rw [show (Finset.univ.filter (fun q : Freq n => q ≠ 0)) =
    Finset.univ.filter (fun q : Freq n => ¬ q = 0) by rfl]
  linarith

end TranslationPeriod

open TranslationPeriod

/-- Evaluation at the origin of a bounded covariant physical face field. -/
noncomputable def fieldObservable (D : StationaryModel)
    (F : SaturatedActualPhase.BoundedCovariantPhaseFaceField) : H D := by
  let f : PhaseAugmented.Ω → ℂ := fun a => (F.toFun a.2 a.1 0 : ℂ)
  have hfmeas : Measurable f := by
    classical
    have hsplit : f = fun a => if a.2 = 0 then
        (F.toFun 0 a.1 0 : ℂ) else (F.toFun 1 a.1 0 : ℂ) := by
      funext a
      rcases phase_anchor_eq_zero_or_one a.2 with hσ | hσ <;> simp [f, hσ]
    rw [hsplit]
    apply Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    · exact Complex.continuous_ofReal.measurable.comp
        ((F.measurable_toFun 0 0).comp measurable_fst)
    · exact Complex.continuous_ofReal.measurable.comp
        ((F.measurable_toFun 1 0).comp measurable_fst)
  have hf : MemLp f 2 (PhaseAugmented.law D) :=
    MemLp.of_bound hfmeas.aestronglyMeasurable F.bound (ae_of_all _ fun a => by
      change ‖(F.toFun a.2 a.1 (0 : Lattice) : ℂ)‖ ≤ F.bound
      simpa only [Complex.norm_real] using F.norm_le a.2 a.1 0)
  exact hf.toLp f

private lemma coeFn_fieldObservable (D : StationaryModel)
    (F : SaturatedActualPhase.BoundedCovariantPhaseFaceField) :
    fieldObservable D F =ᵐ[PhaseAugmented.law D]
      fun a => (F.toFun a.2 a.1 0 : ℂ) := by
  unfold fieldObservable
  apply MemLp.coeFn_toLp

/-- Augmented translation of the origin observable is exactly evaluation at
the translated face, including odd translations and their phase change. -/
theorem translateLp_fieldObservable (D : StationaryModel)
    (F : SaturatedActualPhase.BoundedCovariantPhaseFaceField) (z : Lattice) :
    PhaseAugmented.translateLp D 2 z (fieldObservable D F) =ᵐ[PhaseAugmented.law D]
      fun a => (F.toFun a.2 a.1 z : ℂ) := by
  filter_upwards [PhaseAugmented.coeFn_translateLp D 2 z (fieldObservable D F),
    PhaseAugmented.ae_comp (PhaseAugmented.measurePreserving_augTranslate D z)
      (coeFn_fieldObservable D F)] with a htrans hfield
  rw [htrans, hfield]
  simpa using congrArg Complex.ofReal (SaturatedActualPhase.augmented_covariant F z 0 a)

/-- Spectral weights of an actual saturated dyadic component field.  The
finiteness premise is the existing common-AE input, and the saturation-induced
component multiplicity is deliberately unchanged. -/
def dyadicSpectralWeight (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {n N : ℕ} [NeZero N] (q : Freq N) : ℝ :=
  spectralWeight D q (fieldObservable D
    (SaturatedActualPhase.Fields.dyadicPhaseField D hfinite n))

/-- Parseval for the actual saturated dyadic field under a supplied period. -/
theorem dyadic_sum_spectralWeight (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {n N : ℕ} [NeZero N] (P : TranslationPeriod D N) :
    (∑ q : Freq N, dyadicSpectralWeight D hfinite (n := n) q) =
      ‖fieldObservable D (SaturatedActualPhase.Fields.dyadicPhaseField D hfinite n)‖ ^ 2 :=
  P.sum_spectralWeight _

end
end SquareIce.Analysis.AugmentedCutoffSpectral

namespace SquareIce.Analysis.AugmentedCutoffSpectral

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.ComponentBandBridge
open SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod
open SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod
open scoped BigOperators ComplexConjugate InnerProduct

noncomputable section

/-- An even coordinate period forces the checkerboard increment to vanish. -/
lemma evenFace_of_vertexMod_eq_zero_of_even {n : ℕ} (hn : Even n)
    {z : Lattice} (hz : vertexMod n z = 0) : EvenFace z := by
  have hz1 : (z.1 : ZMod n) = 0 := congrArg Prod.fst hz
  have hz2 : (z.2 : ZMod n) = 0 := congrArg Prod.snd hz
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.1 n).mp hz1
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.2 n).mp hz2
  obtain ⟨k, hk⟩ := hn
  refine ⟨k * (a + b), ?_⟩
  change z.1 + z.2 = k * (a + b) + k * (a + b)
  rw [ha, hb, hk]
  push_cast
  ring

/-- Every even-period lifted finite-volume law gives a concrete period for the
literal checkerboard-augmented representation. -/
theorem finiteVolumeTranslationPeriod_of_even {n : ℕ} [NeZero n] (hn : Even n) :
    TranslationPeriod (finiteVolumeStationaryModel n) n where
  apply z hz V := by
    let D := finiteVolumeStationaryModel n
    have hp : PhaseAugmented.phaseIncrement z = 0 :=
      ComponentBandBridge.phaseIncrement_eq_zero_of_even
        (evenFace_of_vertexMod_eq_zero_of_even hn hz)
    have hbase : ∀ᵐ a ∂PhaseAugmented.law D, translate z a.1 = a.1 := by
      exact MeasureTheory.Measure.quasiMeasurePreserving_fst.ae
        (PeriodicPhysicalSpectral.translate_ae_of_vertexMod_eq_zero hz)
    apply Lp.ext
    filter_upwards [PhaseAugmented.coeFn_translateLp D 2 z V, hbase] with a hV ha
    have haug : PhaseAugmented.augTranslate z a = a := by
      apply Prod.ext
      · exact ha
      · change PhaseAugmented.phaseIncrement z + a.2 = a.2
        rw [hp, zero_add]
    rw [hV, haug]

/-- The physical half-angle square associated with one lattice direction. -/
def spectralSinSq {n : ℕ} [NeZero n] (q : Freq n) (i : Axis) : ℝ :=
  (1 - re (frequencyCharacter q (vertexMod n (InfiniteVolume.step i)))) / 2

lemma spectralSinSq_nonneg {n : ℕ} [NeZero n] (q : Freq n) (i : Axis) :
    0 ≤ spectralSinSq q i := by
  have h := Complex.re_le_norm
    (frequencyCharacter q (vertexMod n (InfiniteVolume.step i)))
  rw [norm_frequencyCharacter] at h
  dsimp only [spectralSinSq]
  simp only [RCLike.re_eq_complex_re]
  linarith

/-- The two half-angle coefficients sum to half the nearest-neighbour
Laplacian eigenvalue. -/
lemma spectralLambda_eq_two_mul_sum {n : ℕ} [NeZero n] (q : Freq n) :
    spectralLambda q = 2 * (spectralSinSq q 0 + spectralSinSq q 1) := by
  unfold spectralLambda spectralSinSq
  ring

private lemma unit_re_eq_one_imp_eq_one {z : ℂ} (hz : ‖z‖ = 1)
    (hre : re z = 1) : z = 1 := by
  have hsquare := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at hsquare
  have him : z.im = 0 := by
    simp only [RCLike.re_eq_complex_re] at hre
    nlinarith [hsquare]
  apply Complex.ext
  · simpa using hre
  · simpa using him

/-- Only the zero frequency has zero nearest-neighbour Laplacian eigenvalue. -/
theorem spectralLambda_eq_zero_iff {n : ℕ} [NeZero n] (q : Freq n) :
    spectralLambda q = 0 ↔ q = 0 := by
  constructor
  · intro hq
    have h0 : spectralSinSq q 0 = 0 := by
      have h1 := spectralSinSq_nonneg q 1
      rw [spectralLambda_eq_two_mul_sum] at hq
      have h0' := spectralSinSq_nonneg q 0
      nlinarith
    have h1 : spectralSinSq q 1 = 0 := by
      have h0' := spectralSinSq_nonneg q 0
      rw [spectralLambda_eq_two_mul_sum] at hq
      have h1' := spectralSinSq_nonneg q 1
      nlinarith
    have hc0 : frequencyCharacter q (vertexMod n (InfiniteVolume.step 0)) = 1 := by
      apply unit_re_eq_one_imp_eq_one (norm_frequencyCharacter _ _)
      unfold spectralSinSq at h0
      simp only [RCLike.re_eq_complex_re] at h0 ⊢
      linarith
    have hc1 : frequencyCharacter q (vertexMod n (InfiniteVolume.step 1)) = 1 := by
      apply unit_re_eq_one_imp_eq_one (norm_frequencyCharacter _ _)
      unfold spectralSinSq at h1
      simp only [RCLike.re_eq_complex_re] at h1 ⊢
      linarith
    have hq0 : q.1 = 0 := by
      apply ZMod.injective_stdAddChar (N := n)
      simpa [frequencyCharacter, vertexMod, InfiniteVolume.step] using hc0
    have hq1 : q.2 = 0 := by
      apply ZMod.injective_stdAddChar (N := n)
      simpa [frequencyCharacter, vertexMod, InfiniteVolume.step] using hc1
    exact Prod.ext hq0 hq1
  · rintro rfl
    simp [spectralLambda, frequencyCharacter]

/-- Degenerate physical frequencies are exactly the zero frequency. -/
theorem degenerateModes_eq_singleton {n : ℕ} [NeZero n] :
    SquareIce.Transverse.degenerateModes (Finset.univ : Finset (Freq n))
      (spectralSinSq · 0) (spectralSinSq · 1) = {0} := by
  classical
  ext q
  simp only [SquareIce.Transverse.degenerateModes, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hq
    apply (spectralLambda_eq_zero_iff q).mp
    rw [spectralLambda_eq_two_mul_sum]
    rw [hq]
    ring
  · rintro rfl
    have hchar (a : Freq n) : frequencyCharacter (0 : Freq n) a = 1 := by
      simp [frequencyCharacter]
    simp [spectralSinSq, hchar]

/-- The finite physical spectral energy of an augmented observable. -/
def spectralEnergy {n : ℕ} [NeZero n] (D : StationaryModel) (V : H D) : ℝ :=
  SquareIce.Transverse.energySum Finset.univ (spectralSinSq · 0)
    (spectralSinSq · 1) (fun q : Freq n => spectralWeight D q V)

/-- The finite physical first-difference spectral mass. -/
def spectralGradientMass {n : ℕ} [NeZero n] (D : StationaryModel) (V : H D) : ℝ :=
  SquareIce.Transverse.gradientMassSum Finset.univ (spectralSinSq · 0)
    (spectralSinSq · 1) (fun q : Freq n => spectralWeight D q V)

/-- Degenerate spectral mass is precisely the retained zero atom. -/
theorem degenerateMass_eq_zeroAtom {n : ℕ} [NeZero n]
    (D : StationaryModel) (V : H D) :
    SquareIce.Transverse.degenerateMass Finset.univ (spectralSinSq · 0)
      (spectralSinSq · 1) (fun q : Freq n => spectralWeight D q V) = zeroAtom D n V := by
  unfold SquareIce.Transverse.degenerateMass zeroAtom
  rw [degenerateModes_eq_singleton]
  simp

/-- Total augmented spectral mass is the full physical second moment. -/
theorem massSum_spectralWeight {n : ℕ} [NeZero n]
    (P : TranslationPeriod D n) (V : H D) :
    SquareIce.Transverse.massSum Finset.univ
      (fun q : Freq n => spectralWeight D q V) = ‖V‖ ^ 2 := by
  unfold SquareIce.Transverse.massSum
  exact P.sum_spectralWeight V

/-- The exact zero-mode-aware spectral sandwich for the physical transverse
energy, with all weights supplied by the augmented action itself. -/
theorem spectralEnergy_bounds {n : ℕ} [NeZero n]
    (P : TranslationPeriod D n) (V : H D) :
    4 * (‖V‖ ^ 2 - zeroAtom D n V) - (1 / 2 : ℝ) * spectralGradientMass (n := n) D V ≤
        spectralEnergy (n := n) D V ∧
      spectralEnergy (n := n) D V ≤ 4 * (‖V‖ ^ 2 - zeroAtom D n V) := by
  have h := SquareIce.Transverse.energySum_bounds_with_degenerateMass
    (Finset.univ : Finset (Freq n)) (spectralSinSq · 0) (spectralSinSq · 1)
    (fun q => spectralWeight D q V)
    (fun q _ => spectralWeight_nonneg D q V)
    (fun q _ => spectralSinSq_nonneg q 0)
    (fun q _ => spectralSinSq_nonneg q 1)
  rw [degenerateMass_eq_zeroAtom (n := n) D V,
    massSum_spectralWeight (n := n) P V] at h
  exact h

end
end SquareIce.Analysis.AugmentedCutoffSpectral

namespace SquareIce.Analysis.AugmentedCutoffSpectral

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.ComponentBandBridge
open SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod
open SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod
open scoped BigOperators ComplexConjugate InnerProduct

noncomputable section

/-- Real angles associated with a finite augmented-translation frequency. -/
noncomputable def frequencyAngles {n : ℕ} [NeZero n] (q : Freq n) : ℝ × ℝ :=
  (2 * Real.pi * (q.1.val : ℝ) / (n : ℝ),
    2 * Real.pi * (q.2.val : ℝ) / (n : ℝ))

private lemma one_sub_re_unitExp_div_two (θ : ℝ) :
    (1 - re (SquareIce.Transverse.unitExp θ)) / 2 = Real.sin (θ / 2) ^ 2 := by
  rw [SquareIce.Transverse.unitExp_eq_cos_add_sin]
  simp only [RCLike.re_eq_complex_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, mul_zero, sub_zero, Complex.I_im, mul_one, zero_add]
  rw [SquareIce.Transverse.cos_eq_one_sub_two_sin_sq]
  ring

/-- First-coordinate character/angle normalization for the augmented action. -/
theorem frequencyCharacter_step_zero {n : ℕ} [NeZero n] (q : Freq n) :
    frequencyCharacter q (vertexMod n (InfiniteVolume.step 0)) =
      SquareIce.Transverse.unitExp (frequencyAngles q).1 := by
  unfold frequencyCharacter frequencyAngles SquareIce.Transverse.unitExp
  simp only [InfiniteVolume.step, Matrix.cons_val_zero, vertexMod, Prod.fst,
    Int.cast_one, mul_one, Prod.snd, Int.cast_zero, mul_zero,
    ZMod.stdAddChar_apply, AddChar.map_zero_eq_one, Circle.coe_one, mul_one,
    ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

/-- Second-coordinate character/angle normalization for the augmented action. -/
theorem frequencyCharacter_step_one {n : ℕ} [NeZero n] (q : Freq n) :
    frequencyCharacter q (vertexMod n (InfiniteVolume.step 1)) =
      SquareIce.Transverse.unitExp (frequencyAngles q).2 := by
  unfold frequencyCharacter frequencyAngles SquareIce.Transverse.unitExp
  simp only [InfiniteVolume.step, Matrix.cons_val_one, Matrix.cons_val_zero, vertexMod,
    Prod.fst, Int.cast_zero, mul_zero, ZMod.stdAddChar_apply,
    AddChar.map_zero_eq_one, Circle.coe_one, Prod.snd, Int.cast_one, mul_one,
    ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

/-- The spectral half-angle coefficient is literally `sin²(θ/2)`. -/
theorem spectralSinSq_zero_eq_angle {n : ℕ} [NeZero n] (q : Freq n) :
    spectralSinSq q 0 = Real.sin ((frequencyAngles q).1 / 2) ^ 2 := by
  rw [spectralSinSq, frequencyCharacter_step_zero, one_sub_re_unitExp_div_two]

/-- The second spectral half-angle coefficient is likewise literal. -/
theorem spectralSinSq_one_eq_angle {n : ℕ} [NeZero n] (q : Freq n) :
    spectralSinSq q 1 = Real.sin ((frequencyAngles q).2 / 2) ^ 2 := by
  rw [spectralSinSq, frequencyCharacter_step_one, one_sub_re_unitExp_div_two]

/-- The physical multiplier integrated over the constructed augmented modes. -/
def physicalMultiplierSum {n : ℕ} [NeZero n] (w : Freq n → ℝ) : ℝ :=
  ∑ q : Freq n, SquareIce.Transverse.multiplier
    (frequencyAngles q).1 (frequencyAngles q).2 * w q

/-- The spectral energy is exactly the actual square-ice transverse multiplier
sum, with no replacement weights or surrogate symbol. -/
theorem spectralEnergy_eq_physicalMultiplierSum {n : ℕ} [NeZero n]
    (D : StationaryModel) (V : H D) :
    spectralEnergy (n := n) D V = physicalMultiplierSum
      (fun q : Freq n => spectralWeight D q V) := by
  unfold spectralEnergy SquareIce.Transverse.energySum physicalMultiplierSum
  apply Finset.sum_congr rfl
  intro q hq
  dsimp only
  rw [spectralSinSq_zero_eq_angle, spectralSinSq_one_eq_angle]
  rfl

end
end SquareIce.Analysis.AugmentedCutoffSpectral
