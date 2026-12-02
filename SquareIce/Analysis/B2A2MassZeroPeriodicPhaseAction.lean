import SquareIce.Analysis.B2A2MassZeroAugmentedAction
import SquareIce.Analysis.B2A2MassZeroDuality
import SquareIce.Analysis.AugmentedCutoffSpectral

set_option warningAsError true

/-!
# Nontruncated mass-zero B2A2 multipliers on periodic augmented laws

A finite periodic resolution gives a direct functional-calculus action of every
bounded symbol on the actual checkerboard-augmented `L²` space.  We apply this
to the literal discontinuous mass-zero B2A2 symbol.  The construction uses no
summability of its Fourier kernel and no norm approximation by smooth kernels.

The result is periodic: it does not construct a nonperiodic full-plane action,
and it does not assert that the raw lattice cutoffs converge to the operator.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier.MassZeroPeriodicPhaseAction

noncomputable section

open SquareIce InfiniteVolume MassiveMultiplier Transverse DiscreteMikhlin
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.RowTransferenceL2
open SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedL2
open SquareIce.MassiveMultiplier.StreamGradientAssembly
open SquareIce.MassiveMultiplier.MassZeroAugmentedAction
open SquareIce.MassiveMultiplier.MassZeroDuality
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod

set_option maxHeartbeats 800000

/-- The period-one torus frequency attached to a residue frequency. -/
noncomputable def frequencyTorus {n : ℕ} [NeZero n] (q : Freq n) : TwoTorus :=
  fun i => (((![(q.1.val : ℝ) / (n : ℝ), (q.2.val : ℝ) / (n : ℝ)] i : ℝ)) :
    UnitAddCircle)

/-- Functional calculus of the actual augmented translation representation in
one supplied finite periodic resolution. -/
noncomputable def phaseMultiplier (D : StationaryModel) {n : ℕ} [NeZero n]
    (a : Freq n → ℂ) : H D →L[ℂ] H D :=
  ∑ q : Freq n, a q • modeOperator D q

/-- The literal nontruncated mass-zero B2A2 phase operator. -/
noncomputable def massZeroPhaseMultiplier (D : StationaryModel) {n : ℕ} [NeZero n] :
    H D →L[ℂ] H D :=
  phaseMultiplier (n := n) D (fun q => b2A2SymbolTorus 0 (frequencyTorus q))

/-- Its reversed-conjugate companion, using precisely the raw dual symbol. -/
noncomputable def massZeroAdjointPhaseMultiplier (D : StationaryModel) {n : ℕ} [NeZero n] :
    H D →L[ℂ] H D :=
  phaseMultiplier (n := n) D (fun q => massZeroAdjointB2A2SymbolTorus (frequencyTorus q))

/-- The frequency-reflected mass-zero symbol, as required by the literal
`K (a - n)` row dictionary. -/
noncomputable def massZeroReflectedPhaseMultiplier (D : StationaryModel) {n : ℕ} [NeZero n] :
    H D →L[ℂ] H D :=
  phaseMultiplier (n := n) D (fun q => b2A2SymbolTorus 0 (frequencyTorus (-q)))

/-- Nontruncated southwest B2A2 row: negative face scale, reflected symbol and
its actual diagonal augmented translation. -/
noncomputable def massZeroSouthwestPhaseRow (D : StationaryModel) {n : ℕ} [NeZero n] :
    H D →L[ℂ] H D :=
  -(SquareIce.Stream.faceScale : ℂ) •
    (PhaseAugmented.translateLp D 2 (twoIndexLattice rawStepZeroOne)).toContinuousLinearMap.comp
      (massZeroReflectedPhaseMultiplier (n := n) D)

/-- Nontruncated north B2A2 row: positive face scale, reflected symbol and its
actual north augmented translation. -/
noncomputable def massZeroNorthPhaseRow (D : StationaryModel) {n : ℕ} [NeZero n] :
    H D →L[ℂ] H D :=
  (SquareIce.Stream.faceScale : ℂ) •
    (PhaseAugmented.translateLp D 2 (twoIndexLattice rawStepOneB2A2)).toContinuousLinearMap.comp
      (massZeroReflectedPhaseMultiplier (n := n) D)


private lemma frequencyCharacter_swap {n : ℕ} [NeZero n] (q a : Freq n) :
    frequencyCharacter q a = frequencyCharacter a q := by
  unfold frequencyCharacter
  ring_nf

private lemma frequencyCharacter_add_left {n : ℕ} [NeZero n] (q r a : Freq n) :
    frequencyCharacter (q + r) a = frequencyCharacter q a * frequencyCharacter r a := by
  simp only [frequencyCharacter, Prod.fst_add, Prod.snd_add, add_mul,
    AddChar.map_add_eq_mul]
  ring_nf

private lemma frequencyCharacter_neg_left {n : ℕ} [NeZero n] (q a : Freq n) :
    frequencyCharacter (-q) a = frequencyCharacter q (-a) := by
  simp [frequencyCharacter]

private lemma frequencyCharacter_neg_mul {n : ℕ} [NeZero n] (q r a : Freq n) :
    frequencyCharacter q (-a) * frequencyCharacter r a = frequencyCharacter (r - q) a := by
  rw [← frequencyCharacter_neg_left, ← frequencyCharacter_add_left]
  congr 2
  abel

/-- Distinct finite Fourier projections annihilate one another. -/
theorem modeOperator_modeOperator_eq_zero_of_ne
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n)
    {q r : Freq n} (hqr : q ≠ r) (V : H D) :
    modeOperator D q (modeOperator D r V) = 0 := by
  rw [modeOperator_apply]
  simp_rw [P.translateLp_modeOperator, SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod.vertexMod_point,
    smul_smul, frequencyCharacter_neg_mul]
  have hne : r - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hqr)
  have hsum : (∑ x : Freq n, frequencyCharacter (r - q) x) =
      if r - q = 0 then (n : ℂ) * (n : ℂ) else 0 := by
    calc
      (∑ x : Freq n, frequencyCharacter (r - q) x) =
          ∑ x : Freq n, frequencyCharacter x (r - q) := by
        apply Finset.sum_congr rfl
        intro x _hx
        exact frequencyCharacter_swap _ _
      _ = _ := sum_frequencyCharacter _
  rw [← Finset.sum_smul, hsum, if_neg hne]
  simp

/-- A finite multiplier is scalar on each actual augmented Fourier mode. -/
theorem phaseMultiplier_modeOperator
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n)
    (a : Freq n → ℂ) (q : Freq n) (V : H D) :
    phaseMultiplier D a (modeOperator D q V) = a q • modeOperator D q V := by
  classical
  unfold phaseMultiplier
  simp only [sum_apply, smul_apply]
  rw [Finset.sum_eq_single q]
  · rw [P.modeOperator_modeOperator]
  · intro r _hr hrq
    rw [modeOperator_modeOperator_eq_zero_of_ne D P hrq, smul_zero]
  · simp

/-- Applying a mode projection after a finite multiplier gives the same scalar
 eigenvalue formula. -/
theorem modeOperator_phaseMultiplier
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n)
    (a : Freq n → ℂ) (q : Freq n) (V : H D) :
    modeOperator D q (phaseMultiplier D a V) = a q • modeOperator D q V := by
  classical
  unfold phaseMultiplier
  simp only [map_sum, map_smul, sum_apply,
    smul_apply]
  rw [Finset.sum_eq_single q]
  · rw [P.modeOperator_modeOperator]
  · intro r _hr hrq
    rw [modeOperator_modeOperator_eq_zero_of_ne D P (Ne.symm hrq), smul_zero]
  · simp

/-- Exact spectral-weight formula for a finite multiplier. -/
theorem spectralWeight_phaseMultiplier
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n)
    (a : Freq n → ℂ) (q : Freq n) (V : H D) :
    spectralWeight D q (phaseMultiplier D a V) =
      ‖a q‖ ^ 2 * spectralWeight D q V := by
  unfold spectralWeight
  rw [modeOperator_phaseMultiplier D P, norm_smul, mul_pow]

/-- Pointwise symbol bounds transfer to an observable-level contraction. -/
theorem norm_phaseMultiplier_apply_le
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n)
    (a : Freq n → ℂ) (ha : ∀ q, ‖a q‖ ≤ 1) (V : H D) :
    ‖phaseMultiplier D a V‖ ≤ ‖V‖ := by
  have hsq : ‖phaseMultiplier D a V‖ ^ 2 ≤ ‖V‖ ^ 2 := by
    calc
      ‖phaseMultiplier D a V‖ ^ 2 =
          ∑ q : Freq n, spectralWeight D q (phaseMultiplier D a V) :=
        (P.sum_spectralWeight _).symm
      _ = ∑ q : Freq n, ‖a q‖ ^ 2 * spectralWeight D q V := by
        apply Finset.sum_congr rfl
        intro q _hq
        exact spectralWeight_phaseMultiplier D P a q V
      _ ≤ ∑ q : Freq n, spectralWeight D q V := by
        apply Finset.sum_le_sum
        intro q _hq
        have hq : ‖a q‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg (a q), ha q]
        nlinarith [spectralWeight_nonneg D q V]
      _ = ‖V‖ ^ 2 := P.sum_spectralWeight V
  nlinarith [norm_nonneg (phaseMultiplier D a V), norm_nonneg V]

/-- The finite-multiplier operator norm is at most one for a pointwise
one-bounded symbol. -/
theorem norm_phaseMultiplier_le_one
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n)
    (a : Freq n → ℂ) (ha : ∀ q, ‖a q‖ ≤ 1) :
    ‖phaseMultiplier D a‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro V
  simpa using norm_phaseMultiplier_apply_le D P a ha V

/-- Adjoint is complex conjugation of the literal multiplier values. -/
theorem adjoint_phaseMultiplier
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n)
    (a : Freq n → ℂ) :
    (phaseMultiplier D a).adjoint = phaseMultiplier D (fun q => conj (a q)) := by
  unfold phaseMultiplier
  simp only [map_sum, map_smulₛₗ, (P.isSelfAdjoint_modeOperator _).adjoint_eq]

/-- Mode projections commute with every actual augmented translation. -/
private lemma modeOperator_translateLp_commute
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (q : Freq n) (b : Lattice) (V : H D) :
    modeOperator D q (PhaseAugmented.translateLp D 2 b V) =
      PhaseAugmented.translateLp D 2 b (modeOperator D q V) := by
  simp only [modeOperator_apply, map_smul, map_sum]
  apply congrArg (((n : ℂ) * (n : ℂ))⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro a _ha
  apply congrArg (frequencyCharacter q (-a) • ·)
  calc
    PhaseAugmented.translateLp D 2 (SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod.point a) (PhaseAugmented.translateLp D 2 b V) =
        PhaseAugmented.translateLp D 2 (b + SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod.point a) V :=
      (PhaseAugmented.translateLp_add D 2 b (SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod.point a) V).symm
    _ = PhaseAugmented.translateLp D 2 (SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod.point a + b) V := by rw [add_comm]
    _ = PhaseAugmented.translateLp D 2 b
        (PhaseAugmented.translateLp D 2 (SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod.point a) V) :=
      PhaseAugmented.translateLp_add D 2 (SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod.point a) b V

/-- The nontruncated finite multiplier covaries with the actual phase
translation, with no kernel-series interchange. -/
theorem phaseMultiplier_translateLp
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (a : Freq n → ℂ) (b : Lattice) (V : H D) :
    phaseMultiplier D a (PhaseAugmented.translateLp D 2 b V) =
      PhaseAugmented.translateLp D 2 b (phaseMultiplier D a V) := by
  unfold phaseMultiplier
  simp only [sum_apply, smul_apply,
    map_sum, map_smul, modeOperator_translateLp_commute]

/-- The same covariance in the raw reflected-translation notation. -/
theorem phaseMultiplier_reflectedPhaseTranslate
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (a : Freq n → ℂ) (z : TwoIndex) (V : H D) :
    phaseMultiplier D a (reflectedPhaseTranslate D z V) =
      reflectedPhaseTranslate D z (phaseMultiplier D a V) :=
  phaseMultiplier_translateLp D a _ V

/-- The literal nontruncated mass-zero operator is an `L²` contraction. -/
theorem norm_massZeroPhaseMultiplier_le_one
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n) :
    ‖massZeroPhaseMultiplier (n := n) D‖ ≤ 1 := by
  unfold massZeroPhaseMultiplier
  exact norm_phaseMultiplier_le_one D P _ (fun q => norm_b2A2SymbolTorus_zero_le_one _)

/-- Observable-level mass-zero contraction with no raw-kernel summability
assumption. -/
theorem norm_massZeroPhaseMultiplier_apply_le
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n) (V : H D) :
    ‖massZeroPhaseMultiplier (n := n) D V‖ ≤ ‖V‖ := by
  exact norm_phaseMultiplier_apply_le D P _
    (fun q => norm_b2A2SymbolTorus_zero_le_one _) V


/-- The reflected mass-zero multiplier is again an `L²` contraction. -/
theorem norm_massZeroReflectedPhaseMultiplier_le_one
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n) :
    ‖massZeroReflectedPhaseMultiplier (n := n) D‖ ≤ 1 := by
  unfold massZeroReflectedPhaseMultiplier
  exact norm_phaseMultiplier_le_one D P _ (fun q => norm_b2A2SymbolTorus_zero_le_one _)

/-- Southwest-row contraction with the literal physical face-scale constant. -/
theorem norm_massZeroSouthwestPhaseRow_le
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n) :
    ‖massZeroSouthwestPhaseRow (n := n) D‖ ≤ SquareIce.Stream.faceScale := by
  apply ContinuousLinearMap.opNorm_le_bound _ faceScale_nonneg
  intro V
  unfold massZeroSouthwestPhaseRow
  simp only [smul_apply, ContinuousLinearMap.comp_apply, norm_smul, norm_neg]
  rw [show ‖(PhaseAugmented.translateLp D 2
      (twoIndexLattice rawStepZeroOne)).toContinuousLinearMap
      (massZeroReflectedPhaseMultiplier (n := n) D V)‖ =
    ‖massZeroReflectedPhaseMultiplier (n := n) D V‖ from
    PhaseAugmented.norm_translateLp D 2 _ _]
  calc
    ‖(SquareIce.Stream.faceScale : ℂ)‖ *
        ‖massZeroReflectedPhaseMultiplier (n := n) D V‖ ≤
      ‖(SquareIce.Stream.faceScale : ℂ)‖ * ‖V‖ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa using (massZeroReflectedPhaseMultiplier (n := n) D).le_of_opNorm_le
        (norm_massZeroReflectedPhaseMultiplier_le_one D P) V
    _ = SquareIce.Stream.faceScale * ‖V‖ := by rw [complex_norm_faceScale]

/-- North-row contraction with the same physical face-scale constant. -/
theorem norm_massZeroNorthPhaseRow_le
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n) :
    ‖massZeroNorthPhaseRow (n := n) D‖ ≤ SquareIce.Stream.faceScale := by
  apply ContinuousLinearMap.opNorm_le_bound _ faceScale_nonneg
  intro V
  unfold massZeroNorthPhaseRow
  simp only [smul_apply, ContinuousLinearMap.comp_apply, norm_smul]
  rw [show ‖(PhaseAugmented.translateLp D 2
      (twoIndexLattice rawStepOneB2A2)).toContinuousLinearMap
      (massZeroReflectedPhaseMultiplier (n := n) D V)‖ =
    ‖massZeroReflectedPhaseMultiplier (n := n) D V‖ from
    PhaseAugmented.norm_translateLp D 2 _ _]
  calc
    ‖(SquareIce.Stream.faceScale : ℂ)‖ *
        ‖massZeroReflectedPhaseMultiplier (n := n) D V‖ ≤
      ‖(SquareIce.Stream.faceScale : ℂ)‖ * ‖V‖ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa using (massZeroReflectedPhaseMultiplier (n := n) D).le_of_opNorm_le
        (norm_massZeroReflectedPhaseMultiplier_le_one D P) V
    _ = SquareIce.Stream.faceScale * ‖V‖ := by rw [complex_norm_faceScale]

/-- Exact southwest modal formula.  The reflected symbol and translation
character are precisely those arising from `streamGradientKernelTwo 0 1`. -/
theorem massZeroSouthwestPhaseRow_modeOperator
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n)
    (q : Freq n) (V : H D) :
    massZeroSouthwestPhaseRow (n := n) D (modeOperator D q V) =
      ((-(SquareIce.Stream.faceScale : ℂ)) *
        frequencyCharacter q (vertexMod n (twoIndexLattice rawStepZeroOne)) *
        b2A2SymbolTorus 0 (frequencyTorus (-q))) • modeOperator D q V := by
  unfold massZeroSouthwestPhaseRow massZeroReflectedPhaseMultiplier
  simp only [smul_apply, ContinuousLinearMap.comp_apply]
  rw [phaseMultiplier_modeOperator D P, map_smul]
  change _ • _ • PhaseAugmented.translateLp D 2
    (twoIndexLattice rawStepZeroOne) (modeOperator D q V) = _
  rw [P.translateLp_modeOperator]
  simp only [smul_smul]
  congr 1
  ring

/-- Exact north modal formula, retaining the positive face scale and north
translation character. -/
theorem massZeroNorthPhaseRow_modeOperator
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n)
    (q : Freq n) (V : H D) :
    massZeroNorthPhaseRow (n := n) D (modeOperator D q V) =
      ((SquareIce.Stream.faceScale : ℂ) *
        frequencyCharacter q (vertexMod n (twoIndexLattice rawStepOneB2A2)) *
        b2A2SymbolTorus 0 (frequencyTorus (-q))) • modeOperator D q V := by
  unfold massZeroNorthPhaseRow massZeroReflectedPhaseMultiplier
  simp only [smul_apply, ContinuousLinearMap.comp_apply]
  rw [phaseMultiplier_modeOperator D P, map_smul]
  change _ • _ • PhaseAugmented.translateLp D 2
    (twoIndexLattice rawStepOneB2A2) (modeOperator D q V) = _
  rw [P.translateLp_modeOperator]
  simp only [smul_smul]
  congr 1
  ring

/-- The phase adjoint is exactly the phase action of the raw reversed-conjugate
mass-zero symbol. -/
theorem adjoint_massZeroPhaseMultiplier
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n) :
    (massZeroPhaseMultiplier (n := n) D).adjoint = massZeroAdjointPhaseMultiplier (n := n) D := by
  unfold massZeroPhaseMultiplier massZeroAdjointPhaseMultiplier
  rw [adjoint_phaseMultiplier D P]
  rfl

/-- Exact modal action of the literal nontruncated mass-zero operator. -/
theorem massZeroPhaseMultiplier_modeOperator
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n)
    (q : Freq n) (V : H D) :
    massZeroPhaseMultiplier (n := n) D (modeOperator D q V) =
      b2A2SymbolTorus 0 (frequencyTorus q) • modeOperator D q V := by
  exact phaseMultiplier_modeOperator D P _ q V

/-- The nontruncated operator commutes with every finite cutoff of the literal
southwest mass-zero row.  This is compatibility, not a cutoff-limit claim. -/
theorem massZeroPhaseMultiplier_southwest_cutoff
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (s : Finset TwoIndex) (V : H D) :
    massZeroPhaseMultiplier (n := n) D
        (phaseCutoff D (fun z => streamGradientKernelTwo 0 1 (finTwoArrowEquiv ℤ z)) s V) =
      phaseCutoff D (fun z => streamGradientKernelTwo 0 1 (finTwoArrowEquiv ℤ z)) s
        (massZeroPhaseMultiplier (n := n) D V) := by
  unfold phaseCutoff massZeroPhaseMultiplier
  simp only [sum_apply, smul_apply,
    map_sum, map_smul, phaseMultiplier_reflectedPhaseTranslate]


/-- The dual nontruncated phase operator has the same contraction constant. -/
theorem norm_massZeroAdjointPhaseMultiplier_le_one
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D n) :
    ‖massZeroAdjointPhaseMultiplier (n := n) D‖ ≤ 1 := by
  unfold massZeroAdjointPhaseMultiplier
  apply norm_phaseMultiplier_le_one D P
  intro q
  unfold massZeroAdjointB2A2SymbolTorus
  rw [norm_conj]
  exact norm_b2A2SymbolTorus_zero_le_one _

/-- Compatibility with the named augmented-lattice representation of the
southwest row, including its negative displacement and original face scale. -/
theorem massZeroPhaseMultiplier_southwest_augmentedLatticeCutoff
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (s : Finset TwoIndex) (V : H D) :
    massZeroPhaseMultiplier (n := n) D
        (augmentedLatticeCutoff D (streamGradientKernelTwo 0 1) s V) =
      augmentedLatticeCutoff D (streamGradientKernelTwo 0 1) s
        (massZeroPhaseMultiplier (n := n) D V) := by
  rw [← phaseCutoff_massZero_southwest_eq_augmented D s]
  exact massZeroPhaseMultiplier_southwest_cutoff D s V

/-- Compatibility with the actual north-row phase cutoff. -/
theorem massZeroPhaseMultiplier_north_cutoff
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (s : Finset TwoIndex) (V : H D) :
    massZeroPhaseMultiplier (n := n) D
        (phaseCutoff D (fun z => streamGradientKernelTwo 0 3 (finTwoArrowEquiv ℤ z)) s V) =
      phaseCutoff D (fun z => streamGradientKernelTwo 0 3 (finTwoArrowEquiv ℤ z)) s
        (massZeroPhaseMultiplier (n := n) D V) := by
  unfold phaseCutoff massZeroPhaseMultiplier
  simp only [sum_apply, smul_apply, map_sum, map_smul,
    phaseMultiplier_reflectedPhaseTranslate]

/-- Compatibility with the named augmented-lattice representation of the
north row, retaining its positive displacement and face scale. -/
theorem massZeroPhaseMultiplier_north_augmentedLatticeCutoff
    (D : StationaryModel) {n : ℕ} [NeZero n]
    (s : Finset TwoIndex) (V : H D) :
    massZeroPhaseMultiplier (n := n) D
        (augmentedLatticeCutoff D (streamGradientKernelTwo 0 3) s V) =
      augmentedLatticeCutoff D (streamGradientKernelTwo 0 3) s
        (massZeroPhaseMultiplier (n := n) D V) := by
  rw [← phaseCutoff_massZero_north_eq_augmented D s]
  exact massZeroPhaseMultiplier_north_cutoff D s V

end

end SquareIce.MassiveMultiplier.MassZeroPeriodicPhaseAction
