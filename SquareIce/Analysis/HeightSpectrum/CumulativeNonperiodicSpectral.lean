import SquareIce.Analysis.HeightSpectrum.AugmentedCutoffSpectral
import SquareIce.Components.Bands.ComponentNormalizedSaturatedBand

/-!
# The one-copy cumulative cutoff on the actual augmented action

The periodic spectral file treats one dyadic band at a time. This file constructs
the cumulative field through level `N` on the same nonperiodic augmented law.
Inverse-cardinality normalization makes every physical component contribute once.

The retained dyadic summand is nonzero exactly on a finite component with
nonzero potential and `dualRadius ≤ 2^N`. Every component below this radius has
exhausted its normalized cylinder and retains the original height increment.
Cross-band terms are kept in all spectral formulas. No nonperiodic spectral
measure, conditional sign law, `qhcomp`, small-mass response or QIP is asserted.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Classical

namespace SquareIce.Analysis.CumulativeNonperiodicSpectral

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod

noncomputable section

/-- Marked component potentials supported on finite components of radius at
most `2^N`. No lower cutoff is needed because the actual radius is at least one. -/
def CutoffActiveAt (N : ℕ) (i : OddFaceIndex) (x : Lattice)
    (ω : Environment) : Prop :=
  ∃ hC : FiniteComponentAt i.1 ω,
    componentPotential (normalizedHeight ω) i.1 hC x ≠ 0 ∧
      dualRadius (normalizedHeight ω) i.1 hC ≤ (2 : ℝ) ^ N

/-- The normalized finite-cylinder contribution on the cumulative radius cutoff. -/
noncomputable def normalizedCutoffCylinder (_D : StationaryModel)
    (N : ℕ) (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) : ℝ :=
  ∑ i ∈ s, if CutoffActiveAt N i x ω then normalizedSummand i x ω else 0

/-- The dyadic-band formulation of the exact radius criterion. -/
theorem cutoffActiveAt_iff_exists_dyadicBand (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (i : OddFaceIndex) (x : Lattice) (ω : Environment) :
    CutoffActiveAt N i x ω ↔
      ∃ n ∈ Finset.range (N + 1),
        (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω := by
  constructor
  · rintro ⟨hC, hp, hr⟩
    obtain ⟨n, hn⟩ := AEActualBandData.exists_isActiveAt_dyadicBand
      D hfinite i.1 x ω i.2 hC hp
    have hnN : n ≤ N := by
      by_contra hnot
      have hNn : N + 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
      have hscale := strictMono_dyadicScale.monotone hNn
      obtain ⟨_hC, _hp, hl, _hu⟩ := hn
      change dyadicScale n < dualRadius (normalizedHeight ω) i.1 hC at hl
      rw [dyadicScale_succ] at hscale
      linarith
    exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hnN), hn⟩
  · rintro ⟨n, hnmem, hC, hp, _hl, hu⟩
    refine ⟨hC, hp, hu.trans ?_⟩
    change 2 * dyadicScale n ≤ (2 : ℝ) ^ N
    rw [two_mul_dyadicScale]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.le_of_lt_succ (Finset.mem_range.mp hnmem))

/-- The per-seed normalized dyadic sum is exactly the cumulative cutoff
summand. This uses disjointness of radius bands, not sign independence. -/
theorem sum_range_dyadic_eq_cutoffSummand (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (i : OddFaceIndex) (x : Lattice) (ω : Environment) :
    (∑ n ∈ Finset.range (N + 1),
      if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω then
        normalizedSummand i x ω else 0) =
      if CutoffActiveAt N i x ω then normalizedSummand i x ω else 0 := by
  classical
  rw [cutoffActiveAt_iff_exists_dyadicBand D hfinite]
  by_cases hex : ∃ n ∈ Finset.range (N + 1),
      (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω
  · obtain ⟨n, hnmem, hn⟩ := hex
    rw [if_pos ⟨n, hnmem, hn⟩]
    calc
      _ = if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω then
          normalizedSummand i x ω else 0 := by
        apply Finset.sum_eq_single n
        · intro b _hb hbn
          rw [if_neg]
          intro hb
          exact hbn (AEActualBandData.isActiveAt_dyadicBand_unique
            D hfinite i x ω hb hn)
        · intro hn'
          exact (hn' hnmem).elim
      _ = normalizedSummand i x ω := if_pos hn
  · rw [if_neg hex]
    apply Finset.sum_eq_zero
    intro n hn
    rw [if_neg]
    intro hactive
    exact hex ⟨n, hn, hactive⟩

/-- Exact finite-cylinder identity for the cumulative normalized cutoff. -/
theorem normalizedDyadicPartialCylinder_eq_cutoffCylinder
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) :
    normalizedDyadicPartialCylinder D hfinite N s x ω =
      normalizedCutoffCylinder D N s x ω := by
  classical
  unfold normalizedDyadicPartialCylinder normalizedCutoffCylinder
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _hi
  exact sum_range_dyadic_eq_cutoffSummand D hfinite N i x ω

/-- A retained cutoff summand is genuinely nonzero. -/
theorem normalizedSummand_ne_zero_of_cutoffActiveAt
    {N : ℕ} {i : OddFaceIndex} {x : Lattice} {ω : Environment}
    (hactive : CutoffActiveAt N i x ω) : normalizedSummand i x ω ≠ 0 := by
  obtain ⟨hC, hp, _hr⟩ := hactive
  have hmpos := componentMultiplicity_pos hC
  have hm : (componentMultiplicity (normalizedHeight ω) i.1 : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmpos))
  apply mul_ne_zero hm
  unfold AEActualBandData.saturatedSummand
  rw [componentPotentialOrZero_of_finite hC]
  rcases oddSpin_eq_or (normalizedHeight ω) i.1 with hs | hs <;> simp [hs, hp]

end
end SquareIce.Analysis.CumulativeNonperiodicSpectral

namespace SquareIce.Analysis.CumulativeNonperiodicSpectral

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.Components

noncomputable section

/-- Representative independence of the dual radius. -/
private lemma dualRadius_eq_of_mem {h : Lattice → ℤ} {seed v : Lattice}
    (hv : v ∈ complementComponent h seed)
    (hCv : (complementComponent h v).Finite)
    (hCs : (complementComponent h seed).Finite) :
    dualRadius h v hCv = dualRadius h seed hCs := by
  have heq := SaturatedActualPhase.complementComponent_eq_of_mem hv
  let F : (Σ' C : Set Lattice, C.Finite) → ℝ := fun P =>
    1 + Metric.diam (integerToPlane '' {z | ¬ZeroConnected
      (componentForm 1 (evenSpin h) P.1) z
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) P.2).anchor})
  have hpair : (⟨complementComponent h v, hCv⟩ : Σ' C : Set Lattice, C.Finite) =
      ⟨complementComponent h seed, hCs⟩ :=
    PSigma.ext heq (proof_irrel_heq _ _)
  change F ⟨complementComponent h v, hCv⟩ = F ⟨complementComponent h seed, hCs⟩
  exact congrArg F hpair

/-- If one component has radius at most `2^N`, its entire marked cylinder is
exhausted by the cumulative normalized cutoff. -/
theorem cylinderExhausted_componentSeeds_of_radius_le (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {ω : Environment} {seed : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite)
    (N : ℕ) (hr : dualRadius (normalizedHeight ω) seed hC ≤ (2 : ℝ) ^ N)
    (x : Lattice) :
    AEActualBandData.CylinderExhausted D hfinite N
      (SaturatedActualPhase.componentSeeds hseed hC) x ω := by
  intro i hi n hn
  have hmem := (SaturatedActualPhase.mem_componentSeeds hseed hC i).mp hi
  obtain ⟨hCi, hpi, hli, hui⟩ := hn
  have hcut : CutoffActiveAt N i x ω := by
    refine ⟨hCi, hpi, ?_⟩
    rw [dualRadius_eq_of_mem hmem hCi hC]
    exact hr
  obtain ⟨m, hmmem, hm⟩ :=
    (cutoffActiveAt_iff_exists_dyadicBand D hfinite N i x ω).mp hcut
  have hmn : m = n := AEActualBandData.isActiveAt_dyadicBand_unique
    D hfinite i x ω hm ⟨hCi, hpi, hli, hui⟩
  rw [← hmn]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hmmem)

/-- A component already inside the cutoff retains the original normalized
height increment, with no residual marked multiplicity. -/
theorem height_sub_eq_cutoffCylinder_sub_of_radius_le (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {ω : Environment} {seed u v : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite)
    (huv : Adjacent u v) (hu : EvenFace u)
    (hv : v ∈ complementComponent (normalizedHeight ω) seed)
    (N : ℕ) (hr : dualRadius (normalizedHeight ω) seed hC ≤ (2 : ℝ) ^ N) :
    ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) =
      normalizedCutoffCylinder D N
          (SaturatedActualPhase.componentSeeds hseed hC) v ω -
        normalizedCutoffCylinder D N
          (SaturatedActualPhase.componentSeeds hseed hC) u ω := by
  rw [← normalizedDyadicPartialCylinder_eq_cutoffCylinder D hfinite,
    ← normalizedDyadicPartialCylinder_eq_cutoffCylinder D hfinite]
  exact height_sub_eq_normalizedDyadicPartial_sub hfinite hseed hC huv hu hv N
    (cylinderExhausted_componentSeeds_of_radius_le D hfinite hseed hC N hr v)
    (cylinderExhausted_componentSeeds_of_radius_le D hfinite hseed hC N hr u)

end
end SquareIce.Analysis.CumulativeNonperiodicSpectral

namespace SquareIce.Analysis.CumulativeNonperiodicSpectral

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod

noncomputable section

/-- A finite sum of bounded covariant face fields is bounded and covariant on
the same nonperiodic carrier. -/
private noncomputable def sumPhaseFields (s : Finset ℕ)
    (F : ℕ → BoundedCovariantPhaseFaceField) : BoundedCovariantPhaseFaceField where
  toFun σ ω x := ∑ n ∈ s, (F n).toFun σ ω x
  measurable_toFun σ x := by
    apply Finset.measurable_sum
    intro n _hn
    exact (F n).measurable_toFun σ x
  bound := ∑ n ∈ s, (F n).bound
  norm_le σ ω x := by
    calc
      ‖∑ n ∈ s, (F n).toFun σ ω x‖ ≤ ∑ n ∈ s, ‖(F n).toFun σ ω x‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ s, (F n).bound := by
        apply Finset.sum_le_sum
        intro n _hn
        exact (F n).norm_le σ ω x
  covariant σ z ω x := by
    apply Finset.sum_congr rfl
    intro n _hn
    exact (F n).covariant σ z ω x

/-- The actual one-copy field `h_{≤2^N}` on the nonperiodic augmented law. -/
noncomputable def cumulativeNormalizedPhaseField (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) : BoundedCovariantPhaseFaceField :=
  sumPhaseFields (Finset.range (N + 1)) (dyadicNormalizedPhaseField D hfinite)

private lemma coeFn_fieldObservable' (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) :
    fieldObservable D F =ᵐ[law D] fun a => (F.toFun a.2 a.1 0 : ℂ) := by
  unfold fieldObservable
  apply MemLp.coeFn_toLp

/-- The augmented `L²` vector of the cumulative physical cutoff. -/
noncomputable def cumulativeObservable (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) : H D :=
  fieldObservable D (cumulativeNormalizedPhaseField D hfinite N)

/-- Translation on the genuine nonperiodic action evaluates the cumulative
field at the translated face. -/
theorem translateLp_cumulativeObservable (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (z : Lattice) :
    PhaseAugmented.translateLp D 2 z (cumulativeObservable D hfinite N) =ᵐ[law D]
      fun a => ((cumulativeNormalizedPhaseField D hfinite N).toFun a.2 a.1 z : ℂ) :=
  translateLp_fieldObservable D (cumulativeNormalizedPhaseField D hfinite N) z

/-- The cumulative observable is the sum of one-copy dyadic-band observables. -/
theorem cumulativeObservable_eq_sum (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) :
    cumulativeObservable D hfinite N =
      ∑ n ∈ Finset.range (N + 1),
        fieldObservable D (dyadicNormalizedPhaseField D hfinite n) := by
  classical
  let s := Finset.range (N + 1)
  let F := dyadicNormalizedPhaseField D hfinite
  have hcoe : ((∑ n ∈ s, fieldObservable D (F n)) : H D) =ᵐ[law D]
      fun a => ∑ n ∈ s, (F n).toFun a.2 a.1 0 := by
    induction s using Finset.induction_on with
    | empty => filter_upwards [] with a; simp
    | @insert n s hns ih =>
      filter_upwards [Lp.coeFn_add (fieldObservable D (F n))
        (∑ m ∈ s, fieldObservable D (F m)), ih,
        coeFn_fieldObservable' D (F n)] with a hadd hsum hn
      simp only [Finset.sum_insert hns] at ⊢
      rw [hadd]
      simp only [Pi.add_apply]
      rw [hsum, hn]
  unfold cumulativeObservable
  apply Lp.ext
  filter_upwards [coeFn_fieldObservable' D
    (cumulativeNormalizedPhaseField D hfinite N), hcoe] with a hleft hright
  rw [hleft, hright]
  simp only [s, F, cumulativeNormalizedPhaseField, sumPhaseFields, Complex.ofReal_sum]

end
end SquareIce.Analysis.CumulativeNonperiodicSpectral


namespace SquareIce.Analysis.CumulativeNonperiodicSpectral

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod
open SquareIce.Analysis.PeriodicPhysicalSpectral
open scoped BigOperators ComplexConjugate InnerProduct

noncomputable section

/-- Spectral weight of the actual cumulative cutoff in a supplied periodic
resolution. The underlying field itself needs no period. -/
noncomputable def cumulativeSpectralWeight (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period] (q : Freq period) (level : ℕ) : ℝ :=
  spectralWeight D q (cumulativeObservable D hfinite level)

/-- The cumulative zero-frequency atom, retained rather than discarded. -/
noncomputable def cumulativeZeroAtom (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (period level : ℕ) [NeZero period] : ℝ :=
  zeroAtom D period (cumulativeObservable D hfinite level)

@[simp] lemma cumulativeSpectralWeight_nonneg (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period] (q : Freq period) (level : ℕ) :
    0 ≤ cumulativeSpectralWeight D hfinite q level :=
  spectralWeight_nonneg D q _

@[simp] lemma cumulativeZeroAtom_nonneg (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (period level : ℕ) [NeZero period] :
    0 ≤ cumulativeZeroAtom D hfinite period level :=
  zeroAtom_nonneg D period _

private lemma norm_add_sq_re (D : StationaryModel) (x y : H D) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * re ⟪x, y⟫_ℂ := by
  calc
    ‖x + y‖ ^ 2 = re ⟪x + y, x + y⟫_ℂ := (inner_self_eq_norm_sq _).symm
    _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * re ⟪x, y⟫_ℂ := by
      simp only [inner_add_left, inner_add_right, map_add]
      rw [inner_re_symm y x, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
      ring

set_option maxHeartbeats 200000 in
/-- Exact level-one spectral weight, including the cross-mode pairing. -/
theorem levelOne_cumulativeSpectralWeight (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period] (q : Freq period) :
    cumulativeSpectralWeight D hfinite q 1 =
      spectralWeight D q (fieldObservable D (dyadicNormalizedPhaseField D hfinite 0)) +
      spectralWeight D q (fieldObservable D (dyadicNormalizedPhaseField D hfinite 1)) +
      2 * re ⟪modeOperator D q (fieldObservable D (dyadicNormalizedPhaseField D hfinite 0)),
        modeOperator D q (fieldObservable D (dyadicNormalizedPhaseField D hfinite 1))⟫_ℂ := by
  unfold cumulativeSpectralWeight spectralWeight
  rw [cumulativeObservable_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [map_add]
  exact norm_add_sq_re D _ _

/-- Level-one spectral mass is additive precisely when the two actual dyadic
modes are orthogonal in their real pairing. -/
theorem levelOne_cumulativeSpectralWeight_additivity_iff (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period] (q : Freq period) :
    cumulativeSpectralWeight D hfinite q 1 =
        spectralWeight D q (fieldObservable D (dyadicNormalizedPhaseField D hfinite 0)) +
        spectralWeight D q (fieldObservable D (dyadicNormalizedPhaseField D hfinite 1)) ↔
      re ⟪modeOperator D q (fieldObservable D (dyadicNormalizedPhaseField D hfinite 0)),
        modeOperator D q (fieldObservable D (dyadicNormalizedPhaseField D hfinite 1))⟫_ℂ = 0 := by
  rw [levelOne_cumulativeSpectralWeight]
  constructor <;> intro h <;> linarith

/-- Exact total second moment at level one. This is the `z = 0` cross
covariance condition; it does not assert orthogonality at other translates. -/
theorem levelOne_cumulative_secondMoment (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    ‖cumulativeObservable D hfinite 1‖ ^ 2 =
      ‖fieldObservable D (dyadicNormalizedPhaseField D hfinite 0)‖ ^ 2 +
      ‖fieldObservable D (dyadicNormalizedPhaseField D hfinite 1)‖ ^ 2 +
      2 * re ⟪fieldObservable D (dyadicNormalizedPhaseField D hfinite 0),
        fieldObservable D (dyadicNormalizedPhaseField D hfinite 1)⟫_ℂ := by
  rw [cumulativeObservable_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  exact norm_add_sq_re D _ _

/-- The zero-displacement mass-additivity gate, stated separately from the
stronger all-translate conditional-sign orthogonality needed for spectra. -/
theorem levelOne_cumulative_secondMoment_additivity_iff (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    ‖cumulativeObservable D hfinite 1‖ ^ 2 =
        ‖fieldObservable D (dyadicNormalizedPhaseField D hfinite 0)‖ ^ 2 +
        ‖fieldObservable D (dyadicNormalizedPhaseField D hfinite 1)‖ ^ 2 ↔
      re ⟪fieldObservable D (dyadicNormalizedPhaseField D hfinite 0),
        fieldObservable D (dyadicNormalizedPhaseField D hfinite 1)⟫_ℂ = 0 := by
  rw [levelOne_cumulative_secondMoment]
  constructor <;> intro h <;> linarith

/-- The level-one zero atom has the same unavoidable cross-mode term. -/
theorem levelOne_cumulativeZeroAtom (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (period : ℕ) [NeZero period] :
    cumulativeZeroAtom D hfinite period 1 =
      zeroAtom D period (fieldObservable D (dyadicNormalizedPhaseField D hfinite 0)) +
      zeroAtom D period (fieldObservable D (dyadicNormalizedPhaseField D hfinite 1)) +
      2 * re ⟪modeOperator D (0 : Freq period)
          (fieldObservable D (dyadicNormalizedPhaseField D hfinite 0)),
        modeOperator D (0 : Freq period)
          (fieldObservable D (dyadicNormalizedPhaseField D hfinite 1))⟫_ℂ := by
  unfold cumulativeZeroAtom zeroAtom
  exact levelOne_cumulativeSpectralWeight D hfinite (0 : Freq period)

/-- A zero-aware corrected-mass comparison for the new cumulative cutoff field,
in any supplied periodic resolution of the same literal translation action. -/
theorem cumulative_spectralEnergy_bounds (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period]
    (P : SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod D period) (level : ℕ) :
    4 * (‖cumulativeObservable D hfinite level‖ ^ 2 -
          cumulativeZeroAtom D hfinite period level) -
        (1 / 2 : ℝ) * spectralGradientMass (n := period) D
          (cumulativeObservable D hfinite level) ≤
      spectralEnergy (n := period) D (cumulativeObservable D hfinite level) ∧
    spectralEnergy (n := period) D (cumulativeObservable D hfinite level) ≤
      4 * (‖cumulativeObservable D hfinite level‖ ^ 2 -
        cumulativeZeroAtom D hfinite period level) := by
  exact spectralEnergy_bounds P (cumulativeObservable D hfinite level)

end
end SquareIce.Analysis.CumulativeNonperiodicSpectral


namespace SquareIce.Analysis.CumulativeNonperiodicSpectral

open SquareIce SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized

/-- The literal physical radius cutoffs are nested. -/
theorem CutoffActiveAt.mono {M N : ℕ} (hMN : M ≤ N)
    {i : OddFaceIndex} {x : Lattice} {ω : Environment}
    (hactive : CutoffActiveAt M i x ω) : CutoffActiveAt N i x ω := by
  obtain ⟨hC, hp, hr⟩ := hactive
  refine ⟨hC, hp, hr.trans ?_⟩
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hMN

end SquareIce.Analysis.CumulativeNonperiodicSpectral
