/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.ActualNormalizedArbitraryBandMoments
import SquareIce.Components.CumulativeChangingCellGauge
import SquareIce.Components.CumulativeFixedPhaseCeliso
import SquareIce.Components.PhaseAnchorCellReflection
import SquareIce.Components.AEFourfoldChangingCellTransport
import SquareIce.InfiniteVolume.NativeAbsoluteBandKhintchineRate
import SquareIce.Analysis.FiniteCellUnitSlitTransport

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Added-component sign resampling for the changing-cell gauge

The sign involution here flips only physical components active in a prescribed
radius interval.  It is a genuine involution of the existing finite conditional
sign space, not global height reversal.  An arbitrary observable fixed by the
involution may include the complete old cell response and a geometry-only
protective indicator.  The old lower-radius band is fixed and the added band is
negated.  Consequently the full mixed observable has conditional mean zero.
-/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter

namespace SquareIce.ComponentSigns

open Finset

variable {ι : Type*}

/-- Negate exactly the sign coordinates belonging to `s`. -/
noncomputable def flip (s : Finset ι) (ε : ι → Bool) : ι → Bool := by
  classical
  exact fun i => if i ∈ s then !(ε i) else ε i

/-- Coordinate negation on a finite set is an involutive equivalence. -/
noncomputable def flipEquiv (s : Finset ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun := flip s
  invFun := flip s
  left_inv ε := by
    funext i
    by_cases hi : i ∈ s <;> simp [flip, hi]
  right_inv ε := by
    funext i
    by_cases hi : i ∈ s <;> simp [flip, hi]

/-- Flipping the support of a signed band negates that band. -/
theorem band_flip_self [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ε : ι → Bool) : band s a (flip s ε) = -band s a ε := by
  classical
  unfold band
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [flip, hi, if_true]
  cases ε i <;> simp [spin]

/-- Flipping coordinates disjoint from a signed band leaves it unchanged. -/
theorem band_flip_of_disjoint [DecidableEq ι] {s t : Finset ι}
    (hst : Disjoint s t) (a : ι → ℝ) (ε : ι → Bool) :
    band s a (flip t ε) = band s a ε := by
  classical
  unfold band
  apply Finset.sum_congr rfl
  intro i hi
  have hit : i ∉ t := fun hit => Finset.disjoint_left.mp hst hi hit
  simp [flip, hit]

/-- General involutive sign cancellation against an arbitrary fixed old
observable and an arbitrary odd added observable. -/
theorem expect_mul_eq_zero_of_fixed_flip_of_neg [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (F c : (ι → Bool) → ℝ)
    (hF : ∀ ε, F (flip s ε) = F ε)
    (hc : ∀ ε, c (flip s ε) = -c ε) :
    (𝔼 ε : ι → Bool, F ε * c ε) = 0 := by
  classical
  have he : (𝔼 ε : ι → Bool, F ε * c ε) =
      𝔼 ε : ι → Bool, F (flip s ε) * c (flip s ε) := by
    symm
    apply Fintype.expect_equiv (flipEquiv s)
    intro ε
    rfl
  have hneg : (𝔼 ε : ι → Bool, F (flip s ε) * c (flip s ε)) =
      -(𝔼 ε : ι → Bool, F ε * c ε) := by
    rw [← Finset.expect_neg_distrib]
    apply Finset.expect_congr rfl
    intro ε _hε
    rw [hF, hc]
    ring
  rw [hneg] at he
  linarith

/-- **Added-sign resampling with arbitrary fixed old information.**  The old
observable `F` is allowed to be nonlinear and to depend on signs outside the
added band.  The same involution preserves the uniform conditional sign
average, so no conditional-expectation integrability argument is needed. -/
theorem expect_mul_band_eq_zero_of_fixed_flip [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ)
    (F : (ι → Bool) → ℝ) (hF : ∀ ε, F (flip s ε) = F ε) :
    (𝔼 ε : ι → Bool, F ε * band s a ε) = 0 := by
  exact expect_mul_eq_zero_of_fixed_flip_of_neg s F (band s a) hF
    (band_flip_self s a)

end SquareIce.ComponentSigns

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellAddedSignResampling

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.NativeAbsoluteBandKhintchineRate
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativePhysicalComparison
open InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CellGrid SquareIce.FiniteCell
open FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- The physical components having a marked representative active in `(R,L]`
at `x`.  This set depends on geometry only, not on the conditional signs. -/
noncomputable def activeComponentsBetween (R L : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) : Finset (physicalComponents s hgood) := by
  classical
  exact Finset.univ.filter fun c => ∃ i : s,
    componentIndex hgood i = c ∧ RadiusActiveBetween R L i.1 x ω

@[simp] theorem mem_activeComponentsBetween (R L : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (c : physicalComponents s hgood) :
    c ∈ activeComponentsBetween R L s hgood x ↔ ∃ i : s,
      componentIndex hgood i = c ∧ RadiusActiveBetween R L i.1 x ω := by
  classical
  simp [activeComponentsBetween]

/-- Resampling exactly the physical components active in `(R,L]` at `x`
negates that interval's complete signed value. -/
theorem conditionalNormalizedBandBetween_flip_active (R L : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (ε : physicalComponents s hgood → Bool) :
    conditionalNormalizedBandBetween R L s hgood x
        (ComponentSigns.flip (activeComponentsBetween R L s hgood x) ε) =
      -conditionalNormalizedBandBetween R L s hgood x ε := by
  classical
  unfold conditionalNormalizedBandBetween
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases ha : RadiusActiveBetween R L i.1 x ω
  · have hmem : componentIndex hgood i ∈ activeComponentsBetween R L s hgood x := by
      rw [mem_activeComponentsBetween]
      exact ⟨i, rfl, ha⟩
    simp only [markedTermBetween, if_pos ha, ComponentSigns.flip, hmem, if_true]
    cases ε (componentIndex hgood i) <;> simp [ComponentSigns.spin]
  · simp [markedTermBetween, ha]

/-- The same added-component flip fixes the complete lower-radius band `(0,R]`
at every other face `y`.  A component common to the two activity sets would
have both `R < radius` and `radius ≤ R`. -/
theorem conditionalNormalizedLowerBand_flip_active (R L : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x y : Lattice) (ε : physicalComponents s hgood → Bool) :
    conditionalNormalizedBandBetween 0 R s hgood y
        (ComponentSigns.flip (activeComponentsBetween R L s hgood x) ε) =
      conditionalNormalizedBandBetween 0 R s hgood y ε := by
  classical
  unfold conditionalNormalizedBandBetween
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases ha : RadiusActiveBetween 0 R i.1 y ω
  · have hnot : componentIndex hgood i ∉ activeComponentsBetween R L s hgood x := by
      intro hmem
      obtain ⟨j, hji, hja⟩ := (mem_activeComponentsBetween R L s hgood x
        (componentIndex hgood i)).mp hmem
      have hia : RadiusActiveBetween R L i.1 x ω :=
        (radiusActiveBetween_eq_of_componentIndex_eq hgood hji).mp hja
      obtain ⟨hC, _hp, _hpos, hle⟩ := ha
      obtain ⟨hC', _hp', hlt, _hle⟩ := hia
      exact (not_lt_of_ge hle) hlt
    simp [markedTermBetween, ha, ComponentSigns.flip, hnot]
  · simp [markedTermBetween, ha]


/-- Old finite-cell data built from the entire conditional lower-radius band
on one common marked cylinder. -/
noncomputable def conditionalLowerCellData (R : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ε : physicalComponents s hgood → Bool) : Rect.Face U → ℝ :=
  cellFaceData U θ x (fun y => conditionalNormalizedBandBetween 0 R s hgood y ε)

/-- Added-component resampling fixes every face of the old cell data. -/
theorem conditionalLowerCellData_flip_active (R L : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (U : Rect) (θ : GridOffset U) (x z : Lattice)
    (ε : physicalComponents s hgood → Bool) :
    conditionalLowerCellData R s hgood U θ x
        (ComponentSigns.flip (activeComponentsBetween R L s hgood z) ε) =
      conditionalLowerCellData R s hgood U θ x ε := by
  unfold conditionalLowerCellData cellFaceData
  funext f
  exact conditionalNormalizedLowerBand_flip_active R L s hgood z _ ε

/-- **Conditional mixed-shear cancellation.**  The complete nonlinear old
flux/potential coefficient and the exact polarization factor `-2` are retained.
The predicate `protect` is evaluated only on the fixed geometry, so the actual
changing-cell protective event may be inserted directly. -/
theorem expect_protective_lowerMixed_mul_upper_eq_zero (R L : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (U : Rect) (θ : GridOffset U) (x z : Lattice) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) (protect : Prop) [Decidable protect] :
    (𝔼 ε : physicalComponents s hgood → Bool,
      (if protect then
        -2 * inner ℝ P (CelisoDuality.cellCoarse U
          (conditionalLowerCellData R s hgood U θ x ε) ν hν Q)
      else 0) * conditionalNormalizedBandBetween R L s hgood z ε) = 0 := by
  classical
  apply ComponentSigns.expect_mul_eq_zero_of_fixed_flip_of_neg
    (activeComponentsBetween R L s hgood z)
  · intro ε
    rw [conditionalLowerCellData_flip_active R L s hgood U θ x z]
  · exact conditionalNormalizedBandBetween_flip_active R L s hgood z


/-- On any marked cylinder covering all native candidate boxes through `N`,
the radius-cutoff sum is exactly the literal cumulative normalized field. -/
theorem normalizedCutoffCylinder_eq_cumulativeOriginal_of_cover
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment)
    (hs : ∀ n ∈ Finset.range (N + 1),
      (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates x ⊆ s) :
    normalizedCutoffCylinder D N s x ω = cumulativeOriginalNormalizedValue D hfinite N x ω := by
  classical
  rw [← normalizedDyadicPartialCylinder_eq_cutoffCylinder D hfinite N s x ω]
  unfold normalizedDyadicPartialCylinder cumulativeOriginalNormalizedValue
  apply Finset.sum_congr rfl
  intro n hn
  change (∑ i ∈ s, if RadiusActiveAt (dyadicScale n) i x ω then
    normalizedSummand i x ω else 0) = _
  exact normalizedRadiusCylinder_eq_normalizedValue D hfinite n s x ω (hs n hn)

/-- The arbitrary-radius predicate `(0,2^N]` is exactly the cumulative native
cutoff; the lower endpoint is redundant since every finite-component radius
is at least one. -/
theorem normalizedBandBetween_zero_pow_eq_normalizedCutoffCylinder
    (D : StationaryModel) (N : ℕ) (s : Finset OddFaceIndex)
    (x : Lattice) (ω : Environment) :
    normalizedBandBetween 0 ((2 : ℝ) ^ N) s x ω = normalizedCutoffCylinder D N s x ω := by
  classical
  have hiff (i : OddFaceIndex) :
      RadiusActiveBetween 0 ((2 : ℝ) ^ N) i x ω ↔ CutoffActiveAt N i x ω := by
    constructor
    · rintro ⟨hC, hp, _hpos, hr⟩
      exact ⟨hC, hp, hr⟩
    · rintro ⟨hC, hp, hr⟩
      exact ⟨hC, hp, lt_of_lt_of_le zero_lt_one (one_le_dualRadius _ _ hC), hr⟩
  unfold normalizedBandBetween normalizedCutoffCylinder
  simp only [hiff]

/-- The arbitrary-radius interval `(2^M,2^N]` is exactly the difference of
its two cumulative marked-cylinder cutoffs. -/
theorem normalizedBandBetween_pow_pow_eq_normalizedCutoff_sub
    (D : StationaryModel)
    (_hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) :
    normalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) s x ω =
      normalizedCutoffCylinder D N s x ω - normalizedCutoffCylinder D M s x ω := by
  classical
  have hiff (i : OddFaceIndex) :
      RadiusActiveBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) i x ω ↔
        CutoffActiveAt N i x ω ∧ ¬ CutoffActiveAt M i x ω := by
    rw [SquareIce.Analysis.CumulativeQaddUpper.betweenCutoffActiveAt_iff]
    rfl
  calc
    normalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) s x ω =
        ∑ i ∈ s, ((if CutoffActiveAt N i x ω then normalizedSummand i x ω else 0) -
          (if CutoffActiveAt M i x ω then normalizedSummand i x ω else 0)) := by
      unfold normalizedBandBetween
      apply Finset.sum_congr rfl
      intro i _hi
      simp only [hiff]
      by_cases hN : CutoffActiveAt N i x ω
      · by_cases hM : CutoffActiveAt M i x ω <;> simp [hN, hM]
      · have hM : ¬ CutoffActiveAt M i x ω :=
          fun hM => hN (CutoffActiveAt.mono hMN hM)
        simp [hN, hM]
    _ = normalizedCutoffCylinder D N s x ω - normalizedCutoffCylinder D M s x ω := by
      unfold normalizedCutoffCylinder
      rw [Finset.sum_sub_distrib]

/-- On one common candidate-covering cylinder, the literal `(2^M,2^N]`
field is precisely the sum of native levels `M+1,...,N`. -/
theorem normalizedBandBetween_pow_pow_eq_cumulativeInterval_of_cover
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment)
    (hs : ∀ n ∈ Finset.range (N + 1),
      (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates x ⊆ s) :
    normalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) s x ω =
      ∑ n ∈ Finset.Ico (M + 1) (N + 1),
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω := by
  rw [normalizedBandBetween_pow_pow_eq_normalizedCutoff_sub D hfinite hMN,
    normalizedCutoffCylinder_eq_cumulativeOriginal_of_cover D hfinite N s x ω hs]
  have hsM : ∀ n ∈ Finset.range (M + 1),
      (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates x ⊆ s := by
    intro n hn
    exact hs n (Finset.mem_range.mpr (by have := Finset.mem_range.mp hn; omega))
  rw [normalizedCutoffCylinder_eq_cumulativeOriginal_of_cover D hfinite M s x ω hsM]
  exact (Finset.sum_Ico_eq_sub
    (fun n => AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand D hfinite n) x ω) (Nat.succ_le_succ hMN)).symm


/-- One common marked cylinder for every old cell face and for the added
anchor.  It contains all native candidate boxes through `N`, including level
zero; phases and offsets are not resampled. -/
noncomputable def changingCellSignCylinder (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (θ : GridOffset U) (x : Lattice) : Finset OddFaceIndex := by
  classical
  exact (cumulativeTailCylinder D hfinite N (cellAnchor U θ x)) ∪
    (Finset.univ.biUnion fun f : Rect.Face U =>
      cumulativeTailCylinder D hfinite N
        (cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ))))

/-- Anchor candidate boxes lie in the common changing-cell cylinder. -/
theorem seedBoxCandidates_subset_changingCellSignCylinder_anchor
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {N n : ℕ} (hn : n ≤ N) (U : Rect) (θ : GridOffset U) (x : Lattice) :
    (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates (cellAnchor U θ x) ⊆
      changingCellSignCylinder D hfinite N U θ x := by
  intro i hi
  exact Finset.mem_union_left _ (dyadicCandidates_subset_cumulativeTailCylinder
    D hfinite hn (cellAnchor U θ x) hi)

/-- Candidate boxes at every old cell face lie in the same cylinder. -/
theorem seedBoxCandidates_subset_changingCellSignCylinder_face
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {N n : ℕ} (hn : n ≤ N) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (f : Rect.Face U) :
    (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates
        (cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ))) ⊆
      changingCellSignCylinder D hfinite N U θ x := by
  classical
  intro i hi
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f,
    dyadicCandidates_subset_cumulativeTailCylinder D hfinite hn _ hi⟩

/-- Actual signs make the conditional old cell data equal to the complete
literal cumulative cell on the common candidate-covering cylinder. -/
theorem conditionalLowerCellData_actualComponentSigns
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (U : Rect) (θ : GridOffset U) (x : Lattice)
    {ω : Environment} (hgood : GoodSeeds (changingCellSignCylinder D hfinite N U θ x) ω) :
    conditionalLowerCellData ((2 : ℝ) ^ M)
        (changingCellSignCylinder D hfinite N U θ x) hgood U θ x
        (actualComponentSigns hgood) =
      cellFaceData U θ x (fun y => cumulativeOriginalNormalizedValue D hfinite M y ω) := by
  classical
  unfold conditionalLowerCellData cellFaceData
  funext f
  dsimp only
  rw [conditionalNormalizedBandBetween_actualComponentSigns,
    normalizedBandBetween_zero_pow_eq_normalizedCutoffCylinder]
  apply normalizedCutoffCylinder_eq_cumulativeOriginal_of_cover
  intro n hn
  exact seedBoxCandidates_subset_changingCellSignCylinder_face D hfinite
    (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) hMN) U θ x f

/-- Actual signs recover the entire native cumulative interval at the anchor
on the same common cylinder. -/
theorem conditionalUpperInterval_actualComponentSigns
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (U : Rect) (θ : GridOffset U) (x : Lattice)
    {ω : Environment} (hgood : GoodSeeds (changingCellSignCylinder D hfinite N U θ x) ω) :
    conditionalNormalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ N)
        (changingCellSignCylinder D hfinite N U θ x) hgood (cellAnchor U θ x)
        (actualComponentSigns hgood) =
      ∑ n ∈ Finset.Ico (M + 1) (N + 1),
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
          (cellAnchor U θ x) ω := by
  rw [conditionalNormalizedBandBetween_actualComponentSigns]
  apply normalizedBandBetween_pow_pow_eq_cumulativeInterval_of_cover D hfinite hMN
  intro n hn
  exact seedBoxCandidates_subset_changingCellSignCylinder_anchor D hfinite
    (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) U θ x


/-- Uniform mixed-cell response bound on any bounded face-data class.  The
constant-datum competitor in `celmin` controls the diagonals at arbitrary
positive mass; positivity, rather than a mass-near-one transport, gives the
mixed estimate. -/
theorem cellCoarse_abs_inner_le_variational_height_bound
    (U : Rect) (h : Rect.Face U → ℝ) {δ : ℝ} (hδ : ∀ f, |h f| ≤ δ)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    |inner ℝ P (CelisoDuality.cellCoarse U h ν hν Q)| ≤
      ((ν + ν⁻¹) * (2 + 8 * δ ^ 2) * (‖P‖ ^ 2 + ‖Q‖ ^ 2)) / 2 := by
  let K := Rect.streamOperator U h
  let c := datumConstant U
  have hdiag (R : Datum2) :
      inner ℝ R (CelisoDuality.cellCoarse U h ν hν R) ≤
        streamEnergy ν K (constantMap c R) := by
    have hmem : streamEnergy ν K (constantMap c R) ∈ primalEnergies ν K c
        (Rect.potZero U) (Rect.solZero U) R := by
      exact ⟨0, (pairSubspace (Rect.potZero U) (Rect.solZero U)).zero_mem, by simp⟩
    exact (celmin ν hν K c (Rect.potZero U) (Rect.solZero U) R).2 hmem
  have henergy (R : Datum2) :
      streamEnergy ν K (constantMap c R) ≤
        (ν + ν⁻¹) * ((2 + 8 * δ ^ 2) * ‖R‖ ^ 2) := by
    have hgrid := UnitSlitTransport.grid_unitEnergy_le_height_bound U h hδ R
    have hνinv : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν.le
    calc
      streamEnergy ν K (constantMap c R) ≤
          (ν + ν⁻¹) * streamEnergy 1 K (constantMap c R) := by
        unfold streamEnergy
        simp only [inv_one, one_mul]
        have hA : 0 ≤ ‖WithLp.fst (constantMap c R)‖ ^ 2 := sq_nonneg _
        have hB : 0 ≤ ‖WithLp.snd (constantMap c R) -
          K (WithLp.fst (constantMap c R))‖ ^ 2 := sq_nonneg _
        nlinarith [mul_nonneg hν.le hB, mul_nonneg hνinv hA]
      _ ≤ (ν + ν⁻¹) * ((2 + 8 * δ ^ 2) * ‖R‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left hgrid (by positivity)
  have hP := (hdiag P).trans (henergy P)
  have hQ := (hdiag Q).trans (henergy Q)
  have hC : 0 ≤ (ν + ν⁻¹) := by positivity
  calc
    |inner ℝ P (CelisoDuality.cellCoarse U h ν hν Q)| ≤
        (inner ℝ P (CelisoDuality.cellCoarse U h ν hν P) +
          inner ℝ Q (CelisoDuality.cellCoarse U h ν hν Q)) / 2 :=
      SquareIce.CelisoDuality.AEFourfoldChangingCell.cellCoarse_abs_inner_le_half U h ν hν P Q
    _ ≤ (((ν + ν⁻¹) * ((2 + 8 * δ ^ 2) * ‖P‖ ^ 2)) +
          ((ν + ν⁻¹) * ((2 + 8 * δ ^ 2) * ‖Q‖ ^ 2))) / 2 := by
      exact div_le_div_of_nonneg_right (add_le_add hP hQ) (by norm_num)
    _ = ((ν + ν⁻¹) * (2 + 8 * δ ^ 2) * (‖P‖ ^ 2 + ‖Q‖ ^ 2)) / 2 := by ring


/-- Arbitrary old mixed cell entries are integrable on the original law.
The proof uses the literal finite-range cumulative cell-data map and does not
restrict `P` or `Q` to a basis. -/
theorem integrable_cumulativeOriginal_cellCoarse_inner
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M : ℕ) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    Integrable (fun ω => inner ℝ P (CelisoDuality.cellCoarse U
      (cellFaceData U θ x (fun y => cumulativeOriginalNormalizedValue D hfinite M y ω))
      ν hν Q)) D.π := by
  have hrange (y : Lattice) :
      (Set.range (fun ω => cumulativeOriginalNormalizedValue D hfinite M y ω)).Finite := by
    unfold cumulativeOriginalNormalizedValue
    apply CumulativeFixedPhaseCeliso.finite_range_finset_sum
    intro n _hn
    exact CumulativeFixedPhaseCeliso.finite_range_normalizedValue
      (AEActualBandData.dyadicBand D hfinite n) y
  have hmeas (y : Lattice) :
      Measurable (fun ω => cumulativeOriginalNormalizedValue D hfinite M y ω) := by
    unfold cumulativeOriginalNormalizedValue
    apply Finset.measurable_sum
    intro n _hn
    exact AEActualBandData.measurable_normalizedValue
      (AEActualBandData.dyadicBand D hfinite n) y
  let F : FiniteRangeMap Environment (Rect.Face U → ℝ) :=
    { toFun := fun ω => cellFaceData U θ x
        (fun y => cumulativeOriginalNormalizedValue D hfinite M y ω)
      measurable_toFun := by
        apply measurable_pi_lambda
        intro f
        exact hmeas _
      finite_range := by
        let y : Rect.Face U → Lattice := fun f =>
          cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ))
        let t : Rect.Face U → Set ℝ := fun f => Set.range (fun ω =>
          cumulativeOriginalNormalizedValue D hfinite M (y f) ω)
        apply (Set.Finite.pi (t := t) (fun f => hrange (y f))).subset
        rintro _ ⟨ω, rfl⟩
        intro f _hf
        exact ⟨ω, rfl⟩ }
  exact F.integrable_comp (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν Q))


/-- **Original-law protected mixed-shear cancellation.**  The old response
and added interval are the literal cumulative normalized fields on one common
marked cylinder.  E3 is used only on the actual physical-component quotient;
no marked-seed independence or separate level-zero signs are introduced. -/
theorem integral_protective_originalMixed_mul_cumulativeInterval_eq_zero
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2)
    (A : Set Environment) (hA : MeasurableSet A) :
    ∫ ω, A.indicator (fun ω =>
      -2 * inner ℝ P (CelisoDuality.cellCoarse U
        (cellFaceData U θ x (fun y => cumulativeOriginalNormalizedValue D hfinite M y ω))
        ν hν Q) *
      (∑ n ∈ Finset.Ico (M + 1) (N + 1),
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
          (cellAnchor U θ x) ω)) ω ∂D.π = 0 := by
  classical
  let s := changingCellSignCylinder D hfinite N U θ x
  let Cresp := ((ν + ν⁻¹) * (2 + 8 * (2 * (s.card : ℝ)) ^ 2) *
    (‖P‖ ^ 2 + ‖Q‖ ^ 2)) / 2
  let C := 2 * Cresp * (2 * (s.card : ℝ))
  let F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ := fun {ω} h =>
    fun ε => if ω ∈ A then
      -2 * inner ℝ P (CelisoDuality.cellCoarse U
        (conditionalLowerCellData ((2 : ℝ) ^ M) s h U θ x ε) ν hν Q) *
        conditionalNormalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) s h
          (cellAnchor U θ x) ε
    else 0
  have hCresp : 0 ≤ Cresp := by
    dsimp only [Cresp]
    positivity
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hbound : ∀ {ω : Environment} (h : GoodSeeds s ω) ε, |F h ε| ≤ C := by
    intro ω h ε
    by_cases hω : ω ∈ A
    · simp only [F, hω, if_true]
      have hδ : ∀ f, |conditionalLowerCellData ((2 : ℝ) ^ M) s h U θ x ε f| ≤
          2 * (s.card : ℝ) := by
        intro f
        exact abs_conditionalNormalizedBandBetween_le 0 ((2 : ℝ) ^ M) s h _ ε
      have hresp := cellCoarse_abs_inner_le_variational_height_bound U
        (conditionalLowerCellData ((2 : ℝ) ^ M) s h U θ x ε) hδ ν hν P Q
      have hupper := abs_conditionalNormalizedBandBetween_le
        ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) s h (cellAnchor U θ x) ε
      change |-2 * inner ℝ P (CelisoDuality.cellCoarse U _ ν hν Q) * _| ≤ C
      calc
        |-2 * inner ℝ P (CelisoDuality.cellCoarse U
            (conditionalLowerCellData ((2 : ℝ) ^ M) s h U θ x ε) ν hν Q) *
            conditionalNormalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) s h
              (cellAnchor U θ x) ε| =
            2 * |inner ℝ P (CelisoDuality.cellCoarse U
              (conditionalLowerCellData ((2 : ℝ) ^ M) s h U θ x ε) ν hν Q)| *
              |conditionalNormalizedBandBetween ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) s h
                (cellAnchor U θ x) ε| := by simp [abs_mul, mul_assoc]
        _ ≤ 2 * Cresp * (2 * (s.card : ℝ)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hresp (by norm_num)) hupper
            (abs_nonneg _) (by positivity)
        _ = C := by rfl
    · simp [F, hω, hC]
  have hzero : ∀ ω : Environment,
      (if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F h ε) else 0) = 0 := by
    intro ω
    by_cases h : GoodSeeds s ω
    · rw [dif_pos h]
      have hz := expect_protective_lowerMixed_mul_upper_eq_zero
        ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) s h U θ x (cellAnchor U θ x)
        ν hν P Q (ω ∈ A)
      by_cases hω : ω ∈ A
      · simp only [hω, if_true] at hz
        simp only [F, hω, if_true]
        exact hz
      · simp [F, hω]
    · rw [dif_neg h]
  have hleft_ae : (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) =ᵐ[D.π]
      A.indicator (fun ω =>
        -2 * inner ℝ P (CelisoDuality.cellCoarse U
          (cellFaceData U θ x (fun y => cumulativeOriginalNormalizedValue D hfinite M y ω))
          ν hν Q) *
        (∑ n ∈ Finset.Ico (M + 1) (N + 1),
          AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
            (cellAnchor U θ x) ω)) := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hgood
    rw [dif_pos hgood]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      simp only [F, hω, if_true]
      rw [conditionalLowerCellData_actualComponentSigns D hfinite hMN U θ x hgood,
        conditionalUpperInterval_actualComponentSigns D hfinite hMN U θ x hgood]
    · rw [Set.indicator_of_notMem hω]
      simp [F, hω]
  have hadd_meas : Measurable (fun ω => ∑ n ∈ Finset.Ico (M + 1) (N + 1),
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
        (cellAnchor U θ x) ω) := by
    apply Finset.measurable_sum
    intro n _hn
    exact AEActualBandData.measurable_normalizedValue
      (AEActualBandData.dyadicBand D hfinite n) _
  have hadd_bound : ∀ᵐ ω ∂D.π,
      ‖∑ n ∈ Finset.Ico (M + 1) (N + 1),
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
          (cellAnchor U θ x) ω‖ ≤
        ∑ n ∈ Finset.Ico (M + 1) (N + 1),
          (AEActualBandData.dyadicBand D hfinite n).sameScaleValueBound := by
    filter_upwards [] with ω
    rw [Real.norm_eq_abs]
    calc
      |∑ n ∈ Finset.Ico (M + 1) (N + 1),
          AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
            (cellAnchor U θ x) ω| ≤
          ∑ n ∈ Finset.Ico (M + 1) (N + 1),
            |AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
              (cellAnchor U θ x) ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n _hn
        exact AEActualBandData.abs_normalizedValue_le_sameScaleValueBound
          (AEActualBandData.dyadicBand D hfinite n) _ ω
  have hprod : Integrable (A.indicator (fun ω =>
      -2 * inner ℝ P (CelisoDuality.cellCoarse U
        (cellFaceData U θ x (fun y => cumulativeOriginalNormalizedValue D hfinite M y ω))
        ν hν Q) *
      (∑ n ∈ Finset.Ico (M + 1) (N + 1),
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
          (cellAnchor U θ x) ω))) D.π := by
    have hold := (integrable_cumulativeOriginal_cellCoarse_inner
      D hfinite M U θ x ν hν P Q).const_mul (-2)
    have hmul := hold.mul_bdd hadd_meas.aestronglyMeasurable hadd_bound
    exact hmul.indicator hA
  have hint : Integrable (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) (D.π.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact hprod.congr hleft_ae.symm
  have hfair := S.fair_sign_observable s F C hbound Set.univ MeasurableSet.univ hint
  rw [Measure.restrict_univ] at hfair
  simp_rw [hzero] at hfair
  simp only [integral_zero] at hfair
  calc
    _ = ∫ ω, (if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0) ∂D.π :=
      integral_congr_ae hleft_ae.symm
    _ = 0 := hfair


/-- The phase-anchored cumulative observable is the unphased cumulative value
on the translated environment. -/
theorem cumulativeNormalizedPhaseObservable_eq_cumulativeOriginal
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M : ℕ) (σ : Phase) (y : Lattice) (ω : Environment) :
    cumulativeNormalizedPhaseObservable D hfinite M σ y ω =
      cumulativeOriginalNormalizedValue D hfinite M (y - phaseAnchor σ)
        (SquareIce.translate (phaseAnchor σ) ω) := rfl

/-- Translation of the complete old cumulative cell, retaining the exact
phase-adjusted grid offset. -/
theorem cellFaceData_cumulativeOriginal_translate_phase
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) :
    cellFaceData U (θ - offsetCast U (phaseAnchor σ)) (x - phaseAnchor σ)
        (fun y => cumulativeOriginalNormalizedValue D hfinite M y
          (SquareIce.translate (phaseAnchor σ) ω)) =
      cellFaceData U θ x (fun y => cumulativeNormalizedPhaseObservable D hfinite M σ y ω) := by
  rw [← SquareIce.CelisoReflection.PhaseResponse.cellFaceData_sub_translate U θ x (phaseAnchor σ)
    (fun y => cumulativeOriginalNormalizedValue D hfinite M y
      (SquareIce.translate (phaseAnchor σ) ω))]
  rfl


/-- **Full protected mixed-shear cancellation at either phase.**  The added
physical components are resampled while the whole old mixed coefficient and
the geometry-only protective event are fixed.  Global height reversal and old
`qp` reversal cancellation are not used. -/
theorem integral_cumulativeInterval_potentialShearDatum_linearCorrection_eq_zero
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∫ ω, {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
      (fun ω => -2 * cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω *
        inner ℝ (potentialShearDatum P)
          (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
            U ν hν θ x ω P)) ω ∂D.π = 0 := by
  classical
  let z := phaseAnchor σ
  let θ' := θ - offsetCast U z
  let x' := x - z
  let A : Set Environment := {η | CumulativeCellConstantBetween D hfinite M N σ U θ x
    (SquareIce.translate (-z) η)}
  let g : Environment → ℝ := A.indicator (fun η =>
    -2 * inner ℝ (potentialShearDatum P) (CelisoDuality.cellCoarse U
      (cellFaceData U θ' x' (fun y => cumulativeOriginalNormalizedValue D hfinite M y η))
      ν hν P) *
    (∑ n ∈ Finset.Ico (M + 1) (N + 1),
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
        (cellAnchor U θ' x') η))
  have hA : MeasurableSet A := by
    exact (measurableSet_cumulativeCellConstantBetween D hfinite M N σ U θ x).preimage
      (InfiniteVolume.measurable_translate (-z))
  have hzero : (∫ η, g η ∂D.π) = 0 := by
    exact integral_protective_originalMixed_mul_cumulativeInterval_eq_zero
      S hfinite hMN U θ' x' ν hν (potentialShearDatum P) P A hA
  have htrans : (∫ ω, g (SquareIce.translate z ω) ∂D.π) = ∫ η, g η ∂D.π := by
    exact MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) g
  rw [hzero] at htrans
  have hpoint (ω : Environment) : g (SquareIce.translate z ω) =
      {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
        (fun ω => -2 * cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω *
          inner ℝ (potentialShearDatum P)
            (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
              U ν hν θ x ω P)) ω := by
    have hθ : cellAnchor U θ' x' = cellAnchor U θ x - z := by
      have ha := cellAnchor_translate U θ x z
      dsimp only [θ', x'] at ha ⊢
      rw [← ha]
      abel
    have hz : SquareIce.translate (-z) (SquareIce.translate z ω) = ω := by
      simp only [translate_translate, neg_add_cancel, translate_zero]
    have hmem : SquareIce.translate z ω ∈ A ↔
        CumulativeCellConstantBetween D hfinite M N σ U θ x ω := by
      change CumulativeCellConstantBetween D hfinite M N σ U θ x
        (SquareIce.translate (-z) (SquareIce.translate z ω)) ↔ _
      rw [hz]
    have hadd : (∑ n ∈ Finset.Ico (M + 1) (N + 1),
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
          (cellAnchor U θ' x') (SquareIce.translate z ω)) =
        cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω := by
      rw [hθ]
      rfl
    have hdata := cellFaceData_cumulativeOriginal_translate_phase
      D hfinite M σ U θ x ω
    by_cases hp : CumulativeCellConstantBetween D hfinite M N σ U θ x ω
    · have ha : SquareIce.translate z ω ∈ A := hmem.mpr hp
      have hp' : ω ∈ {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω} := hp
      simp only [g, Set.indicator_of_mem ha, Set.indicator_of_mem hp']
      unfold observableCoarse CelisoDuality.cellCoarse
      change -2 * inner ℝ (potentialShearDatum P)
        (coarseOperator ν hν (Rect.streamOperator U
          (cellFaceData U θ' x' (fun y => cumulativeOriginalNormalizedValue D hfinite M y
            (SquareIce.translate z ω)))) (datumConstant U) (Rect.potZero U) (Rect.solZero U) P) *
        (∑ n ∈ Finset.Ico (M + 1) (N + 1),
          AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
            (cellAnchor U θ' x') (SquareIce.translate z ω)) = _
      rw [hdata, hadd]
      ring
    · have ha : SquareIce.translate z ω ∉ A := fun ha => hp (hmem.mp ha)
      have hp' : ω ∉ {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω} := hp
      simp only [g, Set.indicator_of_notMem ha, Set.indicator_of_notMem hp']
  calc
    _ = ∫ ω, g (SquareIce.translate z ω) ∂D.π :=
      integral_congr_ae (ae_of_all _ (fun ω => (hpoint ω).symm))
    _ = 0 := htrans

end
end SquareIce.ComponentBandBridge.CumulativeChangingCellAddedSignResampling
