import SquareIce.Components.ShiftedActualBand
import SquareIce.Components.ActualBandMeasurability
import SquareIce.Components.ActualBandRealization

/-!
# Marked actual-band observables and their shifted-seed covariance

A literal `ActualBandData.value` does not have fixed-family translation
covariance: an even spatial translation also translates the component seeds.
This module keeps that marked family explicit.  It constructs the bounded
measurable observable at every fixed face without any covariance premise, and
proves the exact `Lp` translation law between `B.shiftedSeeds z` and `B`.

The analytic constructions use only the `StationaryModel` supplied by the
caller.  No stationary Gibbs measure is constructed, and no odd-translation or
phase-switched component covariance is asserted.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce
namespace ComponentBandBridge

open Components InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

/-- Even lattice displacements have zero checkerboard-phase increment. -/
lemma phaseIncrement_eq_zero_of_even {z : Lattice} (hz : EvenFace z) :
    PhaseAugmented.phaseIncrement z = 0 := by
  unfold PhaseAugmented.phaseIncrement
  rw [← Int.cast_add]
  exact hz.intCast_zmod_two

namespace ActualBandData

variable {ι : Type*} (B : ActualBandData ι)

/-- Pointwise finite range in the exact type used by `StationaryCellTrial`.
This does not assert finite range of the whole function `Lattice → ℝ`; for a
finite nonzero marked family that stronger realization is the obstruction
proved in `ActualBandRealization`. -/
noncomputable def finiteRangeValueMap (x : Lattice) :
    InfiniteVolume.StationaryCellTrial.FiniteRangeMap Environment ℝ where
  toFun := fun ω => B.value x ω
  measurable_toFun := B.measurable_value x
  finite_range := B.finite_range_value x

@[simp] lemma finiteRangeValueMap_toFun (x : Lattice) (ω : Environment) :
    (B.finiteRangeValueMap x).toFun ω = B.value x ω := rfl

/-- The exact bounded observable at one fixed face.  Unlike a
`BoundedCovariantFaceField`, this needs no fixed-family covariance hypothesis. -/
noncomputable def stationaryFace (D : StationaryModel) (x : Lattice) :
    StreamBoundedFace D where
  toFun := fun ω => B.value x ω
  measurable_toFun := B.measurable_value x
  bound := B.sameScaleValueBound
  norm_le := B.norm_value_le_sameScaleValueBound x

@[simp] lemma stationaryFace_toFun (D : StationaryModel) (x : Lattice)
    (ω : Environment) :
    (B.stationaryFace D x).toFun ω = B.value x ω := rfl

/-- The marked band as an element of every stationary `Lp` space. -/
noncomputable def bandLp (D : StationaryModel) (x : Lattice) (p : ℝ≥0∞) :
    Lp ℂ p D.π :=
  (B.stationaryFace D x).toLp p

lemma coeFn_bandLp (D : StationaryModel) (x : Lattice) (p : ℝ≥0∞) :
    B.bandLp D x p =ᵐ[D.π] fun ω => (B.value x ω : ℂ) :=
  (B.stationaryFace D x).coeFn_toLp p

/-- The phase-zero extension of the marked observable to the canonical
checkerboard-phase space.
The component family itself is not fictitiously made phase-independent: the
only translation law proved below is for even displacements, where the phase
increment vanishes. -/
noncomputable def phaseZeroBandLp (D : StationaryModel) (x : Lattice)
    (p : ℝ≥0∞) : Lp ℂ p (law D) := by
  have hm : Measurable (fun a : Ω => (B.value x a.1 : ℂ)) :=
    Complex.measurable_ofReal.comp ((B.measurable_value x).comp measurable_fst)
  exact (MemLp.of_bound hm.aestronglyMeasurable B.sameScaleValueBound
    (ae_of_all _ (fun a => by
      simpa only [Complex.norm_real] using B.norm_value_le_sameScaleValueBound x a.1))).toLp _

lemma coeFn_phaseZeroBandLp (D : StationaryModel) (x : Lattice) (p : ℝ≥0∞) :
    B.phaseZeroBandLp D x p =ᵐ[law D] fun a : Ω => (B.value x a.1 : ℂ) := by
  unfold phaseZeroBandLp
  apply MemLp.coeFn_toLp

/-- Two geometric translations compose with the corresponding two seed
shifts.  The two intermediate `ActualBandData` structures need not be equal;
their literal values compose exactly. -/
theorem value_shiftedSeeds_translate_comp (z w : Lattice)
    (hz : EvenFace z) (hw : EvenFace w) (x : Lattice) (ω : Environment) :
    ((B.shiftedSeeds w hw).shiftedSeeds z hz).value x
        (translate z (translate w ω)) = B.value ((x + z) + w) ω := by
  rw [(B.shiftedSeeds w hw).value_shiftedSeeds_translate z hz,
    B.value_shiftedSeeds_translate w hw]

/-- The same composition written with one geometric displacement. -/
theorem value_shiftedSeeds_translate_add (z w : Lattice)
    (hz : EvenFace z) (hw : EvenFace w) (x : Lattice) (ω : Environment) :
    ((B.shiftedSeeds w hw).shiftedSeeds z hz).value x
        (translate (z + w) ω) = B.value (x + (z + w)) ω := by
  rw [← translate_translate]
  simpa only [add_assoc] using B.value_shiftedSeeds_translate_comp z w hz hw x ω

/-- Fixed-family covariance is precisely the extra identification of the
original band with its shifted-seed band.  It is not a consequence of the
geometric covariance theorem. -/
theorem fixedFamily_covariant_iff_eq_shiftedSeeds (z : Lattice)
    (hz : EvenFace z) :
    (∀ x ω, B.value x (translate z ω) = B.value (x + z) ω) ↔
      (∀ x ω, B.value x ω = (B.shiftedSeeds z hz).value x ω) := by
  constructor
  · intro hcov x ω
    rw [B.value_shiftedSeeds z hz x ω]
    have h := hcov x (translate (-z) ω)
    simpa only [translate_translate, add_neg_cancel, translate_zero] using h
  · intro heq x ω
    rw [← B.value_shiftedSeeds_translate z hz x ω, heq]

/-- Shifting the marked seeds cannot collapse a nonzero band to zero.
The witness on the shifted side is evaluated at the translated face and
environment; this is a geometric statement, not an assertion about `Lp` norm
under an arbitrary measure. -/
theorem nonzero_value_shiftedSeeds_iff (z : Lattice) (hz : EvenFace z) :
    (∃ ω x, B.value x ω ≠ 0) ↔
      ∃ ω x, (B.shiftedSeeds z hz).value x ω ≠ 0 := by
  constructor
  · rintro ⟨ω, x, hx⟩
    refine ⟨translate z ω, x - z, ?_⟩
    rw [B.value_shiftedSeeds_translate]
    simpa only [sub_add_cancel] using hx
  · rintro ⟨ω, x, hx⟩
    rw [B.value_shiftedSeeds z hz x ω] at hx
    exact ⟨translate (-z) ω, x + z, hx⟩

/-- Pointwise covariance of the translated bounded observable.  The band on
the left has shifted seeds; no equality with the original band is required. -/
theorem stationaryFace_translate_shiftedSeeds (D : StationaryModel)
    (z : Lattice) (hz : EvenFace z) (x : Lattice) (ω : Environment) :
    (((B.shiftedSeeds z hz).stationaryFace D x).translate z).toFun ω =
      (B.stationaryFace D (x + z)).toFun ω := by
  exact B.value_shiftedSeeds_translate z hz x ω

/-- **Marked-index `Lp` covariance.**  Translation turns the band with seeds
`B.seed i - z` into the original band at the translated face.  Stationarity is
used only to implement the genuine `Lp` precomposition isometry. -/
theorem streamTranslateLp_bandLp_shiftedSeeds (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : Lattice) (hz : EvenFace z) (x : Lattice) :
    streamTranslateLp D p z ((B.shiftedSeeds z hz).bandLp D x p) =
      B.bandLp D (x + z) p := by
  apply Lp.ext
  filter_upwards [coeFn_streamTranslateLp D p z
      ((B.shiftedSeeds z hz).bandLp D x p),
    B.coeFn_bandLp D (x + z) p,
    (D.stationary z).quasiMeasurePreserving.tendsto_ae.eventually
      ((B.shiftedSeeds z hz).coeFn_bandLp D x p)] with ω htrans hright hleft
  rw [htrans, hleft, hright]
  exact congrArg (fun r : ℝ => (r : ℂ)) (B.value_shiftedSeeds_translate z hz x ω)

/-- The norm identity across the marked orbit is immediate from the exact
translation law; no spatial stationarity of a fixed marked family is claimed. -/
theorem norm_bandLp_shiftedSeeds (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : Lattice) (hz : EvenFace z) (x : Lattice) :
    ‖(B.shiftedSeeds z hz).bandLp D x p‖ = ‖B.bandLp D (x + z) p‖ := by
  have h := congrArg norm (B.streamTranslateLp_bandLp_shiftedSeeds D p z hz x)
  simpa only [norm_streamTranslateLp] using h

local instance fact_one_le_four_marked_band : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The marked band can be inserted directly into the first stationary cell
flux estimate.  Covariance is not a premise of `flx1`. -/
theorem flx1_bandLp (D : StationaryModel) (x : Lattice) {m : ℝ}
    (hm : 0 < m) (u : Lp ℂ 4 D.π) :
    streamDualNorm D hm
        (streamOperator D (B.stationaryFace D x) (fourToTwo D u)) ≤
      16 * ‖B.bandLp D x 4‖ * streamGradientNorm D 4 u := by
  exact flx1 D (B.stationaryFace D x) hm u

/-- The marked band can likewise be inserted directly into the second flux
estimate, with its actual stationary increments. -/
theorem flx2_bandLp (D : StationaryModel) (x : Lattice) {m : ℝ}
    (hm : 0 < m) (u : Lp ℂ 4 D.π) :
    streamDualNorm D hm
        (streamOperator D (B.stationaryFace D x) (fourToTwo D u)) ≤
      16 * Real.sqrt 2 * streamDFaceNorm D (B.stationaryFace D x) * ‖u‖ := by
  exact flx2 D (B.stationaryFace D x) hm u

/-- The genuine first phase-field corrector estimate applies to a marked band
without a fixed-family realization. -/
theorem norm_streamCorrectorOne_phaseZeroBandLp (D : StationaryModel)
    (x : Lattice) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorOne D p μ (B.phaseZeroBandLp D x p)‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖B.phaseZeroBandLp D x p‖ := by
  exact norm_streamCorrectorOne_le D p hμ (B.phaseZeroBandLp D x p)

/-- The genuine second phase-field corrector estimate for the same marked
observable. -/
theorem norm_streamCorrectorTwo_phaseZeroBandLp (D : StationaryModel)
    (x : Lattice) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorTwo D p μ (B.phaseZeroBandLp D x p)‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖B.phaseZeroBandLp D x p‖ := by
  exact norm_streamCorrectorTwo_le D p hμ (B.phaseZeroBandLp D x p)

/-- Even marked-index covariance on the actual phase-augmented stationary
space.  The phase coordinate is unchanged because `z` is even. -/
theorem translateLp_phaseZeroBandLp_shiftedSeeds (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : Lattice) (hz : EvenFace z) (x : Lattice) :
    PhaseAugmented.translateLp D p z
        ((B.shiftedSeeds z hz).phaseZeroBandLp D x p) =
      B.phaseZeroBandLp D (x + z) p := by
  apply Lp.ext
  filter_upwards [PhaseAugmented.coeFn_translateLp D p z
      ((B.shiftedSeeds z hz).phaseZeroBandLp D x p),
    B.coeFn_phaseZeroBandLp D (x + z) p,
    PhaseAugmented.ae_comp (PhaseAugmented.measurePreserving_augTranslate D z)
      ((B.shiftedSeeds z hz).coeFn_phaseZeroBandLp D x p)] with a htrans hright hleft
  rw [htrans, hleft, hright]
  rcases a with ⟨ω, σ⟩
  simpa only [PhaseAugmented.augTranslate, phaseIncrement_eq_zero_of_even hz,
    zero_add] using
    congrArg (fun r : ℝ => (r : ℂ)) (B.value_shiftedSeeds_translate z hz x ω)

/-- Phase-space norm covariance along the even marked orbit. -/
theorem norm_phaseZeroBandLp_shiftedSeeds (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : Lattice) (hz : EvenFace z) (x : Lattice) :
    ‖(B.shiftedSeeds z hz).phaseZeroBandLp D x p‖ =
      ‖B.phaseZeroBandLp D (x + z) p‖ := by
  have h := congrArg norm (B.translateLp_phaseZeroBandLp_shiftedSeeds D p z hz x)
  simpa only [PhaseAugmented.norm_translateLp] using h

end ActualBandData

end
end ComponentBandBridge
end SquareIce
