import SquareIce.InfiniteVolume.JointCelmass2Comparison
import SquareIce.Components.Bands.BoundedActualBand
import SquareIce.Components.Moments.BandMoments

/-!
# A literal actual-component band inside the omitted stream

Two finite-range cutoffs determine the bounded band `outer - inner`.  This file
proves the exact three-coefficient decomposition of the omitted stream and the
axis-weighted forcing budget across that band.  When the difference is the
literal signed actual component band, each coefficient is expanded in the
actual active components and their DKKLM potentials.  No radius-tail or
independence assertion is included.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.ComponentBandBridge

noncomputable section

variable (D : StationaryModel)

/-- The bounded band between two covariant cutoffs.  Its order is
`outer - inner`, so it is the term added when passing from the inner omitted
remainder to the outer omitted remainder. -/
noncomputable def cutoffBandFace (inner outer : FiniteRangeFaceField) :
    StreamBoundedFace D :=
  streamFaceSub D (cutoffFace D outer) (cutoffFace D inner)

@[simp] lemma cutoffBandFace_complex (inner outer : FiniteRangeFaceField)
    (ω : Environment) :
    (cutoffBandFace D inner outer).complex ω =
      (outer.data.toFun ω 0 : ℂ) - inner.data.toFun ω 0 := by
  simp [cutoffBandFace, streamFaceSub_complex]

lemma cutoffBandFace_complex_translate (inner outer : FiniteRangeFaceField)
    (ω : Environment) (z : Lattice) :
    (cutoffBandFace D inner outer).complex (translate z ω) =
      (outer.data.toFun ω z : ℂ) - inner.data.toFun ω z := by
  rw [cutoffBandFace_complex]
  simp [FiniteRangeFaceField.covariant]

/-- The first omitted coefficient, split through any larger cutoff. -/
theorem omittedNegYFace_inner_toLp (inner outer : FiniteRangeFaceField)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (omittedNegYFace D (cutoffFace D inner)).toLp p =
      (omittedNegYFace D (cutoffFace D outer)).toLp p +
        ((cutoffBandFace D inner outer).increment (-step 1)).toLp p := by
  apply Lp.ext
  filter_upwards [
      (omittedNegYFace D (cutoffFace D inner)).coeFn_toLp p,
      Lp.coeFn_add ((omittedNegYFace D (cutoffFace D outer)).toLp p)
        (((cutoffBandFace D inner outer).increment (-step 1)).toLp p),
      (omittedNegYFace D (cutoffFace D outer)).coeFn_toLp p,
      ((cutoffBandFace D inner outer).increment (-step 1)).coeFn_toLp p]
    with ω hin hadd hout hband
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hin, hout, hband]
  simp [omittedNegYFace, streamFaceSub_complex, cutoffBandFace,
    StreamBoundedFace.complex_increment]
  ring

/-- The second omitted coefficient, split through any larger cutoff. -/
theorem omittedNegXFace_inner_toLp (inner outer : FiniteRangeFaceField)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (omittedNegXFace D (cutoffFace D inner)).toLp p =
      (omittedNegXFace D (cutoffFace D outer)).toLp p +
        ((cutoffBandFace D inner outer).increment (-step 0)).toLp p := by
  apply Lp.ext
  filter_upwards [
      (omittedNegXFace D (cutoffFace D inner)).coeFn_toLp p,
      Lp.coeFn_add ((omittedNegXFace D (cutoffFace D outer)).toLp p)
        (((cutoffBandFace D inner outer).increment (-step 0)).toLp p),
      (omittedNegXFace D (cutoffFace D outer)).coeFn_toLp p,
      ((cutoffBandFace D inner outer).increment (-step 0)).coeFn_toLp p]
    with ω hin hadd hout hband
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hin, hout, hband]
  simp [omittedNegXFace, streamFaceSub_complex, cutoffBandFace,
    StreamBoundedFace.complex_increment]
  ring

/-- The diagonal omitted coefficient, split through any larger cutoff. -/
theorem omittedNegDiagonalFace_inner_toLp (inner outer : FiniteRangeFaceField)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (omittedNegDiagonalFace D (cutoffFace D inner)).toLp p =
      (omittedNegDiagonalFace D (cutoffFace D outer)).toLp p +
        ((cutoffBandFace D inner outer).increment (-(step 0 + step 1))).toLp p := by
  apply Lp.ext
  filter_upwards [
      (omittedNegDiagonalFace D (cutoffFace D inner)).coeFn_toLp p,
      Lp.coeFn_add ((omittedNegDiagonalFace D (cutoffFace D outer)).toLp p)
        (((cutoffBandFace D inner outer).increment (-(step 0 + step 1))).toLp p),
      (omittedNegDiagonalFace D (cutoffFace D outer)).coeFn_toLp p,
      ((cutoffBandFace D inner outer).increment (-(step 0 + step 1))).coeFn_toLp p]
    with ω hin hadd hout hband
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hin, hout, hband]
  simp [omittedNegDiagonalFace, streamFaceSub_complex, cutoffBandFace,
    StreamBoundedFace.complex_increment]
  ring

/-- Exact additive datum forcing of the cutoff band. -/
theorem omittedForcing_inner (inner outer : FiniteRangeFaceField) (xi : Axis → ℝ) :
    omittedForcing D (cutoffFace D inner) xi =
      omittedForcing D (cutoffFace D outer) xi +
        streamForcing D (cutoffBandFace D inner outer) xi := by
  rw [omittedForcing_eq_remainder, omittedForcing_eq_remainder,
    streamForcing_eq_increments, omittedNegYFace_inner_toLp,
    omittedNegXFace_inner_toLp, omittedNegDiagonalFace_inner_toLp]
  module

/-- Exact additive strong stream operator of the cutoff band. -/
theorem omittedStreamOperator_inner (inner outer : FiniteRangeFaceField) :
    omittedStreamOperator D (cutoffFace D inner) =
      omittedStreamOperator D (cutoffFace D outer) +
        streamOperator D (cutoffBandFace D inner outer) := by
  unfold omittedStreamOperator cutoffBandFace
  have hmul : D.mulL
      ((streamFaceSub D (cutoffFace D outer) (cutoffFace D inner)).toLp ∞) =
      D.mulL ((cutoffFace D outer).toLp ∞) - D.mulL ((cutoffFace D inner).toLp ∞) := by
    rw [streamFaceSub_toLp]
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [
        D.coeFn_mulL ((cutoffFace D outer).toLp ∞ - (cutoffFace D inner).toLp ∞) v,
        Lp.coeFn_sub (D.mulL ((cutoffFace D outer).toLp ∞) v)
          (D.mulL ((cutoffFace D inner).toLp ∞) v),
        D.coeFn_mulL ((cutoffFace D outer).toLp ∞) v,
        D.coeFn_mulL ((cutoffFace D inner).toLp ∞) v,
        Lp.coeFn_sub ((cutoffFace D outer).toLp ∞) ((cutoffFace D inner).toLp ∞)]
      with ω hleft hout hO hI hcoeff
    rw [sub_apply, hout]
    simp only [Pi.sub_apply]
    rw [hleft, hO, hI, hcoeff]
    simp only [Pi.sub_apply]
    ring
  unfold streamOperator
  rw [hmul]
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  abel


local instance actualBandFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The three coefficients entering the `L⁴` stream budget of a band. -/
def bandFaceL4 (β : StreamBoundedFace D) : ℝ :=
  ‖(β.increment (-step 1)).toLp 4‖ + ‖(β.increment (-step 0)).toLp 4‖ +
    ‖(β.increment (-(step 0 + step 1))).toLp 4‖

/-- The two-axis `L²` forcing amplitude of a band.  The `xi₀+xi₁` and
`xi₀-xi₁` channels are kept separate. -/
def bandAxisL2 (β : StreamBoundedFace D) (xi : Axis → ℝ) : ℝ :=
  |xi 0 + xi 1| *
      (‖(β.increment (-step 1)).toLp 2‖ + ‖(β.increment (-step 0)).toLp 2‖) +
    |xi 0 - xi 1| * ‖(β.increment (-(step 0 + step 1))).toLp 2‖

lemma bandFaceL4_nonneg (β : StreamBoundedFace D) : 0 ≤ bandFaceL4 D β := by
  unfold bandFaceL4
  positivity

lemma bandAxisL2_nonneg (β : StreamBoundedFace D) (xi : Axis → ℝ) :
    0 ≤ bandAxisL2 D β xi := by
  unfold bandAxisL2
  positivity

/-- The literal omitted `L⁴` quantity splits into an outer remainder and the
three band increments, with no loss other than the triangle inequality. -/
theorem omittedStreamFaceNorm_inner_le (inner outer : FiniteRangeFaceField) :
    omittedStreamFaceNorm D (cutoffFace D inner) ≤
      omittedStreamFaceNorm D (cutoffFace D outer) +
        bandFaceL4 D (cutoffBandFace D inner outer) := by
  have hy : ‖(omittedNegYFace D (cutoffFace D inner)).toLp 4‖ ≤
      ‖(omittedNegYFace D (cutoffFace D outer)).toLp 4‖ +
        ‖((cutoffBandFace D inner outer).increment (-step 1)).toLp 4‖ := by
    rw [omittedNegYFace_inner_toLp]
    exact norm_add_le _ _
  have hx : ‖(omittedNegXFace D (cutoffFace D inner)).toLp 4‖ ≤
      ‖(omittedNegXFace D (cutoffFace D outer)).toLp 4‖ +
        ‖((cutoffBandFace D inner outer).increment (-step 0)).toLp 4‖ := by
    rw [omittedNegXFace_inner_toLp]
    exact norm_add_le _ _
  have hd : ‖(omittedNegDiagonalFace D (cutoffFace D inner)).toLp 4‖ ≤
      ‖(omittedNegDiagonalFace D (cutoffFace D outer)).toLp 4‖ +
        ‖((cutoffBandFace D inner outer).increment (-(step 0 + step 1))).toLp 4‖ := by
    rw [omittedNegDiagonalFace_inner_toLp]
    exact norm_add_le _ _
  unfold omittedStreamFaceNorm bandFaceL4
  linarith

/-- The axis-specific `N2xi` forcing amplitude also splits into the outer
remainder and the band, preserving both axis weights. -/
theorem celmass2N2xi_inner_le (inner outer : FiniteRangeFaceField) (P : FiniteCell.Datum2) :
    celmass2N2xi D inner P ≤ celmass2N2xi D outer P +
      bandAxisL2 D (cutoffBandFace D inner outer)
        (fun i => (WithLp.fst P).ofLp i) := by
  let xi := fun i => (WithLp.fst P).ofLp i
  have hy : ‖(omittedNegYFace D (cutoffFace D inner)).toLp 2‖ ≤
      ‖(omittedNegYFace D (cutoffFace D outer)).toLp 2‖ +
        ‖((cutoffBandFace D inner outer).increment (-step 1)).toLp 2‖ := by
    rw [omittedNegYFace_inner_toLp]
    exact norm_add_le _ _
  have hx : ‖(omittedNegXFace D (cutoffFace D inner)).toLp 2‖ ≤
      ‖(omittedNegXFace D (cutoffFace D outer)).toLp 2‖ +
        ‖((cutoffBandFace D inner outer).increment (-step 0)).toLp 2‖ := by
    rw [omittedNegXFace_inner_toLp]
    exact norm_add_le _ _
  have hd : ‖(omittedNegDiagonalFace D (cutoffFace D inner)).toLp 2‖ ≤
      ‖(omittedNegDiagonalFace D (cutoffFace D outer)).toLp 2‖ +
        ‖((cutoffBandFace D inner outer).increment (-(step 0 + step 1))).toLp 2‖ := by
    rw [omittedNegDiagonalFace_inner_toLp]
    exact norm_add_le _ _
  unfold celmass2N2xi bandAxisL2
  dsimp only
  change |xi 0 + xi 1| * _ + |xi 0 - xi 1| * _ ≤
    (|xi 0 + xi 1| * _ + |xi 0 - xi 1| * _) +
      (|xi 0 + xi 1| * _ + |xi 0 - xi 1| * _)
  calc
    _ ≤ |xi 0 + xi 1| *
          ((‖(omittedNegYFace D (cutoffFace D outer)).toLp 2‖ +
            ‖((cutoffBandFace D inner outer).increment (-step 1)).toLp 2‖) +
           (‖(omittedNegXFace D (cutoffFace D outer)).toLp 2‖ +
            ‖((cutoffBandFace D inner outer).increment (-step 0)).toLp 2‖)) +
        |xi 0 - xi 1| *
          (‖(omittedNegDiagonalFace D (cutoffFace D outer)).toLp 2‖ +
            ‖((cutoffBandFace D inner outer).increment (-(step 0 + step 1))).toLp 2‖) := by
      gcongr
    _ = _ := by ring

/-- Two literal covariant cutoffs whose difference is the actual signed
component band at every face.  This equality is the entire geometric input;
there are no probabilistic fields or duplicate component classes. -/
structure ActualCutoffBand {ι : Type*} (B : ActualBandData ι) where
  inner : FiniteRangeFaceField
  outer : FiniteRangeFaceField
  value_eq : ∀ (ω : Environment) (z : Lattice),
    outer.data.toFun ω z - inner.data.toFun ω z = B.value z ω

namespace ActualCutoffBand

variable {ι : Type*} {B : ActualBandData ι} (A : ActualCutoffBand B)

/-- The bounded stream face of the actual cutoff band. -/
noncomputable def face : StreamBoundedFace D :=
  cutoffBandFace D A.inner A.outer

@[simp] lemma face_apply (ω : Environment) :
    (A.face D).complex ω = (B.value 0 ω : ℂ) := by
  simp only [face]
  rw [cutoffBandFace_complex, ← Complex.ofReal_sub, A.value_eq]

@[simp] lemma face_translate (ω : Environment) (z : Lattice) :
    (A.face D).complex (translate z ω) = (B.value z ω : ℂ) := by
  simp only [face]
  rw [cutoffBandFace_complex_translate, ← Complex.ofReal_sub, A.value_eq]

/-- Every band increment is the difference of two literal finite sums of
actual odd spins times actual component potentials. -/
theorem face_increment_eq_actualComponents (ω : Environment) (z : Lattice) :
    ((A.face D).increment z).complex ω =
      (((∑ i ∈ B.components z ω,
          (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
            (componentPotential (normalizedHeight ω) (B.seed i)
              (B.finiteComponent ω i) z : ℝ)) -
        (∑ i ∈ B.components 0 ω,
          (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
            (componentPotential (normalizedHeight ω) (B.seed i)
              (B.finiteComponent ω i) 0 : ℝ)) : ℝ) : ℂ) := by
  rw [StreamBoundedFace.complex_increment, face_translate, face_apply,
    B.value_eq_sum, B.value_eq_sum, Complex.ofReal_sub]

/-- The `-e₁` coefficient in the actual component expansion. -/
theorem negY_eq_actualComponents (ω : Environment) :
    ((A.face D).increment (-step 1)).complex ω =
      (((∑ i ∈ B.components (-step 1) ω,
          (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
            (componentPotential (normalizedHeight ω) (B.seed i)
              (B.finiteComponent ω i) (-step 1) : ℝ)) -
        (∑ i ∈ B.components 0 ω,
          (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
            (componentPotential (normalizedHeight ω) (B.seed i)
              (B.finiteComponent ω i) 0 : ℝ)) : ℝ) : ℂ) :=
  A.face_increment_eq_actualComponents D ω (-step 1)

/-- The `-e₀` coefficient in the actual component expansion. -/
theorem negX_eq_actualComponents (ω : Environment) :
    ((A.face D).increment (-step 0)).complex ω =
      (((∑ i ∈ B.components (-step 0) ω,
          (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
            (componentPotential (normalizedHeight ω) (B.seed i)
              (B.finiteComponent ω i) (-step 0) : ℝ)) -
        (∑ i ∈ B.components 0 ω,
          (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
            (componentPotential (normalizedHeight ω) (B.seed i)
              (B.finiteComponent ω i) 0 : ℝ)) : ℝ) : ℂ) :=
  A.face_increment_eq_actualComponents D ω (-step 0)

/-- The diagonal coefficient in the actual component expansion. -/
theorem negDiagonal_eq_actualComponents (ω : Environment) :
    ((A.face D).increment (-(step 0 + step 1))).complex ω =
      (((∑ i ∈ B.components (-(step 0 + step 1)) ω,
          (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
            (componentPotential (normalizedHeight ω) (B.seed i)
              (B.finiteComponent ω i) (-(step 0 + step 1)) : ℝ)) -
        (∑ i ∈ B.components 0 ω,
          (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
            (componentPotential (normalizedHeight ω) (B.seed i)
              (B.finiteComponent ω i) 0 : ℝ)) : ℝ) : ℂ) :=
  A.face_increment_eq_actualComponents D ω (-(step 0 + step 1))

/-- Probability normalization and the proved component-cardinality/radius
bound give a uniform `Lᵖ` estimate for every actual band increment. -/
theorem norm_increment_toLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : Lattice) :
    ‖((A.face D).increment z).toLp p‖ ≤ 2 * B.sameScaleValueBound := by
  have h := Lp.norm_le_of_ae_bound (μ := D.π)
    (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) B.sameScaleValueBound_nonneg)
    (f := ((A.face D).increment z).toLp p) ?_
  · simpa [measureUnivNNReal, coe_measureUnivNNReal,
      IsProbabilityMeasure.measure_univ] using h
  filter_upwards [((A.face D).increment z).coeFn_toLp p] with ω hω
  rw [hω]
  rw [StreamBoundedFace.complex_increment, face_translate, face_apply]
  have hz : ‖(B.value z ω : ℂ)‖ ≤ B.sameScaleValueBound := by
    simpa only [Complex.norm_real] using B.norm_value_le_sameScaleValueBound z ω
  have h0 : ‖(B.value 0 ω : ℂ)‖ ≤ B.sameScaleValueBound := by
    simpa only [Complex.norm_real] using B.norm_value_le_sameScaleValueBound 0 ω
  calc
    ‖(B.value z ω : ℂ) - (B.value 0 ω : ℂ)‖ ≤
        ‖(B.value z ω : ℂ)‖ + ‖(B.value 0 ω : ℂ)‖ := norm_sub_le _ _
    _ ≤ B.sameScaleValueBound + B.sameScaleValueBound := add_le_add hz h0
    _ = 2 * B.sameScaleValueBound := by ring

/-- The actual component band contribution to `N4` is bounded by six times
its explicit same-scale amplitude. -/
theorem bandFaceL4_le_six_sameScaleValueBound :
    bandFaceL4 D (A.face D) ≤ 6 * B.sameScaleValueBound := by
  have hy := A.norm_increment_toLp_le D 4 (-step 1)
  have hx := A.norm_increment_toLp_le D 4 (-step 0)
  have hd := A.norm_increment_toLp_le D 4 (-(step 0 + step 1))
  unfold bandFaceL4
  linarith

/-- The actual component band contribution to the axis-weighted `L²` datum
forcing, with the two axis channels and normalization retained. -/
theorem bandAxisL2_le_sameScaleValueBound (xi : Axis → ℝ) :
    bandAxisL2 D (A.face D) xi ≤
      2 * B.sameScaleValueBound * (2 * |xi 0 + xi 1| + |xi 0 - xi 1|) := by
  have hy := A.norm_increment_toLp_le D 2 (-step 1)
  have hx := A.norm_increment_toLp_le D 2 (-step 0)
  have hd := A.norm_increment_toLp_le D 2 (-(step 0 + step 1))
  unfold bandAxisL2
  calc
    _ ≤ |xi 0 + xi 1| *
          (2 * B.sameScaleValueBound + 2 * B.sameScaleValueBound) +
        |xi 0 - xi 1| * (2 * B.sameScaleValueBound) := by gcongr
    _ = _ := by ring

/-- Literal `celmass2N4`: the inner cutoff residual is controlled by the outer
residual plus the explicit actual-band contribution. -/
theorem celmass2N4_inner_le_actualBand :
    celmass2N4 D A.inner ≤ celmass2N4 D A.outer + bandFaceL4 D (A.face D) := by
  simpa only [celmass2N4, face] using omittedStreamFaceNorm_inner_le D A.inner A.outer

/-- Numerical `N4` bound obtained from actual component geometry alone. -/
theorem celmass2N4_inner_le_outer_add_six_sameScaleValueBound :
    celmass2N4 D A.inner ≤ celmass2N4 D A.outer + 6 * B.sameScaleValueBound :=
  (A.celmass2N4_inner_le_actualBand D).trans
    (add_le_add le_rfl (A.bandFaceL4_le_six_sameScaleValueBound D))

/-- Literal `celmass2N2xi`: outer tail plus the actual two-axis band term. -/
theorem celmass2N2xi_inner_le_actualBand (P : FiniteCell.Datum2) :
    celmass2N2xi D A.inner P ≤ celmass2N2xi D A.outer P +
      bandAxisL2 D (A.face D) (fun i => (WithLp.fst P).ofLp i) := by
  simpa only [face] using celmass2N2xi_inner_le D A.inner A.outer P

/-- Numerical two-axis `N2xi` bound from actual component geometry alone. -/
theorem celmass2N2xi_inner_le_outer_add_sameScaleValueBound (P : FiniteCell.Datum2) :
    celmass2N2xi D A.inner P ≤ celmass2N2xi D A.outer P +
      2 * B.sameScaleValueBound *
        (2 * |(WithLp.fst P).ofLp 0 + (WithLp.fst P).ofLp 1| +
          |(WithLp.fst P).ofLp 0 - (WithLp.fst P).ofLp 1|) :=
  (A.celmass2N2xi_inner_le_actualBand D P).trans
    (add_le_add le_rfl (A.bandAxisL2_le_sameScaleValueBound D
      (fun i => (WithLp.fst P).ofLp i)))


end ActualCutoffBand

namespace SourceActualBand

variable {ι : Type*} (B : ActualBandData ι)

/-- The source cutoff field on the actual finite marked family, using actual
radii, potentials and odd-spin signs. -/
noncomputable def sourceCutoffValue [Fintype ι] [DecidableEq ι]
    (R : ℝ) (x : Lattice) (ω : Environment) : ℝ :=
  BandMoments.field Finset.univ
    (fun i => dualRadius (normalizedHeight ω) (B.seed i) (B.finiteComponent ω i))
    (BandMoments.cutoffInterval R)
    (fun i => (componentPotential (normalizedHeight ω) (B.seed i)
      (B.finiteComponent ω i) x : ℝ)) (B.signs ω)

/-- The actual band is not merely analogous to the generic source primitive:
it is literally its finite field on `(scale, 2*scale]`, including zero-valued
potentials inside that radius band. -/
theorem value_eq_sourceBand [Fintype ι] [DecidableEq ι]
    (x : Lattice) (ω : Environment) :
    B.value x ω = BandMoments.field Finset.univ
      (fun i => dualRadius (normalizedHeight ω) (B.seed i) (B.finiteComponent ω i))
      (BandMoments.bandInterval B.scale (2 * B.scale))
      (fun i => (componentPotential (normalizedHeight ω) (B.seed i)
        (B.finiteComponent ω i) x : ℝ)) (B.signs ω) := by
  classical
  unfold ActualBandData.value BandMoments.field ComponentSigns.band
  apply Finset.sum_subset
  · intro i hi
    apply BandMoments.mem_selected.mpr
    exact ⟨Finset.mem_univ i, (B.mem_components.mp hi).2⟩
  · intro i hiBand hiActive
    have hiBand' := BandMoments.mem_selected.mp hiBand
    have hz : componentPotential (normalizedHeight ω) (B.seed i)
        (B.finiteComponent ω i) x = 0 := by
      by_contra hn
      exact hiActive ((B.mem_components).mpr ⟨hn, hiBand'.2⟩)
    simp [hz]

/-- Exact source cutoff subtraction for the actual same-scale band. -/
theorem sourceCutoffValue_twoScale_sub_scale [Fintype ι] [DecidableEq ι]
    (hscale : 1 ≤ B.scale) (x : Lattice) (ω : Environment) :
    sourceCutoffValue B (2 * B.scale) x ω - sourceCutoffValue B B.scale x ω =
      B.value x ω := by
  rw [sourceCutoffValue, sourceCutoffValue,
    BandMoments.field_cutoff_sub Finset.univ _ _ _ hscale (by linarith)]
  exact (value_eq_sourceBand B x ω).symm

end SourceActualBand

end
end SquareIce.InfiniteVolume.StationaryModel
