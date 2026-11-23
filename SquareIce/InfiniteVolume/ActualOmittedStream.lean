import SquareIce.InfiniteVolume.ScaledResponseGate

/-!
# The actual full stream and its cutoff remainder in strong form

The full height is not a stationary `L²` observable.  Nevertheless its three
values needed by the strong increment identity are bounded arrow observables.
We construct them as `StreamBoundedFace`s and prove the literal three-term
increment identity for `fullStream`.  This supplies a strong dual estimate
without treating the full height as a bounded stationary face.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

local instance omittedStreamFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable (D : StationaryModel)

lemma norm_arrow_real (i : Axis) (ω : Environment) (x : Lattice) :
    ‖(arrow i ω x : ℝ)‖ = 1 := by
  rcases arrow_pm i ω x with h | h <;> rw [h] <;> norm_num

/-- The value `h(-e₁)` as a bounded real arrow observable. -/
def fullHeightNegYFace : StreamBoundedFace D where
  toFun ω := -(arrow 0 ω 0 : ℝ)
  measurable_toFun := (Int.cast_continuous.measurable.comp (measurable_arrow 0 0)).neg
  bound := 1
  norm_le ω := by
    rw [norm_neg, norm_arrow_real]

/-- The value `h(-e₀)` as a bounded real arrow observable. -/
def fullHeightNegXFace : StreamBoundedFace D where
  toFun ω := (arrow 1 ω 0 : ℝ)
  measurable_toFun := Int.cast_continuous.measurable.comp (measurable_arrow 1 0)
  bound := 1
  norm_le ω := by
    rw [norm_arrow_real]

/-- The value `h(-e₀-e₁)` as a bounded real arrow observable. -/
def fullHeightNegDiagonalFace : StreamBoundedFace D where
  toFun ω := -(arrow 0 ω 0 : ℝ) + (arrow 1 ω (-step 1) : ℝ)
  measurable_toFun :=
    (Int.cast_continuous.measurable.comp (measurable_arrow 0 0)).neg.add
      (Int.cast_continuous.measurable.comp (measurable_arrow 1 (-step 1)))
  bound := 2
  norm_le ω := by
    calc
      ‖-(arrow 0 ω 0 : ℝ) + (arrow 1 ω (-step 1) : ℝ)‖ ≤
          ‖-(arrow 0 ω 0 : ℝ)‖ + ‖(arrow 1 ω (-step 1) : ℝ)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by
        apply add_le_add
        · rw [norm_neg, norm_arrow_real]
        · rw [norm_arrow_real]
      _ = 2 := by norm_num

@[simp] lemma fullHeightNegYFace_complex (ω : Environment) :
    (fullHeightNegYFace D).complex ω = -(arrow 0 ω 0 : ℂ) := by
  simp [StreamBoundedFace.complex, fullHeightNegYFace]

@[simp] lemma fullHeightNegXFace_complex (ω : Environment) :
    (fullHeightNegXFace D).complex ω = (arrow 1 ω 0 : ℂ) := by
  simp [StreamBoundedFace.complex, fullHeightNegXFace]

@[simp] lemma fullHeightNegDiagonalFace_complex (ω : Environment) :
    (fullHeightNegDiagonalFace D).complex ω =
      -(arrow 0 ω 0 : ℂ) + (arrow 1 ω (-step 1) : ℂ) := by
  simp [StreamBoundedFace.complex, fullHeightNegDiagonalFace]

/-- The three arrow faces really are the indicated values of normalized height. -/
lemma fullHeightNegYFace_eq_height (ω : Environment) :
    (fullHeightNegYFace D).complex ω = (normalizedHeight ω (-step 1) : ℂ) := by
  have h := (normalizedHeight_rep ω 0).1
  have hc : (arrow 0 ω 0 : ℂ) =
      (normalizedHeight ω 0 : ℂ) - normalizedHeight ω (0 - step 1) := by
    exact_mod_cast h
  rw [normalizedHeight_zero] at hc
  simp only [Int.cast_zero, zero_sub] at hc
  rw [fullHeightNegYFace_complex, hc]
  simp

lemma fullHeightNegXFace_eq_height (ω : Environment) :
    (fullHeightNegXFace D).complex ω = (normalizedHeight ω (-step 0) : ℂ) := by
  have h := (normalizedHeight_rep ω 0).2
  have hc : (arrow 1 ω 0 : ℂ) =
      (normalizedHeight ω (0 - step 0) : ℂ) - normalizedHeight ω 0 := by
    exact_mod_cast h
  rw [normalizedHeight_zero] at hc
  simp only [Int.cast_zero, sub_zero] at hc
  rw [zero_sub] at hc
  rw [fullHeightNegXFace_complex, hc]

lemma fullHeightNegDiagonalFace_eq_height (ω : Environment) :
    (fullHeightNegDiagonalFace D).complex ω =
      (normalizedHeight ω (-(step 0 + step 1)) : ℂ) := by
  have h0 := (normalizedHeight_rep ω 0).1
  have h1 := (normalizedHeight_rep ω (-step 1)).2
  have h0c : (arrow 0 ω 0 : ℂ) =
      (normalizedHeight ω 0 : ℂ) - normalizedHeight ω (0 - step 1) := by
    exact_mod_cast h0
  have h1c : (arrow 1 ω (-step 1) : ℂ) =
      (normalizedHeight ω (-step 1 - step 0) : ℂ) - normalizedHeight ω (-step 1) := by
    exact_mod_cast h1
  rw [normalizedHeight_zero] at h0c
  simp only [Int.cast_zero, zero_sub] at h0c
  have hz : -step 1 - step 0 = -(step 0 + step 1) := by abel
  rw [hz] at h1c
  rw [fullHeightNegDiagonalFace_complex]
  linear_combination h1c - h0c

/-- A bounded real coefficient times one translate, the building block of the
strong increment decomposition. -/
noncomputable def streamCoefficientOperator (z : Lattice) (χ : StreamBoundedFace D) :
    D.H →L[ℂ] D.H :=
  (D.mulL (χ.toLp ∞)).comp (D.translateL z)

lemma coeFn_streamCoefficientOperator (χ : StreamBoundedFace D) (z : Lattice)
    (v : D.H) :
    streamCoefficientOperator D z χ v =ᵐ[D.π] fun ω =>
      χ.complex ω * v (translate z ω) := by
  filter_upwards [D.coeFn_mulL (χ.toLp ∞) (D.translateL z v),
    χ.coeFn_toLp ∞, D.coeFn_translateL z v] with ω hmul hχ htrans
  change D.mulL (χ.toLp ∞) (D.translateL z v) ω = _
  rw [hmul, hχ, htrans]

/-- The two bounded diagonal differences. -/
lemma coeFn_streamDplus_local (v : D.H) :
    streamDplusLp D 2 v =ᵐ[D.π] fun ω =>
      v (translate (step 0 + step 1) ω) - v ω := by
  change (D.translateL (step 0 + step 1) - ContinuousLinearMap.id ℂ D.H) v =ᵐ[D.π] _
  filter_upwards [Lp.coeFn_sub (D.translateL (step 0 + step 1) v) v,
    D.coeFn_translateL (step 0 + step 1) v] with ω hsub htrans
  change (D.translateL (step 0 + step 1) v - v) ω = _
  rw [hsub]
  simp only [Pi.sub_apply, htrans]

lemma coeFn_streamDminus_local (v : D.H) :
    streamDminusLp D 2 v =ᵐ[D.π] fun ω =>
      v (translate (step 1) ω) - v (translate (step 0) ω) := by
  change (D.translateL (step 1) - D.translateL (step 0)) v =ᵐ[D.π] _
  filter_upwards [Lp.coeFn_sub (D.translateL (step 1) v) (D.translateL (step 0) v),
    D.coeFn_translateL (step 1) v, D.coeFn_translateL (step 0) v] with ω hsub h1 h0
  change (D.translateL (step 1) v - D.translateL (step 0) v) ω = _
  rw [hsub]
  simp only [Pi.sub_apply, h1, h0]

/-- The exact strong increment realization of the actual full stream. -/
noncomputable def fullStreamIncrementRealization : D.H →L[ℂ] D.H :=
  ((streamCoefficientOperator D (-step 1) (fullHeightNegYFace D)).comp
      (streamDplusLp D 2)) -
    ((streamCoefficientOperator D (-step 0) (fullHeightNegXFace D)).comp
      (streamDplusLp D 2)) -
    ((streamCoefficientOperator D (-(step 0 + step 1))
      (fullHeightNegDiagonalFace D)).comp (streamDminusLp D 2))

lemma coeFn_fullStreamIncrementRealization (v : D.H) :
    fullStreamIncrementRealization D v =ᵐ[D.π] fun ω =>
      (fullHeightNegYFace D).complex ω *
          (v (translate (step 0) ω) - v (translate (-step 1) ω)) -
        (fullHeightNegXFace D).complex ω *
          (v (translate (step 1) ω) - v (translate (-step 0) ω)) -
        (fullHeightNegDiagonalFace D).complex ω *
          (v (translate (-step 0) ω) - v (translate (-step 1) ω)) := by
  let A := streamCoefficientOperator D (-step 1) (fullHeightNegYFace D)
      (streamDplusLp D 2 v)
  let B := streamCoefficientOperator D (-step 0) (fullHeightNegXFace D)
      (streamDplusLp D 2 v)
  let C := streamCoefficientOperator D (-(step 0 + step 1))
      (fullHeightNegDiagonalFace D) (streamDminusLp D 2 v)
  filter_upwards [
    Lp.coeFn_sub (A - B) C, Lp.coeFn_sub A B,
    coeFn_streamCoefficientOperator D (fullHeightNegYFace D) (-step 1)
      (streamDplusLp D 2 v),
    coeFn_streamCoefficientOperator D (fullHeightNegXFace D) (-step 0)
      (streamDplusLp D 2 v),
    coeFn_streamCoefficientOperator D (fullHeightNegDiagonalFace D)
      (-(step 0 + step 1)) (streamDminusLp D 2 v),
    D.ae_translate (-step 1) (coeFn_streamDplus_local D v),
    D.ae_translate (-step 0) (coeFn_streamDplus_local D v),
    D.ae_translate (-(step 0 + step 1)) (coeFn_streamDminus_local D v)]
    with ω hout hsub hA hB hC hdp1 hdp0 hdm
  change (A - B - C) ω = _
  rw [hout]
  simp only [Pi.sub_apply]
  rw [hsub]
  simp only [Pi.sub_apply]
  change A ω - B ω - C ω = _
  rw [hA, hB, hC, hdp1, hdp0, hdm]
  simp only [translate_translate]
  have hz1 : step 0 + step 1 + -step 1 = step 0 := by abel
  have hz0 : step 0 + step 1 + -step 0 = step 1 := by abel
  have hzm1 : step 1 + -(step 0 + step 1) = -step 0 := by abel
  have hzm0 : step 0 + -(step 0 + step 1) = -step 1 := by abel
  rw [hz1, hz0, hzm1, hzm0]

/-- The arrow-based full stream is literally the strong three-increment stream. -/
theorem fullStream_eq_incrementRealization :
    D.fullStream = fullStreamIncrementRealization D := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [D.coeFn_fullStream v,
    coeFn_fullStreamIncrementRealization D v] with ω hfull hinc
  rw [hinc, hfull]
  simp only [fullHeightNegYFace_complex, fullHeightNegXFace_complex,
    fullHeightNegDiagonalFace_complex]
  have hi := congrArg (fun z : ℤ => (z : ℂ)) (ω.ice 0)
  push_cast at hi
  change (arrow 0 ω 0 : ℂ) - arrow 0 ω (0 - step 0) +
    (arrow 1 ω 0 - arrow 1 ω (0 - step 1)) = 0 at hi
  have hx : (0 : Lattice) - step 0 = -step 0 := zero_sub _
  have hy : (0 : Lattice) - step 1 = -step 1 := zero_sub _
  rw [hx, hy] at hi
  linear_combination -v (translate (-step 0) ω) * hi

/-- The actual full stream is bounded skew-adjoint. -/
theorem fullStream_skewAdjoint : D.fullStream† = -D.fullStream := by
  rw [D.fullStream_eq_neg_two_skewPart, map_smulₛₗ, D.skewAdjoint_skewPart]
  change (starRingEnd ℂ) (-(2 : ℂ)) • (-D.skewPart) = -(-(2 : ℂ) • D.skewPart)
  rw [map_neg, Complex.conj_ofNat]
  module

lemma fullStream_skew_inner (g u : D.H) :
    ⟪g, D.fullStream u⟫_ℂ = -⟪D.fullStream g, u⟫_ℂ := by
  rw [← D.fullStream.adjoint_inner_left, fullStream_skewAdjoint]
  simp


/-- Probability normalization gives an `L⁴` bound directly from a face bound. -/
lemma norm_streamFace_toLp_four_le (χ : StreamBoundedFace D) (hχ : 0 ≤ χ.bound) :
    ‖χ.toLp 4‖ ≤ χ.bound := by
  have h := Lp.norm_le_of_ae_bound (μ := D.π) hχ (f := χ.toLp 4) ?_
  · simpa [measureUnivNNReal, coe_measureUnivNNReal,
      IsProbabilityMeasure.measure_univ] using h
  · filter_upwards [χ.coeFn_toLp 4] with ω hω
    rw [hω]
    exact χ.norm_complex_le ω

/-- One summand in the strong full-stream estimate after moving the bounded
real coefficient onto the `L⁴` trial. -/
lemma abs_re_inner_streamCoefficientOperator_le (χ : StreamBoundedFace D)
    (z : Lattice) (u : Lp ℂ 4 D.π) (v : D.H) :
    |re ⟪fourToTwo D u, streamCoefficientOperator D z χ v⟫_ℂ| ≤
      ‖χ.toLp 4‖ * ‖u‖ * ‖v‖ := by
  have hself := inner_mulFace_left D χ (fourToTwo D u) (D.translateL z v)
  have heq : ⟪fourToTwo D u, streamCoefficientOperator D z χ v⟫_ℂ =
      ⟪streamProductFour D (χ.toLp 4) u, D.translateL z v⟫_ℂ := by
    simp only [streamCoefficientOperator, ContinuousLinearMap.comp_apply]
    rw [← hself, fourToTwo_mulFace]
  rw [heq]
  calc
    _ ≤ ‖⟪streamProductFour D (χ.toLp 4) u, D.translateL z v⟫_ℂ‖ :=
      RCLike.abs_re_le_norm _
    _ ≤ ‖streamProductFour D (χ.toLp 4) u‖ * ‖D.translateL z v‖ :=
      norm_inner_le_norm _ _
    _ ≤ (‖χ.toLp 4‖ * ‖u‖) * ‖v‖ := by
      rw [D.norm_translateL]
      gcongr
      exact norm_streamProductFour_le D _ _
    _ = ‖χ.toLp 4‖ * ‖u‖ * ‖v‖ := rfl

/-- Raw three-summand weak estimate for the actual full stream. -/
theorem abs_re_inner_fullStream_le_second_raw (u : Lp ℂ 4 D.π) (g : D.H) :
    |re ⟪g, D.fullStream (fourToTwo D u)⟫_ℂ| ≤
      ‖(fullHeightNegYFace D).toLp 4‖ * ‖u‖ * ‖streamDplusLp D 2 g‖ +
      ‖(fullHeightNegXFace D).toLp 4‖ * ‖u‖ * ‖streamDplusLp D 2 g‖ +
      ‖(fullHeightNegDiagonalFace D).toLp 4‖ * ‖u‖ * ‖streamDminusLp D 2 g‖ := by
  have hskew := fullStream_skew_inner D g (fourToTwo D u)
  have hsymm : re ⟪fourToTwo D u, D.fullStream g⟫_ℂ =
      re ⟪D.fullStream g, fourToTwo D u⟫_ℂ := inner_re_symm _ _
  rw [hskew, map_neg, abs_neg, ← hsymm, fullStream_eq_incrementRealization]
  have h1 := abs_re_inner_streamCoefficientOperator_le D (fullHeightNegYFace D)
    (-step 1) u (streamDplusLp D 2 g)
  have h2 := abs_re_inner_streamCoefficientOperator_le D (fullHeightNegXFace D)
    (-step 0) u (streamDplusLp D 2 g)
  have h3 := abs_re_inner_streamCoefficientOperator_le D (fullHeightNegDiagonalFace D)
    (-(step 0 + step 1)) u (streamDminusLp D 2 g)
  simp only [fullStreamIncrementRealization, sub_apply, ContinuousLinearMap.comp_apply,
    inner_sub_right, map_sub]
  have htri (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [← Real.norm_eq_abs] using norm_sub_le x y
  calc
    _ ≤ |re ⟪fourToTwo D u,
          streamCoefficientOperator D (-step 1) (fullHeightNegYFace D)
            (streamDplusLp D 2 g)⟫_ℂ -
        re ⟪fourToTwo D u,
          streamCoefficientOperator D (-step 0) (fullHeightNegXFace D)
            (streamDplusLp D 2 g)⟫_ℂ| +
        |re ⟪fourToTwo D u,
          streamCoefficientOperator D (-(step 0 + step 1)) (fullHeightNegDiagonalFace D)
            (streamDminusLp D 2 g)⟫_ℂ| := htri _ _
    _ ≤ (|re ⟪fourToTwo D u,
          streamCoefficientOperator D (-step 1) (fullHeightNegYFace D)
            (streamDplusLp D 2 g)⟫_ℂ| +
        |re ⟪fourToTwo D u,
          streamCoefficientOperator D (-step 0) (fullHeightNegXFace D)
            (streamDplusLp D 2 g)⟫_ℂ|) +
        |re ⟪fourToTwo D u,
          streamCoefficientOperator D (-(step 0 + step 1)) (fullHeightNegDiagonalFace D)
            (streamDminusLp D 2 g)⟫_ℂ| := add_le_add (htri _ _) le_rfl
    _ ≤ _ := by linarith

/-- Strong `flx2` estimate for the actual full stream, with the same explicit
constant as the bounded-face version. -/
theorem abs_re_inner_fullStream_le_second (u : Lp ℂ 4 D.π) (g : D.H) :
    |re ⟪g, D.fullStream (fourToTwo D u)⟫_ℂ| ≤
      16 * Real.sqrt 2 * ‖u‖ * ‖D.faceMap g‖ := by
  have hraw := abs_re_inner_fullStream_le_second_raw D u g
  have h1 : ‖(fullHeightNegYFace D).toLp 4‖ ≤ 1 :=
    norm_streamFace_toLp_four_le D _ (by simp [fullHeightNegYFace])
  have h0 : ‖(fullHeightNegXFace D).toLp 4‖ ≤ 1 :=
    norm_streamFace_toLp_four_le D _ (by simp [fullHeightNegXFace])
  have hd : ‖(fullHeightNegDiagonalFace D).toLp 4‖ ≤ 2 :=
    norm_streamFace_toLp_four_le D _ (by simp [fullHeightNegDiagonalFace])
  have hp2 := norm_streamDplus_le D 2 g
  have hm2 := norm_streamDminus_le D 2 g
  have hgrad := streamGradientNorm_two_le_four_faceMap D g
  have hp : ‖streamDplusLp D 2 g‖ ≤ Real.sqrt 2 * (4 * ‖D.faceMap g‖) :=
    hp2.trans (mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg _))
  have hm : ‖streamDminusLp D 2 g‖ ≤ Real.sqrt 2 * (4 * ‖D.faceMap g‖) :=
    hm2.trans (mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg _))
  have hu : 0 ≤ ‖u‖ := norm_nonneg _
  have hf : 0 ≤ ‖D.faceMap g‖ := norm_nonneg _
  calc
    _ ≤ _ := hraw
    _ ≤ 1 * ‖u‖ * (Real.sqrt 2 * (4 * ‖D.faceMap g‖)) +
        1 * ‖u‖ * (Real.sqrt 2 * (4 * ‖D.faceMap g‖)) +
        2 * ‖u‖ * (Real.sqrt 2 * (4 * ‖D.faceMap g‖)) := by
      gcongr
    _ = 16 * Real.sqrt 2 * ‖u‖ * ‖D.faceMap g‖ := by ring

/-- The actual full stream has the second strong dual estimate, without an
`L²` representative of the unanchored height. -/
theorem scaledStreamDualEnergy_fullStream_second
    {nu m : ℝ} (hnu : 0 < nu) (hm : 0 < m) (u : Lp ℂ 4 D.π) :
    D.scaledStreamDualEnergy hnu.le hm (D.fullStream (fourToTwo D u)) ≤
      ((16 * Real.sqrt 2 * ‖u‖) ^ 2) / nu := by
  apply D.scaledStreamDualEnergy_le_of_face_weak hnu hm _
    (by positivity)
  intro g
  rw [inner_re_symm]
  exact abs_re_inner_fullStream_le_second D u g


/-- Subtraction of bounded real observables, with the exact pointwise complex
representative needed by the omitted-stream formulas. -/
def streamFaceSub (χ η : StreamBoundedFace D) : StreamBoundedFace D where
  toFun ω := χ.toFun ω - η.toFun ω
  measurable_toFun := χ.measurable_toFun.sub η.measurable_toFun
  bound := χ.bound + η.bound
  norm_le ω := by
    calc
      ‖χ.toFun ω - η.toFun ω‖ ≤ ‖χ.toFun ω‖ + ‖η.toFun ω‖ := norm_sub_le _ _
      _ ≤ χ.bound + η.bound := add_le_add (χ.norm_le ω) (η.norm_le ω)

@[simp] lemma streamFaceSub_complex (χ η : StreamBoundedFace D) (ω : Environment) :
    (streamFaceSub D χ η).complex ω = χ.complex ω - η.complex ω := by
  simp [streamFaceSub, StreamBoundedFace.complex]

lemma streamFaceSub_toLp (χ η : StreamBoundedFace D) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (streamFaceSub D χ η).toLp p = χ.toLp p - η.toLp p := by
  apply Lp.ext
  filter_upwards [(streamFaceSub D χ η).coeFn_toLp p, χ.coeFn_toLp p,
    η.coeFn_toLp p, Lp.coeFn_sub (χ.toLp p) (η.toLp p)] with ω hsub hχ hη hdiff
  rw [hdiff]
  simp only [Pi.sub_apply, hsub, hχ, hη, streamFaceSub_complex]

/-- The actual full stream minus any bounded-face cutoff stream. -/
noncomputable def omittedStreamOperator (ψ : StreamBoundedFace D) : D.H →L[ℂ] D.H :=
  D.fullStream - streamOperator D ψ

/-- The three remainder coefficients.  They use increments of `ψ`, so no
stationary representative or bound for `h - ψ` itself is asserted. -/
def omittedNegYFace (ψ : StreamBoundedFace D) : StreamBoundedFace D :=
  streamFaceSub D (fullHeightNegYFace D) (ψ.increment (-step 1))

def omittedNegXFace (ψ : StreamBoundedFace D) : StreamBoundedFace D :=
  streamFaceSub D (fullHeightNegXFace D) (ψ.increment (-step 0))

def omittedNegDiagonalFace (ψ : StreamBoundedFace D) : StreamBoundedFace D :=
  streamFaceSub D (fullHeightNegDiagonalFace D) (ψ.increment (-(step 0 + step 1)))

/-- The omitted stream in the same three-increment realization. -/
noncomputable def omittedStreamIncrementRealization (ψ : StreamBoundedFace D) :
    D.H →L[ℂ] D.H :=
  ((streamCoefficientOperator D (-step 1) (omittedNegYFace D ψ)).comp
      (streamDplusLp D 2)) -
    ((streamCoefficientOperator D (-step 0) (omittedNegXFace D ψ)).comp
      (streamDplusLp D 2)) -
    ((streamCoefficientOperator D (-(step 0 + step 1))
      (omittedNegDiagonalFace D ψ)).comp (streamDminusLp D 2))

lemma streamCoefficientOperator_sub_increment (χ ψ : StreamBoundedFace D)
    (z : Lattice) :
    streamCoefficientOperator D z (streamFaceSub D χ (ψ.increment z)) =
      streamCoefficientOperator D z χ - streamIncrementOperator D z ψ := by
  unfold streamCoefficientOperator streamIncrementOperator
  rw [streamFaceSub_toLp]
  have hmul : D.mulL (χ.toLp ∞ - (ψ.increment z).toLp ∞) =
      D.mulL (χ.toLp ∞) - D.mulL ((ψ.increment z).toLp ∞) := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [D.coeFn_mulL (χ.toLp ∞ - (ψ.increment z).toLp ∞) v,
      D.coeFn_mulL (χ.toLp ∞) v, D.coeFn_mulL ((ψ.increment z).toLp ∞) v,
      Lp.coeFn_sub (χ.toLp ∞) ((ψ.increment z).toLp ∞),
      Lp.coeFn_sub (D.mulL (χ.toLp ∞) v) (D.mulL ((ψ.increment z).toLp ∞) v)]
      with ω hleft hχ hψ hcoeff hout
    rw [sub_apply, hout]
    simp only [Pi.sub_apply, hleft, hχ, hψ, hcoeff]
    ring
  rw [hmul, ContinuousLinearMap.sub_comp]

/-- Full-minus-cutoff is exactly the stream of its three remainder increments. -/
theorem omittedStreamOperator_eq_incrementRealization (ψ : StreamBoundedFace D) :
    omittedStreamOperator D ψ = omittedStreamIncrementRealization D ψ := by
  rw [omittedStreamOperator, fullStream_eq_incrementRealization,
    streamOperator_eq_increments]
  unfold fullStreamIncrementRealization omittedStreamIncrementRealization
  rw [show omittedNegYFace D ψ =
      streamFaceSub D (fullHeightNegYFace D) (ψ.increment (-step 1)) from rfl,
    show omittedNegXFace D ψ =
      streamFaceSub D (fullHeightNegXFace D) (ψ.increment (-step 0)) from rfl,
    show omittedNegDiagonalFace D ψ =
      streamFaceSub D (fullHeightNegDiagonalFace D)
        (ψ.increment (-(step 0 + step 1))) from rfl]
  rw [streamCoefficientOperator_sub_increment,
    streamCoefficientOperator_sub_increment,
    streamCoefficientOperator_sub_increment]
  simp only [ContinuousLinearMap.sub_comp]
  abel

lemma omittedStreamOperator_skewAdjoint (ψ : StreamBoundedFace D) :
    (omittedStreamOperator D ψ)† = -omittedStreamOperator D ψ := by
  rw [omittedStreamOperator, map_sub, fullStream_skewAdjoint,
    streamOperator_skewAdjoint]
  abel

lemma omittedStreamOperator_skew_inner (ψ : StreamBoundedFace D) (g u : D.H) :
    ⟪g, omittedStreamOperator D ψ u⟫_ℂ =
      -⟪omittedStreamOperator D ψ g, u⟫_ℂ := by
  rw [← (omittedStreamOperator D ψ).adjoint_inner_left,
    omittedStreamOperator_skewAdjoint]
  simp

/-- Sum of the three `L⁴` remainder-coefficient norms.  This is the precise
quantity still requiring radius/tail estimates in the response application. -/
def omittedStreamFaceNorm (ψ : StreamBoundedFace D) : ℝ :=
  ‖(omittedNegYFace D ψ).toLp 4‖ + ‖(omittedNegXFace D ψ).toLp 4‖ +
    ‖(omittedNegDiagonalFace D ψ).toLp 4‖

lemma omittedStreamFaceNorm_nonneg (ψ : StreamBoundedFace D) :
    0 ≤ omittedStreamFaceNorm D ψ := by
  unfold omittedStreamFaceNorm
  positivity

/-- Exact three-summand weak estimate for full-minus-cutoff. -/
theorem abs_re_inner_omittedStream_le_raw (ψ : StreamBoundedFace D)
    (u : Lp ℂ 4 D.π) (g : D.H) :
    |re ⟪g, omittedStreamOperator D ψ (fourToTwo D u)⟫_ℂ| ≤
      ‖(omittedNegYFace D ψ).toLp 4‖ * ‖u‖ * ‖streamDplusLp D 2 g‖ +
      ‖(omittedNegXFace D ψ).toLp 4‖ * ‖u‖ * ‖streamDplusLp D 2 g‖ +
      ‖(omittedNegDiagonalFace D ψ).toLp 4‖ * ‖u‖ * ‖streamDminusLp D 2 g‖ := by
  have hskew := omittedStreamOperator_skew_inner D ψ g (fourToTwo D u)
  have hsymm : re ⟪fourToTwo D u, omittedStreamOperator D ψ g⟫_ℂ =
      re ⟪omittedStreamOperator D ψ g, fourToTwo D u⟫_ℂ := inner_re_symm _ _
  rw [hskew, map_neg, abs_neg, ← hsymm, omittedStreamOperator_eq_incrementRealization]
  have h1 := abs_re_inner_streamCoefficientOperator_le D (omittedNegYFace D ψ)
    (-step 1) u (streamDplusLp D 2 g)
  have h2 := abs_re_inner_streamCoefficientOperator_le D (omittedNegXFace D ψ)
    (-step 0) u (streamDplusLp D 2 g)
  have h3 := abs_re_inner_streamCoefficientOperator_le D (omittedNegDiagonalFace D ψ)
    (-(step 0 + step 1)) u (streamDminusLp D 2 g)
  simp only [omittedStreamIncrementRealization, sub_apply,
    ContinuousLinearMap.comp_apply, inner_sub_right, map_sub]
  have htri (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [← Real.norm_eq_abs] using norm_sub_le x y
  calc
    _ ≤ |re ⟪fourToTwo D u,
          streamCoefficientOperator D (-step 1) (omittedNegYFace D ψ)
            (streamDplusLp D 2 g)⟫_ℂ -
        re ⟪fourToTwo D u,
          streamCoefficientOperator D (-step 0) (omittedNegXFace D ψ)
            (streamDplusLp D 2 g)⟫_ℂ| +
        |re ⟪fourToTwo D u,
          streamCoefficientOperator D (-(step 0 + step 1)) (omittedNegDiagonalFace D ψ)
            (streamDminusLp D 2 g)⟫_ℂ| := htri _ _
    _ ≤ (|re ⟪fourToTwo D u,
          streamCoefficientOperator D (-step 1) (omittedNegYFace D ψ)
            (streamDplusLp D 2 g)⟫_ℂ| +
        |re ⟪fourToTwo D u,
          streamCoefficientOperator D (-step 0) (omittedNegXFace D ψ)
            (streamDplusLp D 2 g)⟫_ℂ|) +
        |re ⟪fourToTwo D u,
          streamCoefficientOperator D (-(step 0 + step 1)) (omittedNegDiagonalFace D ψ)
            (streamDminusLp D 2 g)⟫_ℂ| := add_le_add (htri _ _) le_rfl
    _ ≤ _ := by linarith

/-- The omitted stream obeys the second strong estimate with the remainder
coefficients themselves, not with a coarse full-plus-cutoff bound. -/
theorem abs_re_inner_omittedStream_le (ψ : StreamBoundedFace D)
    (u : Lp ℂ 4 D.π) (g : D.H) :
    |re ⟪g, omittedStreamOperator D ψ (fourToTwo D u)⟫_ℂ| ≤
      4 * Real.sqrt 2 * omittedStreamFaceNorm D ψ * ‖u‖ * ‖D.faceMap g‖ := by
  have hraw := abs_re_inner_omittedStream_le_raw D ψ u g
  have hp2 := norm_streamDplus_le D 2 g
  have hm2 := norm_streamDminus_le D 2 g
  have hgrad := streamGradientNorm_two_le_four_faceMap D g
  have hp : ‖streamDplusLp D 2 g‖ ≤ Real.sqrt 2 * (4 * ‖D.faceMap g‖) :=
    hp2.trans (mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg _))
  have hm : ‖streamDminusLp D 2 g‖ ≤ Real.sqrt 2 * (4 * ‖D.faceMap g‖) :=
    hm2.trans (mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg _))
  have hu : 0 ≤ ‖u‖ := norm_nonneg _
  have hf : 0 ≤ ‖D.faceMap g‖ := norm_nonneg _
  have hY : 0 ≤ ‖(omittedNegYFace D ψ).toLp 4‖ := norm_nonneg _
  have hX : 0 ≤ ‖(omittedNegXFace D ψ).toLp 4‖ := norm_nonneg _
  have hD : 0 ≤ ‖(omittedNegDiagonalFace D ψ).toLp 4‖ := norm_nonneg _
  calc
    _ ≤ _ := hraw
    _ ≤ ‖(omittedNegYFace D ψ).toLp 4‖ * ‖u‖ *
          (Real.sqrt 2 * (4 * ‖D.faceMap g‖)) +
        ‖(omittedNegXFace D ψ).toLp 4‖ * ‖u‖ *
          (Real.sqrt 2 * (4 * ‖D.faceMap g‖)) +
        ‖(omittedNegDiagonalFace D ψ).toLp 4‖ * ‖u‖ *
          (Real.sqrt 2 * (4 * ‖D.faceMap g‖)) := by
      gcongr
    _ = 4 * Real.sqrt 2 * omittedStreamFaceNorm D ψ * ‖u‖ * ‖D.faceMap g‖ := by
      unfold omittedStreamFaceNorm
      ring

/-- Strong massive dual estimate for the actual full-minus-cutoff stream. -/
theorem scaledStreamDualEnergy_omittedStream_le (ψ : StreamBoundedFace D)
    {nu m : ℝ} (hnu : 0 < nu) (hm : 0 < m) (u : Lp ℂ 4 D.π) :
    D.scaledStreamDualEnergy hnu.le hm
        (omittedStreamOperator D ψ (fourToTwo D u)) ≤
      ((4 * Real.sqrt 2 * omittedStreamFaceNorm D ψ * ‖u‖) ^ 2) / nu := by
  apply D.scaledStreamDualEnergy_le_of_face_weak hnu hm _
    (by have h := omittedStreamFaceNorm_nonneg D ψ; positivity)
  intro g
  rw [inner_re_symm]
  exact abs_re_inner_omittedStream_le D ψ u g


/-- The standard two-axis forcing of a bounded stationary face, with exactly
the source normalization `(ξ₀+ξ₁)D₋*ψ + (ξ₀-ξ₁)D₊*ψ`. -/
noncomputable def streamForcing (ψ : StreamBoundedFace D) (xi : Axis → ℝ) : D.H :=
  (((xi 0 + xi 1 : ℝ) : ℂ) • ((streamDminusLp D 2)†) (ψ.toLp 2)) +
    (((xi 0 - xi 1 : ℝ) : ℂ) • ((streamDplusLp D 2)†) (ψ.toLp 2))

lemma streamFaceIncrement_toLp_two (ψ : StreamBoundedFace D) (z : Lattice) :
    (ψ.increment z).toLp 2 = D.translateL z (ψ.toLp 2) - ψ.toLp 2 := by
  apply Lp.ext
  filter_upwards [(ψ.increment z).coeFn_toLp 2, D.coeFn_translateL z (ψ.toLp 2),
    ψ.coeFn_toLp 2, D.ae_translate z (ψ.coeFn_toLp 2),
    Lp.coeFn_sub (D.translateL z (ψ.toLp 2)) (ψ.toLp 2)]
    with ω hinc htrans hψ hψz hout
  rw [hout]
  simp only [Pi.sub_apply, hinc, htrans, hψ, hψz,
    StreamBoundedFace.complex_increment]

/-- Gauge-difference form of the bounded-face forcing. -/
theorem streamForcing_eq_increments (ψ : StreamBoundedFace D) (xi : Axis → ℝ) :
    streamForcing D ψ xi =
      (((xi 0 + xi 1 : ℝ) : ℂ) •
        ((ψ.increment (-step 1)).toLp 2 - (ψ.increment (-step 0)).toLp 2)) +
      (((xi 0 - xi 1 : ℝ) : ℂ) • (ψ.increment (-(step 0 + step 1))).toLp 2) := by
  rw [streamForcing, streamFaceIncrement_toLp_two, streamFaceIncrement_toLp_two,
    streamFaceIncrement_toLp_two, adjoint_streamDminus, adjoint_streamDplus]
  simp only [sub_apply, ContinuousLinearMap.id_apply]
  module

/-- The full forcing has exactly the same formula with the three bounded actual
height coefficients. -/
theorem fullForcing_eq_incrementFaces (xi : Axis → ℝ) :
    D.fullForcing xi =
      (((xi 0 + xi 1 : ℝ) : ℂ) •
        ((fullHeightNegYFace D).toLp 2 - (fullHeightNegXFace D).toLp 2)) +
      (((xi 0 - xi 1 : ℝ) : ℂ) • (fullHeightNegDiagonalFace D).toLp 2) := by
  apply Lp.ext
  filter_upwards [D.coeFn_fullForcing xi,
    Lp.coeFn_add
      (((xi 0 + xi 1 : ℝ) : ℂ) •
        ((fullHeightNegYFace D).toLp 2 - (fullHeightNegXFace D).toLp 2))
      (((xi 0 - xi 1 : ℝ) : ℂ) • (fullHeightNegDiagonalFace D).toLp 2),
    Lp.coeFn_smul (((xi 0 + xi 1 : ℝ) : ℂ))
      ((fullHeightNegYFace D).toLp 2 - (fullHeightNegXFace D).toLp 2),
    Lp.coeFn_sub ((fullHeightNegYFace D).toLp 2) ((fullHeightNegXFace D).toLp 2),
    (fullHeightNegYFace D).coeFn_toLp 2, (fullHeightNegXFace D).coeFn_toLp 2,
    Lp.coeFn_smul (((xi 0 - xi 1 : ℝ) : ℂ)) ((fullHeightNegDiagonalFace D).toLp 2),
    (fullHeightNegDiagonalFace D).coeFn_toLp 2]
    with ω hF hadd hsum hdiff hY hX hdiag hD
  rw [hF, hadd]
  simp only [Pi.add_apply]
  rw [hsum, hdiag]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hdiff]
  simp only [Pi.sub_apply, hY, hX, hD]
  unfold forcingFunction
  have harg0 : -step 1 + step 1 = (0 : Lattice) := by abel
  have harg1 : -step 0 + step 0 = (0 : Lattice) := by abel
  have harg2 : -(step 0 + step 1) + step 1 = -step 0 := by abel
  have harg3 : -(step 0 + step 1) + step 0 = -step 1 := by abel
  simp only [heightStepX_eq_arrow, heightStepY_eq_arrow, harg0, harg1, harg2]
  simp only [fullHeightNegYFace_complex, fullHeightNegXFace_complex,
    fullHeightNegDiagonalFace_complex]
  have hi := congrArg (fun z : ℤ => (z : ℂ)) (ω.ice 0)
  push_cast at hi
  change (arrow 0 ω 0 : ℂ) - arrow 0 ω (0 - step 0) +
    (arrow 1 ω 0 - arrow 1 ω (0 - step 1)) = 0 at hi
  have hx : (0 : Lattice) - step 0 = -step 0 := zero_sub _
  have hy : (0 : Lattice) - step 1 = -step 1 := zero_sub _
  rw [hx, hy] at hi
  linear_combination (((xi 0 - xi 1 : ℝ) : ℂ)) * hi

/-- The datum forcing retained separately from the omitted stream. -/
noncomputable def omittedForcing (ψ : StreamBoundedFace D) (xi : Axis → ℝ) : D.H :=
  D.fullForcing xi - streamForcing D ψ xi

/-- The forcing difference and stream difference share the same three remainder
coefficients.  In particular the datum forcing is never discarded or silently
absorbed into a stationary `h - ψ` representative. -/
theorem omittedForcing_eq_remainder (ψ : StreamBoundedFace D) (xi : Axis → ℝ) :
    omittedForcing D ψ xi =
      (((xi 0 + xi 1 : ℝ) : ℂ) •
        ((omittedNegYFace D ψ).toLp 2 - (omittedNegXFace D ψ).toLp 2)) +
      (((xi 0 - xi 1 : ℝ) : ℂ) • (omittedNegDiagonalFace D ψ).toLp 2) := by
  rw [omittedForcing, fullForcing_eq_incrementFaces, streamForcing_eq_increments]
  unfold omittedNegYFace omittedNegXFace omittedNegDiagonalFace
  rw [streamFaceSub_toLp, streamFaceSub_toLp, streamFaceSub_toLp]
  module

/-- The exact two-axis `L²` bound for the retained forcing difference. -/
theorem norm_omittedForcing_le (ψ : StreamBoundedFace D) (xi : Axis → ℝ) :
    ‖omittedForcing D ψ xi‖ ≤
      |xi 0 + xi 1| *
        (‖(omittedNegYFace D ψ).toLp 2‖ + ‖(omittedNegXFace D ψ).toLp 2‖) +
      |xi 0 - xi 1| * ‖(omittedNegDiagonalFace D ψ).toLp 2‖ := by
  rw [omittedForcing_eq_remainder]
  calc
    _ ≤ ‖(((xi 0 + xi 1 : ℝ) : ℂ) •
          ((omittedNegYFace D ψ).toLp 2 - (omittedNegXFace D ψ).toLp 2))‖ +
        ‖(((xi 0 - xi 1 : ℝ) : ℂ) • (omittedNegDiagonalFace D ψ).toLp 2)‖ :=
      norm_add_le _ _
    _ = ‖((xi 0 + xi 1 : ℝ) : ℂ)‖ *
          ‖(omittedNegYFace D ψ).toLp 2 - (omittedNegXFace D ψ).toLp 2‖ +
        ‖((xi 0 - xi 1 : ℝ) : ℂ)‖ * ‖(omittedNegDiagonalFace D ψ).toLp 2‖ := by
      rw [norm_smul, norm_smul]
    _ ≤ ‖((xi 0 + xi 1 : ℝ) : ℂ)‖ *
          (‖(omittedNegYFace D ψ).toLp 2‖ + ‖(omittedNegXFace D ψ).toLp 2‖) +
        ‖((xi 0 - xi 1 : ℝ) : ℂ)‖ * ‖(omittedNegDiagonalFace D ψ).toLp 2‖ := by
      apply add_le_add _ le_rfl
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ = _ := by simp only [Complex.norm_real, Real.norm_eq_abs]

/-- Strong dual estimate for the retained full-minus-cutoff datum forcing. -/
theorem scaledStreamDualEnergy_omittedForcing_le (ψ : StreamBoundedFace D)
    (xi : Axis → ℝ) {nu m : ℝ} (hnu : 0 ≤ nu) (hm : 0 < m) :
    D.scaledStreamDualEnergy hnu hm (omittedForcing D ψ xi) ≤
      m⁻¹ * (|xi 0 + xi 1| *
        (‖(omittedNegYFace D ψ).toLp 2‖ + ‖(omittedNegXFace D ψ).toLp 2‖) +
        |xi 0 - xi 1| * ‖(omittedNegDiagonalFace D ψ).toLp 2‖) ^ 2 := by
  have hnorm := norm_omittedForcing_le D ψ xi
  have hmass := D.scaledStreamDualEnergy_le_inv_mass_norm_sq hnu hm
    (omittedForcing D ψ xi)
  calc
    _ ≤ m⁻¹ * ‖omittedForcing D ψ xi‖ ^ 2 := hmass
    _ ≤ _ := by
      have hnn : 0 ≤ |xi 0 + xi 1| *
          (‖(omittedNegYFace D ψ).toLp 2‖ + ‖(omittedNegXFace D ψ).toLp 2‖) +
          |xi 0 - xi 1| * ‖(omittedNegDiagonalFace D ψ).toLp 2‖ := by positivity
      have hn0 : 0 ≤ ‖omittedForcing D ψ xi‖ := norm_nonneg _
      have hi : 0 ≤ m⁻¹ := inv_nonneg.mpr hm.le
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hn0 hnn).mpr hnorm) hi


/-- Parallelogram bound in the scaled stream dual energy. -/
lemma scaledStreamDualEnergy_add_le_two {nu m : ℝ} (hnu : 0 ≤ nu) (hm : 0 < m)
    (F G : D.H) :
    D.scaledStreamDualEnergy hnu hm (F + G) ≤
      2 * D.scaledStreamDualEnergy hnu hm F +
        2 * D.scaledStreamDualEnergy hnu hm G := by
  let P := D.dissipativeSkewPair.scaleSymmetric nu hnu
  have h := P.hMinusEnergy_add_le_two (half_pos hm) F G
  unfold scaledStreamDualEnergy
  nlinarith

/-- The complete omitted remainder: corrector stream plus the separately
preserved two-axis datum forcing. -/
noncomputable def omittedResidual (ψ : StreamBoundedFace D) (xi : Axis → ℝ)
    (u : Lp ℂ 4 D.π) : D.H :=
  omittedStreamOperator D ψ (fourToTwo D u) + omittedForcing D ψ xi

/-- The definition is literally the actual full-minus-cutoff stream and
full-minus-cutoff forcing, with no environment-marginal specialization. -/
theorem omittedResidual_eq_actual_sub_cutoff (ψ : StreamBoundedFace D)
    (xi : Axis → ℝ) (u : Lp ℂ 4 D.π) :
    omittedResidual D ψ xi u =
      ((D.fullStream (fourToTwo D u) - streamOperator D ψ (fourToTwo D u)) +
        (D.fullForcing xi - streamForcing D ψ xi)) := by
  rfl

/-- **Strong dual bound for the complete actual omitted residual.**  The only
unestimated quantities are the three genuine remainder coefficients in `L⁴`
(for the stream) and `L²` (for the datum forcing). -/
theorem scaledStreamDualEnergy_omittedResidual_le (ψ : StreamBoundedFace D)
    (xi : Axis → ℝ) {nu m : ℝ} (hnu : 0 < nu) (hm : 0 < m)
    (u : Lp ℂ 4 D.π) :
    D.scaledStreamDualEnergy hnu.le hm (omittedResidual D ψ xi u) ≤
      2 * (((4 * Real.sqrt 2 * omittedStreamFaceNorm D ψ * ‖u‖) ^ 2) / nu) +
        2 * (m⁻¹ * (|xi 0 + xi 1| *
          (‖(omittedNegYFace D ψ).toLp 2‖ + ‖(omittedNegXFace D ψ).toLp 2‖) +
          |xi 0 - xi 1| * ‖(omittedNegDiagonalFace D ψ).toLp 2‖) ^ 2) := by
  have hadd := scaledStreamDualEnergy_add_le_two D hnu.le hm
    (omittedStreamOperator D ψ (fourToTwo D u)) (omittedForcing D ψ xi)
  have hstream := scaledStreamDualEnergy_omittedStream_le D ψ hnu hm u
  have hforcing := scaledStreamDualEnergy_omittedForcing_le D ψ xi hnu.le hm
  change D.scaledStreamDualEnergy hnu.le hm
    (omittedStreamOperator D ψ (fourToTwo D u) + omittedForcing D ψ xi) ≤ _
  exact hadd.trans (add_le_add
    (mul_le_mul_of_nonneg_left hstream (by norm_num))
    (mul_le_mul_of_nonneg_left hforcing (by norm_num)))


/-- A covariant finite-range face field gives a concrete bounded cutoff face.
This is independent of every tiled or environment-marginal trial. -/
noncomputable def cutoffFace (E : FiniteRangeFaceField) : StreamBoundedFace D where
  toFun ω := E.data.toFun ω 0
  measurable_toFun := E.data.measurable_comp (fun H => H 0)
  bound := Classical.choose (E.data.bound_comp (fun H : Lattice → ℝ => H 0))
  norm_le ω := Classical.choose_spec (E.data.bound_comp (fun H : Lattice → ℝ => H 0)) ω

@[simp] lemma cutoffFace_apply (E : FiniteRangeFaceField) (ω : Environment) :
    (cutoffFace D E).toFun ω = E.data.toFun ω 0 := rfl

@[simp] lemma cutoffFace_translate (E : FiniteRangeFaceField) (ω : Environment)
    (z : Lattice) :
    (cutoffFace D E).toFun (translate z ω) = E.data.toFun ω z := by
  simpa using E.covariant z ω 0

@[simp] lemma cutoffFace_complex (E : FiniteRangeFaceField) (ω : Environment) :
    (cutoffFace D E).complex ω = (E.data.toFun ω 0 : ℂ) := by
  rfl

@[simp] lemma cutoffFace_complex_translate (E : FiniteRangeFaceField)
    (ω : Environment) (z : Lattice) :
    (cutoffFace D E).complex (translate z ω) = (E.data.toFun ω z : ℂ) := by
  change (((cutoffFace D E).toFun (translate z ω) : ℝ) : ℂ) = _
  rw [cutoffFace_translate]

/-- Pointwise omitted coefficient at `-e₁` for a covariant cutoff. -/
lemma omittedNegYFace_cutoffFace_complex (E : FiniteRangeFaceField) (ω : Environment) :
    (omittedNegYFace D (cutoffFace D E)).complex ω =
      (normalizedHeight ω (-step 1) : ℂ) -
        ((E.data.toFun ω (-step 1) : ℂ) - E.data.toFun ω 0) := by
  rw [← fullHeightNegYFace_eq_height D ω]
  simp [omittedNegYFace, streamFaceSub_complex,
    StreamBoundedFace.complex_increment, FiniteRangeFaceField.covariant]

/-- Pointwise omitted coefficient at `-e₀` for a covariant cutoff. -/
lemma omittedNegXFace_cutoffFace_complex (E : FiniteRangeFaceField) (ω : Environment) :
    (omittedNegXFace D (cutoffFace D E)).complex ω =
      (normalizedHeight ω (-step 0) : ℂ) -
        ((E.data.toFun ω (-step 0) : ℂ) - E.data.toFun ω 0) := by
  rw [← fullHeightNegXFace_eq_height D ω]
  simp [omittedNegXFace, streamFaceSub_complex,
    StreamBoundedFace.complex_increment, FiniteRangeFaceField.covariant]

/-- Pointwise omitted diagonal coefficient for a covariant cutoff. -/
lemma omittedNegDiagonalFace_cutoffFace_complex (E : FiniteRangeFaceField)
    (ω : Environment) :
    (omittedNegDiagonalFace D (cutoffFace D E)).complex ω =
      (normalizedHeight ω (-(step 0 + step 1)) : ℂ) -
        ((E.data.toFun ω (-(step 0 + step 1)) : ℂ) - E.data.toFun ω 0) := by
  rw [← fullHeightNegDiagonalFace_eq_height D ω]
  simp [omittedNegDiagonalFace, streamFaceSub_complex,
    StreamBoundedFace.complex_increment, FiniteRangeFaceField.covariant]

end
end SquareIce.InfiniteVolume.StationaryModel
