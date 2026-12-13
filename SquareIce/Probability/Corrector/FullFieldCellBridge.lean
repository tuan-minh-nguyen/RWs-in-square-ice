import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.Instances.ZMod
import SquareIce.Probability.Corrector.FullFieldQjump
import SquareIce.Probability.Bracket.FourCell

/-!
# Process full-field moments versus joint cell fourth energy

The corrector used by the full-plane process is an offset marginal. This file
constructs the signed joint minimizing-field jump and proves an exact fibre
representation for coordinate primal data. Jensen then compares the process
moment with the joint envelope, after which joint stationarity and the existing
cell conversion identify the boundary-weighted cell fourth energies.

No equality of the process moment with the joint envelope is assumed: their
nonnegative marginalization defect is retained explicitly. No sharp cell
moment estimate, scalarity, isotropy, `thm:main`, or `qip` conclusion is made.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

set_option maxHeartbeats 800000

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell

noncomputable section

local instance fullFieldCellBridgeNeZeroM (U : CellGrid.Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance fullFieldCellBridgeNeZeroN (U : CellGrid.Rect) : NeZero U.n := ⟨U.hn.ne'⟩

/-- Position at which a forward full minimizing current represents a signed jump. -/
def tiledJumpPoint (c : Choice) : Lattice :=
  if c.2 then 0 else -step c.1

/-- Sign multiplying the forward current for a selected physical jump. -/
def tiledJumpSign (c : Choice) : ℝ := if c.2 then 1 else -1

/-- One scalar component of the signed joint full-field jump. -/
def tiledSignedFieldJump (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (c : Choice)
    (a : Environment × GridOffset U) : ℝ :=
  tiledJumpSign c * tiledMinimizingValue G U ν hν P c.1 a (tiledJumpPoint c)

/-- Two scalar tiled minimizing fields, before taking the Euclidean fourth power. -/
def tiledJointFieldJump (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) (c : Choice)
    (a : Environment × GridOffset U) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (tiledSignedFieldJump G U ν hν P c a,
    tiledSignedFieldJump G U ν hν Q c a)

/-- Joint four-choice full-field fourth-power envelope. -/
def tiledJointFieldFourthEnvelope (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2)
    (a : Environment × GridOffset U) : ℝ :=
  ∑ c : Choice, ‖tiledJointFieldJump G U ν hν P Q c a‖ ^ 4

/-- Its annealed joint-offset moment. -/
noncomputable def tiledJointFieldFourthMoment (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) : ℝ :=
  ∫ a, tiledJointFieldFourthEnvelope G U ν hν P Q a ∂jointLaw D U

/-- A datum whose primal component is the unit vector in coordinate `i`.
The flux component is arbitrary; in particular `q = s • p` is included. -/
def coordinateDatum (i : Axis) (q : EuclideanSpace ℝ (Fin 2)) : Datum2 :=
  FiniteCell.pair (EuclideanSpace.single i (1 : ℝ)) q

@[simp] lemma coordinateDatum_primal (i j : Axis) (q : EuclideanSpace ℝ (Fin 2)) :
    (WithLp.fst (coordinateDatum i q)).ofLp j = if j = i then 1 else 0 := by
  simp [coordinateDatum]

local instance fullFieldCellBridgeOffsetProbability (U : CellGrid.Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The concrete environment-marginal corrector commutes exactly with every
spatial translation. No almost-everywhere `Lp` representative is needed. -/
theorem environmentMarginalTrialValue_translate_eq_integral
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (z : Lattice) (ω : Environment) :
    environmentMarginalTrialValue D G U ν hν P (translate z ω) =
      ∫ θ, tiledPotentialComplex G U ν hν P (ω, θ) z ∂offsetLaw U := by
  let f : GridOffset U → ℂ := fun θ =>
    tiledPotentialComplex G U ν hν P (translate z ω, θ) 0
  have hmp := measurePreserving_offset_sub U (offsetCast U z)
  have hi := hmp.integral_comp'
    (f := MeasurableEquiv.subRight (offsetCast U z)) f
  have hpoint (θ : GridOffset U) :
      f (θ - offsetCast U z) = tiledPotentialComplex G U ν hν P (ω, θ) z := by
    have h := tiledPotentialValue_translate G U ν hν P z z (ω, θ)
    simpa only [f, tiledPotentialComplex, jointTranslate, sub_self] using
      congrArg (fun x : ℝ => (x : ℂ)) h
  change (∫ θ, f θ ∂offsetLaw U) = _
  change (∫ θ, f (θ - offsetCast U z) ∂offsetLaw U) = ∫ θ, f θ ∂offsetLaw U at hi
  simp_rw [hpoint] at hi
  exact hi.symm

/-- Real part of the concrete offset marginal at the origin. -/
lemma environmentMarginalTrialValue_re_eq_integral
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (ω : Environment) :
    (environmentMarginalTrialValue D G U ν hν P ω).re =
      ∫ θ, tiledPotentialValue G U ν hν P (ω, θ) 0 ∂offsetLaw U := by
  unfold environmentMarginalTrialValue tiledPotentialComplex
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using
    (integral_re (μ := offsetLaw U) (𝕜 := ℂ) (f := fun θ =>
      (tiledPotentialValue G U ν hν P (ω, θ) 0 : ℂ)) Integrable.of_finite).symm

/-- Real translated offset marginal, with all spatial data retained. -/
lemma environmentMarginalTrialValue_re_translate_eq_integral
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (z : Lattice) (ω : Environment) :
    (environmentMarginalTrialValue D G U ν hν P (translate z ω)).re =
      ∫ θ, tiledPotentialValue G U ν hν P (ω, θ) z ∂offsetLaw U := by
  rw [environmentMarginalTrialValue_translate_eq_integral]
  unfold tiledPotentialComplex
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using
    (integral_re (μ := offsetLaw U) (𝕜 := ℂ) (f := fun θ =>
      (tiledPotentialValue G U ν hν P (ω, θ) z : ℂ)) Integrable.of_finite).symm

/-- Every signed scalar tiled current has the exact datum-plus-potential
increment formula, including the backward evaluation point. -/
lemma tiledSignedFieldJump_eq (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (c : Choice)
    (a : Environment × GridOffset U) :
    tiledSignedFieldJump G U ν hν P c a =
      tiledJumpSign c * (WithLp.fst P).ofLp c.1 +
        tiledPotentialValue G U ν hν P a (spatialJump c) -
        tiledPotentialValue G U ν hν P a 0 := by
  rcases c with ⟨i, b⟩
  cases b <;>
    simp only [tiledSignedFieldJump, tiledJumpSign, tiledJumpPoint, spatialJump,
      tiledMinimizingValue_eq_datum_add_gradient, tiledGradientValue,
      Bool.false_eq_true, ↓reduceIte, zero_add, neg_add_cancel] <;>
    ring

/-- Fiber integration turns a tiled signed current into the literal scalar
corrector increment, with its original datum term. -/
theorem integral_tiledSignedFieldJump
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (c : Choice) (ω : Environment) :
    (∫ θ, tiledSignedFieldJump G U ν hν P c (ω, θ) ∂offsetLaw U) =
      tiledJumpSign c * (WithLp.fst P).ofLp c.1 +
        (environmentMarginalTrialValue D G U ν hν P
          (translate (spatialJump c) ω)).re -
        (environmentMarginalTrialValue D G U ν hν P ω).re := by
  simp_rw [tiledSignedFieldJump_eq G U ν hν P]
  rw [integral_sub
    (Integrable.of_finite.add Integrable.of_finite) Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_const]
  rw [← environmentMarginalTrialValue_re_translate_eq_integral D G U ν hν P,
    ← environmentMarginalTrialValue_re_eq_integral D G U ν hν P]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

@[simp] lemma tiledJumpSign_coordinateDatum_zero (q : EuclideanSpace ℝ (Fin 2))
    (c : Choice) :
    tiledJumpSign c * (WithLp.fst (coordinateDatum 0 q)).ofLp c.1 =
      ((spatialJump c).1 : ℝ) := by
  rcases c with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    norm_num [tiledJumpSign, spatialJump, step, coordinateDatum_primal]

@[simp] lemma tiledJumpSign_coordinateDatum_one (q : EuclideanSpace ℝ (Fin 2))
    (c : Choice) :
    tiledJumpSign c * (WithLp.fst (coordinateDatum 1 q)).ofLp c.1 =
      ((spatialJump c).2 : ℝ) := by
  rcases c with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    norm_num [tiledJumpSign, spatialJump, step, coordinateDatum_primal]

/-- Continuous real-linear forgetful map from the Euclidean `WithLp` product
to the ordinary product. -/
noncomputable def planeOfLpCLM : WithLp 2 (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.mkContinuous (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).toLinearMap 1 (by
    intro x
    have h := (WithLp.prod_lipschitzWith_ofLp 2 ℝ ℝ).dist_le_mul x 0
    simpa [dist_eq_norm] using h)

lemma ofLp_integral {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    (f : ι → WithLp 2 (ℝ × ℝ)) (hf : Integrable f μ) :
    (∫ x, f x ∂μ).ofLp = ∫ x, (f x).ofLp ∂μ :=
  (planeOfLpCLM.integral_comp_comm hf).symm

/-- **Exact fibre representation of the process full-field jump.** The two
correctors have coordinate primal data, while both flux data remain arbitrary.
The right side is an offset average of the genuine joint minimizing fields. -/
theorem fullFieldJump_tiledTrialVector_coordinateDatum_eq_integral
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2))
    (ω : Environment) (c : Choice) :
    fullFieldJump
      (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) ω c =
      ∫ θ, tiledJointFieldJump G U ν hν
        (coordinateDatum 0 qP) (coordinateDatum 1 qQ) c (ω, θ) ∂offsetLaw U := by
  rw [WithLp.ext_iff, ofLp_integral _ Integrable.of_finite]
  simp only [fullFieldJump, tiledTrialVector, tiledJointFieldJump, euclideanEmbed,
    WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_toLp]
  rw [integral_pair Integrable.of_finite Integrable.of_finite]
  apply Prod.ext
  · change (((spatialJump c).1 : ℝ) + _ - _) = _
    rw [integral_tiledSignedFieldJump D G U ν hν (coordinateDatum 0 qP) c ω,
      tiledJumpSign_coordinateDatum_zero]
  · change (((spatialJump c).2 : ℝ) + _ - _) = _
    rw [integral_tiledSignedFieldJump D G U ν hν (coordinateDatum 1 qQ) c ω,
      tiledJumpSign_coordinateDatum_one]

lemma abs_pow_four (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  calc
    |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    _ = (x ^ 2) ^ 2 := by rw [sq_abs]
    _ = x ^ 4 := by ring

@[simp] lemma real_norm_pow_four (x : ℝ) : ‖x‖ ^ 4 = x ^ 4 := by
  rw [Real.norm_eq_abs, abs_pow_four]

/-- Convexity of the fourth power of any real norm. -/
lemma convexOn_norm_pow_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E => ‖x‖ ^ 4) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hpow : ‖a • x + b • y‖ ^ 4 ≤ (a * ‖x‖ + b * ‖y‖) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 4
  have hc := (convexOn_pow (𝕜 := ℝ) 4).2 (norm_nonneg x) (norm_nonneg y) ha hb hab
  dsimp only [smul_eq_mul] at hc
  exact hpow.trans hc

/-- Offset Jensen for the actual fourth-power functional. -/
lemma norm_integral_pow_four_le (U : CellGrid.Rect)
    (f : GridOffset U → WithLp 2 (ℝ × ℝ)) :
    ‖∫ θ, f θ ∂offsetLaw U‖ ^ 4 ≤ ∫ θ, ‖f θ‖ ^ 4 ∂offsetLaw U := by
  exact convexOn_norm_pow_four.map_integral_le
    (continuous_norm.pow 4).continuousOn isClosed_univ
    (ae_of_all _ fun θ => Set.mem_univ (f θ)) Integrable.of_finite Integrable.of_finite

/-- Fiberwise comparison between the process four-choice envelope and the
joint minimizing-field envelope. -/
theorem fullFieldFourthEnvelope_coordinateDatum_le
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2)) (ω : Environment) :
    fullFieldFourthEnvelope
      (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) ω ≤
      ∫ θ, tiledJointFieldFourthEnvelope G U ν hν
        (coordinateDatum 0 qP) (coordinateDatum 1 qQ) (ω, θ) ∂offsetLaw U := by
  unfold fullFieldFourthEnvelope tiledJointFieldFourthEnvelope
  calc
    (∑ c : Choice, ‖fullFieldJump
        (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ))
        ω c‖ ^ 4) =
        ∑ c : Choice, ‖∫ θ, tiledJointFieldJump G U ν hν
          (coordinateDatum 0 qP) (coordinateDatum 1 qQ) c (ω, θ) ∂offsetLaw U‖ ^ 4 := by
      apply Finset.sum_congr rfl
      intro c _hc
      rw [fullFieldJump_tiledTrialVector_coordinateDatum_eq_integral]
    _ ≤ ∑ c : Choice, ∫ θ, ‖tiledJointFieldJump G U ν hν
          (coordinateDatum 0 qP) (coordinateDatum 1 qQ) c (ω, θ)‖ ^ 4 ∂offsetLaw U := by
      apply Finset.sum_le_sum
      intro c _hc
      exact norm_integral_pow_four_le U _
    _ = _ := by
      symm
      apply integral_finsetSum
      intro c _hc
      exact Integrable.of_finite

/-- The Euclidean fourth power is dominated by the sum of scalar fourth powers. -/
lemma norm_plane_pow_four_le (v : WithLp 2 (ℝ × ℝ)) :
    ‖v‖ ^ 4 ≤ 2 * (v.ofLp.1 ^ 4 + v.ofLp.2 ^ 4) := by
  rw [show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring, WithLp.prod_norm_sq_eq_of_L2]
  calc
    (‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2) ^ 2 ≤
        2 * (‖v.ofLp.1‖ ^ 4 + ‖v.ofLp.2‖ ^ 4) := by
      nlinarith [sq_nonneg (‖v.ofLp.1‖ ^ 2 - ‖v.ofLp.2‖ ^ 2)]
    _ = _ := by rw [real_norm_pow_four, real_norm_pow_four]

lemma norm_tiledJointFieldJump_pow_four_le (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) (c : Choice)
    (a : Environment × GridOffset U) :
    ‖tiledJointFieldJump G U ν hν P Q c a‖ ^ 4 ≤
      2 * (tiledSignedFieldJump G U ν hν P c a ^ 4 +
        tiledSignedFieldJump G U ν hν Q c a ^ 4) := by
  exact norm_plane_pow_four_le _

@[simp] lemma tiledJumpSign_pow_four (c : Choice) : tiledJumpSign c ^ 4 = 1 := by
  rcases c with ⟨i, b⟩
  cases b <;> norm_num [tiledJumpSign]

@[simp] lemma tiledSignedFieldJump_pow_four (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (c : Choice)
    (a : Environment × GridOffset U) :
    tiledSignedFieldJump G U ν hν P c a ^ 4 =
      tiledMinimizingValue G U ν hν P c.1 a (tiledJumpPoint c) ^ 4 := by
  unfold tiledSignedFieldJump
  calc
    (tiledJumpSign c * tiledMinimizingValue G U ν hν P c.1 a (tiledJumpPoint c)) ^ 4 =
        tiledJumpSign c ^ 4 * tiledMinimizingValue G U ν hν P c.1 a (tiledJumpPoint c) ^ 4 := by
      ring
    _ = _ := by rw [tiledJumpSign_pow_four, one_mul]

lemma integrable_tiledMinimizingValue_pow_four (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice)
    {μ : Measure (Environment × GridOffset U)} [IsFiniteMeasure μ] :
    Integrable (fun a => tiledMinimizingValue G U ν hν P i a x ^ 4) μ := by
  let F := tiledMinimizingJointField G U ν hν P i
  have h := (F.data.memLp_comp (μ := μ) 4 (fun H => H x)).integrable_norm_pow
    (by norm_num : 4 ≠ 0)
  apply h.congr
  filter_upwards with a
  simp only [real_norm_pow_four, F, tiledMinimizingJointField_toFun]

lemma integrable_tiledSignedFieldJump_pow_four (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (c : Choice)
    {μ : Measure (Environment × GridOffset U)} [IsFiniteMeasure μ] :
    Integrable (fun a => tiledSignedFieldJump G U ν hν P c a ^ 4) μ := by
  simpa only [tiledSignedFieldJump_pow_four] using
    integrable_tiledMinimizingValue_pow_four G U ν hν P c.1 (tiledJumpPoint c) (μ := μ)

lemma measurable_tiledSignedFieldJump (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (c : Choice) :
    Measurable (fun a => tiledSignedFieldJump G U ν hν P c a) := by
  unfold tiledSignedFieldJump
  exact measurable_const.mul
    ((tiledMinimizingJointField G U ν hν P c.1).data.measurable_comp
      (fun H => H (tiledJumpPoint c)))

lemma measurable_tiledJointFieldJump (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) (c : Choice) :
    Measurable (fun a => tiledJointFieldJump G U ν hν P Q c a) := by
  unfold tiledJointFieldJump
  exact (WithLp.measurable_toLp 2 (ℝ × ℝ)).comp
    ((measurable_tiledSignedFieldJump G U ν hν P c).prodMk
      (measurable_tiledSignedFieldJump G U ν hν Q c))

lemma measurable_tiledJointFieldFourthEnvelope (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    Measurable (fun a => tiledJointFieldFourthEnvelope G U ν hν P Q a) := by
  unfold tiledJointFieldFourthEnvelope
  apply Finset.measurable_sum
  intro c _hc
  exact (measurable_tiledJointFieldJump G U ν hν P Q c).norm.pow_const 4

lemma integrable_tiledJointFieldFourthEnvelope (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) :
    Integrable (fun a => tiledJointFieldFourthEnvelope G U ν hν P Q a) (jointLaw D U) := by
  have hmajor : Integrable (fun a => ∑ c : Choice,
      2 * (tiledSignedFieldJump G U ν hν P c a ^ 4 +
        tiledSignedFieldJump G U ν hν Q c a ^ 4)) (jointLaw D U) := by
    apply integrable_finsetSum
    intro c _hc
    exact ((integrable_tiledSignedFieldJump_pow_four G U ν hν P c).add
      (integrable_tiledSignedFieldJump_pow_four G U ν hν Q c)).const_mul 2
  apply hmajor.mono' (measurable_tiledJointFieldFourthEnvelope G U ν hν P Q).aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_of_nonneg (by unfold tiledJointFieldFourthEnvelope; positivity)]
  unfold tiledJointFieldFourthEnvelope
  apply Finset.sum_le_sum
  intro c _hc
  exact norm_tiledJointFieldJump_pow_four_le G U ν hν P Q c a

lemma integrable_fullFieldFourthEnvelope (D : StationaryModel)
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B) :
    Integrable (fullFieldFourthEnvelope u) D.π := by
  apply Integrable.of_bound (measurable_fullFieldFourthEnvelope hu).aestronglyMeasurable
    (4 * (1 + 2 * B) ^ 4)
  filter_upwards with ω
  rw [Real.norm_of_nonneg (fullFieldFourthEnvelope_nonneg u ω)]
  exact fullFieldFourthEnvelope_le_of_bounded hB hbound ω

lemma integrable_tiledJointFieldFourthMoment_fiber (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) :
    Integrable (fun ω => ∫ θ, tiledJointFieldFourthEnvelope G U ν hν P Q (ω, θ)
      ∂offsetLaw U) D.π := by
  exact (integrable_tiledJointFieldFourthEnvelope D G U ν hν P Q).integral_prod_left

/-- **Process-to-joint comparison.** This is generally an inequality, since
an offset average need not commute with a fourth power. -/
theorem fullFieldFourthMoment_le_tiledJointFieldFourthMoment
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2)) :
    fullFieldFourthMoment D
      (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) ≤
      tiledJointFieldFourthMoment D G U ν hν
        (coordinateDatum 0 qP) (coordinateDatum 1 qQ) := by
  let _ : Nonempty Environment := nonempty_of_isProbabilityMeasure D.π
  let BP := tiledPotentialJointBound G U ν hν (coordinateDatum 0 qP)
  let BQ := tiledPotentialJointBound G U ν hν (coordinateDatum 1 qQ)
  have hBP : 0 ≤ BP := (norm_nonneg _).trans
    (norm_environmentMarginalTrialValue_le D G U ν hν _ (Classical.choice inferInstance))
  have hBQ : 0 ≤ BQ := (norm_nonneg _).trans
    (norm_environmentMarginalTrialValue_le D G U ν hν _ (Classical.choice inferInstance))
  have hleft : Integrable (fullFieldFourthEnvelope
      (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ))) D.π := by
    apply integrable_fullFieldFourthEnvelope D
      (measurable_tiledTrialVector D G U ν hν _ _) (add_nonneg hBP hBQ)
    exact norm_tiledTrialVector_le D G U ν hν _ _
  have hjoint := integrable_tiledJointFieldFourthEnvelope D G U ν hν
    (coordinateDatum 0 qP) (coordinateDatum 1 qQ)
  unfold fullFieldFourthMoment tiledJointFieldFourthMoment
  rw [integral_prod _ hjoint]
  exact integral_mono hleft (integrable_tiledJointFieldFourthMoment_fiber D G U ν hν _ _)
    (fullFieldFourthEnvelope_coordinateDatum_le D G U ν hν qP qQ)

/-- The exact transfer defect between the joint envelope and its offset
marginal's process moment. -/
noncomputable def tiledOffsetMarginalFourthDefect (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (qP qQ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  tiledJointFieldFourthMoment D G U ν hν
      (coordinateDatum 0 qP) (coordinateDatum 1 qQ) -
    fullFieldFourthMoment D
      (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ))

lemma fullFieldFourthMoment_add_tiledOffsetMarginalFourthDefect
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2)) :
    fullFieldFourthMoment D
        (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) +
      tiledOffsetMarginalFourthDefect D G U ν hν qP qQ =
      tiledJointFieldFourthMoment D G U ν hν
        (coordinateDatum 0 qP) (coordinateDatum 1 qQ) := by
  unfold tiledOffsetMarginalFourthDefect
  ring

lemma tiledOffsetMarginalFourthDefect_nonneg (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (qP qQ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ tiledOffsetMarginalFourthDefect D G U ν hν qP qQ := by
  exact sub_nonneg.mpr
    (fullFieldFourthMoment_le_tiledJointFieldFourthMoment D G U ν hν qP qQ)

/-- Stationary origin fourth moment of one full minimizing-field component. -/
noncomputable def tiledOriginFourthMoment (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) : ℝ :=
  ∫ a, tiledMinimizingValue G U ν hν P i a 0 ^ 4 ∂jointLaw D U

/-- Joint stationarity removes the backward evaluation point after taking the
fourth power. -/
lemma integral_tiledSignedFieldJump_pow_four_eq_origin
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (c : Choice) :
    (∫ a, tiledSignedFieldJump G U ν hν P c a ^ 4 ∂jointLaw D U) =
      tiledOriginFourthMoment D G U ν hν P c.1 := by
  rcases c with ⟨i, b⟩
  cases b with
  | false =>
      simp only [tiledSignedFieldJump_pow_four, tiledJumpPoint, Bool.false_eq_true,
        ↓reduceIte]
      simpa only [zero_sub, tiledOriginFourthMoment] using
        (integral_jointBackward_of_covariant D U
          (fun a x => tiledMinimizingValue G U ν hν P i a x ^ 4)
          (by
            intro z a x
            rw [tiledMinimizingValue_translate]) i 0)
  | true =>
      simp [tiledOriginFourthMoment, tiledJumpPoint]

/-- The two signs for each axis give exactly a factor of two. -/
lemma sum_integral_tiledSignedFieldJump_pow_four
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∑ c : Choice, ∫ a, tiledSignedFieldJump G U ν hν P c a ^ 4 ∂jointLaw D U) =
      2 * (tiledOriginFourthMoment D G U ν hν P 0 +
        tiledOriginFourthMoment D G U ν hν P 1) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, integral_tiledSignedFieldJump_pow_four_eq_origin]
  simp only [Fin.sum_univ_two]
  ring

/-- The four-cell local conversion, stated using the named origin moments. -/
lemma integral_localMinimizing_fourthEnergy_eq_originMoments
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, CellGrid.Rect.fourthEnergy U
      (localGradient U ν hν (fieldCellFaceData G U a 0) P) ∂jointLaw D U) =
      tiledOriginFourthMoment D G U ν hν P 0 +
        tiledOriginFourthMoment D G U ν hν P 1 := by
  exact integral_localMinimizing_fourthEnergy D G U ν hν P

/-- Joint-envelope estimate in terms of the two scalar origin fourth moments. -/
theorem tiledJointFieldFourthMoment_le_four_origin
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    tiledJointFieldFourthMoment D G U ν hν P Q ≤
      4 * (tiledOriginFourthMoment D G U ν hν P 0 +
        tiledOriginFourthMoment D G U ν hν P 1 +
        tiledOriginFourthMoment D G U ν hν Q 0 +
        tiledOriginFourthMoment D G U ν hν Q 1) := by
  have hmajor : Integrable (fun a => ∑ c : Choice,
      2 * (tiledSignedFieldJump G U ν hν P c a ^ 4 +
        tiledSignedFieldJump G U ν hν Q c a ^ 4)) (jointLaw D U) := by
    apply integrable_finsetSum
    intro c _hc
    exact ((integrable_tiledSignedFieldJump_pow_four G U ν hν P c).add
      (integrable_tiledSignedFieldJump_pow_four G U ν hν Q c)).const_mul 2
  unfold tiledJointFieldFourthMoment
  calc
    (∫ a, tiledJointFieldFourthEnvelope G U ν hν P Q a ∂jointLaw D U) ≤
        ∫ a, ∑ c : Choice, 2 * (tiledSignedFieldJump G U ν hν P c a ^ 4 +
          tiledSignedFieldJump G U ν hν Q c a ^ 4) ∂jointLaw D U := by
      apply integral_mono (integrable_tiledJointFieldFourthEnvelope D G U ν hν P Q) hmajor
      intro a
      unfold tiledJointFieldFourthEnvelope
      apply Finset.sum_le_sum
      intro c _hc
      exact norm_tiledJointFieldJump_pow_four_le G U ν hν P Q c a
    _ = ∑ c : Choice, ∫ a, 2 * (tiledSignedFieldJump G U ν hν P c a ^ 4 +
          tiledSignedFieldJump G U ν hν Q c a ^ 4) ∂jointLaw D U := by
      apply integral_finsetSum
      intro c _hc
      exact ((integrable_tiledSignedFieldJump_pow_four G U ν hν P c).add
        (integrable_tiledSignedFieldJump_pow_four G U ν hν Q c)).const_mul 2
    _ = 4 * (tiledOriginFourthMoment D G U ν hν P 0 +
          tiledOriginFourthMoment D G U ν hν P 1 +
          tiledOriginFourthMoment D G U ν hν Q 0 +
          tiledOriginFourthMoment D G U ν hν Q 1) := by
      simp_rw [integral_const_mul, integral_add
        (integrable_tiledSignedFieldJump_pow_four G U ν hν P _)
        (integrable_tiledSignedFieldJump_pow_four G U ν hν Q _), mul_add,
        Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_integral_tiledSignedFieldJump_pow_four]
      ring

/-- **Full-field/process fourth moment bounded by the literal joint cell
fourth energies.** `Rect.fourthEnergy` retains `area⁻¹`, horizontal/vertical
sums, and all boundary half-weights. -/
theorem fullFieldFourthMoment_le_four_mul_cellFourthEnergy
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2)) :
    fullFieldFourthMoment D
      (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) ≤
      4 * ((∫ a, CellGrid.Rect.fourthEnergy U
          (localGradient U ν hν (fieldCellFaceData G U a 0)
            (coordinateDatum 0 qP)) ∂jointLaw D U) +
        (∫ a, CellGrid.Rect.fourthEnergy U
          (localGradient U ν hν (fieldCellFaceData G U a 0)
            (coordinateDatum 1 qQ)) ∂jointLaw D U)) := by
  have hprocess := fullFieldFourthMoment_le_tiledJointFieldFourthMoment D G U ν hν qP qQ
  have hjoint := tiledJointFieldFourthMoment_le_four_origin D G U ν hν
    (coordinateDatum 0 qP) (coordinateDatum 1 qQ)
  have hP := integral_localMinimizing_fourthEnergy_eq_originMoments D G U ν hν
    (coordinateDatum 0 qP)
  have hQ := integral_localMinimizing_fourthEnergy_eq_originMoments D G U ν hν
    (coordinateDatum 1 qQ)
  exact hprocess.trans (hjoint.trans_eq (by linarith))

/-- The exact transfer equation with the nonnegative marginalization defect,
bounded by the same cell quantities. -/
theorem fullFieldFourthMoment_add_defect_le_four_mul_cellFourthEnergy
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2)) :
    fullFieldFourthMoment D
        (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) +
      tiledOffsetMarginalFourthDefect D G U ν hν qP qQ ≤
      4 * ((∫ a, CellGrid.Rect.fourthEnergy U
          (localGradient U ν hν (fieldCellFaceData G U a 0)
            (coordinateDatum 0 qP)) ∂jointLaw D U) +
        (∫ a, CellGrid.Rect.fourthEnergy U
          (localGradient U ν hν (fieldCellFaceData G U a 0)
            (coordinateDatum 1 qQ)) ∂jointLaw D U)) := by
  rw [fullFieldFourthMoment_add_tiledOffsetMarginalFourthDefect]
  have hjoint := tiledJointFieldFourthMoment_le_four_origin D G U ν hν
    (coordinateDatum 0 qP) (coordinateDatum 1 qQ)
  have hP := integral_localMinimizing_fourthEnergy_eq_originMoments D G U ν hν
    (coordinateDatum 0 qP)
  have hQ := integral_localMinimizing_fourthEnergy_eq_originMoments D G U ν hν
    (coordinateDatum 1 qQ)
  exact hjoint.trans_eq (by linarith)

/-- Consequence for the original full-plane corrected fourth-jump moment.
The factor `8 = 2 * 4` contains the genuine Poisson rate two and the above
four-choice/cell comparison, not a corrector-value fourth-moment proxy. -/
theorem fullPlaneAnnealedCoordinateTiledTrialCorrectedFourthJumpMoment_le_cellFourthEnergy
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (t : ℝ) :
    fullPlaneAnnealedCorrectedFourthJumpMoment D
      (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) start t ≤
      8 * TorusWalk.timeCut t *
        ((∫ a, CellGrid.Rect.fourthEnergy U
            (localGradient U ν hν (fieldCellFaceData G U a 0)
              (coordinateDatum 0 qP)) ∂jointLaw D U) +
          (∫ a, CellGrid.Rect.fourthEnergy U
            (localGradient U ν hν (fieldCellFaceData G U a 0)
              (coordinateDatum 1 qQ)) ∂jointLaw D U)) := by
  calc
    fullPlaneAnnealedCorrectedFourthJumpMoment D
        (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) start t ≤
        2 * TorusWalk.timeCut t * fullFieldFourthMoment D
          (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) :=
      fullPlaneAnnealedTiledTrialCorrectedFourthJumpMoment_le_fullField
        D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ) start t
    _ ≤ 2 * TorusWalk.timeCut t *
        (4 * ((∫ a, CellGrid.Rect.fourthEnergy U
            (localGradient U ν hν (fieldCellFaceData G U a 0)
              (coordinateDatum 0 qP)) ∂jointLaw D U) +
          (∫ a, CellGrid.Rect.fourthEnergy U
            (localGradient U ν hν (fieldCellFaceData G U a 0)
              (coordinateDatum 1 qQ)) ∂jointLaw D U))) := by
      exact mul_le_mul_of_nonneg_left
        (fullFieldFourthMoment_le_four_mul_cellFourthEnergy D G U ν hν qP qQ)
        (mul_nonneg (by norm_num) (TorusWalk.timeCut_nonneg t))
    _ = _ := by ring

end

end SquareIce.FullPlaneWalk
