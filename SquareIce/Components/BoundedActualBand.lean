import SquareIce.Components.ActualComponentBandBridge

/-!
# Bounded actual component bands

The finite-global-range condition in `SameScaleFiniteRangeRealization` is not
needed for the stationary analytic estimates.  This file first proves a
uniform geometric bound for each actual component potential, using only its
one-form and the DKKLM dual fill.  It then derives a deterministic bound for
the literal signed same-scale band.  No probability law, periodicity,
translation covariance, or measurability assumption is used in these bounds.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce
namespace ComponentBandBridge

open Components
open InfiniteVolume

noncomputable section

/-- The actual component one-form has entries of absolute value at most one. -/
lemma abs_componentForm_le_one (h : ℤ × ℤ → ℤ) (C : Set (ℤ × ℤ))
    (u v : ℤ × ℤ) :
    |componentForm 1 (evenSpin h) C u v| ≤ 1 := by
  have hs (z : ℤ × ℤ) : |evenSpin h z| = 1 := by
    rcases evenSpin_eq_or h z with hz | hz <;> simp [hz]
  unfold componentForm
  split_ifs <;> simp [hs]

/-- Along a horizontal segment, a component potential changes by at most the
number of edges. -/
lemma abs_componentPotential_horizontal_sub_le
    (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) (x : ℤ × ℤ) (n : ℕ) :
    |componentPotential h seed hC (x.1 + (n : ℤ), x.2) -
      componentPotential h seed hC x| ≤ (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hadj : Adjacent (x.1 + (n : ℤ), x.2)
          (x.1 + ((n + 1 : ℕ) : ℤ), x.2) := by
        apply Or.inl
        ext <;> simp [Nat.cast_add, Nat.cast_one] <;> ring
      have hstep :
          |componentPotential h seed hC (x.1 + ((n + 1 : ℕ) : ℤ), x.2) -
            componentPotential h seed hC (x.1 + (n : ℤ), x.2)| ≤ 1 := by
        rw [componentPotential_gradient h seed hC hadj]
        exact abs_componentForm_le_one _ _ _ _
      calc
        |componentPotential h seed hC (x.1 + ((n + 1 : ℕ) : ℤ), x.2) -
            componentPotential h seed hC x| ≤
          |componentPotential h seed hC (x.1 + ((n + 1 : ℕ) : ℤ), x.2) -
            componentPotential h seed hC (x.1 + (n : ℤ), x.2)| +
          |componentPotential h seed hC (x.1 + (n : ℤ), x.2) -
            componentPotential h seed hC x| := abs_sub_le _ _ _
        _ ≤ 1 + (n : ℤ) := add_le_add hstep ih
        _ = ((n + 1 : ℕ) : ℤ) := by push_cast; ring

/-- Outside the dual fill, the normalized component potential vanishes. -/
lemma componentPotential_eq_zero_of_not_mem_dualFill
    (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) {x : ℤ × ℤ}
    (hx : x ∉ dualFill h seed hC) :
    componentPotential h seed hC x = 0 := by
  have hp : ZeroConnected
      (componentForm 1 (evenSpin h) (complementComponent h seed)) x
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).anchor := by
    apply Classical.byContradiction
    intro hn
    exact hx hn
  have heq := eq_of_zeroConnected (componentPotential_gradient h seed hC) hp
  rw [componentPotential_anchor h seed hC] at heq
  exact heq

/-- The diameter of the dual fill gives an explicit integer bound on its
potential.  The horizontal point at distance `floor diam + 1` must be outside
the fill; its exterior value is zero. -/
theorem abs_componentPotential_le_floor_diam_add_one
    (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) (x : ℤ × ℤ) :
    |componentPotential h seed hC x| ≤
      (⌊Metric.diam (planeFill h seed hC)⌋₊ + 1 : ℕ) := by
  by_cases hx : componentPotential h seed hC x = 0
  · simp [hx]
    positivity
  let n : ℕ := ⌊Metric.diam (planeFill h seed hC)⌋₊ + 1
  let y : ℤ × ℤ := (x.1 + (n : ℤ), x.2)
  have hxFill : x ∈ dualFill h seed hC :=
    mem_dualFill_of_componentPotential_ne_zero hC hx
  have hy : y ∉ dualFill h seed hC := by
    intro hyFill
    have hd := dist_le_dualRadius_sub_one hC hyFill hxFill
    have hdist : dist (integerToPlane y) (integerToPlane x) = (n : ℝ) := by
      rw [dist_integerToPlane]
      simp [y, lInfinityDist, abs_of_nonneg]
    rw [dist_comm] at hd
    rw [hdist, dualRadius_sub_one] at hd
    have hn : Metric.diam (planeFill h seed hC) < (n : ℝ) := by
      simpa [n] using Nat.lt_floor_add_one
        (Metric.diam (planeFill h seed hC))
    linarith
  have hyzero : componentPotential h seed hC y = 0 :=
    componentPotential_eq_zero_of_not_mem_dualFill h seed hC hy
  have hp := abs_componentPotential_horizontal_sub_le h seed hC x n
  change |componentPotential h seed hC y - componentPotential h seed hC x| ≤
    (n : ℤ) at hp
  rw [hyzero] at hp
  simpa [n] using hp

/-- Every actual finite-component potential is bounded by the literal
`1 + diam` dual radius, at every face and without an activity hypothesis. -/
theorem abs_componentPotential_le_dualRadius
    (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) (x : ℤ × ℤ) :
    |(componentPotential h seed hC x : ℝ)| ≤ dualRadius h seed hC := by
  have hi := abs_componentPotential_le_floor_diam_add_one h seed hC x
  have hr : |(componentPotential h seed hC x : ℝ)| ≤
      ((⌊Metric.diam (planeFill h seed hC)⌋₊ + 1 : ℕ) : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast hi
  calc
    |(componentPotential h seed hC x : ℝ)| ≤
        ((⌊Metric.diam (planeFill h seed hC)⌋₊ + 1 : ℕ) : ℝ) := hr
    _ = (⌊Metric.diam (planeFill h seed hC)⌋₊ : ℝ) + 1 := by simp
    _ ≤ Metric.diam (planeFill h seed hC) + 1 := by
      gcongr
      exact Nat.floor_le Metric.diam_nonneg
    _ = dualRadius h seed hC := by simp [dualRadius, add_comm]


namespace ActualBandData

variable {ι : Type*} (B : ActualBandData ι)

/-- The deterministic amplitude supplied by the DKKLM fill and the explicit
same-scale cardinality box. -/
noncomputable def sameScaleValueBound : ℝ :=
  (((2 * ⌈2 * B.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ) * (2 * |B.scale|)

lemma sameScaleValueBound_nonneg : 0 ≤ B.sameScaleValueBound := by
  unfold sameScaleValueBound
  positivity

/-- The signed sum is bounded by its actual active-fibre cardinality. -/
theorem abs_value_le_card (x : Lattice) (ω : Environment) :
    |B.value x ω| ≤ (B.components x ω).card * (2 * |B.scale|) := by
  rw [B.value_eq_sum]
  calc
    |∑ i ∈ B.components x ω,
        (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
          (componentPotential (normalizedHeight ω) (B.seed i)
            (B.finiteComponent ω i) x : ℝ)| ≤
      ∑ i ∈ B.components x ω,
        |(oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
          (componentPotential (normalizedHeight ω) (B.seed i)
            (B.finiteComponent ω i) x : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ B.components x ω, (2 * |B.scale|) := by
      apply Finset.sum_le_sum
      intro i hi
      have hs : |(oddSpin (normalizedHeight ω) (B.seed i) : ℝ)| = 1 := by
        rcases oddSpin_eq_or (normalizedHeight ω) (B.seed i) with hs | hs <;>
          simp [hs]
      rw [abs_mul, hs, one_mul]
      exact (abs_componentPotential_le_dualRadius
        (normalizedHeight ω) (B.seed i) (B.finiteComponent ω i) x).trans
        ((B.mem_components.mp hi).2.2.trans (by
          linarith [le_abs_self B.scale]))
    _ = (B.components x ω).card * (2 * |B.scale|) := by
      simp [nsmul_eq_mul]

/-- A single explicit bound for the literal signed band, uniform in both the
face and the full-plane environment. -/
theorem abs_value_le_sameScaleValueBound (x : Lattice) (ω : Environment) :
    |B.value x ω| ≤ B.sameScaleValueBound := by
  apply (B.abs_value_le_card x ω).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ 2 * |B.scale|)
  exact_mod_cast B.card_components_le x ω

/-- The real band is the cast of one literal integer sum. -/
theorem value_eq_intCast_sum (x : Lattice) (ω : Environment) :
    B.value x ω = ((∑ i ∈ B.components x ω,
      oddSpin (normalizedHeight ω) (B.seed i) *
        componentPotential (normalizedHeight ω) (B.seed i)
          (B.finiteComponent ω i) x : ℤ) : ℝ) := by
  rw [B.value_eq_sum]
  push_cast
  rfl

/-- Finite range is valid at each fixed face, even though it is not valid for
the whole lattice-field function in the old realization interface. -/
theorem finite_range_value (x : Lattice) :
    (Set.range (fun ω => B.value x ω)).Finite := by
  let K : ℕ := ⌈B.sameScaleValueBound⌉₊
  apply ((Set.finite_Icc (-(K : ℤ)) (K : ℤ)).image
    (fun z : ℤ => (z : ℝ))).subset
  rintro _ ⟨ω, rfl⟩
  let a : ℤ := ∑ i ∈ B.components x ω,
    oddSpin (normalizedHeight ω) (B.seed i) *
      componentPotential (normalizedHeight ω) (B.seed i)
        (B.finiteComponent ω i) x
  have hval : B.value x ω = (a : ℝ) := B.value_eq_intCast_sum x ω
  have ha : |(a : ℝ)| ≤ (K : ℝ) := by
    rw [← hval]
    exact (B.abs_value_le_sameScaleValueBound x ω).trans (Nat.le_ceil _)
  have haZ : |a| ≤ (K : ℤ) := by
    rw [← Int.cast_abs] at ha
    exact_mod_cast ha
  refine ⟨a, ?_, hval.symm⟩
  rw [abs_le] at haZ
  exact ⟨haZ.1, haZ.2⟩

/-- Normed form used directly by the stationary observable interface. -/
theorem norm_value_le_sameScaleValueBound (x : Lattice) (ω : Environment) :
    ‖B.value x ω‖ ≤ B.sameScaleValueBound := by
  simpa only [Real.norm_eq_abs] using B.abs_value_le_sameScaleValueBound x ω

end ActualBandData


open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.StationaryModel.StreamEstimates

/-- Bounded measurable covariant face data.  Unlike
`StationaryCellTrial.FiniteRangeFaceField`, this does not ask for finiteness of
the range in the whole function space `Lattice → ℝ`. -/
structure BoundedCovariantFaceField where
  toFun : Environment → Lattice → ℝ
  measurable_toFun : ∀ x, Measurable (fun ω => toFun ω x)
  bound : ℝ
  norm_le : ∀ ω x, ‖toFun ω x‖ ≤ bound
  covariant : ∀ z ω x, toFun (translate z ω) x = toFun ω (x + z)

namespace BoundedCovariantFaceField

open InfiniteVolume.StationaryCellTrial

/-- Evaluation as the exact bounded real observable needed by the stream
estimates. -/
noncomputable def streamFace {D : StationaryModel}
    (G : BoundedCovariantFaceField) (x : Lattice) : StreamBoundedFace D where
  toFun := fun ω => G.toFun ω x
  measurable_toFun := G.measurable_toFun x
  bound := G.bound
  norm_le := fun ω => G.norm_le ω x

lemma streamFace_toFun {D : StationaryModel}
    (G : BoundedCovariantFaceField) (x : Lattice) (ω : Environment) :
    (streamFace (D := D) G x).toFun ω = G.toFun ω x := rfl

lemma coeFn_streamFace_toLp {D : StationaryModel}
    (G : BoundedCovariantFaceField) (x : Lattice) (p : ℝ≥0∞) :
    (streamFace (D := D) G x).toLp p =ᵐ[D.π]
      fun ω => (G.toFun ω x : ℂ) :=
  (streamFace (D := D) G x).coeFn_toLp p

/-- Extension to the checkerboard-phase space, with no use of finite range. -/
noncomputable def phaseFaceLp (D : StationaryModel)
    (G : BoundedCovariantFaceField) (x : Lattice) (p : ℝ≥0∞) :
    Lp ℂ p (law D) := by
  let ψ := streamFace (D := D) G x
  have hm : Measurable (fun a : Ω => (ψ.toFun a.1 : ℂ)) :=
    Complex.measurable_ofReal.comp (ψ.measurable_toFun.comp measurable_fst)
  exact (MemLp.of_bound hm.aestronglyMeasurable ψ.bound
    (ae_of_all _ (fun a => ψ.norm_complex_le a.1))).toLp _

lemma coeFn_phaseFaceLp (D : StationaryModel)
    (G : BoundedCovariantFaceField) (x : Lattice) (p : ℝ≥0∞) :
    phaseFaceLp D G x p =ᵐ[law D]
      fun a : Ω => (G.toFun a.1 x : ℂ) := by
  unfold phaseFaceLp
  apply MemLp.coeFn_toLp

/-- The first genuine phase-field corrector on bounded covariant data. -/
theorem norm_streamCorrectorOne_face (D : StationaryModel)
    (G : BoundedCovariantFaceField) (x : Lattice) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorOne D p μ (phaseFaceLp D G x p)‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖phaseFaceLp D G x p‖ := by
  exact norm_streamCorrectorOne_le D p hμ (phaseFaceLp D G x p)

/-- The second genuine phase-field corrector on bounded covariant data. -/
theorem norm_streamCorrectorTwo_face (D : StationaryModel)
    (G : BoundedCovariantFaceField) (x : Lattice) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorTwo D p μ (phaseFaceLp D G x p)‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖phaseFaceLp D G x p‖ := by
  exact norm_streamCorrectorTwo_le D p hμ (phaseFaceLp D G x p)

local instance fact_one_le_four_bounded : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- `flx1`, specialized to bounded measurable covariant data. -/
theorem flx1_face (D : StationaryModel)
    (G : BoundedCovariantFaceField) (x : Lattice) {m : ℝ} (hm : 0 < m)
    (u : Lp ℂ 4 D.π) :
    streamDualNorm D hm
        (streamOperator D (streamFace G x) (fourToTwo D u)) ≤
      16 * ‖(streamFace (D := D) G x).toLp 4‖ * streamGradientNorm D 4 u := by
  exact flx1 D (streamFace G x) hm u

/-- `flx2`, including the actual translated-increment norm. -/
theorem flx2_face (D : StationaryModel)
    (G : BoundedCovariantFaceField) (x : Lattice) {m : ℝ} (hm : 0 < m)
    (u : Lp ℂ 4 D.π) :
    streamDualNorm D hm
        (streamOperator D (streamFace G x) (fourToTwo D u)) ≤
      16 * Real.sqrt 2 * streamDFaceNorm D (streamFace G x) * ‖u‖ := by
  exact flx2 D (streamFace G x) hm u

end BoundedCovariantFaceField

/-- Replacement for `SameScaleFiniteRangeRealization`.  Its values are still
exactly the signed actual same-scale component band.  Only pointwise
measurability, a uniform numerical bound and covariance are required of the
field; the band builder below proves the uniform bound geometrically. -/
structure SameScaleBoundedRealization {ι : Type*}
    (B : ActualBandData ι) where
  field : BoundedCovariantFaceField
  value_eq : ∀ (ω : Environment) (x : Lattice),
    field.toFun ω x = B.value x ω

namespace ActualBandData

variable {ι : Type*} (B : ActualBandData ι)

/-- Build bounded covariant data from precisely the two remaining actual-band
inputs.  Boundedness is not an input: it is the DKKLM radius/count theorem
above.  This constructor is not an existence assertion for either hypothesis. -/
def toBoundedRealization
    (hmeas : ∀ x, Measurable (fun ω => B.value x ω))
    (hcov : ∀ z ω x, B.value x (translate z ω) = B.value (x + z) ω) :
    SameScaleBoundedRealization B where
  field := {
    toFun := fun ω x => B.value x ω
    measurable_toFun := hmeas
    bound := B.sameScaleValueBound
    norm_le := fun ω x => B.norm_value_le_sameScaleValueBound x ω
    covariant := hcov }
  value_eq := fun _ _ => rfl

end ActualBandData

namespace SameScaleFiniteRangeRealization

variable {ι : Type*} {B : ActualBandData ι}

/-- The old, faulty-for-nonzero-finite-bands interface is strictly stronger at
the analytic boundary: it gives the bounded replacement, whose uniform bound
is again taken from the actual component geometry. -/
def toBounded (R : SameScaleFiniteRangeRealization B) :
    SameScaleBoundedRealization B where
  field := {
    toFun := R.field.data.toFun
    measurable_toFun := fun x => (measurable_pi_apply x).comp R.field.data.measurable_toFun
    bound := B.sameScaleValueBound
    norm_le := by
      intro ω x
      rw [R.value_eq]
      exact B.norm_value_le_sameScaleValueBound x ω
    covariant := R.field.covariant }
  value_eq := R.value_eq

end SameScaleFiniteRangeRealization

namespace SameScaleBoundedRealization

variable {ι : Type*} {B : ActualBandData ι}
  (R : SameScaleBoundedRealization B)

lemma coeFn_band_Lp {D : StationaryModel} (x : Lattice) (p : ℝ≥0∞) :
    (BoundedCovariantFaceField.streamFace (D := D) R.field x).toLp p =ᵐ[D.π]
      fun ω => (B.value x ω : ℂ) := by
  filter_upwards [BoundedCovariantFaceField.coeFn_streamFace_toLp R.field x p] with ω hω
  rw [hω]
  exact congrArg (fun r : ℝ => (r : ℂ)) (R.value_eq ω x)

lemma coeFn_band_phaseLp (D : StationaryModel) (x : Lattice) (p : ℝ≥0∞) :
    BoundedCovariantFaceField.phaseFaceLp D R.field x p =ᵐ[law D]
      fun a : Ω => (B.value x a.1 : ℂ) := by
  filter_upwards [BoundedCovariantFaceField.coeFn_phaseFaceLp D R.field x p] with a ha
  rw [ha]
  exact congrArg (fun r : ℝ => (r : ℂ)) (R.value_eq a.1 x)

/-- Literal-band first corrector estimate, without whole-function finite range. -/
theorem norm_streamCorrectorOne_band (D : StationaryModel)
    (x : Lattice) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorOne D p μ
        (BoundedCovariantFaceField.phaseFaceLp D R.field x p)‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ *
        ‖BoundedCovariantFaceField.phaseFaceLp D R.field x p‖ :=
  BoundedCovariantFaceField.norm_streamCorrectorOne_face D R.field x p hμ

/-- Literal-band second corrector estimate, without whole-function finite range. -/
theorem norm_streamCorrectorTwo_band (D : StationaryModel)
    (x : Lattice) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorTwo D p μ
        (BoundedCovariantFaceField.phaseFaceLp D R.field x p)‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ *
        ‖BoundedCovariantFaceField.phaseFaceLp D R.field x p‖ :=
  BoundedCovariantFaceField.norm_streamCorrectorTwo_face D R.field x p hμ

local instance fact_one_le_four_bounded_band : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Literal-band `flx1` on the bounded replacement. -/
theorem flx1_band (D : StationaryModel)
    (x : Lattice) {m : ℝ} (hm : 0 < m) (u : Lp ℂ 4 D.π) :
    streamDualNorm D hm
        (streamOperator D (BoundedCovariantFaceField.streamFace R.field x)
          (fourToTwo D u)) ≤
      16 * ‖(BoundedCovariantFaceField.streamFace (D := D) R.field x).toLp 4‖ *
        streamGradientNorm D 4 u :=
  BoundedCovariantFaceField.flx1_face D R.field x hm u

/-- Literal-band `flx2` on the bounded replacement. -/
theorem flx2_band (D : StationaryModel)
    (x : Lattice) {m : ℝ} (hm : 0 < m) (u : Lp ℂ 4 D.π) :
    streamDualNorm D hm
        (streamOperator D (BoundedCovariantFaceField.streamFace R.field x)
          (fourToTwo D u)) ≤
      16 * Real.sqrt 2 *
        streamDFaceNorm D (BoundedCovariantFaceField.streamFace R.field x) * ‖u‖ :=
  BoundedCovariantFaceField.flx2_face D R.field x hm u

/-- Covariance remains exact for the actual signed values when the remaining
geometric covariance input is supplied. -/
theorem value_translate (R : SameScaleBoundedRealization B)
    (z x : Lattice) (ω : Environment) :
    B.value x (translate z ω) = B.value (x + z) ω := by
  rw [← R.value_eq, ← R.value_eq]
  exact R.field.covariant z ω x

end SameScaleBoundedRealization

end
end ComponentBandBridge
end SquareIce

#print axioms SquareIce.ComponentBandBridge.abs_componentForm_le_one
#print axioms SquareIce.ComponentBandBridge.abs_componentPotential_horizontal_sub_le
#print axioms SquareIce.ComponentBandBridge.componentPotential_eq_zero_of_not_mem_dualFill
#print axioms SquareIce.ComponentBandBridge.abs_componentPotential_le_floor_diam_add_one
#print axioms SquareIce.ComponentBandBridge.abs_componentPotential_le_dualRadius
#print axioms SquareIce.ComponentBandBridge.ActualBandData.value_eq_intCast_sum
#print axioms SquareIce.ComponentBandBridge.ActualBandData.abs_value_le_card
#print axioms SquareIce.ComponentBandBridge.ActualBandData.abs_value_le_sameScaleValueBound
#print axioms SquareIce.ComponentBandBridge.ActualBandData.finite_range_value
#print axioms SquareIce.ComponentBandBridge.ActualBandData.norm_value_le_sameScaleValueBound
#print axioms SquareIce.ComponentBandBridge.ActualBandData.toBoundedRealization
#print axioms SquareIce.ComponentBandBridge.SameScaleFiniteRangeRealization.toBounded
#print axioms SquareIce.ComponentBandBridge.BoundedCovariantFaceField.coeFn_streamFace_toLp
#print axioms SquareIce.ComponentBandBridge.BoundedCovariantFaceField.coeFn_phaseFaceLp
#print axioms SquareIce.ComponentBandBridge.BoundedCovariantFaceField.norm_streamCorrectorOne_face
#print axioms SquareIce.ComponentBandBridge.BoundedCovariantFaceField.norm_streamCorrectorTwo_face
#print axioms SquareIce.ComponentBandBridge.BoundedCovariantFaceField.flx1_face
#print axioms SquareIce.ComponentBandBridge.BoundedCovariantFaceField.flx2_face
#print axioms SquareIce.ComponentBandBridge.SameScaleBoundedRealization.coeFn_band_Lp
#print axioms SquareIce.ComponentBandBridge.SameScaleBoundedRealization.coeFn_band_phaseLp
#print axioms SquareIce.ComponentBandBridge.SameScaleBoundedRealization.norm_streamCorrectorOne_band
#print axioms SquareIce.ComponentBandBridge.SameScaleBoundedRealization.norm_streamCorrectorTwo_band
#print axioms SquareIce.ComponentBandBridge.SameScaleBoundedRealization.flx1_band
#print axioms SquareIce.ComponentBandBridge.SameScaleBoundedRealization.flx2_band
#print axioms SquareIce.ComponentBandBridge.SameScaleBoundedRealization.value_translate
