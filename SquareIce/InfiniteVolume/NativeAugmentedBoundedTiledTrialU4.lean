/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAugmentedBoundedCellResponse

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# The literal tiled potential on the bounded phase-augmented carrier

This is the bounded-field version of `NativeTiledTrialU4`, without a
finite-range replacement. The zero-boundary solver is the original
`localPotential`; the carrier is exactly `(law D).prod (offsetLaw U)`.
No stationarized infinite-volume corrector or changing-cell law is asserted.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeTiledTrialU4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid
open CellGrid.Rect

noncomputable section

local instance augTiledNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance augTiledNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance augTiledEdgeMeasurableSpace (U : Rect) :
    MeasurableSpace (Rect.EdgeField U) := borel _
local instance augTiledEdgeBorelSpace (U : Rect) : BorelSpace (Rect.EdgeField U) := ⟨rfl⟩
local instance augTiledPairMeasurableSpace (U : Rect) :
    MeasurableSpace (PairSpace (Rect.EdgeField U)) := borel _
local instance augTiledPairBorelSpace (U : Rect) :
    BorelSpace (PairSpace (Rect.EdgeField U)) := ⟨rfl⟩
local instance augTiledOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance augTiledJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

private lemma augDirichletGradient_injective (U : Rect) :
    Function.Injective (Rect.dirichletGradient U) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  apply Subtype.ext
  funext x
  have hsq := dirichlet_apply_sq_le_horizontal U u x.1 x.2
  have hz : Rect.gradient U u.1 = 0 := hu
  rw [hz] at hsq
  simp at hsq
  simpa using hsq

/-- The original chosen zero-boundary potential is jointly measurable. The
proof inverts its Dirichlet gradient on the range; it does not select another
potential or impose finite range. -/
theorem measurable_augmentedLocalPotential_zero
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    Measurable (fun a : Ω × GridOffset U =>
      localPotential U ν hν (augmentedCellFaceData G U a 0) P) := by
  let e := LinearEquiv.ofInjective (Rect.dirichletGradient U)
    (augDirichletGradient_injective U)
  let F : (Ω × GridOffset U) → Rect.EdgeField U := fun a =>
    WithLp.fst (localPrimalMinimizer U ν hν
      (augmentedCellFaceData G U a 0) P) - datumConstant U (WithLp.fst P)
  have hFmem (a : Ω × GridOffset U) : F a ∈ (Rect.dirichletGradient U).range := by
    refine ⟨localPotential U ν hν (augmentedCellFaceData G U a 0) P, ?_⟩
    dsimp [F]
    rw [gradient_localPotential]
    abel
  let R : (Ω × GridOffset U) → (Rect.dirichletGradient U).range :=
    fun a => ⟨F a, hFmem a⟩
  have hmin := measurable_augmentedLocalPrimalMinimizer G U ν hν P
  have hfst : Measurable (fun a : Ω × GridOffset U =>
      WithLp.fst (localPrimalMinimizer U ν hν
        (augmentedCellFaceData G U a 0) P)) := by
    exact (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable.comp hmin
  have hF : Measurable F := hfst.sub measurable_const
  have hR : Measurable R := hF.subtype_mk
  have hinv : Measurable (fun r : (Rect.dirichletGradient U).range =>
      e.symm.toLinearMap r) :=
    (LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap).measurable
  have heq : (fun a : Ω × GridOffset U =>
      localPotential U ν hν (augmentedCellFaceData G U a 0) P) =
      (fun a => e.symm.toLinearMap (R a)) := by
    funext a
    apply e.injective
    change e (localPotential U ν hν (augmentedCellFaceData G U a 0) P) =
      e (e.symm (R a))
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    change Rect.dirichletGradient U
      (localPotential U ν hν (augmentedCellFaceData G U a 0) P) = F a
    dsimp [F]
    rw [gradient_localPotential]
    abel
  rw [heq]
  exact hinv.comp hR

/-- The literal zero-boundary tiled potential on `Environment × Phase` with
its independent uniform offset. -/
def augmentedTiledPotentialValue
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Ω × GridOffset U) (x : Lattice) : ℝ :=
  (localPotential U ν hν (augmentedCellFaceData G U a x) P).1
    (gridVertex U a.2 x)

/-- Exact covariance under the native joint translation, including the phase
increment for odd lattice translations. -/
theorem augmentedTiledPotentialValue_translate
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (z x : Lattice)
    (a : Ω × GridOffset U) :
    augmentedTiledPotentialValue G U ν hν P (augmentedJointTranslate U z a) (x - z) =
      augmentedTiledPotentialValue G U ν hν P a x := by
  rcases a with ⟨⟨ω, σ⟩, θ⟩
  unfold augmentedTiledPotentialValue
  rw [augmentedCellFaceData_translate]
  change (localPotential U ν hν (augmentedCellFaceData G U ((ω, σ), θ) x) P).1
      (gridVertex U (θ - offsetCast U z) (x - z)) = _
  rw [gridVertex_translate]

/-- Joint measurability of the potential sampled over the tile containing zero. -/
theorem measurable_augmentedTiledPotentialValue_zero
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Measurable (fun a : Ω × GridOffset U =>
      augmentedTiledPotentialValue G U ν hν P a 0) := by
  classical
  have hpot := measurable_augmentedLocalPotential_zero G U ν hν P
  have heq : (fun a : Ω × GridOffset U =>
      augmentedTiledPotentialValue G U ν hν P a 0) =
      (fun a => ∑ θ : GridOffset U, if a.2 = θ then
        (localPotential U ν hν (augmentedCellFaceData G U a 0) P).1
          (gridVertex U θ 0) else 0) := by
    funext a
    simp [augmentedTiledPotentialValue]
  rw [heq]
  apply Finset.measurable_sum
  intro θ _hθ
  have hs : MeasurableSet {a : Ω × GridOffset U | a.2 = θ} := by
    change MeasurableSet ((Prod.snd : Ω × GridOffset U → GridOffset U) ⁻¹' {θ})
    exact (measurableSet_singleton θ).preimage measurable_snd
  exact Measurable.ite hs
    ((measurable_pi_apply (gridVertex U θ 0)).comp
      (measurable_subtype_coe.comp hpot)) measurable_const

/-- Joint measurability at every fixed lattice vertex. -/
theorem measurable_augmentedTiledPotentialValue
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    Measurable (fun a : Ω × GridOffset U =>
      augmentedTiledPotentialValue G U ν hν P a x) := by
  have hzero := measurable_augmentedTiledPotentialValue_zero G U ν hν P
  have hoff : Measurable (fun θ : GridOffset U => θ - offsetCast U x) :=
    measurable_of_finite _
  have htrans : Measurable (augmentedJointTranslate U x) := by
    exact (measurable_augTranslate x).comp measurable_fst |>.prodMk
      (hoff.comp measurable_snd)
  have hcomp := hzero.comp htrans
  have heq : (fun a : Ω × GridOffset U =>
      augmentedTiledPotentialValue G U ν hν P a x) =
      (fun a => augmentedTiledPotentialValue G U ν hν P
        (augmentedJointTranslate U x a) 0) := by
    funext a
    simpa only [sub_self] using
      (augmentedTiledPotentialValue_translate G U ν hν P x x a).symm
  rw [heq]
  exact hcomp

/-- The tiled representative vanishes on every geometric grid boundary. -/
theorem augmentedTiledPotentialValue_eq_zero_of_boundary
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Ω × GridOffset U) (x : Lattice)
    (hx : localCoordinate a.2.1 x.1 = 0 ∨ localCoordinate a.2.2 x.2 = 0) :
    augmentedTiledPotentialValue G U ν hν P a x = 0 := by
  apply (localPotential U ν hν (augmentedCellFaceData G U a x) P).2
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (Or.inr (Or.inl hx))

/-- On a vertex of the tile containing zero, the restriction is exactly the
original minimizing cell potential, including duplicated boundary vertices. -/
theorem augmentedTiledPotentialValue_cellVertexPoint
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Ω × GridOffset U)
    (v : Rect.Vertex U) :
    augmentedTiledPotentialValue G U ν hν P a (cellVertexPoint U a.2 v) =
      (localPotential U ν hν (augmentedCellFaceData G U a 0) P).1 v := by
  by_cases hv : v.1.val = 0 ∨ v.1.val = U.m ∨ v.2.val = 0 ∨ v.2.val = U.n
  · have hc := localCoordinate_cellVertexPoint U a.2 v
    have hz : localCoordinate a.2.1 (cellVertexPoint U a.2 v).1 = 0 ∨
        localCoordinate a.2.2 (cellVertexPoint U a.2 v).2 = 0 := by
      rcases hv with h | h | h | h
      · left; simp [h] at hc ⊢; exact hc.1
      · left; simp [h] at hc ⊢; exact hc.1
      · right; simp [h] at hc ⊢; exact hc.2
      · right; simp [h] at hc ⊢; exact hc.2
    rw [augmentedTiledPotentialValue_eq_zero_of_boundary G U ν hν P a _ hz]
    exact ((localPotential U ν hν (augmentedCellFaceData G U a 0) P).2 v hv).symm
  · have hv1 : v.1.val < U.m := by
      push Not at hv
      omega
    have hv2 : v.2.val < U.n := by
      push Not at hv
      omega
    have ha := cellAnchor_cellVertexPoint_of_interior U a.2 v hv1 hv2
    have hv' := gridVertex_cellVertexPoint_of_interior U a.2 v hv1 hv2
    unfold augmentedTiledPotentialValue augmentedCellFaceData cellFaceData
    rw [ha, hv']

private lemma one_quarter_le_vertexWeight (U : Rect) (v : Rect.Vertex U) :
    (1 / 4 : ℝ) ≤ Rect.vertexWeight U v := by
  have hx := Rect.one_half_le_coordWeight v.1
  have hy := Rect.one_half_le_coordWeight v.2
  calc
    (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
    _ ≤ Rect.coordWeight U.m v.1 * Rect.coordWeight U.n v.2 :=
      mul_le_mul hx hy (by norm_num) (Rect.coordWeight_pos _).le
    _ = Rect.vertexWeight U v := rfl

/-- A deterministic bound, depending only on the field bound, cell, mass and
fixed datum, for the original local potential at every vertex. -/
noncomputable def augmentedLocalPotentialBound
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (P : Datum2) : ℝ :=
  Real.sqrt (4 * (U.m : ℝ) ^ 2 * Rect.area U *
    correctorGradientConstant ν G.bound * ‖P‖ ^ 2)

private lemma localPotential_sq_le_bound_sq
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Ω × GridOffset U) (x : Lattice) :
    ((localPotential U ν hν (augmentedCellFaceData G U a x) P).1
      (gridVertex U a.2 x)) ^ 2 ≤ (augmentedLocalPotentialBound G U ν P) ^ 2 := by
  let u := localPotential U ν hν (augmentedCellFaceData G U a x) P
  let v := gridVertex U a.2 x
  have hsingle : Rect.vertexWeight U v * u.1 v ^ 2 ≤ FiniteCell.Response.Grid.vertexSq U u.1 := by
    unfold FiniteCell.Response.Grid.vertexSq
    simpa only [pow_two, mul_assoc] using Finset.single_le_sum
      (fun k _ => mul_nonneg (Rect.vertexWeight_pos U k).le (sq_nonneg (u.1 k)))
      (Finset.mem_univ v)
  have hw : (1 / 4 : ℝ) * u.1 v ^ 2 ≤ Rect.vertexWeight U v * u.1 v ^ 2 :=
    mul_le_mul_of_nonneg_right (one_quarter_le_vertexWeight U v) (sq_nonneg _)
  have hvs : FiniteCell.Response.Grid.vertexSq U u.1 ≤ (U.m : ℝ) ^ 2 *
      Rect.unnormalizedEnergy U (Rect.dirichletGradient U u) := by
    calc
      FiniteCell.Response.Grid.vertexSq U u.1 ≤ (U.m : ℝ) ^ 2 *
          Rect.horizontalEnergy U (Rect.dirichletGradient U u) :=
        FiniteCell.Response.Grid.vertexSq_dirichlet_le_horizontal U u
      _ ≤ (U.m : ℝ) ^ 2 * Rect.unnormalizedEnergy U (Rect.dirichletGradient U u) := by
        rw [Rect.unnormalizedEnergy_eq]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (Rect.verticalEnergy_nonneg _ _)) (sq_nonneg _)
  have hnorm : Rect.unnormalizedEnergy U (Rect.dirichletGradient U u) =
      Rect.area U * ‖Rect.dirichletGradient U u‖ ^ 2 := by
    rw [Rect.norm_sq_eq_unnormalizedEnergy]
    field_simp [ne_of_gt (Rect.area_pos U)]
  have hg : ‖Rect.dirichletGradient U u‖ ^ 2 ≤
      correctorGradientConstant ν G.bound * ‖P‖ ^ 2 := by
    dsimp [u]
    change ‖Rect.dirichletGradient U (localPotential U ν hν
      (augmentedCellFaceData G U a x) P)‖ ^ 2 ≤ _
    rw [dirichletGradient_localPotential_eq_celmassG]
    exact Rect.celmassG_norm_sq_le_correctorGradientConstant U _
      (abs_augmentedCellFaceData_le G U a x) ν hν P
  have harea : 0 ≤ Rect.area U := (Rect.area_pos U).le
  have hmaster : (1 / 4 : ℝ) * u.1 v ^ 2 ≤
      (U.m : ℝ) ^ 2 * Rect.area U * correctorGradientConstant ν G.bound * ‖P‖ ^ 2 := by
    calc
      (1 / 4 : ℝ) * u.1 v ^ 2 ≤ FiniteCell.Response.Grid.vertexSq U u.1 := hw.trans hsingle
      _ ≤ (U.m : ℝ) ^ 2 * Rect.unnormalizedEnergy U (Rect.dirichletGradient U u) := hvs
      _ = (U.m : ℝ) ^ 2 * Rect.area U * ‖Rect.dirichletGradient U u‖ ^ 2 := by
        rw [hnorm]; ring
      _ ≤ (U.m : ℝ) ^ 2 * Rect.area U *
          (correctorGradientConstant ν G.bound * ‖P‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left hg
          (mul_nonneg (sq_nonneg _) harea)
      _ = _ := by ring
  have hsq : u.1 v ^ 2 ≤ 4 * (U.m : ℝ) ^ 2 * Rect.area U *
      correctorGradientConstant ν G.bound * ‖P‖ ^ 2 := by nlinarith
  have hC : 0 ≤ correctorGradientConstant ν G.bound :=
    correctorGradientConstant_nonneg _ _
  rw [augmentedLocalPotentialBound, Real.sq_sqrt (by positivity : 0 ≤
    4 * (U.m : ℝ) ^ 2 * Rect.area U * correctorGradientConstant ν G.bound * ‖P‖ ^ 2)]
  exact hsq

/-- The direct potential has the displayed uniform norm bound. -/
theorem norm_augmentedTiledPotentialValue_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Ω × GridOffset U) (x : Lattice) :
    ‖augmentedTiledPotentialValue G U ν hν P a x‖ ≤
      augmentedLocalPotentialBound G U ν P := by
  have hs := localPotential_sq_le_bound_sq G U ν hν P a x
  have habs : |augmentedTiledPotentialValue G U ν hν P a x| ≤
      augmentedLocalPotentialBound G U ν P := by
    calc
      |augmentedTiledPotentialValue G U ν hν P a x| =
          Real.sqrt ((augmentedTiledPotentialValue G U ν hν P a x) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((augmentedLocalPotentialBound G U ν P) ^ 2) :=
        Real.sqrt_le_sqrt hs
      _ = augmentedLocalPotentialBound G U ν P :=
        Real.sqrt_sq (Real.sqrt_nonneg _)
  simpa only [Real.norm_eq_abs] using habs

/-- Every fixed-vertex fourth power is integrable on the actual augmented
product law. -/
theorem integrable_augmentedTiledPotentialValue_four
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) {μ : Measure (Ω × GridOffset U)}
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    Integrable (fun a => augmentedTiledPotentialValue G U ν hν P a x ^ 4) μ := by
  have hm := (measurable_augmentedTiledPotentialValue G U ν hν P x).pow_const 4
  apply Integrable.of_bound hm.aestronglyMeasurable
    ((augmentedLocalPotentialBound G U ν P) ^ 4)
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := norm_augmentedTiledPotentialValue_le G U ν hν P a x
  rw [Real.norm_eq_abs] at h
  calc
    augmentedTiledPotentialValue G U ν hν P a x ^ 4 =
        |augmentedTiledPotentialValue G U ν hν P a x| ^ 4 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    _ ≤ augmentedLocalPotentialBound G U ν P ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) h 4

/-- The direct bounded `L⁴` representative at a fixed lattice vertex. -/
noncomputable def augmentedTiledPotentialL4
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) {μ : Measure (Ω × GridOffset U)}
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    Lp ℂ 4 μ :=
  let f : (Ω × GridOffset U) → ℂ := fun a =>
    (augmentedTiledPotentialValue G U ν hν P a x : ℂ)
  have hf : MemLp f 4 μ := MemLp.of_bound
    (Complex.measurable_ofReal.comp
      (measurable_augmentedTiledPotentialValue G U ν hν P x)).aestronglyMeasurable
    (augmentedLocalPotentialBound G U ν P)
    (ae_of_all _ (fun a => by
      rw [Complex.norm_real]
      exact norm_augmentedTiledPotentialValue_le G U ν hν P a x))
  hf.toLp f

/-- The representative has the literal potential as its almost-everywhere value. -/
theorem coeFn_augmentedTiledPotentialL4
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) {μ : Measure (Ω × GridOffset U)}
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    augmentedTiledPotentialL4 G U ν hν P x (μ := μ) =ᵐ[μ]
      fun a => (augmentedTiledPotentialValue G U ν hν P a x : ℂ) := by
  unfold augmentedTiledPotentialL4
  exact MemLp.coeFn_toLp _


/-- Translation covariance of the direct `L⁴` representative. -/
theorem compMeasurePreserving_augmentedTiledPotentialL4
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (z x : Lattice) :
    (Lp.compMeasurePreserving (augmentedJointTranslate U z)
      (measurePreserving_augmentedCellJointTranslate D U z))
        (augmentedTiledPotentialL4 G U ν hν P x
          (μ := (law D).prod (offsetLaw U))) =
      augmentedTiledPotentialL4 G U ν hν P (x + z)
        (μ := (law D).prod (offsetLaw U)) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (augmentedTiledPotentialL4 G U ν hν P x
        (μ := (law D).prod (offsetLaw U)))
      (measurePreserving_augmentedCellJointTranslate D U z),
    coeFn_augmentedTiledPotentialL4 G U ν hν P (x + z)
      (μ := (law D).prod (offsetLaw U)),
    (measurePreserving_augmentedCellJointTranslate D U z).quasiMeasurePreserving.ae
      (coeFn_augmentedTiledPotentialL4 G U ν hν P x
        (μ := (law D).prod (offsetLaw U)))] with a htrans hright hleft
  rw [htrans]
  simp only [Function.comp_apply]
  rw [hleft, hright]
  exact congrArg (fun r : ℝ => (r : ℂ)) (by
    simpa only [add_sub_cancel_right] using
      augmentedTiledPotentialValue_translate G U ν hν P z (x + z) a)

private lemma integrable_augmentedTiledPotentialValue_four_atPoints
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (X : GridOffset U → Lattice) :
    Integrable (fun a : Ω × GridOffset U =>
      augmentedTiledPotentialValue G U ν hν P a (X a.2) ^ 4)
      ((law D).prod (offsetLaw U)) := by
  classical
  have heq : (fun a : Ω × GridOffset U =>
      augmentedTiledPotentialValue G U ν hν P a (X a.2) ^ 4) =
      (fun a => ∑ θ : GridOffset U, if a.2 = θ then
        augmentedTiledPotentialValue G U ν hν P a (X θ) ^ 4 else 0) := by
    funext a
    simp
  have hm : Measurable (fun a : Ω × GridOffset U =>
      augmentedTiledPotentialValue G U ν hν P a (X a.2) ^ 4) := by
    rw [heq]
    apply Finset.measurable_sum
    intro θ _hθ
    have hs : MeasurableSet {a : Ω × GridOffset U | a.2 = θ} := by
      exact (measurableSet_singleton θ).preimage measurable_snd
    exact Measurable.ite hs
      ((measurable_augmentedTiledPotentialValue G U ν hν P (X θ)).pow_const 4)
      measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable
    ((augmentedLocalPotentialBound G U ν P) ^ 4)
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := norm_augmentedTiledPotentialValue_le G U ν hν P a (X a.2)
  rw [Real.norm_eq_abs] at h
  calc
    augmentedTiledPotentialValue G U ν hν P a (X a.2) ^ 4 =
        |augmentedTiledPotentialValue G U ν hν P a (X a.2)| ^ 4 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    _ ≤ augmentedLocalPotentialBound G U ν P ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) h 4

private lemma integral_augmentedCovariant_atPoints
    (D : StationaryModel) (U : Rect)
    (A : (Ω × GridOffset U) → Lattice → ℝ)
    (hA : ∀ z a x, A (augmentedJointTranslate U z a) (x - z) = A a x)
    (X : GridOffset U → Lattice) (r : GridOffset U)
    (hr : ∀ θ, θ - offsetCast U (X θ) = r)
    (hInt : Integrable (fun a => A a (X a.2)) ((law D).prod (offsetLaw U))) :
    (∫ a, A a (X a.2) ∂(law D).prod (offsetLaw U)) =
      ∫ a, A (a, r) 0 ∂law D := by
  rw [integral_prod_symm _ hInt]
  have hi (θ : GridOffset U) :
      (∫ a, A (a, θ) (X θ) ∂law D) = ∫ a, A (a, r) 0 ∂law D := by
    calc
      (∫ a, A (a, θ) (X θ) ∂law D) =
          ∫ a, A (augTranslate (X θ) a, r) 0 ∂law D := by
        apply integral_congr_ae
        filter_upwards with a
        rw [← hA (X θ) (a, θ) (X θ)]
        simp only [sub_self, augmentedJointTranslate]
        rw [hr]
      _ = _ := by
        change (∫ x, (fun η : Ω => A (η, r) 0)
          ((augTranslateEquiv (X θ)) x) ∂law D) = _
        exact MeasurePreserving.integral_comp' (G := ℝ)
          (f := augTranslateEquiv (X θ)) (measurePreserving_augTranslate D _)
          (fun η : Ω => A (η, r) 0)
  change (∫ θ, ∫ a, A (a, θ) (X θ) ∂law D ∂offsetLaw U) = _
  rw [integral_congr_ae (ae_of_all _ hi), integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]

private def augmentedCovariantCellVertexForm (U : Rect)
    (A : (Ω × GridOffset U) → Lattice → ℝ) (a : Ω × GridOffset U) : ℝ :=
  (Rect.area U)⁻¹ * ∑ v : Rect.Vertex U,
    Rect.vertexWeight U v * A a (cellVertexPoint U a.2 v)

private lemma integral_augmentedCovariantCellVertexForm
    (D : StationaryModel) (U : Rect)
    (A : (Ω × GridOffset U) → Lattice → ℝ)
    (hA : ∀ z a x, A (augmentedJointTranslate U z a) (x - z) = A a x)
    (hInt : ∀ X : GridOffset U → Lattice,
      Integrable (fun a => A a (X a.2)) ((law D).prod (offsetLaw U))) :
    (∫ a, augmentedCovariantCellVertexForm U A a ∂(law D).prod (offsetLaw U)) =
      ∫ a, A a 0 ∂(law D).prod (offsetLaw U) := by
  have he (v : Rect.Vertex U) :
      (∫ a, A a (cellVertexPoint U a.2 v) ∂(law D).prod (offsetLaw U)) =
        ∫ a, A (a, FiniteRangeJointField.vertexResidue U v) 0 ∂law D := by
    exact integral_augmentedCovariant_atPoints D U A hA
      (fun θ => cellVertexPoint U θ v) (FiniteRangeJointField.vertexResidue U v)
      (by
        intro θ
        rw [offsetCast_cellVertexPoint]
        dsimp [FiniteRangeJointField.vertexResidue]
        abel; simp)
      (hInt (fun θ => cellVertexPoint U θ v))
  unfold augmentedCovariantCellVertexForm
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_const_mul, he]
    rw [integral_prod_symm _ (hInt (fun _ => 0)), integral_offset_eq_area_inv_sum]
    congr 1
    let Φ : GridOffset U → ℝ := fun θ => ∫ a, A (a, θ) 0 ∂law D
    calc
      (∑ v : Rect.Vertex U, Rect.vertexWeight U v *
          Φ (FiniteRangeJointField.vertexResidue U v)) =
          ∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (-r, -s) :=
        FiniteRangeJointField.sum_vertexWeight_vertexResidue U Φ
      _ = ∑ θ : GridOffset U, Φ (-θ) :=
        (Fintype.sum_prod_type (fun θ : GridOffset U => Φ (-θ))).symm
      _ = ∑ θ : GridOffset U, Φ θ := Equiv.sum_comp (Equiv.neg (GridOffset U)) Φ
      _ = _ := Fintype.sum_prod_type Φ
  · intro v _hv
    exact (hInt (fun θ => cellVertexPoint U θ v)).const_mul _

private lemma augmentedCovariantCellVertexForm_potential
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Ω × GridOffset U) :
    augmentedCovariantCellVertexForm U (fun b x =>
      augmentedTiledPotentialValue G U ν hν P b x ^ 4) a =
      (Rect.area U)⁻¹ * Rect.vertexFourth U
        (localPotential U ν hν (augmentedCellFaceData G U a 0) P).1 := by
  unfold augmentedCovariantCellVertexForm Rect.vertexFourth
  congr 1
  apply Finset.sum_congr rfl
  intro v _hv
  dsimp only
  rw [augmentedTiledPotentialValue_cellVertexPoint]

/-- Exact stationary-offset conversion for the fourth moment of the literal
bounded augmented tiled potential. -/
theorem integral_augmentedTiledPotential_four
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, augmentedTiledPotentialValue G U ν hν P a 0 ^ 4
      ∂(law D).prod (offsetLaw U)) =
      ∫ a, (Rect.area U)⁻¹ * Rect.vertexFourth U
        (localPotential U ν hν (augmentedCellFaceData G U a 0) P).1
        ∂(law D).prod (offsetLaw U) := by
  let A : (Ω × GridOffset U) → Lattice → ℝ := fun a x =>
    augmentedTiledPotentialValue G U ν hν P a x ^ 4
  have hA : ∀ z a x, A (augmentedJointTranslate U z a) (x - z) = A a x := by
    intro z a x
    dsimp [A]
    rw [augmentedTiledPotentialValue_translate]
  have hInt : ∀ X : GridOffset U → Lattice,
      Integrable (fun a => A a (X a.2)) ((law D).prod (offsetLaw U)) := by
    intro X
    exact integrable_augmentedTiledPotentialValue_four_atPoints D G U ν hν P X
  calc
    _ = ∫ a, augmentedCovariantCellVertexForm U A a
        ∂(law D).prod (offsetLaw U) :=
      (integral_augmentedCovariantCellVertexForm D U A hA hInt).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => augmentedCovariantCellVertexForm_potential G U ν hν P a)

/-- Fourth stationary moment controlled by the original fourth local-gradient
moment on the same augmented product law. -/
theorem integral_augmentedTiledPotential_four_le
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 1 ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    (∫ a, augmentedTiledPotentialValue G U ν hν (FiniteCell.pair p (s • p)) a 0 ^ 4
      ∂(law D).prod (offsetLaw U)) ≤
      4 * (U.m : ℝ) ^ 2 * Rect.area U *
        ∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 4
          ∂(law D).prod (offsetLaw U) := by
  let P := FiniteCell.pair p (s • p)
  have hgrad4 := integrable_augmentedDirichletGradient_four D G U ν hν hs p hp
  have hInt : ∀ X : GridOffset U → Lattice,
      Integrable (fun a : Ω × GridOffset U =>
        augmentedTiledPotentialValue G U ν hν P a (X a.2) ^ 4)
        ((law D).prod (offsetLaw U)) :=
    integrable_augmentedTiledPotentialValue_four_atPoints D G U ν hν P
  have hleft : Integrable (fun a : Ω × GridOffset U =>
      (Rect.area U)⁻¹ * Rect.vertexFourth U
        (localPotential U ν hν (augmentedCellFaceData G U a 0) P).1)
        ((law D).prod (offsetLaw U)) := by
    have hform : Integrable (fun a : Ω × GridOffset U =>
        (Rect.area U)⁻¹ * ∑ v : Rect.Vertex U, Rect.vertexWeight U v *
          augmentedTiledPotentialValue G U ν hν P a (cellVertexPoint U a.2 v) ^ 4)
        ((law D).prod (offsetLaw U)) := by
      apply Integrable.const_mul
      apply integrable_finsetSum
      intro v _hv
      exact (hInt (fun θ => cellVertexPoint U θ v)).const_mul _
    apply hform.congr
    exact ae_of_all _ (fun a => by
      simpa only [augmentedCovariantCellVertexForm] using
        augmentedCovariantCellVertexForm_potential G U ν hν P a)
  rw [show (∫ a, augmentedTiledPotentialValue G U ν hν P a 0 ^ 4
      ∂(law D).prod (offsetLaw U)) = _ from integral_augmentedTiledPotential_four
        D G U ν hν P, ← integral_const_mul]
  apply integral_mono hleft (hgrad4.const_mul _)
  intro a
  have h := Rect.vertexFourth_le_width_sq_area_sq_gradient_four U
    (localPotential U ν hν (augmentedCellFaceData G U a 0) P)
  have ha := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Rect.area_pos U).le)
  calc
    (Rect.area U)⁻¹ * Rect.vertexFourth U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) P).1 ≤
      (Rect.area U)⁻¹ * (4 * (U.m : ℝ) ^ 2 * (Rect.area U) ^ 2 *
        ‖Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G U a 0) P)‖ ^ 4) := ha
    _ = 4 * (U.m : ℝ) ^ 2 * Rect.area U *
        ‖Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G U a 0) P)‖ ^ 4 := by
      field_simp [ne_of_gt (Rect.area_pos U)]

/-- Exact fourth-moment formula for the direct bounded `L⁴` representative. -/
theorem augmentedTiledPotentialL4_norm_sq
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ‖augmentedTiledPotentialL4 G U ν hν P 0
      (μ := (law D).prod (offsetLaw U))‖ ^ 2 =
      Real.sqrt (∫ a, augmentedTiledPotentialValue G U ν hν P a 0 ^ 4
        ∂(law D).prod (offsetLaw U)) := by
  unfold augmentedTiledPotentialL4
  rw [memLp_norm_sq_eq_sqrt_integral_four]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun a => by
    dsimp only
    rw [Complex.norm_real, Real.norm_eq_abs, ← abs_pow,
      abs_of_nonneg (by positivity)])

/-- Explicit scale bound for the literal bounded augmented `L⁴` tiled trial. -/
theorem augmentedTiledPotentialL4_norm_sq_le
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 1 ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    ‖augmentedTiledPotentialL4 G U ν hν (FiniteCell.pair p (s • p)) 0
      (μ := (law D).prod (offsetLaw U))‖ ^ 2 ≤
      4 * (U.m : ℝ) * Real.sqrt (Rect.area U) *
        correctorGradientConstant ν G.bound * s ^ 2 := by
  let C := correctorGradientConstant ν G.bound
  let E := ∫ a, augmentedTiledPotentialValue G U ν hν
    (FiniteCell.pair p (s • p)) a 0 ^ 4 ∂(law D).prod (offsetLaw U)
  let R := 4 * (U.m : ℝ) * Real.sqrt (Rect.area U) * C * s ^ 2
  have hfirst := integral_augmentedTiledPotential_four_le D G U ν hν hs p hp
  have hsecond := integral_augmentedDirichletGradient_four_le D G U ν hν hs p hp
  have hcoef : 0 ≤ 4 * (U.m : ℝ) ^ 2 * Rect.area U :=
    mul_nonneg (by positivity) (Rect.area_pos U).le
  have hE : E ≤ 4 * (U.m : ℝ) ^ 2 * Rect.area U * (4 * C ^ 2 * s ^ 4) := by
    exact hfirst.trans (mul_le_mul_of_nonneg_left hsecond hcoef)
  have hC : 0 ≤ C := correctorGradientConstant_nonneg _ _
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR2 : R ^ 2 = 4 * (U.m : ℝ) ^ 2 * Rect.area U * (4 * C ^ 2 * s ^ 4) := by
    dsimp [R]
    calc
      (4 * (U.m : ℝ) * Real.sqrt (Rect.area U) * C * s ^ 2) ^ 2 =
          16 * (U.m : ℝ) ^ 2 * (Real.sqrt (Rect.area U)) ^ 2 * C ^ 2 * s ^ 4 := by ring
      _ = 16 * (U.m : ℝ) ^ 2 * Rect.area U * C ^ 2 * s ^ 4 := by
        rw [Real.sq_sqrt (Rect.area_pos U).le]
      _ = 4 * (U.m : ℝ) ^ 2 * Rect.area U * (4 * C ^ 2 * s ^ 4) := by ring
  change ‖augmentedTiledPotentialL4 G U ν hν (FiniteCell.pair p (s • p)) 0
    (μ := (law D).prod (offsetLaw U))‖ ^ 2 ≤ R
  rw [augmentedTiledPotentialL4_norm_sq]
  apply Real.sqrt_le_iff.mpr
  exact ⟨hR, hE.trans_eq hR2.symm⟩

/-- The literal `hU4` inequality at a square cell, with its actual width `r`
and collinear scale `s`, now on the bounded phase-augmented carrier. -/
theorem augmentedTiledPotentialL4_hU4_of_square
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ s)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    ‖augmentedTiledPotentialL4 G U ν hν (FiniteCell.pair p (s • p)) 0
      (μ := (law D).prod (offsetLaw U))‖ ^ 2 / (r ^ 2 * s ^ 2) ≤
      4 * correctorGradientConstant ν G.bound := by
  have h := augmentedTiledPotentialL4_norm_sq_le D G U ν hν hs p hp
  have harea : Rect.area U = r ^ 2 := by
    unfold Rect.area
    rw [hsquare, hmr]
    ring
  have hsqrt : Real.sqrt (Rect.area U) = r := by
    rw [harea, Real.sqrt_sq hr.le]
  rw [hmr, hsqrt] at h
  apply (div_le_iff₀ (by positivity : 0 < r ^ 2 * s ^ 2)).mpr
  calc
    _ ≤ 4 * r * r * correctorGradientConstant ν G.bound * s ^ 2 := h
    _ = (4 * correctorGradientConstant ν G.bound) * (r ^ 2 * s ^ 2) := by ring

end

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
