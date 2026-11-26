/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.BoundedCovariantFullFieldQjump

/-!
# Small-mass full-field fourth jumps with explicit inverse-mass budgets

The positive-mass full-field theorem absorbs `ν⁻¹` into the cell amplitude.
Here it is kept visible.  For `1 ≤ s` and `2*G.bound ≤ s`, but with no
`ν⁻¹ ≤ s` premise, the actual full-field fourth-jump moment has the budget
`16*|U|*(1+4*ν⁻²*s²)²`.  For `0<ν≤1` this gives the small-mass full-process
bound with factor `ν⁻⁴*s⁴`.  The remaining normalized dyadic scale series is
correspondingly explicit.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

set_option maxHeartbeats 800000

namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryModel InfiniteVolume.StationaryCellTrial
open ComponentBandBridge ComponentBandBridge.ComponentNormalized
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid
open CelisoReflection.GridTranspose

noncomputable section

local instance smallMassNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance smallMassNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance smallMassOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance smallMassJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure (jointLaw D U) := by
  unfold jointLaw
  infer_instance

/-- The exact constant-competitor factor before absorbing inverse mass into
an amplitude. -/
def smallMassFourthFactor (ν s : ℝ) : ℝ :=
  (1 + 4 * ν⁻¹ ^ 2 * s ^ 2) ^ 2

lemma smallMassFourthFactor_nonneg (ν s : ℝ) : 0 ≤ smallMassFourthFactor ν s := by
  unfold smallMassFourthFactor
  positivity

/-- Pointwise changing-cell estimate without the old inverse-mass/amplitude
compatibility premise. -/
theorem fourthEnergy_boundedCovariantCellData_le_smallMassFourthFactor
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (i : Axis) (s : ℝ) (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s)
    (a : Environment × GridOffset U) :
    Rect.fourthEnergy U (localGradient U ν hν
      (boundedCovariantCellFaceData G U a 0)
      (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))) ≤
      2 * Rect.area U * smallMassFourthFactor ν s := by
  let g := boundedCovariantCellFaceData G U a 0
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hK := streamOperator_coordinate_le U g i G.bound
    (abs_boundedCovariantCellFaceData_le G U a 0)
  have hC0 : 0 ≤ G.bound := by
    have h := (norm_nonneg (Rect.streamOperator U g
      (datumConstant U (EuclideanSpace.single i (1 : ℝ))))).trans hK
    linarith
  have hq : ‖datumConstant U (s • EuclideanSpace.single i (1 : ℝ))‖ = s := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0,
      datumConstant_coordinate_norm, mul_one]
  have hsrc : ‖datumConstant U (s • EuclideanSpace.single i (1 : ℝ)) -
      Rect.streamOperator U g
        (datumConstant U (EuclideanSpace.single i (1 : ℝ)))‖ ^ 2 ≤
      (2 * s) ^ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    calc
      _ ≤ ‖datumConstant U (s • EuclideanSpace.single i (1 : ℝ))‖ +
          ‖Rect.streamOperator U g
            (datumConstant U (EuclideanSpace.single i (1 : ℝ)))‖ := norm_sub_le _ _
      _ ≤ s + 2 * G.bound := add_le_add (le_of_eq hq) hK
      _ ≤ 2 * s := by linarith
  have he := fourthEnergy_le_two_area_mul_datum_add_source_sq U ν hν g
    (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))
  simp only [coordinateDatum, withLp_fst_pair, withLp_snd_pair] at he
  simp only [PiLp.norm_single, norm_one, one_pow] at he
  have hfactor : 1 + ν⁻¹ ^ 2 *
      ‖datumConstant U (s • EuclideanSpace.single i (1 : ℝ)) -
        Rect.streamOperator U g
          (datumConstant U (EuclideanSpace.single i (1 : ℝ)))‖ ^ 2 ≤
      1 + 4 * ν⁻¹ ^ 2 * s ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hsrc (sq_nonneg ν⁻¹)
    nlinarith
  exact he.trans (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (by positivity) (by positivity)).mpr hfactor)
    (mul_nonneg (by norm_num) (Rect.area_pos U).le))

/-- Integrability at arbitrary positive mass follows from the explicit
pointwise small-mass envelope. -/
theorem integrable_fourthEnergy_boundedCovariantCellData_smallMass
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (i : Axis) (s : ℝ)
    (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s) :
    Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U ν hν
        (boundedCovariantCellFaceData G U a 0)
        (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))))) (jointLaw D U) := by
  apply Integrable.of_bound
    (measurable_fourthEnergy_boundedCovariantCellData G U ν hν _).aestronglyMeasurable
    (2 * Rect.area U * smallMassFourthFactor ν s)
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (Rect.fourthEnergy_nonneg _ _)]
  exact fourthEnergy_boundedCovariantCellData_le_smallMassFourthFactor
    G U ν hν i s hs hsC a

/-- The integrated scalar cell moment with no inverse-mass/amplitude
compatibility premise. -/
theorem boundedCovariantCoordinateFourthCellMoment_le_smallMass
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (i : Axis) (s : ℝ)
    (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s) :
    boundedCovariantCoordinateFourthCellMoment D G U ν hν i
      (s • EuclideanSpace.single i (1 : ℝ)) ≤
        2 * Rect.area U * smallMassFourthFactor ν s := by
  unfold boundedCovariantCoordinateFourthCellMoment
  calc
    _ ≤ ∫ _a : Environment × GridOffset U,
        2 * Rect.area U * smallMassFourthFactor ν s ∂jointLaw D U := by
      apply integral_mono
      · exact integrable_fourthEnergy_boundedCovariantCellData_smallMass
          D G U ν hν i s hs hsC
      · exact integrable_const _
      · intro a
        exact fourthEnergy_boundedCovariantCellData_le_smallMassFourthFactor
          G U ν hν i s hs hsC a
    _ = _ := by simp

/-- Full-field fourth jumps with the inverse mass kept as an explicit
statistical factor.  In particular `ν⁻¹ ≤ s` is not assumed. -/
theorem fullFieldFourthMoment_boundedCovariant_le_smallMass
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (s : ℝ)
    (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s) :
    fullFieldFourthMoment D (boundedCovariantTiledTrialVector D G U ν hν
      (coordinateDatum 0 (s • EuclideanSpace.single 0 (1 : ℝ)))
      (coordinateDatum 1 (s • EuclideanSpace.single 1 (1 : ℝ)))) ≤
      16 * Rect.area U * smallMassFourthFactor ν s := by
  have hEP := integrable_fourthEnergy_boundedCovariantCellData_smallMass
    D G U ν hν 0 s hs hsC
  have hEQ := integrable_fourthEnergy_boundedCovariantCellData_smallMass
    D G U ν hν 1 s hs hsC
  have hmain := fullFieldFourthMoment_le_four_boundedCovariantCellFourthEnergy
    D G U ν hν
    (s • EuclideanSpace.single 0 (1 : ℝ))
    (s • EuclideanSpace.single 1 (1 : ℝ)) hEP hEQ
  have hP := boundedCovariantCoordinateFourthCellMoment_le_smallMass
    D G U ν hν 0 s hs hsC
  have hQ := boundedCovariantCoordinateFourthCellMoment_le_smallMass
    D G U ν hν 1 s hs hsC
  unfold boundedCovariantLocalMinimizingFourthCellMoment at hmain
  unfold boundedCovariantCoordinateFourthCellMoment at hP hQ
  exact hmain.trans (by nlinarith)

/-- For `0<ν≤1` and `1≤s`, the exact factor is at most the displayed
pure inverse-mass/amplitude power. -/
theorem smallMassFourthFactor_le_twentyFive
    (ν s : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) (hs : 1 ≤ s) :
    smallMassFourthFactor ν s ≤ 25 * ν⁻¹ ^ 4 * s ^ 4 := by
  have hinv : 1 ≤ ν⁻¹ := (one_le_inv₀ hν).2 hν1
  have hx : 1 ≤ ν⁻¹ * s := one_le_mul_of_one_le_of_one_le hinv hs
  have hx2 : 1 ≤ (ν⁻¹ * s) ^ 2 := one_le_pow₀ hx
  have hbase : 1 + 4 * ν⁻¹ ^ 2 * s ^ 2 ≤ 5 * (ν⁻¹ * s) ^ 2 := by
    nlinarith
  calc
    smallMassFourthFactor ν s = (1 + 4 * ν⁻¹ ^ 2 * s ^ 2) ^ 2 := rfl
    _ ≤ (5 * (ν⁻¹ * s) ^ 2) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).mpr hbase
    _ = 25 * ν⁻¹ ^ 4 * s ^ 4 := by ring

private lemma boundedCovariantLocalGradient_coordinate_norm_sq_le_smallMassBase
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (i : Axis) (s : ℝ) (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s)
    (a : Environment × GridOffset U) (x : Lattice) :
    ‖localGradient U ν hν (boundedCovariantCellFaceData G U a x)
      (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))‖ ^ 2 ≤
      1 + 4 * ν⁻¹ ^ 2 * s ^ 2 := by
  let g := boundedCovariantCellFaceData G U a x
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hK := streamOperator_coordinate_le U g i G.bound
    (abs_boundedCovariantCellFaceData_le G U a x)
  have hC0 : 0 ≤ G.bound := by
    have h := (norm_nonneg (Rect.streamOperator U g
      (datumConstant U (EuclideanSpace.single i (1 : ℝ))))).trans hK
    linarith
  have he := localGradient_norm_sq_le_datum_add_source U ν hν g
    (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))
  simp only [coordinateDatum, withLp_fst_pair, withLp_snd_pair] at he
  simp only [PiLp.norm_single, norm_one, one_pow] at he
  have hq : ‖datumConstant U (s • EuclideanSpace.single i (1 : ℝ))‖ = s := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0,
      datumConstant_coordinate_norm, mul_one]
  have hsrc : ‖datumConstant U (s • EuclideanSpace.single i (1 : ℝ)) -
      Rect.streamOperator U g (datumConstant U (EuclideanSpace.single i (1 : ℝ)))‖ ≤
        s + 2 * G.bound := by
    exact (norm_sub_le _ _).trans (add_le_add (le_of_eq hq) hK)
  have hsrcSq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hsrc
  have hsum : (s + 2 * G.bound) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
  have hprod : ν⁻¹ ^ 2 * (s + 2 * G.bound) ^ 2 ≤
      4 * ν⁻¹ ^ 2 * s ^ 2 := by
    calc
      _ ≤ ν⁻¹ ^ 2 * (4 * s ^ 2) := mul_le_mul_of_nonneg_left hsum (sq_nonneg ν⁻¹)
      _ = _ := by ring
  change ‖localGradient U ν hν g (coordinateDatum i
    (s • EuclideanSpace.single i (1 : ℝ)))‖ ^ 2 ≤ _
  exact he.trans (by nlinarith)

private lemma smallMass_dirichlet_apply_sq_le_four_area_mass_sq_norm_sq
    (U : Rect) (u : Rect.dirichlet U) (v : Rect.Vertex U) :
    u.1 v ^ 2 ≤ 4 * Rect.area U * (U.m : ℝ) ^ 2 * ‖Rect.gradient U u.1‖ ^ 2 := by
  have hsingle : (1 / 4 : ℝ) * u.1 v ^ 2 ≤
      ∑ x, Rect.vertexWeight U x * u.1 x * u.1 x := by
    calc
      (1 / 4 : ℝ) * u.1 v ^ 2 ≤ Rect.vertexWeight U v * u.1 v * u.1 v := by
        have hw : (1 / 4 : ℝ) ≤ Rect.vertexWeight U v := by
          unfold Rect.vertexWeight
          have hx := Rect.coordWeight_half_le v.1
          have hy := Rect.coordWeight_half_le v.2
          nlinarith
        nlinarith [sq_nonneg (u.1 v)]
      _ = Rect.vertexWeight U v * u.1 v ^ 2 := by ring
      _ ≤ ∑ x, Rect.vertexWeight U x * u.1 x ^ 2 := by
        exact Finset.single_le_sum
          (f := fun x : Rect.Vertex U => Rect.vertexWeight U x * u.1 x ^ 2)
          (fun x _hx => mul_nonneg (Rect.vertexWeight_pos U x).le (sq_nonneg _))
          (Finset.mem_univ v)
      _ = _ := by apply Finset.sum_congr rfl; intro x _; ring
  have hp := dirichlet_poincare_horizontal U u
  have harea := Rect.area_pos U
  have hnon : 0 ≤ ∑ x, Rect.vertexWeight U x * u.1 x * u.1 x := by
    apply Finset.sum_nonneg
    intro x _hx
    simpa only [pow_two, mul_assoc] using
      mul_nonneg (Rect.vertexWeight_pos U x).le (sq_nonneg (u.1 x))
  unfold Rect.vertexInner at hp
  have hmul : (1 / 4 : ℝ) * u.1 v ^ 2 ≤
      Rect.area U * ((Rect.area U)⁻¹ * ∑ x, Rect.vertexWeight U x * u.1 x * u.1 x) := by
    rw [mul_inv_cancel_left₀ harea.ne']
    exact hsingle
  have hmul' : (1 / 4 : ℝ) * u.1 v ^ 2 ≤
      Rect.area U * ((U.m : ℝ) ^ 2 * ‖Rect.gradient U u.1‖ ^ 2) := by
    apply hmul.trans
    exact mul_le_mul_of_nonneg_left hp harea.le
  nlinarith

private theorem exists_smallMassTiledPotentialValue_band
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (i : Axis) (s : ℝ) (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : Environment × GridOffset U) (x : Lattice),
      |boundedCovariantTiledPotentialValue G U ν hν
        (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))) a x| ≤ B := by
  let L : ℝ := 4 * Rect.area U * (U.m : ℝ) ^ 2 *
    (2 * (1 + 4 * ν⁻¹ ^ 2 * s ^ 2 + 1))
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hA := Rect.area_pos U
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨Real.sqrt L, Real.sqrt_nonneg _, ?_⟩
  intro a x
  let P := coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))
  let u := localPotential U ν hν (boundedCovariantCellFaceData G U a x) P
  have hp := smallMass_dirichlet_apply_sq_le_four_area_mass_sq_norm_sq U u (gridVertex U a.2 x)
  have hgrad : ‖Rect.gradient U u.1‖ ^ 2 ≤
      2 * (1 + 4 * ν⁻¹ ^ 2 * s ^ 2 + 1) := by
    have hdecomp := gradient_localPotential U ν hν
      (boundedCovariantCellFaceData G U a x) P
    have he : Rect.gradient U u.1 =
        localGradient U ν hν (boundedCovariantCellFaceData G U a x) P -
          datumConstant U (EuclideanSpace.single i (1 : ℝ)) := by
      rw [← Rect.dirichletGradient_apply]
      change Rect.dirichletGradient U u = WithLp.fst (localPrimalMinimizer U ν hν
        (boundedCovariantCellFaceData G U a x) P) - datumConstant U (EuclideanSpace.single i (1 : ℝ))
      rw [hdecomp]
      dsimp [P, coordinateDatum]
      abel
    have hn := boundedCovariantLocalGradient_coordinate_norm_sq_le_smallMassBase
      G U ν hν i s hs hsC a x
    have hd : ‖datumConstant U (EuclideanSpace.single i (1 : ℝ))‖ = 1 :=
      datumConstant_coordinate_norm U i
    have hnorm : ‖Rect.gradient U u.1‖ ≤
        ‖localGradient U ν hν (boundedCovariantCellFaceData G U a x) P‖ + 1 := by
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add (le_refl _) (le_of_eq hd))
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
    dsimp [P] at hn hsq
    calc
      ‖Rect.gradient U u.1‖ ^ 2 ≤
          (‖localGradient U ν hν (boundedCovariantCellFaceData G U a x)
            (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))‖ + 1) ^ 2 := hsq
      _ ≤ 2 * (‖localGradient U ν hν (boundedCovariantCellFaceData G U a x)
            (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))‖ ^ 2 + 1) := by
        nlinarith [sq_nonneg (‖localGradient U ν hν (boundedCovariantCellFaceData G U a x)
          (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))‖ - 1)]
      _ ≤ 2 * (1 + 4 * ν⁻¹ ^ 2 * s ^ 2 + 1) := by nlinarith
  have hv : u.1 (gridVertex U a.2 x) ^ 2 ≤ L := by
    dsimp [L]
    exact hp.trans (mul_le_mul_of_nonneg_left hgrad (by positivity))
  change |u.1 (gridVertex U a.2 x)| ≤ Real.sqrt L
  apply (Real.le_sqrt (abs_nonneg _) hL).mpr
  rw [sq_abs]
  exact hv

private def smallMassTiledPotentialBand
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (i : Axis) (s : ℝ) (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s) : ℝ :=
  Classical.choose (exists_smallMassTiledPotentialValue_band G U ν hν i s hs hsC)

private lemma smallMassTiledPotentialBand_nonneg
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (i : Axis) (s : ℝ) (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s) :
    0 ≤ smallMassTiledPotentialBand G U ν hν i s hs hsC :=
  (Classical.choose_spec (exists_smallMassTiledPotentialValue_band
    G U ν hν i s hs hsC)).1

private lemma abs_smallMassEnvironmentMarginalTrialValue_le_band
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (i : Axis) (s : ℝ)
    (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s) (ω : Environment) :
    |boundedCovariantEnvironmentMarginalTrialValue D G U ν hν
      (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))) ω| ≤
      smallMassTiledPotentialBand G U ν hν i s hs hsC := by
  unfold boundedCovariantEnvironmentMarginalTrialValue
  have h := norm_integral_le_of_norm_le_const
    (μ := offsetLaw U) (C := smallMassTiledPotentialBand G U ν hν i s hs hsC)
    (f := fun θ => boundedCovariantTiledPotentialValue G U ν hν
      (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))) (ω, θ) 0)
    (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs]
      exact (Classical.choose_spec (exists_smallMassTiledPotentialValue_band
        G U ν hν i s hs hsC)).2 (ω, θ) 0)
  simpa only [Real.norm_eq_abs, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul, mul_one] using h

private def smallMassTiledTrialBand
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (s : ℝ) (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s) : ℝ :=
  smallMassTiledPotentialBand G U ν hν 0 s hs hsC +
    smallMassTiledPotentialBand G U ν hν 1 s hs hsC

private lemma smallMassTiledTrialBand_nonneg
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (s : ℝ) (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s) :
    0 ≤ smallMassTiledTrialBand G U ν hν s hs hsC :=
  add_nonneg (smallMassTiledPotentialBand_nonneg G U ν hν 0 s hs hsC)
    (smallMassTiledPotentialBand_nonneg G U ν hν 1 s hs hsC)

private lemma norm_smallMassTiledTrialVector_le_band
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (s : ℝ)
    (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s) (ω : Environment) :
    ‖boundedCovariantTiledTrialVector D G U ν hν
      (coordinateDatum 0 (s • EuclideanSpace.single 0 (1 : ℝ)))
      (coordinateDatum 1 (s • EuclideanSpace.single 1 (1 : ℝ))) ω‖ ≤
      smallMassTiledTrialBand G U ν hν s hs hsC := by
  let BP := smallMassTiledPotentialBand G U ν hν 0 s hs hsC
  let BQ := smallMassTiledPotentialBand G U ν hν 1 s hs hsC
  have hP := abs_smallMassEnvironmentMarginalTrialValue_le_band
    D G U ν hν 0 s hs hsC ω
  have hQ := abs_smallMassEnvironmentMarginalTrialValue_le_band
    D G U ν hν 1 s hs hsC ω
  have hBP : 0 ≤ BP := smallMassTiledPotentialBand_nonneg G U ν hν 0 s hs hsC
  have hBQ : 0 ≤ BQ := smallMassTiledPotentialBand_nonneg G U ν hν 1 s hs hsC
  change ‖boundedCovariantTiledTrialVector D G U ν hν _ _ ω‖ ≤ BP + BQ
  rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg hBP hBQ), WithLp.prod_norm_sq_eq_of_L2]
  change ‖boundedCovariantEnvironmentMarginalTrialValue D G U ν hν _ ω‖ ^ 2 +
    ‖boundedCovariantEnvironmentMarginalTrialValue D G U ν hν _ ω‖ ^ 2 ≤ (BP + BQ) ^ 2
  have hPsq : ‖boundedCovariantEnvironmentMarginalTrialValue D G U ν hν
      (coordinateDatum 0 (s • EuclideanSpace.single 0 (1 : ℝ))) ω‖ ^ 2 ≤ BP ^ 2 := by
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hBP).2 hP
  have hQsq : ‖boundedCovariantEnvironmentMarginalTrialValue D G U ν hν
      (coordinateDatum 1 (s • EuclideanSpace.single 1 (1 : ℝ))) ω‖ ^ 2 ≤ BQ ^ 2 := by
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hBQ).2 hQ
  change ‖boundedCovariantEnvironmentMarginalTrialValue D G U ν hν _ ω‖ ^ 2 +
    ‖boundedCovariantEnvironmentMarginalTrialValue D G U ν hν _ ω‖ ^ 2 ≤ (BP + BQ) ^ 2
  calc
    _ ≤ BP ^ 2 + BQ ^ 2 := add_le_add hPsq hQsq
    _ ≤ (BP + BQ) ^ 2 := by nlinarith [mul_nonneg hBP hBQ]

/-- The actual full-process small-mass fourth-jump envelope.  Unlike the
Wave 98 result, its hypotheses remain satisfiable when `s < ν⁻¹`. -/
theorem fullPlaneAnnealedCorrectedFourthJumpMoment_boundedCovariant_smallMass_le
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) (s : ℝ)
    (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s) (start : Lattice) (t : ℝ) :
    fullPlaneAnnealedCorrectedFourthJumpMoment D
      (boundedCovariantTiledTrialVector D G U ν hν
        (coordinateDatum 0 (s • EuclideanSpace.single 0 (1 : ℝ)))
        (coordinateDatum 1 (s • EuclideanSpace.single 1 (1 : ℝ)))) start t ≤
      800 * TorusWalk.timeCut t * Rect.area U * ν⁻¹ ^ 4 * s ^ 4 := by
  have hclock := fullPlaneAnnealedCorrectedFourthJumpMoment_le_fullField D
    (measurable_boundedCovariantTiledTrialVector D G U ν hν _ _)
    (smallMassTiledTrialBand_nonneg G U ν hν s hs hsC)
    (norm_smallMassTiledTrialVector_le_band D G U ν hν s hs hsC) start t
  have hmoment := (fullFieldFourthMoment_boundedCovariant_le_smallMass
    D G U ν hν s hs hsC).trans (mul_le_mul_of_nonneg_left
      (smallMassFourthFactor_le_twentyFive ν s hν hν1 hs)
      (mul_nonneg (by norm_num) (Rect.area_pos U).le))
  have hmul := mul_le_mul_of_nonneg_left hmoment
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (TorusWalk.timeCut_nonneg t))
  exact hclock.trans (hmul.trans_eq (by ring))

/-- Fixed-radius small-mass control for the literal normalized dyadic
square-ice band.  No additional source or mass/amplitude comparison is left
as a hypothesis. -/
theorem fullPlaneAnnealedCorrectedFourthJumpMoment_dyadicActualBand_smallMass_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n N : ℕ) (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (start : Lattice) (t : ℝ) :
    fullPlaneAnnealedCorrectedFourthJumpMoment D
      (boundedCovariantTiledTrialVector D (dyadicNormalizedFaceField D hfinite n)
        (squareRect N hN) ν hν
        (coordinateDatum 0 (dyadicCellAmplitude D hfinite n •
          EuclideanSpace.single 0 (1 : ℝ)))
        (coordinateDatum 1 (dyadicCellAmplitude D hfinite n •
          EuclideanSpace.single 1 (1 : ℝ)))) start t ≤
      800 * TorusWalk.timeCut t * (N : ℝ) ^ 2 * ν⁻¹ ^ 4 *
        dyadicCellAmplitude D hfinite n ^ 4 := by
  have h := fullPlaneAnnealedCorrectedFourthJumpMoment_boundedCovariant_smallMass_le
    D (dyadicNormalizedFaceField D hfinite n) (squareRect N hN) ν hν hν1
    (dyadicCellAmplitude D hfinite n) (one_le_dyadicCellAmplitude D hfinite n)
    (two_mul_bound_le_dyadicCellAmplitude D hfinite n) start t
  rwa [area_squareRect N hN] at h

/-- Paper normalization of the small-mass full-process envelope.  The
normalization scale remains independent of the cell amplitude. -/
theorem normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_boundedCovariant_smallMass_le
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) (sCell : ℝ)
    (hsCell : 1 ≤ sCell) (hsC : 2 * G.bound ≤ sCell)
    (start : Lattice) {T s m : ℝ} (hT : 0 < T) (hs : 0 < s) (hm : 0 ≤ m) :
    fullPlaneAnnealedCorrectedFourthJumpMoment D
      (boundedCovariantTiledTrialVector D G U ν hν
        (coordinateDatum 0 (sCell • EuclideanSpace.single 0 (1 : ℝ)))
        (coordinateDatum 1 (sCell • EuclideanSpace.single 1 (1 : ℝ)))) start (T * m) /
        qpaperNormalization T s ^ 4 ≤
      800 * m * Rect.area U * ν⁻¹ ^ 4 * sCell ^ 4 / (T * s ^ 2) := by
  have hbase := normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_le_fullField D
    (measurable_boundedCovariantTiledTrialVector D G U ν hν _ _)
    (smallMassTiledTrialBand_nonneg G U ν hν sCell hsCell hsC)
    (norm_smallMassTiledTrialVector_le_band D G U ν hν sCell hsCell hsC)
    start hT hs hm
  have hmoment := (fullFieldFourthMoment_boundedCovariant_le_smallMass
    D G U ν hν sCell hsCell hsC).trans (mul_le_mul_of_nonneg_left
      (smallMassFourthFactor_le_twentyFive ν sCell hν hν1 hsCell)
      (mul_nonneg (by norm_num) (Rect.area_pos U).le))
  have hmoment' : fullFieldFourthMoment D (boundedCovariantTiledTrialVector D G U ν hν
      (coordinateDatum 0 (sCell • EuclideanSpace.single 0 (1 : ℝ)))
      (coordinateDatum 1 (sCell • EuclideanSpace.single 1 (1 : ℝ)))) ≤
        400 * Rect.area U * ν⁻¹ ^ 4 * sCell ^ 4 := hmoment.trans_eq (by ring)
  calc
    _ ≤ 2 * m * fullFieldFourthMoment D (boundedCovariantTiledTrialVector D G U ν hν
        (coordinateDatum 0 (sCell • EuclideanSpace.single 0 (1 : ℝ)))
        (coordinateDatum 1 (sCell • EuclideanSpace.single 1 (1 : ℝ)))) /
          (T * s ^ 2) := hbase
    _ ≤ 2 * m * (400 * Rect.area U * ν⁻¹ ^ 4 * sCell ^ 4) / (T * s ^ 2) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmoment' (by positivity)) (by positivity)
    _ = _ := by ring

/-- Changing-process dyadic summability with explicit small-mass factors.
The old inverse-mass/amplitude compatibility premise is absent.  The remaining
scale tail has the exact `N²*ν⁻⁴*sCell²/2ⁿ` dependence. -/
theorem summable_normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_dyadic_smallMass
    (D : StationaryModel) (G : ℕ → BoundedCovariantFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (ν : ℕ → ℝ)
    (hν : ∀ n, 0 < ν n) (hν1 : ∀ n, ν n ≤ 1) (sCell s : ℕ → ℝ)
    (hsCell : ∀ n, 1 ≤ sCell n) (hsC : ∀ n, 2 * (G n).bound ≤ sCell n)
    (start : Lattice) {Cscale m : ℝ} (hm : 0 ≤ m)
    (hs : ∀ n, 0 < s n) (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (htail : Summable (fun n =>
      (N n : ℝ) ^ 2 * (ν n)⁻¹ ^ 4 * sCell n ^ 2 / (2 : ℝ) ^ n)) :
    Summable (fun n =>
      fullPlaneAnnealedCorrectedFourthJumpMoment D
        (boundedCovariantTiledTrialVector D (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
          (coordinateDatum 0 (sCell n • EuclideanSpace.single 0 (1 : ℝ)))
          (coordinateDatum 1 (sCell n • EuclideanSpace.single 1 (1 : ℝ))))
        start ((2 : ℝ) ^ n * m) / qpaperNormalization ((2 : ℝ) ^ n) (s n) ^ 4) := by
  let U : ℕ → Environment → WithLp 2 (ℝ × ℝ) := fun n =>
    boundedCovariantTiledTrialVector D (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
      (coordinateDatum 0 (sCell n • EuclideanSpace.single 0 (1 : ℝ)))
      (coordinateDatum 1 (sCell n • EuclideanSpace.single 1 (1 : ℝ)))
  let B : ℕ → ℝ := fun n => smallMassTiledTrialBand
    (G n) (squareRect (N n) (hN n)) (ν n) (hν n) (sCell n) (hsCell n) (hsC n)
  have hu : ∀ n, Measurable (U n) := fun n =>
    measurable_boundedCovariantTiledTrialVector D (G n) _ _ _ _ _
  have hB : ∀ n, 0 ≤ B n := fun n => smallMassTiledTrialBand_nonneg
    (G n) _ _ _ _ _ _
  have hbound : ∀ n ω, ‖U n ω‖ ≤ B n := fun n ω =>
    norm_smallMassTiledTrialVector_le_band D (G n) _ _ _ _ _ _ ω
  have hsharp : ∀ n, fullFieldFourthMoment D (U n) ≤
      400 * (N n : ℝ) ^ 2 * (ν n)⁻¹ ^ 4 * sCell n ^ 4 := by
    intro n
    have h := (fullFieldFourthMoment_boundedCovariant_le_smallMass
      D (G n) (squareRect (N n) (hN n)) (ν n) (hν n) (sCell n) (hsCell n) (hsC n)).trans
        (mul_le_mul_of_nonneg_left
          (smallMassFourthFactor_le_twentyFive (ν n) (sCell n) (hν n) (hν1 n) (hsCell n))
          (mul_nonneg (by norm_num) (Rect.area_pos _).le))
    rw [area_squareRect (N n) (hN n)] at h
    change fullFieldFourthMoment D (U n) ≤ _
    exact h.trans_eq (by ring)
  have hscale : Summable (fun n =>
      fullFieldFourthMoment D (U n) / ((2 : ℝ) ^ n * s n ^ 2)) := by
    have hmajor : Summable (fun n => (400 * Cscale) *
        ((N n : ℝ) ^ 2 * (ν n)⁻¹ ^ 4 * sCell n ^ 2 / (2 : ℝ) ^ n)) :=
      htail.mul_left (400 * Cscale)
    apply hmajor.of_nonneg_of_le
    · intro n
      exact div_nonneg (fullFieldFourthMoment_nonneg D (U n)) (by positivity)
    · intro n
      have hden : 0 < (2 : ℝ) ^ n * s n ^ 2 :=
        mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) (pow_pos (hs n) 2)
      have hs2 : 0 < s n ^ 2 := pow_pos (hs n) 2
      have hdiv : sCell n ^ 2 / s n ^ 2 ≤ Cscale := (div_le_iff₀ hs2).2 (hcompare n)
      calc
        fullFieldFourthMoment D (U n) / ((2 : ℝ) ^ n * s n ^ 2) ≤
            (400 * (N n : ℝ) ^ 2 * (ν n)⁻¹ ^ 4 * sCell n ^ 4) /
              ((2 : ℝ) ^ n * s n ^ 2) := div_le_div_of_nonneg_right (hsharp n) hden.le
        _ = 400 * ((N n : ℝ) ^ 2 * (ν n)⁻¹ ^ 4 * sCell n ^ 2 / (2 : ℝ) ^ n) *
            (sCell n ^ 2 / s n ^ 2) := by
          field_simp [ne_of_gt (hs n)]
        _ ≤ 400 * ((N n : ℝ) ^ 2 * (ν n)⁻¹ ^ 4 * sCell n ^ 2 / (2 : ℝ) ^ n) *
            Cscale := by
          apply mul_le_mul_of_nonneg_left hdiv
          positivity
        _ = (400 * Cscale) *
            ((N n : ℝ) ^ 2 * (ν n)⁻¹ ^ 4 * sCell n ^ 2 / (2 : ℝ) ^ n) := by ring
  exact summable_normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_dyadic_fullField
    D U B hu hB hbound start s hm hs hscale

/-- The small-mass dyadic theorem on the literal normalized square-ice band
family.  Component finiteness is retained; source compatibility is proved from
`dyadicCellAmplitude`, not supplied again. -/
theorem summable_normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_dyadicActualBand_smallMass
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (ν : ℕ → ℝ)
    (hν : ∀ n, 0 < ν n) (hν1 : ∀ n, ν n ≤ 1) (s : ℕ → ℝ)
    (start : Lattice) {Cscale m : ℝ} (hm : 0 ≤ m)
    (hs : ∀ n, 0 < s n)
    (hcompare : ∀ n, dyadicCellAmplitude D hfinite n ^ 2 ≤ Cscale * s n ^ 2)
    (htail : Summable (fun n => (N n : ℝ) ^ 2 * (ν n)⁻¹ ^ 4 *
      dyadicCellAmplitude D hfinite n ^ 2 / (2 : ℝ) ^ n)) :
    Summable (fun n =>
      fullPlaneAnnealedCorrectedFourthJumpMoment D
        (boundedCovariantTiledTrialVector D (dyadicNormalizedFaceField D hfinite n)
          (squareRect (N n) (hN n)) (ν n) (hν n)
          (coordinateDatum 0 (dyadicCellAmplitude D hfinite n •
            EuclideanSpace.single 0 (1 : ℝ)))
          (coordinateDatum 1 (dyadicCellAmplitude D hfinite n •
            EuclideanSpace.single 1 (1 : ℝ))))
        start ((2 : ℝ) ^ n * m) / qpaperNormalization ((2 : ℝ) ^ n) (s n) ^ 4) := by
  exact summable_normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_dyadic_smallMass
    D (dyadicNormalizedFaceField D hfinite) N hN ν hν hν1
    (dyadicCellAmplitude D hfinite) s
    (one_le_dyadicCellAmplitude D hfinite)
    (two_mul_bound_le_dyadicCellAmplitude D hfinite)
    start hm hs hcompare htail

end
end SquareIce.FullPlaneWalk
