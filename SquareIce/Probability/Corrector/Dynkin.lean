/-
Actual tiled-cell corrector: skeleton Dynkin decomposition and fourth jumps.

The observable here is the literal offset average, at the origin, of the tiled
zero-boundary cell potential from `ActualTiledResidualHdecomp`.  No radial cut
is applied.  We prove its one-cell-history conditional Dynkin formula for the
actual outgoing square-ice skeleton and the summed corrected-position
identity.  The skeleton drift is `(Φ + 𝒢u)/2`; the independent rate-two clock,
not included in the skeleton identity, restores the continuous-time drift.

The same constructed observable, without truncation, is bundled as a bounded
`BoundedObservable`.  Its two real components give an exact fourth-jump bound.
This is not the cell equation `qequ`, the continuous-time martingale theorem,
or the scale-normalized final estimate `qjump`.
-/
import SquareIce.InfiniteVolume.ActualTiledResidualHdecomp
import SquareIce.Probability.Walk.PoissonResolvent
import SquareIce.Probability.Corrector.BoundedCorrectorFourthJump

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial

/-- A complex coordinate of an integer lattice point. -/
def latticeCoordinate (i : Axis) (x : Lattice) : ℂ :=
  if i = 0 then (x.1 : ℂ) else (x.2 : ℂ)

@[simp] lemma latticeCoordinate_zero (i : Axis) : latticeCoordinate i 0 = 0 := by
  fin_cases i <;> simp [latticeCoordinate]

@[simp] lemma latticeCoordinate_add (i : Axis) (x y : Lattice) :
    latticeCoordinate i (x + y) = latticeCoordinate i x + latticeCoordinate i y := by
  fin_cases i <;> simp [latticeCoordinate]

/-- The one-skeleton-step coordinate mean at rate two divided by two. -/
lemma latticeCoordinate_mean (i : Axis) (ω : Environment) :
    ∑ c : Choice, ((currentRate ω 0 c / 2 : ℝ) : ℂ) *
      latticeCoordinate i (spatialJump c) = drift i ω / 2 := by
  rw [Fintype.sum_prod_type]
  fin_cases i <;>
    simp [latticeCoordinate, spatialJump, currentRate, currentForwardRate,
      currentBackwardRate, drift, Fin.sum_univ_two] <;>
    ring

/-- Finite outgoing-choice formula for the actual next-choice kernel. -/
lemma integral_nextChoiceKernel_complex (ω : Environment) (start : Lattice)
    {a : ℕ} (h : (i : Iic a) → Choice) (f : Choice → ℂ) :
    ∫ c, f c ∂nextChoiceKernel ω start a h =
      ∑ c : Choice, ((currentRate ω (prefixState start h) c / 2 : ℝ) : ℂ) * f c := by
  change ∫ c, f c ∂(choicePMF ω (prefixState start h)).toMeasure = _
  rw [PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro c _hc
  simp only [choicePMF_apply]
  rw [ENNReal.toReal_ofReal
    (div_nonneg (currentRate_nonneg ω (prefixState start h) c) (by norm_num)),
    RCLike.real_smul_eq_coe_mul]
  rfl

/-- Conditional coordinate mean after any revealed finite skeleton history. -/
lemma integral_nextChoiceKernel_latticeCoordinate (i : Axis)
    (ω : Environment) (start : Lattice) {a : ℕ} (h : (j : Iic a) → Choice) :
    ∫ c, latticeCoordinate i (spatialJump c) ∂nextChoiceKernel ω start a h =
      drift i (translate (prefixState start h) ω) / 2 := by
  rw [integral_nextChoiceKernel_complex]
  calc
    _ = ∑ c : Choice,
        ((currentRate (translate (prefixState start h) ω) 0 c / 2 : ℝ) : ℂ) *
          latticeCoordinate i (spatialJump c) := by
      apply Finset.sum_congr rfl
      intro c _hc
      rw [← currentRate_translate]
    _ = _ := latticeCoordinate_mean i (translate (prefixState start h) ω)

/-- The actual corrector increment after one further choice following a
prescribed history.  The starting point of the history is the position at time
`a+1`, and the generated choice is the one from time `a+1` to `a+2`. -/
def nextCorrectedIncrement (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ} (h : (j : Iic a) → Choice)
    (c : Choice) : ℂ :=
  latticeCoordinate i (spatialJump c) + nextObservableSummand F ω start h c -
    F.toFun (translate (prefixState start h) ω) -
    (drift i (translate (prefixState start h) ω) +
      complexEnvironmentGenerator F.toFun (translate (prefixState start h) ω)) / 2

/-- Conditional Dynkin identity for any bounded scalar corrector. -/
theorem integral_nextCorrectedIncrement (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ} (h : (j : Iic a) → Choice) :
    ∫ c, nextCorrectedIncrement i F ω start h c ∂nextChoiceKernel ω start a h = 0 := by
  let η : Environment := translate (prefixState start h) ω
  let w : Choice → ℂ := fun c => ((currentRate ω (prefixState start h) c / 2 : ℝ) : ℂ)
  have hX : ∑ c : Choice, w c * latticeCoordinate i (spatialJump c) = drift i η / 2 := by
    rw [← integral_nextChoiceKernel_complex]
    exact integral_nextChoiceKernel_latticeCoordinate i ω start h
  have hF : ∑ c : Choice, w c * nextObservableSummand F ω start h c =
      F.toFun η + complexEnvironmentGenerator F.toFun η / 2 := by
    rw [← integral_nextChoiceKernel_complex]
    exact (nextObservableSummand_integral F ω start h).trans
      (uniformizedObservable_toFun_eq F η)
  have hW : ∑ c : Choice, w c = 1 := by
    change (∑ c : Choice, ((currentRate ω (prefixState start h) c / 2 : ℝ) : ℂ)) = 1
    exact_mod_cast currentRate_half_sum ω (prefixState start h)
  rw [integral_nextChoiceKernel_complex]
  change (∑ c : Choice, w c *
    (latticeCoordinate i (spatialJump c) + nextObservableSummand F ω start h c -
      F.toFun η - (drift i η + complexEnvironmentGenerator F.toFun η) / 2)) = 0
  calc
    _ = (∑ c : Choice, w c * latticeCoordinate i (spatialJump c)) +
        (∑ c : Choice, w c * nextObservableSummand F ω start h c) -
        F.toFun η - (drift i η + complexEnvironmentGenerator F.toFun η) / 2 := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, ← Finset.sum_mul, hW, one_mul, one_mul]
    _ = 0 := by rw [hX, hF]; ring

/-- The literal offset-marginal tiled-cell corrector as a bounded observable. -/
def tiledTrialObservable (D : StationaryModel) (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P : FiniteCell.Datum2) :
    BoundedObservable where
  toFun := environmentMarginalTrialValue D G U ν hν P
  measurable := measurable_environmentMarginalTrialValue D G U ν hν P
  bound := tiledPotentialJointBound G U ν hν P
  norm_le := norm_environmentMarginalTrialValue_le D G U ν hν P

/-- Conditional Dynkin formula for the actual constructed cell corrector,
with no banding and no replacement by an arbitrary cylinder observable. -/
theorem integral_tiledTrial_nextCorrectedIncrement
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P : FiniteCell.Datum2) (i : Axis)
    (ω : Environment) (start : Lattice) {a : ℕ} (h : (j : Iic a) → Choice) :
    ∫ c, nextCorrectedIncrement i (tiledTrialObservable D G U ν hν P)
      ω start h c ∂nextChoiceKernel ω start a h = 0 := by
  exact integral_nextCorrectedIncrement i (tiledTrialObservable D G U ν hν P) ω start h

/-- The drift accumulated by one scalar corrected skeleton process. -/
def correctedSkeletonDrift (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n,
    (drift i (environmentSeen ω start C k) +
      complexEnvironmentGenerator F.toFun (environmentSeen ω start C k)) / 2

/-- The skeleton analogue of `Xᵢ+u(η)-u(η₀)-∫(Φᵢ+𝒢uᵢ)`. -/
def correctedSkeletonMartingale (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (n : ℕ) : ℂ :=
  latticeCoordinate i (displacement start C n) +
    F.toFun (environmentSeen ω start C n) - F.toFun (environmentSeen ω start C 0) -
    correctedSkeletonDrift i F ω start C n

/-- One centered innovation of the corrected skeleton process. -/
def correctedSkeletonInnovation (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (k : ℕ) : ℂ :=
  latticeCoordinate i (spatialJump (C k)) +
    F.toFun (environmentSeen ω start C (k + 1)) -
    F.toFun (environmentSeen ω start C k) -
    (drift i (environmentSeen ω start C k) +
      complexEnvironmentGenerator F.toFun (environmentSeen ω start C k)) / 2

@[simp] lemma correctedSkeletonMartingale_zero (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) :
    correctedSkeletonMartingale i F ω start C 0 = 0 := by
  simp [correctedSkeletonMartingale, correctedSkeletonDrift, displacement_zero]

/-- Exact summed Dynkin decomposition along every realized skeleton path. -/
theorem correctedSkeletonMartingale_eq_sum_innovations
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (C : ℕ → Choice) (n : ℕ) :
    correctedSkeletonMartingale i F ω start C n =
      ∑ k ∈ Finset.range n, correctedSkeletonInnovation i F ω start C k := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp only [correctedSkeletonMartingale, correctedSkeletonDrift,
        correctedSkeletonInnovation, displacement_succ, latticeCoordinate_add,
        Finset.sum_range_succ]
      abel

/-- The prescribed-history increment is precisely the next realized
innovation; hence the conditional result above centers the summed process. -/
lemma nextCorrectedIncrement_eq_correctedSkeletonInnovation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {a : ℕ} (C : ℕ → Choice) :
    nextCorrectedIncrement i F ω start (frestrictLe a C) (C (a + 1)) =
      correctedSkeletonInnovation i F ω start C (a + 1) := by
  have hstate := walkState_eq_prefixState start C a
  simp only [nextCorrectedIncrement, correctedSkeletonInnovation,
    nextObservableSummand, environmentSeen]
  rw [walkState_succ, ← hstate]

/-- Real-valued two-component cell corrector made from two actual tiled trials. -/
def tiledTrialVector (D : StationaryModel) (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2)
    (ω : Environment) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 ((environmentMarginalTrialValue D G U ν hν P ω).re,
    (environmentMarginalTrialValue D G U ν hν Q ω).re)

lemma measurable_tiledTrialVector (D : StationaryModel) (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2) :
    Measurable (tiledTrialVector D G U ν hν P Q) := by
  unfold tiledTrialVector
  exact (WithLp.measurable_toLp 2 (ℝ × ℝ)).comp
    ((measurable_environmentMarginalTrialValue D G U ν hν P).re.prodMk
      (measurable_environmentMarginalTrialValue D G U ν hν Q).re)

lemma norm_tiledTrialVector_le (D : StationaryModel) (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2)
    (ω : Environment) :
    ‖tiledTrialVector D G U ν hν P Q ω‖ ≤
      tiledPotentialJointBound G U ν hν P + tiledPotentialJointBound G U ν hν Q := by
  let BP := tiledPotentialJointBound G U ν hν P
  let BQ := tiledPotentialJointBound G U ν hν Q
  have hPc := norm_environmentMarginalTrialValue_le D G U ν hν P ω
  have hQc := norm_environmentMarginalTrialValue_le D G U ν hν Q ω
  have hPr : ‖(environmentMarginalTrialValue D G U ν hν P ω).re‖ ≤ BP := by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hPc
  have hQr : ‖(environmentMarginalTrialValue D G U ν hν Q ω).re‖ ≤ BQ := by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hQc
  have hBP : 0 ≤ BP := (norm_nonneg _).trans hPr
  have hBQ : 0 ≤ BQ := (norm_nonneg _).trans hQr
  rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg hBP hBQ),
    WithLp.prod_norm_sq_eq_of_L2]
  change ‖(environmentMarginalTrialValue D G U ν hν P ω).re‖ ^ 2 +
    ‖(environmentMarginalTrialValue D G U ν hν Q ω).re‖ ^ 2 ≤ (BP + BQ) ^ 2
  have hPrsq : ‖(environmentMarginalTrialValue D G U ν hν P ω).re‖ ^ 2 ≤ BP ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hBP).2 hPr
  have hQrsq : ‖(environmentMarginalTrialValue D G U ν hν Q ω).re‖ ^ 2 ≤ BQ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hBQ).2 hQr
  nlinarith [mul_nonneg hBP hBQ]

/-- Exact quenched fourth-jump control for the actual unbanded cell corrector.
The constant is `32 = 16 * 2`, including the Poisson rate two. -/
theorem fullPlaneQuenchedTiledTrialFourthJumpMoment_le
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2)
    (ω : Environment) (start : Lattice) (t : ℝ) :
    fullPlaneQuenchedCorrectorFourthJumpMoment
      (tiledTrialVector D G U ν hν P Q) ω start t ≤
      32 * (tiledPotentialJointBound G U ν hν P +
        tiledPotentialJointBound G U ν hν Q) ^ 4 * TorusWalk.timeCut t := by
  let BP := tiledPotentialJointBound G U ν hν P
  let BQ := tiledPotentialJointBound G U ν hν Q
  have hP := norm_environmentMarginalTrialValue_le D G U ν hν P ω
  have hQ := norm_environmentMarginalTrialValue_le D G U ν hν Q ω
  have hBP : 0 ≤ BP := (norm_nonneg _).trans hP
  have hBQ : 0 ≤ BQ := (norm_nonneg _).trans hQ
  exact fullPlaneQuenchedCorrectorFourthJumpMoment_le_of_bounded
    (measurable_tiledTrialVector D G U ν hν P Q)
    (add_nonneg hBP hBQ) (norm_tiledTrialVector_le D G U ν hν P Q) ω start t

/-- Fixed-horizon fourth-jump control for the actual corrected displacement
`X + u`.  Drift integrals do not jump, so this is the jump object in `qmart`.
The explicit `16` and `256 = 8 * 32` constants retain both the position jumps
and the rate-two Poisson clock.  No scale-normalized decay is asserted. -/
theorem fullPlaneQuenchedTiledTrialCorrectedFourthJumpMoment_le
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2)
    (ω : Environment) (start : Lattice) (t : ℝ) :
    fullPlaneQuenchedCorrectedFourthJumpMoment
      (tiledTrialVector D G U ν hν P Q) ω start t ≤
      16 * TorusWalk.timeCut t +
        256 * (tiledPotentialJointBound G U ν hν P +
          tiledPotentialJointBound G U ν hν Q) ^ 4 * TorusWalk.timeCut t := by
  let BP := tiledPotentialJointBound G U ν hν P
  let BQ := tiledPotentialJointBound G U ν hν Q
  have hP := norm_environmentMarginalTrialValue_le D G U ν hν P ω
  have hQ := norm_environmentMarginalTrialValue_le D G U ν hν Q ω
  have hBP : 0 ≤ BP := (norm_nonneg _).trans hP
  have hBQ : 0 ≤ BQ := (norm_nonneg _).trans hQ
  have hInt := integrable_correctorFourthJumpEnergy_of_bounded
    (measurable_tiledTrialVector D G U ν hν P Q) (add_nonneg hBP hBQ)
    (norm_tiledTrialVector_le D G U ν hν P Q) ω start t
  have hCorrected := fullPlaneQuenchedCorrectedFourthJumpMoment_le
    (measurable_tiledTrialVector D G U ν hν P Q) ω start t hInt
  have hCorrector := fullPlaneQuenchedTiledTrialFourthJumpMoment_le
    D G U ν hν P Q ω start t
  exact hCorrected.trans (by nlinarith)

end
end SquareIce.FullPlaneWalk
