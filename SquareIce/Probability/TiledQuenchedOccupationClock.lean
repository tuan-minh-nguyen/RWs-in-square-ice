/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorQbrsumResidualProbability

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Clock occupation on the actual tiled changing-cell trajectory

The changing local cell used in `TiledQuenchedGoodOccupation` is evaluated on
an ordinary sequence subordinated by the actual realized jump clock.  We use
the existing exact clock occupation formula to prove finite-horizon
integrability on every fibre and to expose the raw scale budgets.  No finite
moment, high-probability concentration statement, `qgood` complement tail, or
normalized bracket limit is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval InnerProductSpace

namespace SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumResidualProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- An arbitrary real observable of the actual augmented skeleton is locally
integrable after subordination by the realized clock.  The finite sum used in
the proof is over the visited skeleton indices, not over a new spatial law. -/
theorem integrableOn_realizedTiledSkeletonOccupation
    (U : Rect) (ω : Environment) (θ : GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) (z : QuenchedSpace) {a b : ℝ} :
    IntegrableOn (fun u => Φ (tiledSkeletonState U (ω, θ) start z.2
      ((realizedJumpClock z.1).count u))) (Set.Ioc a b) := by
  let A : ℕ → ℝ := fun k => Φ (tiledSkeletonState U (ω, θ) start z.2 k)
  exact (realizedJumpClock z.1).integrableOn_Ioc_subordinate A

/-- Exact holding-time occupation of an arbitrary real observable on the
actual changing augmented skeleton.  The last term is the unfinished holding
interval; the clock convention includes an arrival at its arrival time. -/
theorem integral_realizedTiledSkeletonOccupation_eq_holdingSum
    (U : Rect) (ω : Environment) (θ : GridOffset U) (start : Lattice)
    (Φ : Environment × GridOffset U → ℝ) (z : QuenchedSpace) {T : ℝ}
    (hT : 0 ≤ T) :
    (∫ u, Φ (tiledSkeletonState U (ω, θ) start z.2
      ((realizedJumpClock z.1).count u)) ∂(volume.restrict (Set.Ioc 0 T))) =
      (∑ k ∈ Finset.range ((realizedJumpClock z.1).count T),
        (realizedJumpClock z.1).holdingTime k •
          Φ (tiledSkeletonState U (ω, θ) start z.2 k)) +
      (T - (realizedJumpClock z.1).holdingStart ((realizedJumpClock z.1).count T)) •
        Φ (tiledSkeletonState U (ω, θ) start z.2
          ((realizedJumpClock z.1).count T)) := by
  rw [← intervalIntegral.integral_of_le hT]
  let A : ℕ → ℝ := fun k => Φ (tiledSkeletonState U (ω, θ) start z.2 k)
  exact (realizedJumpClock z.1).integral_subordinate A T

/-- Both `qgood` source densities are integrable on every clock/choice fibre.
No positivity of `s` is needed for this integrability statement. -/
theorem integrable_tiledQuenchedCellBracketG
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (S : Datum2)
    (ω : Environment) (θ : GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (s T : ℝ) :
    Integrable (fun u => cellBracketG s
      (tiledQuenchedLocalGradient G U ν hν S ω θ start z u)
      (tiledQuenchedLocalResidual G U ν hν S ω θ start z u))
      (volume.restrict (Set.Ioc 0 T)) := by
  let Φ : Environment × GridOffset U → ℝ := fun a => cellBracketG s
    (localGradient U ν hν (fieldCellFaceData G U a 0) S)
    (localResidual U ν hν (fieldCellFaceData G U a 0) S)
  simpa only [IntegrableOn, tiledQuenchedLocalGradient, tiledQuenchedLocalResidual,
    tiledClockSkeletonState, Φ] using
      (integrableOn_realizedTiledSkeletonOccupation U ω θ start Φ z (a := 0) (b := T))

/-- The source energy density is likewise integrable on every actual fibre. -/
theorem integrable_tiledQuenchedCellBracketD
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (S : Datum2)
    (ω : Environment) (θ : GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (T : ℝ) :
    Integrable (fun u => cellBracketD
      (tiledQuenchedLocalGradient G U ν hν S ω θ start z u)
      (tiledQuenchedLocalResidual G U ν hν S ω θ start z u))
      (volume.restrict (Set.Ioc 0 T)) := by
  let Φ : Environment × GridOffset U → ℝ := fun a => cellBracketD
    (localGradient U ν hν (fieldCellFaceData G U a 0) S)
    (localResidual U ν hν (fieldCellFaceData G U a 0) S)
  simpa only [IntegrableOn, tiledQuenchedLocalGradient, tiledQuenchedLocalResidual,
    tiledClockSkeletonState, Φ] using
      (integrableOn_realizedTiledSkeletonOccupation U ω θ start Φ z (a := 0) (b := T))

/-- The unnormalized residual-difference energy also has finite occupation on
every finite horizon.  This is the quantity whose scale bound is equivalent
to the `g` part of `qgood` when `s > 0`. -/
theorem integrable_tiledQuenchedDifferenceEnergy
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (S : Datum2)
    (ω : Environment) (θ : GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (T : ℝ) :
    Integrable (fun u =>
      ‖tiledQuenchedLocalGradient G U ν hν S ω θ start z u -
        tiledQuenchedLocalResidual G U ν hν S ω θ start z u‖ ^ 2)
      (volume.restrict (Set.Ioc 0 T)) := by
  let Φ : Environment × GridOffset U → ℝ := fun a =>
    ‖localGradient U ν hν (fieldCellFaceData G U a 0) S -
      localResidual U ν hν (fieldCellFaceData G U a 0) S‖ ^ 2
  simpa only [IntegrableOn, tiledQuenchedLocalGradient, tiledQuenchedLocalResidual,
    tiledClockSkeletonState, Φ] using
      (integrableOn_realizedTiledSkeletonOccupation U ω θ start Φ z (a := 0) (b := T))

/-- `qgood` on the literal path is exactly the two raw pathwise scale budgets.
In particular, the first is a bound on the unnormalized difference energy
`∫ ‖F-R‖²`, with the real-power identity `s*s^(-δ)=s^(1-δ)` included.  The
integrability conjuncts are proved above and are not additional hypotheses. -/
theorem tiledQuenchedGoodOccupation_iff_rawBudgets
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (S : Datum2)
    (ω : Environment) (θ : GridOffset U) (start : Lattice)
    (z : QuenchedSpace) {T s C δ : ℝ} (hs : 0 < s) :
    TiledQuenchedGoodOccupation G U ν hν S ω θ start T s C δ z ↔
      ((∫ u, ‖tiledQuenchedLocalGradient G U ν hν S ω θ start z u -
          tiledQuenchedLocalResidual G U ν hν S ω θ start z u‖ ^ 2
          ∂(volume.restrict (Set.Ioc 0 T))) ≤ C * T * s ^ (1 - δ) ∧
       (∫ u, cellBracketD
          (tiledQuenchedLocalGradient G U ν hν S ω θ start z u)
          (tiledQuenchedLocalResidual G U ν hν S ω θ start z u)
          ∂(volume.restrict (Set.Ioc 0 T))) ≤ C * T * s) := by
  let Δ : ℝ := ∫ u, ‖tiledQuenchedLocalGradient G U ν hν S ω θ start z u -
    tiledQuenchedLocalResidual G U ν hν S ω θ start z u‖ ^ 2
    ∂(volume.restrict (Set.Ioc 0 T))
  let DI : ℝ := ∫ u, cellBracketD
    (tiledQuenchedLocalGradient G U ν hν S ω θ start z u)
    (tiledQuenchedLocalResidual G U ν hν S ω θ start z u)
    ∂(volume.restrict (Set.Ioc 0 T))
  have hgint := integrable_tiledQuenchedCellBracketG G U ν hν S ω θ start z s T
  have hdint := integrable_tiledQuenchedCellBracketD G U ν hν S ω θ start z T
  have hgformula :
      (∫ u, cellBracketG s
        (tiledQuenchedLocalGradient G U ν hν S ω θ start z u)
        (tiledQuenchedLocalResidual G U ν hν S ω θ start z u)
        ∂(volume.restrict (Set.Ioc 0 T))) = s⁻¹ * Δ := by
    unfold cellBracketG
    exact integral_const_mul _ _
  have hrpow : s ^ (1 - δ) = s * s ^ (-δ) := by
    calc
      s ^ (1 - δ) = s ^ (1 + (-δ)) := by rw [sub_eq_add_neg]
      _ = s ^ (1 : ℝ) * s ^ (-δ) := Real.rpow_add hs _ _
      _ = s * s ^ (-δ) := by rw [Real.rpow_one]
  change ((_ ∧ _ ∧ _ ∧ DI ≤ C * T * s) ↔ (Δ ≤ C * T * s ^ (1 - δ) ∧ DI ≤ C * T * s))
  constructor
  · rintro ⟨_, _, hgb, hdb⟩
    refine ⟨?_, hdb⟩
    rw [hgformula] at hgb
    calc
      Δ = s * (s⁻¹ * Δ) := by field_simp [hs.ne']
      _ ≤ s * (C * T * s ^ (-δ)) := mul_le_mul_of_nonneg_left hgb hs.le
      _ = C * T * s ^ (1 - δ) := by rw [hrpow]; ring
  · rintro ⟨hΔ, hdb⟩
    refine ⟨hgint, hdint, ?_, hdb⟩
    rw [hgformula]
    calc
      s⁻¹ * Δ ≤ s⁻¹ * (C * T * s ^ (1 - δ)) :=
        mul_le_mul_of_nonneg_left hΔ (inv_nonneg.mpr hs.le)
      _ = C * T * s ^ (-δ) := by rw [hrpow]; field_simp [hs.ne']

/-- The changing-cell energy density has an exact datum/corrector/residual
splitting on every occupied tile.  The corrector term is the same
zero-boundary cell gradient appearing in the direct-primal `hG` statistic. -/
theorem cellBracketD_tiledQuenched_eq_datum_add_corrector_add_residual
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (S : Datum2)
    (ω : Environment) (θ : GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (u : ℝ) :
    cellBracketD
      (tiledQuenchedLocalGradient G U ν hν S ω θ start z u)
      (tiledQuenchedLocalResidual G U ν hν S ω θ start z u) =
      ‖WithLp.fst S‖ ^ 2 +
        ‖U.dirichletGradient (localPotential U ν hν
          (fieldCellFaceData G U (tiledClockSkeletonState U (ω, θ) start
            ((realizedJumpClock z.1).count u, z.2)) 0) S)‖ ^ 2 +
        ‖tiledQuenchedLocalResidual G U ν hν S ω θ start z u‖ ^ 2 := by
  let a := tiledClockSkeletonState U (ω, θ) start
    ((realizedJumpClock z.1).count u, z.2)
  change ‖WithLp.fst (localPrimalMinimizer U ν hν
      (fieldCellFaceData G U a 0) S)‖ ^ 2 +
    ‖localResidual U ν hν (fieldCellFaceData G U a 0) S‖ ^ 2 =
      ‖WithLp.fst S‖ ^ 2 +
        ‖U.dirichletGradient (localPotential U ν hν
          (fieldCellFaceData G U a 0) S)‖ ^ 2 +
        ‖localResidual U ν hν (fieldCellFaceData G U a 0) S‖ ^ 2
  rw [localPrimalMinimizer_norm_sq]

/-- The fixed primal datum is an unavoidable lower bound for the changing
cell's energy density. -/
theorem datumEnergy_le_tiledQuenchedCellBracketD
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (S : Datum2)
    (ω : Environment) (θ : GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (u : ℝ) :
    ‖WithLp.fst S‖ ^ 2 ≤ cellBracketD
      (tiledQuenchedLocalGradient G U ν hν S ω θ start z u)
      (tiledQuenchedLocalResidual G U ν hν S ω θ start z u) := by
  rw [cellBracketD_tiledQuenched_eq_datum_add_corrector_add_residual]
  have hcorr := sq_nonneg ‖U.dirichletGradient (localPotential U ν hν
    (fieldCellFaceData G U (tiledClockSkeletonState U (ω, θ) start
      ((realizedJumpClock z.1).count u, z.2)) 0) S)‖
  have hres := sq_nonneg ‖tiledQuenchedLocalResidual G U ν hν S ω θ start z u‖
  linarith

/-- Any good-occupation fibre must already accommodate the deterministic
datum energy over the whole positive horizon.  The two additional,
path-dependent energy terms are deliberately not estimated away. -/
theorem datumEnergy_mul_le_of_tiledQuenchedGoodOccupation
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (S : Datum2)
    (ω : Environment) (θ : GridOffset U) (start : Lattice)
    (z : QuenchedSpace) {T C s δ : ℝ} (hT : 0 ≤ T)
    (hg : TiledQuenchedGoodOccupation G U ν hν S ω θ start T s C δ z) :
    T * ‖WithLp.fst S‖ ^ 2 ≤ C * T * s := by
  have hD := integrable_tiledQuenchedCellBracketD G U ν hν S ω θ start z T
  have hconst : IntegrableOn (fun _ : ℝ => ‖WithLp.fst S‖ ^ 2) (Set.Ioc 0 T) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hmono : (∫ _u in Set.Ioc 0 T, ‖WithLp.fst S‖ ^ 2) ≤
      ∫ u, cellBracketD
        (tiledQuenchedLocalGradient G U ν hν S ω θ start z u)
        (tiledQuenchedLocalResidual G U ν hν S ω θ start z u)
        ∂(volume.restrict (Set.Ioc 0 T)) := by
    apply setIntegral_mono_on hconst hD measurableSet_Ioc
    intro u _hu
    exact datumEnergy_le_tiledQuenchedCellBracketD G U ν hν S ω θ start z u
  calc
    T * ‖WithLp.fst S‖ ^ 2 = ∫ _u in Set.Ioc 0 T, ‖WithLp.fst S‖ ^ 2 := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hT]
      simp
    _ ≤ _ := hmono
    _ ≤ C * T * s := hg.2.2.2

/-- **Annealed changing-time difference occupation from `celiso`.**  This is
an exact time-integrated expectation over the original augmented stationary
law.  It is not a quenched pathwise budget or a `qgood` event. -/
theorem tiledAnnealedOccupation_differenceEnergy_eq_of_celiso
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2)
    (T : ℝ) :
    tiledAnnealedOccupation D U (fun a =>
      ((‖localGradient U ν hν (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)) -
        localResidual U ν hν (fieldCellFaceData G U a 0)
          (FiniteCell.pair p (s • p))‖ ^ 2 : ℝ) : ℂ)) 0 T =
      T • ((s * d / (2 * ν) : ℝ) : ℂ) := by
  let Φ : (Environment × GridOffset U) → ℂ := fun a =>
    ((‖localGradient U ν hν (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)) -
      localResidual U ν hν (fieldCellFaceData G U a 0)
        (FiniteCell.pair p (s • p))‖ ^ 2 : ℝ) : ℂ)
  have hΦ : Measurable Φ :=
    (fieldCellDataMap G U 0).measurable_comp (fun g =>
      ((‖localGradient U ν hν g (FiniteCell.pair p (s • p)) -
        localResidual U ν hν g (FiniteCell.pair p (s • p))‖ ^ 2 : ℝ) : ℂ))
  obtain ⟨B, hB⟩ := (fieldCellDataMap G U 0).bound_comp (fun g =>
    ((‖localGradient U ν hν g (FiniteCell.pair p (s • p)) -
      localResidual U ν hν g (FiniteCell.pair p (s • p))‖ ^ 2 : ℝ) : ℂ))
  have hraw : (∫ a, ‖localGradient U ν hν (fieldCellFaceData G U a 0)
      (FiniteCell.pair p (s • p)) - localResidual U ν hν
        (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p))‖ ^ 2 ∂jointLaw D U) =
      s * d / (2 * ν) := by
    have h := integral_localDifference_sub_energy_of_celiso D G U ν hν p hp 0 hceliso
    apply (eq_div_iff (mul_ne_zero (by norm_num) hν.ne')).2
    nlinarith
  change tiledAnnealedOccupation D U Φ 0 T = _
  rw [tiledAnnealedOccupation_eq D U Φ hΦ hB 0 T]
  have hcomplex : (∫ a, Φ a ∂jointLaw D U) =
      ((∫ a, ‖localGradient U ν hν (fieldCellFaceData G U a 0)
        (FiniteCell.pair p (s • p)) - localResidual U ν hν
          (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p))‖ ^ 2
        ∂jointLaw D U : ℝ) : ℂ) := by
    exact integral_ofReal
  rw [hcomplex, hraw]

/-- The annealed occupation of the actual normalized `g` density is exactly
`T*d/(2ν)` at datum `(p,s p)`.  The inverse `s` in `cellBracketG` is cancelled
against the `celiso` mean, not removed by a convention. -/
theorem tiledAnnealedOccupation_cellBracketG_eq_of_celiso
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hs : 0 < s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2)
    (T : ℝ) :
    tiledAnnealedOccupation D U (fun a => ((cellBracketG s
      (localGradient U ν hν (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))
      (localResidual U ν hν (fieldCellFaceData G U a 0)
        (FiniteCell.pair p (s • p))) : ℝ) : ℂ)) 0 T =
      T • ((d / (2 * ν) : ℝ) : ℂ) := by
  let Φ : (Environment × GridOffset U) → ℂ := fun a => ((cellBracketG s
    (localGradient U ν hν (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))
    (localResidual U ν hν (fieldCellFaceData G U a 0)
      (FiniteCell.pair p (s • p))) : ℝ) : ℂ)
  have hΦ : Measurable Φ := (fieldCellDataMap G U 0).measurable_comp (fun g =>
    ((cellBracketG s (localGradient U ν hν g (FiniteCell.pair p (s • p)))
      (localResidual U ν hν g (FiniteCell.pair p (s • p))) : ℝ) : ℂ))
  obtain ⟨B, hB⟩ := (fieldCellDataMap G U 0).bound_comp (fun g =>
    ((cellBracketG s (localGradient U ν hν g (FiniteCell.pair p (s • p)))
      (localResidual U ν hν g (FiniteCell.pair p (s • p))) : ℝ) : ℂ))
  have hraw : (∫ a, ‖localGradient U ν hν (fieldCellFaceData G U a 0)
      (FiniteCell.pair p (s • p)) - localResidual U ν hν
        (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p))‖ ^ 2 ∂jointLaw D U) =
      s * d / (2 * ν) := by
    have h := integral_localDifference_sub_energy_of_celiso D G U ν hν p hp 0 hceliso
    apply (eq_div_iff (mul_ne_zero (by norm_num) hν.ne')).2
    nlinarith
  have hgreal : (∫ a, cellBracketG s
      (localGradient U ν hν (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))
      (localResidual U ν hν (fieldCellFaceData G U a 0)
        (FiniteCell.pair p (s • p))) ∂jointLaw D U) = d / (2 * ν) := by
    unfold cellBracketG
    rw [integral_const_mul, hraw]
    field_simp [hs.ne']
  change tiledAnnealedOccupation D U Φ 0 T = _
  rw [tiledAnnealedOccupation_eq D U Φ hΦ hB 0 T]
  have hcomplex : (∫ a, Φ a ∂jointLaw D U) = ((d / (2 * ν) : ℝ) : ℂ) := by
    calc
      _ = ((∫ a, cellBracketG s
        (localGradient U ν hν (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))
        (localResidual U ν hν (fieldCellFaceData G U a 0)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U : ℝ) : ℂ) := integral_ofReal
      _ = _ := by rw [hgreal]
  rw [hcomplex]

/-- For a strictly positive horizon, the annealed `g` budget at the source
scale `C*T*s^(-δ)` is equivalent to `d ≤ 2νC*s^(-δ)`.  This characterizes
only the mean.  The remaining work is the actual local-occupation
concentration and exceptional-event estimate needed for `qgood`, together
with the separate `d`-density budget and complement tail. -/
theorem re_tiledAnnealedOccupation_cellBracketG_le_iff_of_celiso
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d C δ T : ℝ} (hs : 0 < s) (hT : 0 < T)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    (tiledAnnealedOccupation D U (fun a => ((cellBracketG s
      (localGradient U ν hν (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))
      (localResidual U ν hν (fieldCellFaceData G U a 0)
        (FiniteCell.pair p (s • p))) : ℝ) : ℂ)) 0 T).re ≤
        C * T * s ^ (-δ) ↔ d ≤ 2 * ν * C * s ^ (-δ) := by
  rw [tiledAnnealedOccupation_cellBracketG_eq_of_celiso D G U ν hν hs p hp hceliso T]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  constructor
  · intro h
    have hm : d / (2 * ν) ≤ C * s ^ (-δ) := by
      apply (mul_le_mul_iff_right₀ hT).mp
      calc
        T * (d / (2 * ν)) ≤ C * T * s ^ (-δ) := h
        _ = T * (C * s ^ (-δ)) := by ring
    have hd := (div_le_iff₀ (by positivity : 0 < 2 * ν)).1 hm
    nlinarith
  · intro hd
    have hm : d / (2 * ν) ≤ C * s ^ (-δ) := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * ν)).2
      nlinarith
    calc
      T * (d / (2 * ν)) ≤ T * (C * s ^ (-δ)) := mul_le_mul_of_nonneg_left hm hT.le
      _ = C * T * s ^ (-δ) := by ring

end

end SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
