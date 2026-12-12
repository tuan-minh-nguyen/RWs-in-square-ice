import SquareIce.Analysis.PlanarDriftEighth
import SquareIce.Analysis.PlanarDriftEnergy
import SquareIce.Analysis.PlanarCommonEnvironment
import SquareIce.Analysis.PlanarLocalObservables

/-! # The drift on the common extension in Lemma 6.14

We evaluate the potential and the residual current of Proposition 6.12
at the selected grid offset. The omitted forcing only depends on the
arrows and the common phase.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

open MeasureTheory Set Filter
open scoped ENNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance


open SquareIce.InfiniteVolume.NativeO3EdgeExtension

variable (U : ℕ → Rect)

/-- The stationary potential $u$ in the selected grid. -/
def commonPotential (n : ℕ) (R : ℝ) (P : Datum2) (a : CommonEnvironment U) : ℝ :=
  augmentedTiledPotentialValue (planarAugmentedFaceField R) (U n) 1 one_pos P
    (commonProjection U n a) 0

/-- The residual current $z$ on positive edges. -/
def commonResidual (n : ℕ) (R : ℝ) (P : Datum2) (i : Axis) (a : CommonEnvironment U) : ℝ :=
  augmentedResidualZValue (planarAugmentedFaceField R) (U n) 1 one_pos P i
    (commonProjection U n a) 0

/-- The current $c$ associated with the omitted height increments. -/
def commonDriftCurrent (n : ℕ) (R : ℝ) (P : Datum2) (i : Axis)
    (a : CommonEnvironment U) : ℝ :=
  planarDriftCurrent R (U n) P i (commonProjection U n a)

/-- The scalar forcing $v$ from the omitted height. -/
def commonOmittedForcing (R : ℝ) (p : Axis → ℝ) (a : CommonEnvironment U) : ℝ :=
  planarOmittedForcing R p a.1

/-- The $i$th coordinate of the local drift $\Phi$. -/
def commonDrift (i : Axis) (a : CommonEnvironment U) : ℝ :=
  ((arrow i a.1.1 0 : ℝ) + (arrow i a.1.1 (-step i) : ℝ)) / 2

/-- The generator $\mathcal G$ of the environment seen from the walk. -/
def commonGenerator (f : CommonEnvironment U → ℝ) (a : CommonEnvironment U) : ℝ :=
  ∑ i : Axis, (((1 + (arrow i a.1.1 0 : ℝ)) / 2) * (f (commonTranslate U (step i) a) - f a) +
    ((1 - (arrow i a.1.1 (-step i) : ℝ)) / 2) * (f (commonTranslate U (-step i) a) - f a))

/-- The backward divergence $\nabla^*$ of a stationary edge current. -/
def commonDivergence (F : Axis → CommonEnvironment U → ℝ) (a : CommonEnvironment U) : ℝ :=
  ∑ i : Axis, (F i (commonTranslate U (-step i) a) - F i a)

variable (n : ℕ) (R : ℝ) (P : Datum2)

theorem commonPotential_eq_sum (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (a : CommonEnvironment U) :
    commonPotential U n R (pair p (s • p)) a =
      ∑ i : Axis, p i * commonPotential U n R
        (pair (EuclideanSpace.single i 1) (s • EuclideanSpace.single i 1)) a :=
  augmentedTiledPotential_eq_sum _ _ _ _ _ _

theorem commonPotential_translate (a : CommonEnvironment U) (x : Lattice) :
    commonPotential U n R P (commonTranslate U x a) =
    augmentedTiledPotentialValue (planarAugmentedFaceField R) (U n) 1 one_pos P
      (commonProjection U n a) x := by
  unfold commonPotential
  rw [commonProjection_translate]
  simpa only [sub_self] using augmentedTiledPotentialValue_translate
    (planarAugmentedFaceField R) (U n) 1 one_pos P x x (commonProjection U n a)

theorem commonResidual_eq_edge (i : Axis) (a : CommonEnvironment U) (x : Lattice) :
    augmentedResidualZValue (planarAugmentedFaceField R) (U n) 1 one_pos P i
      (commonProjection U n a) x =
    augmentedLocalEdgeValue (planarAugmentedFaceField R) (U n)
      (fun g => localDifference (U n) 1 one_pos g P) i (commonProjection U n a) x := by
  rw [augmentedResidualZValue_eq_glued]
  rfl

theorem commonResidual_translate (i : Axis) (a : CommonEnvironment U) (x : Lattice) :
    commonResidual U n R P i (commonTranslate U x a) =
    augmentedResidualZValue (planarAugmentedFaceField R) (U n) 1 one_pos P i
      (commonProjection U n a) x := by
  unfold commonResidual
  rw [commonResidual_eq_edge, commonResidual_eq_edge, commonProjection_translate]
  simpa only [sub_self] using augmentedLocalEdgeValue_translate
    (planarAugmentedFaceField R) (U n) (fun g => localDifference (U n) 1 one_pos g P)
    i x x (commonProjection U n a)

theorem commonDriftCurrent_translate (i : Axis) (a : CommonEnvironment U) (x : Lattice) :
    commonDriftCurrent U n R P i (commonTranslate U x a) =
    planarDriftCurrent R (U n) P i (augmentedJointTranslate (U n) x (commonProjection U n a)) :=
  rfl

theorem common_corrected_drift (a : CommonEnvironment U) :
    ∑ i : Axis, (WithLp.fst P).ofLp i * commonDrift U i a +
      commonGenerator U (commonPotential U n R P) a =
      planarCorrectedDrift a.1.1 (WithLp.fst P).ofLp
        (augmentedTiledPotentialValue (planarAugmentedFaceField R) (U n) 1 one_pos P
          (commonProjection U n a)) := by
  unfold commonGenerator planarCorrectedDrift
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [commonPotential_translate, commonPotential_translate]
  unfold commonDrift commonPotential
  ring

theorem common_drift_decomposition_linear (a : CommonEnvironment U) :
    -2 * ((∑ i : Axis, (WithLp.fst P).ofLp i * commonDrift U i a) +
      commonGenerator U (commonPotential U n R P) a) =
      commonOmittedForcing U R (WithLp.fst P).ofLp a +
        commonDivergence U (commonResidual U n R P + commonDriftCurrent U n R P) a := by
  have hz : augmentedJointTranslate (U n) 0 (commonProjection U n a) = commonProjection U n a := by
    simp [augmentedJointTranslate, offsetCast, ← Prod.zero_eq_mk]
  rw [common_corrected_drift]
  refine (planar_drift_decomposition R (U n) P (commonProjection U n a)).trans ?_
  simp only [commonDivergence, Fin.sum_univ_two, Pi.add_apply, commonResidual_translate,
    commonDriftCurrent_translate, MinimizerDivergence.currentDivergenceData, zero_sub, hz]
  rfl

/-- Equation (qequ), pointwise for both coordinate correctors. -/
theorem common_drift_decomposition (s : ℝ) (i : Axis) (a : CommonEnvironment U) :
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
    let Q := pair p (s • p)
    (-2) * (commonDrift U i a + commonGenerator U (commonPotential U n R Q) a) =
      commonOmittedForcing U R p.ofLp a +
        commonDivergence U (commonResidual U n R Q + commonDriftCurrent U n R Q) a := by
  intro p Q
  have he : ∑ j : Axis, (WithLp.fst Q).ofLp j * commonDrift U j a = commonDrift U i a := by
    change ∑ j : Axis, (EuclideanSpace.single i (1 : ℝ)).ofLp j * commonDrift U j a = _
    simp
  rw [← he, common_drift_decomposition_linear]
  rfl

theorem measurable_commonProjection : Measurable (commonProjection U n) :=
  measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)

theorem measurable_commonPotential : Measurable (commonPotential U n R P) :=
  (measurable_augmentedTiledPotentialValue_zero _ _ _ _ _).comp (measurable_commonProjection U n)

theorem commonPotential_memLp (D : StationaryModel) (q : ℝ≥0∞) :
    MemLp (commonPotential U n R P) q (commonLaw D U) := by
  let G := planarAugmentedFaceField R
  let X := (augmentedJointCellDataMapOfFiniteRange G
    (planarAugmentedFaceField_finite_range R) (U n) 0).prodSnd
  exact (X.memLp_comp q (fun t =>
    (localPotential (U n) 1 one_pos t.1 P).1 (gridVertex (U n) t.2 0))).comp_measurePreserving
      (measurePreserving_commonProjection D U n)

theorem measurable_commonResidual (i : Axis) : Measurable (commonResidual U n R P i) := by
  have he (a : CommonEnvironment U) := commonResidual_eq_edge U n R P i a 0
  unfold commonResidual
  simp_rw [he]
  exact (planar_edge_measurable_bounded R (U n)
    (fun g => localDifference (U n) 1 one_pos g P) i 0).1.comp (measurable_commonProjection U n)

theorem commonResidual_memLp (D : StationaryModel) (i : Axis) (q : ℝ≥0∞) :
    MemLp (commonResidual U n R P i) q (commonLaw D U) := by
  obtain ⟨K, hK⟩ := (planar_edge_measurable_bounded R (U n)
    (fun g => localDifference (U n) 1 one_pos g P) i 0).2
  apply MemLp.of_bound (measurable_commonResidual U n R P i).aestronglyMeasurable K
  apply ae_of_all
  intro a
  rw [commonResidual, commonResidual_eq_edge, Real.norm_eq_abs]
  exact hK _

theorem measurable_commonDriftCurrent (D : StationaryModel) (i : Axis) :
    Measurable (commonDriftCurrent U n R P i) :=
  (measurable_planarDriftCurrent D R (U n) P i).comp (measurable_commonProjection U n)

theorem commonDriftCurrent_memLp (D : StationaryModel) (i : Axis) (q : ℝ≥0∞) :
    MemLp (commonDriftCurrent U n R P i) q (commonLaw D U) :=
  (planarDriftCurrent_memLp D R (U n) P i q).comp_measurePreserving
    (measurePreserving_commonProjection D U n)

theorem integral_commonDriftCurrent_sq (D : StationaryModel) (i : Axis) :
    (∫ a, commonDriftCurrent U n R P i a ^ 2 ∂commonLaw D U) =
      ∫ a, planarDriftCurrent R (U n) P i a ^ 2 ∂(law D).prod (offsetLaw (U n)) := by
  have hm := measurePreserving_commonProjection D U n
  unfold commonDriftCurrent
  rw [← integral_map hm.measurable.aemeasurable
    ((measurable_planarDriftCurrent D R (U n) P i).pow_const 2).aestronglyMeasurable, hm.map_eq]

theorem measurable_commonOmittedForcing (p : Axis → ℝ) :
    Measurable (commonOmittedForcing U R p) :=
  (measurable_planarOmittedForcing R p).comp measurable_fst

theorem commonOmittedForcing_memLp (D : StationaryModel) (p : Axis → ℝ) (q : ℝ≥0∞) :
    MemLp (commonOmittedForcing U R p) q (commonLaw D U) :=
  (planarOmittedForcing_memLp D R p q).comp_measurePreserving
    (show MeasurePreserving Prod.fst (commonLaw D U) (law D) from measurePreserving_fst)


variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height) (hS : CoherentE3Input D)

include S hS

/-- The estimate (qtail) is uniform in the sequence of offsets. -/
theorem exists_commonDriftCurrent_bound {K : ℝ} (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∀ (U : ℕ → Rect) (n : ℕ) {r : ℕ} (hr : 0 < r),
      U n = smallSquare r hr → ∀ {R s : ℝ}, (∃ j : ℕ, R = 2 ^ j) → 1 ≤ s →
      4 ≤ (r : ℝ) → (r : ℝ) ≤ R / 16 →
      5 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ K * s ^ 2 →
      1 + Real.log (2 + R) ≤ K * s ^ 2 →
      (r : ℝ) / R ≤ 10 * s ^ (-(824 / S.beta)) →
      ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ^ 2 = 1 →
        (∫ a, ∑ i : Axis, commonDriftCurrent U n R (pair p (s • p)) i a ^ 2 ∂commonLaw D U) ≤
          C * s⁻¹ ^ 100 := by
  have ha : 0 < 824 / S.beta := div_pos (by norm_num) S.beta_pos
  obtain ⟨C, hC, hbound⟩ := exists_integral_planarDriftCurrent_sq_bound S hS hK ha
    ((div_le_iff₀ S.beta_pos).mp le_rfl)
  refine ⟨2 * C, by positivity, ?_⟩
  intro U n r hr hU R s hR hs hr₄ hrR hl hL hratio p hp
  obtain ⟨j, rfl⟩ := hR
  let P := pair p (s • p)
  have he (i : Axis) :
      (∫ a, commonDriftCurrent U n (2^j) P i a ^ 2 ∂commonLaw D U) ≤ C * s⁻¹ ^ 100 := by
    rw [integral_commonDriftCurrent_sq, hU]
    exact hbound hr hs hr₄ hrR hl hL hratio p hp i
  have hi (i : Axis) : Integrable (fun a => commonDriftCurrent U n (2^j) P i a ^ 2)
      (commonLaw D U) := (commonDriftCurrent_memLp U n _ P D i 2).integrable_sq
  simp only [Fin.sum_univ_two]
  rw [integral_add (hi 0) (hi 1), mul_assoc, two_mul]
  exact add_le_add (he 0) (he 1)


end
end SquareIce.FiniteCell.ShortInterval
