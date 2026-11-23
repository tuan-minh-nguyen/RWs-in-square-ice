import SquareIce.InfiniteVolume.TiledResidualAreaUniform

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

/-- Lift the deterministic `celener` estimate to a finite-range random field
using its genuine vector-valued `L²` inner product. -/
theorem abs_integral_gradientEnergy_sub_celiso_le
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ : Measure α} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (A : FiniteRangeMap α β) (f r g : β → E) (p : E)
    {ν s d : ℝ} (hν : 0 < ν) (hνs : ν ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hfg : ∀ b, f b = p + g b) (hp : ‖p‖ ^ 2 = 1)
    (hgp : ∀ b, inner ℝ (g b) p = 0)
    (hA : ν * (∫ a, (‖f (A.toFun a)‖ ^ 2 + ‖r (A.toFun a)‖ ^ 2) ∂μ) =
      2 * s + s * d / 2)
    (hD : ν * (∫ a, ‖f (A.toFun a) - r (A.toFun a)‖ ^ 2 ∂μ) = s * d / 2) :
    |ν * (∫ a, ‖g (A.toFun a)‖ ^ 2 ∂μ) - (s - ν)| ≤ s * Real.sqrt d := by
  let F : Lp E 2 μ := A.toLp (μ := μ) 2 f
  let R : Lp E 2 μ := A.toLp (μ := μ) 2 r
  let G : Lp E 2 μ := A.toLp (μ := μ) 2 g
  let P : Lp E 2 μ := Lp.const 2 μ p
  have hF : F = P + G := by
    apply Lp.ext
    filter_upwards [A.coeFn_toLp (μ := μ) 2 f, A.coeFn_toLp (μ := μ) 2 g,
      Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (c := p), Lp.coeFn_add P G]
      with a hf hg hp' hadd
    rw [hadd]
    change F a = P a + G a
    change (A.toLp (μ := μ) 2 f) a =
      (Lp.const 2 μ p) a + (A.toLp (μ := μ) 2 g) a
    rw [hp', hf, hg]
    exact hfg (A.toFun a)
  have hGP : inner ℝ G P = 0 := by
    rw [L2.inner_def]
    have hz : (fun a => inner ℝ (G a) (P a)) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [A.coeFn_toLp (μ := μ) 2 g,
        Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (c := p)] with a hg hp'
      rw [hg, hp']
      exact hgp (A.toFun a)
    rw [integral_congr_ae hz]
    simp
  have hnormF : ‖F‖ ^ 2 = ∫ a, ‖f (A.toFun a)‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [A.coeFn_toLp (μ := μ) 2 f] with a hf
    rw [hf, real_inner_self_eq_norm_sq]
  have hnormR : ‖R‖ ^ 2 = ∫ a, ‖r (A.toFun a)‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [A.coeFn_toLp (μ := μ) 2 r] with a hr
    rw [hr, real_inner_self_eq_norm_sq]
  have hnormG : ‖G‖ ^ 2 = ∫ a, ‖g (A.toFun a)‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [A.coeFn_toLp (μ := μ) 2 g] with a hg
    rw [hg, real_inner_self_eq_norm_sq]
  have hnormP : ‖P‖ ^ 2 = 1 := by
    dsimp [P]
    simp [Lp.norm_const, hp]
  have hnormFR : ‖F - R‖ ^ 2 =
      ∫ a, ‖f (A.toFun a) - r (A.toFun a)‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [A.coeFn_toLp (μ := μ) 2 f, A.coeFn_toLp (μ := μ) 2 r,
      Lp.coeFn_sub F R] with a hf hr hsub
    rw [hsub]
    change inner ℝ (F a - R a) (F a - R a) = _
    rw [hf, hr, real_inner_self_eq_norm_sq]
  rw [← hnormG]
  apply FiniteCell.Response.abs_gradientEnergy_sub_celiso_le
    hν hνs hd hd1 P F R G hF hnormP
  · exact hGP
  · rw [hnormF, hnormR, ← integral_add
      (A.integrable_comp (fun b => ‖f b‖ ^ 2))
      (A.integrable_comp (fun b => ‖r b‖ ^ 2))]
    exact hA
  · rw [hnormFR]
    exact hD

end
end SquareIce.InfiniteVolume.StationaryCellTrial

#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.abs_integral_gradientEnergy_sub_celiso_le


namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel

noncomputable section

local instance celenerLiftEdgeFieldMeasurableSpace (U : Rect) :
    MeasurableSpace (Rect.EdgeField U) := borel _
local instance celenerLiftEdgeFieldBorelSpace (U : Rect) :
    BorelSpace (Rect.EdgeField U) := ⟨rfl⟩
local instance celenerLiftNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance celenerLiftNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance celenerLiftOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Integrated `celener` for the actual tiled Dirichlet corrector.  The only
cell input is the literal offset-averaged `celiso` quadratic evaluation. -/
theorem integral_tiledCorrector_abs_gradientEnergy_sub_celiso
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    |ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
        ∂jointLaw D U) - (s - ν)| ≤ s * Real.sqrt d := by
  let Q : Datum2 := FiniteCell.pair p (s • p)
  let A := fieldCellDataMap G U 0
  let f : (Rect.Face U → ℝ) → Rect.EdgeField U := fun g =>
    localGradient U ν hν g Q
  let r : (Rect.Face U → ℝ) → Rect.EdgeField U := fun g =>
    localResidual U ν hν g Q
  let g : (Rect.Face U → ℝ) → Rect.EdgeField U := fun g =>
    Rect.dirichletGradient U (localPotential U ν hν g Q)
  let p0 : Rect.EdgeField U := datumConstant U p
  have hfg : ∀ q, f q = p0 + g q := by
    intro q
    exact gradient_localPotential U ν hν q Q
  have hp0 : ‖p0‖ ^ 2 = 1 := by
    exact (FiniteCell.Response.Grid.datumConstant_norm_sq U p).trans hp
  have hgp : ∀ q, inner ℝ (g q) p0 = 0 := by
    intro q
    have hd : inner ℝ p0 (g q) = 0 := by
      change inner ℝ (datumConstant U p) (g q) = 0
      rw [datum_constant_inner]
      have hm : datumMean U (g q) = 0 :=
        datum_mean_potZero U _ ⟨_, rfl⟩
      rw [hm, inner_zero_right]
    exact (real_inner_comm p0 (g q)).trans hd
  have hA : ν * (∫ a, (‖f (A.toFun a)‖ ^ 2 + ‖r (A.toFun a)‖ ^ 2)
      ∂jointLaw D U) = 2 * s + s * d / 2 := by
    rw [← integral_const_mul]
    calc
      (∫ a, ν * (‖f (A.toFun a)‖ ^ 2 + ‖r (A.toFun a)‖ ^ 2) ∂jointLaw D U) =
          ∫ a, inner ℝ Q (coarseOperator ν hν
            (Rect.streamOperator U (A.toFun a)) (datumConstant U)
            (Rect.potZero U) (Rect.solZero U) Q) ∂jointLaw D U := by
        apply integral_congr_ae
        apply ae_of_all
        intro a
        exact (FiniteCell.Response.Grid.celmass_coarseEnergy
          U (A.toFun a) ν hν Q).symm
      _ = _ := hceliso
  have hD : ν * (∫ a, ‖f (A.toFun a) - r (A.toFun a)‖ ^ 2 ∂jointLaw D U) =
      s * d / 2 := by
    exact integral_localDifference_sub_energy_of_celiso D G U ν hν p hp 0 hceliso
  exact abs_integral_gradientEnergy_sub_celiso_le A f r g p0
    hν hνs hd hd1 hfg hp0 hgp hA hD

end
end SquareIce.InfiniteVolume.StationaryCellTrial

#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.integral_tiledCorrector_abs_gradientEnergy_sub_celiso


namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel

noncomputable section

local instance offsetCelenerNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance offsetCelenerNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance offsetCelenerProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Exact ideal offset massive-energy comparison.  This concerns the joint
cell moments themselves, not the contracted actual full-plane trial energy. -/
theorem abs_tiledOffsetMassiveEnergy_sub_celiso_le
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) {lambda : ℝ}
    (hlambda : 0 < lambda)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    |2 * lambda * (∫ a, (tiledPotentialValue G U ν hν
          (FiniteCell.pair p (s • p)) a 0) ^ 2 ∂jointLaw D U) +
        ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
          ∂jointLaw D U) - (s - ν)| ≤
      2 * lambda * (U.m : ℝ) ^ 2 *
        (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
          ∂jointLaw D U) + s * Real.sqrt d := by
  let P0 := ∫ a, (tiledPotentialValue G U ν hν
    (FiniteCell.pair p (s • p)) a 0) ^ 2 ∂jointLaw D U
  let G0 := ∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
    (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2 ∂jointLaw D U
  have hgrad := integral_tiledCorrector_abs_gradientEnergy_sub_celiso
    D G U ν hν hνs hd hd1 p hp hceliso
  have hpoincare := stationary_tiledPotential_sq_le_gradient D G U ν hν
    (FiniteCell.pair p (s • p))
  rw [← integral_tiledGradient_energy D G U ν hν] at hpoincare
  have hP0 : 0 ≤ P0 := by
    dsimp [P0]
    exact integral_nonneg (fun a => sq_nonneg _)
  have hmass : 0 ≤ 2 * lambda * P0 := by positivity
  calc
    |2 * lambda * P0 + ν * G0 - (s - ν)| =
        |2 * lambda * P0 + (ν * G0 - (s - ν))| := by congr 1; ring
    _ ≤ |2 * lambda * P0| + |ν * G0 - (s - ν)| := abs_add_le _ _
    _ = 2 * lambda * P0 + |ν * G0 - (s - ν)| := by rw [abs_of_nonneg hmass]
    _ ≤ 2 * lambda * ((U.m : ℝ) ^ 2 * G0) + s * Real.sqrt d := by
      have hmul := mul_le_mul_of_nonneg_left hpoincare
        (show (0 : ℝ) ≤ 2 * lambda by positivity)
      exact add_le_add hmul hgrad
    _ = 2 * lambda * (U.m : ℝ) ^ 2 * G0 + s * Real.sqrt d := by ring

end
end SquareIce.InfiniteVolume.StationaryCellTrial

#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.abs_tiledOffsetMassiveEnergy_sub_celiso_le
