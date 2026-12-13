import SquareIce.Analysis.MassiveResponse.MassiveSummation
import SquareIce.Analysis.MassiveResponse.MassiveEnergy

/-! # Energy identity for the difference of the two correctors -/

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.ComponentBandBridge.RealRadiusCutoff

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem inner_dirichlet_constant (U : Rect) (u : dirichlet U) (q : Fin 2 → ℝ) :
    inner ℝ (gradient U u.1) (constantField U q) = 0 := by
  rw [inner_constantField_right, ← dirichletGradient_apply, horizontal_sum_dirichletGradient,
    vertical_sum_dirichletGradient]
  ring

private theorem integral_massiveTest_constant_zero {D : StationaryModel}
    {v : Ω → ℝ} (hv : MemLp v 2 (law D)) {r : ℕ} (hr : 0 < r) (q : Fin 2 → ℝ) :
    let U := smallSquare r hr
    let f := fun b => inner ℝ (gradient U (massiveTest U v b)) (constantField U q)
    Integrable f (law D) ∧ (∫ b, f b ∂law D) = 0 := by
  intro U f
  have h := integral_massiveTest_constant_le hr hv (memLp_const (1 : ℝ)) (B := 0) q
    (by simp) (by simp)
  simpa only [one_mul, mul_zero, zero_mul, zero_div, abs_nonpos_iff] using h

private theorem massiveCellFlux_difference (U : Rect) {ν : ℝ} (hν : 0 < ν)
    (g g' : Face U → ℝ) (c : ℝ) (P : Datum2) (V : Vertex U → ℝ) :
    let u := localPotential U ν hν g P
    let W := V - u.1
    let G := gradient U V
    let H := gradient U W
    let p := (WithLp.fst P).ofLp
    let q := fun i => (WithLp.snd P).ofLp i - ν * p i
    inner ℝ H (ν • G + streamOperator U g' (constantField U p + G)) =
      ν * ‖H‖ ^ 2 + inner ℝ H (massiveCellFlux U hν g g' c P) +
      inner ℝ G (constantField U q) + inner ℝ G (constantField U (gaugeMap c p)) := by
  intro u W G H p q
  let F := localGradient U ν hν g P
  have hG : G = dirichletGradient U u + H := by
    dsimp only [H, W, G, dirichletGradient_apply]
    rw [map_sub]
    abel
  have hF : F = constantField U p + dirichletGradient U u :=
    gradient_localPotential U ν hν g P
  have hq : datumConstant U (WithLp.snd P) - ν • datumConstant U (WithLp.fst P) =
      constantField U q := by
    funext e
    cases e <;> rfl
  have hc (a : Fin 2 → ℝ) : inner ℝ H (constantField U a) = inner ℝ G (constantField U a) := by
    rw [hG, inner_add_left, dirichletGradient_apply, inner_dirichlet_constant, zero_add]
  have he : ν • G + streamOperator U g' (constantField U p + G) =
      ν • H + (ν • dirichletGradient U u + streamOperator U g' F) + streamOperator U g' H := by
    rw [hG, ← add_assoc (constantField U p), ← hF, smul_add, map_add]
    abel
  have hk : inner ℝ H (streamOperator U g' H) = 0 :=
    eq_zero_of_neg_eq (streamOperator_skew U g' H H).symm
  have hw := massiveCellFlux_weak U hν g g' c P W
  change inner ℝ H (ν • dirichletGradient U u + streamOperator U g' F) =
      inner ℝ H (massiveCellFlux U hν g g' c P) +
      inner ℝ H (datumConstant U (WithLp.snd P) - ν • datumConstant U (WithLp.fst P)) +
      inner ℝ H (constantField U (gaugeMap c p)) at hw
  rw [hq, hc, hc] at hw
  rw [he, inner_add_right, hk, add_zero, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hw]
  ring

/-- Testing the equation at a higher cutoff against the difference of
the potentials, we separate the mass term, the flux fluctuation and the
constant at the corner. -/
theorem massive_energy_difference_identity {D : StationaryModel}
    {v : Ω → ℝ} (hv : MemLp v 2 (law D)) {r : ℕ} (hr : 0 < r)
    {ν : ℝ} (hν : 0 < ν) (m L : ℝ) (P : Datum2)
    (g : FiniteRangeMap Ω (Face (smallSquare r hr) → ℝ)) (c : Ω → ℝ) :
    let U := smallSquare r hr
    let p := (WithLp.fst P).ofLp
    let g' := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) U 0
    let V := massiveTest U v
    let u := fun b => (localPotential U ν hν (g.toFun b) P).1
    let W := fun b => V b - u b
    let F := fun b => massiveCellFlux U hν (g.toFun b) (g'.toFun b) (c b) P
    let B := fun b => inner ℝ (gradient U (V b)) (constantField U (gaugeMap (c b) p))
    Integrable B (law D) →
    massiveEnergy D U m ν W =
      (∫ b, vertexInner U (W b) (massiveTest U (massiveStencil m ν p L v) b) ∂law D) -
      m * (∫ b, vertexInner U (W b) (u b) ∂law D) -
      (∫ b, inner ℝ (gradient U (W b)) (F b) ∂law D) - ∫ b, B b ∂law D := by
  intro U p g' V u W F B hB
  have hV := VertexL2.massiveTest U hv
  have hu : VertexL2 D U u := fun x => g.memLp_comp _ (fun a => (localPotential U ν hν a P).1 x)
  have hW : VertexL2 D U W := hV.sub hu
  have hb (b : Ω) (x : Vertex U) (hx : onBoundary U x) : W b x = massiveTest U v b x := by
    change V b x - u b x = V b x
    rw [show u b x = 0 from (localPotential U ν hν (g.toFun b) P).2 x hx, sub_zero]
  obtain ⟨hJ, hweak⟩ := integral_massiveTest_weak hW hv hb m ν L p
  let J := fun b => inner ℝ (gradient U (W b)) (ν • gradient U (V b) +
    streamOperator U (g'.toFun b) (constantField U p + gradient U (V b)))
  let H := fun b => inner ℝ (gradient U (W b)) (F b)
  let q := fun i => (WithLp.snd P).ofLp i - ν * p i
  let A := fun b => inner ℝ (gradient U (V b)) (constantField U q)
  let X := fun b => ν * ‖gradient U (W b)‖ ^ 2
  have hj : J = fun b => X b + H b + A b + B b :=
    funext fun b => massiveCellFlux_difference U hν (g.toFun b) (g'.toFun b) (c b) P (V b)
  obtain ⟨hA, hA₀⟩ : Integrable A (law D) ∧ (∫ b, A b ∂law D) = 0 :=
    integral_massiveTest_constant_zero hv hr q
  have hX : Integrable X (law D) := hW.gradSq.const_mul _
  change Integrable J (law D) at hJ
  have hH : Integrable H (law D) := by
    rw [show H = J - B - A - X by funext b; rw [hj]; simp only [Pi.sub_apply]; ring]
    exact ((hJ.sub hB).sub hA).sub hX
  have hY : Integrable (fun b => X b + H b) (law D) := hX.add hH
  have hZ : Integrable (fun b => X b + H b + A b) (law D) := hY.add hA
  have hm (b : Ω) : vertexInner U (W b) (V b) =
      vertexInner U (W b) (W b) + vertexInner U (W b) (u b) := by
    simp only [vertexInner, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [W, Pi.sub_apply]
    ring
  change _ = m * (∫ b, vertexInner U (W b) (V b) ∂law D) + ∫ b, J b ∂law D at hweak
  rw [hweak, hj, integral_add hZ hB, integral_add hY hA, integral_add hX hH, hA₀]
  simp_rw [hm]
  rw [integral_add (hW.pair hW) (hW.pair hu)]
  dsimp only [X, H, massiveEnergy]
  rw [integral_const_mul]
  ring

end
end SquareIce.FiniteCell.ShortInterval
