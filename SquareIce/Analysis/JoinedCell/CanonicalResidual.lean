import SquareIce.Analysis.JoinedCell.PhysicalSource
import SquareIce.Analysis.JoinedCell.LocalEnergyMoments
import SquareIce.Analysis.JoinedCell.LocalCurrent

/-!
# One centred residual potential for the local density and maximum equations

Uniqueness is obtained from the weighted mean-zero Poincare inequality.
Consequently the choices in the current and maximum arguments agree.
All subsequent local observables are functions of the same face data.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators InnerProductSpace
open SquareIce FiniteCell FiniteCell.Grid
open SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

/-- The zero-mean representative of the actual residual gradient. -/
def canonicalCellResidual (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    Vertex U → ℝ :=
  Classical.choose (qjoin_at_one_centered_forall_tests U g P)

theorem canonicalCellResidual_mean (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    vertexMean U (canonicalCellResidual U g P) = 0 :=
  (Classical.choose_spec (qjoin_at_one_centered_forall_tests U g P)).1

theorem canonicalCellResidual_gradient (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    gradient U (canonicalCellResidual U g P) =
      FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P) :=
  (Classical.choose_spec (qjoin_at_one_centered_forall_tests U g P)).2.1

private theorem vertexInner_sub_self (U : Rect) (v w : Vertex U → ℝ)
    (h : vertexInner U (v-w) (v-w) ≤ 0) : v = w := by
  classical
  have hp (x : Vertex U) : 0 ≤ vertexWeight U x * (v x-w x)^2 :=
    mul_nonneg (vertexWeight_pos U x).le (sq_nonneg _)
  have he : vertexInner U (v-w) (v-w) =
      (area U)⁻¹ * ∑ x : Vertex U, vertexWeight U x * (v x-w x)^2 := by
    unfold vertexInner
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    simp only [Pi.sub_apply]
    ring
  rw [he] at h
  have hsum : (∑ x : Vertex U, vertexWeight U x * (v x-w x)^2) ≤ 0 := by
    exact nonpos_of_mul_nonpos_left (by simpa only [mul_comm] using h) (inv_pos.mpr (area_pos U))
  funext x
  have hx : vertexWeight U x * (v x-w x)^2 ≤ 0 :=
    (Finset.single_le_sum (fun y _ => hp y) (Finset.mem_univ x)).trans hsum
  have hsq : (v x-w x)^2 ≤ 0 :=
    nonpos_of_mul_nonpos_left (by simpa only [mul_comm] using hx) (vertexWeight_pos U x)
  have hz : (v x-w x)^2 = 0 := le_antisymm hsq (sq_nonneg _)
  rw [pow_two] at hz
  rcases mul_eq_zero.mp hz with h | h <;> exact sub_eq_zero.mp h

/-- Any centred representative of the same gradient is the canonical one. -/
theorem centeredResidual_unique_square (U : Rect) (hU : U.m = U.n)
    (v w : Vertex U → ℝ) (hv : vertexMean U v = 0)
    (hw : vertexMean U w = 0) (hg : gradient U v = gradient U w) :
    v = w := by
  have hm : vertexMean U (v-w) = 0 := by
    unfold vertexMean vertexInner at *
    simp only [Pi.sub_apply, mul_one, mul_sub, Finset.sum_sub_distrib] at *
    rw [hv,hw,sub_zero]
  have hg0 : gradient U (v-w) = 0 := by
    rw [map_sub,hg,sub_self]
  have h := vertexInner_meanZero_le_squareEnergy U hU (v-w) hm
  rw [hg0,norm_zero] at h
  apply vertexInner_sub_self
  simpa using h

theorem canonicalCellResidual_eq (U : Rect) (hU : U.m = U.n)
    (g : Face U → ℝ) (P : Datum2) (ψ : Vertex U → ℝ)
    (hm : vertexMean U ψ = 0)
    (hg : gradient U ψ = FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P)) :
    ψ = canonicalCellResidual U g P :=
  centeredResidual_unique_square U hU ψ _
    hm (canonicalCellResidual_mean U g P)
    (hg.trans (canonicalCellResidual_gradient U g P).symm)

/-- The pointwise density equations hold for this single canonical choice. -/
theorem canonicalCellResidual_density (U : Rect) (hU : U.m = U.n)
    (g : Face U → ℝ) (P : Datum2) :
    let p := datumConstant U (WithLp.fst P)
    let q := datumConstant U (WithLp.snd P)
    let F := WithLp.fst (localPrimalMinimizer U 1 one_pos g P)
    let J := localFlux U 1 one_pos g P
    let R := FiniteCell.residual 1 (streamOperator U g)
      (localPrimalMinimizer U 1 one_pos g P)
    let u := (localPotential U 1 one_pos g P).1
    let ψ := canonicalCellResidual U g P
    ∀ x : Vertex U,
      (cellProductDensity U F F x + cellProductDensity U R R x =
        cellProductDensity U p F x +
        cellProductDensity U (q - streamOperator U g p) R x +
        cellGradientAdjoint U (cellEnergyCurrent U g p q F J R u ψ) x) ∧
      (cellProductDensity U (F-R) (F-R) x =
        cellProductDensity U p F x +
        cellProductDensity U (q - streamOperator U g p) R x -
        2 * cellProductDensity U p J x +
        cellGradientAdjoint U (cellResidualCurrent U g p q F J R u ψ) x) := by
  dsimp only
  obtain ⟨ψ,hm,hg,h⟩ := exists_centered_localCurrent_pointwise U g P
  rw [canonicalCellResidual_eq U hU g P ψ hm hg] at h
  exact h

/-- The two potentials have a common squared maximum majorant with the
correct cell-side factor. The source constants are retained explicitly. -/
theorem canonicalCellResidual_pointwise_sq_le (U : Rect) (hU : U.m = U.n)
    (g : Face U → ℝ) (P : Datum2)
    (hgrad : ∀ z w : Face U,
      (z.1 = w.1 ∧ z.2.val + 1 = w.2.val) ∨
      (z.2 = w.2 ∧ z.1.val + 1 = w.1.val) → |g w-g z| ≤ 1)
    {H M N : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hg : ∀ z, |g z| ≤ H)
    (hp : ∀ j, |(WithLp.fst P).ofLp j| ≤ M)
    (hq : ∀ j, |(WithLp.snd P).ofLp j| ≤ N)
    (x : Vertex U) :
    canonicalCellResidual U g P x ^ 2 +
      (localPotential U 1 one_pos g P).1 x ^ 2 ≤
      (2:ℝ)^17 * (U.m:ℝ)^2 *
        (localCellEnergy U g P + (N+2*H*M)^2) := by
  obtain ⟨ψ,hm,hψ,hmax⟩ :=
    exists_centered_cellMaximum_sq_of_adjacent_faces U hU g P
      hgrad hH hM hN hg hp hq
  have hP := localPotential_residual_vertexInner_le U hU g P ψ hm hψ
  have he (v : Vertex U → ℝ) :
      (area U)⁻¹ * FiniteCell.Response.Grid.vertexSq U v = vertexInner U v v := rfl
  have hbound := hmax x
  rw [mul_add ((area U)⁻¹), he, he] at hbound
  have hsum : vertexInner U ψ ψ +
      vertexInner U (localPotential U 1 one_pos g P).1
        (localPotential U 1 one_pos g P).1 ≤
      (U.m:ℝ)^2 * localCellEnergy U g P := by
    rw [add_comm]
    exact hP
  rw [canonicalCellResidual_eq U hU g P ψ hm hψ] at hbound hsum
  calc
    _ ≤ _ := hbound
    _ ≤ (2:ℝ)^17 * ((U.m:ℝ)^2 * localCellEnergy U g P +
        ((U.m:ℝ)*(N+2*H*M))^2) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hsum _) (by positivity)
    _ = _ := by ring


/-- Weighted squared vertex norm as used for the local densities. -/
private def densitySq (U : Rect) (v : Vertex U → ℝ) : ℝ :=
  (area U)⁻¹ * ∑ x, vertexWeight U x * v x ^ 2

private lemma densitySq_add_le (U : Rect) (v w : Vertex U → ℝ) :
    densitySq U (v+w) ≤ 2*(densitySq U v+densitySq U w) := by
  have hp (x : Vertex U) :
      vertexWeight U x * (v x+w x)^2 ≤
        2*(vertexWeight U x*v x^2+vertexWeight U x*w x^2) := by
    have h := mul_le_mul_of_nonneg_left
      (show (v x+w x)^2 ≤ 2*(v x^2+w x^2) by nlinarith [sq_nonneg (v x-w x)])
      (vertexWeight_pos U x).le
    linarith only [h]
  unfold densitySq
  simp only [Pi.add_apply]
  calc
    _ ≤ (area U)⁻¹ * ∑ x : Vertex U,
        2*(vertexWeight U x*v x^2+vertexWeight U x*w x^2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hp x)
        (inv_nonneg.mpr (area_pos U).le)
    _ = _ := by simp only [← Finset.mul_sum, Finset.sum_add_distrib]; ring

private lemma densitySq_smul (U : Rect) (c : ℝ) (v : Vertex U → ℝ) :
    densitySq U (fun x => c*v x) = c^2*densitySq U v := by
  unfold densitySq
  simp_rw [show ∀ x : Vertex U, vertexWeight U x*(c*v x)^2 =
    c^2*(vertexWeight U x*v x^2) by intro x; ring]
  rw [← Finset.mul_sum]
  ring

/-- The two base densities in qdens, with the second density normalized
by s, rather than by an unrelated flux parameter. -/
def cellBaseEnergyDensity (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    Vertex U → ℝ :=
  let p := datumConstant U (WithLp.fst P)
  let q := datumConstant U (WithLp.snd P)
  let F := WithLp.fst (localPrimalMinimizer U 1 one_pos g P)
  let R := FiniteCell.residual 1 (streamOperator U g)
    (localPrimalMinimizer U 1 one_pos g P)
  fun x => cellProductDensity U p F x +
    cellProductDensity U (q-streamOperator U g p) R x

def cellBaseResidualDensity (U : Rect) (g : Face U → ℝ) (P : Datum2) (s : ℝ) :
    Vertex U → ℝ :=
  let p := datumConstant U (WithLp.fst P)
  let J := localFlux U 1 one_pos g P
  fun x => s⁻¹*(cellBaseEnergyDensity U g P x-2*cellProductDensity U p J x)

/-- The deterministic density second moments use only the energy and
pointwise height/source bounds, with no area factor. -/
theorem cellBaseDensities_vertexSq_le (U : Rect) (g : Face U → ℝ)
    (P : Datum2) {s H : ℝ} (hs : 1 ≤ s) (hH : 0 ≤ H)
    (hg : ∀ z, |g z| ≤ H)
    (hp : ∀ j, |(WithLp.fst P).ofLp j| ≤ 2)
    (hq : ∀ j, |(WithLp.snd P).ofLp j| ≤ 2*s) :
    vertexInner U (cellBaseEnergyDensity U g P) (cellBaseEnergyDensity U g P) +
      vertexInner U (cellBaseResidualDensity U g P s)
        (cellBaseResidualDensity U g P s) ≤
      1024*(s^2+H^2)*localCellEnergy U g P := by
  let p := datumConstant U (WithLp.fst P)
  let q := datumConstant U (WithLp.snd P)
  let K := streamOperator U g
  let F := WithLp.fst (localPrimalMinimizer U 1 one_pos g P)
  let J := localFlux U 1 one_pos g P
  let R := FiniteCell.residual 1 K (localPrimalMinimizer U 1 one_pos g P)
  let d := cellBaseEnergyDensity U g P
  let j := cellProductDensity U p J
  let v := cellBaseResidualDensity U g P s
  have hs0 : 0 ≤ s := by linarith
  have hpe (e : Edge U) : |p e| ≤ 2 := by
    cases e with
    | inl e => exact hp 0
    | inr e => exact hp 1
  have hqe (e : Edge U) : |q e| ≤ 2*s := by
    cases e with
    | inl e => exact hq 0
    | inr e => exact hq 1
  have hsource (e : Edge U) : |(q-K p) e| ≤ 2*s+4*H := by
    have h := streamOperator_constantField_abs_le U g (WithLp.fst P).ofLp
      hH (by norm_num : (0:ℝ) ≤ 2) hg hp e
    change |K p e| ≤ 2*H*2 at h
    change |q e-K p e| ≤ _
    exact (abs_sub _ _).trans (by linarith only [h,hqe e])
  have hF : densitySq U (cellProductDensity U p F) ≤ 8*‖F‖^2 := by
    have h := cellProductDensity_normalized_sq_le U p F (by norm_num : (0:ℝ) ≤ 2) hpe
    simpa only [densitySq,show (2:ℝ)*2^2=8 by norm_num] using h
  have hR : densitySq U (cellProductDensity U (q-K p) R) ≤
      2*(2*s+4*H)^2*‖R‖^2 :=
    cellProductDensity_normalized_sq_le U (q-K p) R (by positivity) hsource
  have hd : densitySq U d ≤
      16*‖F‖^2+4*(2*s+4*H)^2*‖R‖^2 := by
    have h := densitySq_add_le U (cellProductDensity U p F)
      (cellProductDensity U (q-K p) R)
    change densitySq U d ≤ _ at h
    linarith only [h,hF,hR]
  have hJ : J = R+K F := by
    simp only [J,R,K,F,FiniteCell.residual,inv_one,one_smul,localFlux] ; abel
  have hK : ‖K F‖ ≤ 2*H*‖F‖ := streamOperator_norm_apply_le U g F hg
  have hJnorm : ‖J‖ ≤ ‖R‖+2*H*‖F‖ := by
    rw [hJ]
    exact (norm_add_le _ _).trans (add_le_add_right hK _)
  have hJ2 : ‖J‖^2 ≤ 2*‖R‖^2+8*H^2*‖F‖^2 := by
    have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hJnorm
    nlinarith only [hh,sq_nonneg (‖R‖-2*H*‖F‖)]
  have hj : densitySq U j ≤ 8*‖J‖^2 := by
    have h := cellProductDensity_normalized_sq_le U p J (by norm_num : (0:ℝ) ≤ 2) hpe
    simpa only [j,densitySq,show (2:ℝ)*2^2=8 by norm_num] using h
  have hv : densitySq U v ≤ 2*densitySq U d+8*densitySq U j := by
    have h := densitySq_add_le U d (fun x => (-2:ℝ)*j x)
    rw [densitySq_smul] at h
    have he : v = fun x => s⁻¹*(d+(fun x => (-2:ℝ)*j x)) x := by
      funext x
      change s⁻¹*(d x-2*j x) = s⁻¹*(d x+(-2)*j x)
      ring
    rw [he,densitySq_smul]
    have hspos : 0 < s := by linarith
    have hi : s⁻¹ ≤ 1 := by
      calc
        s⁻¹ = s⁻¹*1 := by ring
        _ ≤ s⁻¹*s := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hs0)
        _ = 1 := inv_mul_cancel₀ hspos.ne'
    have hi2 : s⁻¹^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (inv_nonneg.mpr hs0) hi 2
    have hnon : 0 ≤ densitySq U (d+(fun x => (-2:ℝ)*j x)) := by
      unfold densitySq
      simp only [Pi.add_apply]
      exact mul_nonneg (inv_nonneg.mpr (area_pos U).le)
        (Finset.sum_nonneg fun x _ =>
          mul_nonneg (vertexWeight_pos U x).le (sq_nonneg _))
    calc
      _ ≤ 1*densitySq U (d+(fun x => (-2:ℝ)*j x)) :=
        mul_le_mul_of_nonneg_right hi2 hnon
      _ ≤ _ := by linarith only [h]
  have hsrc : (2*s+4*H)^2 ≤ 32*(s^2+H^2) := by
    nlinarith [sq_nonneg (2*s-4*H)]
  have hs2 : 1 ≤ s^2 := by nlinarith [mul_nonneg hs0 (show 0 ≤ s-1 by linarith)]
  have hd' : densitySq U d ≤ 128*(s^2+H^2)*(‖F‖^2+‖R‖^2) := by
    have h1 := mul_le_mul_of_nonneg_right hsrc (sq_nonneg ‖R‖)
    have h2 := mul_le_mul_of_nonneg_right hs2 (sq_nonneg ‖F‖)
    nlinarith only [hd,h1,h2,mul_nonneg (sq_nonneg H) (sq_nonneg ‖F‖)]
  have hj' : densitySq U j ≤ 64*(s^2+H^2)*(‖F‖^2+‖R‖^2) := by
    have h1 := mul_le_mul_of_nonneg_right hs2 (sq_nonneg ‖R‖)
    nlinarith only [hj,hJ2,h1,mul_nonneg (sq_nonneg s) (sq_nonneg ‖F‖),
      mul_nonneg (sq_nonneg H) (sq_nonneg ‖R‖)]
  change vertexInner U d d + vertexInner U v v ≤
    1024*(s^2+H^2)*(‖F‖^2+‖R‖^2)
  have he (w : Vertex U → ℝ) : vertexInner U w w = densitySq U w := by
    unfold vertexInner densitySq
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he,he]
  linarith only [hd',hj',hv,
    mul_nonneg (add_nonneg (sq_nonneg s) (sq_nonneg H))
      (add_nonneg (sq_nonneg ‖F‖) (sq_nonneg ‖R‖))]

end
end SquareIce.CellGrid.Rect
