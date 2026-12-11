import SquareIce.Analysis.PlanarShortComparison
import SquareIce.Analysis.O3CelnewGoodEvent
import SquareIce.Analysis.RadiusCutoffCellAveraging
import SquareIce.Analysis.CellAverageMoment
import SquareIce.Analysis.O3TileDualComparison
import SquareIce.Analysis.CellLocalEnergyMoments
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! # Spatial averaging of the old cutoff in the short comparison -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Matrix.Norms.L2Operator BigOperators InnerProductSpace
open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.RaySpinka
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge SaturatedActualPhase
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.RealRadiusCutoff

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem matrix_norm_sq_le_sum_sq (A : Mat) :
    ‖A‖ ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
  let S : ℝ := ∑ i, ∑ j, A i j ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)
  let T := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) A
  have hu : ‖A‖ ≤ Real.sqrt S := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    apply T.opNorm_le_bound (Real.sqrt_nonneg S)
    intro x
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hS]
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.real_norm_sq_eq (T x), EuclideanSpace.real_norm_sq_eq x]
    simp only [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, S]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ (A i) x.ofLp
  have h := pow_le_pow_left₀ (norm_nonneg A) hu 2
  rwa [Real.sq_sqrt hS] at h

theorem planarChangedCell_oldTile_eq {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    {R L : ℝ} (hRL : R ≤ L) {M K : ℕ}
    (hM : L - 2 ≤ (M : ℝ) + 1) (hK : R - 2 ≤ (K : ℝ) + 1)
    (a : Ω) (k : Fin N × Fin N) :
    (planarChangedCellTileData hN hr 0 hRL hM a).oldTile k =
      (cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) (smallSquare r hr)
        (((k.1.val : ℤ) * r), ((k.2.val : ℤ) * r))).toFun a := by
  funext f
  let hOld : Iic (R - 2) ⊆ Iic ((M : ℝ) + 1) :=
    Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hM)
  change phaseValue (Iic (R - 2)) M a.2
      (0 + (((k.1.val * r + f.1.val : ℕ) : ℤ), ((k.2.val * r + f.2.val : ℕ) : ℤ))) a.1 =
    phaseValue (Iic (R - 2)) K a.2
      ((((k.1.val : ℤ) * r), ((k.2.val : ℤ) * r)) + ((f.1.val : ℤ), (f.2.val : ℤ))) a.1
  simp only [zero_add, Nat.cast_add, Nat.cast_mul, Prod.mk_add_mk, phaseValue]
  exact value_eq_of_bounds _ hOld (Iic_subset_Iic.mpr hK) _ _

private lemma tileMass_eq_inv_sq (N r : ℕ) (hN : 0 < N) (hr : 0 < r) :
    tileMass N r hN hr = ((N : ℝ) ^ 2)⁻¹ := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [tileMass, area, smallSquare, largeSquare, partitionSquare, Nat.cast_mul]
  field_simp

/-- The second-moment estimate for the old response matrix of the actual
planar-cutoff comparison, centred at the mean of a single old cell.
The observation box uses the radius `K` of the old cutoff. -/
theorem exists_integral_planarChangedCell_oldAverage_sub_mean_sq_le
    (D : StationaryModel) (hmix : ConditionalLocalMixing D) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ (N r : ℕ) (hN : 0 < N) (hr : 0 < r), Odd N → Odd r →
      ∀ {R L : ℝ} (hRL : R ≤ L) {M K : ℕ}
      (hM : L - 2 ≤ (M : ℝ) + 1) (hK : R - 2 ≤ (K : ℝ) + 1)
      (ν : ℝ) (hν : 0 < ν) (t W : ℝ),
      0 ≤ W → 4 * (r + K + 3) ≤ N * r →
      let Q := smallSquare r hr
      let B (a : Ω) := normalizedCellMatrix4 Q
        ((cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q 0).toFun a) ν hν t
      let mean : Mat := fun i j => ∫ a, B a i j ∂law D
      (∀ i j σ, (∫ ω, B (ω, σ) i j ^ 4 ∂D.π) ≤ W ^ 4) →
      (∫ a, ‖(planarChangedCellTileData hN hr 0 hRL hM a).oldAverage ν hν t - mean‖ ^ 2 ∂law D) ≤
        C * W ^ 2 * (((((r + K + 3 : ℕ) : ℝ)) / (N * (r : ℝ))) ^ η + ((N : ℝ) ^ 4)⁻¹) := by
  obtain ⟨η, C, hη, hC, hav⟩ := exists_integral_radiusCutoff_average_sub_mean_sq_le D hmix
  refine ⟨η, 16 * C, hη, by positivity, ?_⟩
  intro N r hN hr hn hro R L hRL M K hM hK ν hν t W hW hsize Q B mean hfour
  let Z (a : Ω) := (planarChangedCellTileData hN hr 0 hRL hM a).oldAverage ν hν t - mean
  let F (i j : Fin 4) (g : Face Q → ℝ) := normalizedCellMatrix4 Q g ν hν t i j
  have hz (a : Ω) (i j : Fin 4) :
      Z a i j = ((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin N × Fin N,
        F i j ((cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q
          (((k.1.val : ℤ) * r), ((k.2.val : ℤ) * r))).toFun a) - mean i j := by
    simp only [Z, ChangedCellTileData.oldAverage, convexCombination, Matrix.sub_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ChangedCellTileData.oldMatrix,
      planarChangedCell_oldTile_eq hN hr hRL hM hK, tileMass_eq_inv_sq, Finset.mul_sum, F, Q]
  have hi (i j : Fin 4) : Integrable (fun a => Z a i j ^ 2) (law D) := by
    let G := cellData (Iic (R - 2)) M (Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hM))
      (largeSquare N r hN hr) 0
    exact G.integrable_comp (fun g =>
      ((convexCombination Finset.univ (fun _ => tileMass N r hN hr)
        (fun k => normalizedCellMatrix4 Q (restrictTileFace N r hN hr k g) ν hν t)) i j -
        mean i j) ^ 2)
  let J := (((r + K + 3 : ℕ) : ℝ) / (N * (r : ℝ))) ^ η + ((N : ℝ) ^ 4)⁻¹
  have h (i j : Fin 4) : (∫ a, Z a i j ^ 2 ∂law D) ≤ C * W ^ 2 * J := by
    simp_rw [hz]
    exact hav (Iic_subset_Iic.mpr hK) N r hN hr hn hro (F i j) W hW hsize (hfour i j)
  change (∫ a, ‖Z a‖ ^ 2 ∂law D) ≤ 16 * C * W ^ 2 * J
  calc
    _ ≤ ∫ a, ∑ i, ∑ j, Z a i j ^ 2 ∂law D :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j)
        (ae_of_all _ fun a => matrix_norm_sq_le_sum_sq (Z a))
    _ = ∑ i, ∑ j, ∫ a, Z a i j ^ 2 ∂law D := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, C * W ^ 2 * J :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp [Finset.sum_const]; ring

private theorem integral_planarChangedCell_oldAverage_sub_mean_six_le
    (D : StationaryModel) {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1)
    {ν : ℝ} (hν : 0 < ν) (t : ℝ) (mean : Mat) (V : ℝ)
    (h₆ : ∀ q : Fin N × Fin N, (∫ a,
      ‖(planarChangedCellTileData hN hr 0 hRL hM a).oldMatrix ν hν t q - mean‖ ^ 6 ∂law D) ≤ V) :
    (∫ a, ‖(planarChangedCellTileData hN hr 0 hRL hM a).oldAverage ν hν t - mean‖ ^ 6 ∂law D) ≤ V := by
  let Z := planarChangedCellTileData hN hr 0 hRL hM
  let T (a : Ω) (q : Fin N × Fin N) := (Z a).oldMatrix ν hν t q - mean
  let w := tileMass N r hN hr
  have hw : 0 ≤ w := tileMass_nonneg N r hN hr
  have hs : ∑ _q : Fin N × Fin N, w = 1 := Grid.sum_tileMass N r hN hr
  have he (a : Ω) : (Z a).oldAverage ν hν t - mean = ∑ q : Fin N × Fin N, w • T a q := by
    simp only [T, ChangedCellTileData.oldAverage, convexCombination, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hs, one_smul, w]
  have hpoint (a : Ω) : ‖(Z a).oldAverage ν hν t - mean‖ ^ 6 ≤
      ∑ q : Fin N × Fin N, w * ‖T a q‖ ^ 6 := by
    rw [he]
    have h := norm_sum_le (Finset.univ : Finset (Fin N × Fin N)) (fun q => w • T a q)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 6).trans ?_
    simpa only [smul_eq_mul] using
      (convexOn_pow (𝕜 := ℝ) 6).map_sum_le (w := fun _ : Fin N × Fin N => w)
        (t := Finset.univ) (p := fun q => ‖T a q‖) (fun _ _ => hw) hs
        (fun q _ => norm_nonneg (T a q))
  let G := cellData (Iic (R - 2)) M (Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hM))
      (largeSquare N r hN hr) 0
  have hi (q : Fin N × Fin N) : Integrable (fun a => ‖T a q‖ ^ 6) (law D) :=
    G.integrable_comp (fun g =>
      ‖normalizedCellMatrix4 (smallSquare r hr) (restrictTileFace N r hN hr q g) ν hν t - mean‖ ^ 6)
  change (∫ a, ‖(Z a).oldAverage ν hν t - mean‖ ^ 6 ∂law D) ≤ V
  calc
    _ ≤ ∫ a, ∑ q : Fin N × Fin N, w * ‖T a q‖ ^ 6 ∂law D :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
        (integrable_finsetSum _ fun q _ => (hi q).const_mul _)
        (ae_of_all _ hpoint)
    _ = ∑ q : Fin N × Fin N, w * (∫ a, ‖T a q‖ ^ 6 ∂law D) := by
      rw [integral_finsetSum _ (fun q _ => (hi q).const_mul _)]
      simp only [integral_const_mul]
    _ ≤ ∑ _q : Fin N × Fin N, w * V :=
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (h₆ q) hw
    _ = V := by rw [← Finset.sum_mul, hs, one_mul]

/-- The constant competitor bounds the operator norm by the average squared
face height at the old normalization. -/
theorem normalizedCellMatrix4_norm_le_faceMeanSq
    (U : Rect) (g : Face U → ℝ) {ν s t : ℝ} (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (hts : t ^ 2 = s⁻¹) :
    ‖normalizedCellMatrix4 U g ν (by linarith) t‖ ≤ 12 * s + 32 * s⁻¹ * cellFaceMeanSq U g := by
  have hν₀ : 0 < ν := by linarith
  have hs₀ : 0 < s := hν₀.trans_le hνs
  let A := normalizedCellMatrix4 U g ν hν₀ t
  have hti : (t⁻¹) ^ 2 = s := by rw [inv_pow, hts, inv_inv]
  have hdiag (i : Fin 4) : A i i ≤ 3 * s + 8 * s⁻¹ * cellFaceMeanSq U g := by
    let P := datum2Basis (finSumFinEquiv.symm i)
    have hP : ‖P‖ = 1 := datum2Basis.norm_eq_one _
    have hp : ‖WithLp.fst (datumDiagonalScale t P)‖ ^ 2 ≤ s⁻¹ := by
      rw [datumDiagonalScale_fst, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hts]
      apply mul_le_of_le_one_right (inv_nonneg.mpr hs₀.le)
      exact pow_le_one₀ (norm_nonneg _) ((WithLp.norm_fst_le (EuclideanSpace ℝ (Fin 2)) P).trans_eq hP)
    have hq : ‖WithLp.snd (datumDiagonalScale t P)‖ ^ 2 ≤ s := by
      rw [datumDiagonalScale_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hti]
      apply mul_le_of_le_one_right hs₀.le
      exact pow_le_one₀ (norm_nonneg _) ((WithLp.norm_snd_le (EuclideanSpace ℝ (Fin 2)) P).trans_eq hP)
    change inner ℝ P (normalizedCellCoarse U g ν hν₀ t P) ≤ _
    rw [normalizedCellCoarse_inner_self]
    exact cellCoarse_normalized_le_rough U g ν s hν hνs (datumDiagonalScale t P) hp hq
  calc
    ‖A‖ ≤ A.trace := posSemidef_l2_norm_le_trace (normalizedCellMatrix4_posSemidef U g ν hν₀ t)
    _ ≤ ∑ _i : Fin 4, (3 * s + 8 * s⁻¹ * cellFaceMeanSq U g) := Finset.sum_le_sum fun i _ => hdiag i
    _ = _ := by simp; ring

/-- The finite-volume matrix moment uses only the average of the face moments. -/
theorem integral_normalizedCellMatrix4_norm_pow_le_of_faceMoments
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (U : Rect) (G : FiniteRangeMap Ω₀ (Face U → ℝ))
    {ν s t C : ℝ} (hν : 1 ≤ ν) (hνs : ν ≤ s) (hts : t ^ 2 = s⁻¹) (k : ℕ)
    (hmom : ∀ f, (∫ a, G.toFun a f ^ (2 * (k + 1)) ∂μ) ≤ C) :
    (∫ a, ‖normalizedCellMatrix4 U (G.toFun a) ν (by linarith) t‖ ^ (k + 1) ∂μ) ≤
      2 ^ k * ((12 * s) ^ (k + 1) + (32 * s⁻¹) ^ (k + 1) * C) := by
  have hs : 0 < s := by linarith
  let S (g : Face U → ℝ) := (area U)⁻¹ * ∑ f : Face U, g f ^ (2 * (k + 1))
  let K (g : Face U → ℝ) := 2 ^ k * ((12 * s) ^ (k + 1) + (32 * s⁻¹) ^ (k + 1) * S g)
  have hB (g : Face U → ℝ) := normalizedCellMatrix4_norm_le_faceMeanSq U g hν hνs hts
  have hpoint (g : Face U → ℝ) : ‖normalizedCellMatrix4 U g ν (by linarith) t‖ ^ (k + 1) ≤ K g := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hB g) _).trans ?_
    have ha : 0 ≤ 12 * s := by positivity
    have hb : 0 ≤ 32 * s⁻¹ * cellFaceMeanSq U g :=
      mul_nonneg (by positivity) (cellFaceMeanSq_nonneg U g)
    have h := add_pow_le ha hb (k + 1)
    simp only [Nat.add_sub_cancel, mul_pow (32 * s⁻¹) (cellFaceMeanSq U g)] at h
    exact h.trans (by dsimp only [K, S]; gcongr; exact cellFaceMeanSq_pow_le_mean_even U g k)
  have hS : (∫ a, S (G.toFun a) ∂μ) ≤ C := by
    dsimp only [S]
    rw [integral_const_mul, integral_finsetSum _ (fun f _ => G.integrable_comp
      (fun g => g f ^ (2 * (k + 1))))]
    have hcard : (Fintype.card (Face U) : ℝ) = area U := by simp [Face, area, Fintype.card_prod]
    calc
      _ ≤ (area U)⁻¹ * ∑ _f : Face U, C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => hmom f)
          (inv_nonneg.mpr (area_pos U).le)
      _ = C := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← mul_assoc,
          inv_mul_cancel₀ (area_ne_zero U), one_mul]
  calc
    _ ≤ ∫ a, K (G.toFun a) ∂μ := integral_mono
      (G.integrable_comp (fun g => ‖normalizedCellMatrix4 U g ν (by linarith) t‖ ^ (k + 1)))
      (G.integrable_comp K) (fun a => hpoint (G.toFun a))
    _ = 2 ^ k * ((12 * s) ^ (k + 1) + (32 * s⁻¹) ^ (k + 1) * (∫ a, S (G.toFun a) ∂μ)) := by
      dsimp only [K]
      rw [integral_const_mul, integral_add (integrable_const _) ((G.integrable_comp S).const_mul _),
        integral_const_mul]
      simp
    _ ≤ _ := by gcongr


theorem exists_uniform_planarCellMatrix4_norm_pow_le
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Rect) (z : Lattice) (σ : Phase) {K : ℕ} {R ν s t : ℝ}
      (hR : 1 ≤ R) (hK : R - 2 ≤ (K : ℝ) + 1) (hν : 1 ≤ ν) (hνs : ν ≤ s),
      t ^ 2 = s⁻¹ → 1 + Real.log (2 + R) ≤ C₀ * s ^ 2 →
      (∫ ω, ‖normalizedCellMatrix4 U
        ((cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) U z).toFun (ω, σ)) ν
          (by linarith) t‖ ^ (k + 1) ∂D.π) ≤ C * s ^ (k + 1) := by
  obtain ⟨A, B, hA, hB, h⟩ :=
    RealPlanarRadiusCutoff.exists_planarBand_and_cutoff_factorial_bounds D E hcross S hf
  let p := k + 1
  let W := A * B ^ p * ((2 * p).factorial : ℝ)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  refine ⟨2 ^ k * ((12 : ℝ) ^ p + 32 ^ p * W * C₀ ^ p), by positivity, ?_⟩
  intro U z σ K R ν s t hR hK hν hνs hts hlog
  have hs : 0 < s := by linarith
  let G := (cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) U z).comp
    (fun ω : Environment => (ω, σ)) (measurable_id.prodMk measurable_const)
  have hmoment (f : Face U) :
      (∫ ω, G.toFun ω f ^ (2 * p) ∂D.π) ≤ W * (1 + Real.log (2 + R)) ^ p := by
    let x : Lattice := z + ((f.1.val : ℤ), (f.2.val : ℤ)) - phaseAnchor σ
    change (∫ ω,
      SquareIce.ComponentBandBridge.RealRadiusCutoff.value (Iic (R - 2)) K x
        (translate (phaseAnchor σ) ω) ^ (2 * p) ∂D.π) ≤ _
    simp only [RealRadiusCutoff.value, ← RealPlanarRadiusCutoff.cylinder_Iic_eq_dual]
    have ht := MeasurePreserving.integral_comp' (f := translateEquiv (phaseAnchor σ))
      (D.stationary (phaseAnchor σ)) (fun ω =>
        RealPlanarRadiusCutoff.cylinder (Iic R) (RealRadiusCutoff.candidates K x) x ω ^ (2 * p))
    refine ht.trans_le ?_
    calc
      _ ≤ A * (B * (1 + Real.log (2 + R))) ^ p * ((2 * p).factorial : ℝ) := by
        simpa only [BandMoments.abs_pow_two_mul] using
          (h p (by dsimp only [p]; omega)).2 R hR K hK x
      _ = _ := by
        rw [mul_pow]
        dsimp only [W]
        ring
  have hB₀ : 0 ≤ 1 + Real.log (2 + R) := by
    linarith [Real.log_nonneg (by linarith : 1 ≤ 2 + R)]
  have hface (f : Face U) : (∫ ω, G.toFun ω f ^ (2 * p) ∂D.π) ≤ W * (C₀ * s ^ 2) ^ p :=
    (hmoment f).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB₀ hlog _) hW)
  calc
    _ ≤ 2 ^ k * ((12 * s) ^ p + (32 * s⁻¹) ^ p * (W * (C₀ * s ^ 2) ^ p)) :=
      integral_normalizedCellMatrix4_norm_pow_le_of_faceMoments D.π U G hν hνs hts k hface
    _ = _ := by
      have hs' : (s⁻¹) ^ p * (s ^ 2) ^ p = s ^ p := by
        rw [← mul_pow, pow_two, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      rw [mul_pow (12 : ℝ), mul_pow (32 : ℝ), mul_pow C₀]
      calc
        _ = 2 ^ k * (12 ^ p * s ^ p + 32 ^ p * W * C₀ ^ p * ((s⁻¹) ^ p * (s ^ 2) ^ p)) := by ring
        _ = _ := by rw [hs']; ring


theorem abs_matrix_entry_le_norm (A : Mat) (i j : Fin 4) : |A i j| ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ (Fin 4) := PiLp.single 2 j (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let T := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) A
  have ht : ‖T e‖ ≤ ‖A‖ := by
    simpa only [T, he, mul_one, Matrix.l2_opNorm_toEuclideanCLM] using T.le_opNorm e
  have hi : (T e).ofLp i = A i j := by
    simp [T, e, PiLp.ofLp_single]
  simpa only [hi, Real.norm_eq_abs] using (PiLp.norm_apply_le (T e) i).trans ht

/-- The spatial averaging exponent depends on the old-cell mixing estimate. -/
def planarCellAveragingExponent (D : StationaryModel) (hmix : ConditionalLocalMixing D) : ℝ :=
  (exists_integral_planarChangedCell_oldAverage_sub_mean_sq_le D hmix).choose

theorem planarCellAveragingExponent_pos (D : StationaryModel) (hmix : ConditionalLocalMixing D) :
    0 < planarCellAveragingExponent D hmix := by
  obtain ⟨_, hη, _, _⟩ := (exists_integral_planarChangedCell_oldAverage_sub_mean_sq_le D hmix).choose_spec
  exact hη

/-- Fourth moments of the old matrix average at the scales in the short
comparison. The old expected matrix has norm at most two. -/
theorem exists_integral_planarChangedCell_oldAverage_fourth_le_of_scales
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (hmix : ConditionalLocalMixing D) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      let η := planarCellAveragingExponent D hmix
      ∀ (N r : ℕ) (hN : 0 < N) (hr : 0 < r), Odd N → Odd r →
      ∀ {R L : ℝ} (hR : 1 ≤ R) (hRL : R ≤ L) {M K : ℕ}
      (hM : L - 2 ≤ (M : ℝ) + 1) (hK : R - 2 ≤ (K : ℝ) + 1)
      {ν s t a : ℝ} (hν : 1 ≤ ν) (hνs : ν ≤ s), t ^ 2 = s⁻¹ →
      1 + Real.log (2 + R) ≤ C₀ * s ^ 2 →
      4 * (r + K + 3) ≤ N * r →
      ((r + K + 3 : ℕ) : ℝ) / r ≤ 10 * s ^ a →
      s ^ (max (a + 808 / η) (808 / 4)) ≤ (N : ℝ) →
      let Q := smallSquare r hr
      let B (b : Ω) := normalizedCellMatrix4 Q
        ((cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q 0).toFun b) ν (by linarith) t
      let mean : Mat := fun i j => ∫ b, B b i j ∂law D
      ‖mean‖ ≤ 2 →
      (∫ b, ‖(planarChangedCellTileData hN hr 0 hRL hM b).oldAverage ν (by linarith) t - mean‖ ^ 4 ∂law D) ≤
        C * s⁻¹ ^ 400 := by
  let η := planarCellAveragingExponent D hmix
  obtain ⟨C₂, hη, hC₂, h₂⟩ :=
    (exists_integral_planarChangedCell_oldAverage_sub_mean_sq_le D hmix).choose_spec
  obtain ⟨C₄, hC₄, hfour⟩ := exists_uniform_planarCellMatrix4_norm_pow_le D E hcross S hf 3 hC₀
  obtain ⟨C₆, hC₆, hsix⟩ := exists_uniform_planarCellMatrix4_norm_pow_le D E hcross S hf 5 hC₀
  let W := max 1 C₄
  let V := 32 * (C₆ + 64)
  have hW : 1 ≤ W := le_max_left _ _
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hV : 0 < V := by dsimp only [V]; positivity
  refine ⟨Real.sqrt (C₂ * W ^ 2 * ((10 : ℝ) ^ η + 1) * V), by positivity, ?_⟩
  intro _ N r hN hr hn hro R L hR hRL M K hM hK ν s t a hν hνs hts hlog hsize hsmall hlarge Q B mean hmean
  have hν₀ : 0 < ν := by linarith
  have hs : 1 ≤ s := hν.trans hνs
  have hr₀ : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let T : ℝ := ((r + K + 3 : ℕ) : ℝ)
  have hT : 0 < T := by
    change (0 : ℝ) < ((r + K + 3 : ℕ) : ℝ)
    exact_mod_cast (show 0 < r + K + 3 by omega)
  have hfour' (i j : Fin 4) (σ : Phase) : (∫ ω, B (ω, σ) i j ^ 4 ∂D.π) ≤ (W * s) ^ 4 := by
    have hh : (∫ ω, ‖B (ω, σ)‖ ^ 4 ∂D.π) ≤ C₄ * s ^ 4 :=
      hfour Q 0 σ hR hK hν hνs hts hlog
    have hi : Integrable (fun ω => ‖B (ω, σ)‖ ^ 4) D.π := by
      let F := cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q 0
      exact (memLp_phase_section D (F.memLp_comp 1 (fun g =>
        ‖normalizedCellMatrix4 Q g ν hν₀ t‖ ^ 4)) σ).integrable (by norm_num)
    calc
      _ ≤ ∫ ω, ‖B (ω, σ)‖ ^ 4 ∂D.π :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) hi (ae_of_all _ fun ω => by
          have h := pow_le_pow_left₀ (abs_nonneg _) (abs_matrix_entry_le_norm (B (ω, σ)) i j) 4
          simpa only [show (4 : ℕ) = 2 * 2 by rfl, BandMoments.abs_pow_two_mul] using h)
      _ ≤ C₄ * s ^ 4 := hh
      _ ≤ (W * s) ^ 4 := by
        rw [mul_pow]
        have hW₄ : W ≤ W ^ 4 := le_self_pow₀ hW (by norm_num)
        exact mul_le_mul_of_nonneg_right ((le_max_right 1 C₄).trans hW₄) (by positivity)
  let Z := planarChangedCellTileData hN hr 0 hRL hM
  let X (b : Ω) : ℝ := ‖(Z b).oldAverage ν hν₀ t - mean‖
  have hsecond : (∫ b, X b ^ 2 ∂law D) ≤ C₂ * (W * s) ^ 2 *
      ((T / (N * (r : ℝ))) ^ η + ((N : ℝ) ^ 4)⁻¹) :=
    h₂ N r hN hr hn hro hRL hM hK ν hν₀ t (W * s) (by positivity) hsize hfour'
  have h6 (q : Fin N × Fin N) :
      (∫ b, ‖(Z b).oldMatrix ν hν₀ t q - mean‖ ^ 6 ∂law D) ≤ V * s ^ 6 := by
    let F := cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q (tilePosition r q)
    let Bq (b : Ω) := normalizedCellMatrix4 Q (F.toFun b) ν hν₀ t
    have he (b : Ω) : (Z b).oldMatrix ν hν₀ t q = Bq b := by
      dsimp only [ChangedCellTileData.oldMatrix, Z, Bq, F, tilePosition]
      rw [planarChangedCell_oldTile_eq hN hr hRL hM hK b q]
    simp_rw [he]
    have hi : Integrable (fun b => ‖Bq b‖ ^ 6) (law D) :=
      F.integrable_comp (fun g => ‖normalizedCellMatrix4 Q g ν hν₀ t‖ ^ 6)
    have hBq : (∫ b, ‖Bq b‖ ^ 6 ∂law D) ≤ C₆ * s ^ 6 := by
      rw [integral_prod_symm _ hi]
      calc
        _ ≤ ∫ _ : Phase, C₆ * s ^ 6 ∂phaseLaw :=
          integral_mono hi.integral_prod_right (integrable_const _) (fun σ =>
            hsix Q (tilePosition r q) σ hR hK hν hνs hts hlog)
        _ = _ := by simp
    have hμ : ‖mean‖ ^ 6 ≤ 64 * s ^ 6 := by
      calc
        _ ≤ (2 : ℝ)^6 := pow_le_pow_left₀ (norm_nonneg _) hmean 6
        _ ≤ 64 * s ^ 6 := by
          norm_num1
          exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hs)
    calc
      _ ≤ ∫ b, 32 * (‖Bq b‖ ^ 6 + ‖mean‖ ^ 6) ∂law D := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
          ((hi.add (integrable_const _)).const_mul _)
        exact ae_of_all _ fun b =>
          (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 6).trans (by
            have h := add_pow_le (norm_nonneg (Bq b)) (norm_nonneg mean) 6
            norm_num at h
            exact h)
      _ = 32 * ((∫ b, ‖Bq b‖ ^ 6 ∂law D) + ‖mean‖ ^ 6) := by
        rw [integral_const_mul, integral_add hi (integrable_const _)]
        simp
      _ ≤ 32 * (C₆ * s ^ 6 + 64 * s ^ 6) :=
        mul_le_mul_of_nonneg_left (add_le_add hBq hμ) (by positivity)
      _ = _ := by dsimp only [V]; ring
  let G := cellData (Iic (R - 2)) M (Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hM))
      (largeSquare N r hN hr) 0
  have hX : MemLp X 6 (law D) := G.memLp_comp 6 (fun g =>
    ‖convexCombination Finset.univ (fun _ => tileMass N r hN hr)
        (fun q => normalizedCellMatrix4 Q (restrictTileFace N r hN hr q g) ν hν₀ t) - mean‖)
  have hnorm (b : Ω) : ‖X b‖ = X b := Real.norm_of_nonneg (norm_nonneg _)
  have hδ : (r : ℝ) / (N * (r : ℝ)) = (N : ℝ)⁻¹ := by field_simp
  have hsecond' : (∫ b, ‖X b‖ ^ 2 ∂law D) ≤ (C₂ * W ^ 2) * s ^ 2 *
      ((T / (N * (r : ℝ))) ^ η + ((r : ℝ) / (N * (r : ℝ))) ^ (4 : ℝ)) := by
    simpa only [hnorm, hδ, Real.rpow_ofNat, inv_pow, mul_assoc, mul_pow] using hsecond
  have hL : 0 < (N : ℝ) * r := mul_pos hN₀ hr₀
  have hLr : ((N : ℝ) * r) / r = (N : ℝ) := mul_div_cancel_right₀ _ hr₀.ne'
  have hlarge' : s ^ max (a + (8 * 100 + 8) / η) ((8 * 100 + 8) / 4) ≤
      ((N : ℝ) * r) / r := by
    rw [hLr]
    norm_num1 at hlarge ⊢
    exact hlarge
  have h6' : (∫ b, ‖X b‖ ^ 6 ∂law D) ≤ V * s ^ 6 := by
    simp only [hnorm, X]
    exact integral_planarChangedCell_oldAverage_sub_mean_six_le D hN hr hRL hM hν₀ t mean _ h6
  have hfinal := integral_cellAverage_norm_four_le (η := η) hX hs hr₀ hT hL hη
    (mul_nonneg hC₂.le (sq_nonneg W)) hV.le hsmall hlarge' hsecond' h6'
  rw [show (-4 * 100 : ℝ) = -((400 : ℕ) : ℝ) by norm_num, Real.rpow_neg (zero_lt_one.trans_le hs).le,
    Real.rpow_natCast, ← inv_pow] at hfinal
  simpa only [hnorm, X, Z, η, planarCellAveragingExponent] using hfinal

/-- The residual bound for the actual planar comparison follows from the
cutoff and matrix moment estimates at the short-comparison scales. -/
theorem exists_integral_planarChangedCell_residualError_sq_le_of_scales
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {C₀ C₁ C₂ C₃ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N r : ℕ) (hN : 0 < N) (hr : 0 < r) (z : Lattice) {R L : ℝ}, 1 ≤ R → ∀ (hRL : R ≤ L)
      {M K : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1) (hK : R - 2 ≤ (K : ℝ) + 1)
      {ν s t a : ℝ} (hν : 1 ≤ ν), ν ≤ s → Real.exp 1 ≤ s → t ^ 2 = s⁻¹ →
      1 + Real.log (2 + R) ≤ C₀ * s ^ 2 →
      4 ≤ (r : ℝ) → (r : ℝ) ≤ R / 16 →
      (BandMoments.bandJ R L : ℝ) ≤ C₁ * Real.log s →
      9 + Real.logb 2 (2 + (N : ℝ) ^ 2) ≤ C₂ * Real.log s →
      17 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ C₃ * s ^ 2 →
      (r : ℝ) / R ≤ 10 * s ^ (-a) → 3296 ≤ a * S.beta →
      (∫ b, (planarChangedCellTileData hN hr z hRL hM b).residualError (s := s)
        (by linarith : 0 < ν) t ^ 2 ∂law D) ≤ C * s⁻¹ ^ 198 := by
  obtain ⟨A, hA, h₈⟩ := exists_integral_planarChangedCell_oscillation_pow_le_of_scales
    S E hcross hS hf 8 (by norm_num) hC₁ hC₃
  obtain ⟨B, hB, h₁₆⟩ := exists_integral_planarChangedCell_oscillation_pow_le_of_scales
    S E hcross hS hf 16 (by norm_num) hC₁ hC₃
  obtain ⟨C, hC, hcorner⟩ := exists_integral_planarChangedCell_cutoffHeight_pow_le_of_scales
    S E hcross hS hf 8 (by norm_num) hC₁ hC₂
  obtain ⟨D₀, hD₀, hmatrix⟩ := exists_uniform_planarCellMatrix4_norm_pow_le D E hcross hS hf 3 hC₀
  let Cδ := max A B
  let CH := C * 2 ^ 24
  have hCδ : 0 < Cδ := hA.trans_le (le_max_left _ _)
  have hCH : 0 < CH := by dsimp only [CH]; positivity
  refine ⟨24 ^ 2 * (Real.sqrt (Real.sqrt (256 * Cδ) * Real.sqrt (128 * (1 + CH))) *
    Real.sqrt D₀), by positivity, ?_⟩
  intro N r hN hr z R L hR hRL M K hM hK ν s t a hν hνs hs hts hlog hr₄ hrR hJ hNgrid hrgrid hratio hβ
  have hν₀ : 0 < ν := by linarith
  have hs₁ : 1 ≤ s := hν.trans hνs
  have hs₀ : 0 < s := zero_lt_one.trans_le hs₁
  let Q := smallSquare r hr
  let Z := planarChangedCellTileData hN hr 0 hRL hM
  have hJ' : (BandMoments.bandJ R L : ℝ) ≤ C₁ * s :=
    hJ.trans (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hs₀).trans (by linarith)) hC₁.le)
  have h8 (q : Fin N × Fin N) : (∫ b, (Z b).oscillation q ^ 8 ∂law D) ≤ Cδ * s⁻¹ ^ 800 := by
    have hh := h₈ hN hr 0 q hR hRL hM hs₁ hr₄ hrR hJ' (by norm_num1; linarith only [hrgrid])
      hratio (by norm_num1; linarith only [hβ])
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity))
  have h16 (q : Fin N × Fin N) : (∫ b, (Z b).oscillation q ^ 16 ∂law D) ≤ Cδ * s⁻¹ ^ 1600 := by
    have hh := h₁₆ hN hr 0 q hR hRL hM hs₁ hr₄ hrR hJ' (by norm_num1; linarith only [hrgrid])
      hratio (by norm_num1; linarith only [hβ])
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right A B) (by positivity))
  have hH : (∫ b, (Z b).cutoffHeight ^ 16 ∂law D) ≤ CH * s ^ 16 :=
    (hcorner hN hr 0 hR hRL hM hs hJ (by norm_num1; linarith only [hNgrid])).2
  have hU (q : Fin N × Fin N) : MemLp (fun b => ‖(Z b).oldMatrix ν hν₀ t q‖) 4 (law D) := by
    simp_rw [Z, ChangedCellTileData.oldMatrix, planarChangedCell_oldTile_eq hN hr hRL hM hK]
    exact (cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q (tilePosition r q)).memLp_comp 4
      (fun g => ‖normalizedCellMatrix4 Q g ν hν₀ t‖)
  have hUmom (q : Fin N × Fin N) : (∫ b, ‖(Z b).oldMatrix ν hν₀ t q‖ ^ 4 ∂law D) ≤ D₀ * s ^ 4 := by
    simp_rw [Z, ChangedCellTileData.oldMatrix, planarChangedCell_oldTile_eq hN hr hRL hM hK]
    let F := cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q (tilePosition r q)
    let X (b : Ω) := ‖normalizedCellMatrix4 Q (F.toFun b) ν hν₀ t‖ ^ 4
    have hXi : Integrable X (law D) :=
      F.integrable_comp (fun g => ‖normalizedCellMatrix4 Q g ν hν₀ t‖ ^ 4)
    change (∫ b, X b ∂law D) ≤ _
    rw [integral_prod_symm _ hXi]
    calc
      _ ≤ ∫ _ : Phase, D₀ * s ^ 4 ∂phaseLaw :=
        integral_mono hXi.integral_prod_right (integrable_const _) (fun σ =>
          hmatrix Q (tilePosition r q) σ hR hK hν hνs hts hlog)
      _ = _ := by simp
  refine (integral_planarChangedCellTileData_eq_origin hN hr D z hRL hM
    (fun X => X.residualError (s := s) hν₀ t ^ 2)).trans_le ?_
  exact CelnewGoodEvent.integral_residualError_sq_le_of_cutoff_moments (law D) Z hν hs₁ t
    hCδ.le hD₀.le (fun q => memLp_planarChangedCell_oscillation hN hr D 0 q hRL hM 16)
    (memLp_planarChangedCell_cutoffHeight hN hr D 0 hRL hM 16) hU h8 h16 hH hUmom

/-- The good-event probability for a finite family of translated planar cells.
The height cap is taken from the larger planar cell. -/
theorem exists_measureReal_planarChangedCell_good_compl_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (hmix : ConditionalLocalMixing D)
    {C₀ C₁ C₂ C₃ C₄ K₀ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hC₃ : 0 < C₃) (hC₄ : 0 ≤ C₄) (hK₀ : 0 ≤ K₀) :
    ∃ CH C : ℝ, 0 < CH ∧ 0 < C ∧
      let η := planarCellAveragingExponent D hmix
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → Lattice) (z₀ : Lattice)
      (N N₀ r : ℕ) (hN : 0 < N) (hN₀ : 0 < N₀) (hr : 0 < r), Odd N → Odd r →
      ∀ {R L : ℝ}, 1 ≤ R → ∀ (hRL : R ≤ L) {M K : ℕ}
      (hM : L - 2 ≤ (M : ℝ) + 1) (hK : R - 2 ≤ (K : ℝ) + 1)
      {ν s t a b d : ℝ} (hν : 1 ≤ ν), ν ≤ s → Real.exp 1 ≤ s → t ^ 2 = s⁻¹ →
      0 ≤ d → d ≤ 1 / 4 →
      1 + Real.log (2 + R) ≤ C₀ * s ^ 2 →
      4 ≤ (r : ℝ) → (r : ℝ) ≤ R / 16 →
      (BandMoments.bandJ R L : ℝ) ≤ C₁ * Real.log s →
      9 + Real.logb 2 (2 + (N : ℝ) ^ 2) ≤ C₂ * Real.log s →
      17 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ C₃ * s ^ 2 →
      Real.logb 2 (2 + (N₀ : ℝ) ^ 2) ≤ C₄ * Real.log s →
      (r : ℝ) / R ≤ 10 * s ^ (-a) → 3296 ≤ a * S.beta →
      4 * (r + K + 3) ≤ N * r →
      ((r + K + 3 : ℕ) : ℝ) / r ≤ 10 * s ^ b →
      s ^ (max (b + 808 / η) (808 / 4)) ≤ (N : ℝ) →
      (Fintype.card ι : ℝ) ≤ K₀ * s ^ 46 → 58 ≤ Real.log 2 * Real.log s →
      let Q := smallSquare r hr
      let B (ω : Ω) := normalizedCellMatrix4 Q
        ((cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q 0).toFun ω) ν (by linarith) t
      (fun i j => ∫ ω, B ω i j ∂law D) = CelnewGoodEvent.celnewMeanMatrix d →
      let Z (i : ι) := planarChangedCellTileData hN hr (z i) hRL hM
      let H (ω : Ω) := (planarChangedCellTileData hN₀ hr z₀ hRL hM ω).cutoffHeight
      let G := CelnewGoodEvent.celnewGoodEvent (s := s) Z H ν (by linarith) t
        (CelnewGoodEvent.celnewMeanMatrix d) (CH * (Real.log s) ^ 3)
      MeasurableSet G ∧ (law D).real Gᶜ ≤ C * s⁻¹ ^ 12 := by
  obtain ⟨CA, hCA, hA⟩ :=
    exists_integral_planarChangedCell_oldAverage_fourth_le_of_scales D E hcross hS hf hmix hC₀
  obtain ⟨CE, hCE, hE⟩ := exists_integral_planarChangedCell_residualError_sq_le_of_scales
    S E hcross hS hf hC₀ hC₁ hC₂ hC₃
  obtain ⟨A, B₀, hA₀, hB₀, hM₀⟩ := exists_planarChangedCell_moment_bounds S E hcross hS hf
  have hB₀' : 0 < B₀ := zero_lt_one.trans_le hB₀
  let W := 16 * (B₀ * C₁)
  let CH := Real.sqrt (2 * W) * (3 + C₄)
  have hW : 0 < W := by dsimp only [W]; positivity
  have hCH : 0 < CH := by dsimp only [CH]; positivity
  refine ⟨CH, 1 + A + K₀ * (256 * CA + 16 * CE), hCH, by positivity, ?_⟩
  intro _ ι _ _ z z₀ N N₀ r hN hN₀ hr hn hro R L hR hRL M K hM hK ν s t a b d hν hνs hs
    hts hd hd₁ hlog hr₄ hrR hJ hNgrid hrgrid hN₀grid hratio hβ hsize hobs hlarge hcount hc Q B hmean Z H G
  have hs₁ : 1 ≤ s := hν.trans hνs
  have hν₀ : 0 < ν := by linarith
  let mean := CelnewGoodEvent.celnewMeanMatrix d
  have hHtail : (law D).real {ω | CH * (Real.log s) ^ 3 < H ω} ≤
      (1 + A) * Real.exp (-Real.log 2 * (Real.log s) ^ 2) := by
    have hB : 0 < 16 * (B₀ * (BandMoments.bandJ R L : ℝ)) := by
      have hJ₀ : 0 < BandMoments.bandJ R L := by unfold BandMoments.bandJ; omega
      positivity
    have hW' : 16 * (B₀ * (BandMoments.bandJ R L : ℝ)) ≤ W * Real.log s := by
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ hB₀'.le)
        (by norm_num : (0 : ℝ) ≤ 16)
      exact hh.trans_eq (by dsimp only [W]; ring)
    exact measureReal_planarChangedCell_cutoffHeight_log_tail hN₀ hr D z₀ hRL hM hs
      (by positivity) hB hW.le hC₄ hW' hN₀grid
      (fun p hp => (hM₀ hN₀ hr z₀ hR hRL hM p hp).1)
  have hμmean : ‖mean‖ ≤ 2 := by
    calc
      ‖mean‖ = ‖(mean - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖mean - 1‖ + ‖(1 : Mat)‖ := norm_add_le _ _
      _ ≤ 2 := by
        rw [norm_one]
        linarith [CelnewGoodEvent.celnewMeanMatrix_norm_sub_one_le hd]
  have hAi (i : ι) : Integrable (fun ω => ‖(Z i ω).oldAverage ν hν₀ t - mean‖ ^ 4) (law D) :=
    (planarChangedCellObservable hN hr (z i) hRL hM
      (fun g => ‖g.oldAverage ν hν₀ t - mean‖ ^ 4)).integrable_comp id
  have hEi (i : ι) : Integrable (fun ω => (Z i ω).residualError (s := s) hν₀ t ^ 2) (law D) :=
    (planarChangedCellObservable hN hr (z i) hRL hM
      (fun g => g.residualError (s := s) hν₀ t ^ 2)).integrable_comp id
  have hAm (i : ι) : (∫ ω, ‖(Z i ω).oldAverage ν hν₀ t - mean‖ ^ 4 ∂law D) ≤ CA * s⁻¹ ^ 400 := by
    refine (integral_planarChangedCellTileData_eq_origin hN hr D (z i) hRL hM
      (fun g => ‖g.oldAverage ν hν₀ t - mean‖ ^ 4)).trans_le ?_
    have hmean' : ‖(show Mat from fun i j => ∫ ω, B ω i j ∂law D)‖ ≤ 2 := by
      rw [hmean]
      exact hμmean
    have hh := hA N r hN hr hn hro hR hRL hM hK hν hνs hts hlog hsize hobs hlarge hmean'
    change (∫ ω, ‖(planarChangedCellTileData hN hr 0 hRL hM ω).oldAverage ν hν₀ t -
      (show Mat from fun i j => ∫ v, B v i j ∂law D)‖ ^ 4 ∂law D) ≤ CA * s⁻¹ ^ 400 at hh
    rw [hmean] at hh
    exact hh
  have hEm (i : ι) : (∫ ω, (Z i ω).residualError (s := s) hν₀ t ^ 2 ∂law D) ≤ CE * s⁻¹ ^ 198 :=
    hE N r hN hr (z i) hR hRL hM hK hν hνs hs hts hlog hr₄ hrR hJ hNgrid hrgrid hratio hβ
  refine ⟨?_, CelnewGoodEvent.measureReal_good_compl_le_const_inv_pow_twelve Z H (law D) hν₀ hs₁ t
    mean (by positivity) hCA.le hCE.le hK₀ hcount hc hHtail hAi hAm hEi hEm⟩
  apply CelnewGoodEvent.measurableSet_celnewGoodEvent
  · exact (planarChangedCellObservable hN₀ hr z₀ hRL hM ChangedCellTileData.cutoffHeight).measurable_toFun
  · intro i
    exact (planarChangedCellObservable hN hr (z i) hRL hM
      (fun F => ‖F.oldAverage ν hν₀ t - mean‖)).measurable_toFun
  · intro i
    exact (planarChangedCellObservable hN hr (z i) hRL hM
      (fun F => F.residualError (s := s) hν₀ t)).measurable_toFun

/-- On the simultaneous good event, every square of an aligned decomposition
has the normalized response bound required by the fixed-cutoff contraction. -/
theorem planar_nested_goodEvent_matrix_le_four
    {P N r : ℕ} [NeZero P] (hN : 0 < N) (hr : 0 < r) (z₀ : Lattice)
    {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1)
    {ν s t d Hcap : ℝ} (hν : 0 < ν) (hs : 0 < s) (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1 / 4) (hscale : Hcap / s + Hcap ^ 2 / s ^ 2 ≤ 1 / 1000) :
    let hP := Nat.pos_of_ne_zero (NeZero.ne P)
    let Z (j : Fin P × Fin P) := planarChangedCellTileData hN hr
      (z₀ + (((j.1.val : ℤ) * (N * r : ℕ)), ((j.2.val : ℤ) * (N * r : ℕ)))) hRL hM
    let H (ω : Ω) := (planarChangedCellTileData (Nat.mul_pos hP hN) hr z₀ hRL hM ω).cutoffHeight
    ∀ {ω : Ω},
      ω ∈ CelnewGoodEvent.celnewGoodEvent (s := s) Z H ν hν t
        (CelnewGoodEvent.celnewMeanMatrix d) Hcap →
      ∀ j : Fin P × Fin P, ((4 : Mat) - normalizedCellMatrix4 (largeSquare N r hN hr)
        (Z j ω).newField ν hν t).PosSemidef := by
  intro hP Z H ω hω j
  exact CelnewGoodEvent.normalizedCellMatrix4_le_four_of_mem_good Z H hν hs ht hts hd hd₁ hscale
    (fun v i => planarChangedCell_cutoffHeight_le_of_nested hN hr hP z₀ i hRL hM v) hω j

end
end SquareIce.FiniteCell.ShortInterval
