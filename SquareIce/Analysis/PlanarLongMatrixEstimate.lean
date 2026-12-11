import SquareIce.Analysis.PlanarLongInsertionExpectation

/-! # The long interval comparison with explicit insertion errors -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set InnerProductSpace
open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume StationaryCellTrial PhaseAugmented PhaseAugmented.StreamResolvent
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion
open SquareIce.Analysis.RealPlanarRadiusSpectral SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport
open SquareIce.ComponentBandBridge.RealRadiusCutoff

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable {N r : ℕ} {hN : 0 < N} {hr : 0 < r}

/-- The full increment restricted to the faces of the large square equals
the difference of the two planar cutoff fields used for insertion. -/
theorem ae_dyadicInterval_eq_changedCell (D : StationaryModel)
    {n l : ℕ} (hnl : n ≤ l) (hN : 0 < N) (hr : 0 < r) :
    let R : ℝ := 2 ^ n
    let L : ℝ := 2 ^ l
    let hRL : R ≤ L := pow_le_pow_right₀ (by norm_num) hnl
    let M := ⌈L⌉₊
    let hM : L - 2 ≤ (M : ℝ) + 1 := by dsimp only [M]; linarith [Nat.le_ceil L]
    let T := planarChangedCellTileData hN hr 0 hRL hM
    stationaryFaceRestriction D (largeSquare N r hN hr) (dyadicInterval D n l) =ᵐ[law D]
      fun ω => (T ω).newField - (T ω).oldField := by
  intro R L hRL M hM T
  filter_upwards [ae_stationaryFaceRestriction_dyadicInterval D (largeSquare N r hN hr) n l] with ω hω
  rw [hω]
  funext f
  simp only [T, planarChangedCellTileData, cellData, Pi.sub_apply, zero_add]
  simpa only [ComponentBandBridge.RealPlanarRadiusCutoff.phaseField_apply_eq_cylinder,
    ComponentBandBridge.RealPlanarRadiusCutoff.cylinder_Iic_eq_dual,
    phaseField, phaseValue, value] using
      (ComponentBandBridge.RealPlanarRadiusCutoff.phaseField_Ioc_eq_sub_Iic
        hRL hM ω.2 ω.1 (f.1.val, f.2.val))

private theorem datumConstant_first (U : Rect) :
    datumConstant U (EuclideanSpace.single 0 (1 : ℝ)) = constantField U ![1,0] := by
  change constantField U _ = _
  congr 1
  funext i
  fin_cases i <;> simp

private theorem pure_primal_admissible (U : Rect) (s : ℝ) (w : ℕ) (u : Lattice → ℝ) :
    let t := (Real.sqrt s)⁻¹
    let X := datumDiagonalScale t (datum2Basis (finSumFinEquiv.symm 0))
    macroPrimalDefect U X (t • constantField U ![1, 0]) ∈ potZero U ∧
    macroDualDefect U X (t • smoothCutoffCurl U w u) ∈ solZero U := by
  intro t X
  have he : finSumFinEquiv.symm (0 : Fin (2 + 2)) = Sum.inl (0 : Fin 2) := rfl
  simp only [X, he, datum2Basis_inl, macroPrimalDefect, macroDualDefect, datumDiagonalScale_fst,
    datumDiagonalScale_snd, withLp_fst_pair, withLp_snd_pair, map_smul, datumConstant_first,
    sub_self, smul_zero, map_zero, sub_zero]
  exact ⟨Submodule.zero_mem _, (solZero U).smul_mem t (smoothCutoffCurl_mem_solZero U w u)⟩

private theorem pure_flux_admissible (U : Rect) (s : ℝ) (w : ℕ) (v : Lattice → ℝ) :
    let t := (Real.sqrt s)⁻¹
    let X := datumDiagonalScale t (datum2Basis (finSumFinEquiv.symm 2))
    macroPrimalDefect U X (t • (s⁻¹ • smoothCutoffGradient U w v)) ∈ potZero U ∧
    macroDualDefect U X (Real.sqrt s • constantField U ![1, 0]) ∈ solZero U := by
  intro t X
  have he : finSumFinEquiv.symm (2 : Fin (2 + 2)) = Sum.inr (0 : Fin 2) := rfl
  simp only [X, he, datum2Basis_inr, macroPrimalDefect, macroDualDefect, datumDiagonalScale_fst,
    datumDiagonalScale_snd, withLp_fst_pair, withLp_snd_pair, map_smul, datumConstant_first,
    sub_self, smul_zero, map_zero, sub_zero, t, inv_inv]
  exact ⟨(potZero U).smul_mem _ ((potZero U).smul_mem _ (smoothCutoffGradient_mem_potZero U w v)),
    Submodule.zero_mem _⟩

/-- The total signed error remaining after averaging the global residual.
The reference matrix is the normalized mean at the old cutoff. -/
def planarInsertionError {W : ℕ} (D : StationaryModel) (hW : 0 < W) (hN : 0 < N) (hr : 0 < r)
    {n l : ℕ} (hnl : n ≤ l) {ν : ℝ} (hν : 0 < ν) (s d : ℝ)
    (F J : Ω → EdgeField (largeSquare (W * N) r (Nat.mul_pos hW hN) hr)) : ℝ :=
  let U := largeSquare (W * N) r (Nat.mul_pos hW hN) hr
  let R : ℝ := 2 ^ n
  let L : ℝ := 2 ^ l
  let hRL : R ≤ L := pow_le_pow_right₀ (by norm_num) hnl
  let M := ⌈L⌉₊
  let hM : L - 2 ≤ (M : ℝ) + 1 := by dsimp only [M]; linarith [Nat.le_ceil L]
  let T := planarChangedCellTileData (Nat.mul_pos hW hN) hr 0 hRL hM
  let Y (ω : Ω) := J ω - streamOperator U ((T ω).newField - (T ω).oldField) (F ω)
  let B := Matrix.diagonal ![1 + d / 2, 1 + d / 2, 1, 1]
  ∫ ω, insertionRemainder (T ω) ν hν s (s ^ 2)⁻¹ B
    (fun q => blockMeanDatum W N r hW hN hr (F ω) (Y ω) (enclosingTile q)) (F ω) (J ω) ∂law D

private theorem mean_entry_le {W : ℕ} (hW : 0 < W) (hN : 0 < N) (hr : 0 < r)
    (D : StationaryModel) {n l : ℕ}
    (hnl : n ≤ l) {ν s d : ℝ} (hν : 0 < ν) (hs : 0 < s) (hd : 0 ≤ d)
    (i : Fin 4) {F J : Ω → EdgeField (largeSquare (W * N) r (Nat.mul_pos hW hN) hr)}
    (hF : MemLp F 2 (law D)) (hJ : MemLp J 2 (law D)) :
    let U := largeSquare (W * N) r (Nat.mul_pos hW hN) hr
    let L : ℝ := 2 ^ l
    let G := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) U 0
    let t := (Real.sqrt s)⁻¹
    let X := datumDiagonalScale t (datum2Basis (finSumFinEquiv.symm i))
    let g := stationaryFaceRestriction D U (dyadicInterval D n l)
    (∀ ω, macroPrimalDefect U X (F ω) ∈ potZero U) →
    (∀ ω, macroDualDefect U X (J ω) ∈ solZero U) →
    (∫ ω, normalizedCellMatrix4 U (G.toFun ω) ν hν t i i ∂law D) ≤
      (1 + (s ^ 2)⁻¹) * (1 + d / 2) *
        (∫ ω, Perturbation.streamEnergy s (streamOperator U (g ω)) (F ω) (J ω) ∂law D) +
        planarInsertionError D hW hN hr hnl hν s d F J := by
  intro U L G t X g hp hq
  let B : Mat := Matrix.diagonal ![1 + d / 2, 1 + d / 2, 1, 1]
  have hB : ‖B‖ ≤ 1 + d / 2 := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1 + d / 2)).2
    intro k
    fin_cases k <;> simp [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + d / 2)] <;> positivity
  let hRL : (2 : ℝ) ^ n ≤ L := pow_le_pow_right₀ (by norm_num) hnl
  let hM : L - 2 ≤ (⌈L⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil L]
  have hi := integral_normalizedCellMatrix4_le_inserted hW hN hr hRL hM hν hs
    (by positivity : 0 < (s ^ 2)⁻¹) B i hF hJ hp hq
  refine hi.trans (add_le_add_left ?_ _)
  have he : 0 ≤ ∫ ω, Perturbation.streamEnergy s (streamOperator U (g ω)) (F ω) (J ω) ∂law D :=
    integral_nonneg fun _ => by unfold Perturbation.streamEnergy; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) he)
  apply le_of_eq
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_dyadicInterval_eq_changedCell D hnl (Nat.mul_pos hW hN) hr] with ω hω
  rw [show g ω = _ from hω]
  rfl

private theorem trial_entry_error {s d a C h y : ℝ}
    (hs : 1 ≤ s) (hlog : 1 ≤ Real.log s) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ha : a ≤ 2) (hC : 0 ≤ C)
    (hy : y ≤ a + C * (Real.log s / s ^ 2 + h ^ 2 / s ^ 4)) :
    (1 + (s ^ 2)⁻¹) * (1 + d / 2) * y ≤
      a + (4 + 4 * C) * (d + h ^ 2 / s ^ 4 + Real.log s / s ^ 2) := by
  let b := (s ^ 2)⁻¹
  let p := (1 + b) * (1 + d / 2)
  have hb : 0 ≤ b := inv_nonneg.mpr (sq_nonneg _)
  have hb₁ : b ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs)
  have hpb : p - 1 ≤ b + d := by
    dsimp only [p]
    nlinarith only [mul_le_mul_of_nonneg_right hb₁ hd]
  have hp : 0 ≤ p - 1 := sub_nonneg.mpr
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hb)
      (le_add_of_nonneg_right (by positivity)))
  have hp₄ : p ≤ 4 := by linarith only [hpb, hb₁, hd']
  have hlog' : b ≤ Real.log s / s ^ 2 := by
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left hb hlog
  have hE : 0 ≤ h ^ 2 / s ^ 4 := by positivity
  have hY := mul_le_mul_of_nonneg_left hy (show 0 ≤ p by linarith only [hp])
  have hC' := mul_le_mul_of_nonneg_right hp₄
    (mul_nonneg hC (add_nonneg (hb.trans hlog') hE))
  change p * y ≤ _
  linarith only [hY, hC', mul_le_mul_of_nonneg_left ha hp, hpb, hb, hlog', hE, hd, mul_nonneg hC hd]

open SquareIce.TorusLimit

/-- On the actual dyadic interval, both pure upper estimates and cell
duality control the operator norm. We retain the two signed insertion errors
at exactly the same comparison fields as in the scalar estimates. -/
theorem norm_planar_long_mean_le_with_insertion_errors
    (plane : E1.BalancedPlaneLimit) {W : ℕ} (hW : 0 < W) (hN : 0 < N) (hr : 0 < r)
    {n l : ℕ} (hnl : n ≤ l) {ν s d V C h : ℝ} (hν : 0 < ν) (hs : 1 ≤ s)
    (hlog : 1 ≤ Real.log s) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hV : 0 ≤ V) (hV' : V ≤ s ^ 2) (hC : 0 ≤ C)
    (w : ℕ) (v u : phaseH plane.model) :
    let U := largeSquare (W * N) r (Nat.mul_pos hW hN) hr
    let L : ℝ := 2 ^ l
    let G := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) U 0
    let t := (Real.sqrt s)⁻¹
    let D := plane.model
    let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 U (G.toFun ω) ν hν t i j ∂law D
    let g := stationaryFaceRestriction D U (dyadicInterval D n l)
    let e := constantField U ![1, 0]
    let F₀ (_ : Ω) := t • e
    let J₀ (ω : Ω) := t • smoothCutoffCurl U w (fun z => spatialReal D u z ω)
    let F₂ (ω : Ω) := t • (s⁻¹ • smoothCutoffGradient U w (fun z => spatialReal D v z ω))
    let J₂ (_ : Ω) := Real.sqrt s • e
    let a := 1 + V / s ^ 2
    let E := planarInsertionError D hW hN hr hnl hν s d
    (∫ ω, Perturbation.streamEnergy s (streamOperator U (g ω)) (F₀ ω) (J₀ ω) ∂law D) ≤
      a + C * (Real.log s / s ^ 2 + h ^ 2 / s ^ 4) →
    (∫ ω, Perturbation.streamEnergy s (streamOperator U (g ω)) (F₂ ω) (J₂ ω) ∂law D) ≤
      a⁻¹ + C * (Real.log s / s ^ 2 + h ^ 2 / s ^ 4) →
    ‖B - Matrix.diagonal ![a, a, a⁻¹, a⁻¹]‖ ≤
      4 * ((4 + 4 * C) * (d + h ^ 2 / s ^ 4 + Real.log s / s ^ 2) +
        max 0 (max (E F₀ J₀) (E F₂ J₂))) := by
  intro U L G t D B g e F₀ J₀ F₂ J₂ a E hpr hfl
  have hs₀ := zero_lt_one.trans_le hs
  have ht : 0 ≤ V / s ^ 2 := div_nonneg hV (sq_nonneg _)
  have ht' : V / s ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hV'
  have ha : a ≤ 2 := by dsimp only [a]; linarith only [ht']
  have hai : a⁻¹ ≤ 2 :=
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right ht)).trans (by norm_num)
  have hf : MemLp F₂ 2 (law D) :=
    ((memLp_edgeField_two_of_coordinates U _
      (memLp_smoothCutoffGradient_apply D U w v)).const_smul s⁻¹).const_smul t
  have hj : MemLp J₀ 2 (law D) :=
    (memLp_edgeField_two_of_coordinates U _ (memLp_smoothCutoffCurl_apply D U w u)).const_smul t
  have hi := mean_entry_le hW hN hr D hnl hν hs₀ hd 0 (F := F₀) (J := J₀)
    (memLp_const _) hj (fun ω => (pure_primal_admissible U s w (fun z => spatialReal D u z ω)).1)
    (fun ω => (pure_primal_admissible U s w (fun z => spatialReal D u z ω)).2)
  have hj' := mean_entry_le hW hN hr D hnl hν hs₀ hd 2 (F := F₂) (J := J₂)
    hf (memLp_const _) (fun ω => (pure_flux_admissible U s w (fun z => spatialReal D v z ω)).1)
    (fun ω => (pure_flux_admissible U s w (fun z => spatialReal D v z ω)).2)
  have hp := trial_entry_error hs hlog hd hd' ha hC hpr
  have hq := trial_entry_error hs hlog hd hd' hai hC hfl
  have hl := zero_le_one.trans hlog
  let δ := (4 + 4 * C) * (d + h ^ 2 / s ^ 4 + Real.log s / s ^ 2)
  let η := max 0 (max (E F₀ J₀) (E F₂ J₂))
  have hδ : 0 ≤ δ + η := add_nonneg (by dsimp only [δ]; positivity) (le_max_left _ _)
  apply norm_planar_mean_sub_long_reference_le plane L ⌈L⌉₊ (by linarith [Nat.le_ceil L])
    (Nat.mul_pos (Nat.mul_pos hW hN) hr) hν hs₀ ht ht' hδ
  · rw [← add_assoc _ δ η]
    exact hi.trans (add_le_add hp ((le_max_left _ _).trans (le_max_right _ _)))
  · rw [← add_assoc _ δ η]
    exact hj'.trans (add_le_add hq ((le_max_right _ _).trans (le_max_right _ _)))

open SquareIce.Components SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis SquareIce.Analysis.RealRadiusCutoffSpectral
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
open SquareIce.Analysis.NonperiodicWalkEnergy
open SquareIce.Analysis.O2AveragingWeights SquareIce.Analysis.O2ActualBandLowFrequency
open PhaseAugmented.StreamResolvent.O2StationaryComparison

/-- At the scales of Proposition 6.2 the only terms outside the stated
rate are the two signed errors from old cell averaging and insertion.
The intermediate square side is N times the microscopic side r. -/
theorem exists_planar_long_matrix_estimate_with_insertion_errors
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice plane.model.π)
    (hcross : O1AECount.AEInterface plane.model E) (hS : CoherentE3Input plane.model)
    (P : ActualUniformDKKLMCircuitInput plane.model)
    (a : ℕ) (ha : 1 ≤ a) (hpower : 16 ≤ (a : ℝ) * S.beta)
    (x B b : ℕ) (hB : 4 ≤ B) (hb : 4 * B + 4 ≤ 2 * b)
    {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ c C s₀ M₀ : ℝ, 0 < c ∧ 0 < C ∧ 12 ≤ s₀ ∧ 1 ≤ M₀ ∧
      ∀ (k k' n l : ℕ) {ν s d : ℝ} (hν : 0 < ν), k ≤ k' → s₀ ≤ s → 0 ≤ d → d ≤ 1 →
        let L : ℕ := 3 ^ k'
        let R : ℝ := 2 ^ n
        let R' : ℝ := 2 ^ l
        let h := Real.log (R' / R)
        c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log R →
        R / (3 ^ k : ℕ) ≤ 10 * s ^ x → s ^ x ≤ R' / L → R' / L < 2 * s ^ x →
        M₀ * Real.log s ≤ h → h ≤ 2 * s ^ (7 / 4 : ℝ) →
        ∃ m w : ℕ, ∃ hnl : n ≤ l, n ≤ m ∧ m ≤ l ∧
          (L : ℝ) / s ^ b / 2 ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ (L : ℝ) / s ^ b ∧
          0 < w ∧
          let D := plane.model
          let μ := (L : ℝ)⁻¹ ^ 2 * s ^ (4 * B)
          let ψ := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
            weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
          let V := transverseEnergy D ψ / 2
          let v := comparisonV D 2 μ ψ 1 0
          let u := comparisonW D 2 μ ψ 1 0
          ((w : ℝ)⁻¹) ^ 2 * μ⁻¹ ≤ 144 ∧ c * h ≤ V ∧ V ≤ C * h ∧
          ∀ {W N r : ℕ} (hW : 0 < W) (hN : 0 < N) (hr : 0 < r), W * N * r = L →
            let U := largeSquare (W * N) r (Nat.mul_pos hW hN) hr
            let G := cellData (Iic (R' - 2)) ⌈R'⌉₊
              (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R'])) U 0
            let t := (Real.sqrt s)⁻¹
            let A : Mat := fun i j => ∫ ω, normalizedCellMatrix4 U (G.toFun ω) ν hν t i j ∂law D
            let e := constantField U ![1, 0]
            let f (ω : Ω) := smoothCutoffGradient U w (fun z => spatialReal D v z ω)
            let j (ω : Ω) := smoothCutoffCurl U w (fun z => spatialReal D u z ω)
            let T := 1 + V / s ^ 2
            let err := planarInsertionError D hW hN hr hnl hν s d
            ‖A - Matrix.diagonal ![T, T, T⁻¹, T⁻¹]‖ ≤
              4 * ((4 + 4 * C) * (d + h ^ 2 / s ^ 4 + Real.log s / s ^ 2) +
                max 0 (max (err (fun _ => t • e) (fun ω => t • j ω))
                  (err (fun ω => t • (s⁻¹ • f ω)) (fun _ => Real.sqrt s • e)))) := by
  obtain ⟨c, C, S₀, M₀, hc, hC, hS₀, hM₀, htrial⟩ :=
    exists_long_planar_scalar_comparison S E hcross hS P plane.measurePreserving_transpose
      a ha hpower x B b hB hb hc₁
  refine ⟨c, C, max S₀ (max (Real.exp 1) ((2 * C) ^ 4)), M₀, hc, hC,
    hS₀.trans (le_max_left _ _), hM₀, ?_⟩
  intro k k' n l ν s d hν hk hs hd hd' L R R' h hscale hratio hL₀ hL₁ hlen hlen'
  rw [max_le_iff, max_le_iff] at hs
  have hs₁ : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 12).trans (hS₀.trans hs.1)
  have hs₀ := zero_lt_one.trans_le hs₁
  have hlog := (Real.le_log_iff_exp_le hs₀).2 hs.2.1
  have hh : 0 ≤ h := (mul_nonneg (zero_le_one.trans hM₀) (zero_le_one.trans hlog)).trans hlen
  obtain ⟨m, w, hnm, hml, hm₀, hm₁, hw, hi, hV, hV', hpr, hfl⟩ :=
    htrial k k' n l s hk hs.1 hscale hratio hL₀ hL₁ hlen hlen'
  refine ⟨m, w, hnm.trans hml, hnm, hml, hm₀, hm₁, hw, hi, hV, hV', ?_⟩
  intro W N r hW hN hr he
  have hc' : 2 * C ≤ s ^ (1 / 4 : ℝ) := by
    calc
      _ = ((2 * C) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hs.2.2 (by norm_num)
  have hsmall : C * h ≤ s ^ 2 := by
    calc
      _ ≤ C * (2 * s ^ (7 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hlen' hC.le
      _ = (2 * C) * s ^ (7 / 4 : ℝ) := by ring
      _ ≤ s ^ (1 / 4 : ℝ) * s ^ (7 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hs₀, show (1 / 4 : ℝ) + 7 / 4 = 2 by norm_num, Real.rpow_two]
  let D := plane.model
  let μ := (L : ℝ)⁻¹ ^ 2 * s ^ (4 * B)
  let ψ := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
    weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
  have heU : smallSquare (3 ^ k') (by positivity) =
      largeSquare (W * N) r (Nat.mul_pos hW hN) hr := by
    simp only [smallSquare, largeSquare, partitionSquare, he, L]
  rw [heU] at hpr hfl
  exact norm_planar_long_mean_le_with_insertion_errors plane hW hN hr (hnm.trans hml)
    hν hs₁ hlog hd hd' ((mul_nonneg hc.le hh).trans hV) (hV'.trans hsmall) hC.le w
    (comparisonV D 2 μ ψ 1 0) (comparisonW D 2 μ ψ 1 0) hpr hfl

end
end SquareIce.FiniteCell.ShortInterval
