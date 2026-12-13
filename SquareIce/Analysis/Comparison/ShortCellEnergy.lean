import SquareIce.Analysis.Comparison.ShortCellAveraging
import SquareIce.Components.Signs.RadiusBandSignResampling

/-! # Expected energies and second moments in the short comparison -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal
open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.RaySpinka
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge SaturatedActualPhase
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff (exists_planarBand_and_cutoff_factorial_bounds)
open SquareIce.FiniteCell.CellIsotropy SquareIce.FiniteCell.Perturbation
open SquareIce.FiniteCell.ConstantStreamResponse
open SquareIce.CelisoDuality.AEChangingCellResidual.ConstantShear

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem norm_datum2OperatorMatrix4 (T : Datum2 →L[ℝ] Datum2) :
    ‖datum2OperatorMatrix4 T‖ = ‖T‖ := by
  let b := datum2Basis.reindex (finSumFinEquiv (m := 2) (n := 2))
  let A := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (datum2OperatorMatrix4 T)
  have hb (X : Datum2) : (b.repr X).ofLp = datum2Coordinates X := by
    funext i
    simp [b, datum2Coordinates]
  have hmul (X : Datum2) : A (b.repr X) = b.repr (T X) := by
    ext i
    change (A (b.repr X)).ofLp i = (b.repr (T X)).ofLp i
    rw [show (A (b.repr X)).ofLp = datum2OperatorMatrix4 T *ᵥ (b.repr X).ofLp from
      Matrix.ofLp_toEuclideanCLM _ _]
    rw [hb, hb]
    exact congrFun (datum2OperatorMatrix4_mulVec T X) i
  change ‖A‖ = ‖T‖
  apply le_antisymm
  · apply A.opNorm_le_bound (norm_nonneg _)
    intro x
    obtain ⟨X, rfl⟩ := b.repr.surjective x
    rw [hmul, b.repr.norm_map, b.repr.norm_map]
    exact T.le_opNorm X
  · apply T.opNorm_le_bound (norm_nonneg _)
    intro X
    simpa only [hmul, b.repr.norm_map] using A.le_opNorm (b.repr X)

private theorem datum2OperatorMatrix4_sub_id (T : Datum2 →L[ℝ] Datum2) :
    datum2OperatorMatrix4 (T - ContinuousLinearMap.id ℝ Datum2) = datum2OperatorMatrix4 T - 1 := by
  ext i j
  simp [datum2OperatorMatrix4, inner_sub_right, datum2Basis.inner_eq_ite, Matrix.one_apply]

/-- The matrix estimate uses the same operator norm as the contraction. -/
theorem norm_normalizedCellCoarse_sub_id_eq_matrix (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    ‖normalizedCellCoarse U g ν hν t - ContinuousLinearMap.id ℝ Datum2‖ =
      ‖normalizedCellMatrix4 U g ν hν t - 1‖ := by
  rw [← norm_datum2OperatorMatrix4, datum2OperatorMatrix4_sub_id, normalizedCellMatrix4]

/-- Cancellation of the mixed term for the actual phase-augmented cutoff. -/
theorem integral_planarBand_mul_oldCell_eq_zero {D : StationaryModel} (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (U : Rect) (z y : Lattice) {R L : ℝ} {M K : ℕ}
    (hM : L - 2 ≤ (M : ℝ) + 1) (hK : R - 2 ≤ (K : ℝ) + 1)
    (F : (Face U → ℝ) → ℝ) (hF : ∀ B ≥ 0, ∃ C, ∀ g, (∀ f, |g f| ≤ B) → |F g| ≤ C) :
    let old := cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) U z
    let added := phaseField (Ioc (R - 2) (L - 2)) M (fun _ h => (mem_Ioc.mp h).2.trans hM)
    (∫ a : Ω, F (old.toFun a) * added.toFun a.2 a.1 y ∂law D) = 0 := by
  classical
  intro old added
  let f : Ω → ℝ := fun a => F (old.toFun a) * added.toFun a.2 a.1 y
  have ha : Measurable (fun a : Ω => added.toFun a.2 a.1 y) :=
    measurable_from_prod_countable_left (fun σ => added.measurable_toFun σ y)
  have hi : Integrable f (law D) := (old.integrable_comp F).mul_bdd ha.aestronglyMeasurable
    (ae_of_all _ fun a => added.norm_le a.2 a.1 y)
  change (∫ a, f a ∂law D) = 0
  rw [integral_prod_symm _ hi]
  suffices hσ : ∀ σ : Phase, (∫ ω, f (ω, σ) ∂D.π) = 0 by simp only [hσ, integral_zero]
  intro σ
  let x (e : Face U) : Lattice := z + ((e.1.val : ℤ), (e.2.val : ℤ)) - phaseAnchor σ
  let y₀ := y - phaseAnchor σ
  let A₀ (ω : Environment) := F (fun e => value (Iic (R - 2)) K (x e) ω) *
    value (Ioc (R - 2) (L - 2)) M y₀ ω
  have he (ω : Environment) : f (ω, σ) = A₀ (translate (phaseAnchor σ) ω) := rfl
  have ht := MeasurePreserving.integral_comp' (f := translateEquiv (phaseAnchor σ))
    (D.stationary (phaseAnchor σ)) A₀
  simp_rw [he]
  rw [show (∫ ω, A₀ (translate (phaseAnchor σ) ω) ∂D.π) = ∫ ω, A₀ ω ∂D.π from ht]
  let seed := (Finset.univ : Finset (Face U)).biUnion (fun e => candidates K (x e)) ∪ candidates M y₀
  have hlow (e : Face U) (ω : Environment) :
      cylinder (Iic (R - 2)) seed (x e) ω = value (Iic (R - 2)) K (x e) ω := by
    apply cylinder_eq_of_active_subset
    · intro i hi
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨e, Finset.mem_univ _, mem_candidates_of_active (Iic_subset_Iic.mpr hK) hi⟩)
    · exact fun _ hi => mem_candidates_of_active (Iic_subset_Iic.mpr hK) hi
  have hupper (ω : Environment) :
      cylinder (Ioc (R - 2) (L - 2)) seed y₀ ω = value (Ioc (R - 2) (L - 2)) M y₀ ω := by
    have hc := fun i (hi : ActiveAt (Ioc (R - 2) (L - 2)) i y₀ ω) =>
      mem_candidates_of_active (fun _ h => (mem_Ioc.mp h).2.trans hM) hi
    exact cylinder_eq_of_active_subset _ (fun i hi => Finset.mem_union_right _ (hc i hi)) hc
  obtain ⟨C, hC⟩ := hF (2 * (seed.card : ℝ)) (by positivity)
  have hi₀ : Integrable A₀ D.π := by
    have hh := ((old.map F).comp (fun ω : Environment => (ω, σ))
      (measurable_id.prodMk measurable_const)).integrable_comp (μ := D.π) id
    have hphase : Integrable (fun ω => f (ω, σ)) D.π := by
      apply hh.mul_bdd (added.measurable_toFun σ y).aestronglyMeasurable
      exact ae_of_all _ fun ω => added.norm_le σ ω y
    simp_rw [he] at hphase
    exact (D.stationary (phaseAnchor σ)).integrable_comp_emb
      (translateEquiv (phaseAnchor σ)).measurableEmbedding |>.mp hphase
  have H := integral_cylinder_Ioc_mul_old_eq_zero S hf seed (R - 2) (L - 2) x y₀ F hC
  simp_rw [hlow, hupper] at H
  exact H hi₀

private def shearFlux (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vectorOf (constantData 1 (planeOf p))

private theorem shearFlux_norm_sq (p : EuclideanSpace ℝ (Fin 2)) :
    ‖shearFlux p‖ ^ 2 = 4 * ‖p‖ ^ 2 := by
  rw [shearFlux, vectorOf_norm_sq, constantData_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [planeOf, Real.norm_eq_abs, sq_abs]
  ring

private theorem shearDatum_pair_eq_sub (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    shearDatum c (pair p p) = pair p p - c • pair 0 (shearFlux p) := by
  apply pair_ext
  · simp [shearDatum]
  · change p - vectorOf (constantData c (planeOf p)) = p - c • shearFlux p
    congr 1
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;> simp [shearFlux, vectorOf, constantData] <;> ring

private def initialMixed (U : Rect) (ν : ℝ) (hν : 0 < ν) (s t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (g : Face U → ℝ) : ℝ :=
  (-2 / s) * inner ℝ (pair 0 (shearFlux p)) (normalizedCellCoarse U g ν hν t (pair p p))

private theorem initialMixed_bdd (U : Rect) {ν s t : ℝ} (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (hts : t ^ 2 = s⁻¹) (p : EuclideanSpace ℝ (Fin 2)) (B : ℝ) (_hB : 0 ≤ B) :
    ∃ C, ∀ g : Face U → ℝ, (∀ f, |g f| ≤ B) →
      |initialMixed U ν (by linarith) s t p g| ≤ C := by
  let J := pair 0 (shearFlux p)
  let X := pair p p
  let hν₀ : 0 < ν := by linarith
  refine ⟨|-2 / s| * (‖J‖ * ((12 * s + 32 * s⁻¹ * B ^ 2) * ‖X‖)), ?_⟩
  intro g hg
  let A := normalizedCellCoarse U g ν hν₀ t
  have hmean : cellFaceMeanSq U g ≤ B ^ 2 := by
    have hc : (Fintype.card (Face U) : ℝ) = area U := by simp [Face, area, Fintype.card_prod]
    calc
      _ ≤ (area U)⁻¹ * ∑ _ : Face U, B ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (area_pos U).le)
        apply Finset.sum_le_sum
        intro f _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (g f)) (hg f) 2
      _ = B ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
        rw [← mul_assoc, inv_mul_cancel₀ (area_pos U).ne', one_mul]
  have hn : ‖A‖ ≤ 12 * s + 32 * s⁻¹ * B ^ 2 := by
    rw [← norm_datum2OperatorMatrix4, ← normalizedCellMatrix4]
    exact (normalizedCellMatrix4_norm_le_faceMeanSq U g hν hνs hts).trans
      (by have hs : 0 < s := hν₀.trans_le hνs; gcongr)
  change |(-2 / s) * inner ℝ J (A X)| ≤ _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_real_inner_le_norm J (A X)).trans (mul_le_mul_of_nonneg_left
    ((A.le_opNorm X).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) (norm_nonneg _))

private theorem initial_tile_quadratic_le (U : Rect) {ν s t : ℝ} (hν : 0 < ν) (hs : 0 < s)
    (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹) (g ψ : Face U → ℝ) {c δ H : ℝ}
    (hδ : ∀ f, |ψ f - c| ≤ δ) (hδ₀ : 0 ≤ δ) (hc : |c| ≤ H) (p : EuclideanSpace ℝ (Fin 2)) :
    let X := pair p p
    let A := normalizedCellCoarse U g ν hν t
    let e := 24 * (δ / ν + δ ^ 2 / ν ^ 2) * (1 + H ^ 2 / s ^ 2) * ‖normalizedCellMatrix4 U g ν hν t‖
    inner ℝ X (normalizedCellCoarse U (fun f => g f + ψ f) ν hν t X) ≤
      inner ℝ X (A X) + c * initialMixed U ν hν s t p g +
        (4 * ν⁻¹ / s) * ‖p‖ ^ 2 * c ^ 2 + 2 * ‖p‖ ^ 2 * e := by
  intro X A e
  let J := pair 0 (shearFlux p)
  let Y := shearDatum (c / s) X
  have hY : Y = X - (c / s) • J := shearDatum_pair_eq_sub _ _
  have hsym : inner ℝ X (A J) = inner ℝ J (A X) :=
    (normalizedCellCoarse_symmetric U g ν hν t X J).symm.trans (real_inner_comm _ _)
  have heq : inner ℝ Y (A Y) = inner ℝ X (A X) + c * initialMixed U ν hν s t p g +
      (c / s) ^ 2 * inner ℝ J (A J) := by
    have hf : initialMixed U ν hν s t p g = (-2 / s) * inner ℝ J (A X) := rfl
    rw [hY, hf]
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hsym]
    ring
  have hqq : inner ℝ J (A J) ≤ (4 * ν⁻¹ * s) * ‖p‖ ^ 2 := by
    rw [show A = normalizedCellCoarse U g ν hν t from rfl, normalizedCellCoarse_inner_self]
    have hJ : datumDiagonalScale t J = pair 0 (t⁻¹ • shearFlux p) := by
      apply pair_ext <;> simp [J, datumDiagonalScale_fst, datumDiagonalScale_snd]
    rw [hJ]
    change inner ℝ (pair 0 (t⁻¹ • shearFlux p))
      (SquareIce.CelisoDuality.cellCoarse U g ν hν (pair 0 (t⁻¹ • shearFlux p))) ≤ _
    have h := SquareIce.CelisoDuality.cellCoarse_zeroTrial_qq_le U g ν hν (t⁻¹ • shearFlux p)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hts, inv_inv, shearFlux_norm_sq] at h
    exact h.trans_eq (by ring)
  have hquadratic : (c / s) ^ 2 * inner ℝ J (A J) ≤ (4 * ν⁻¹ / s) * ‖p‖ ^ 2 * c ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hqq (sq_nonneg _)).trans_eq ?_
    field_simp [hs.ne']
  let V : Euc4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm (datum2Coordinates X)
  have hbnorm : ‖V‖ ^ 2 = 2 * ‖p‖ ^ 2 := by
    let b := datum2Basis.reindex (finSumFinEquiv (m := 2) (n := 2))
    have hV : V = b.repr X := by
      ext i
      rfl
    rw [hV, b.repr.norm_map, show X = pair p p from rfl, norm_pair_sq]
    ring
  have hshear := shearedCellMatrix_quadratic_le_six hs (normalizedCellMatrix4 U g ν hν t) c hc V
  change star (datum2Coordinates X) ⬝ᵥ
    (shearedCellMatrix (normalizedCellMatrix4 U g ν hν t) (c / s) *ᵥ datum2Coordinates X) ≤ _ at hshear
  rw [sheared_normalizedCellMatrix4_quadratic, hbnorm] at hshear
  have hfac : (1 + 2 * δ / ν) ^ 2 - 1 = 4 * (δ / ν + δ ^ 2 / ν ^ 2) := by ring
  calc
    _ ≤ (1 + (2 * δ) / ν) ^ 2 * inner ℝ Y (A Y) :=
      normalizedCellCoarse_add_oscillation_quadratic_le U hν hs ht hts g ψ c δ hδ X
    _ = inner ℝ Y (A Y) + 4 * (δ / ν + δ ^ 2 / ν ^ 2) * inner ℝ Y (A Y) := by rw [← hfac]; ring
    _ ≤ inner ℝ Y (A Y) + 4 * (δ / ν + δ ^ 2 / ν ^ 2) *
        (6 * (1 + H ^ 2 / s ^ 2) * ‖normalizedCellMatrix4 U g ν hν t‖ * (2 * ‖p‖ ^ 2)) := by
      have hfactor : 0 ≤ 4 * (δ / ν + δ ^ 2 / ν ^ 2) := by positivity
      exact add_le_add_right (mul_le_mul_of_nonneg_left hshear hfactor) _
    _ = inner ℝ Y (A Y) + 2 * ‖p‖ ^ 2 * e := by dsimp only [e]; ring
    _ ≤ _ := by rw [heq]; linarith only [hquadratic]

/-- The initial energy changes by the pure-flux quadratic term and the
oscillation error after integration over both checkerboard phases. -/
theorem integral_planar_initial_dualCellEnergy_le
    {D : StationaryModel} (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {r : ℕ} (hr : 0 < r) {R L : ℝ} (hRL : R ≤ L) {M K : ℕ}
    (hM : L - 2 ≤ (M : ℝ) + 1) (hK : R - 2 ≤ (K : ℝ) + 1)
    {ν s t : ℝ} (hν : 1 ≤ ν) (hνs : ν ≤ s) (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) :
    let Q := smallSquare r hr
    let P := datumDiagonalScale t (pair p p)
    let g := (cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q 0).toFun
    let g' := (cellData (Iic (L - 2)) M (Iic_subset_Iic.mpr hM) Q 0).toFun
    let c := phaseField (Ioc (R - 2) (L - 2)) M (fun _ h => (mem_Ioc.mp h).2.trans hM)
    let Z := planarChangedCellTileData (Nat.one_pos) hr 0 hRL hM
    let hν₀ : 0 < ν := by linarith
    (∫ b, dualCellEnergy Q (g' b) ν hν₀ P ∂law D) ≤
      (∫ b, dualCellEnergy Q (g b) ν hν₀ P ∂law D) +
      (4 * ν⁻¹ / s) * ‖p‖ ^ 2 * (∫ b : Ω, c.toFun b.2 b.1 0 ^ 2 ∂law D) +
      2 * ‖p‖ ^ 2 * (∫ b, (Z b).residualError (s := s) hν₀ t ∂law D) := by
  intro Q P g g' c Z hν₀
  let q : Fin 1 × Fin 1 := (0, 0)
  let z : Face Q := (⟨0, hr⟩, ⟨0, hr⟩)
  let X := pair p p
  let g₀ := cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q 0
  let g₁ := cellData (Iic (L - 2)) M (Iic_subset_Iic.mpr hM) Q 0
  let F := initialMixed Q ν hν₀ s t p
  let E₀ := fun (V : ChangedCellTileData 1 r Nat.one_pos hr) => V.residualError (s := s) hν₀ t
  let coeff := (4 * ν⁻¹ / s) * ‖p‖ ^ 2
  have hs := hν₀.trans_le hνs
  have hold (b : Ω) : (Z b).oldTile q = g b := by
    have hq : (((q.1.val : ℤ) * r), ((q.2.val : ℤ) * r)) = (0 : Lattice) := by
      ext <;> simp [q]
    simpa only [Z, hq, g, Q] using planarChangedCell_oldTile_eq Nat.one_pos hr hRL hM hK b q
  have hnew (b : Ω) : (Z b).newTile q = g' b := by
    funext f
    change phaseValue (Iic (L - 2)) M b.2 (0 + (((0 * r + f.1.val : ℕ) : ℤ),
      ((0 * r + f.2.val : ℕ) : ℤ))) b.1 = phaseValue (Iic (L - 2)) M b.2
      (0 + ((f.1.val : ℤ), (f.2.val : ℤ))) b.1
    simp
  have hcentre (b : Ω) : (Z b).shearCentre q = c.toFun b.2 b.1 0 := by
    have h := planarChangedCellTileData_increment Nat.one_pos hr 0 hRL hM b q z
    have hc : (Z b).shearCentre q = (planarChangedCellTileData Nat.one_pos hr 0 hRL hM b).increment q z := rfl
    rw [hc]
    simpa [tileFacePosition, tileFace, tileIndex, q, z, c, ← Prod.zero_eq_mk,
      RealPlanarRadiusCutoff.phaseField, RealPlanarRadiusCutoff.preimage_add_two_Ioc] using h
  have he (b : Ω) : E₀ (Z b) =
    24 * ((Z b).oscillation q / ν + (Z b).oscillation q ^ 2 / ν ^ 2) *
      (1 + (Z b).cutoffHeight ^ 2 / s ^ 2) * ‖normalizedCellMatrix4 Q (g b) ν hν₀ t‖ := by
    unfold E₀ ChangedCellTileData.residualError
    rw [Finset.sum_eq_single q]
    · have hw : tileMass 1 r Nat.one_pos hr = 1 := by
        simp [tileMass, area, smallSquare, largeSquare, partitionSquare, (Nat.ne_of_gt hr)]
      rw [hw, one_mul, ChangedCellTileData.oldMatrix, hold]
    · intro j _ hj
      exact (hj (Subsingleton.elim j q)).elim
    · simp
  have hpoint (b : Ω) : dualCellEnergy Q (g' b) ν hν₀ P ≤
      dualCellEnergy Q (g b) ν hν₀ P + c.toFun b.2 b.1 0 * F (g b) +
        coeff * c.toFun b.2 b.1 0 ^ 2 + 2 * ‖p‖ ^ 2 * E₀ (Z b) := by
    have h := initial_tile_quadratic_le Q hν₀ hs ht hts ((Z b).oldTile q) ((Z b).increment q)
      ((Z b).abs_increment_sub_centre_le_oscillation q) ((Z b).oscillation_nonneg q)
      ((Z b).abs_shearCentre_le_cutoffHeight q) p
    dsimp only at h
    rw [(Z b).oldTile_add_increment q, hnew, hold, hcentre, ← he] at h
    rw [← dualCellEnergy_normalized_add Q (g' b) ν hν₀ ht p,
      ← dualCellEnergy_normalized_add Q (g b) ν hν₀ ht p] at h
    linarith only [h]
  have hi₀ := g₀.integrable_comp (μ := law D) (fun f => dualCellEnergy Q f ν hν₀ P)
  have hi₁ := g₁.integrable_comp (μ := law D) (fun f => dualCellEnergy Q f ν hν₀ P)
  have hcont : Measurable (fun b : Ω => c.toFun b.2 b.1 0) :=
    measurable_from_prod_countable_left (fun σ => c.measurable_toFun σ 0)
  have hic : Integrable (fun b : Ω => c.toFun b.2 b.1 0 ^ 2) (law D) := by
    apply Integrable.of_bound (hcont.pow_const _).aestronglyMeasurable (c.bound ^ 2)
    apply ae_of_all
    intro b
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (c.norm_le b.2 b.1 0) _
  have him : Integrable (fun b : Ω => c.toFun b.2 b.1 0 * F (g b)) (law D) :=
    (g₀.integrable_comp F).bdd_mul hcont.aestronglyMeasurable (ae_of_all _ fun b => c.norm_le b.2 b.1 0)
  have hie : Integrable (fun b => E₀ (Z b)) (law D) :=
    (planarChangedCellObservable Nat.one_pos hr 0 hRL hM E₀).integrable_comp (μ := law D) id
  have hmixed : (∫ b : Ω, c.toFun b.2 b.1 0 * F (g b) ∂law D) = 0 := by
    simpa only [mul_comm] using integral_planarBand_mul_oldCell_eq_zero S hf Q 0 0 hM hK F
      (initialMixed_bdd Q hν hνs hts p)
  refine (integral_mono hi₁ (((hi₀.add him).add (hic.const_mul coeff)).add
    (hie.const_mul (2 * ‖p‖ ^ 2))) hpoint).trans_eq ?_
  change (∫ b, dualCellEnergy Q (g b) ν hν₀ P + c.toFun b.2 b.1 0 * F (g b) +
    coeff * c.toFun b.2 b.1 0 ^ 2 + 2 * ‖p‖ ^ 2 * E₀ (Z b) ∂law D) = _
  erw [integral_add ((hi₀.add him).add (hic.const_mul coeff)) (hie.const_mul (2 * ‖p‖ ^ 2)),
    integral_add (hi₀.add him) (hic.const_mul coeff), integral_add hi₀ him, hmixed, add_zero]
  rw [integral_const_mul coeff, integral_const_mul (2 * ‖p‖ ^ 2)]

private theorem lpNorm_natCast_le_of_integral_norm_pow_le
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} {k : ℕ} (hk : 0 < k) {B : ℝ} (hB : 0 ≤ B)
    (hf : AEStronglyMeasurable f μ) (h : (∫ x, ‖f x‖ ^ k ∂μ) ≤ B ^ k) :
    lpNorm f (k : ℝ≥0∞) μ ≤ B := by
  have hne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hk.ne') (by simp) hf]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  calc
    _ ≤ (B ^ k) ^ (k : ℝ)⁻¹ := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h
      (by positivity)
    _ = B := by rw [← Real.rpow_natCast, ← Real.rpow_mul hB, mul_inv_cancel₀ hne, Real.rpow_one]

/-- On a square with scalar expected potential and flux blocks, the symmetric
datum tests their sum in the chosen normalization. -/
theorem integral_normalized_dualCellEnergy_eq_of_mean
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {U : Rect} (g : FiniteRangeMap α (Face U → ℝ)) {ν t a b : ℝ} (hν : 0 < ν) (ht : t ≠ 0)
    (hmean : (fun i j => ∫ ω, normalizedCellMatrix4 U (g.toFun ω) ν hν t i j ∂μ) =
      Matrix.diagonal ![a, a, b, b]) (p : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, dualCellEnergy U (g.toFun ω) ν hν (datumDiagonalScale t (pair p p)) ∂μ) =
      (a + b - 2) * ‖p‖ ^ 2 := by
  let X := pair p p
  let x := datum2Coordinates X
  let A := fun ω => normalizedCellMatrix4 U (g.toFun ω) ν hν t
  let P := datumDiagonalScale t X
  let e := fun ω => dualCellEnergy U (g.toFun ω) ν hν P
  have hi : Integrable e μ := g.integrable_comp (fun f => dualCellEnergy U f ν hν P)
  have hval (ω : α) : e ω + 2 * ‖p‖ ^ 2 = star x ⬝ᵥ (A ω *ᵥ x) := by
    rw [normalizedCellMatrix4_quadratic]
    exact dualCellEnergy_normalized_add U (g.toFun ω) ν hν ht p
  have hE : (∫ ω, e ω ∂μ) + 2 * ‖p‖ ^ 2 =
      star x ⬝ᵥ ((Matrix.diagonal ![a, a, b, b]) *ᵥ x) := by
    have hc : (∫ _ : α, 2 * ‖p‖ ^ 2 ∂μ) = 2 * ‖p‖ ^ 2 := by simp
    rw [← hc, ← integral_add hi (integrable_const _)]
    simp_rw [hval]
    rw [← hmean]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [integral_const_mul, integral_mul_const]
      · exact fun j _ => (g.integrable_comp (fun f => (normalizedCellMatrix4 U f ν hν t) i j)
          |>.mul_const (x j)).const_mul (star x i)
    · intro i _
      apply integrable_finsetSum
      exact fun j _ => (g.integrable_comp (fun f => (normalizedCellMatrix4 U f ν hν t) i j)
        |>.mul_const (x j)).const_mul (star x i)
  have hdiag : star x ⬝ᵥ (Matrix.diagonal ![a, a, b, b] *ᵥ x) = (a + b) * ‖p‖ ^ 2 := by
    simp [x, X, datum2Coordinates_eq_datumCoord, datumCoord, datumOf, planeOf,
      Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs]
    ring
  linarith only [hE, hdiag]

/-- Diagonal rescaling of the two scalar blocks commutes with expectation. -/
theorem normalizedCellMatrix4_mean_eq_of_raw
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {U : Rect}
    (g : FiniteRangeMap α (Face U → ℝ)) {ν t a b : ℝ} (hν : 0 < ν)
    (hmean : (fun i j => ∫ ω, rawCellMatrix4 U (g.toFun ω) ν hν i j ∂μ) =
      Matrix.diagonal ![a, a, b, b]) :
    (fun i j => ∫ ω, normalizedCellMatrix4 U (g.toFun ω) ν hν t i j ∂μ) =
      Matrix.diagonal ![t ^ 2 * a, t ^ 2 * a, (t⁻¹) ^ 2 * b, (t⁻¹) ^ 2 * b] := by
  ext i j
  simp_rw [normalizedCellMatrix4_eq_scaleMatrix4_mul, scaleMatrix4, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [integral_mul_const, integral_const_mul, congrFun (congrFun hmean i) j]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- A single flux entry of the mean matrix is controlled by the normalized
second moment. -/
theorem abs_mean_normalized_flux_sub_one_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {U : Rect} (g : FiniteRangeMap α (Face U → ℝ)) {ν t : ℝ} (hν : 0 < ν) :
    let A (ω : α) := normalizedCellMatrix4 U (g.toFun ω) ν hν t
    |(∫ ω, A ω 2 2 ∂μ) - 1| ≤ lpNorm (fun ω => A ω - 1) 2 μ := by
  intro A
  let _ : MeasurableSpace Mat := borel Mat
  let _ : BorelSpace Mat := ⟨rfl⟩
  let F (ω : α) := A ω - 1
  let f (ω : α) := F ω 2 2
  have hf : Integrable f μ := g.integrable_comp (fun x => ((normalizedCellMatrix4 U x ν hν t) - 1) 2 2)
  have hLp : MemLp F 2 μ := g.memLp_comp 2 (fun x => normalizedCellMatrix4 U x ν hν t - 1)
  have hnorm (ω : α) : |f ω| ≤ ‖F ω‖ := abs_matrix_entry_le_norm (F ω) 2 2
  have he : (∫ ω, f ω ∂μ) = (∫ ω, A ω 2 2 ∂μ) - 1 := by
    simp only [f, F, A, Matrix.sub_apply, Matrix.one_apply, if_true]
    rw [integral_sub (g.integrable_comp (fun x => normalizedCellMatrix4 U x ν hν t 2 2)) (integrable_const _)]
    simp
  have hi₁ : MemLp F 1 μ := hLp.mono_exponent (by norm_num)
  rw [← he]
  calc
    _ ≤ ∫ ω, |f ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ‖F ω‖ ∂μ := integral_mono hf.abs (hi₁.integrable (by norm_num)).norm hnorm
    _ = lpNorm F 1 μ := (lpNorm_one_eq_integral_norm hi₁.aestronglyMeasurable).symm
    _ ≤ lpNorm F 2 μ := by
      rw [← toReal_eLpNorm hi₁.aestronglyMeasurable, ← toReal_eLpNorm hLp.aestronglyMeasurable]
      exact ENNReal.toReal_mono hLp.eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hLp.aestronglyMeasurable)

/-- The initial dual energy in the old normalization after changing the
planar cutoff, with the error bounded at the short-comparison scales. -/
theorem exists_integral_planar_initial_energy_le_of_scales
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {C₀ C₁ C₃ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hC₃ : 0 < C₃) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {r : ℕ} (hr : 0 < r) {R L : ℝ}, 1 ≤ R → ∀ (hRL : R ≤ L) {M K : ℕ}
      (hM : L - 2 ≤ (M : ℝ) + 1) (hK : R - 2 ≤ (K : ℝ) + 1)
      {ν s t a d : ℝ} (hν : 1 ≤ ν), ν ≤ s → Real.exp 1 ≤ s → t ^ 2 = s⁻¹ →
      1 + Real.log (2 + R) ≤ C₀ * s ^ 2 →
      4 ≤ (r : ℝ) → (r : ℝ) ≤ R / 16 →
      (BandMoments.bandJ R L : ℝ) ≤ C₁ * Real.log s →
      17 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ C₃ * s ^ 2 →
      (r : ℝ) / R ≤ 10 * s ^ (-a) → 3296 ≤ a * S.beta →
      let Q := smallSquare r hr
      let hν₀ : 0 < ν := by linarith
      let g := cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q 0
      let g' := cellData (Iic (L - 2)) M (Iic_subset_Iic.mpr hM) Q 0
      (fun i j => ∫ ω, normalizedCellMatrix4 Q (g.toFun ω) ν hν₀ t i j ∂law D) =
        CelnewGoodEvent.celnewMeanMatrix d →
      ∀ p : EuclideanSpace ℝ (Fin 2),
      (∫ ω, dualCellEnergy Q (g'.toFun ω) ν hν₀ (datumDiagonalScale t (pair p p)) ∂law D) ≤
        (d / 2 + C * (Real.log s / s)) * ‖p‖ ^ 2 := by
  obtain ⟨A, B, hA, hB, hmom⟩ := exists_planarBand_and_cutoff_factorial_bounds D E hcross hS hf
  obtain ⟨D₀, hD₀, he⟩ := exists_integral_planarChangedCell_residualError_sq_le_of_scales
    S E hcross hS hf hC₀ hC₁ (C₂ := 11) (by norm_num) hC₃
  let W := 2 * A * B * C₁
  let F := max 1 D₀
  have hW : 0 < W := by dsimp only [W]; positivity
  have hF : 1 ≤ F := le_max_left _ _
  refine ⟨4 * W + 2 * F, by positivity, ?_⟩
  intro r hr R L hR hRL M K hM hK ν s t a d hν hνs hs hts hlog hr₄ hrR hJ hrlog hratio hβ
    Q hν₀ g g' hmean p
  have hs₀ := (Real.exp_pos 1).trans_le hs
  have hs₁ : 1 ≤ s := hν.trans hνs
  have hlogs : 1 ≤ Real.log s := (Real.le_log_iff_exp_le hs₀).2 hs
  have ht : t ≠ 0 := by
    intro ht
    exact (inv_ne_zero hs₀.ne') (by simpa only [ht, zero_pow (by decide : 2 ≠ 0)] using hts.symm)
  have hold := integral_normalized_dualCellEnergy_eq_of_mean g hν₀ ht hmean p
  have hchange := integral_planar_initial_dualCellEnergy_le hS hf hr hRL hM hK hν hνs ht hts p
  dsimp only at hchange
  rw [hold] at hchange
  let hI : (fun v : ℝ => v + 2) ⁻¹' Ioc R L ⊆ Iic ((M : ℝ) + 1) := by
    rw [RealPlanarRadiusCutoff.preimage_add_two_Ioc]
    exact fun _ h => (mem_Ioc.mp h).2.trans hM
  have hcentre := RealPlanarRadiusCutoff.integral_phaseField_pow_le D (Ioc R L) M 2 hI
    (C := W * Real.log s) (fun x => by
      have hh := (hmom 1 (by decide)).1 R L hR hRL M hM x
      norm_num only [Nat.mul_one, pow_one, sq_abs, show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat] at hh
      refine hh.trans ?_
      dsimp only [W]
      nlinarith only [mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ A * B)]) 0
  have hc : (∫ ω : Ω,
    (phaseField (Ioc (R - 2) (L - 2)) M (fun _ h => (mem_Ioc.mp h).2.trans hM)).toFun ω.2 ω.1 0 ^ 2 ∂law D) ≤
      W * Real.log s := by
    simpa only [RealPlanarRadiusCutoff.phaseField, RealPlanarRadiusCutoff.preimage_add_two_Ioc] using hcentre
  have hlogOne : 9 + Real.logb 2 (2 + ((1 : ℕ) : ℝ) ^ 2) ≤ 11 * Real.log s := by
    have hl : Real.logb 2 3 ≤ 2 := by
      calc
        _ ≤ Real.logb 2 4 := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          norm_num
    norm_num only [Nat.cast_one, one_pow, show (2 + 1 : ℝ) = 3 by norm_num]
    linarith
  let Z := planarChangedCellTileData Nat.one_pos hr 0 hRL hM
  let e := fun (X : ChangedCellTileData 1 r Nat.one_pos hr) => X.residualError (s := s) hν₀ t
  have he₂ := he 1 r Nat.one_pos hr 0 hR hRL hM hK hν hνs hs hts hlog hr₄ hrR hJ hlogOne hrlog hratio hβ
  have hLp₂ : MemLp (e ∘ Z) 2 (law D) := (planarChangedCellObservable Nat.one_pos hr 0 hRL hM e).memLp_comp 2 id
  have herr₂ : lpNorm (e ∘ Z) 2 (law D) ≤ F / s := by
    apply lpNorm_natCast_le_of_integral_norm_pow_le (k := 2) (by decide) (by positivity) hLp₂.aestronglyMeasurable
    simp only [Real.norm_eq_abs, sq_abs]
    refine he₂.trans ?_
    rw [div_pow, div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ hF (by decide : 2 ≠ 0)))
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hs₁) (by decide : 2 ≤ 198))
      (by positivity) (by positivity)
  have herr : (∫ ω, e (Z ω) ∂law D) ≤ F / s := by
    have hi : MemLp (e ∘ Z) 1 (law D) := hLp₂.mono_exponent (by norm_num)
    calc
      _ ≤ ∫ ω, ‖(e ∘ Z) ω‖ ∂law D := integral_mono (hi.integrable (by norm_num))
        (hi.integrable (by norm_num)).norm (fun _ => le_abs_self _)
      _ = lpNorm (e ∘ Z) 1 (law D) := (lpNorm_one_eq_integral_norm hi.aestronglyMeasurable).symm
      _ ≤ lpNorm (e ∘ Z) 2 (law D) := by
        rw [← toReal_eLpNorm hi.aestronglyMeasurable, ← toReal_eLpNorm hLp₂.aestronglyMeasurable]
        exact ENNReal.toReal_mono hLp₂.eLpNorm_ne_top
          (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hLp₂.aestronglyMeasurable)
      _ ≤ _ := herr₂
  have hνi := inv_le_one_of_one_le₀ hν
  have hquad : 4 * ν⁻¹ / s * ‖p‖ ^ 2 * (W * Real.log s) ≤ 4 * W * (Real.log s / s) * ‖p‖ ^ 2 := by
    calc
      _ ≤ 4 * 1 / s * ‖p‖ ^ 2 * (W * Real.log s) := by gcongr
      _ = _ := by ring
  have hlast : 2 * ‖p‖ ^ 2 * (F / s) ≤ 2 * F * (Real.log s / s) * ‖p‖ ^ 2 := by
    calc
      _ ≤ 2 * ‖p‖ ^ 2 * (F * Real.log s / s) := by gcongr; exact le_mul_of_one_le_right (by positivity) hlogs
      _ = _ := by ring
  refine hchange.trans ?_
  calc
    _ ≤ (1 + d / 2 + 1 - 2) * ‖p‖ ^ 2 + 4 * W * (Real.log s / s) * ‖p‖ ^ 2 +
      2 * F * (Real.log s / s) * ‖p‖ ^ 2 := add_le_add
        (add_le_add (le_refl _) ((mul_le_mul_of_nonneg_left hc (by positivity)).trans hquad))
        ((mul_le_mul_of_nonneg_left herr (by positivity)).trans hlast)
    _ = _ := by ring

private theorem lpNorm_planarChangedCell_sub_one_le_of_moments
    (D : StationaryModel) {N r : ℕ} (hN : 0 < N) (hr : 0 < r) (z : Lattice)
    {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1)
    {ν s t d A B E : ℝ} (hν : 0 < ν) (hs : Real.exp 1 ≤ s) (hts : t ^ 2 = s⁻¹)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1 / 4) (hA : 1 ≤ A) (hB : 1 ≤ B) (hE : 1 ≤ E) :
    let Z := planarChangedCellTileData hN hr z hRL hM
    (∫ b, ‖(Z b).oldAverage ν hν t - CelnewGoodEvent.celnewMeanMatrix d‖ ^ 4 ∂law D) ≤ A * s⁻¹ ^ 400 →
    (∫ b, (Z b).cutoffHeight ^ 8 ∂law D) ≤ B * (Real.log s) ^ 12 →
    (∫ b, (Z b).residualError (s := s) hν t ^ 2 ∂law D) ≤ E * s⁻¹ ^ 198 →
    lpNorm (fun b => normalizedCellMatrix4 (largeSquare N r hN hr) (Z b).newField ν hν t - 1) 2 (law D) ≤
      d / 2 + (A + E + 24 * (B + 4 * B ^ 2) * (4 * A + 5)) * ((Real.log s) ^ 2 / s) := by
  intro Z hAmom hBmom hEmom
  let F (W : ChangedCellTileData N r hN hr) := ‖W.oldAverage ν hν t - CelnewGoodEvent.celnewMeanMatrix d‖
  let T (W : ChangedCellTileData N r hN hr) := (W.oldAverage ν hν t).trace
  let E₀ (W : ChangedCellTileData N r hN hr) := W.residualError (s := s) hν t
  have hdLp : MemLp (F ∘ Z) 4 (law D) := (planarChangedCellObservable hN hr z hRL hM F).memLp_comp 4 id
  have hhLp := memLp_planarChangedCell_cutoffHeight hN hr D z hRL hM 8
  have htLp : MemLp (T ∘ Z) 4 (law D) := (planarChangedCellObservable hN hr z hRL hM T).memLp_comp 4 id
  have heLp : MemLp (E₀ ∘ Z) 2 (law D) := (planarChangedCellObservable hN hr z hRL hM E₀).memLp_comp 2 id
  have hs₀ := (Real.exp_pos 1).trans_le hs
  have hs₁ : 1 ≤ s := (by simp : (1 : ℝ) ≤ Real.exp 1).trans hs
  have hinv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs₁
  have hlog : 1 ≤ Real.log s := (Real.le_log_iff_exp_le hs₀).2 hs
  have ht : t ≠ 0 := by
    intro ht
    exact (inv_ne_zero hs₀.ne') (by simpa only [ht, zero_pow (by decide : 2 ≠ 0)] using hts.symm)
  have hDnorm : lpNorm (F ∘ Z) 4 (law D) ≤ A / s := by
    apply lpNorm_natCast_le_of_integral_norm_pow_le (k := 4) (by decide) (by positivity) hdLp.aestronglyMeasurable
    simp only [Function.comp_apply, F, norm_norm]
    refine hAmom.trans ?_
    rw [div_pow, div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul (le_self_pow₀ hA (by decide : 4 ≠ 0))
      (pow_le_pow_of_le_one (by positivity) hinv (by decide : 4 ≤ 400)) (by positivity) (by positivity)
  have hHnorm : lpNorm (fun b => (Z b).cutoffHeight) 8 (law D) ≤ B * (Real.log s) ^ 2 := by
    apply lpNorm_natCast_le_of_integral_norm_pow_le (k := 8) (by decide) (by positivity) hhLp.aestronglyMeasurable
    simp only [Real.norm_eq_abs, abs_of_nonneg (ChangedCellTileData.cutoffHeight_nonneg _)]
    refine hBmom.trans ?_
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul (le_self_pow₀ hB (by decide : 8 ≠ 0))
      (pow_le_pow_right₀ hlog (by decide : 12 ≤ 2 * 8)) (by positivity) (by positivity)
  have hEnorm : lpNorm (E₀ ∘ Z) 2 (law D) ≤ E / s := by
    apply lpNorm_natCast_le_of_integral_norm_pow_le (k := 2) (by decide) (by positivity) heLp.aestronglyMeasurable
    simp only [Function.comp_apply, E₀, Real.norm_eq_abs, sq_abs]
    refine hEmom.trans ?_
    rw [div_pow, div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul (le_self_pow₀ hE (by decide : 2 ≠ 0))
      (pow_le_pow_of_le_one (by positivity) hinv (by decide : 2 ≤ 198)) (by positivity) (by positivity)
  have hmulLp : MemLp ((4 : ℝ) • (F ∘ Z)) 4 (law D) := hdLp.const_smul _
  have haddLp := hmulLp.add (memLp_const (μ := law D) (p := 4) (5 : ℝ))
  have hTnorm : lpNorm (T ∘ Z) 4 (law D) ≤ 4 * A + 5 := by
    calc
      _ ≤ lpNorm (((4 : ℝ) • (F ∘ Z)) + fun _ => (5 : ℝ)) 4 (law D) := by
        apply lpNorm_mono_real haddLp
        intro b
        have htrace := CelnewGoodEvent.abs_trace_le_four_mul_l2_norm
          ((Z b).oldAverage ν hν t - CelnewGoodEvent.celnewMeanMatrix d)
        rw [Matrix.trace_sub, CelnewGoodEvent.celnewMeanMatrix_trace] at htrace
        have htri := abs_add_le (((Z b).oldAverage ν hν t).trace - (4 + d)) (4 + d)
        rw [sub_add_cancel, abs_of_nonneg (by linarith : 0 ≤ 4 + d)] at htri
        change |((Z b).oldAverage ν hν t).trace| ≤ 4 * F (Z b) + 5
        dsimp only [F]
        linarith
      _ ≤ lpNorm ((4 : ℝ) • (F ∘ Z)) 4 (law D) + lpNorm (fun _ => (5 : ℝ)) 4 (law D) :=
        lpNorm_add_le hmulLp (by norm_num)
      _ = 4 * lpNorm (F ∘ Z) 4 (law D) + 5 := by simp [lpNorm_const_smul]
      _ ≤ _ := by
        have hle := hDnorm.trans (div_le_self (by positivity : 0 ≤ A) hs₁)
        linarith
  exact CelnewGoodEvent.lpNorm_newMatrix_sub_one_le Z (law D) hν hs ht hts hd
    (by linarith) (by linarith) (by linarith) hdLp hhLp htLp heLp hDnorm hHnorm hTnorm hEnorm

/-- The normalized second-moment estimate for a changed planar cell. The
old average and the error are computed using its actual tiling. -/
theorem exists_lpNorm_planarChangedCell_sub_one_le_of_scales
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (hmix : ConditionalLocalMixing D)
    {C₀ C₁ C₂ C₃ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) :
    ∃ C : ℝ, 0 < C ∧
      let η := planarCellAveragingExponent D hmix
      ∀ (N r : ℕ) (hN : 0 < N) (hr : 0 < r) (z : Lattice), Odd N → Odd r →
      ∀ {R L : ℝ}, 1 ≤ R → ∀ (hRL : R ≤ L) {M K : ℕ}
      (hM : L - 2 ≤ (M : ℝ) + 1) (hK : R - 2 ≤ (K : ℝ) + 1)
      {ν s t a b d : ℝ} (hν : 1 ≤ ν), ν ≤ s → Real.exp 1 ≤ s → t ^ 2 = s⁻¹ →
      0 ≤ d → d ≤ 1 / 4 →
      1 + Real.log (2 + R) ≤ C₀ * s ^ 2 →
      4 ≤ (r : ℝ) → (r : ℝ) ≤ R / 16 →
      (BandMoments.bandJ R L : ℝ) ≤ C₁ * Real.log s →
      9 + Real.logb 2 (2 + (N : ℝ) ^ 2) ≤ C₂ * Real.log s →
      17 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ C₃ * s ^ 2 →
      (r : ℝ) / R ≤ 10 * s ^ (-a) → 3296 ≤ a * S.beta →
      4 * (r + K + 3) ≤ N * r →
      ((r + K + 3 : ℕ) : ℝ) / r ≤ 10 * s ^ b →
      s ^ (max (b + 808 / η) (808 / 4)) ≤ (N : ℝ) →
      let Q := smallSquare r hr
      let B (ω : Ω) := normalizedCellMatrix4 Q
        ((cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q 0).toFun ω) ν (by linarith) t
      (fun i j => ∫ ω, B ω i j ∂law D) = CelnewGoodEvent.celnewMeanMatrix d →
      lpNorm (fun ω => normalizedCellMatrix4 (largeSquare N r hN hr)
        (planarChangedCellTileData hN hr z hRL hM ω).newField ν (by linarith) t - 1) 2 (law D) ≤
        d / 2 + C * ((Real.log s) ^ 2 / s) := by
  obtain ⟨A₀, hA₀, havg⟩ :=
    exists_integral_planarChangedCell_oldAverage_fourth_le_of_scales D E hcross hS hf hmix hC₀
  obtain ⟨B₀, hB₀, hheight⟩ :=
    exists_integral_planarChangedCell_cutoffHeight_pow_le_of_scales S E hcross hS hf 4 (by decide) hC₁ hC₂
  obtain ⟨E₀, hE₀, herr⟩ :=
    exists_integral_planarChangedCell_residualError_sq_le_of_scales S E hcross hS hf hC₀ hC₁ hC₂ hC₃
  let A := max 1 A₀
  let B := max 1 B₀
  let F := max 1 E₀
  have hA : 1 ≤ A := le_max_left _ _
  have hB : 1 ≤ B := le_max_left _ _
  have hF : 1 ≤ F := le_max_left _ _
  refine ⟨A + F + 24 * (B + 4 * B ^ 2) * (4 * A + 5), by positivity, ?_⟩
  intro _ N r hN hr z hodd hro R L hR hRL M K hM hK ν s t a b d hν hνs hs hts hd hd₁
    hlog hr₄ hrR hJ hNlog hrlog hratio hβ hsize hsmall hlarge Q Bcell hmean
  have hν₀ : 0 < ν := by linarith
  have hnorm : ‖CelnewGoodEvent.celnewMeanMatrix d‖ ≤ 2 := by
    calc
      _ = ‖(CelnewGoodEvent.celnewMeanMatrix d - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖CelnewGoodEvent.celnewMeanMatrix d - 1‖ + ‖(1 : Mat)‖ := norm_add_le _ _
      _ ≤ d / 2 + 1 := by simpa using add_le_add_right (CelnewGoodEvent.celnewMeanMatrix_norm_sub_one_le hd) 1
      _ ≤ 2 := by linarith
  apply lpNorm_planarChangedCell_sub_one_le_of_moments D hN hr z hRL hM hν₀ hs hts hd hd₁ hA hB hF
  · have h := havg N r hN hr hodd hro hR hRL hM hK hν hνs hts hlog hsize hsmall hlarge
    dsimp only at h
    rw [show (fun i j => ∫ ω, normalizedCellMatrix4 (smallSquare r hr)
      ((cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) (smallSquare r hr) 0).toFun ω)
        ν hν₀ t i j ∂law D) = CelnewGoodEvent.celnewMeanMatrix d from hmean] at h
    rw [integral_planarChangedCellTileData_eq_origin hN hr D z hRL hM
      (fun W => ‖W.oldAverage ν hν₀ t - CelnewGoodEvent.celnewMeanMatrix d‖ ^ 4)]
    exact (h hnorm).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have hnlog : (4 : ℝ) + 1 + Real.logb 2 (2 + (N : ℝ) ^ 2) ≤ C₂ * Real.log s := by linarith
    have h := (hheight hN hr z hR hRL hM hs hJ hnlog).1
    have hs₁ : 1 ≤ s := (by simp : (1 : ℝ) ≤ Real.exp 1).trans hs
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (Real.log_nonneg hs₁) _))
  · exact (herr N r hN hr z hR hRL hM hK hν hνs hs hts hlog hr₄ hrR hJ hNlog hrlog hratio hβ).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem logb_two_add_sq_le {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 (2 + x ^ 2) ≤ 2 + 2 * Real.log x / Real.log 2 := by
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h0 := zero_lt_one.trans_le hx
  rw [Real.logb]
  apply (div_le_iff₀ h₂).2
  calc
    _ ≤ Real.log ((2 : ℝ) ^ 2 * x ^ 2) := Real.log_le_log (by positivity)
      (by nlinarith only [one_le_pow₀ (n := 2) hx])
    _ = (2 + 2 * Real.log x / Real.log 2) * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ h0.ne'), Real.log_pow, Real.log_pow]
      field_simp
      ring

/-- Bounds for the old cell common to the short and long comparisons. -/
theorem planar_old_cell_scale_bounds {x r : ℕ} {s R c₁ C₁ : ℝ}
    (hc₁ : 0 < c₁) (hs160 : 160 ≤ s) (hsx : s ≤ s ^ x)
    (hr₁ : 1 ≤ (r : ℝ)) (hR : 1 ≤ R)
    (hsF : ((1 + Real.log 10 + Real.log 4 + (x : ℝ)) / c₁) ^ 2 ≤ s)
    (hlo : c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log R) (hhi : 1 + Real.log R ≤ C₁ * s ^ 2)
    (hRlo : s ^ x / 10 ≤ R / r) (hRhi : R / r ≤ 10 * s ^ x) :
    4 ≤ (r : ℝ) ∧ (r : ℝ) ≤ R / 16 ∧ (r : ℝ) / R ≤ 10 * s ^ (-(x : ℝ)) ∧
      1 + Real.log (2 + R) ≤ (C₁ + Real.log 3) * s ^ 2 ∧
      17 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ (19 + 2 * C₁ / Real.log 2) * s ^ 2 := by
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h₃ := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  have hs₁ : 1 ≤ s := by linarith only [hs160]
  have hs := zero_lt_one.trans_le hs₁
  have hlogs : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs]
  have hrp := zero_lt_one.trans_le hr₁
  have hRp := zero_lt_one.trans_le hR
  let F := 1 + Real.log 10 + Real.log 4 + (x : ℝ)
  have hsmall : (r : ℝ) ≤ R / 16 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    have h := (le_div_iff₀ hrp).1 hRlo
    calc
      _ = 16 * (r : ℝ) := by ring
      _ ≤ (s ^ x / 10) * r := by
        apply mul_le_mul_of_nonneg_right _ hrp.le
        exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).2 (by norm_num; linarith [hs160, hsx])
      _ ≤ _ := h
  have hsmall' : (r : ℝ) / R ≤ 10 * s ^ (-(x : ℝ)) := by
    have h := (le_div_iff₀ hrp).1 hRlo
    have h' : (r : ℝ) * s ^ x ≤ 10 * R := by linarith only [h]
    rw [Real.rpow_neg hs.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hs _)]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hRp).2 h'
  have hfour : 4 ≤ (r : ℝ) := by
    apply (Real.log_le_log_iff (by norm_num) hrp).1
    have hlogR := Real.log_le_log hRp ((div_le_iff₀ hrp).1 hRhi)
    rw [Real.log_mul (by positivity) hrp.ne', Real.log_mul (by norm_num) (pow_ne_zero _ hs.ne'), Real.log_pow s] at hlogR
    have hF2 : F ≤ c₁ * Real.sqrt s := by
      rw [mul_comm]
      exact (div_le_iff₀ hc₁).1 (Real.le_sqrt_of_sq_le hsF)
    have hs32 : s ^ (3 / 2 : ℝ) = Real.sqrt s * s := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hs, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hh : F * s ≤ c₁ * s ^ (3 / 2 : ℝ) := by
      rw [hs32, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hF2 hs.le
    have hv : 1 + Real.log 10 + Real.log 4 + (x : ℝ) * Real.log s ≤ F * s := by
      dsimp only [F]
      nlinarith only [mul_le_mul_of_nonneg_left hlogs (Nat.cast_nonneg (α := ℝ) x),
        mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ 1 + Real.log 10 + Real.log 4 by positivity)]
    linarith only [hh, hv, hlo, hlogR]
  refine ⟨hfour, hsmall, hsmall', ?_, ?_⟩
  · have h := Real.log_le_log (by positivity : 0 < 2 + R) (show 2 + R ≤ 3 * R by linarith)
    rw [Real.log_mul (by norm_num) hRp.ne'] at h
    nlinarith only [h, hhi, mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hs₁) h₃.le]
  · have hh := logb_two_add_sq_le hr₁
    have hle := Real.log_le_log hrp (show (r : ℝ) ≤ R by linarith only [hsmall, hRp])
    have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show Real.log r ≤ C₁ * s ^ 2 by linarith only [hle, hhi]) (by norm_num : (0 : ℝ) ≤ 2)) h₂.le
    have h19 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hs₁) (by norm_num : (0 : ℝ) ≤ 19)
    calc
      _ ≤ 19 * s ^ 2 + 2 * (C₁ * s ^ 2) / Real.log 2 := by linarith only [hh, hmul, h19]
      _ = _ := by ring

end
end SquareIce.FiniteCell.ShortInterval
