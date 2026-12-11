import SquareIce.Analysis.PlanarLongBlockVariation

/-! # Flux error for the constant datum on an intermediate square -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set
open scoped ENNReal NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.FiniteCell.Grid
open SquareIce.Components
open SquareIce.Analysis.O3WideCorrectorMacroMoments
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem lpNorm_fluxProduct_le
    {m n : ℝ≥0∞} [ENNReal.HolderTriple m m n] (hn : 1 ≤ n)
    {g c f p : α → ℝ} {δ B C ε : ℝ}
    (hg : MemLp (fun ω => g ω - c ω) m μ ∧ lpNorm (fun ω => g ω - c ω) m μ ≤ δ)
    (hf : MemLp f m μ ∧ lpNorm f m μ ≤ B)
    (hc : MemLp c m μ ∧ lpNorm c m μ ≤ C)
    (hp : MemLp (fun ω => f ω - p ω) m μ ∧ lpNorm (fun ω => f ω - p ω) m μ ≤ ε) :
    let d := fun ω => g ω * f ω - c ω * p ω
    MemLp d n μ ∧ lpNorm d n μ ≤ δ * B + C * ε := by
  intro d
  have h : d = (g - c) * f + c * (f - p) := by
    funext ω
    simp only [d, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  rw [h]
  have h₁ : MemLp ((g - c) * f) n μ := hf.1.mul' hg.1
  have h₂ : MemLp (c * (f - p)) n μ := hp.1.mul' hc.1
  refine ⟨h₁.add h₂, (lpNorm_add_le h₁ hn).trans ?_⟩
  exact add_le_add
    ((lpNorm_mul_le hg.1 hf.1).trans (mul_le_mul hg.2 hf.2 lpNorm_nonneg (lpNorm_nonneg.trans hg.2)))
    ((lpNorm_mul_le hc.1 hp.1).trans (mul_le_mul hc.2 hp.2 lpNorm_nonneg (lpNorm_nonneg.trans hc.2)))

private theorem lpNorm_faceFlux_le {n : ℝ≥0∞} (hn : 1 ≤ n)
    {g c f f' p p' : α → ℝ} {A : ℝ}
    (h : MemLp (fun ω => g ω * f ω - c ω * p ω) n μ ∧
      lpNorm (fun ω => g ω * f ω - c ω * p ω) n μ ≤ A)
    (h' : MemLp (fun ω => g ω * f' ω - c ω * p' ω) n μ ∧
      lpNorm (fun ω => g ω * f' ω - c ω * p' ω) n μ ≤ A) :
    let d := fun ω => g ω * ((f ω + f' ω) / 2) - c ω * ((p ω + p' ω) / 2)
    MemLp d n μ ∧ lpNorm d n μ ≤ A := by
  intro d
  have hd : d = (2 : ℝ)⁻¹ • ((g * f - c * p) + (g * f' - c * p')) := by
    funext ω
    simp only [d, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  rw [hd]
  refine ⟨(h.1.add h'.1).const_smul _, ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_left ((lpNorm_add_le h.1 hn).trans
    (add_le_add h.2 h'.2)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans ?_
  linarith

private theorem lpNorm_adjacentFaceSum_sub_le {n : ℝ≥0∞} (hn : 1 ≤ n)
    {N : ℕ} (i : Fin (N + 1))
    (u v : α → Fin N → ℝ) {A k : ℝ} (hA : 0 ≤ A) (hk : |k| ≤ 2)
    (h : ∀ j : Fin N, j.val ≤ i.val → i.val ≤ j.val + 1 →
      MemLp (fun ω => u ω j - v ω j) n μ ∧ lpNorm (fun ω => u ω j - v ω j) n μ ≤ A) :
    let d := fun ω => k * adjacentFaceSum (u ω) i - k * adjacentFaceSum (v ω) i
    MemLp d n μ ∧ lpNorm d n μ ≤ 4 * A := by
  intro d
  let a := fun ω => if hi : i.val < N then u ω ⟨i.val, hi⟩ - v ω ⟨i.val, hi⟩ else 0
  let b := fun ω => if hi : 0 < i.val then
    u ω ⟨i.val - 1, by omega⟩ - v ω ⟨i.val - 1, by omega⟩ else 0
  have ha : MemLp a n μ ∧ lpNorm a n μ ≤ A := by
    dsimp only [a]
    split
    · exact h _ le_rfl (by simp)
    · exact ⟨MemLp.zero, by simpa using hA⟩
  have hb : MemLp b n μ ∧ lpNorm b n μ ≤ A := by
    dsimp only [b]
    split
    · exact h _ (by simp) (by simp; omega)
    · exact ⟨MemLp.zero, by simpa using hA⟩
  have hd : d = k • (a + b) := by
    funext ω
    simp only [d, a, b, adjacentFaceSum, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    split_ifs <;> ring
  rw [hd]
  refine ⟨(ha.1.add hb.1).const_smul k, ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs]
  refine (mul_le_mul hk ((lpNorm_add_le ha.1 hn).trans (add_le_add ha.2 hb.2))
    lpNorm_nonneg (by norm_num)).trans ?_
  linarith


/-- On a boundary edge the stream uses a single face, with doubled weight.
On an interior edge both adjacent faces contribute. In either case only
values at distance at most one enter the error. -/
theorem lpNorm_streamOperator_sub_constant_edge_le
    {m n : ℝ≥0∞} [ENNReal.HolderTriple m m n] (hn : 1 ≤ n)
    (U : Rect) (g : α → Face U → ℝ) (c : α → ℝ)
    (F : α → EdgeField U) (p : α → EuclideanSpace ℝ (Fin 2))
    (e : Edge U) {δ B C ε : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hc : MemLp c m μ ∧ lpNorm c m μ ≤ C)
    (hg : ∀ z : Face U, lInfinityDist (z.1.val, z.2.val) (edgeBase e) ≤ 1 →
      MemLp (fun ω => g ω z - c ω) m μ ∧ lpNorm (fun ω => g ω z - c ω) m μ ≤ δ)
    (hf : ∀ a : Edge U, MemLp (fun ω => F ω a) m μ ∧ lpNorm (fun ω => F ω a) m μ ≤ B)
    (hp : ∀ a : Edge U, lInfinityDist (edgeBase a) (edgeBase e) ≤ 1 →
      MemLp (fun ω => F ω a - datumConstant U (p ω) a) m μ ∧
      lpNorm (fun ω => F ω a - datumConstant U (p ω) a) m μ ≤ ε) :
    let d := fun ω => streamOperator U (g ω) (F ω) e -
      streamOperator U (fun _ => c ω) (datumConstant U (p ω)) e
    MemLp d n μ ∧ lpNorm d n μ ≤ 4 * (δ * B + C * ε) := by
  have hC := lpNorm_nonneg.trans hc.2
  have hA : 0 ≤ δ * B + C * ε := by positivity
  have hdist (x y u v : ℕ) (h : x ≤ u + 1 ∧ u ≤ x + 1 ∧ y ≤ v + 1 ∧ v ≤ y + 1) :
      lInfinityDist (x, y) (u, v) ≤ 1 := by
    simp only [lInfinityDist, max_le_iff, abs_le, Int.cast_sub, Int.cast_natCast]
    have h' : (x : ℝ) ≤ u + 1 ∧ (u : ℝ) ≤ x + 1 ∧ (y : ℝ) ≤ v + 1 ∧ (v : ℝ) ≤ y + 1 := by exact_mod_cast h
    rcases h' with ⟨hx, hu, hy, hv⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [hx, hu, hy, hv]
  cases e with
  | inl e =>
    simp only [(streamOperator_apply_adjacentFaces U _ _).1]
    apply lpNorm_adjacentFaceSum_sub_le hn _ _ _ hA
    · unfold coordWeight
      split <;> norm_num
    intro j hj hj'
    have hg' := hg (e.1, j) (hdist _ _ _ _ (by simp; omega))
    apply lpNorm_faceFlux_le hn
    · exact lpNorm_fluxProduct_le hn hg' (hf _) hc
        (hp (Sum.inr (e.1.castSucc, j)) (hdist _ _ _ _ (by simp; omega)))
    · exact lpNorm_fluxProduct_le hn hg' (hf _) hc
        (hp (Sum.inr (e.1.succ, j)) (hdist _ _ _ _ (by simp; omega)))
  | inr e =>
    simp only [(streamOperator_apply_adjacentFaces U _ _).2]
    apply lpNorm_adjacentFaceSum_sub_le hn _ _ _ hA
    · unfold coordWeight
      split <;> norm_num
    intro j hj hj'
    have hg' := hg (j, e.2) (hdist _ _ _ _ (by simp; omega))
    apply lpNorm_faceFlux_le hn
    · exact lpNorm_fluxProduct_le hn hg' (hf _) hc
        (hp (Sum.inl (j, e.2.castSucc)) (hdist _ _ _ _ (by simp; omega)))
    · exact lpNorm_fluxProduct_le hn hg' (hf _) hc
        (hp (Sum.inl (j, e.2.succ)) (hdist _ _ _ _ (by simp; omega)))


/-- With the flux datum equal to the block average of the residual,
the error on each old tile is controlled by variations along parallel
edges and by the oscillation of the stream near the enclosing square. -/
theorem lpNorm_sub_blockMean_flux_le
    {W N r : ℕ} (hW : 0 < W) (hN : 0 < N) (hr : 0 < r)
    (F J : α → EdgeField (largeSquare (W * N) r (Nat.mul_pos hW hN) hr))
    (g : α → Face (largeSquare (W * N) r (Nat.mul_pos hW hN) hr) → ℝ)
    (c : α → ℝ) (q : Fin (W * N) × Fin (W * N))
    {δ B C ε η : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hc : MemLp c 4 μ ∧ lpNorm c 4 μ ≤ C)
    (hg : ∀ z : Face (largeSquare (W * N) r (Nat.mul_pos hW hN) hr),
      lInfinityDist (z.1.val, z.2.val) ((q.1.val * r : ℕ), (q.2.val * r : ℕ)) ≤
        ((N * r : ℕ) : ℝ) + 1 →
      MemLp (fun ω => g ω z - c ω) 4 μ ∧ lpNorm (fun ω => g ω z - c ω) 4 μ ≤ δ)
    (hF : ∀ e, MemLp (fun ω => F ω e) 4 μ ∧ lpNorm (fun ω => F ω e) 4 μ ≤ B)
    (hF' : ∀ e e', edgeDirection e = edgeDirection e' →
      lInfinityDist (edgeBase e) (edgeBase e') ≤ 2 * ((N * r : ℕ) : ℝ) + 1 →
      MemLp (fun ω => F ω e - F ω e') 4 μ ∧
        (eLpNorm (fun ω => F ω e - F ω e') 4 μ).toReal ≤ ε)
    (hJ' : ∀ e e', edgeDirection e = edgeDirection e' →
      lInfinityDist (edgeBase e) (edgeBase e') ≤ ((N * r : ℕ) : ℝ) →
      MemLp (fun ω => J ω e - J ω e') 2 μ ∧
        (eLpNorm (fun ω => J ω e - J ω e') 2 μ).toReal ≤ η) :
    let U := largeSquare (W * N) r (Nat.mul_pos hW hN) hr
    let Q := smallSquare r hr
    let P := fun ω => blockMeanDatum W N r hW hN hr (F ω)
      (J ω - streamOperator U (g ω) (F ω)) (enclosingTile q)
    let Y := fun ω => restrictTileEdge (W * N) r (Nat.mul_pos hW hN) hr q (J ω) -
      datumConstant Q (WithLp.snd (P ω)) -
      streamOperator Q (fun _ => c ω) (datumConstant Q (WithLp.fst (P ω)))
    MemLp Y 2 μ ∧ lpNorm Y 2 μ ≤ 2 * (η + 4 * (δ * B + C * ε)) := by
  intro U Q P Y
  have hC := lpNorm_nonneg.trans hc.2
  have hEq : U = largeSquare W (N * r) hW (Nat.mul_pos hN hr) := by
    simp only [U, largeSquare, partitionSquare, Nat.mul_assoc]
  let T := smallSquare (N * r) (Nat.mul_pos hN hr)
  let G (ω : α) := restrictTileEdge W (N * r) hW (Nat.mul_pos hN hr) (enclosingTile q) (hEq ▸ F ω)
  let H (ω : α) := restrictTileEdge W (N * r) hW (Nat.mul_pos hN hr) (enclosingTile q)
    (hEq ▸ (J ω - streamOperator U (g ω) (F ω)))
  let p (ω : α) := datumMean T (G ω)
  let A (a : Edge T) : Edge U :=
    hEq.symm ▸ tileEdge W (N * r) hW (Nat.mul_pos hN hr) (enclosingTile q) a
  have hdirA (a : Edge T) : edgeDirection (A a) = edgeDirection a := by
    dsimp only [A]
    rw [edgeDirection_cast]
    cases a <;> rfl
  let E := tileEdge (W * N) r (Nat.mul_pos hW hN) hr q
  have hdist (e : Edge Q) (a : Edge T) :
      dist (edgeBase (E e)) (edgeBase (A a)) ≤ ((N * r : ℕ) : ℝ) := by
    dsimp only [A]
    rw [edgeBase_cast, ← lInfinityDist_eq_dist]
    exact lInfinityDist_tileEdge_enclosingTile_le hW hN hr q e a
  let e₀ : Edge Q := Sum.inl (⟨0, hr⟩, ⟨0, by simp [Q, partitionSquare]⟩)
  have hcorner : edgeBase (E e₀) = (((q.1.val * r : ℕ) : ℤ), ((q.2.val * r : ℕ) : ℤ)) := rfl
  let _ : ENNReal.HolderTriple 4 4 2 := holderSame (p := 4) (q := 2) (by norm_num) (by norm_num)
  have hflux (a : Edge T) := lpNorm_streamOperator_sub_constant_edge_le
    (m := 4) (n := 2) (by norm_num) U g c F p (A a)
    hδ hB hε hc (fun z hz => hg z (by
      rw [lInfinityDist_eq_dist, ← hcorner]
      rw [lInfinityDist_eq_dist] at hz
      exact (dist_triangle _ (edgeBase (A a)) _).trans (by
        rw [dist_comm (edgeBase (A a)), add_comm]
        exact add_le_add (hdist e₀ a) hz))) hF
  have hp (a : Edge T) (b : Edge U) (hb : lInfinityDist (edgeBase b) (edgeBase (A a)) ≤ 1) :
      MemLp (fun ω => F ω b - datumConstant U (p ω) b) 4 μ ∧
      lpNorm (fun ω => F ω b - datumConstant U (p ω) b) 4 μ ≤ ε := by
    have he (ω : α) : datumConstant U (p ω) b = datumMean T (G ω) (edgeDirection b) := by
      cases b <;> rfl
    simp_rw [he]
    apply lpNorm_sub_datumMean_apply_le (by norm_num) T _ G
    intro a' ha'
    have hG (ω : α) : G ω a' = F ω (A a') := cast_edgeField_apply hEq (F ω) _
    simp_rw [hG]
    apply hF' _ _ (ha'.trans (hdirA _).symm)
    rw [lInfinityDist_eq_dist]
    rw [lInfinityDist_eq_dist] at hb
    refine (dist_triangle _ (edgeBase (A a)) _).trans ?_
    have h := dist_triangle (edgeBase (A a)) (edgeBase (E e₀)) (edgeBase (A a'))
    rw [dist_comm (edgeBase (A a)) (edgeBase (E e₀))] at h
    linarith only [h, hb, hdist e₀ a, hdist e₀ a']
  apply lpNorm_edgeField_le_of_edges Q Y (p := 1) (by decide)
    (B := η + 4 * (δ * B + C * ε)) (by positivity)
  intro e
  let X := fun ω => J ω (E e) - gaugeMap (c ω) (p ω).ofLp (edgeDirection (E e))
  have hdir : edgeDirection (E e) = edgeDirection e := by cases e <;> rfl
  have hY (ω : α) : Y ω e = X ω - datumMean T (H ω) (edgeDirection (E e)) := by
    change J ω (E e) - datumConstant Q (datumMean T (H ω)) e -
      streamOperator Q (fun _ => c ω) (constantField Q (p ω).ofLp) e = _
    rw [streamOperator_const_constant, sub_right_comm]
    dsimp only [X]
    rw [hdir]
    cases e <;> rfl
  simp_rw [hY]
  apply lpNorm_sub_datumMean_apply_le (by norm_num) T _ H
  intro a ha
  have hdir' : edgeDirection (E e) = edgeDirection (A a) := ha.trans (hdirA _).symm
  have hJ := hJ' _ _ hdir' (by rw [lInfinityDist_eq_dist]; exact hdist e a)
  have hK := hflux a (hp a)
  let d := fun ω => streamOperator U (g ω) (F ω) (A a) -
    streamOperator U (fun _ => c ω) (datumConstant U (p ω)) (A a)
  have he : (fun ω => X ω - H ω a) = (fun ω => J ω (E e) - J ω (A a)) + d := by
    funext ω
    have hH : H ω a = J ω (A a) - streamOperator U (g ω) (F ω) (A a) :=
      cast_edgeField_apply hEq _ _
    have hK' : streamOperator U (fun _ => c ω) (datumConstant U (p ω)) (A a) =
        gaugeMap (c ω) (p ω).ofLp (edgeDirection (A a)) := by
      change streamOperator U (fun _ => c ω) (constantField U (p ω).ofLp) (A a) = _
      rw [streamOperator_const_constant]
      cases A a <;> rfl
    simp only [X, d, Pi.add_apply, hH, hK', hdir']
    ring
  rw [he]
  refine ⟨hJ.1.add hK.1, ?_⟩
  rw [toReal_eLpNorm (hJ.1.add hK.1).aestronglyMeasurable]
  refine (lpNorm_add_le hJ.1 (by norm_num)).trans (add_le_add ?_ hK.2)
  rw [← toReal_eLpNorm hJ.1.aestronglyMeasurable]
  exact hJ.2

open SquareIce.TorusLimit
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

private theorem lpNorm_pow_eq {E : Type*} [NormedAddCommGroup E] {k : ℕ} (hk : 0 < k)
    {f : α → E} (hf : MemLp f (k : ℝ≥0∞) μ) :
    lpNorm f (k : ℝ≥0∞) μ ^ k = ∫ ω, ‖f ω‖ ^ k ∂μ := by
  rw [← toReal_eLpNorm hf.aestronglyMeasurable, ← Lp.norm_toLp f hf,
    SquareIce.Analysis.norm_Lp_pow_eq_integral hk]
  exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun x => ‖x‖ ^ k))

/-- For arbitrary faces of the full square the difference of the two
cumulative cutoffs is the stream on the interval. -/
theorem planarChangedCellTileData_sub_apply {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1)
    (ω : Ω) (z : Face (largeSquare n r hn hr)) :
    let T := planarChangedCellTileData hn hr 0 hRL hM
    ((T ω).newField - (T ω).oldField) z =
      (phaseField (Ioc R L) M
        (by rw [preimage_add_two_Ioc]; exact fun _ h => (mem_Ioc.mp h).2.trans hM)).toFun
          ω.2 ω.1 (z.1.val, z.2.val) := by
  simpa only [Pi.sub_apply, planarChangedCellTileData, RealRadiusCutoff.cellData,
    phaseField_apply_eq_cylinder, cylinder_Iic_eq_dual, RealRadiusCutoff.phaseField,
    RealRadiusCutoff.phaseValue, RealRadiusCutoff.value, zero_add] using
    (phaseField_Ioc_eq_sub_Iic hRL hM ω.2 ω.1 (z.1.val, z.2.val)).symm

theorem exists_lpNorm_planar_increment_eight_le
    {D : StationaryModel}
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {C₁ : ℝ} (_hC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n r : ℕ} (hn : 0 < n) (hr : 0 < r) {R L : ℝ}, 1 ≤ R →
      ∀ (hRL : R ≤ L) {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1) {s : ℝ}, 1 ≤ s →
      (BandMoments.bandJ R L : ℝ) ≤ C₁ * s ^ 2 →
      ∀ z : Face (largeSquare n r hn hr),
      let T := planarChangedCellTileData hn hr 0 hRL hM
      let g := fun ω => ((T ω).newField - (T ω).oldField) z
      MemLp g 8 (law D) ∧ lpNorm g 8 (law D) ≤ C * s := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_planarBand_and_cutoff_factorial_bounds D E hcross hS hf
  have hB₀ := zero_lt_one.trans_le hB
  let K := A * (B * C₁) ^ 4 * ((2 * 4 : ℕ).factorial : ℝ)
  let C := max 1 K
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨C, hC₀, ?_⟩
  intro n r hn hr R L hR hRL M hM s hs hJ z T g
  have hs₀ := zero_lt_one.trans_le hs
  have hm : MemLp g 8 (law D) :=
    (planarChangedCellObservable hn hr 0 hRL hM (fun t => (t.newField - t.oldField) z)).memLp_comp 8 id
  refine ⟨hm, (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) (by decide : 8 ≠ 0)).mp ?_⟩
  have hpow := lpNorm_pow_eq (k := 8) (by decide) hm
  norm_num only [Nat.cast_ofNat, Real.norm_eq_abs] at hpow
  rw [hpow]
  dsimp only [g, T]
  simp only [planarChangedCellTileData_sub_apply, show (8 : ℕ) = 2 * 4 from rfl,
    BandMoments.abs_pow_two_mul]
  have hI : (fun r : ℝ => r + 2) ⁻¹' Ioc R L ⊆ Iic ((M : ℝ) + 1) := by
    rw [preimage_add_two_Ioc]
    exact fun _ h => (mem_Ioc.mp h).2.trans hM
  let J := (BandMoments.bandJ R L : ℝ)
  have hj : 0 ≤ J := Nat.cast_nonneg _
  have hmom (x : Lattice) :
      (∫ ω, cylinder (Ioc R L) (RealRadiusCutoff.candidates M x) x ω ^ (2 * 4) ∂D.π) ≤
        A * (B * J) ^ 4 * ((2 * 4 : ℕ).factorial : ℝ) := by
    simpa only [BandMoments.abs_pow_two_mul] using (h 4 (by decide)).1 R L hR hRL M hM x
  refine (integral_phaseField_pow_le D (Ioc R L) M (2 * 4) hI hmom (z.1.val, z.2.val)).trans ?_
  calc
    _ ≤ A * (B * (C₁ * s ^ 2)) ^ 4 * ((2 * 4 : ℕ).factorial : ℝ) := by gcongr
    _ = K * s ^ (2 * 4) := by dsimp only [K]; ring
    _ ≤ (C * s) ^ (2 * 4) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
        (le_self_pow₀ hC (by decide))) (by positivity)


private theorem exists_square_for_pair {a : ℕ} {x y : Lattice}
    (h : lInfinityDist x y ≤ (a : ℝ) + 1) :
    let ha : 0 < a + 2 := by omega
    ∃ z : Lattice, ∃ f g : Face (smallSquare (a + 2) ha),
      tileFacePosition (N := 1) one_pos ha z (0, 0) f = x ∧
      tileFacePosition (N := 1) one_pos ha z (0, 0) g = y := by
  intro ha
  simp only [lInfinityDist, max_le_iff, abs_le] at h
  have hx : -((a : ℤ) + 1) ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ (a : ℤ) + 1 := by exact_mod_cast h.1
  have hy : -((a : ℤ) + 1) ≤ x.2 - y.2 ∧ x.2 - y.2 ≤ (a : ℤ) + 1 := by exact_mod_cast h.2
  let z := (min x.1 y.1, min x.2 y.2)
  refine ⟨z, (⟨(x.1 - z.1).toNat, ?_⟩, ⟨(x.2 - z.2).toNat, ?_⟩),
    (⟨(y.1 - z.1).toNat, ?_⟩, ⟨(y.2 - z.2).toNat, ?_⟩), ?_, ?_⟩
  all_goals
    simp [tileFacePosition, tileFace, tileIndex, z, smallSquare, partitionSquare] <;>
      omega

/-- The full-square stream is almost constant across any block enlarged
by one layer of faces. The centre may be at any fine tile corner. -/
theorem exists_lpNorm_planar_block_oscillation_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n r b : ℕ} (hn : 0 < n) (hr : 0 < r)
      {R L : ℝ}, 1 ≤ R → ∀ (hRL : R ≤ L) {M : ℕ}
      (hM : L - 2 ≤ (M : ℝ) + 1) {s a : ℝ}, 1 ≤ s →
      4 ≤ ((b + 2 : ℕ) : ℝ) → ((b + 2 : ℕ) : ℝ) ≤ R / 16 →
      (BandMoments.bandJ R L : ℝ) ≤ C₁ * s ^ 2 →
      5 + Real.logb 2 (2 + ((b + 2 : ℕ) : ℝ) ^ 2) ≤ C₂ * s ^ 2 →
      ((b + 2 : ℕ) : ℝ) / R ≤ 10 * s ^ (-a) → 824 ≤ a * S.beta →
      ∀ (q : Fin n × Fin n) (z : Face (largeSquare n r hn hr)),
      lInfinityDist (z.1.val, z.2.val) ((q.1.val * r : ℕ), (q.2.val * r : ℕ)) ≤
        (b : ℝ) + 1 →
      let T := planarChangedCellTileData hn hr 0 hRL hM
      let d := fun ω => ((T ω).newField - (T ω).oldField) z - (T ω).shearCentre q
      MemLp d 4 (law D) ∧ lpNorm d 4 (law D) ≤ C * s⁻¹ ^ 100 := by
  obtain ⟨A, hA, h⟩ := exists_integral_planarChangedCell_oscillation_pow_le_of_quadratic_scales
    S E hcross hS hf 4 (by decide) hC₁ hC₂
  let K := max 1 A
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨2 * K, by positivity, ?_⟩
  intro n r b hn hr R L hR hRL M hM s a hs hb₄ hbR hJ hcard hratio hβ q z hz T d
  have hs₀ := zero_lt_one.trans_le hs
  have hm : MemLp d 4 (law D) :=
    (planarChangedCellObservable hn hr 0 hRL hM
      (fun t => (t.newField - t.oldField) z - t.shearCentre q)).memLp_comp 4 id
  have hb : 0 < b + 2 := by omega
  obtain ⟨x, f, g, hfx, hgx⟩ := exists_square_for_pair hz
  let T' := planarChangedCellTileData (N := 1) one_pos hb x hRL hM
  let u := fun ω => (T' ω).oscillation (0, 0)
  have hu : MemLp u 4 (law D) :=
    memLp_planarChangedCell_oscillation one_pos hb D x (0, 0) hRL hM _
  have hpoint (ω : Ω) : |d ω| ≤ 2 * u ω := by
    let z₀ := tileFace n r hn hr q (⟨0, hr⟩, ⟨0, hr⟩)
    have hf' : (T' ω).increment (0, 0) f = ((T ω).newField - (T ω).oldField) z := by
      rw [planarChangedCellTileData_increment, planarChangedCellTileData_sub_apply, hfx]
    have hg' : (T' ω).increment (0, 0) g = ((T ω).newField - (T ω).oldField) z₀ := by
      rw [planarChangedCellTileData_increment, planarChangedCellTileData_sub_apply, hgx]
      rfl
    have h₁ := (T' ω).abs_increment_sub_centre_le_oscillation (0, 0) f
    have h₂ := (T' ω).abs_increment_sub_centre_le_oscillation (0, 0) g
    rw [hf', abs_le] at h₁
    rw [hg', abs_le] at h₂
    change |((T ω).newField - (T ω).oldField) z -
      ((T ω).newField - (T ω).oldField) z₀| ≤ 2 * (T' ω).oscillation (0, 0)
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂]
  have hnorm : lpNorm u 4 (law D) ≤ K * s⁻¹ ^ 100 := by
    apply (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) (by decide : 4 ≠ 0)).mp
    have hu' := lpNorm_pow_eq (k := 4) (by decide) hu
    norm_num only [Nat.cast_ofNat, Real.norm_eq_abs] at hu'
    rw [hu']
    simp only [show (4 : ℕ) = 2 * 2 from rfl, BandMoments.abs_pow_two_mul]
    refine (h one_pos hb x (0, 0) hR hRL hM hs hb₄ hbR hJ
      (by norm_num at hcard ⊢; exact hcard) hratio (by norm_num; exact hβ)).trans ?_
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_self_pow₀ hK (by decide))) (by positivity)
  refine ⟨hm, ?_⟩
  calc
    _ ≤ lpNorm ((2 : ℝ) • u) 4 (law D) := lpNorm_mono_real (hu.const_smul _) hpoint
    _ ≤ _ := by
      rw [lpNorm_const_smul, coe_nnnorm, show ‖(2 : ℝ)‖ = 2 by norm_num, mul_assoc]
      exact mul_le_mul_of_nonneg_left hnorm (by norm_num)


theorem lpNorm_streamOperator_edge_four_le
    (U : Rect) (g : α → Face U → ℝ) (F : α → EdgeField U)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ z, MemLp (fun ω => g ω z) 8 μ ∧ lpNorm (fun ω => g ω z) 8 μ ≤ A)
    (hF : ∀ e, MemLp (fun ω => F ω e) 8 μ ∧ lpNorm (fun ω => F ω e) 8 μ ≤ B)
    (e : Edge U) :
    let d := fun ω => streamOperator U (g ω) (F ω) e
    MemLp d 4 μ ∧ lpNorm d 4 μ ≤ 4 * (A * B) := by
  let _ : ENNReal.HolderTriple 8 8 4 := holderSame (p := 8) (q := 4) (by norm_num) (by norm_num)
  have h := lpNorm_streamOperator_sub_constant_edge_le (μ := μ)
    (m := 8) (n := 4) (by norm_num) U g (fun _ => 0) F (fun _ => 0) e
    hA hB hB (C := 0) ⟨MemLp.zero, by simp⟩
    (fun z _ => by simpa only [sub_zero] using hg z)
    hF (fun a _ => by simpa only [map_zero, edgeField_zero_apply, sub_zero] using hF a)
  simpa only [map_zero, edgeField_zero_apply, sub_zero, zero_mul, add_zero] using h

end
end SquareIce.FiniteCell.ShortInterval
