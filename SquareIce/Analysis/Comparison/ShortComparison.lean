import SquareIce.Analysis.Occupation.FiniteSetMaximum
import SquareIce.Analysis.FiniteCell.CellChangedCutoffComparison
import SquareIce.Components.Radius.RadiusCutoffCellData
import SquareIce.Components.Radius.RealPlanarRadiusMasking
import SquareIce.Components.Radius.PlanarRadiusBandMoments

/-!
# Short comparison of planar radius cutoffs

On each tile the constant used in the comparison is the cutoff increment
at the lower-left face. The protective circuit bounds its oscillation.
-/

open MeasureTheory Set
open scoped ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.FiniteCell.Grid
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented StationaryCellTrial
open SquareIce.ComponentBandBridge O3FiniteSetMaximum SaturatedActualPhase
open SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable {N r : ℕ} (hN : 0 < N) (hr : 0 < r)

private def lowerLeftFace : Face (smallSquare r hr) := (⟨0, hr⟩, ⟨0, hr⟩)

def tileFacePosition (z : Lattice) (q : Fin N × Fin N)
    (f : Face (smallSquare r hr)) : Lattice :=
  z + ((↑(tileFace N r hN hr q f).1.val : ℤ), (↑(tileFace N r hN hr q f).2.val : ℤ))

private lemma tileFacePosition_mem_box (z : Lattice) (q : Fin N × Fin N)
    (f : Face (smallSquare r hr)) :
    tileFacePosition hN hr z q f ∈
      centeredFaceBox (tileFacePosition hN hr z q (lowerLeftFace hr)) r := by
  have hf₁ : f.1.val < r := f.1.isLt
  have hf₂ : f.2.val < r := f.2.isLt
  rw [mem_centeredFaceBox]
  simp only [tileFacePosition, tileFace, tileIndex, lowerLeftFace, Nat.add_zero,
    Prod.fst_add, Prod.snd_add, Nat.cast_add]
  omega

/-- The two cumulative planar fields on the large cell and the increment
at the lower-left face of each tile. -/
def planarChangedCellTileData (z : Lattice)
    {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1)
    (b : PhaseAugmented.Ω) : ChangedCellTileData N r hN hr :=
  let old := (RealRadiusCutoff.cellData (Iic (R - 2)) M
    (Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hM)) (largeSquare N r hN hr) z).toFun b
  let new := (RealRadiusCutoff.cellData (Iic (L - 2)) M (Iic_subset_Iic.mpr hM)
    (largeSquare N r hN hr) z).toFun b
  ⟨old, new, fun q =>
    restrictTileFace N r hN hr q new (lowerLeftFace hr) -
      restrictTileFace N r hN hr q old (lowerLeftFace hr)⟩

/-- Translation shifts the two cutoff fields and the checkerboard phase
together, including the cutoff increment at each tile corner. -/
theorem planarChangedCellTileData_eq_augTranslate
    (z : Lattice) {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1)
    (b : PhaseAugmented.Ω) :
    planarChangedCellTileData hN hr z hRL hM b =
      planarChangedCellTileData hN hr 0 hRL hM (augTranslate z b) := by
  have hcell (I : Set ℝ) (hI : I ⊆ Iic ((M : ℝ) + 1)) :
      (RealRadiusCutoff.cellData I M hI (largeSquare N r hN hr) z).toFun b =
        (RealRadiusCutoff.cellData I M hI (largeSquare N r hN hr) 0).toFun (augTranslate z b) := by
    funext f
    let x : Lattice := ((f.1.val : ℤ), (f.2.val : ℤ))
    let F := RealRadiusCutoff.phaseField I M hI
    change F.toFun b.2 b.1 (z + x) =
      F.toFun (phaseIncrement z + b.2) (translate z b.1) (0 + x)
    rw [zero_add, add_comm (phaseIncrement z), add_comm z x]
    exact (F.covariant b.2 z b.1 x).symm
  simp only [planarChangedCellTileData, hcell]

/-- The expectation of a planar changed-cell observable is translation
invariant under the augmented law. -/
theorem integral_planarChangedCellTileData_eq_origin
    (D : StationaryModel) (z : Lattice) {R L : ℝ} (hRL : R ≤ L)
    {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1) (F : ChangedCellTileData N r hN hr → ℝ) :
    (∫ b, F (planarChangedCellTileData hN hr z hRL hM b) ∂law D) =
      ∫ b, F (planarChangedCellTileData hN hr 0 hRL hM b) ∂law D := by
  simp_rw [planarChangedCellTileData_eq_augTranslate hN hr z hRL hM]
  exact MeasurePreserving.integral_comp' (f := augTranslateEquiv z)
    (measurePreserving_augTranslate D z)
    (fun b => F (planarChangedCellTileData hN hr 0 hRL hM b))

theorem planarChangedCellTileData_increment
    (z : Lattice) {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1)
    (b : PhaseAugmented.Ω) (q : Fin N × Fin N) (f : Face (smallSquare r hr)) :
    (planarChangedCellTileData hN hr z hRL hM b).increment q f =
      (phaseField (Ioc R L) M
        (by rw [preimage_add_two_Ioc]; exact fun _ h => (mem_Ioc.mp h).2.trans hM)).toFun
          b.2 b.1 (tileFacePosition hN hr z q f) := by
  simpa only [ChangedCellTileData.increment, ChangedCellTileData.newTile,
    ChangedCellTileData.oldTile, planarChangedCellTileData, restrictTileFace,
    RealRadiusCutoff.cellData, phaseField_apply_eq_cylinder, cylinder_Iic_eq_dual,
    RealRadiusCutoff.phaseField, RealRadiusCutoff.phaseValue, RealRadiusCutoff.value,
    tileFacePosition] using
    (phaseField_Ioc_eq_sub_Iic hRL hM b.2 b.1 (tileFacePosition hN hr z q f)).symm

/-- A contiguous block of old tiles uses the same corner increments as the
corresponding tiles of the larger square. -/
theorem planarChangedCell_cutoffHeight_le_of_nested
    {P : ℕ} (hP : 0 < P) (z₀ : Lattice) (j : Fin P × Fin P)
    {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1) (b : PhaseAugmented.Ω) :
    let z : Lattice :=
      z₀ + (((j.1.val : ℤ) * (N * r : ℕ)), ((j.2.val : ℤ) * (N * r : ℕ)))
    (planarChangedCellTileData hN hr z hRL hM b).cutoffHeight ≤
      (planarChangedCellTileData (Nat.mul_pos hP hN) hr z₀ hRL hM b).cutoffHeight := by
  intro z
  let U := planarChangedCellTileData hN hr z hRL hM b
  let V := planarChangedCellTileData (Nat.mul_pos hP hN) hr z₀ hRL hM b
  let f (q : Fin N × Fin N) : Fin (P * N) × Fin (P * N) :=
    (tileIndex j.1 q.1, tileIndex j.2 q.2)
  have hx (q : Fin N × Fin N) :
      tileFacePosition hN hr z q (lowerLeftFace hr) =
        tileFacePosition (Nat.mul_pos hP hN) hr z₀ (f q) (lowerLeftFace hr) := by
    simp only [z, f, tileFacePosition, tileFace, tileIndex, lowerLeftFace, Nat.add_zero,
      Nat.cast_mul, Nat.cast_add]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  have hc (q : Fin N × Fin N) : U.shearCentre q = V.shearCentre (f q) := by
    change U.increment q (lowerLeftFace hr) = V.increment (f q) (lowerLeftFace hr)
    dsimp only [U, V]
    rw [planarChangedCellTileData_increment hN hr z hRL hM b q,
      planarChangedCellTileData_increment (Nat.mul_pos hP hN) hr z₀ hRL hM b (f q), hx]
  change U.cutoffHeight ≤ V.cutoffHeight
  unfold ChangedCellTileData.cutoffHeight
  apply Finset.sup'_le
  intro q _
  rw [hc q]
  exact V.abs_shearCentre_le_cutoffHeight (f q)

private theorem oscillation_eq_norm {z : Lattice}
    {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1)
    (b : PhaseAugmented.Ω) (q : Fin N × Fin N) :
    let ψ := (phaseField (Ioc R L) M
      (by rw [preimage_add_two_Ioc]; exact fun _ h => (mem_Ioc.mp h).2.trans hM)).toFun b.2 b.1
    (planarChangedCellTileData hN hr z hRL hM b).oscillation q =
      ‖fun f => ψ (tileFacePosition hN hr z q f) -
        ψ (tileFacePosition hN hr z q (lowerLeftFace hr))‖ := by
  let T := planarChangedCellTileData hN hr z hRL hM b
  have hq : T.shearCentre q = T.increment q (lowerLeftFace hr) := rfl
  have hfield := planarChangedCellTileData_increment hN hr z hRL hM b q
  change T.oscillation q = _
  rw [show (fun f => _ - _) = (fun f => T.increment q f - T.shearCentre q) by
    funext f
    rw [hq, hfield f, hfield (lowerLeftFace hr)]]
  let g (f : Face (smallSquare r hr)) := T.increment q f - T.shearCentre q
  change T.oscillation q = ‖g‖
  refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg (T.oscillation_nonneg q)).2 ?_)
  · unfold ChangedCellTileData.oscillation
    exact Finset.sup'_le _ _ fun f _ => by simpa only [g, Real.norm_eq_abs] using norm_le_pi_norm g f
  · intro f
    simpa only [g, Real.norm_eq_abs] using T.abs_increment_sub_centre_le_oscillation q f

/-- The short-comparison oscillation on each actual tile is bounded by its
higher height moment and the probability that the circuit fails. -/
theorem integral_planarChangedCell_oscillation_pow_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (z : Lattice) (q : Fin N × Fin N) (p : ℕ) (hp : 0 < p)
    {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1)
    (hr₄ : 4 ≤ (r : ℝ)) (hrR : (r : ℝ) ≤ R / 16) :
    let ψ (b : PhaseAugmented.Ω) := (phaseField (Ioc R L) M
      (by rw [preimage_add_two_Ioc]; exact fun _ h => (mem_Ioc.mp h).2.trans hM)).toFun b.2 b.1
    (∫ b, (planarChangedCellTileData hN hr z hRL hM b).oscillation q ^ p ∂law D) ≤
      2 ^ p * Real.sqrt (∫ b, ‖fun f => ψ b (tileFacePosition hN hr z q f)‖ ^ (2 * p) ∂law D) *
        Real.sqrt (2 * ((r : ℝ) / (R / 8)) ^ S.beta) := by
  simp_rw [oscillation_eq_norm hN hr hRL hM]
  exact integral_planarCutoffOscillation_pow_le S hr₄ (by linarith : (r : ℝ) ≤ (R / 8) / 2)
    (by linarith : 1 + 2 * (R / 8) ≤ R)
    (by rw [preimage_add_two_Ioc]; exact fun _ h => (mem_Ioc.mp h).2.trans hM)
    (tileFacePosition hN hr z q) (lowerLeftFace hr) (tileFacePosition_mem_box hN hr z q) p hp

private theorem integral_phaseField_pi_norm_pow_le_of_factorial
    (D : StationaryModel) (F : BoundedCovariantPhaseFaceField)
    {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Lattice) {p : ℕ} (hp : 1 ≤ p)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hmom : ∀ (y : Lattice) (k : ℕ), 1 ≤ k →
      (∫ b : PhaseAugmented.Ω, (F.toFun b.2 b.1 y) ^ (2 * k) ∂law D) ≤
        A * B ^ k * ((2 * k).factorial : ℝ)) :
    (∫ b : PhaseAugmented.Ω, ‖fun i => F.toFun b.2 b.1 (x i)‖ ^ (2 * p) ∂law D) ≤
      (1 + A) * (16 * B) ^ p * ((p : ℝ) + 1 + Real.logb 2 (2 + (Fintype.card ι : ℝ))) ^ (2 * p) := by
  let X (i : ι) (b : PhaseAugmented.Ω) := F.toFun b.2 b.1 (x i)
  have hmeas (i : ι) : Measurable (X i) := by
    apply measurable_from_prod_countable_left
    intro σ
    exact F.measurable_toFun σ (x i)
  have hint (i : ι) (k : ℕ) : Integrable (fun b => X i b ^ (2 * k)) (law D) := by
    apply (integrable_const (F.bound ^ (2 * k))).mono' ((hmeas i).pow_const _).aestronglyMeasurable
    apply ae_of_all
    intro b
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (F.norm_le b.2 b.1 (x i)) _
  have h := integral_finiteSetMaxSq_pow_le_of_factorial (law D)
    (Finset.univ : Finset ι) Finset.univ_nonempty X (fun i _ => hmeas i) (fun i _ => hint i) hp hA hB
    (fun i _ => hmom (x i))
  simp only [finiteSetMaxSq_univ_eq_norm_sq, ← pow_mul, Finset.card_univ] at h
  exact h

/-- The maximum of the cumulative cutoff over the faces of a cell. -/
theorem integral_planarCellHeightMaximum_pow_le
    (D : StationaryModel) (U : Rect) (z : Lattice) {p : ℕ} (hp : 1 ≤ p) {L : ℝ} {M : ℕ}
    (hM : L - 2 ≤ (M : ℝ) + 1) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hmom : ∀ (x : Lattice) (k : ℕ), 1 ≤ k →
      (∫ ω, |cylinder (Iic L) (RealRadiusCutoff.candidates M x) x ω| ^ (2 * k) ∂D.π) ≤
        A * B ^ k * ((2 * k).factorial : ℝ)) :
    let g := (RealRadiusCutoff.cellData (Iic (L - 2)) M (Iic_subset_Iic.mpr hM) U z).toFun
    (∫ b, cellHeightMaximum U (g b) ^ (2 * p) ∂law D) ≤
      (1 + A) * (16 * B) ^ p * ((p : ℝ) + 1 + Real.logb 2 (2 + (Fintype.card (Face U) : ℝ))) ^ (2 * p) := by
  intro g
  have hI : (fun r : ℝ => r + 2) ⁻¹' Iic L ⊆ Iic ((M : ℝ) + 1) := by
    rw [preimage_add_two_Iic]
    exact Iic_subset_Iic.mpr hM
  let F := phaseField (Iic L) M hI
  let x (f : Face U) : Lattice := z + ((f.1.val : ℤ), (f.2.val : ℤ))
  let _ : Nonempty (Face U) := ⟨(⟨0, U.hm⟩, ⟨0, U.hn⟩)⟩
  have he (b : PhaseAugmented.Ω) : cellHeightMaximum U (g b) = ‖g b‖ := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (g b) i
    · apply (pi_norm_le_iff_of_nonneg (cellHeightMaximum_nonneg U (g b))).2
      intro i
      simpa only [Real.norm_eq_abs] using abs_le_cellHeightMaximum U (g b) i
  simp_rw [he]
  simpa [g, F, x, RealPlanarRadiusCutoff.phaseField, preimage_add_two_Iic,
    RealRadiusCutoff.cellData] using
    integral_phaseField_pi_norm_pow_le_of_factorial D F x hp hA hB
    (fun y k hk => integral_phaseField_pow_le D (Iic L) M (2 * k) hI
      (fun v => by simpa only [BandMoments.abs_pow_two_mul] using hmom v k hk) y)

/-- The second moment of the maximum for the fixed-cutoff comparison. -/
theorem integral_planarCellHeightMaximum_sq_le
    (D : StationaryModel) (U : Rect) (z : Lattice) {L : ℝ} {M : ℕ}
    (hM : L - 2 ≤ (M : ℝ) + 1) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hmom : ∀ (x : Lattice) (k : ℕ), 1 ≤ k →
      (∫ ω, |cylinder (Iic L) (RealRadiusCutoff.candidates M x) x ω| ^ (2 * k) ∂D.π) ≤
        A * B ^ k * ((2 * k).factorial : ℝ)) :
    let g := (RealRadiusCutoff.cellData (Iic (L - 2)) M (Iic_subset_Iic.mpr hM) U z).toFun
    (∫ b, cellHeightMaximum U (g b) ^ 2 ∂law D) ≤
      (1 + A) * (16 * B) * (2 + Real.logb 2 (2 + (Fintype.card (Face U) : ℝ))) ^ 2 := by
  simpa only [Nat.cast_one, pow_one, Nat.mul_one, show (1 + 1 : ℝ) = 2 by norm_num] using
    integral_planarCellHeightMaximum_pow_le D U z (p := 1) (by decide) hM hA hB hmom

private theorem cutoffHeight_eq_phaseField_norm
    (z : Lattice) {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1)
    (hI : (fun r : ℝ => r + 2) ⁻¹' Ioc R L ⊆ Iic ((M : ℝ) + 1)) (b : PhaseAugmented.Ω) :
    (planarChangedCellTileData hN hr z hRL hM b).cutoffHeight =
      ‖fun q => (phaseField (Ioc R L) M hI).toFun b.2 b.1
        (tileFacePosition hN hr z q (lowerLeftFace hr))‖ := by
  let f (q : Fin N × Fin N) := (phaseField (Ioc R L) M hI).toFun b.2 b.1
    (tileFacePosition hN hr z q (lowerLeftFace hr))
  let q₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  let _ : Nonempty (Fin N × Fin N) := ⟨q₀⟩
  have hcentre (q : Fin N × Fin N) : (planarChangedCellTileData hN hr z hRL hM b).shearCentre q = f q :=
    planarChangedCellTileData_increment hN hr z hRL hM b q (lowerLeftFace hr)
  unfold ChangedCellTileData.cutoffHeight
  simp_rw [hcentre]
  refine le_antisymm (Finset.sup'_le _ _ fun q _ => ?_) ?_
  · simpa only [Real.norm_eq_abs] using norm_le_pi_norm f q
  · have hnonneg : 0 ≤ Finset.sup' Finset.univ Finset.univ_nonempty (fun q => |f q|) :=
      (abs_nonneg (f q₀)).trans (Finset.le_sup' (fun q => |f q|) (Finset.mem_univ q₀))
    apply (pi_norm_le_iff_of_nonneg hnonneg).2
    intro q
    simpa only [Real.norm_eq_abs] using Finset.le_sup' (fun q => |f q|) (Finset.mem_univ q)

/-- A real observable of both cutoff fields on the same cell has finite
range, including the corner increments and every tile oscillation. -/
def planarChangedCellObservable (z : Lattice) {R L : ℝ} (hRL : R ≤ L)
    {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1) (F : ChangedCellTileData N r hN hr → ℝ) :
    FiniteRangeMap PhaseAugmented.Ω ℝ :=
  let U := largeSquare N r hN hr
  let A := RealRadiusCutoff.cellData (Iic (R - 2)) M
    (Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hM)) U z
  let B := RealRadiusCutoff.cellData (Iic (L - 2)) M (Iic_subset_Iic.mpr hM) U z
  let G : FiniteRangeMap PhaseAugmented.Ω ((Face U → ℝ) × (Face U → ℝ)) := {
    toFun := fun b => (A.toFun b, B.toFun b)
    measurable_toFun := A.measurable_toFun.prodMk B.measurable_toFun
    finite_range := (A.finite_range.prod B.finite_range).subset (by
      rintro _ ⟨b, rfl⟩
      exact ⟨⟨b, rfl⟩, ⟨b, rfl⟩⟩)
  }
  G.map fun g => F ⟨g.1, g.2, fun q =>
    restrictTileFace N r hN hr q g.2 (lowerLeftFace hr) -
      restrictTileFace N r hN hr q g.1 (lowerLeftFace hr)⟩

theorem memLp_planarChangedCell_cutoffHeight
    (D : StationaryModel) (z : Lattice) {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1)
    (p : ℝ≥0∞) :
    MemLp (fun b => (planarChangedCellTileData hN hr z hRL hM b).cutoffHeight) p (law D) :=
  (planarChangedCellObservable hN hr z hRL hM ChangedCellTileData.cutoffHeight).memLp_comp p id

theorem memLp_planarChangedCell_oscillation
    (D : StationaryModel) (z : Lattice) (q : Fin N × Fin N)
    {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1) (p : ℝ≥0∞) :
    MemLp (fun b => (planarChangedCellTileData hN hr z hRL hM b).oscillation q) p (law D) :=
  (planarChangedCellObservable hN hr z hRL hM (fun A => A.oscillation q)).memLp_comp p id

/-- A moment of the maximum on the actual tiles bounds its upper tail. -/
theorem measureReal_planarChangedCell_cutoffHeight_gt_le
    (D : StationaryModel) (z : Lattice) {R L : ℝ} (hRL : R ≤ L)
    {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1) (p : ℕ) {C B J : ℝ}
    (hB : 0 < B) (hJ : 0 < J)
    (h : (∫ b, (planarChangedCellTileData hN hr z hRL hM b).cutoffHeight ^ (2 * p) ∂law D) ≤
      C * B ^ p * J ^ (2 * p)) :
    (law D).real {b | Real.sqrt (2 * B) * J < (planarChangedCellTileData hN hr z hRL hM b).cutoffHeight} ≤
      C * (1 / 2 : ℝ) ^ p := by
  let H (b : PhaseAugmented.Ω) := (planarChangedCellTileData hN hr z hRL hM b).cutoffHeight
  let x := Real.sqrt (2 * B) * J
  have hx : 0 < x := mul_pos (Real.sqrt_pos.2 (by positivity)) hJ
  have hp : 0 < x ^ (2 * p) := pow_pos hx _
  have hset : {b | x < H b} ⊆ {b | x ^ (2 * p) ≤ H b ^ (2 * p)} :=
    fun b hb => pow_le_pow_left₀ hx.le (le_of_lt hb) _
  have hn (b : PhaseAugmented.Ω) : ‖H b‖ = H b :=
    Real.norm_of_nonneg (planarChangedCellTileData hN hr z hRL hM b).cutoffHeight_nonneg
  have hi : Integrable (fun b => H b ^ (2 * p)) (law D) := by
    have hh : MemLp H ((2 * p : ℕ) : ℝ≥0∞) (law D) :=
      memLp_planarChangedCell_cutoffHeight hN hr D z hRL hM _
    simpa only [hn] using hh.integrable_norm_pow'
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := law D)
    (f := fun b => H b ^ (2 * p))
    (ae_of_all _ fun b => pow_nonneg ((planarChangedCellTileData hN hr z hRL hM b).cutoffHeight_nonneg) _)
      hi (x ^ (2 * p))
  apply (le_of_mul_le_mul_left ?_ hp)
  calc
    x ^ (2 * p) * (law D).real {b | x < H b} ≤ ∫ b, H b ^ (2 * p) ∂law D :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hset) hp.le).trans hmark
    _ ≤ C * B ^ p * J ^ (2 * p) := h
    _ = x ^ (2 * p) * (C * (1 / 2 : ℝ) ^ p) := by
      have hxpow : x ^ (2 * p) = (2 * B) ^ p * J ^ (2 * p) := by
        rw [show x = Real.sqrt (2 * B) * J from rfl, mul_pow, pow_mul (Real.sqrt (2 * B)),
          Real.sq_sqrt (by positivity)]
      rw [hxpow, mul_pow (2 : ℝ)]
      have h₂ : (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p = 1 := by rw [← mul_pow]; norm_num
      calc
        _ = (2 ^ p * (1 / 2 : ℝ) ^ p) * (C * B ^ p * J ^ (2 * p)) := by rw [h₂, one_mul]
        _ = _ := by ring

/-- At logarithmic band width and polynomially many tiles, the maximum
of the cutoff increments at the tile corners has the stated logarithmic tail. -/
theorem measureReal_planarChangedCell_cutoffHeight_log_tail
    (D : StationaryModel) (z : Lattice) {R L : ℝ} (hRL : R ≤ L)
    {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1)
    {s A B C₁ C₂ : ℝ} (hs : Real.exp 1 ≤ s) (hA : 0 ≤ A) (hB : 0 < B)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hwidth : B ≤ C₁ * Real.log s)
    (hcard : Real.logb 2 (2 + (N : ℝ) ^ 2) ≤ C₂ * Real.log s)
    (hmom : ∀ p : ℕ, 1 ≤ p →
      (∫ b, (planarChangedCellTileData hN hr z hRL hM b).cutoffHeight ^ (2 * p) ∂law D) ≤
        A * B ^ p * ((p : ℝ) + 1 + Real.logb 2 (2 + (N : ℝ) ^ 2)) ^ (2 * p)) :
    (law D).real {b | Real.sqrt (2 * C₁) * (3 + C₂) * (Real.log s) ^ 3 <
      (planarChangedCellTileData hN hr z hRL hM b).cutoffHeight} ≤
      A * Real.exp (-Real.log 2 * (Real.log s) ^ 2) := by
  let u := Real.log s
  let p := ⌈u ^ 2⌉₊
  let J := (p : ℝ) + 1 + Real.logb 2 (2 + (N : ℝ) ^ 2)
  have hu : 1 ≤ u := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hs
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hsq : u ≤ u ^ 2 := by nlinarith [mul_nonneg hu₀ (sub_nonneg.mpr hu)]
  have hple : u ^ 2 ≤ (p : ℝ) := Nat.le_ceil _
  have hpge : (p : ℝ) ≤ u ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg u)).le
  have hp : 1 ≤ p := by exact_mod_cast hu.trans (hsq.trans hple)
  have hJ : 0 < J := by
    dsimp only [J]
    have h := Real.logb_nonneg (b := 2) (by norm_num)
      (show (1 : ℝ) ≤ 2 + (N : ℝ) ^ 2 by nlinarith only [sq_nonneg (N : ℝ)])
    linarith [Nat.cast_nonneg (α := ℝ) p]
  have hJle : J ≤ (3 + C₂) * u ^ 2 := by
    dsimp only [J]
    change Real.logb 2 (2 + (N : ℝ) ^ 2) ≤ C₂ * u at hcard
    nlinarith only [hpge, hcard, hu, hsq, mul_le_mul_of_nonneg_left hsq hC₂]
  have hroot : Real.sqrt (2 * B) ≤ Real.sqrt (2 * C₁) * u := by
    calc
      _ ≤ Real.sqrt ((2 * C₁) * u ^ 2) := by
        apply Real.sqrt_le_sqrt
        change B ≤ C₁ * u at hwidth
        nlinarith only [hwidth, mul_le_mul_of_nonneg_left hsq hC₁]
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hu₀]
  have hcap : Real.sqrt (2 * B) * J ≤ Real.sqrt (2 * C₁) * (3 + C₂) * u ^ 3 := by
    calc
      _ ≤ (Real.sqrt (2 * C₁) * u) * ((3 + C₂) * u ^ 2) :=
        mul_le_mul hroot hJle hJ.le (by positivity)
      _ = _ := by ring
  have hTail := measureReal_planarChangedCell_cutoffHeight_gt_le hN hr D z hRL hM p hB hJ (hmom p hp)
  refine (measureReal_mono ?_).trans (hTail.trans ?_)
  · intro b hb
    exact hcap.trans_lt hb
  · apply mul_le_mul_of_nonneg_left _ hA
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div],
      ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    change (p : ℝ) * (-Real.log 2) ≤ -Real.log 2 * u ^ 2
    nlinarith only [mul_le_mul_of_nonneg_right hple (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

/-- The global maximum of the comparison constants uses one face per tile. -/
theorem integral_planarChangedCell_cutoffHeight_pow_le
    (D : StationaryModel) (z : Lattice) {p : ℕ} (hp : 1 ≤ p)
    {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    (∀ (x : Lattice) (k : ℕ), 1 ≤ k →
      (∫ ω, cylinder (Ioc R L) (RealRadiusCutoff.candidates M x) x ω ^ (2 * k) ∂D.π) ≤
        A * B ^ k * ((2 * k).factorial : ℝ)) →
    (∫ b, (planarChangedCellTileData hN hr z hRL hM b).cutoffHeight ^ (2 * p) ∂law D) ≤
      (1 + A) * (16 * B) ^ p * ((p : ℝ) + 1 + Real.logb 2 (2 + (N : ℝ) ^ 2)) ^ (2 * p) := by
  intro hmom
  have hI : (fun r : ℝ => r + 2) ⁻¹' Ioc R L ⊆ Iic ((M : ℝ) + 1) := by
    rw [preimage_add_two_Ioc]
    exact fun _ h => (mem_Ioc.mp h).2.trans hM
  let ψ := phaseField (Ioc R L) M hI
  let x (q : Fin N × Fin N) := tileFacePosition hN hr z q (lowerLeftFace hr)
  let q₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  let _ : Nonempty (Fin N × Fin N) := ⟨q₀⟩
  simp_rw [cutoffHeight_eq_phaseField_norm hN hr z hRL hM hI]
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, ← pow_two] using
    integral_phaseField_pi_norm_pow_le_of_factorial D ψ x hp hA hB
      (fun y k hk => integral_phaseField_pow_le D (Ioc R L) M (2 * k) hI (fun v => hmom v k hk) y)

/-- The circuit estimate and the finite-set moment bound on the r^2 tile
faces. -/
theorem integral_planarChangedCell_oscillation_pow_le_of_factorial
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (z : Lattice) (q : Fin N × Fin N) {p : ℕ} (hp : 1 ≤ p)
    {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1)
    (hr₄ : 4 ≤ (r : ℝ)) (hrR : (r : ℝ) ≤ R / 16)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    (∀ (x : Lattice) (k : ℕ), 1 ≤ k →
      (∫ ω, cylinder (Ioc R L) (RealRadiusCutoff.candidates M x) x ω ^ (2 * k) ∂D.π) ≤
        A * B ^ k * ((2 * k).factorial : ℝ)) →
    (∫ b, (planarChangedCellTileData hN hr z hRL hM b).oscillation q ^ p ∂law D) ≤
      2 ^ p * Real.sqrt ((1 + A) * (16 * B) ^ p *
        ((p : ℝ) + 1 + Real.logb 2 (2 + (r : ℝ) ^ 2)) ^ (2 * p)) *
          Real.sqrt (2 * ((r : ℝ) / (R / 8)) ^ S.beta) := by
  intro hmom
  have hI : (fun r : ℝ => r + 2) ⁻¹' Ioc R L ⊆ Iic ((M : ℝ) + 1) := by
    rw [preimage_add_two_Ioc]
    exact fun _ h => (mem_Ioc.mp h).2.trans hM
  let ψ := phaseField (Ioc R L) M hI
  let _ : Nonempty (Face (smallSquare r hr)) := ⟨lowerLeftFace hr⟩
  have hmaximum := integral_phaseField_pi_norm_pow_le_of_factorial D ψ
    (tileFacePosition hN hr z q) hp hA hB
      (fun y k hk => integral_phaseField_pow_le D (Ioc R L) M (2 * k) hI (fun v => hmom v k hk) y)
  have hcard : Fintype.card (Face (smallSquare r hr)) = r * r := by
    change Fintype.card (Fin r × Fin r) = _
    simp only [Fintype.card_prod, Fintype.card_fin]
  rw [hcard, Nat.cast_mul, ← pow_two] at hmaximum
  refine (integral_planarChangedCell_oscillation_pow_le hN hr S z q p hp hRL hM hr₄ hrR).trans ?_
  gcongr

/-- Uniform moments for the two maxima in the short comparison. The only
probabilistic inputs are the component sign law and crossing estimates. -/
theorem exists_planarChangedCell_moment_bounds
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
      (z : Lattice) {R L : ℝ}, 1 ≤ R → ∀ (hRL : R ≤ L)
      {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1) (p : ℕ), 1 ≤ p →
      let J : ℝ := BandMoments.bandJ R L
      let T := planarChangedCellTileData hN hr z hRL hM
      (∫ b, (T b).cutoffHeight ^ (2 * p) ∂law D) ≤
        (1 + A) * (16 * (B * J)) ^ p *
          ((p : ℝ) + 1 + Real.logb 2 (2 + (N : ℝ) ^ 2)) ^ (2 * p) ∧
      (4 ≤ (r : ℝ) → (r : ℝ) ≤ R / 16 → ∀ q : Fin N × Fin N,
        (∫ b, (T b).oscillation q ^ p ∂law D) ≤
          2 ^ p * Real.sqrt ((1 + A) * (16 * (B * J)) ^ p *
            ((p : ℝ) + 1 + Real.logb 2 (2 + (r : ℝ) ^ 2)) ^ (2 * p)) *
              Real.sqrt (2 * ((r : ℝ) / (R / 8)) ^ S.beta)) := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_planarBand_and_cutoff_factorial_bounds D E hcross hS hf
  refine ⟨A, B, hA, hB, ?_⟩
  intro N r hN hr z R L hR hRL M hM p hp J T
  have hJ : 0 < J := by
    change (0 : ℝ) < (BandMoments.bandJ R L : ℝ)
    exact_mod_cast (show 0 < BandMoments.bandJ R L by unfold BandMoments.bandJ; omega)
  have hBJ : 0 < B * J := mul_pos (zero_lt_one.trans_le hB) hJ
  have hmom (x : Lattice) (k : ℕ) (hk : 1 ≤ k) :
      (∫ ω, cylinder (Ioc R L) (RealRadiusCutoff.candidates M x) x ω ^ (2 * k) ∂D.π) ≤
        A * (B * J) ^ k * ((2 * k).factorial : ℝ) := by
    simpa only [BandMoments.abs_pow_two_mul] using (h k hk).1 R L hR hRL M hM x
  exact ⟨integral_planarChangedCell_cutoffHeight_pow_le hN hr D z hp hRL hM hA.le hBJ hmom,
    fun hr₄ hrR q => integral_planarChangedCell_oscillation_pow_le_of_factorial
      hN hr S z q hp hRL hM hr₄ hrR hA.le hBJ hmom⟩

/-- The oscillation moment on an old tile for intervals containing at most
a constant times the square of the symmetric coefficient in dyadic bands. -/
theorem exists_integral_planarChangedCell_oscillation_pow_le_of_quadratic_scales
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (p : ℕ) (hp : 1 ≤ p) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N r : ℕ} (hN : 0 < N) (hr : 0 < r) (z : Lattice) (q : Fin N × Fin N)
      {R L : ℝ}, 1 ≤ R → ∀ (hRL : R ≤ L)
      {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1) {s a : ℝ}, 1 ≤ s →
      4 ≤ (r : ℝ) → (r : ℝ) ≤ R / 16 →
      (BandMoments.bandJ R L : ℝ) ≤ C₁ * s ^ 2 →
      (p : ℝ) + 1 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ C₂ * s ^ 2 →
      (r : ℝ) / R ≤ 10 * s ^ (-a) → 206 * (p : ℝ) ≤ a * S.beta →
      (∫ b, (planarChangedCellTileData hN hr z hRL hM b).oscillation q ^ p ∂law D) ≤
        C * s⁻¹ ^ (100 * p) := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_planarChangedCell_moment_bounds S E hcross hS hf
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  let D₁ := (1 + A) * (16 * (B * C₁)) ^ p * C₂ ^ (2 * p)
  let D₂ : ℝ := 2 * (80 : ℝ) ^ S.beta
  have hD₁ : 0 < D₁ := by dsimp only [D₁]; positivity
  have hD₂ : 0 < D₂ := by dsimp only [D₂]; positivity
  refine ⟨2 ^ p * Real.sqrt D₁ * Real.sqrt D₂, by positivity, ?_⟩
  intro N r hN hr z q R L hR hRL M hM s a hs hr₄ hrR hJ hK hradius hrate
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  let J : ℝ := BandMoments.bandJ R L
  let K := (p : ℝ) + 1 + Real.logb 2 (2 + (r : ℝ) ^ 2)
  have hK₀ : 0 ≤ K := by
    have hx : 1 ≤ (2 : ℝ) + (r : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (r : ℝ)]
    dsimp only [K]
    linarith [Nat.cast_nonneg (α := ℝ) p, Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx]
  have hJ₀ : 0 ≤ J := Nat.cast_nonneg _
  have hwidth : 16 * (B * J) ≤ (16 * (B * C₁)) * s ^ 2 := by
    change J ≤ C₁ * s ^ 2 at hJ
    calc
      _ ≤ 16 * (B * (C₁ * s ^ 2)) := by gcongr
      _ = _ := by ring
  have hm : (1 + A) * (16 * (B * J)) ^ p * K ^ (2 * p) ≤ D₁ * (s ^ (3 * p)) ^ 2 := by
    calc
      _ ≤ (1 + A) * ((16 * (B * C₁)) * s ^ 2) ^ p * (C₂ * s ^ 2) ^ (2 * p) := by gcongr
      _ = D₁ * ((s ^ 2) ^ p * (s ^ 2) ^ (2 * p)) := by
        rw [mul_pow (16 * (B * C₁)), mul_pow C₂]
        dsimp only [D₁]
        ring
      _ = _ := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
        congr 2
        omega
  have hfprob : 2 * ((r : ℝ) / (R / 8)) ^ S.beta ≤ D₂ * (s⁻¹ ^ (103 * p)) ^ 2 := by
    have hr' : (r : ℝ) / (R / 8) ≤ 80 * s ^ (-a) := by
      rw [div_div_eq_mul_div, mul_comm (r : ℝ) (8 : ℝ), mul_div_assoc]
      simpa only [← mul_assoc, show (8 : ℝ) * 10 = 80 by norm_num] using
        mul_le_mul_of_nonneg_left hradius (by norm_num : (0 : ℝ) ≤ 8)
    calc
      _ ≤ 2 * (80 * s ^ (-a)) ^ S.beta :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr' S.beta_pos.le) (by norm_num)
      _ = D₂ * s ^ ((-a) * S.beta) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hs₀.le, ← mul_assoc]
      _ ≤ D₂ * s ^ (-((206 * p : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hD₂.le
        apply Real.rpow_le_rpow_of_exponent_le hs
        push_cast
        linarith only [hrate]
      _ = _ := by
        rw [Real.rpow_neg hs₀.le, Real.rpow_natCast, ← inv_pow, ← pow_mul]
        congr 2
        omega
  refine ((h hN hr z hR hRL hM p hp).2 hr₄ hrR q).trans ?_
  calc
    _ ≤ 2 ^ p * Real.sqrt (D₁ * (s ^ (3 * p)) ^ 2) *
        Real.sqrt (D₂ * (s⁻¹ ^ (103 * p)) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by positivity))
        (Real.sqrt_le_sqrt hfprob) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul hD₁.le, Real.sqrt_mul hD₂.le, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
      have he : s ^ (3 * p) * s⁻¹ ^ (103 * p) = s⁻¹ ^ (100 * p) := by
        rw [show 103 * p = 100 * p + 3 * p by omega, pow_add]
        calc
          _ = (s * s⁻¹) ^ (3 * p) * s⁻¹ ^ (100 * p) := by rw [mul_pow]; ring
          _ = _ := by rw [mul_inv_cancel₀ hs₀.ne', one_pow, one_mul]
      calc
        _ = (2 ^ p * Real.sqrt D₁ * Real.sqrt D₂) * (s ^ (3 * p) * s⁻¹ ^ (103 * p)) := by ring
        _ = _ := by rw [he]


/-- The protective-circuit bound gives the small oscillation moment at the
short-comparison scales. The exponent condition permits every moment used
in the comparison. -/
theorem exists_integral_planarChangedCell_oscillation_pow_le_of_scales
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (p : ℕ) (hp : 1 ≤ p) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N r : ℕ} (hN : 0 < N) (hr : 0 < r) (z : Lattice) (q : Fin N × Fin N)
      {R L : ℝ}, 1 ≤ R → ∀ (hRL : R ≤ L)
      {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1) {s a : ℝ}, 1 ≤ s →
      4 ≤ (r : ℝ) → (r : ℝ) ≤ R / 16 →
      (BandMoments.bandJ R L : ℝ) ≤ C₁ * s →
      (p : ℝ) + 1 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ C₂ * s ^ 2 →
      (r : ℝ) / R ≤ 10 * s ^ (-a) → 206 * (p : ℝ) ≤ a * S.beta →
      (∫ b, (planarChangedCellTileData hN hr z hRL hM b).oscillation q ^ p ∂law D) ≤
        C * s⁻¹ ^ (100 * p) := by
  obtain ⟨C, hC, h⟩ :=
    exists_integral_planarChangedCell_oscillation_pow_le_of_quadratic_scales S E hcross hS hf p hp hC₁ hC₂
  refine ⟨C, hC, ?_⟩
  intro N r hN hr z q R L hR hRL M hM s a hs hr₄ hrR hJ hK hradius hrate
  exact h hN hr z q hR hRL hM hs hr₄ hrR
    (hJ.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hs (by decide : 2 ≠ 0)) hC₁.le)) hK hradius hrate

/-- The moment of the maximum at the tile corners grows as the appropriate
power of the logarithm on the short-comparison scales. -/
theorem exists_integral_planarChangedCell_cutoffHeight_pow_le_of_scales
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (p : ℕ) (hp : 1 ≤ p) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N r : ℕ} (hN : 0 < N) (hr : 0 < r) (z : Lattice) {R L : ℝ}, 1 ≤ R → ∀ (hRL : R ≤ L)
      {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1) {s : ℝ}, Real.exp 1 ≤ s →
      (BandMoments.bandJ R L : ℝ) ≤ C₁ * Real.log s →
      (p : ℝ) + 1 + Real.logb 2 (2 + (N : ℝ) ^ 2) ≤ C₂ * Real.log s →
      (∫ b, (planarChangedCellTileData hN hr z hRL hM b).cutoffHeight ^ (2 * p) ∂law D) ≤
        C * (Real.log s) ^ (3 * p) ∧
      (∫ b, (planarChangedCellTileData hN hr z hRL hM b).cutoffHeight ^ (2 * p) ∂law D) ≤
        (C * 2 ^ (3 * p)) * s ^ (2 * p) := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_planarChangedCell_moment_bounds S E hcross hS hf
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  let C := (1 + A) * (16 * (B * C₁)) ^ p * C₂ ^ (2 * p)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro N r hN hr z R L hR hRL M hM s hs hJ hK
  have hs₀ : 0 < s := (Real.exp_pos 1).trans_le hs
  have hs₁ : 1 ≤ s := (by simp : (1 : ℝ) ≤ Real.exp 1).trans hs
  have hlog : 0 ≤ Real.log s := Real.log_nonneg hs₁
  let J : ℝ := BandMoments.bandJ R L
  let K := (p : ℝ) + 1 + Real.logb 2 (2 + (N : ℝ) ^ 2)
  have hK₀ : 0 ≤ K := by
    have hx : 1 ≤ (2 : ℝ) + (N : ℝ) ^ 2 := by nlinarith [sq_nonneg (N : ℝ)]
    dsimp only [K]
    linarith [Nat.cast_nonneg (α := ℝ) p, Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx]
  have hJ₀ : 0 ≤ J := Nat.cast_nonneg _
  have hwidth : 16 * (B * J) ≤ (16 * (B * C₁)) * Real.log s := by
    calc
      _ ≤ 16 * (B * (C₁ * Real.log s)) := by gcongr
      _ = _ := by ring
  have hm := (h hN hr z hR hRL hM p hp).1
  have hfirst : (∫ b, (planarChangedCellTileData hN hr z hRL hM b).cutoffHeight ^ (2 * p) ∂law D) ≤
      C * (Real.log s) ^ (3 * p) := by
    refine hm.trans ?_
    calc
      _ ≤ (1 + A) * ((16 * (B * C₁)) * Real.log s) ^ p * (C₂ * Real.log s) ^ (2 * p) := by gcongr
      _ = C * ((Real.log s) ^ p * (Real.log s) ^ (2 * p)) := by
        rw [mul_pow (16 * (B * C₁)), mul_pow C₂]
        dsimp only [C]
        ring
      _ = _ := by rw [← pow_add, show p + 2 * p = 3 * p by omega]
  refine ⟨hfirst, hfirst.trans ?_⟩
  have hlog' : Real.log s ≤ 2 * Real.sqrt s := by
    have h := Real.log_le_rpow_div hs₀.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  calc
    _ ≤ C * (2 * Real.sqrt s) ^ (3 * p) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlog hlog' _) hC.le
    _ = (C * 2 ^ (3 * p)) * (Real.sqrt s) ^ (3 * p) := by
      rw [mul_pow]
      dsimp only [C]
      ring
    _ ≤ (C * 2 ^ (3 * p)) * (Real.sqrt s) ^ (4 * p) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simpa using Real.sqrt_le_sqrt hs₁) (by omega))
        (by positivity)
    _ = _ := by
      rw [show 4 * p = 2 * (2 * p) by omega, pow_mul (Real.sqrt s), Real.sq_sqrt hs₀.le]


end
end SquareIce.FiniteCell.ShortInterval
