import SquareIce.Analysis.FiniteSetMaximum
import SquareIce.Analysis.CellChangedCutoffComparison
import SquareIce.Components.RadiusCutoffCellData
import SquareIce.Components.RealPlanarRadiusMasking
import SquareIce.Components.PlanarRadiusBandMoments

/-!
# Short comparison of planar radius cutoffs

On each tile the constant used in the comparison is the cutoff increment
at the lower-left face. The protective circuit bounds its oscillation.
-/

open MeasureTheory Set
open scoped ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge O3FiniteSetMaximum SaturatedActualPhase
open SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable {N r : ℕ} (hN : 0 < N) (hr : 0 < r)

private def lowerLeftFace : Face (smallSquare r hr) := (⟨0, hr⟩, ⟨0, hr⟩)

private def tileFacePosition (z : Lattice) (q : Fin N × Fin N)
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

private theorem planarChangedCellTileData_increment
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
  have hH (b : PhaseAugmented.Ω) :
      (planarChangedCellTileData hN hr z hRL hM b).cutoffHeight = ‖fun q => ψ.toFun b.2 b.1 (x q)‖ := by
    let f (q : Fin N × Fin N) := ψ.toFun b.2 b.1 (x q)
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
  simp_rw [hH]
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
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (z : Lattice) {R L : ℝ} (hR : 1 ≤ R) (hRL : R ≤ L)
      {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1) (p : ℕ) (hp : 1 ≤ p),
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
  intro z R L hR hRL M hM p hp J T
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

end
end SquareIce.FiniteCell.ShortInterval
