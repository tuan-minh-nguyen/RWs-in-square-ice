/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ChangingCellMatrixMixing

/-!
# Canonical mean on the contiguous changing-cell grid

The grid in this module has steps `U.m` and `U.n`, not the doubled periods used
by the older same-parity averaging interface. Odd steps exchange checkerboard
phases. The resulting exact mean consists of the canonical fair response and a
phase-imbalance term with grid-size denominator `2*N^2`.
-/

open scoped BigOperators InnerProductSpace ENNReal Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.O3ContiguousCellCanonicalMean

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ActualCellMixingAverage
open SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation
open SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing
open CumulativeFairResidual CumulativeSameField CumulativeFixedPhaseCeliso
open RawCumulativeMeanCellCorrection
open SquareIce.CelisoReflection SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoDuality.AESaturatedSameField
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 8000000

/-- The contiguous rectangular grid used by the manuscript's cell average. -/
def cumulativeCellContiguousGrid (U : Rect) {N : ℕ} (x₀ : Lattice) :
    Fin N × Fin N → Lattice := fun q =>
  x₀ + ((U.m : ℤ) * (q.1.val : ℤ), (U.n : ℤ) * (q.2.val : ℤ))

/-- Sign of a checkerboard phase in the real coefficients. -/
def phaseSign : Phase → ℝ := fun σ => if σ = 0 then 1 else -1

@[simp] lemma phaseSign_zero : phaseSign 0 = 1 := by simp [phaseSign]
@[simp] lemma phaseSign_one : phaseSign 1 = -1 := by simp [phaseSign]

lemma phaseSign_add (σ τ : Phase) : phaseSign (σ + τ) = phaseSign σ * phaseSign τ := by
  fin_cases σ <;> fin_cases τ
  · change (1 : ℝ) = 1 * 1; ring
  · change (-1 : ℝ) = 1 * -1; ring
  · change (-1 : ℝ) = -1 * 1; ring
  · change (1 : ℝ) = -1 * -1; ring

lemma phaseSign_neg (σ : Phase) : phaseSign (-σ) = phaseSign σ := by
  fin_cases σ
  · change (1 : ℝ) = 1; rfl
  · change (-1 : ℝ) = -1; rfl

lemma phaseSign_natCast (n : ℕ) : phaseSign (n : Phase) = (-1 : ℝ) ^ n := by
  by_cases hn : Even n
  · have hz : (n : Phase) = 0 := Even.natCast_zmod_two hn
    simp [hz, hn.neg_pow]
  · have ho : Odd n := Nat.not_even_iff_odd.mp hn
    have hz : (n : Phase) = 1 := Odd.natCast_zmod_two ho
    simp [hz, ho.neg_pow]

/-- Any two-phase statistic is its fair mean plus a signed half-difference. -/
lemma phase_mean_eq_average_add_sign (M : Phase → ℝ) (σ : Phase) :
    M σ = (M 0 + M 1) / 2 + phaseSign σ * (M 0 - M 1) / 2 := by
  fin_cases σ
  · change M 0 = (M 0 + M 1) / 2 + (1 : ℝ) * (M 0 - M 1) / 2; ring
  · change M 1 = (M 0 + M 1) / 2 + (-1 : ℝ) * (M 0 - M 1) / 2; ring

/-- Translation of a fixed-phase cumulative observable, retaining the phase
increment rather than assuming that translation preserves the phase. -/
theorem cumulativeCellObservable_translate_of_parity
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (z : Lattice) (x : Lattice) (ω : Environment) :
    cumulativeCellObservable D hfinite Ncut (phaseIncrement z + σ) U (θ - offsetCast U z) F
        (x - z) (SquareIce.translate z ω) =
      cumulativeCellObservable D hfinite Ncut σ U θ F x ω := by
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  have h :
      F (augmentedCellFaceData G U (augmentedJointTranslate U z ((ω, σ), θ)) (x - z)) =
        F (augmentedCellFaceData G U ((ω, σ), θ) x) :=
    congrArg F (augmentedCellFaceData_translate G U z x ((ω, σ), θ))
  change F (augmentedCellFaceData G U (augmentedJointTranslate U z ((ω, σ), θ)) (x - z)) =
    F (augmentedCellFaceData G U ((ω, σ), θ) x)
  exact h

/-- Environment stationarity transports a fixed-phase mean while shifting the
phase by precisely the lattice parity. -/
theorem integral_cumulativeCellObservable_translate_of_parity
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (z : Lattice) (x : Lattice) :
    (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x ω ∂D.π) =
      ∫ ω, cumulativeCellObservable D hfinite Ncut (phaseIncrement z + σ) U
        (θ - offsetCast U z) F (x - z) ω ∂D.π := by
  let g : Environment → ℝ := fun ω =>
    cumulativeCellObservable D hfinite Ncut (phaseIncrement z + σ) U
      (θ - offsetCast U z) F (x - z) ω
  have htrans : (∫ ω, g (SquareIce.translate z ω) ∂D.π) = ∫ ω, g ω ∂D.π :=
    MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) g
  calc
    (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x ω ∂D.π) =
        ∫ ω, g (SquareIce.translate z ω) ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω =>
        (cumulativeCellObservable_translate_of_parity D hfinite Ncut σ U θ F z x ω).symm
    _ = ∫ ω, g ω ∂D.π := htrans

/-- Any scalar function of a fixed-phase observable transports under
translation, including variance and raw even moments. -/
theorem integral_cumulativeCellObservable_comp_translate_of_parity
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (z : Lattice) (x : Lattice) (Φ : ℝ → ℝ) :
    (∫ ω, Φ (cumulativeCellObservable D hfinite Ncut σ U θ F x ω) ∂D.π) =
      ∫ ω, Φ (cumulativeCellObservable D hfinite Ncut (phaseIncrement z + σ) U
        (θ - offsetCast U z) F (x - z) ω) ∂D.π := by
  let g : Environment → ℝ := fun ω => Φ (cumulativeCellObservable D hfinite Ncut
    (phaseIncrement z + σ) U (θ - offsetCast U z) F (x - z) ω)
  have htrans : (∫ ω, g (SquareIce.translate z ω) ∂D.π) = ∫ ω, g ω ∂D.π :=
    MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) g
  calc
    (∫ ω, Φ (cumulativeCellObservable D hfinite Ncut σ U θ F x ω) ∂D.π) =
        ∫ ω, g (SquareIce.translate z ω) ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => congrArg Φ
        (cumulativeCellObservable_translate_of_parity D hfinite Ncut σ U θ F z x ω).symm
    _ = ∫ ω, g ω ∂D.π := htrans

/-- A contiguous-grid cell has its mean at the base anchor with the phase
shifted by the sum of the two grid-coordinate parities. -/
theorem cumulativeCellObservableMean_contiguousGrid
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (hUm : Odd U.m) (hUn : Odd U.n)
    {N : ℕ} (x₀ : Lattice) (F : (Rect.Face U → ℝ) → ℝ) (q : Fin N × Fin N) :
    cumulativeCellObservableMean D hfinite Ncut σ U θ F
        (cumulativeCellContiguousGrid U (N := N) x₀ q) =
      cumulativeCellObservableMean D hfinite Ncut
        ((q.1.val : Phase) + (q.2.val : Phase) + σ) U θ F x₀ := by
  let z : Lattice := ((U.m : ℤ) * (q.1.val : ℤ), (U.n : ℤ) * (q.2.val : ℤ))
  have hzoff : offsetCast U z = 0 := by
    apply Prod.ext <;> simp [z, offsetCast]
  have hbase : cumulativeCellContiguousGrid U (N := N) x₀ q - z = x₀ := by
    dsimp only [cumulativeCellContiguousGrid, z]
    abel
  have hphase : phaseIncrement z + σ = (q.1.val : Phase) + (q.2.val : Phase) + σ := by
    dsimp only [z, phaseIncrement]
    push_cast
    rw [Odd.natCast_zmod_two hUm, Odd.natCast_zmod_two hUn]
    ring
  have hmean := integral_cumulativeCellObservable_translate_of_parity
    D hfinite Ncut σ U θ F z (cumulativeCellContiguousGrid U (N := N) x₀ q)
  rw [hzoff, sub_zero, hbase] at hmean
  exact hmean.trans (by rw [hphase]; rfl)


/-- The centered second moment at each cell's own phase-dependent mean also
transports to the base anchor. -/
theorem integral_cumulativeCellObservable_centered_sq_contiguousGrid
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (hUm : Odd U.m) (hUn : Odd U.n)
    {N : ℕ} (x₀ : Lattice) (F : (Rect.Face U → ℝ) → ℝ) (q : Fin N × Fin N) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F
        (cumulativeCellContiguousGrid U (N := N) x₀ q) ω -
        cumulativeCellObservableMean D hfinite Ncut σ U θ F
          (cumulativeCellContiguousGrid U (N := N) x₀ q)) ^ 2 ∂D.π) =
      ∫ ω, (cumulativeCellObservable D hfinite Ncut
        ((q.1.val : Phase) + (q.2.val : Phase) + σ) U θ F x₀ ω -
        cumulativeCellObservableMean D hfinite Ncut
          ((q.1.val : Phase) + (q.2.val : Phase) + σ) U θ F x₀) ^ 2 ∂D.π := by
  let z : Lattice := ((U.m : ℤ) * (q.1.val : ℤ), (U.n : ℤ) * (q.2.val : ℤ))
  let τ : Phase := (q.1.val : Phase) + (q.2.val : Phase) + σ
  have hzoff : offsetCast U z = 0 := by
    apply Prod.ext <;> simp [z, offsetCast]
  have hbase : cumulativeCellContiguousGrid U (N := N) x₀ q - z = x₀ := by
    dsimp only [cumulativeCellContiguousGrid, z]
    abel
  have hphase : phaseIncrement z + σ = τ := by
    dsimp only [τ, z, phaseIncrement]
    push_cast
    rw [Odd.natCast_zmod_two hUm, Odd.natCast_zmod_two hUn]
    ring
  have hmean := cumulativeCellObservableMean_contiguousGrid D hfinite Ncut σ U θ hUm hUn x₀ F q
  change (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F
      (cumulativeCellContiguousGrid U (N := N) x₀ q) ω -
      cumulativeCellObservableMean D hfinite Ncut σ U θ F
        (cumulativeCellContiguousGrid U (N := N) x₀ q)) ^ 2 ∂D.π) = _
  rw [hmean]
  have hcomp := integral_cumulativeCellObservable_comp_translate_of_parity
    D hfinite Ncut σ U θ F z (cumulativeCellContiguousGrid U (N := N) x₀ q)
    (fun v => (v - cumulativeCellObservableMean D hfinite Ncut τ U θ F x₀) ^ 2)
  rw [hzoff, sub_zero, hbase, hphase] at hcomp
  exact hcomp

/-- The fair phase integral of a fixed-offset cumulative statistic is the full
fair-law integral at that same offset. -/
theorem phaseIntegral_cumulativeCellObservableMean
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x : Lattice) :
    (∫ σ, cumulativeCellObservableMean D hfinite Ncut σ U θ F x ∂phaseLaw) =
      ∫ a, F (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite Ncut)
        U (a, θ) x) ∂law D := by
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut
  have hi : Integrable (fun a : Ω => F (augmentedCellFaceData G U (a, θ) x)) (law D) :=
    (augmentedCellDataFixedMapOfFiniteRange G hrange U θ x).integrable_comp F
  have hprod := integral_prod_symm
    (fun a : Ω => F (augmentedCellFaceData G U (a, θ) x)) hi
  exact hprod.symm

/-- The alternating sum over the two-dimensional phase grid. -/
lemma sum_contiguousGrid_phaseSign (N : ℕ) (σ : Phase) :
    (∑ q : Fin N × Fin N, phaseSign ((q.1.val : Phase) + (q.2.val : Phase) + σ)) =
      phaseSign σ * (if Even N then 0 else 1) := by
  have hpoint (q : Fin N × Fin N) :
      phaseSign ((q.1.val : Phase) + (q.2.val : Phase) + σ) =
        phaseSign σ * ((-1 : ℝ) ^ q.1.val) * (-1 : ℝ) ^ q.2.val := by
    rw [phaseSign_add, phaseSign_add, phaseSign_natCast, phaseSign_natCast]
    ring
  simp_rw [hpoint, Fintype.sum_prod_type]
  calc
    _ = ∑ i : Fin N, (phaseSign σ * (-1 : ℝ) ^ i.val) *
        ∑ j : Fin N, (-1 : ℝ) ^ j.val := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [Finset.mul_sum]
    _ = (∑ i : Fin N, phaseSign σ * (-1 : ℝ) ^ i.val) *
        ∑ j : Fin N, (-1 : ℝ) ^ j.val := by
      exact (Finset.sum_mul Finset.univ (fun i : Fin N =>
        phaseSign σ * (-1 : ℝ) ^ i.val) (∑ j : Fin N, (-1 : ℝ) ^ j.val)).symm
    _ = phaseSign σ * ((∑ i : Fin N, (-1 : ℝ) ^ i.val) *
        ∑ j : Fin N, (-1 : ℝ) ^ j.val) := by
      conv_lhs => rw [← Finset.mul_sum]
      ring
    _ = phaseSign σ * (if Even N then 0 else 1) := by
      rw [Fin.sum_neg_one_pow]
      by_cases h : Even N <;> simp [h]

/-- Exact mean on the odd contiguous grid: the fair two-phase mean and the
single alternating-grid imbalance. No independence or equal-phase means are
assumed. -/
theorem cumulativeCellObservableMean_contiguousGrid_average
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (hUm : Odd U.m) (hUn : Odd U.n)
    {N : ℕ} (hN : Odd N) (x₀ : Lattice) (F : (Rect.Face U → ℝ) → ℝ) :
    let M : Phase → ℝ := fun τ => cumulativeCellObservableMean D hfinite Ncut τ U θ F x₀
    (((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
        cumulativeCellObservableMean D hfinite Ncut σ U θ F
          (cumulativeCellContiguousGrid U (N := N) x₀ q) =
      (M 0 + M 1) / 2 + phaseSign σ * (M 0 - M 1) / (2 * (N : ℝ) ^ 2) := by
  let M : Phase → ℝ := fun τ => cumulativeCellObservableMean D hfinite Ncut τ U θ F x₀
  let K : ℝ := (M 0 - M 1) / 2
  have hpoint (q : Fin N × Fin N) :
      cumulativeCellObservableMean D hfinite Ncut σ U θ F
          (cumulativeCellContiguousGrid U (N := N) x₀ q) =
        (M 0 + M 1) / 2 +
          phaseSign ((q.1.val : Phase) + (q.2.val : Phase) + σ) * K := by
    rw [cumulativeCellObservableMean_contiguousGrid D hfinite Ncut σ U θ hUm hUn x₀ F q]
    change M ((q.1.val : Phase) + (q.2.val : Phase) + σ) = _
    dsimp only [K]
    simpa only [mul_div_assoc] using phase_mean_eq_average_add_sign M _
  have hsign := sum_contiguousGrid_phaseSign N σ
  have hnotEven : ¬ Even N := Nat.not_even_iff_odd.mpr hN
  rw [if_neg hnotEven] at hsign
  have hsum : (∑ q : Fin N × Fin N,
      cumulativeCellObservableMean D hfinite Ncut σ U θ F
        (cumulativeCellContiguousGrid U (N := N) x₀ q)) =
      (N : ℝ) ^ 2 * ((M 0 + M 1) / 2) + phaseSign σ * K := by
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_fin]
    rw [hsign]
    simp [K, pow_two, mul_assoc]
  dsimp only
  rw [hsum]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.pos.ne'
  field_simp [hN0]
  ring

@[simp] lemma abs_phaseSign (σ : Phase) : |phaseSign σ| = 1 := by
  fin_cases σ
  · change |(1 : ℝ)| = 1; norm_num
  · change |(-1 : ℝ)| = 1; norm_num

lemma phaseIntegral_eq_twoPhase_average (M : Phase → ℝ) :
    (∫ σ, M σ ∂phaseLaw) = (M 0 + M 1) / 2 := by
  rw [phaseLaw, PMF.integral_eq_sum]
  rw [show (Finset.univ : Finset Phase) = {0, 1} by decide]
  simp [PMF.uniformOfFintype_apply, Finset.sum_insert, Finset.mem_singleton]
  ring

/-- Quadratic form of a mean-cell matrix in the native datum basis. -/
def meanCellQuadratic (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (Q : Datum2) : ℝ :=
  ∑ i, ∑ j, (datum2Basis.repr Q) i * M i j * (datum2Basis.repr Q) j

/-- The two scalar blocks of `fixedBandCelisoDiagonal`, evaluated at an
arbitrary (not necessarily aligned) datum. -/
theorem meanCellQuadratic_fixedBandCelisoDiagonal (s d : ℝ) (Q : Datum2) :
    meanCellQuadratic (fixedBandCelisoDiagonal s d) Q =
      s * (1 + d / 2) * ‖WithLp.fst Q‖ ^ 2 + s⁻¹ * ‖WithLp.snd Q‖ ^ 2 := by
  have hpair : pair (WithLp.fst Q) (WithLp.snd Q) = Q := by
    apply pair_ext <;> simp
  have hz_inl (k : Fin 2) :
      (datum2Basis.repr Q) (Sum.inl k) = (WithLp.fst Q).ofLp k := by
    have h := datumCoordinates_pair_inl (WithLp.fst Q) (WithLp.snd Q) k
    rw [← hpair]
    simpa only [datumCoordinates, Equiv.symm_apply_apply, withLp_fst_pair] using h
  have hz_inr (k : Fin 2) :
      (datum2Basis.repr Q) (Sum.inr k) = (WithLp.snd Q).ofLp k := by
    have h := datumCoordinates_pair_inr (WithLp.fst Q) (WithLp.snd Q) k
    rw [← hpair]
    simpa only [datumCoordinates, Equiv.symm_apply_apply, withLp_snd_pair] using h
  simp only [meanCellQuadratic, fixedBandCelisoDiagonal, hz_inl, hz_inr,
    Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul,
    zero_mul, mul_zero, add_zero, zero_add]
  norm_num
  ring_nf
  have hfst : ‖WithLp.fst Q‖ ^ 2 = (WithLp.fst Q).ofLp 0 ^ 2 +
      (WithLp.fst Q).ofLp 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Fin.sum_univ_two, pow_two]
  have hsnd : ‖WithLp.snd Q‖ ^ 2 = (WithLp.snd Q).ofLp 0 ^ 2 +
      (WithLp.snd Q).ofLp 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Fin.sum_univ_two, pow_two]
  rw [hfst, hsnd]
  ring


/-- The two scalar errors controlling a normalized mean-cell matrix. -/
def normalizedMeanCellErrorBound
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (t : ℝ) : ℝ :=
  max |t ^ 2 * meanCellPP00 M - 1| |(t⁻¹) ^ 2 * meanCellQQ00 M - 1|

lemma abs_weighted_le_max_of_weights
    {a b w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) :
    |a * w₁ + b * w₂| ≤ max |a| |b| := by
  calc
    |a * w₁ + b * w₂| ≤ |a| * w₁ + |b| * w₂ := by
      calc
        _ ≤ |a * w₁| + |b * w₂| := abs_add_le _ _
        _ = |a| * w₁ + |b| * w₂ := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw₁, abs_of_nonneg hw₂]
    _ ≤ max |a| |b| * w₁ + max |a| |b| * w₂ :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hw₁)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hw₂)
    _ = max |a| |b| := by rw [← mul_add, hw, mul_one]

/-- A normalized mean-cell quadratic error is bounded by the two canonical
pressure and inverse-flux errors, uniformly for every unit datum. -/
theorem abs_meanCellQuadratic_normalized_sub_one_le
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    {s d : ℝ} (hM : M = fixedBandCelisoDiagonal s d) (t : ℝ)
    {Q : Datum2} (hQ : ‖Q‖ = 1) :
    |meanCellQuadratic M (datumDiagonalScale t Q) - 1| ≤ normalizedMeanCellErrorBound M t := by
  have hpair : pair (WithLp.fst Q) (WithLp.snd Q) = Q := by
    apply pair_ext <;> simp
  have hnorm : ‖WithLp.fst Q‖ ^ 2 + ‖WithLp.snd Q‖ ^ 2 = 1 := by
    rw [← norm_pair_sq, hpair, hQ]
    norm_num
  rw [hM, meanCellQuadratic_fixedBandCelisoDiagonal]
  simp only [normalizedMeanCellErrorBound, meanCellPP00, meanCellQQ00,
    fixedBandCelisoDiagonal, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_true, mul_one]
  rw [show datumDiagonalScale t Q = pair (t • WithLp.fst Q) (t⁻¹ • WithLp.snd Q) from rfl]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, withLp_fst_pair, withLp_snd_pair]
  have hdecomp : s * (1 + d / 2) * (t ^ 2 * ‖WithLp.fst Q‖ ^ 2) +
        s⁻¹ * ((t⁻¹) ^ 2 * ‖WithLp.snd Q‖ ^ 2) - 1 =
      (t ^ 2 * (s * (1 + d / 2)) - 1) * ‖WithLp.fst Q‖ ^ 2 +
      ((t⁻¹) ^ 2 * s⁻¹ - 1) * ‖WithLp.snd Q‖ ^ 2 := by
    nlinarith [hnorm]
  rw [hdecomp]
  exact abs_weighted_le_max_of_weights (sq_nonneg _) (sq_nonneg _) hnorm

/-- The fair normalized statistic at any fixed offset is exactly the normalized
quadratic form of the canonical fair mean-cell matrix. -/
theorem phaseIntegral_cumulativeNormalizedMean_eq_meanCellQuadratic
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) {N : ℕ} (hN : 0 < N) (θ : GridOffset (squareRect N hN)) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (Q : Datum2) :
    (∫ σ, cumulativeCellObservableMean D hfinite Ncut σ (squareRect N hN) θ
        (normalizedUnitCellQuadratic (squareRect N hN) ν hν t Q) x ∂phaseLaw) =
      meanCellQuadratic (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D hfinite Ncut) hN ν hν)
        (datumDiagonalScale t Q) := by
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  let U := squareRect N hN
  let P := datumDiagonalScale t Q
  let Φ := normalizedUnitCellQuadratic U ν hν t Q
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut
  have hphase := phaseIntegral_cumulativeCellObservableMean D hfinite Ncut U θ Φ x
  have hint : ∀ (σ : Phase) (θ : GridOffset U) (i j : Fin 2 ⊕ Fin 2),
      Integrable (fun ω => inner ℝ (datum2Basis i)
        (observableCoarse (fixedPhaseObservable G σ) U ν hν θ 0 ω (datum2Basis j))) D.π := by
    intro σ θ i j
    exact integrable_fixedPhase_observableCoarse_entry_of_finiteRange D G hrange σ U θ 0 ν hν i j
  change (∫ σ, cumulativeCellObservableMean D hfinite Ncut σ U θ Φ x ∂phaseLaw) =
    meanCellQuadratic (fairPhaseMeanCellMatrix D G hN ν hν) P
  calc
    _ = ∫ a, Φ (augmentedCellFaceData G U (a, θ) x) ∂law D := hphase
    _ = ∫ a, Φ (augmentedCellFaceData G U (a, 0) 0) ∂law D :=
      integral_augmentedCellObservable_fixedOffset D G U Φ θ x
    _ = ∫ a, Φ (augmentedCellFaceData G U a 0) ∂(law D).prod (offsetLaw U) :=
      (integral_augmentedCellObservable_atZero_eq_fixedOffset D G hrange U Φ).symm
    _ = ∫ a, Φ (anchoredAugmentedCellFaceData G U a) ∂law D :=
      integral_augmentedCellFaceData_offset_eq_anchored D G hrange U Φ
    _ = ∫ σ, centreResponse D.π (fixedPhaseObservable G σ) hN ν hν P P ∂phaseLaw := by
      exact integral_anchored_normalizedCellCoarse_quadratic D G hrange hN ν hν t Q
    _ = meanCellQuadratic (fairPhaseMeanCellMatrix D G hN ν hν) P :=
      phaseIntegral_centreResponse_eq_fairMatrix_quadratic D G hN ν hν hint P

/-- The fair normalized cumulative mean has the canonical two-scalar defect,
with no extra `hmean` hypothesis. -/
theorem abs_phaseIntegral_cumulativeNormalizedMean_sub_one_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) {N : ℕ} (hN : 0 < N) (θ : GridOffset (squareRect N hN)) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) {Q : Datum2} (hQ : ‖Q‖ = 1)
    {s d : ℝ}
    (hM : fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut)
      hN ν hν = fixedBandCelisoDiagonal s d) :
    |(∫ σ, cumulativeCellObservableMean D hfinite Ncut σ (squareRect N hN) θ
        (normalizedUnitCellQuadratic (squareRect N hN) ν hν t Q) x ∂phaseLaw) - 1| ≤
      normalizedMeanCellErrorBound (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D hfinite Ncut) hN ν hν) t := by
  rw [phaseIntegral_cumulativeNormalizedMean_eq_meanCellQuadratic D hfinite Ncut hN θ x ν hν t Q]
  exact abs_meanCellQuadratic_normalized_sub_one_le _ hM t hQ

/-- The actual odd contiguous-cell normalized mean error. The first term is
the canonical mean-cell defect and the second is the exact phase imbalance. -/
theorem abs_cumulativeNormalizedMean_contiguousGrid_sub_one_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell) (hcellOdd : Odd Ncell)
    (σ : Phase) (θ : GridOffset (squareRect Ncell hNcell)) (x₀ : Lattice)
    {N : ℕ} (hN : Odd N) (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    {Q : Datum2} (hQ : ‖Q‖ = 1) {s d : ℝ}
    (hM : fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut)
      hNcell ν hν = fixedBandCelisoDiagonal s d) :
    let U := squareRect Ncell hNcell
    let F := normalizedUnitCellQuadratic U ν hν t Q
    let M : Phase → ℝ := fun τ => cumulativeCellObservableMean D hfinite Ncut τ U θ F x₀
    |(((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
        cumulativeCellObservableMean D hfinite Ncut σ U θ F
          (cumulativeCellContiguousGrid U (N := N) x₀ q) - 1| ≤
      normalizedMeanCellErrorBound (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) t +
        |M 0 - M 1| / (2 * (N : ℝ) ^ 2) := by
  let U := squareRect Ncell hNcell
  let F := normalizedUnitCellQuadratic U ν hν t Q
  let M : Phase → ℝ := fun τ => cumulativeCellObservableMean D hfinite Ncut τ U θ F x₀
  have havg := cumulativeCellObservableMean_contiguousGrid_average
    D hfinite Ncut σ U θ (by change Odd Ncell; exact hcellOdd)
    (by change Odd Ncell; exact hcellOdd)
    hN x₀ F
  have hfair : (M 0 + M 1) / 2 = ∫ τ, M τ ∂phaseLaw :=
    (phaseIntegral_eq_twoPhase_average M).symm
  have hcanon := abs_phaseIntegral_cumulativeNormalizedMean_sub_one_le
    D hfinite Ncut hNcell θ x₀ ν hν t hQ hM
  change |(∫ τ, M τ ∂phaseLaw) - 1| ≤ normalizedMeanCellErrorBound
    (fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) t at hcanon
  have hphaseAbs : |phaseSign σ * (M 0 - M 1) / (2 * (N : ℝ) ^ 2)| =
      |M 0 - M 1| / (2 * (N : ℝ) ^ 2) := by
    rw [abs_div, abs_mul, abs_phaseSign, one_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * (N : ℝ) ^ 2)]
  change |(((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
      cumulativeCellObservableMean D hfinite Ncut σ U θ F
        (cumulativeCellContiguousGrid U (N := N) x₀ q) - 1| ≤ _
  calc
    _ = |((∫ τ, M τ ∂phaseLaw) - 1) + phaseSign σ * (M 0 - M 1) / (2 * (N : ℝ) ^ 2)| := by
      rw [havg, hfair]
      simp only [M]
      ring
    _ ≤ |(∫ τ, M τ ∂phaseLaw) - 1| +
        |phaseSign σ * (M 0 - M 1) / (2 * (N : ℝ) ^ 2)| := abs_add_le _ _
    _ = |(∫ τ, M τ ∂phaseLaw) - 1| + |M 0 - M 1| / (2 * (N : ℝ) ^ 2) := by rw [hphaseAbs]
    _ ≤ normalizedMeanCellErrorBound (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) t +
        |M 0 - M 1| / (2 * (N : ℝ) ^ 2) := add_le_add hcanon (le_refl _)


end
end SquareIce.ComponentBandBridge.O3ContiguousCellCanonicalMean
