/-
Cutoff-rate control for the native absolute old/new band statistic.

The statistical input is the existing actual E3 sign law together with the
same radius and same-scale crossing interfaces used by the native higher-band
moments.  No decay premise is introduced.  The estimates proved here are
polynomial in the logarithmic cutoff; they are not unweighted smallness.
-/
import SquareIce.InfiniteVolume.NativeAbsoluteBandJointMoments
import SquareIce.Components.Moments.ActualNormalizedHigherBandMoments

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance rateOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

local instance rateJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- The actual original-phase band has every finite polynomial moment by its
own deterministic envelope.  This is an integrability lemma, not a rate. -/
theorem integrable_originalNormalizedValue_pow (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n k : ℕ) (x : Lattice) :
    Integrable (fun ω => AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand D hfinite n) x ω ^ k) D.π := by
  let B := AEActualBandData.dyadicBand D hfinite n
  apply Integrable.of_bound
    ((AEActualBandData.measurable_normalizedValue B x).pow_const k).aestronglyMeasurable
    (B.sameScaleValueBound ^ k)
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B x ω) k

/-- Finite horizontal Hölder inequality in fourth-power form.  Signs are kept
on the left; no pairwise cancellation is used. -/
theorem sum_four_le_card_three_mul_sum_four {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, f i ^ 4 := by
  have habs : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| :=
    Finset.abs_sum_le_sum_abs _ _
  have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 4
  have hcard := pow_sum_le_card_mul_sum_pow
    (s := s) (f := fun i => |f i|) (fun i _hi => abs_nonneg (f i)) 3
  have heven (x : ℝ) : x ^ 4 = |x| ^ 4 := by
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  calc
    (∑ i ∈ s, f i) ^ 4 = |∑ i ∈ s, f i| ^ 4 := heven _
    _ ≤ (∑ i ∈ s, |f i|) ^ 4 := hpow
    _ ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, |f i| ^ 4 := by
      simpa only [Nat.cast_ofNat] using hcard
    _ = (s.card : ℝ) ^ 3 * ∑ i ∈ s, f i ^ 4 := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _hi
      exact (heven (f i)).symm

/-- Pointwise fourth-moment envelope for the exact original cumulative field. -/
theorem cumulativeOriginalNormalizedValue_four_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (x : Lattice) (ω : Environment) :
    cumulativeOriginalNormalizedValue D hfinite N x ω ^ 4 ≤
      (N + 1 : ℝ) ^ 3 * ∑ n ∈ Finset.range (N + 1),
        (AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 4 := by
  unfold cumulativeOriginalNormalizedValue
  simpa using sum_four_le_card_three_mul_sum_four (Finset.range (N + 1))
    (fun n => AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand D hfinite n) x ω)

/-- Integrability of the cumulative fourth moment and of its finite-sum
majorant on the original model. -/
theorem integrable_cumulativeOriginalNormalizedValue_four (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (x : Lattice) :
    Integrable (fun ω => cumulativeOriginalNormalizedValue D hfinite N x ω ^ 4) D.π := by
  let K : ℝ := ∑ n ∈ Finset.range (N + 1),
    (AEActualBandData.dyadicBand D hfinite n).sameScaleValueBound
  apply Integrable.of_bound
    ((Finset.measurable_sum _ (fun n _hn =>
      AEActualBandData.measurable_normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x)).pow_const 4).aestronglyMeasurable
    (K ^ 4)
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 4
  calc
    |cumulativeOriginalNormalizedValue D hfinite N x ω| ≤
        ∑ n ∈ Finset.range (N + 1), |AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) x ω| := by
      unfold cumulativeOriginalNormalizedValue
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ K := by
      apply Finset.sum_le_sum
      intro n _hn
      exact AEActualBandData.abs_normalizedValue_le_sameScaleValueBound
        (AEActualBandData.dyadicBand D hfinite n) x ω

/-- A level-uniform fourth-moment bound gives an explicit fourth-power cutoff
bound for the literal cumulative original field. -/
theorem integral_cumulativeOriginalNormalizedValue_four_le_of_uniform
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Cp : ℝ)
    (hbound : ∀ (n : ℕ) (x : Lattice),
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 4 ∂D.π) ≤ Cp)
    (N : ℕ) (x : Lattice) :
    (∫ ω, cumulativeOriginalNormalizedValue D hfinite N x ω ^ 4 ∂D.π) ≤
      Cp * (N + 1 : ℝ) ^ 4 := by
  let s := Finset.range (N + 1)
  let f : ℕ → Environment → ℝ := fun n ω =>
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω
  have hleft : Integrable (fun ω =>
      cumulativeOriginalNormalizedValue D hfinite N x ω ^ 4) D.π :=
    integrable_cumulativeOriginalNormalizedValue_four D hfinite N x
  have hright : Integrable (fun ω => (N + 1 : ℝ) ^ 3 *
      ∑ n ∈ s, f n ω ^ 4) D.π := by
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro n _hn
    exact integrable_originalNormalizedValue_pow D hfinite n 4 x
  calc
    (∫ ω, cumulativeOriginalNormalizedValue D hfinite N x ω ^ 4 ∂D.π) ≤
        ∫ ω, (N + 1 : ℝ) ^ 3 * ∑ n ∈ s, f n ω ^ 4 ∂D.π := by
      apply integral_mono hleft hright
      intro ω
      exact cumulativeOriginalNormalizedValue_four_le D hfinite N x ω
    _ = (N + 1 : ℝ) ^ 3 * ∑ n ∈ s, ∫ ω, f n ω ^ 4 ∂D.π := by
      rw [integral_const_mul]
      congr 1
      apply integral_finsetSum
      intro n _hn
      exact integrable_originalNormalizedValue_pow D hfinite n 4 x
    _ ≤ (N + 1 : ℝ) ^ 3 * ∑ _n ∈ s, Cp := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum (fun n _hn => hbound n x)
    _ = Cp * (N + 1 : ℝ) ^ 4 := by
      dsimp only [s]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

/-- E3 and the actual radius/crossing interfaces supply a single constant for
which every original cumulative fourth moment has quartic cutoff growth. -/
theorem exists_cumulativeOriginalNormalizedValue_fourth_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (N : ℕ) (x : Lattice),
      (∫ ω, cumulativeOriginalNormalizedValue D
        (actualOddFiniteField D E hradius) N x ω ^ 4 ∂D.π) ≤
        Cp * (N + 1 : ℝ) ^ 4 := by
  obtain ⟨Cp, hCp, hbound⟩ := exists_uniform_originalEvenMoment_allLevels_bound
    D E hradius hcross S 2
  refine ⟨Cp, hCp, fun N x => ?_⟩
  apply integral_cumulativeOriginalNormalizedValue_four_le_of_uniform
    D (actualOddFiniteField D E hradius) Cp _ N x
  intro n y
  simpa only [show 2 * 2 = 4 by norm_num] using (hbound n y).2

/-- Bounded augmented cell coordinates have all polynomial moments after any
measurable reparametrization of the original phase/offset carrier. -/
theorem integrable_augmentedCellFaceData_pow_comp {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (a : α → Ω × GridOffset U) (ha : Measurable a) (f : Rect.Face U) (k : ℕ) :
    Integrable (fun x => augmentedCellFaceData G U (a x) 0 f ^ k) μ := by
  apply Integrable.of_bound
    ((((measurable_pi_apply f).comp
      (measurable_augmentedCellFaceData_joint G U 0)).comp ha).pow_const k).aestronglyMeasurable
    (G.bound ^ k)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_augmentedCellFaceData_le G U (a x) 0 f) k

/-- Absolute cell-face energy has all polynomial moments after measurable
reparametrization, with no finite-range or independence premise. -/
theorem integrable_bandFaceSquareSum_pow_comp {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (a : α → Ω × GridOffset U) (ha : Measurable a) (k : ℕ) :
    Integrable (fun x => bandFaceSquareSum (augmentedCellFaceData G U (a x) 0) ^ k) μ := by
  apply Integrable.of_bound
    (((measurable_bandFaceSquareSum_augmentedCellFaceData G U).comp ha).pow_const k).aestronglyMeasurable
    (((U.m * U.n : ℝ) * G.bound ^ 2) ^ k)
  filter_upwards with x
  rw [Real.norm_eq_abs]
  change |bandFaceSquareSum (augmentedCellFaceData G U (a x) 0) ^ k| ≤ _
  rw [abs_pow, abs_of_nonneg (bandFaceSquareSum_nonneg _)]
  exact pow_le_pow_left₀ (bandFaceSquareSum_nonneg _)
    (bandFaceSquareSum_augmentedCellFaceData_le G U (a x)) k

/-- The product of two absolute cell-face energies is integrable on the same
carrier.  No factorization of its integral is asserted. -/
theorem integrable_bandFaceSquareSum_mul_comp {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (G H : AugmentedBoundedCovariantFaceField) (U : Rect)
    (a : α → Ω × GridOffset U) (ha : Measurable a) :
    Integrable (fun x =>
      bandFaceSquareSum (augmentedCellFaceData G U (a x) 0) *
        bandFaceSquareSum (augmentedCellFaceData H U (a x) 0)) μ := by
  let R := (U.m * U.n : ℝ) * G.bound ^ 2
  let S := (U.m * U.n : ℝ) * H.bound ^ 2
  apply Integrable.of_bound
    (((measurable_bandFaceSquareSum_augmentedCellFaceData G U).comp ha).mul
      ((measurable_bandFaceSquareSum_augmentedCellFaceData H U).comp ha)).aestronglyMeasurable
    (R * S)
  filter_upwards with x
  rw [Real.norm_eq_abs]
  change |bandFaceSquareSum (augmentedCellFaceData G U (a x) 0) *
    bandFaceSquareSum (augmentedCellFaceData H U (a x) 0)| ≤ R * S
  rw [abs_mul, abs_of_nonneg (bandFaceSquareSum_nonneg _),
    abs_of_nonneg (bandFaceSquareSum_nonneg _)]
  exact mul_le_mul (bandFaceSquareSum_augmentedCellFaceData_le G U (a x))
    (bandFaceSquareSum_augmentedCellFaceData_le H U (a x))
    (bandFaceSquareSum_nonneg _) (by dsimp only [R]; positivity)

/-- A uniform bound on every environment section integrates through the fair
phase and independent offset laws.  The three displayed integrability
hypotheses keep all iterated integrals literal. -/
theorem integral_joint_le_of_env_sections (D : StationaryModel) (U : Rect)
    (f : Ω × GridOffset U → ℝ) (K : ℝ)
    (hf : Integrable f ((law D).prod (offsetLaw U)))
    (hθ : ∀ θ, Integrable (fun a : Ω => f (a, θ)) (law D))
    (hbound : ∀ σ θ, (∫ ω, f ((ω, σ), θ) ∂D.π) ≤ K) :
    (∫ a, f a ∂(law D).prod (offsetLaw U)) ≤ K := by
  rw [integral_prod_symm f hf]
  have hinner (θ : GridOffset U) :
      (∫ a : Ω, f (a, θ) ∂law D) ≤ K := by
    rw [integral_prod_symm (fun a : Ω => f (a, θ)) (hθ θ)]
    calc
      (∫ σ, ∫ ω, f ((ω, σ), θ) ∂D.π ∂phaseLaw) ≤ ∫ _σ : Phase, K ∂phaseLaw := by
        apply integral_mono (hθ θ).integral_prod_right (integrable_const K)
        intro σ
        exact hbound σ θ
      _ = K := by simp
  calc
    (∫ θ, ∫ a : Ω, f (a, θ) ∂law D ∂offsetLaw U) ≤
        ∫ _θ : GridOffset U, K ∂offsetLaw U := by
      apply integral_mono hf.integral_prod_right (integrable_const K)
      intro θ
      exact hinner θ
    _ = K := by simp

/-- Finite discrete Cauchy--Schwarz for the square of the absolute face
energy.  The right-hand side contains fourth powers of the actual cell
coordinates. -/
theorem bandFaceSquareSum_sq_le_face_four {U : Rect} (g : Rect.Face U → ℝ) :
    bandFaceSquareSum g ^ 2 ≤
      (U.m * U.n : ℝ) * ∑ f, g f ^ 4 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Rect.Face U)))
    (f := fun f => |g f| ^ 2)
  simpa only [bandFaceSquareSum, Finset.card_univ, Rect.Face, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, sq_abs, ← pow_mul, Nat.reduceMul] using h

/-- Convert coordinate fourth-moment bounds into an absolute-face-energy
second-moment bound on any probability carrier. -/
theorem integral_bandFaceSquareSum_sq_le_of_face_four {α : Type*}
    [MeasurableSpace α] (U : Rect) (g : α → Rect.Face U → ℝ)
    (μ : Measure α) [IsProbabilityMeasure μ] (hg : Measurable g) (K : ℝ)
    (hgi : ∀ f, Integrable (fun a => g a f ^ 4) μ)
    (hbound : ∀ f, (∫ a, g a f ^ 4 ∂μ) ≤ K) :
    (∫ a, bandFaceSquareSum (g a) ^ 2 ∂μ) ≤ (U.m * U.n : ℝ) ^ 2 * K := by
  have hS : Measurable (fun a => bandFaceSquareSum (g a)) := by
    unfold bandFaceSquareSum
    apply Finset.measurable_sum
    intro f _hf
    exact (((measurable_pi_apply f).comp hg).abs.pow_const 2)
  have hright : Integrable (fun a => (U.m * U.n : ℝ) * ∑ f, g a f ^ 4) μ := by
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro f _hf
    exact hgi f
  have hleft : Integrable (fun a => bandFaceSquareSum (g a) ^ 2) μ := by
    apply Integrable.mono' hright (hS.pow_const 2).aestronglyMeasurable
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact bandFaceSquareSum_sq_le_face_four (g a)
  calc
    (∫ a, bandFaceSquareSum (g a) ^ 2 ∂μ) ≤
        ∫ a, (U.m * U.n : ℝ) * ∑ f, g a f ^ 4 ∂μ := by
      apply integral_mono hleft hright
      exact fun a => bandFaceSquareSum_sq_le_face_four (g a)
    _ = (U.m * U.n : ℝ) * ∑ f, ∫ a, g a f ^ 4 ∂μ := by
      rw [integral_const_mul]
      congr 1
      apply integral_finsetSum
      intro f _hf
      exact hgi f
    _ ≤ (U.m * U.n : ℝ) * ∑ _f : Rect.Face U, K := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum (fun f _hf => hbound f)
    _ = (U.m * U.n : ℝ) ^ 2 * K := by
      simp only [Finset.sum_const, Finset.card_univ, Rect.Face, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      ring

/-- The preceding conversion on the exact augmented/offset product law.  Only
environment-section fourth moments are required on the right. -/
theorem integral_augmented_bandFaceSquareSum_sq_le_of_env_sections
    (D : StationaryModel) (U : Rect) (G : AugmentedBoundedCovariantFaceField) (K : ℝ)
    (hbound : ∀ (σ : Phase) (θ : GridOffset U) (f : Rect.Face U),
      (∫ ω, augmentedCellFaceData G U ((ω, σ), θ) 0 f ^ 4 ∂D.π) ≤ K) :
    (∫ a, bandFaceSquareSum (augmentedCellFaceData G U a 0) ^ 2
      ∂(law D).prod (offsetLaw U)) ≤ (U.m * U.n : ℝ) ^ 2 * K := by
  apply integral_bandFaceSquareSum_sq_le_of_face_four U _ _
    (measurable_augmentedCellFaceData_joint G U 0) K
  · intro f
    exact integrable_augmentedCellFaceData_pow_comp G U id measurable_id f 4
  · intro f
    apply integral_joint_le_of_env_sections D U _ K
    · exact integrable_augmentedCellFaceData_pow_comp G U id measurable_id f 4
    · intro θ
      let a : Ω → Ω × GridOffset U := fun x => (x, θ)
      have ha : Measurable a := measurable_id.prodMk measurable_const
      exact integrable_augmentedCellFaceData_pow_comp G U a ha f 4
    · intro σ θ
      exact hbound σ θ f

/-- Checkerboard-phase fourth moments are original-law fourth moments after
translation by the exact phase anchor. -/
theorem integral_originalNormalizedPhaseValue_four (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (σ : Phase) (x : Lattice) :
    (∫ ω, (normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n)
      σ x ω) ^ 4 ∂D.π) =
      ∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) (x - phaseAnchor σ) ω) ^ 4 ∂D.π := by
  let z := phaseAnchor σ
  let f : Environment → ℝ := fun ω =>
    (AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
      (x - z) ω) ^ 4
  have htrans : (∫ ω, f (translate z ω) ∂D.π) = ∫ ω, f ω ∂D.π :=
    MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) f
  simpa only [normalizedPhaseValue, f, z] using htrans

/-- The cumulative two-phase field is literally the original cumulative field
at the translated face and environment. -/
theorem cumulativeNormalizedPhaseField_apply_eq_cumulativeOriginal
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) (ω : Environment) :
    (cumulativeNormalizedPhaseField D hfinite N).toFun σ ω x =
      cumulativeOriginalNormalizedValue D hfinite N (x - phaseAnchor σ)
        (translate (phaseAnchor σ) ω) := rfl

/-- Fourth-moment transport for the exact cumulative phase field. -/
theorem integral_cumulativeNormalizedPhaseValue_four (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) :
    (∫ ω, ((cumulativeNormalizedPhaseField D hfinite N).toFun σ ω x) ^ 4 ∂D.π) =
      ∫ ω, cumulativeOriginalNormalizedValue D hfinite N
        (x - phaseAnchor σ) ω ^ 4 ∂D.π := by
  let z := phaseAnchor σ
  let f : Environment → ℝ := fun ω =>
    cumulativeOriginalNormalizedValue D hfinite N (x - z) ω ^ 4
  have htrans : (∫ ω, f (translate z ω) ∂D.π) = ∫ ω, f ω ∂D.π :=
    MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) f
  simpa only [cumulativeNormalizedPhaseField_apply_eq_cumulativeOriginal, f, z] using htrans

/-- The successor absolute-face second moment is cutoff-uniform whenever the
literal original bands have a level/root-uniform fourth-moment bound. -/
theorem integral_nativeNextBandFaceSqSq_le_of_uniform
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (Cp : ℝ)
    (hbound : ∀ (n : ℕ) (x : Lattice),
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 4 ∂D.π) ≤ Cp) :
    (∫ a, bandFaceSquareSum (nativeNextBandCellData D hfinite N U a) ^ 2
      ∂(law D).prod (offsetLaw U)) ≤ (U.m * U.n : ℝ) ^ 2 * Cp := by
  apply integral_augmented_bandFaceSquareSum_sq_le_of_env_sections
    D U (nativeNextBandAugmentedField D hfinite N) Cp
  intro σ θ f
  change (∫ ω, (normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite (N + 1))
    σ (cellAnchor U θ 0 + ((f.1.val : ℤ), (f.2.val : ℤ))) ω) ^ 4 ∂D.π) ≤ Cp
  rw [integral_originalNormalizedPhaseValue_four]
  exact hbound (N + 1) _

/-- The old cumulative absolute-face second moment inherits the exact quartic
cutoff envelope of the original cumulative fourth moment. -/
theorem integral_nativeOldBandFaceSqSq_le_of_uniform_cumulative
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (Cp : ℝ)
    (hbound : ∀ (M : ℕ) (x : Lattice),
      (∫ ω, cumulativeOriginalNormalizedValue D hfinite M x ω ^ 4 ∂D.π) ≤
        Cp * (M + 1 : ℝ) ^ 4) :
    (∫ a, bandFaceSquareSum (nativeOldCellData D hfinite N U a) ^ 2
      ∂(law D).prod (offsetLaw U)) ≤
        (U.m * U.n : ℝ) ^ 2 * (Cp * (N + 1 : ℝ) ^ 4) := by
  apply integral_augmented_bandFaceSquareSum_sq_le_of_env_sections
    D U (cumulativeAugmentedFaceField D hfinite N) (Cp * (N + 1 : ℝ) ^ 4)
  intro σ θ f
  change (∫ ω, ((cumulativeNormalizedPhaseField D hfinite N).toFun σ ω
    (cellAnchor U θ 0 + ((f.1.val : ℤ), (f.2.val : ℤ)))) ^ 4 ∂D.π) ≤ _
  rw [integral_cumulativeNormalizedPhaseValue_four]
  exact hbound N _

/-- One constant controls both absolute-face second-moment budgets on the
actual E3/radius/crossing carrier, with the old budget retaining its quartic
cutoff factor and the successor budget remaining level-uniform. -/
theorem exists_nativeAbsoluteFaceSqSq_bounds
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ N : ℕ,
      ((∫ a, bandFaceSquareSum (nativeOldCellData D
          (actualOddFiniteField D E hradius) N U a) ^ 2
        ∂(law D).prod (offsetLaw U)) ≤
          (U.m * U.n : ℝ) ^ 2 * (Cp * (N + 1 : ℝ) ^ 4)) ∧
      ((∫ a, bandFaceSquareSum (nativeNextBandCellData D
          (actualOddFiniteField D E hradius) N U a) ^ 2
        ∂(law D).prod (offsetLaw U)) ≤ (U.m * U.n : ℝ) ^ 2 * Cp) := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨Cp, hCp, hbound⟩ := exists_uniform_originalEvenMoment_allLevels_bound
    D E hradius hcross S 2
  have hfour (n : ℕ) (x : Lattice) :
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 4 ∂D.π) ≤ Cp := by
    simpa only [show 2 * 2 = 4 by norm_num] using (hbound n x).2
  refine ⟨Cp, hCp, fun N => ⟨?_, ?_⟩⟩
  · apply integral_nativeOldBandFaceSqSq_le_of_uniform_cumulative
      D hfinite N U Cp
    intro M x
    apply integral_cumulativeOriginalNormalizedValue_four_le_of_uniform
      D hfinite Cp _ M x
    exact hfour
  · exact integral_nativeNextBandFaceSqSq_le_of_uniform
      D hfinite N U Cp hfour

/-- The complete native old/new absolute-band statistic is controlled by the
successor first moment and the two absolute-face second moments.  The proof
uses the full old-minimizer conversion and integral Cauchy--Schwarz, not an
independence or product-law assumption on old and new fields. -/
theorem cumulativeAbsoluteBandSecondMoment_le_faceBudgets
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q ≤
      (‖WithLp.fst Q‖ ^ 2 + 2 * (ν⁻¹) ^ 2 * ‖WithLp.snd Q‖ ^ 2) *
          (∫ a, bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)
            ∂(law D).prod (offsetLaw U)) +
        8 * (ν⁻¹) ^ 2 * ‖WithLp.fst Q‖ ^ 2 *
          (Real.sqrt (∫ a, bandFaceSquareSum (nativeOldCellData D hfinite N U a) ^ 2
              ∂(law D).prod (offsetLaw U)) *
            Real.sqrt (∫ a, bandFaceSquareSum (nativeNextBandCellData D hfinite N U a) ^ 2
              ∂(law D).prod (offsetLaw U))) := by
  let G0 := cumulativeAugmentedFaceField D hfinite N
  let Gb := nativeNextBandAugmentedField D hfinite N
  let μ := (law D).prod (offsetLaw U)
  let Sold : Ω × GridOffset U → ℝ := fun a =>
    bandFaceSquareSum (augmentedCellFaceData G0 U a 0)
  let Snew : Ω × GridOffset U → ℝ := fun a =>
    bandFaceSquareSum (augmentedCellFaceData Gb U a 0)
  let c0 := ‖WithLp.fst Q‖ ^ 2 + 2 * (ν⁻¹) ^ 2 * ‖WithLp.snd Q‖ ^ 2
  let c1 := 8 * (ν⁻¹) ^ 2 * ‖WithLp.fst Q‖ ^ 2
  have hA := integrable_native_absoluteBandMoment D hfinite N U ν hν Q
  have hC := integrable_native_datumFaceMoment D hfinite N U ν Q
  have hSnew : Integrable Snew μ := by
    have h := integrable_bandFaceSquareSum_pow_comp (α := Ω × GridOffset U) (μ := μ)
      Gb U id measurable_id 1
    simpa only [Snew, Gb, pow_one, id_eq] using h
  have hProd : Integrable (fun a => Sold a * Snew a) μ := by
    exact integrable_bandFaceSquareSum_mul_comp (α := Ω × GridOffset U) (μ := μ)
      G0 Gb U id measurable_id
  have hOldSq : Integrable (fun a => Sold a ^ 2) μ := by
    exact integrable_bandFaceSquareSum_pow_comp G0 U id measurable_id 2
  have hNewSq : Integrable (fun a => Snew a ^ 2) μ := by
    exact integrable_bandFaceSquareSum_pow_comp Gb U id measurable_id 2
  have hOldSq0 : 0 ≤ᵐ[μ] (fun a => Sold a ^ 2) := ae_of_all _ (fun a => sq_nonneg _)
  have hNewSq0 : 0 ≤ᵐ[μ] (fun a => Snew a ^ 2) := ae_of_all _ (fun a => sq_nonneg _)
  have he : ∀ᵐ a ∂μ, |Sold a * Snew a| ≤
      Real.sqrt (Sold a ^ 2) * Real.sqrt (Snew a ^ 2) := by
    filter_upwards with a
    dsimp only [Sold, Snew]
    rw [abs_of_nonneg (mul_nonneg (bandFaceSquareSum_nonneg _)
      (bandFaceSquareSum_nonneg _)), Real.sqrt_sq (bandFaceSquareSum_nonneg _),
      Real.sqrt_sq (bandFaceSquareSum_nonneg _)]
  have hcs := SquareIce.InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral
    hOldSq hNewSq hOldSq0 hNewSq0 he
  have hprod : (∫ a, Sold a * Snew a ∂μ) ≤
      Real.sqrt (∫ a, Sold a ^ 2 ∂μ) * Real.sqrt (∫ a, Snew a ^ 2 ∂μ) := by
    rw [abs_of_nonneg (integral_nonneg (fun a => mul_nonneg
      (by dsimp only [Sold]; exact bandFaceSquareSum_nonneg _)
      (by dsimp only [Snew]; exact bandFaceSquareSum_nonneg _)))] at hcs
    exact hcs
  have hc1 : 0 ≤ c1 := by dsimp only [c1]; positivity
  change cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q ≤
    c0 * (∫ a, Snew a ∂μ) + c1 *
      (Real.sqrt (∫ a, Sold a ^ 2 ∂μ) * Real.sqrt (∫ a, Snew a ^ 2 ∂μ))
  calc
    cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q ≤
        ∫ a, oldMinimizerDatumFaceBound U ν
          (nativeOldCellData D hfinite N U a) Q *
            bandFaceSquareSum (nativeNextBandCellData D hfinite N U a) ∂μ :=
      cumulativeAbsoluteBandSecondMoment_le_datumFaceMoment D hfinite N U ν hν Q hA hC
    _ = c0 * (∫ a, Snew a ∂μ) + c1 * (∫ a, Sold a * Snew a ∂μ) := by
      rw [show (fun a => oldMinimizerDatumFaceBound U ν
          (nativeOldCellData D hfinite N U a) Q *
            bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)) =
          (fun a => c0 * Snew a + c1 * (Sold a * Snew a)) by
        funext a
        dsimp only [Sold, Snew, G0, Gb, c0, c1]
        rw [nativeNextBandCellData_eq_augmentedCellFaceData D hfinite N U]
        unfold oldMinimizerDatumFaceBound
        ring]
      rw [integral_add (hSnew.const_mul c0) (hProd.const_mul c1),
        integral_const_mul, integral_const_mul]
    _ ≤ c0 * (∫ a, Snew a ∂μ) + c1 *
        (Real.sqrt (∫ a, Sold a ^ 2 ∂μ) * Real.sqrt (∫ a, Snew a ^ 2 ∂μ)) := by
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hprod hc1)

/-- **Actual cutoff-rate theorem.**  On the original augmented law and
independent offset law, the complete absolute old/new statistic has at most
quadratic growth in the number of retained dyadic levels.  The constant is
independent of the cutoff but may depend on the model, statistical interfaces,
cell, mass parameter and datum. -/
theorem exists_cumulativeAbsoluteBandSecondMoment_quadratic_cutoff_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      cumulativeAbsoluteBandSecondMoment D (actualOddFiniteField D E hradius)
        N U ν hν Q ≤ C * (N + 1 : ℝ) ^ 2 := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨Cp, hCp, hbudgets⟩ := exists_nativeAbsoluteFaceSqSq_bounds
    D E hradius hcross S U
  let mn : ℝ := (U.m * U.n : ℝ)
  let c0 := ‖WithLp.fst Q‖ ^ 2 + 2 * (ν⁻¹) ^ 2 * ‖WithLp.snd Q‖ ^ 2
  let c1 := 8 * (ν⁻¹) ^ 2 * ‖WithLp.fst Q‖ ^ 2
  let C := 1 + c0 * (1 + mn ^ 2 * Cp) + c1 * (mn ^ 2 * Cp)
  have hmn : 0 ≤ mn := by dsimp only [mn]; positivity
  have hc0 : 0 ≤ c0 := by dsimp only [c0]; positivity
  have hc1 : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun N => ?_⟩
  let μ := (law D).prod (offsetLaw U)
  let Snew : Ω × GridOffset U → ℝ := fun a =>
    bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)
  let Xold : ℝ := ∫ a, bandFaceSquareSum (nativeOldCellData D hfinite N U a) ^ 2 ∂μ
  let Xnew : ℝ := ∫ a, Snew a ^ 2 ∂μ
  have hb := hbudgets N
  have hOldSq : Xold ≤ mn ^ 2 * (Cp * (N + 1 : ℝ) ^ 4) := hb.1
  have hNewSq : Xnew ≤ mn ^ 2 * Cp := hb.2
  have hRold : 0 ≤ mn * Real.sqrt Cp * (N + 1 : ℝ) ^ 2 := by positivity
  have hRnew : 0 ≤ mn * Real.sqrt Cp := by positivity
  have hSqrtOld : Real.sqrt Xold ≤ mn * Real.sqrt Cp * (N + 1 : ℝ) ^ 2 := by
    apply (Real.sqrt_le_left hRold).2
    calc
      Xold ≤ mn ^ 2 * (Cp * (N + 1 : ℝ) ^ 4) := hOldSq
      _ = (mn * Real.sqrt Cp * (N + 1 : ℝ) ^ 2) ^ 2 := by
        symm
        calc
          (mn * Real.sqrt Cp * (N + 1 : ℝ) ^ 2) ^ 2 =
              mn ^ 2 * (Real.sqrt Cp) ^ 2 * (N + 1 : ℝ) ^ 4 := by ring
          _ = _ := by rw [Real.sq_sqrt hCp.le]; ring
  have hSqrtNew : Real.sqrt Xnew ≤ mn * Real.sqrt Cp := by
    apply (Real.sqrt_le_left hRnew).2
    calc
      Xnew ≤ mn ^ 2 * Cp := hNewSq
      _ = (mn * Real.sqrt Cp) ^ 2 := by
        symm
        calc
          (mn * Real.sqrt Cp) ^ 2 = mn ^ 2 * (Real.sqrt Cp) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hCp.le]
  have hSnewInt : Integrable Snew μ := by
    dsimp only [Snew]
    rw [nativeNextBandCellData_eq_augmentedCellFaceData D hfinite N U]
    have h := integrable_bandFaceSquareSum_pow_comp (α := Ω × GridOffset U) (μ := μ)
      (nativeNextBandAugmentedField D hfinite N) U id measurable_id 1
    simpa only [pow_one, id_eq] using h
  have hNewSqInt : Integrable (fun a => Snew a ^ 2) μ := by
    dsimp only [Snew]
    rw [nativeNextBandCellData_eq_augmentedCellFaceData D hfinite N U]
    exact integrable_bandFaceSquareSum_pow_comp (α := Ω × GridOffset U) (μ := μ)
      (nativeNextBandAugmentedField D hfinite N) U id measurable_id 2
  have hFirst : (∫ a, Snew a ∂μ) ≤ 1 + mn ^ 2 * Cp := by
    calc
      (∫ a, Snew a ∂μ) ≤ ∫ a, (1 + Snew a ^ 2) ∂μ := by
        apply integral_mono hSnewInt ((integrable_const 1).add hNewSqInt)
        intro a
        change Snew a ≤ 1 + Snew a ^ 2
        nlinarith [sq_nonneg (Snew a - 1)]
      _ = 1 + Xnew := by
        rw [integral_add (integrable_const 1) hNewSqInt]
        simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        rfl
      _ ≤ 1 + mn ^ 2 * Cp := add_le_add (le_refl 1) hNewSq
  have hbase := cumulativeAbsoluteBandSecondMoment_le_faceBudgets
    D hfinite N U ν hν Q
  change cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q ≤
    c0 * (∫ a, Snew a ∂μ) + c1 * (Real.sqrt Xold * Real.sqrt Xnew) at hbase
  have hfactor : (mn * Real.sqrt Cp * (N + 1 : ℝ) ^ 2) * (mn * Real.sqrt Cp) =
      mn ^ 2 * Cp * (N + 1 : ℝ) ^ 2 := by
    calc
      _ = mn ^ 2 * (Real.sqrt Cp) ^ 2 * (N + 1 : ℝ) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hCp.le]
  calc
    cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q ≤
        c0 * (∫ a, Snew a ∂μ) + c1 * (Real.sqrt Xold * Real.sqrt Xnew) := hbase
    _ ≤ c0 * (1 + mn ^ 2 * Cp) + c1 *
        ((mn * Real.sqrt Cp * (N + 1 : ℝ) ^ 2) * (mn * Real.sqrt Cp)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hFirst hc0
      · apply mul_le_mul_of_nonneg_left _ hc1
        exact mul_le_mul hSqrtOld hSqrtNew (Real.sqrt_nonneg _) hRold
    _ = c0 * (1 + mn ^ 2 * Cp) + c1 * (mn ^ 2 * Cp) * (N + 1 : ℝ) ^ 2 := by
      rw [hfactor]
      ring
    _ ≤ C * (N + 1 : ℝ) ^ 2 := by
      have hN : (1 : ℝ) ≤ (N + 1 : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
      have hT : (1 : ℝ) ≤ (N + 1 : ℝ) ^ 2 := one_le_pow₀ hN
      have hleft : 0 ≤ c0 * (1 + mn ^ 2 * Cp) := by positivity
      calc
        c0 * (1 + mn ^ 2 * Cp) + c1 * (mn ^ 2 * Cp) * (N + 1 : ℝ) ^ 2 ≤
            (c0 * (1 + mn ^ 2 * Cp)) * (N + 1 : ℝ) ^ 2 +
              c1 * (mn ^ 2 * Cp) * (N + 1 : ℝ) ^ 2 := by
          apply add_le_add _ le_rfl
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hT hleft
        _ = (c0 * (1 + mn ^ 2 * Cp) + c1 * (mn ^ 2 * Cp)) *
            (N + 1 : ℝ) ^ 2 := by ring
        _ ≤ C * (N + 1 : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp only [C]
          linarith

/-- Logarithmic-cutoff form of the same actual estimate.  This is an upper
rate, not an assertion that the statistic tends to zero. -/
theorem exists_cumulativeAbsoluteBandSecondMoment_log_cutoff_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      cumulativeAbsoluteBandSecondMoment D (actualOddFiniteField D E hradius)
        N U ν hν Q ≤ C * (1 + Real.logb 2 ((2 : ℝ) ^ N)) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_cumulativeAbsoluteBandSecondMoment_quadratic_cutoff_bound
    D E hradius hcross S U ν hν Q
  refine ⟨C, hC, fun N => ?_⟩
  have hlog : Real.logb 2 ((2 : ℝ) ^ N) = (N : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  simpa only [hlog, add_comm 1 (N : ℝ)] using hbound N

/-- **Weighted dyadic summability.**  The fourth power of the logarithmic
cutoff is an integrable majorant: the complete literal absolute-band statistic
is summable after multiplication by `(1+log₂(2^N))⁻⁴`.  No unweighted
summability, cutoff-uniform bound or small-mass response is claimed. -/
theorem summable_logFourthWeighted_cumulativeAbsoluteBandSecondMoment
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) :
    Summable (fun N : ℕ => ((1 + Real.logb 2 ((2 : ℝ) ^ N)) ^ 4)⁻¹ *
      cumulativeAbsoluteBandSecondMoment D (actualOddFiniteField D E hradius)
        N U ν hν Q) := by
  obtain ⟨C, hC, hbound⟩ := exists_cumulativeAbsoluteBandSecondMoment_quadratic_cutoff_bound
    D E hradius hcross S U ν hν Q
  have hlog (N : ℕ) : Real.logb 2 ((2 : ℝ) ^ N) = (N : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hnonneg (N : ℕ) : 0 ≤ ((1 + Real.logb 2 ((2 : ℝ) ^ N)) ^ 4)⁻¹ *
      cumulativeAbsoluteBandSecondMoment D (actualOddFiniteField D E hradius)
        N U ν hν Q := by
    apply mul_nonneg (by positivity)
    exact absoluteBandSecondMoment_nonneg U _ _ _ ν hν Q
  have hdom (N : ℕ) : ((1 + Real.logb 2 ((2 : ℝ) ^ N)) ^ 4)⁻¹ *
      cumulativeAbsoluteBandSecondMoment D (actualOddFiniteField D E hradius)
        N U ν hν Q ≤ C * ((N + 1 : ℝ) ^ 2)⁻¹ := by
    calc
      _ ≤ ((1 + Real.logb 2 ((2 : ℝ) ^ N)) ^ 4)⁻¹ *
          (C * (N + 1 : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_left (hbound N) (by positivity)
      _ = C * ((N + 1 : ℝ) ^ 2)⁻¹ := by
        rw [hlog]
        have hn : (N + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hn]; ring
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hshiftNat : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    exact (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).2 hbase
  have hshift : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ 2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hshiftNat
  exact Summable.of_nonneg_of_le hnonneg hdom (hshift.mul_left C)

/-- The weighted absolute-band statistic tends to zero, an immediate but
useful decay form of weighted dyadic summability. -/
theorem tendsto_logFourthWeighted_cumulativeAbsoluteBandSecondMoment
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) :
    Tendsto (fun N : ℕ => ((1 + Real.logb 2 ((2 : ℝ) ^ N)) ^ 4)⁻¹ *
      cumulativeAbsoluteBandSecondMoment D (actualOddFiniteField D E hradius)
        N U ν hν Q) atTop (𝓝 0) := by
  exact (summable_logFourthWeighted_cumulativeAbsoluteBandSecondMoment
    D E hradius hcross S U ν hν Q).tendsto_atTop_zero

end

end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
