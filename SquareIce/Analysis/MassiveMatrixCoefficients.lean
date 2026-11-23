import SquareIce.Analysis.MassiveGreenCoefficients
import Mathlib.Topology.Instances.Matrix

/-!
# Finite and matrix assembly of massive Green coefficients

This module supplies the deterministic coefficient assembly omitted by
`MassiveGreenCoefficients.lean`: fixed lattice translations, finite complex
linear combinations, and the induced action of a finite matrix kernel on
vector-valued `Lp` observables on the phase-augmented environment.

The vector fibres are finite pi types with their supremum norm.  Thus
`Lp (Fin n → ℂ) p (law D)` is the usual vector-valued `Lp` space for those
normed fibres.  No Fourier-symbol or resolvent identity is assumed.
-/

open scoped BigOperators Topology Real ENNReal
open Filter MeasureTheory Set

namespace SquareIce.MassiveHeat

open InfiniteVolume InfiniteVolume.PhaseAugmented

noncomputable section

/-- A coefficient kernel translated by a fixed lattice vector. -/
def translatedCoefficient (t : Lattice) (K : Lattice → ℂ) : Lattice → ℂ :=
  fun z => K (z - t)

lemma summable_translatedCoefficient {K : Lattice → ℂ}
    (hK : Summable K) (t : Lattice) : Summable (translatedCoefficient t K) := by
  exact (Equiv.subRight t).summable_iff.2 hK

lemma tsum_norm_translatedCoefficient (t : Lattice) (K : Lattice → ℂ) :
    (∑' z, ‖translatedCoefficient t K z‖) = ∑' z, ‖K z‖ := by
  exact (Equiv.subRight t).tsum_eq (fun z => ‖K z‖)

/-- A finite complex linear combination of fixed translations of a finite
family of kernels. -/
def finiteCoefficientCombination {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (t : ι → Lattice) (K : ι → Lattice → ℂ) : Lattice → ℂ :=
  fun z => ∑ i ∈ s, c i * translatedCoefficient (t i) (K i) z

lemma summable_finiteCoefficientCombination {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (t : ι → Lattice) (K : ι → Lattice → ℂ)
    (hK : ∀ i ∈ s, Summable (K i)) :
    Summable (finiteCoefficientCombination s c t K) := by
  apply summable_sum
  intro i hi
  exact (summable_translatedCoefficient (hK i hi) (t i)).mul_left (c i)

/-- The sharp entrywise triangle bound for a finite translated combination. -/
lemma tsum_norm_finiteCoefficientCombination_le {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (t : ι → Lattice) (K : ι → Lattice → ℂ)
    (hK : ∀ i ∈ s, Summable (K i)) :
    (∑' z, ‖finiteCoefficientCombination s c t K z‖) ≤
      ∑ i ∈ s, ‖c i‖ * ∑' z, ‖K i z‖ := by
  have hterm : ∀ i ∈ s,
      Summable (fun z => ‖c i * translatedCoefficient (t i) (K i) z‖) := by
    intro i hi
    simpa only [norm_mul] using
      (summable_translatedCoefficient (hK i hi) (t i)).norm.mul_left ‖c i‖
  have hsum : Summable (fun z =>
      ∑ i ∈ s, ‖c i * translatedCoefficient (t i) (K i) z‖) := by
    exact summable_sum hterm
  calc
    (∑' z, ‖finiteCoefficientCombination s c t K z‖)
        ≤ ∑' z, ∑ i ∈ s, ‖c i * translatedCoefficient (t i) (K i) z‖ := by
      apply Summable.tsum_le_tsum
      · intro z
        exact norm_sum_le _ _
      · exact (summable_finiteCoefficientCombination s c t K hK).norm
      · exact hsum
    _ = ∑ i ∈ s, ∑' z, ‖c i * translatedCoefficient (t i) (K i) z‖ := by
      exact (hasSum_sum (fun i hi => (hterm i hi).hasSum)).tsum_eq
    _ = ∑ i ∈ s, ‖c i‖ * ∑' z, ‖K i z‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp_rw [norm_mul]
      rw [tsum_mul_left, tsum_norm_translatedCoefficient]

end
end SquareIce.MassiveHeat


namespace SquareIce.MassiveHeat

open InfiniteVolume InfiniteVolume.PhaseAugmented

noncomputable section

lemma tsum_norm_complexMassiveWalkKernelSecondDifference_le
    {μ : ℝ} (hμ : 0 < μ) (a b : CardinalDirection) :
    (∑' z, ‖complexMassiveWalkKernelSecondDifference μ a b z‖) ≤ 32 * μ⁻¹ := by
  calc
    (∑' z, ‖complexMassiveWalkKernelSecondDifference μ a b z‖) =
        ∑' z, |difference (directionVector b)
          (difference (directionVector a) (massiveWalkKernel μ)) z| := by
      apply tsum_congr
      intro z
      exact RCLike.norm_ofReal _
    _ ≤ 32 * μ⁻¹ := tsum_abs_massiveWalkKernel_secondDifference_le hμ a b

/-- The precise finite family used to assemble matrix entries from actual
second differences of the massive classical-walk Green function. -/
def massiveSecondDifferenceCombination {ι : Type*} (μ : ℝ) (s : Finset ι)
    (c : ι → ℂ) (t : ι → Lattice) (a b : ι → CardinalDirection) : Lattice → ℂ :=
  finiteCoefficientCombination s c t
    (fun i => complexMassiveWalkKernelSecondDifference μ (a i) (b i))

/-- Construction identity: the assembled coefficient is literally the
indicated combination of the time-integrated second Green differences. -/
lemma massiveSecondDifferenceCombination_apply {ι : Type*} {μ : ℝ} (hμ : 0 < μ)
    (s : Finset ι) (c : ι → ℂ) (t : ι → Lattice) (a b : ι → CardinalDirection)
    (z : Lattice) :
    massiveSecondDifferenceCombination μ s c t a b z =
      ∑ i ∈ s, c i * (massiveSecondDifferenceKernel μ (a i) (b i) (z - t i) : ℂ) := by
  unfold massiveSecondDifferenceCombination finiteCoefficientCombination
    translatedCoefficient complexMassiveWalkKernelSecondDifference
  apply Finset.sum_congr rfl
  intro i hi
  rw [massiveSecondDifferenceKernel_eq_difference hμ]

lemma summable_massiveSecondDifferenceCombination {ι : Type*} {μ : ℝ} (hμ : 0 < μ)
    (s : Finset ι) (c : ι → ℂ) (t : ι → Lattice) (a b : ι → CardinalDirection) :
    Summable (massiveSecondDifferenceCombination μ s c t a b) := by
  apply summable_finiteCoefficientCombination
  intro i hi
  exact summable_complexMassiveWalkKernelSecondDifference hμ (a i) (b i)

/-- Uniform `32 / μ` control of an arbitrary finite translated complex
combination, with every complex coefficient accounted for by its modulus. -/
lemma tsum_norm_massiveSecondDifferenceCombination_le {ι : Type*} {μ : ℝ}
    (hμ : 0 < μ) (s : Finset ι) (c : ι → ℂ) (t : ι → Lattice)
    (a b : ι → CardinalDirection) :
    (∑' z, ‖massiveSecondDifferenceCombination μ s c t a b z‖) ≤
      (∑ i ∈ s, ‖c i‖) * (32 * μ⁻¹) := by
  calc
    (∑' z, ‖massiveSecondDifferenceCombination μ s c t a b z‖)
        ≤ ∑ i ∈ s, ‖c i‖ * ∑' z,
          ‖complexMassiveWalkKernelSecondDifference μ (a i) (b i) z‖ := by
      apply tsum_norm_finiteCoefficientCombination_le
      intro i hi
      exact summable_complexMassiveWalkKernelSecondDifference hμ (a i) (b i)
    _ ≤ ∑ i ∈ s, ‖c i‖ * (32 * μ⁻¹) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (tsum_norm_complexMassiveWalkKernelSecondDifference_le hμ (a i) (b i))
        (norm_nonneg _)
    _ = (∑ i ∈ s, ‖c i‖) * (32 * μ⁻¹) := by rw [Finset.sum_mul]

/-- Scalar phase-action bound for the genuine assembled Green coefficient. -/
theorem norm_convolutionOperator_massiveSecondDifferenceCombination_le
    {ι : Type*} (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) (s : Finset ι) (c : ι → ℂ) (t : ι → Lattice)
    (a b : ι → CardinalDirection) :
    ‖convolutionOperator D p (massiveSecondDifferenceCombination μ s c t a b)‖ ≤
      (∑ i ∈ s, ‖c i‖) * (32 * μ⁻¹) := by
  calc
    ‖convolutionOperator D p (massiveSecondDifferenceCombination μ s c t a b)‖
        ≤ ∑' z, ‖massiveSecondDifferenceCombination μ s c t a b z‖ :=
      norm_convolutionOperator_le D p
        (summable_massiveSecondDifferenceCombination hμ s c t a b)
    _ ≤ (∑ i ∈ s, ‖c i‖) * (32 * μ⁻¹) :=
      tsum_norm_massiveSecondDifferenceCombination_le hμ s c t a b

end
end SquareIce.MassiveHeat


namespace SquareIce.MassiveHeat

open InfiniteVolume InfiniteVolume.PhaseAugmented

noncomputable section

/-- The finite entrywise `ℓ¹` weight controlling matrix multiplication on
supremum-normed finite complex vector spaces. -/
def matrixEntryWeight {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖

lemma matrixEntryWeight_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : 0 ≤ matrixEntryWeight A := by
  unfold matrixEntryWeight
  positivity

lemma norm_matrix_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (v : n → ℂ) :
    ‖Matrix.mulVec A v‖ ≤ matrixEntryWeight A * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (matrixEntryWeight_nonneg A) (norm_nonneg v))).2
  intro i
  calc
    ‖Matrix.mulVec A v i‖ = ‖∑ j, A i j * v j‖ := rfl
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ = ∑ j, ‖A i j‖ * ‖v j‖ := by simp only [norm_mul]
    _ ≤ ∑ j, ‖A i j‖ * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)
    _ = (∑ j, ‖A i j‖) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ matrixEntryWeight A * ‖v‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Finset.single_le_sum
        (fun k hk => Finset.sum_nonneg (fun j hj => norm_nonneg (A k j)))
        (Finset.mem_univ i)

/-- Matrix multiplication as a continuous linear map on supremum-normed finite
complex vector spaces, with an explicit entrywise continuity bound. -/
def matrixVectorCLM {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : (n → ℂ) →L[ℂ] (m → ℂ) :=
  LinearMap.mkContinuous A.mulVecLin (matrixEntryWeight A)
    (norm_matrix_mulVec_le A)

@[simp] lemma matrixVectorCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (v : n → ℂ) : matrixVectorCLM A v = Matrix.mulVec A v := rfl

lemma norm_matrixVectorCLM_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ‖matrixVectorCLM A‖ ≤ matrixEntryWeight A := by
  exact LinearMap.mkContinuous_norm_le _ (matrixEntryWeight_nonneg A) _

lemma summable_matrixEntryWeight {ι m n : Type*} [Fintype m] [Fintype n]
    {A : ι → Matrix m n ℂ} (hA : ∀ i j, Summable (fun z => A z i j)) :
    Summable (fun z => matrixEntryWeight (A z)) := by
  unfold matrixEntryWeight
  apply summable_sum
  intro i hi
  apply summable_sum
  intro j hj
  exact (hA i j).norm

/-- The actual augmented translation acting on vector-valued `Lp`
observables. -/
def vectorTranslateLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : Lattice) :
    Lp E p (law D) →ₗᵢ[ℂ] Lp E p (law D) :=
  Lp.compMeasurePreservingₗᵢ ℂ (augTranslate z) (measurePreserving_augTranslate D z)

@[simp] lemma norm_vectorTranslateLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z : Lattice) (v : Lp E p (law D)) :
    ‖vectorTranslateLp D p z v‖ = ‖v‖ :=
  Lp.norm_compMeasurePreserving _ _

lemma coeFn_vectorTranslateLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : Lattice)
    (v : Lp E p (law D)) :
    vectorTranslateLp D p z v =ᵐ[law D] fun x => v (augTranslate z x) :=
  Lp.coeFn_compMeasurePreserving _ _

/-- One lattice term of a finite-matrix phase-action operator. -/
def matrixConvolutionTerm {m n : Type*} [Fintype m] [Fintype n]
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Lattice → Matrix m n ℂ) (z : Lattice) :
    Lp (n → ℂ) p (law D) →L[ℂ] Lp (m → ℂ) p (law D) :=
  ((matrixVectorCLM (A z)).compLpL p (law D)).comp
    (vectorTranslateLp D p z).toContinuousLinearMap

lemma norm_matrixConvolutionTerm_le {m n : Type*} [Fintype m] [Fintype n]
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Lattice → Matrix m n ℂ) (z : Lattice) :
    ‖matrixConvolutionTerm D p A z‖ ≤ matrixEntryWeight (A z) := by
  calc
    ‖matrixConvolutionTerm D p A z‖ ≤
        ‖(matrixVectorCLM (A z)).compLpL p (law D)‖ *
          ‖(vectorTranslateLp (E := n → ℂ) D p z).toContinuousLinearMap‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖matrixVectorCLM (A z)‖ * 1 := by
      exact mul_le_mul (ContinuousLinearMap.norm_compLpL_le _)
        (LinearIsometry.norm_toContinuousLinearMap_le _)
        (norm_nonneg _) (norm_nonneg _)
    _ = ‖matrixVectorCLM (A z)‖ := mul_one _
    _ ≤ matrixEntryWeight (A z) := norm_matrixVectorCLM_le _

lemma summable_matrixConvolutionTerm {m n : Type*} [Fintype m] [Fintype n]
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : Lattice → Matrix m n ℂ}
    (hA : ∀ i j, Summable (fun z => A z i j)) :
    Summable (matrixConvolutionTerm D p A) := by
  apply Summable.of_norm_bounded (summable_matrixEntryWeight hA)
  exact norm_matrixConvolutionTerm_le D p A

/-- Finite-matrix convolution on the genuine phase-augmented vector `Lp`
space.  Every lattice term first translates the environment and then applies
the matrix coefficient pointwise. -/
def matrixConvolutionOperator {m n : Type*} [Fintype m] [Fintype n]
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Lattice → Matrix m n ℂ) :
    Lp (n → ℂ) p (law D) →L[ℂ] Lp (m → ℂ) p (law D) :=
  ∑' z, matrixConvolutionTerm D p A z

/-- Induced vector-`Lp` operator-norm bound proved from entrywise scalar
summability, with no separate matrix-summability hypothesis. -/
theorem norm_matrixConvolutionOperator_le {m n : Type*} [Fintype m] [Fintype n]
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : Lattice → Matrix m n ℂ}
    (hA : ∀ i j, Summable (fun z => A z i j)) :
    ‖matrixConvolutionOperator D p A‖ ≤ ∑' z, matrixEntryWeight (A z) := by
  apply tsum_of_norm_bounded (summable_matrixEntryWeight hA).hasSum
  exact norm_matrixConvolutionTerm_le D p A

/-- Evaluation of the assembled matrix operator as the expected `Lp` series. -/
lemma matrixConvolutionOperator_apply {m n : Type*} [Fintype m] [Fintype n]
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : Lattice → Matrix m n ℂ}
    (hA : ∀ i j, Summable (fun z => A z i j)) (v : Lp (n → ℂ) p (law D)) :
    matrixConvolutionOperator D p A v =
      ∑' z, (matrixVectorCLM (A z)).compLpL p (law D)
        (vectorTranslateLp D p z v) := by
  exact (ContinuousLinearMap.apply ℂ (Lp (m → ℂ) p (law D)) v).map_tsum
    (summable_matrixConvolutionTerm D p hA)

end
end SquareIce.MassiveHeat


namespace SquareIce.MassiveHeat

open InfiniteVolume InfiniteVolume.PhaseAugmented

noncomputable section

/-- Pointwise formula for a matrix convolution lattice term. -/
lemma coeFn_matrixConvolutionTerm {m n : Type*} [Fintype m] [Fintype n]
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Lattice → Matrix m n ℂ) (z : Lattice) (v : Lp (n → ℂ) p (law D)) :
    matrixConvolutionTerm D p A z v =ᵐ[law D]
      fun x => Matrix.mulVec (A z) (v (augTranslate z x)) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (matrixVectorCLM (A z))
      (vectorTranslateLp D p z v), coeFn_vectorTranslateLp D p z v] with x hM hT
  change ((matrixVectorCLM (A z)).compLpL p (law D)
    (vectorTranslateLp D p z v)) x = _
  rw [hM, hT]
  rfl

lemma tsum_matrixEntryWeight {m n : Type*} [Fintype m] [Fintype n]
    {A : Lattice → Matrix m n ℂ} (hA : ∀ i j, Summable (fun z => A z i j)) :
    (∑' z, matrixEntryWeight (A z)) = ∑ i, ∑ j, ∑' z, ‖A z i j‖ := by
  unfold matrixEntryWeight
  have hi : ∀ i, Summable (fun z => ∑ j, ‖A z i j‖) := by
    intro i
    apply summable_sum
    intro j hj
    exact (hA i j).norm
  calc
    (∑' z, ∑ i, ∑ j, ‖A z i j‖) = ∑ i, ∑' z, ∑ j, ‖A z i j‖ := by
      exact (hasSum_sum (fun i _ => (hi i).hasSum)).tsum_eq
    _ = ∑ i, ∑ j, ∑' z, ‖A z i j‖ := by
      apply Finset.sum_congr rfl
      intro i hi'
      exact (hasSum_sum (fun j _ => (hA i j).norm.hasSum)).tsum_eq

/-- A genuine finite matrix kernel whose `(i,j)` entry is an independently
chosen finite translated complex combination of actual second Green
differences. -/
def massiveSecondDifferenceMatrix {ι m n : Type*} [Fintype m] [Fintype n]
    (μ : ℝ) (s : m → n → Finset ι) (c : m → n → ι → ℂ)
    (t : m → n → ι → Lattice) (a b : m → n → ι → CardinalDirection) :
    Lattice → Matrix m n ℂ :=
  fun z i j => massiveSecondDifferenceCombination μ (s i j) (c i j) (t i j)
    (a i j) (b i j) z

lemma summable_massiveSecondDifferenceMatrix_entry {ι m n : Type*}
    [Fintype m] [Fintype n] {μ : ℝ} (hμ : 0 < μ)
    (s : m → n → Finset ι) (c : m → n → ι → ℂ)
    (t : m → n → ι → Lattice) (a b : m → n → ι → CardinalDirection)
    (i : m) (j : n) :
    Summable (fun z => massiveSecondDifferenceMatrix μ s c t a b z i j) := by
  exact summable_massiveSecondDifferenceCombination hμ (s i j) (c i j) (t i j)
    (a i j) (b i j)

/-- Final matrix/vector phase-action estimate.  The right side depends only on
the literal complex coefficients and the proved second-Green constant. -/
theorem norm_matrixConvolutionOperator_massiveSecondDifferenceMatrix_le
    {ι m n : Type*} [Fintype m] [Fintype n]
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (s : m → n → Finset ι) (c : m → n → ι → ℂ)
    (t : m → n → ι → Lattice) (a b : m → n → ι → CardinalDirection) :
    ‖matrixConvolutionOperator D p (massiveSecondDifferenceMatrix μ s c t a b)‖ ≤
      ∑ i, ∑ j, (∑ k ∈ s i j, ‖c i j k‖) * (32 * μ⁻¹) := by
  have hA := summable_massiveSecondDifferenceMatrix_entry hμ s c t a b
  calc
    ‖matrixConvolutionOperator D p (massiveSecondDifferenceMatrix μ s c t a b)‖
        ≤ ∑' z, matrixEntryWeight (massiveSecondDifferenceMatrix μ s c t a b z) :=
      norm_matrixConvolutionOperator_le D p hA
    _ = ∑ i, ∑ j, ∑' z,
        ‖massiveSecondDifferenceMatrix μ s c t a b z i j‖ :=
      tsum_matrixEntryWeight hA
    _ ≤ ∑ i, ∑ j, (∑ k ∈ s i j, ‖c i j k‖) * (32 * μ⁻¹) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact tsum_norm_massiveSecondDifferenceCombination_le hμ
        (s i j) (c i j) (t i j) (a i j) (b i j)

end
end SquareIce.MassiveHeat


#print axioms SquareIce.MassiveHeat.tsum_norm_finiteCoefficientCombination_le
#print axioms SquareIce.MassiveHeat.massiveSecondDifferenceCombination_apply
#print axioms SquareIce.MassiveHeat.norm_convolutionOperator_massiveSecondDifferenceCombination_le
#print axioms SquareIce.MassiveHeat.norm_matrixConvolutionOperator_le
#print axioms SquareIce.MassiveHeat.coeFn_matrixConvolutionTerm
#print axioms SquareIce.MassiveHeat.norm_matrixConvolutionOperator_massiveSecondDifferenceMatrix_le
