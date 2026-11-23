import SquareIce.InfiniteVolume.StreamResolventMultiplier
import SquareIce.Analysis.MassiveFirstFamilyCoefficientRepresentations

/-!
# Matrix-valued coefficients for the gradient of the scalar stream correctors

The literal four-face phase gradient of each genuine scalar corrector is written
using fixed translates of the four reflected first-family kernels.  The common
scalar is `SquareIce.Stream.faceScale = 2^(-1/2)`.  All estimates are the
second-difference bounds, with their `1/mu` mass dependence; this is not the
mass-uniform estimate `eq:mul1`.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.SecondFamilyUniformHeatKernel

noncomputable section

/-- The four face components on every phase-augmented `Lp`, with exactly the
same translations, signs and normalization as `phaseComponent`. -/
noncomputable def phaseComponentLp (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Fin 4 → Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) :=
  ![((SquareIce.Stream.faceScale : ℂ) •
      ((translateLp D p (step 0)).toContinuousLinearMap - ContinuousLinearMap.id ℂ _)),
    ((SquareIce.Stream.faceScale : ℂ) •
      ((translateLp D p (step 0)).toContinuousLinearMap.comp
        ((translateLp D p (step 1)).toContinuousLinearMap - ContinuousLinearMap.id ℂ _))),
    (-(SquareIce.Stream.faceScale : ℂ) •
      ((translateLp D p (step 1)).toContinuousLinearMap.comp
        ((translateLp D p (step 0)).toContinuousLinearMap - ContinuousLinearMap.id ℂ _))),
    (-(SquareIce.Stream.faceScale : ℂ) •
      ((translateLp D p (step 1)).toContinuousLinearMap - ContinuousLinearMap.id ℂ _))]

@[simp] lemma phaseComponentLp_two (D : StationaryModel) :
    phaseComponentLp D 2 = phaseComponent D := rfl

abbrev correctorOneKernel (μ : ℝ) : Lattice → ℂ :=
  reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA1OverDen μ))
abbrev correctorTwoKernel (μ : ℝ) : Lattice → ℂ :=
  reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA2OverDen μ))

abbrev reflectedB1A1 (μ : ℝ) : Lattice → ℂ :=
  reflectCoefficient (smoothPeriodicKernel2Lattice (periodicB1A1Coefficient μ))
abbrev reflectedB2A1 (μ : ℝ) : Lattice → ℂ :=
  reflectCoefficient (smoothPeriodicKernel2Lattice (periodicB2A1 μ))
abbrev reflectedB1A2 (μ : ℝ) : Lattice → ℂ :=
  reflectCoefficient (smoothPeriodicKernel2Lattice (periodicB1A2 μ))
abbrev reflectedB2A2 (μ : ℝ) : Lattice → ℂ :=
  reflectCoefficient (smoothPeriodicKernel2Lattice (periodicB2A2Coefficient μ))

def reflectedEastDifference (K : Lattice → ℂ) : Lattice → ℂ := fun z =>
  translatedCoefficient (step 0) K z - K z

def reflectedNorthDifference (K : Lattice → ℂ) : Lattice → ℂ := fun z =>
  translatedCoefficient (step 1) K z - K z

lemma summable_reflectedEastDifference {K : Lattice → ℂ} (hK : Summable K) :
    Summable (reflectedEastDifference K) :=
  (summable_translatedCoefficient hK (step 0)).sub hK

lemma summable_reflectedNorthDifference {K : Lattice → ℂ} (hK : Summable K) :
    Summable (reflectedNorthDifference K) :=
  (summable_translatedCoefficient hK (step 1)).sub hK

/-- The literal `b1*A1` coefficient is the unreflected east difference. -/
lemma smoothB1A1_eq_eastDifference {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    smoothPeriodicKernel2Lattice (periodicB1A1Coefficient μ) z =
      translatedCoefficient (step 0)
          (smoothPeriodicKernel2Lattice (periodicA1OverDen μ)) z -
        smoothPeriodicKernel2Lattice (periodicA1OverDen μ) z := by
  have hsym (x y : ℝ) : periodicB1A1Coefficient μ x y =
      (Transverse.unitExp (2 * Real.pi * x) - 1) * periodicA1OverDen μ x y := by
    unfold periodicB1A1Coefficient firstMassiveSymbol massiveNumerator
      gradientComponent periodicA1OverDen
    ring
  rw [show periodicB1A1Coefficient μ = fun x y =>
      (Transverse.unitExp (2 * Real.pi * x) - 1) * periodicA1OverDen μ x y from
    funext fun x => funext fun y => hsym x y]
  exact coefficient_smoothLattice_xminus_mul (contDiff_periodicA1OverDen hμ).continuous z

lemma smoothB2A1_eq_northDifference {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    smoothPeriodicKernel2Lattice (periodicB2A1 μ) z =
      translatedCoefficient (step 1)
          (smoothPeriodicKernel2Lattice (periodicA1OverDen μ)) z -
        smoothPeriodicKernel2Lattice (periodicA1OverDen μ) z := by
  have hsym (x y : ℝ) : periodicB2A1 μ x y =
      (Transverse.unitExp (2 * Real.pi * y) - 1) * periodicA1OverDen μ x y := by
    unfold periodicB2A1 firstFamilyB2A1 periodicA1OverDen
    ring
  rw [show periodicB2A1 μ = fun x y =>
      (Transverse.unitExp (2 * Real.pi * y) - 1) * periodicA1OverDen μ x y from
    funext fun x => funext fun y => hsym x y]
  exact coefficient_smoothLattice_yminus_mul (contDiff_periodicA1OverDen hμ).continuous z

lemma smoothB1A2_eq_eastDifference {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    smoothPeriodicKernel2Lattice (periodicB1A2 μ) z =
      translatedCoefficient (step 0)
          (smoothPeriodicKernel2Lattice (periodicA2OverDen μ)) z -
        smoothPeriodicKernel2Lattice (periodicA2OverDen μ) z := by
  have hsym (x y : ℝ) : periodicB1A2 μ x y =
      (Transverse.unitExp (2 * Real.pi * x) - 1) * periodicA2OverDen μ x y := by
    unfold periodicB1A2 firstFamilyB1A2 periodicA2OverDen
    ring
  rw [show periodicB1A2 μ = fun x y =>
      (Transverse.unitExp (2 * Real.pi * x) - 1) * periodicA2OverDen μ x y from
    funext fun x => funext fun y => hsym x y]
  exact coefficient_smoothLattice_xminus_mul (contDiff_periodicA2OverDen hμ).continuous z

lemma smoothB2A2_eq_northDifference {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    smoothPeriodicKernel2Lattice (periodicB2A2Coefficient μ) z =
      translatedCoefficient (step 1)
          (smoothPeriodicKernel2Lattice (periodicA2OverDen μ)) z -
        smoothPeriodicKernel2Lattice (periodicA2OverDen μ) z := by
  have hsym (x y : ℝ) : periodicB2A2Coefficient μ x y =
      (Transverse.unitExp (2 * Real.pi * y) - 1) * periodicA2OverDen μ x y := by
    unfold periodicB2A2Coefficient firstFamilyB2A2 periodicA2OverDen
    ring
  rw [show periodicB2A2Coefficient μ = fun x y =>
      (Transverse.unitExp (2 * Real.pi * y) - 1) * periodicA2OverDen μ x y from
    funext fun x => funext fun y => hsym x y]
  exact coefficient_smoothLattice_yminus_mul (contDiff_periodicA2OverDen hμ).continuous z

/-- The reflection/sign identity is purely algebraic: translating the reflected
first difference introduces one extra forward translate and a minus sign. -/
lemma reflectedEastDifference_eq_neg {A B : Lattice → ℂ}
    (hB : ∀ w, B w = translatedCoefficient (step 0) A w - A w) (z : Lattice) :
    reflectedEastDifference (reflectCoefficient A) z =
      -translatedCoefficient (step 0) (reflectCoefficient B) z := by
  unfold reflectedEastDifference translatedCoefficient reflectCoefficient
  rw [hB]
  unfold translatedCoefficient
  have hz : -(z - step 0) - step 0 = -z := by abel
  rw [hz]
  ring

lemma reflectedNorthDifference_eq_neg {A B : Lattice → ℂ}
    (hB : ∀ w, B w = translatedCoefficient (step 1) A w - A w) (z : Lattice) :
    reflectedNorthDifference (reflectCoefficient A) z =
      -translatedCoefficient (step 1) (reflectCoefficient B) z := by
  unfold reflectedNorthDifference translatedCoefficient reflectCoefficient
  rw [hB]
  unfold translatedCoefficient
  have hz : -(z - step 1) - step 1 = -z := by abel
  rw [hz]
  ring

lemma reflectedEastDifference_correctorOne {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    reflectedEastDifference (correctorOneKernel μ) z =
      -translatedCoefficient (step 0) (reflectedB1A1 μ) z :=
  reflectedEastDifference_eq_neg (smoothB1A1_eq_eastDifference hμ) z

lemma reflectedNorthDifference_correctorOne {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    reflectedNorthDifference (correctorOneKernel μ) z =
      -translatedCoefficient (step 1) (reflectedB2A1 μ) z :=
  reflectedNorthDifference_eq_neg (smoothB2A1_eq_northDifference hμ) z

lemma reflectedEastDifference_correctorTwo {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    reflectedEastDifference (correctorTwoKernel μ) z =
      -translatedCoefficient (step 0) (reflectedB1A2 μ) z :=
  reflectedEastDifference_eq_neg (smoothB1A2_eq_eastDifference hμ) z

lemma reflectedNorthDifference_correctorTwo {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    reflectedNorthDifference (correctorTwoKernel μ) z =
      -translatedCoefficient (step 1) (reflectedB2A2 μ) z :=
  reflectedNorthDifference_eq_neg (smoothB2A2_eq_northDifference hμ) z

/-- Four by one coefficient of `D u_1`: east/west entries use `b1*A1`, and the
other two use `b2*A1`. -/
def streamGradientKernelOne (μ : ℝ) : Fin 4 → Lattice → ℂ :=
  ![fun z => -(SquareIce.Stream.faceScale : ℂ) *
        translatedCoefficient (step 0) (reflectedB1A1 μ) z,
    fun z => -(SquareIce.Stream.faceScale : ℂ) *
        translatedCoefficient (step 0 + step 1) (reflectedB2A1 μ) z,
    fun z => (SquareIce.Stream.faceScale : ℂ) *
        translatedCoefficient (step 0 + step 1) (reflectedB1A1 μ) z,
    fun z => (SquareIce.Stream.faceScale : ℂ) *
        translatedCoefficient (step 1) (reflectedB2A1 μ) z]

/-- Four by one coefficient of `D u_2`, using `b1*A2` and `b2*A2`. -/
def streamGradientKernelTwo (μ : ℝ) : Fin 4 → Lattice → ℂ :=
  ![fun z => -(SquareIce.Stream.faceScale : ℂ) *
        translatedCoefficient (step 0) (reflectedB1A2 μ) z,
    fun z => -(SquareIce.Stream.faceScale : ℂ) *
        translatedCoefficient (step 0 + step 1) (reflectedB2A2 μ) z,
    fun z => (SquareIce.Stream.faceScale : ℂ) *
        translatedCoefficient (step 0 + step 1) (reflectedB1A2 μ) z,
    fun z => (SquareIce.Stream.faceScale : ℂ) *
        translatedCoefficient (step 1) (reflectedB2A2 μ) z]

lemma summable_reflectedB1A1 {μ : ℝ} (hμ : 0 < μ) : Summable (reflectedB1A1 μ) := by
  apply summable_reflectCoefficient
  exact summable_smoothPeriodicKernel2Lattice (contDiff_periodicB1A1Coefficient hμ)
    (periodic_x_periodicB1A1Coefficient μ) (periodic_y_periodicB1A1Coefficient μ)

lemma summable_reflectedB2A1 {μ : ℝ} (hμ : 0 < μ) : Summable (reflectedB2A1 μ) := by
  apply summable_reflectCoefficient
  exact summable_smoothPeriodicKernel2Lattice (contDiff_periodicB2A1 hμ)
    (periodic_x_periodicB2A1 μ) (periodic_y_periodicB2A1 μ)

lemma summable_reflectedB1A2 {μ : ℝ} (hμ : 0 < μ) : Summable (reflectedB1A2 μ) := by
  apply summable_reflectCoefficient
  exact summable_smoothPeriodicKernel2Lattice (contDiff_periodicB1A2 hμ)
    (periodic_x_periodicB1A2 μ) (periodic_y_periodicB1A2 μ)

lemma summable_reflectedB2A2 {μ : ℝ} (hμ : 0 < μ) : Summable (reflectedB2A2 μ) := by
  apply summable_reflectCoefficient
  exact summable_smoothPeriodicKernel2Lattice (contDiff_periodicB2A2Coefficient hμ)
    (periodic_x_periodicB2A2Coefficient μ) (periodic_y_periodicB2A2Coefficient μ)

lemma summable_streamGradientKernelOne {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) :
    Summable (streamGradientKernelOne μ k) := by
  fin_cases k
  · exact (summable_translatedCoefficient (summable_reflectedB1A1 hμ) _).mul_left _
  · exact (summable_translatedCoefficient (summable_reflectedB2A1 hμ) _).mul_left _
  · exact (summable_translatedCoefficient (summable_reflectedB1A1 hμ) _).mul_left _
  · exact (summable_translatedCoefficient (summable_reflectedB2A1 hμ) _).mul_left _

lemma summable_streamGradientKernelTwo {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) :
    Summable (streamGradientKernelTwo μ k) := by
  fin_cases k
  · exact (summable_translatedCoefficient (summable_reflectedB1A2 hμ) _).mul_left _
  · exact (summable_translatedCoefficient (summable_reflectedB2A2 hμ) _).mul_left _
  · exact (summable_translatedCoefficient (summable_reflectedB1A2 hμ) _).mul_left _
  · exact (summable_translatedCoefficient (summable_reflectedB2A2 hμ) _).mul_left _

/-- The raw face coefficient of an arbitrary summable corrector kernel. -/
def correctorFaceKernel (K : Lattice → ℂ) : Fin 4 → Lattice → ℂ :=
  ![fun z => (SquareIce.Stream.faceScale : ℂ) * reflectedEastDifference K z,
    fun z => (SquareIce.Stream.faceScale : ℂ) *
      translatedCoefficient (step 0) (reflectedNorthDifference K) z,
    fun z => -(SquareIce.Stream.faceScale : ℂ) *
      translatedCoefficient (step 1) (reflectedEastDifference K) z,
    fun z => -(SquareIce.Stream.faceScale : ℂ) * reflectedNorthDifference K z]

lemma summable_correctorFaceKernel {K : Lattice → ℂ} (hK : Summable K) (k : Fin 4) :
    Summable (correctorFaceKernel K k) := by
  fin_cases k
  · exact (summable_reflectedEastDifference hK).mul_left _
  · exact (summable_translatedCoefficient (summable_reflectedNorthDifference hK) _).mul_left _
  · exact (summable_translatedCoefficient (summable_reflectedEastDifference hK) _).mul_left _
  · exact (summable_reflectedNorthDifference hK).mul_left _

lemma eastDifference_comp_convolution (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K : Lattice → ℂ} (hK : Summable K) :
    ((translateLp D p (step 0)).toContinuousLinearMap - ContinuousLinearMap.id ℂ _).comp
        (convolutionOperator D p K) =
      convolutionOperator D p (reflectedEastDifference K) := by
  rw [ContinuousLinearMap.sub_comp, translate_comp_convolutionOperator D p (step 0) hK,
    ContinuousLinearMap.id_comp]
  exact (convolutionOperator_sub D p
    (summable_translatedCoefficient hK (step 0)) hK).symm

lemma northDifference_comp_convolution (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K : Lattice → ℂ} (hK : Summable K) :
    ((translateLp D p (step 1)).toContinuousLinearMap - ContinuousLinearMap.id ℂ _).comp
        (convolutionOperator D p K) =
      convolutionOperator D p (reflectedNorthDifference K) := by
  rw [ContinuousLinearMap.sub_comp, translate_comp_convolutionOperator D p (step 1) hK,
    ContinuousLinearMap.id_comp]
  exact (convolutionOperator_sub D p
    (summable_translatedCoefficient hK (step 1)) hK).symm

/-- The four literal face operators act on convolution by convolution with
`correctorFaceKernel`. -/
theorem phaseComponentLp_comp_convolution (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {K : Lattice → ℂ} (hK : Summable K) (k : Fin 4) :
    (phaseComponentLp D p k).comp (convolutionOperator D p K) =
      convolutionOperator D p (correctorFaceKernel K k) := by
  fin_cases k
  · change ((SquareIce.Stream.faceScale : ℂ) •
      ((translateLp D p (step 0)).toContinuousLinearMap - ContinuousLinearMap.id ℂ _)).comp
        (convolutionOperator D p K) = convolutionOperator D p
          (fun z => (SquareIce.Stream.faceScale : ℂ) * reflectedEastDifference K z)
    rw [ContinuousLinearMap.smul_comp, eastDifference_comp_convolution D p hK,
      convolutionOperator_const_mul D p (SquareIce.Stream.faceScale : ℂ)
        (summable_reflectedEastDifference hK)]
  · change ((SquareIce.Stream.faceScale : ℂ) •
      (translateLp D p (step 0)).toContinuousLinearMap.comp
        ((translateLp D p (step 1)).toContinuousLinearMap - ContinuousLinearMap.id ℂ _)).comp
          (convolutionOperator D p K) = convolutionOperator D p (fun z =>
            (SquareIce.Stream.faceScale : ℂ) *
              translatedCoefficient (step 0) (reflectedNorthDifference K) z)
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc,
      northDifference_comp_convolution D p hK,
      translate_comp_convolutionOperator D p (step 0)
        (summable_reflectedNorthDifference hK),
      convolutionOperator_const_mul D p (SquareIce.Stream.faceScale : ℂ)
        (summable_translatedCoefficient (summable_reflectedNorthDifference hK) (step 0))]
  · change (-(SquareIce.Stream.faceScale : ℂ) •
      (translateLp D p (step 1)).toContinuousLinearMap.comp
        ((translateLp D p (step 0)).toContinuousLinearMap - ContinuousLinearMap.id ℂ _)).comp
          (convolutionOperator D p K) = convolutionOperator D p (fun z =>
            -(SquareIce.Stream.faceScale : ℂ) *
              translatedCoefficient (step 1) (reflectedEastDifference K) z)
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc,
      eastDifference_comp_convolution D p hK,
      translate_comp_convolutionOperator D p (step 1)
        (summable_reflectedEastDifference hK),
      convolutionOperator_const_mul D p (-(SquareIce.Stream.faceScale : ℂ))
        (summable_translatedCoefficient (summable_reflectedEastDifference hK) (step 1))]
  · change (-(SquareIce.Stream.faceScale : ℂ) •
      ((translateLp D p (step 1)).toContinuousLinearMap - ContinuousLinearMap.id ℂ _)).comp
        (convolutionOperator D p K) = convolutionOperator D p (fun z =>
          -(SquareIce.Stream.faceScale : ℂ) * reflectedNorthDifference K z)
    rw [ContinuousLinearMap.smul_comp, northDifference_comp_convolution D p hK,
      convolutionOperator_const_mul D p (-(SquareIce.Stream.faceScale : ℂ))
        (summable_reflectedNorthDifference hK)]

lemma translatedCoefficient_add (a b : Lattice) (K : Lattice → ℂ) :
    translatedCoefficient a (translatedCoefficient b K) = translatedCoefficient (a + b) K := by
  funext z
  unfold translatedCoefficient
  congr 1
  abel

lemma translatedCoefficient_neg (a : Lattice) (K : Lattice → ℂ) :
    translatedCoefficient a (fun z => -K z) = fun z => -translatedCoefficient a K z := rfl

/-- The explicit reflected first-family coefficient is exactly the raw face
coefficient of the first genuine corrector. -/
theorem streamGradientKernelOne_eq_correctorFaceKernel {μ : ℝ} (hμ : 0 < μ) :
    streamGradientKernelOne μ = correctorFaceKernel (correctorOneKernel μ) := by
  funext k
  fin_cases k <;>
    simp [streamGradientKernelOne, correctorFaceKernel]
  · funext z
    rw [reflectedEastDifference_correctorOne hμ]
    simp [step]
  · funext z
    rw [show reflectedNorthDifference (correctorOneKernel μ) = fun z =>
      -translatedCoefficient (step 1) (reflectedB2A1 μ) z from
        funext (reflectedNorthDifference_correctorOne hμ)]
    rw [translatedCoefficient_neg, translatedCoefficient_add]
    simp [step]
  · funext z
    rw [show reflectedEastDifference (correctorOneKernel μ) = fun z =>
      -translatedCoefficient (step 0) (reflectedB1A1 μ) z from
        funext (reflectedEastDifference_correctorOne hμ)]
    rw [translatedCoefficient_neg, translatedCoefficient_add,
      show (0, 1) + step 0 = (1, 1) by simp [step]]
    ring
  · funext z
    rw [reflectedNorthDifference_correctorOne hμ]
    simp [step]

/-- The same exact face identity for the second corrector. -/
theorem streamGradientKernelTwo_eq_correctorFaceKernel {μ : ℝ} (hμ : 0 < μ) :
    streamGradientKernelTwo μ = correctorFaceKernel (correctorTwoKernel μ) := by
  funext k
  fin_cases k <;>
    simp [streamGradientKernelTwo, correctorFaceKernel]
  · funext z
    rw [reflectedEastDifference_correctorTwo hμ]
    simp [step]
  · funext z
    rw [show reflectedNorthDifference (correctorTwoKernel μ) = fun z =>
      -translatedCoefficient (step 1) (reflectedB2A2 μ) z from
        funext (reflectedNorthDifference_correctorTwo hμ)]
    rw [translatedCoefficient_neg, translatedCoefficient_add]
    simp [step]
  · funext z
    rw [show reflectedEastDifference (correctorTwoKernel μ) = fun z =>
      -translatedCoefficient (step 0) (reflectedB1A2 μ) z from
        funext (reflectedEastDifference_correctorTwo hμ)]
    rw [translatedCoefficient_neg, translatedCoefficient_add,
      show (0, 1) + step 0 = (1, 1) by simp [step]]
    ring
  · funext z
    rw [reflectedNorthDifference_correctorTwo hμ]
    simp [step]

/-- Actual matrix-valued coefficient representation of `D u_1`, as an equality
of continuous linear maps on every phase-augmented `Lp`. -/
theorem phaseComponentLp_comp_streamCorrectorOne (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) :
    (phaseComponentLp D p k).comp (streamCorrectorOne D p μ) =
      convolutionOperator D p (streamGradientKernelOne μ k) := by
  rw [streamCorrectorOne_eq_reflectA1_convolution D p hμ,
    phaseComponentLp_comp_convolution D p (summable_reflectA1 hμ) k,
    ← streamGradientKernelOne_eq_correctorFaceKernel hμ]

/-- Actual matrix-valued coefficient representation of `D u_2`. -/
theorem phaseComponentLp_comp_streamCorrectorTwo (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) :
    (phaseComponentLp D p k).comp (streamCorrectorTwo D p μ) =
      convolutionOperator D p (streamGradientKernelTwo μ k) := by
  rw [streamCorrectorTwo_eq_reflectA2_convolution D p hμ,
    phaseComponentLp_comp_convolution D p (summable_reflectA2 hμ) k,
    ← streamGradientKernelTwo_eq_correctorFaceKernel hμ]

/-- Absolutely convergent scalar convolution series for one component of
`D u_1`. -/
theorem phaseComponentLp_streamCorrectorOne_apply (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) (ψ : Lp ℂ p (law D)) :
    phaseComponentLp D p k (streamCorrectorOne D p μ ψ) =
      ∑' z, streamGradientKernelOne μ k z • translateLp D p z ψ := by
  rw [← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorOne D p hμ,
    convolutionOperator_apply D p (summable_streamGradientKernelOne hμ k)]

/-- Absolutely convergent scalar convolution series for one component of
`D u_2`. -/
theorem phaseComponentLp_streamCorrectorTwo_apply (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) (ψ : Lp ℂ p (law D)) :
    phaseComponentLp D p k (streamCorrectorTwo D p μ ψ) =
      ∑' z, streamGradientKernelTwo μ k z • translateLp D p z ψ := by
  rw [← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorTwo D p hμ,
    convolutionOperator_apply D p (summable_streamGradientKernelTwo hμ k)]

lemma tsum_norm_reflectedB1A1_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' z, ‖reflectedB1A1 μ z‖) ≤ 64 / μ := by
  rw [tsum_norm_reflectCoefficient, tsum_norm_smoothPeriodicKernel2Lattice]
  exact tsum_norm_periodicKernel2_periodicB1A1Coefficient_le hμ

lemma tsum_norm_reflectedB2A1_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' z, ‖reflectedB2A1 μ z‖) ≤ 64 / μ := by
  rw [tsum_norm_reflectCoefficient, tsum_norm_smoothPeriodicKernel2Lattice]
  exact tsum_norm_periodicKernel2_periodicB2A1_le hμ

lemma tsum_norm_reflectedB1A2_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' z, ‖reflectedB1A2 μ z‖) ≤ 64 / μ := by
  rw [tsum_norm_reflectCoefficient, tsum_norm_smoothPeriodicKernel2Lattice]
  exact tsum_norm_periodicKernel2_periodicB1A2_le_sixtyFour_div hμ

lemma tsum_norm_reflectedB2A2_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' z, ‖reflectedB2A2 μ z‖) ≤ 64 / μ := by
  rw [tsum_norm_reflectCoefficient, tsum_norm_smoothPeriodicKernel2Lattice]
  exact tsum_norm_periodicKernel2_periodicB2A2Coefficient_le hμ

lemma faceScale_nonneg : 0 ≤ SquareIce.Stream.faceScale := by
  unfold SquareIce.Stream.faceScale
  positivity

@[simp] lemma abs_faceScale : |SquareIce.Stream.faceScale| = SquareIce.Stream.faceScale :=
  abs_of_nonneg faceScale_nonneg

@[simp] lemma complex_norm_faceScale : ‖(SquareIce.Stream.faceScale : ℂ)‖ =
    SquareIce.Stream.faceScale := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_faceScale]

lemma tsum_norm_mul_translated_le (c : ℂ) (a : Lattice) (K : Lattice → ℂ) {C : ℝ}
    (hK : (∑' z, ‖K z‖) ≤ C) :
    (∑' z, ‖c * translatedCoefficient a K z‖) ≤ ‖c‖ * C := by
  calc
    (∑' z, ‖c * translatedCoefficient a K z‖) =
        ‖c‖ * ∑' z, ‖translatedCoefficient a K z‖ := by
      simp_rw [norm_mul]
      rw [tsum_mul_left]
    _ = ‖c‖ * ∑' z, ‖K z‖ := by rw [tsum_norm_translatedCoefficient]
    _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left hK (norm_nonneg _)

lemma tsum_norm_streamGradientKernelOne_le {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) :
    (∑' z, ‖streamGradientKernelOne μ k z‖) ≤
      SquareIce.Stream.faceScale * (64 / μ) := by
  fin_cases k
  · simpa [streamGradientKernelOne, Matrix.cons_val_zero, norm_neg,
      complex_norm_faceScale] using tsum_norm_mul_translated_le
        (-(SquareIce.Stream.faceScale : ℂ)) (step 0) (reflectedB1A1 μ)
        (tsum_norm_reflectedB1A1_le hμ)
  · simpa [streamGradientKernelOne, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, norm_neg, complex_norm_faceScale] using
        tsum_norm_mul_translated_le (-(SquareIce.Stream.faceScale : ℂ))
          (step 0 + step 1) (reflectedB2A1 μ) (tsum_norm_reflectedB2A1_le hμ)
  · simpa [streamGradientKernelOne, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, complex_norm_faceScale] using tsum_norm_mul_translated_le
        (SquareIce.Stream.faceScale : ℂ) (step 0 + step 1) (reflectedB1A1 μ)
        (tsum_norm_reflectedB1A1_le hμ)
  · simpa [streamGradientKernelOne, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, complex_norm_faceScale] using tsum_norm_mul_translated_le
        (SquareIce.Stream.faceScale : ℂ) (step 1) (reflectedB2A1 μ)
        (tsum_norm_reflectedB2A1_le hμ)

lemma tsum_norm_streamGradientKernelTwo_le {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) :
    (∑' z, ‖streamGradientKernelTwo μ k z‖) ≤
      SquareIce.Stream.faceScale * (64 / μ) := by
  fin_cases k
  · simpa [streamGradientKernelTwo, Matrix.cons_val_zero, norm_neg,
      complex_norm_faceScale] using tsum_norm_mul_translated_le
        (-(SquareIce.Stream.faceScale : ℂ)) (step 0) (reflectedB1A2 μ)
        (tsum_norm_reflectedB1A2_le hμ)
  · simpa [streamGradientKernelTwo, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, norm_neg, complex_norm_faceScale] using
        tsum_norm_mul_translated_le (-(SquareIce.Stream.faceScale : ℂ))
          (step 0 + step 1) (reflectedB2A2 μ) (tsum_norm_reflectedB2A2_le hμ)
  · simpa [streamGradientKernelTwo, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, complex_norm_faceScale] using tsum_norm_mul_translated_le
        (SquareIce.Stream.faceScale : ℂ) (step 0 + step 1) (reflectedB1A2 μ)
        (tsum_norm_reflectedB1A2_le hμ)
  · simpa [streamGradientKernelTwo, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, complex_norm_faceScale] using tsum_norm_mul_translated_le
        (SquareIce.Stream.faceScale : ℂ) (step 1) (reflectedB2A2 μ)
        (tsum_norm_reflectedB2A2_le hμ)

/-- Mass-dependent all-`Lp` estimate for every entry of `D u_1`. -/
theorem norm_phaseComponentLp_streamCorrectorOne_le (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) (ψ : Lp ℂ p (law D)) :
    ‖phaseComponentLp D p k (streamCorrectorOne D p μ ψ)‖ ≤
      (SquareIce.Stream.faceScale * (64 / μ)) * ‖ψ‖ := by
  rw [← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorOne D p hμ]
  calc
    ‖convolutionOperator D p (streamGradientKernelOne μ k) ψ‖ ≤
        (∑' z, ‖streamGradientKernelOne μ k z‖) * ‖ψ‖ :=
      norm_convolutionOperator_apply_le D p (summable_streamGradientKernelOne hμ k) ψ
    _ ≤ (SquareIce.Stream.faceScale * (64 / μ)) * ‖ψ‖ :=
      mul_le_mul_of_nonneg_right (tsum_norm_streamGradientKernelOne_le hμ k) (norm_nonneg _)

/-- Mass-dependent all-`Lp` estimate for every entry of `D u_2`. -/
theorem norm_phaseComponentLp_streamCorrectorTwo_le (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) (ψ : Lp ℂ p (law D)) :
    ‖phaseComponentLp D p k (streamCorrectorTwo D p μ ψ)‖ ≤
      (SquareIce.Stream.faceScale * (64 / μ)) * ‖ψ‖ := by
  rw [← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorTwo D p hμ]
  calc
    ‖convolutionOperator D p (streamGradientKernelTwo μ k) ψ‖ ≤
        (∑' z, ‖streamGradientKernelTwo μ k z‖) * ‖ψ‖ :=
      norm_convolutionOperator_apply_le D p (summable_streamGradientKernelTwo hμ k) ψ
    _ ≤ (SquareIce.Stream.faceScale * (64 / μ)) * ‖ψ‖ :=
      mul_le_mul_of_nonneg_right (tsum_norm_streamGradientKernelTwo_le hμ k) (norm_nonneg _)

/-- The actual four-face map on every `Lp`, in the product `PiLp p` fibre. -/
noncomputable def phaseFaceMapLp (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (law D) →L[ℂ] PiLp p (fun _ : Fin 4 => Lp ℂ p (law D)) :=
  (PiLp.continuousLinearEquiv p ℂ (fun _ : Fin 4 => Lp ℂ p (law D))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (phaseComponentLp D p))

@[simp] lemma phaseFaceMapLp_apply (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : Lp ℂ p (law D)) (k : Fin 4) :
    phaseFaceMapLp D p v k = phaseComponentLp D p k v := rfl

@[simp] lemma phaseFaceMapLp_two (D : StationaryModel) :
    phaseFaceMapLp D 2 = phaseFaceMap D := rfl

/-- An endpoint-valid triangle bound in a finite product `PiLp`. -/
lemma piLp_norm_le_sum_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)]
    [∀ i, NormedSpace ℂ (β i)] (x : PiLp p β) :
    ‖x‖ ≤ ∑ i, ‖x i‖ := by
  have hx : x = ∑ i, PiLp.single p i (x i) := by
    ext j
    simp
  calc
    ‖x‖ = ‖∑ i, PiLp.single p i (x i)‖ := congrArg norm hx
    _ ≤ ∑ i, ‖PiLp.single p i (x i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ := by simp

/-- The whole literal `D u_1` vector has the explicit `256/(sqrt 2 * mu)`
bound, written with `faceScale` to preserve the source normalization. -/
theorem norm_phaseFaceMapLp_streamCorrectorOne_le (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    ‖phaseFaceMapLp D p (streamCorrectorOne D p μ ψ)‖ ≤
      (4 * SquareIce.Stream.faceScale) * (64 / μ) * ‖ψ‖ := by
  calc
    ‖phaseFaceMapLp D p (streamCorrectorOne D p μ ψ)‖ ≤
        ∑ k, ‖phaseFaceMapLp D p (streamCorrectorOne D p μ ψ) k‖ :=
      piLp_norm_le_sum_norm _
    _ = ∑ k, ‖phaseComponentLp D p k (streamCorrectorOne D p μ ψ)‖ := rfl
    _ ≤ ∑ _k : Fin 4, (SquareIce.Stream.faceScale * (64 / μ)) * ‖ψ‖ := by
      apply Finset.sum_le_sum
      intro k hk
      exact norm_phaseComponentLp_streamCorrectorOne_le D p hμ k ψ
    _ = (4 * SquareIce.Stream.faceScale) * (64 / μ) * ‖ψ‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring

/-- The corresponding whole-vector estimate for `D u_2`. -/
theorem norm_phaseFaceMapLp_streamCorrectorTwo_le (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    ‖phaseFaceMapLp D p (streamCorrectorTwo D p μ ψ)‖ ≤
      (4 * SquareIce.Stream.faceScale) * (64 / μ) * ‖ψ‖ := by
  calc
    ‖phaseFaceMapLp D p (streamCorrectorTwo D p μ ψ)‖ ≤
        ∑ k, ‖phaseFaceMapLp D p (streamCorrectorTwo D p μ ψ) k‖ :=
      piLp_norm_le_sum_norm _
    _ = ∑ k, ‖phaseComponentLp D p k (streamCorrectorTwo D p μ ψ)‖ := rfl
    _ ≤ ∑ _k : Fin 4, (SquareIce.Stream.faceScale * (64 / μ)) * ‖ψ‖ := by
      apply Finset.sum_le_sum
      intro k hk
      exact norm_phaseComponentLp_streamCorrectorTwo_le D p hμ k ψ
    _ = (4 * SquareIce.Stream.faceScale) * (64 / μ) * ‖ψ‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring

/-- Four by one complex matrix form of the first gradient kernel. -/
def streamGradientMatrixOne (μ : ℝ) : Lattice → Matrix (Fin 4) (Fin 1) ℂ :=
  fun z k _ => streamGradientKernelOne μ k z

/-- Four by one complex matrix form of the second gradient kernel. -/
def streamGradientMatrixTwo (μ : ℝ) : Lattice → Matrix (Fin 4) (Fin 1) ℂ :=
  fun z k _ => streamGradientKernelTwo μ k z

lemma summable_streamGradientMatrixOne {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) (j : Fin 1) :
    Summable (fun z => streamGradientMatrixOne μ z k j) :=
  summable_streamGradientKernelOne hμ k

lemma summable_streamGradientMatrixTwo {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) (j : Fin 1) :
    Summable (fun z => streamGradientMatrixTwo μ z k j) :=
  summable_streamGradientKernelTwo hμ k

/-- The actual matrix coefficient sequence has finite entrywise `ell^1` weight. -/
theorem tsum_matrixEntryWeight_streamGradientMatrixOne_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' z, matrixEntryWeight (streamGradientMatrixOne μ z)) ≤
      4 * (SquareIce.Stream.faceScale * (64 / μ)) := by
  rw [tsum_matrixEntryWeight (summable_streamGradientMatrixOne hμ)]
  calc
    (∑ k, ∑ _j : Fin 1, ∑' z, ‖streamGradientMatrixOne μ z k _j‖) ≤
        ∑ _k : Fin 4, ∑ _j : Fin 1, SquareIce.Stream.faceScale * (64 / μ) := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro j hj
      exact tsum_norm_streamGradientKernelOne_le hμ k
    _ = 4 * (SquareIce.Stream.faceScale * (64 / μ)) := by simp

theorem tsum_matrixEntryWeight_streamGradientMatrixTwo_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' z, matrixEntryWeight (streamGradientMatrixTwo μ z)) ≤
      4 * (SquareIce.Stream.faceScale * (64 / μ)) := by
  rw [tsum_matrixEntryWeight (summable_streamGradientMatrixTwo hμ)]
  calc
    (∑ k, ∑ _j : Fin 1, ∑' z, ‖streamGradientMatrixTwo μ z k _j‖) ≤
        ∑ _k : Fin 4, ∑ _j : Fin 1, SquareIce.Stream.faceScale * (64 / μ) := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro j hj
      exact tsum_norm_streamGradientKernelTwo_le hμ k
    _ = 4 * (SquareIce.Stream.faceScale * (64 / μ)) := by simp

/-- At the original walk's resolvent parameter `lambda`, the corresponding
face mass is exactly `2*lambda`; no mass is silently identified with `lambda`.
This is just the honest specialization of the preceding bound. -/
theorem norm_phaseFaceMapLp_streamCorrectorOne_two_lambda_le
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {lambda : ℝ}
    (hlambda : 0 < lambda) (ψ : Lp ℂ p (law D)) :
    ‖phaseFaceMapLp D p (streamCorrectorOne D p (2 * lambda) ψ)‖ ≤
      (4 * SquareIce.Stream.faceScale) * (32 / lambda) * ‖ψ‖ := by
  have hmass : 64 / (2 * lambda) = 32 / lambda := by
    field_simp [ne_of_gt hlambda]
    ring
  have h := norm_phaseFaceMapLp_streamCorrectorOne_le D p (μ := 2 * lambda) (by positivity) ψ
  rw [hmass] at h
  exact h

/-- The second-corrector form of the exact mass-two specialization. -/
theorem norm_phaseFaceMapLp_streamCorrectorTwo_two_lambda_le
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {lambda : ℝ}
    (hlambda : 0 < lambda) (ψ : Lp ℂ p (law D)) :
    ‖phaseFaceMapLp D p (streamCorrectorTwo D p (2 * lambda) ψ)‖ ≤
      (4 * SquareIce.Stream.faceScale) * (32 / lambda) * ‖ψ‖ := by
  have hmass : 64 / (2 * lambda) = 32 / lambda := by
    field_simp [ne_of_gt hlambda]
    ring
  have h := norm_phaseFaceMapLp_streamCorrectorTwo_le D p (μ := 2 * lambda) (by positivity) ψ
  rw [hmass] at h
  exact h

/-- The four first-family coefficient sequences, now literally real-valued as
required by `lem:mult`. -/
noncomputable def realB1A1 (μ : ℝ) : Lattice → ℝ := fun z =>
  massiveSecondDifferenceKernel μ CardinalDirection.east CardinalDirection.north (z - (2, 1)) +
    massiveSecondDifferenceKernel μ CardinalDirection.east CardinalDirection.north (z - (1, 1))

noncomputable def realB2A1 (μ : ℝ) : Lattice → ℝ := fun z =>
  massiveSecondDifferenceKernel μ CardinalDirection.north CardinalDirection.north (z - (1, 2)) +
    massiveSecondDifferenceKernel μ CardinalDirection.north CardinalDirection.north (z - (0, 2))

noncomputable def realB1A2 (μ : ℝ) : Lattice → ℝ := fun z =>
  -(massiveSecondDifferenceKernel μ CardinalDirection.east CardinalDirection.east (z - (2, 1)) +
    massiveSecondDifferenceKernel μ CardinalDirection.east CardinalDirection.east (z - (2, 0)))

noncomputable def realB2A2 (μ : ℝ) : Lattice → ℝ := fun z =>
  -(massiveSecondDifferenceKernel μ CardinalDirection.east CardinalDirection.north (z - (1, 2)) +
    massiveSecondDifferenceKernel μ CardinalDirection.east CardinalDirection.north (z - (1, 1)))

lemma ofReal_realB1A1 {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    (realB1A1 μ z : ℂ) = smoothPeriodicKernel2Lattice (periodicB1A1Coefficient μ) z := by
  rw [smoothPeriodicKernel2Lattice_periodicB1A1Coefficient_eq_secondDifferences hμ]
  simp only [realB1A1, Complex.ofReal_add, complexMassiveWalkKernelSecondDifference]
  rw [massiveSecondDifferenceKernel_eq_difference hμ, massiveSecondDifferenceKernel_eq_difference hμ]

lemma ofReal_realB2A1 {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    (realB2A1 μ z : ℂ) = smoothPeriodicKernel2Lattice (periodicB2A1 μ) z := by
  rw [smoothPeriodicKernel2Lattice_periodicB2A1_eq_secondDifferences hμ]
  simp only [realB2A1, Complex.ofReal_add, complexMassiveWalkKernelSecondDifference]
  rw [massiveSecondDifferenceKernel_eq_difference hμ, massiveSecondDifferenceKernel_eq_difference hμ]

lemma ofReal_realB1A2 {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    (realB1A2 μ z : ℂ) = smoothPeriodicKernel2Lattice (periodicB1A2 μ) z := by
  rw [smoothPeriodicKernel2Lattice_periodicB1A2_eq_secondDifferences hμ]
  simp only [realB1A2, Complex.ofReal_neg, Complex.ofReal_add,
    complexMassiveWalkKernelSecondDifference]
  rw [massiveSecondDifferenceKernel_eq_difference hμ, massiveSecondDifferenceKernel_eq_difference hμ]

lemma ofReal_realB2A2 {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    (realB2A2 μ z : ℂ) = smoothPeriodicKernel2Lattice (periodicB2A2Coefficient μ) z := by
  rw [smoothPeriodicKernel2Lattice_periodicB2A2Coefficient_eq_secondDifferences hμ]
  simp only [realB2A2, Complex.ofReal_neg, Complex.ofReal_add,
    complexMassiveWalkKernelSecondDifference]
  rw [massiveSecondDifferenceKernel_eq_difference hμ, massiveSecondDifferenceKernel_eq_difference hμ]

def reflectRealCoefficient (K : Lattice → ℝ) : Lattice → ℝ := fun z => K (-z)
def translatedRealCoefficient (a : Lattice) (K : Lattice → ℝ) : Lattice → ℝ :=
  fun z => K (z - a)

/-- Real four by one gradient coefficients. -/
noncomputable def streamGradientRealKernelOne (μ : ℝ) : Fin 4 → Lattice → ℝ :=
  ![fun z => -SquareIce.Stream.faceScale *
      translatedRealCoefficient (step 0) (reflectRealCoefficient (realB1A1 μ)) z,
    fun z => -SquareIce.Stream.faceScale *
      translatedRealCoefficient (step 0 + step 1) (reflectRealCoefficient (realB2A1 μ)) z,
    fun z => SquareIce.Stream.faceScale *
      translatedRealCoefficient (step 0 + step 1) (reflectRealCoefficient (realB1A1 μ)) z,
    fun z => SquareIce.Stream.faceScale *
      translatedRealCoefficient (step 1) (reflectRealCoefficient (realB2A1 μ)) z]

noncomputable def streamGradientRealKernelTwo (μ : ℝ) : Fin 4 → Lattice → ℝ :=
  ![fun z => -SquareIce.Stream.faceScale *
      translatedRealCoefficient (step 0) (reflectRealCoefficient (realB1A2 μ)) z,
    fun z => -SquareIce.Stream.faceScale *
      translatedRealCoefficient (step 0 + step 1) (reflectRealCoefficient (realB2A2 μ)) z,
    fun z => SquareIce.Stream.faceScale *
      translatedRealCoefficient (step 0 + step 1) (reflectRealCoefficient (realB1A2 μ)) z,
    fun z => SquareIce.Stream.faceScale *
      translatedRealCoefficient (step 1) (reflectRealCoefficient (realB2A2 μ)) z]

lemma ofReal_translated_reflect (a : Lattice) (K : Lattice → ℝ) (z : Lattice) :
    (translatedRealCoefficient a (reflectRealCoefficient K) z : ℂ) =
      translatedCoefficient a (reflectCoefficient (fun w => (K w : ℂ))) z := rfl

/-- Complexification of the real first matrix kernel, entry by entry. -/
theorem ofReal_streamGradientRealKernelOne {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) (z : Lattice) :
    (streamGradientRealKernelOne μ k z : ℂ) = streamGradientKernelOne μ k z := by
  fin_cases k <;> simp [streamGradientRealKernelOne, streamGradientKernelOne,
    ofReal_translated_reflect, reflectedB1A1, reflectedB2A1,
    ofReal_realB1A1 hμ, ofReal_realB2A1 hμ]

/-- Complexification of the real second matrix kernel, entry by entry. -/
theorem ofReal_streamGradientRealKernelTwo {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) (z : Lattice) :
    (streamGradientRealKernelTwo μ k z : ℂ) = streamGradientKernelTwo μ k z := by
  fin_cases k <;> simp [streamGradientRealKernelTwo, streamGradientKernelTwo,
    ofReal_translated_reflect, reflectedB1A2, reflectedB2A2,
    ofReal_realB1A2 hμ, ofReal_realB2A2 hμ]

/-- The actual real matrix coefficients are absolutely summable entrywise. -/
theorem summable_streamGradientRealKernelOne {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) :
    Summable (streamGradientRealKernelOne μ k) := by
  apply Complex.summable_ofReal.1
  apply (summable_streamGradientKernelOne hμ k).congr
  intro z
  exact (ofReal_streamGradientRealKernelOne hμ k z).symm

theorem summable_streamGradientRealKernelTwo {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) :
    Summable (streamGradientRealKernelTwo μ k) := by
  apply Complex.summable_ofReal.1
  apply (summable_streamGradientKernelTwo hμ k).congr
  intro z
  exact (ofReal_streamGradientRealKernelTwo hμ k z).symm

/-- Real four by one matrix coefficients, with the same `ell^1` estimate. -/
noncomputable def streamGradientRealMatrixOne (μ : ℝ) : Lattice → Matrix (Fin 4) (Fin 1) ℝ :=
  fun z k _ => streamGradientRealKernelOne μ k z

noncomputable def streamGradientRealMatrixTwo (μ : ℝ) : Lattice → Matrix (Fin 4) (Fin 1) ℝ :=
  fun z k _ => streamGradientRealKernelTwo μ k z

lemma ofReal_streamGradientRealMatrixOne {μ : ℝ} (hμ : 0 < μ)
    (z : Lattice) (k : Fin 4) (j : Fin 1) :
    (streamGradientRealMatrixOne μ z k j : ℂ) = streamGradientMatrixOne μ z k j :=
  ofReal_streamGradientRealKernelOne hμ k z

lemma ofReal_streamGradientRealMatrixTwo {μ : ℝ} (hμ : 0 < μ)
    (z : Lattice) (k : Fin 4) (j : Fin 1) :
    (streamGradientRealMatrixTwo μ z k j : ℂ) = streamGradientMatrixTwo μ z k j :=
  ofReal_streamGradientRealKernelTwo hμ k z

/-- The real `ell^1` estimate, not merely a bound after taking real parts. -/
theorem tsum_norm_streamGradientRealKernelOne_le {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) :
    (∑' z, ‖streamGradientRealKernelOne μ k z‖) ≤
      SquareIce.Stream.faceScale * (64 / μ) := by
  calc
    (∑' z, ‖streamGradientRealKernelOne μ k z‖) =
        ∑' z, ‖(streamGradientRealKernelOne μ k z : ℂ)‖ := by
      apply tsum_congr
      intro z
      exact (Complex.norm_real _).symm
    _ = ∑' z, ‖streamGradientKernelOne μ k z‖ := by
      apply tsum_congr
      intro z
      rw [ofReal_streamGradientRealKernelOne hμ]
    _ ≤ _ := tsum_norm_streamGradientKernelOne_le hμ k

theorem tsum_norm_streamGradientRealKernelTwo_le {μ : ℝ} (hμ : 0 < μ) (k : Fin 4) :
    (∑' z, ‖streamGradientRealKernelTwo μ k z‖) ≤
      SquareIce.Stream.faceScale * (64 / μ) := by
  calc
    (∑' z, ‖streamGradientRealKernelTwo μ k z‖) =
        ∑' z, ‖(streamGradientRealKernelTwo μ k z : ℂ)‖ := by
      apply tsum_congr
      intro z
      exact (Complex.norm_real _).symm
    _ = ∑' z, ‖streamGradientKernelTwo μ k z‖ := by
      apply tsum_congr
      intro z
      rw [ofReal_streamGradientRealKernelTwo hμ]
    _ ≤ _ := tsum_norm_streamGradientKernelTwo_le hμ k

/-- One four-component matrix-convolution term in the product `PiLp` fibre. -/
def streamGradientVectorTerm (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (K : Fin 4 → Lattice → ℂ) (z : Lattice) (ψ : Lp ℂ p (law D)) :
    PiLp p (fun _ : Fin 4 => Lp ℂ p (law D)) :=
  (PiLp.continuousLinearEquiv p ℂ (fun _ : Fin 4 => Lp ℂ p (law D))).symm
    (fun k => K k z • translateLp D p z ψ)

lemma summable_streamGradientVectorTerm (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K : Fin 4 → Lattice → ℂ} (hK : ∀ k, Summable (K k)) (ψ : Lp ℂ p (law D)) :
    Summable (fun z => streamGradientVectorTerm D p K z ψ) := by
  have hw : Summable (fun z => ∑ k, ‖K k z‖) := by
    apply summable_sum
    intro k hk
    exact (hK k).norm
  apply Summable.of_norm_bounded (hw.mul_right ‖ψ‖)
  intro z
  calc
    ‖streamGradientVectorTerm D p K z ψ‖ ≤
        ∑ k, ‖K k z • translateLp D p z ψ‖ := piLp_norm_le_sum_norm _
    _ = ∑ k, ‖K k z‖ * ‖ψ‖ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [norm_smul, norm_translateLp]
    _ = (∑ k, ‖K k z‖) * ‖ψ‖ := by rw [Finset.sum_mul]

/-- The whole matrix-valued convolution series for `D u_1`, with convergence in
`PiLp p`; each coordinate is the scalar series already identified above. -/
theorem phaseFaceMapLp_streamCorrectorOne_apply_eq_tsum
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    phaseFaceMapLp D p (streamCorrectorOne D p μ ψ) =
      ∑' z, streamGradientVectorTerm D p (streamGradientKernelOne μ) z ψ := by
  have hV := summable_streamGradientVectorTerm D p (summable_streamGradientKernelOne hμ) ψ
  apply (PiLp.continuousLinearEquiv p ℂ (fun _ : Fin 4 => Lp ℂ p (law D))).injective
  funext k
  calc
    phaseFaceMapLp D p (streamCorrectorOne D p μ ψ) k =
        ∑' z, streamGradientKernelOne μ k z • translateLp D p z ψ :=
      phaseComponentLp_streamCorrectorOne_apply D p hμ k ψ
    _ = ∑' z, (streamGradientVectorTerm D p (streamGradientKernelOne μ) z ψ) k := by
      apply tsum_congr
      intro z
      rfl
    _ = (∑' z, streamGradientVectorTerm D p (streamGradientKernelOne μ) z ψ) k := by
      symm
      exact (PiLp.proj (p := p) (𝕜 := ℂ) (β := fun _ : Fin 4 => Lp ℂ p (law D)) k).map_tsum hV

/-- The whole matrix-valued convolution series for `D u_2`. -/
theorem phaseFaceMapLp_streamCorrectorTwo_apply_eq_tsum
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    phaseFaceMapLp D p (streamCorrectorTwo D p μ ψ) =
      ∑' z, streamGradientVectorTerm D p (streamGradientKernelTwo μ) z ψ := by
  have hV := summable_streamGradientVectorTerm D p (summable_streamGradientKernelTwo hμ) ψ
  apply (PiLp.continuousLinearEquiv p ℂ (fun _ : Fin 4 => Lp ℂ p (law D))).injective
  funext k
  calc
    phaseFaceMapLp D p (streamCorrectorTwo D p μ ψ) k =
        ∑' z, streamGradientKernelTwo μ k z • translateLp D p z ψ :=
      phaseComponentLp_streamCorrectorTwo_apply D p hμ k ψ
    _ = ∑' z, (streamGradientVectorTerm D p (streamGradientKernelTwo μ) z ψ) k := by
      apply tsum_congr
      intro z
      rfl
    _ = (∑' z, streamGradientVectorTerm D p (streamGradientKernelTwo μ) z ψ) k := by
      symm
      exact (PiLp.proj (p := p) (𝕜 := ℂ) (β := fun _ : Fin 4 => Lp ℂ p (law D)) k).map_tsum hV

#print axioms phaseComponentLp_comp_streamCorrectorOne
#print axioms phaseComponentLp_comp_streamCorrectorTwo
#print axioms phaseComponentLp_streamCorrectorOne_apply
#print axioms phaseComponentLp_streamCorrectorTwo_apply
#print axioms phaseFaceMapLp_streamCorrectorOne_apply_eq_tsum
#print axioms phaseFaceMapLp_streamCorrectorTwo_apply_eq_tsum
#print axioms summable_streamGradientRealKernelOne
#print axioms summable_streamGradientRealKernelTwo
#print axioms norm_phaseFaceMapLp_streamCorrectorOne_le
#print axioms norm_phaseFaceMapLp_streamCorrectorTwo_le
#print axioms norm_phaseFaceMapLp_streamCorrectorOne_two_lambda_le
#print axioms norm_phaseFaceMapLp_streamCorrectorTwo_two_lambda_le

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
