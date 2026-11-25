import SquareIce.Analysis.SingularSheetRawPhaseCutoffThree
import SquareIce.Analysis.SingularSheetRawPhaseCutoffTwoSaturationClient

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# A period-four nonzero client of the cutoff-three sheet

On the existing four-torus defect orbit, the vertical origin arrow has unit
norm. Its actual cutoff-three even and odd phase outputs both have squared
norm `4/9`. The two complementary controls have squared norms `21` and `4`,
so the full `82/9` budget is nonzero and strict rather than saturated.

The new three-step term is not spurious: on period four it is minus one third
of the one-step difference. Period six would instead make every three-step
difference vanish. This is a fixed finite translation orbit, not the
full-plane Gibbs law and not an approximation or transference theorem.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawPhaseCutoffThree.Client

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwo
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoSaturation.Client
open DiscreteMikhlin.SingularSheetRawPhaseCutoffThree
open DiscreteMikhlin.SingularSheetRawPhaseDictionary.Client
open SquareIce SquareIce.MassiveMultiplier SquareIce.FiniteOrbitExample
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryModel SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.TorusLimit

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

/-- Literal two-step long difference of the vertical origin arrow. -/
def verticalLongDirect (ω : Environment) : ℂ :=
  (2 : ℂ)⁻¹ * (verticalOriginArrow
      (translate ((2 : ℤ) • InfiniteVolume.step 0) ω) -
    verticalOriginArrow (translate (-((2 : ℤ) • InfiniteVolume.step 0)) ω))

/-- Literal three-step third-weighted difference. -/
def verticalThirdDirect (ω : Environment) : ℂ :=
  (3 : ℂ)⁻¹ * (verticalOriginArrow
      (translate ((3 : ℤ) • InfiniteVolume.step 0) ω) -
    verticalOriginArrow (translate (-((3 : ℤ) • InfiniteVolume.step 0)) ω))

/-- Literal one-step difference. -/
def verticalShortDirect (ω : Environment) : ℂ :=
  verticalOriginArrow (translate (InfiniteVolume.step 0) ω) -
    verticalOriginArrow (translate (-InfiniteVolume.step 0) ω)

/-- The signed even/odd combination on environment representatives. -/
def verticalCombinationDirect (s : ℂ) (ω : Environment) : ℂ :=
  verticalLongDirect ω + s * (verticalThirdDirect ω + verticalShortDirect ω)

/-- Literal first complementary control. -/
def verticalControlDirect (ω : Environment) : ℂ :=
  (2 : ℂ)⁻¹ * verticalOriginArrow ω +
    (2 : ℂ) * verticalOriginArrow (translate ((2 : ℤ) • InfiniteVolume.step 0) ω) +
    (2 : ℂ) * verticalOriginArrow (translate (-((2 : ℤ) • InfiniteVolume.step 0)) ω) +
    (2 : ℂ)⁻¹ * verticalOriginArrow (translate ((4 : ℤ) • InfiniteVolume.step 0) ω)

/-- Literal saturation control. -/
def verticalSaturationDirect (ω : Environment) : ℂ :=
  verticalOriginArrow (translate ((2 : ℤ) • InfiniteVolume.step 0) ω) +
    verticalOriginArrow (translate (-((2 : ℤ) • InfiniteVolume.step 0)) ω)

lemma measurable_verticalLongDirect : Measurable verticalLongDirect := by
  apply Measurable.mul measurable_const
  exact ((measurable_verticalOriginArrow.comp
    (InfiniteVolume.measurable_translate ((2 : ℤ) • InfiniteVolume.step 0))).sub
    (measurable_verticalOriginArrow.comp
    (InfiniteVolume.measurable_translate (-((2 : ℤ) • InfiniteVolume.step 0)))))

lemma measurable_verticalThirdDirect : Measurable verticalThirdDirect := by
  apply Measurable.mul measurable_const
  exact ((measurable_verticalOriginArrow.comp
    (InfiniteVolume.measurable_translate ((3 : ℤ) • InfiniteVolume.step 0))).sub
    (measurable_verticalOriginArrow.comp
    (InfiniteVolume.measurable_translate (-((3 : ℤ) • InfiniteVolume.step 0)))))

lemma measurable_verticalShortDirect : Measurable verticalShortDirect :=
  (measurable_verticalOriginArrow.comp
    (InfiniteVolume.measurable_translate (InfiniteVolume.step 0))).sub
    (measurable_verticalOriginArrow.comp
    (InfiniteVolume.measurable_translate (-InfiniteVolume.step 0)))

lemma measurable_verticalCombinationDirect (s : ℂ) :
    Measurable (verticalCombinationDirect s) := by
  exact measurable_verticalLongDirect.add (measurable_const.mul
    (measurable_verticalThirdDirect.add measurable_verticalShortDirect))

lemma measurable_verticalControlDirect : Measurable verticalControlDirect := by
  apply Measurable.add
  · apply Measurable.add
    · apply Measurable.add
      · exact measurable_const.mul measurable_verticalOriginArrow
      · exact measurable_const.mul (measurable_verticalOriginArrow.comp
          (InfiniteVolume.measurable_translate ((2 : ℤ) • InfiniteVolume.step 0)))
    · exact measurable_const.mul (measurable_verticalOriginArrow.comp
        (InfiniteVolume.measurable_translate (-((2 : ℤ) • InfiniteVolume.step 0))))
  · exact measurable_const.mul (measurable_verticalOriginArrow.comp
      (InfiniteVolume.measurable_translate ((4 : ℤ) • InfiniteVolume.step 0)))

lemma measurable_verticalSaturationDirect : Measurable verticalSaturationDirect :=
  (measurable_verticalOriginArrow.comp
    (InfiniteVolume.measurable_translate ((2 : ℤ) • InfiniteVolume.step 0))).add
    (measurable_verticalOriginArrow.comp
    (InfiniteVolume.measurable_translate (-((2 : ℤ) • InfiniteVolume.step 0))))

/-- The two-step base part has its literal representative on every model. -/
lemma coeFn_cutoffTwoLong_vertical (D : StationaryModel) :
    cutoffTwoLong D (verticalOriginArrowL2 D) =ᵐ[D.π] verticalLongDirect := by
  filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹
      (D.translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D) -
        D.translateL (-((2 : ℤ) • InfiniteVolume.step 0)) (verticalOriginArrowL2 D)),
    Lp.coeFn_sub
      (D.translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D))
      (D.translateL (-((2 : ℤ) • InfiniteVolume.step 0)) (verticalOriginArrowL2 D)),
    D.coeFn_translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D),
    D.coeFn_translateL (-((2 : ℤ) • InfiniteVolume.step 0)) (verticalOriginArrowL2 D),
    D.ae_translate ((2 : ℤ) • InfiniteVolume.step 0) (coeFn_verticalOriginArrowL2 D),
    D.ae_translate (-((2 : ℤ) • InfiniteVolume.step 0)) (coeFn_verticalOriginArrowL2 D)]
    with ω hsmul hsub hp hm hvp hvm
  change ((2 : ℂ)⁻¹ • (D.translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D) -
    D.translateL (-((2 : ℤ) • InfiniteVolume.step 0)) (verticalOriginArrowL2 D))) ω = _
  rw [hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hp, hm, hvp, hvm]
  rfl

/-- The three-step base part has its literal representative on every model. -/
lemma coeFn_cutoffThreeThird_vertical (D : StationaryModel) :
    cutoffThreeThird D (verticalOriginArrowL2 D) =ᵐ[D.π] verticalThirdDirect := by
  filter_upwards [Lp.coeFn_smul (3 : ℂ)⁻¹
      (D.translateL ((3 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D) -
        D.translateL (-((3 : ℤ) • InfiniteVolume.step 0)) (verticalOriginArrowL2 D)),
    Lp.coeFn_sub
      (D.translateL ((3 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D))
      (D.translateL (-((3 : ℤ) • InfiniteVolume.step 0)) (verticalOriginArrowL2 D)),
    D.coeFn_translateL ((3 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D),
    D.coeFn_translateL (-((3 : ℤ) • InfiniteVolume.step 0)) (verticalOriginArrowL2 D),
    D.ae_translate ((3 : ℤ) • InfiniteVolume.step 0) (coeFn_verticalOriginArrowL2 D),
    D.ae_translate (-((3 : ℤ) • InfiniteVolume.step 0)) (coeFn_verticalOriginArrowL2 D)]
    with ω hsmul hsub hp hm hvp hvm
  change ((3 : ℂ)⁻¹ • (D.translateL ((3 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D) -
    D.translateL (-((3 : ℤ) • InfiniteVolume.step 0)) (verticalOriginArrowL2 D))) ω = _
  rw [hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hp, hm, hvp, hvm]
  rfl

/-- The short part is the cutoff-one literal difference. -/
lemma coeFn_cutoffTwoShort_vertical (D : StationaryModel) :
    cutoffTwoShort D (verticalOriginArrowL2 D) =ᵐ[D.π] verticalShortDirect := by
  filter_upwards [Lp.coeFn_sub
      (D.translateL (InfiniteVolume.step 0) (verticalOriginArrowL2 D))
      (D.translateL (-InfiniteVolume.step 0) (verticalOriginArrowL2 D)),
    D.coeFn_translateL (InfiniteVolume.step 0) (verticalOriginArrowL2 D),
    D.coeFn_translateL (-InfiniteVolume.step 0) (verticalOriginArrowL2 D),
    D.ae_translate (InfiniteVolume.step 0) (coeFn_verticalOriginArrowL2 D),
    D.ae_translate (-InfiniteVolume.step 0) (coeFn_verticalOriginArrowL2 D)]
    with ω hsub hp hm hvp hvm
  change (D.translateL (InfiniteVolume.step 0) (verticalOriginArrowL2 D) -
    D.translateL (-InfiniteVolume.step 0) (verticalOriginArrowL2 D)) ω = _
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hp, hm, hvp, hvm]
  rfl

/-- The actual base vector whose sign `s=1` is even and `s=-1` is odd. -/
def periodFourBaseCombination (s : ℂ) : model.H :=
  cutoffTwoLong model (verticalOriginArrowL2 model) +
    s • cutoffThreeNear model (verticalOriginArrowL2 model)

lemma coeFn_periodFourBaseCombination (s : ℂ) :
    periodFourBaseCombination s =ᵐ[model.π] verticalCombinationDirect s := by
  filter_upwards [Lp.coeFn_add
      (cutoffTwoLong model (verticalOriginArrowL2 model))
      (s • cutoffThreeNear model (verticalOriginArrowL2 model)),
    Lp.coeFn_smul s (cutoffThreeNear model (verticalOriginArrowL2 model)),
    Lp.coeFn_add (cutoffThreeThird model (verticalOriginArrowL2 model))
      (cutoffTwoShort model (verticalOriginArrowL2 model)),
    coeFn_cutoffTwoLong_vertical model, coeFn_cutoffThreeThird_vertical model,
    coeFn_cutoffTwoShort_vertical model]
    with ω hadd hsmul hnear hlong hthird hshort
  change (cutoffTwoLong model (verticalOriginArrowL2 model) +
    s • cutoffThreeNear model (verticalOriginArrowL2 model)) ω = _
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hlong]
  have hn : (cutoffThreeNear model (verticalOriginArrowL2 model)) ω =
      verticalThirdDirect ω + verticalShortDirect ω := by
    rw [cutoffThreeNear, hnear]
    simp only [Pi.add_apply]
    rw [hthird, hshort]
  rw [hn]
  rfl

lemma coeFn_cutoffThreeControl_vertical (D : StationaryModel) :
    cutoffThreeControl D (verticalOriginArrowL2 D) =ᵐ[D.π] verticalControlDirect := by
  filter_upwards [Lp.coeFn_add
      ((2 : ℂ)⁻¹ • verticalOriginArrowL2 D +
        (2 : ℂ) • D.translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D) +
        (2 : ℂ) • D.translateL (-((2 : ℤ) • InfiniteVolume.step 0)) (verticalOriginArrowL2 D))
      ((2 : ℂ)⁻¹ • D.translateL ((4 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D)),
    Lp.coeFn_add
      ((2 : ℂ)⁻¹ • verticalOriginArrowL2 D +
        (2 : ℂ) • D.translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D))
      ((2 : ℂ) • D.translateL (-((2 : ℤ) • InfiniteVolume.step 0)) (verticalOriginArrowL2 D)),
    Lp.coeFn_add ((2 : ℂ)⁻¹ • verticalOriginArrowL2 D)
      ((2 : ℂ) • D.translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D)),
    Lp.coeFn_smul (2 : ℂ)⁻¹ (verticalOriginArrowL2 D),
    Lp.coeFn_smul (2 : ℂ) (D.translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D)),
    Lp.coeFn_smul (2 : ℂ) (D.translateL (-((2 : ℤ) • InfiniteVolume.step 0)) (verticalOriginArrowL2 D)),
    Lp.coeFn_smul (2 : ℂ)⁻¹ (D.translateL ((4 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D)),
    D.coeFn_translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D),
    D.coeFn_translateL (-((2 : ℤ) • InfiniteVolume.step 0)) (verticalOriginArrowL2 D),
    D.coeFn_translateL ((4 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D),
    D.ae_translate ((2 : ℤ) • InfiniteVolume.step 0) (coeFn_verticalOriginArrowL2 D),
    D.ae_translate (-((2 : ℤ) • InfiniteVolume.step 0)) (coeFn_verticalOriginArrowL2 D),
    D.ae_translate ((4 : ℤ) • InfiniteVolume.step 0) (coeFn_verticalOriginArrowL2 D),
    coeFn_verticalOriginArrowL2 D]
    with ω hadd4 hadd3 hadd2 hs0 hs2 hsm2 hs4 hp2 hpm2 hp4 hvp2 hvpm2 hvp4 hv0
  change (((2 : ℂ)⁻¹ • verticalOriginArrowL2 D +
    (2 : ℂ) • D.translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D) +
    (2 : ℂ) • D.translateL (-((2 : ℤ) • InfiniteVolume.step 0)) (verticalOriginArrowL2 D) +
    (2 : ℂ)⁻¹ • D.translateL ((4 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D)) ω) = _
  rw [hadd4]
  simp only [Pi.add_apply]
  rw [hadd3]
  simp only [Pi.add_apply]
  rw [hadd2]
  simp only [Pi.add_apply]
  rw [hs0, hs2, hsm2, hs4]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hp2, hpm2, hp4, hvp2, hvpm2, hvp4, hv0]
  rfl

lemma coeFn_cutoffThreeSaturationControl_vertical (D : StationaryModel) :
    cutoffThreeSaturationControl D (verticalOriginArrowL2 D) =ᵐ[D.π]
      verticalSaturationDirect := by
  filter_upwards [Lp.coeFn_add
      (D.translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D))
      (D.translateL (-((2 : ℤ) • InfiniteVolume.step 0)) (verticalOriginArrowL2 D)),
    D.coeFn_translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D),
    D.coeFn_translateL (-((2 : ℤ) • InfiniteVolume.step 0)) (verticalOriginArrowL2 D),
    D.ae_translate ((2 : ℤ) • InfiniteVolume.step 0) (coeFn_verticalOriginArrowL2 D),
    D.ae_translate (-((2 : ℤ) • InfiniteVolume.step 0)) (coeFn_verticalOriginArrowL2 D)]
    with ω hadd hp hm hvp hvm
  change (D.translateL ((2 : ℤ) • InfiniteVolume.step 0) (verticalOriginArrowL2 D) +
    D.translateL (-((2 : ℤ) • InfiniteVolume.step 0)) (verticalOriginArrowL2 D)) ω = _
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hp, hm, hvp, hvm]
  rfl

private lemma norm_sq_eq_integral {μ : Measure Environment} (v : Lp ℂ 2 μ) :
    ‖v‖ ^ 2 = ∫ ω, ‖v ω‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards with ω
  simp [pow_two]

lemma norm_sq_periodFourBaseCombination (s : ℂ) :
    ‖periodFourBaseCombination s‖ ^ 2 =
      ∫ z, ‖verticalCombinationDirect s (sampleEnv z)‖ ^ 2 ∂orbitUniform := by
  rw [norm_sq_eq_integral]
  calc
    (∫ ω, ‖(periodFourBaseCombination s) ω‖ ^ 2 ∂model.π) =
        ∫ ω, ‖verticalCombinationDirect s ω‖ ^ 2 ∂model.π := by
      apply integral_congr_ae
      filter_upwards [coeFn_periodFourBaseCombination s] with ω hω
      rw [hω]
    _ = ∫ z, ‖verticalCombinationDirect s (sampleEnv z)‖ ^ 2 ∂orbitUniform := by
      change (∫ ω, ‖verticalCombinationDirect s ω‖ ^ 2 ∂orbitMeasure) = _
      rw [orbitMeasure, integral_map measurable_sampleEnv.aemeasurable
        (((measurable_verticalCombinationDirect s).norm.pow_const 2).aestronglyMeasurable)]

lemma norm_sq_cutoffThreeControl_periodFour :
    ‖cutoffThreeControl model (verticalOriginArrowL2 model)‖ ^ 2 =
      ∫ z, ‖verticalControlDirect (sampleEnv z)‖ ^ 2 ∂orbitUniform := by
  rw [norm_sq_eq_integral]
  calc
    (∫ ω, ‖(cutoffThreeControl model (verticalOriginArrowL2 model)) ω‖ ^ 2
        ∂model.π) = ∫ ω, ‖verticalControlDirect ω‖ ^ 2 ∂model.π := by
      apply integral_congr_ae
      filter_upwards [coeFn_cutoffThreeControl_vertical model] with ω hω
      rw [hω]
    _ = ∫ z, ‖verticalControlDirect (sampleEnv z)‖ ^ 2 ∂orbitUniform := by
      change (∫ ω, ‖verticalControlDirect ω‖ ^ 2 ∂orbitMeasure) = _
      rw [orbitMeasure, integral_map measurable_sampleEnv.aemeasurable
        ((measurable_verticalControlDirect.norm.pow_const 2).aestronglyMeasurable)]

lemma norm_sq_cutoffThreeSaturationControl_periodFour :
    ‖cutoffThreeSaturationControl model (verticalOriginArrowL2 model)‖ ^ 2 =
      ∫ z, ‖verticalSaturationDirect (sampleEnv z)‖ ^ 2 ∂orbitUniform := by
  rw [norm_sq_eq_integral]
  calc
    (∫ ω, ‖(cutoffThreeSaturationControl model (verticalOriginArrowL2 model)) ω‖ ^ 2
        ∂model.π) = ∫ ω, ‖verticalSaturationDirect ω‖ ^ 2 ∂model.π := by
      apply integral_congr_ae
      filter_upwards [coeFn_cutoffThreeSaturationControl_vertical model] with ω hω
      rw [hω]
    _ = ∫ z, ‖verticalSaturationDirect (sampleEnv z)‖ ^ 2 ∂orbitUniform := by
      change (∫ ω, ‖verticalSaturationDirect ω‖ ^ 2 ∂orbitMeasure) = _
      rw [orbitMeasure, integral_map measurable_sampleEnv.aemeasurable
        ((measurable_verticalSaturationDirect.norm.pow_const 2).aestronglyMeasurable)]

/-- The integer one-, two- and three-step differences at a finite orbit label. -/
def periodFourShortDifference (z : Vertex 4) : ℤ :=
  arrow 1 (translate (InfiniteVolume.step 0) (sampleEnv z)) 0 -
    arrow 1 (translate (-InfiniteVolume.step 0) (sampleEnv z)) 0

def periodFourLongDifference (z : Vertex 4) : ℤ :=
  arrow 1 (translate ((2 : ℤ) • InfiniteVolume.step 0) (sampleEnv z)) 0 -
    arrow 1 (translate (-((2 : ℤ) • InfiniteVolume.step 0)) (sampleEnv z)) 0

def periodFourThirdDifference (z : Vertex 4) : ℤ :=
  arrow 1 (translate ((3 : ℤ) • InfiniteVolume.step 0) (sampleEnv z)) 0 -
    arrow 1 (translate (-((3 : ℤ) • InfiniteVolume.step 0)) (sampleEnv z)) 0

/-- Six times the even and odd direct outputs, avoiding rational input data. -/
def periodFourEvenSixfold (z : Vertex 4) : ℤ :=
  3 * periodFourLongDifference z + 2 * periodFourThirdDifference z +
    6 * periodFourShortDifference z

def periodFourOddSixfold (z : Vertex 4) : ℤ :=
  3 * periodFourLongDifference z - 2 * periodFourThirdDifference z -
    6 * periodFourShortDifference z

/-- Twice the first control, and the literal saturation control. -/
def periodFourControlDoubled (z : Vertex 4) : ℤ :=
  arrow 1 (sampleEnv z) 0 +
    arrow 1 (translate ((4 : ℤ) • InfiniteVolume.step 0) (sampleEnv z)) 0 +
    4 * arrow 1 (translate ((2 : ℤ) • InfiniteVolume.step 0) (sampleEnv z)) 0 +
    4 * arrow 1 (translate (-((2 : ℤ) • InfiniteVolume.step 0)) (sampleEnv z)) 0

def periodFourSaturationValue (z : Vertex 4) : ℤ :=
  arrow 1 (translate ((2 : ℤ) • InfiniteVolume.step 0) (sampleEnv z)) 0 +
    arrow 1 (translate (-((2 : ℤ) • InfiniteVolume.step 0)) (sampleEnv z)) 0

@[simp] lemma verticalLongDirect_sample (z : Vertex 4) :
    verticalLongDirect (sampleEnv z) = (periodFourLongDifference z : ℂ) / 2 := by
  simp [verticalLongDirect, verticalOriginArrow, periodFourLongDifference]
  ring

@[simp] lemma verticalThirdDirect_sample (z : Vertex 4) :
    verticalThirdDirect (sampleEnv z) = (periodFourThirdDifference z : ℂ) / 3 := by
  simp [verticalThirdDirect, verticalOriginArrow, periodFourThirdDifference]
  ring

@[simp] lemma verticalShortDirect_sample (z : Vertex 4) :
    verticalShortDirect (sampleEnv z) = (periodFourShortDifference z : ℂ) := by
  simp [verticalShortDirect, verticalOriginArrow, periodFourShortDifference]

@[simp] lemma verticalCombinationDirect_one_sample (z : Vertex 4) :
    verticalCombinationDirect 1 (sampleEnv z) = (periodFourEvenSixfold z : ℂ) / 6 := by
  simp [verticalCombinationDirect, periodFourEvenSixfold]
  ring

@[simp] lemma verticalCombinationDirect_neg_one_sample (z : Vertex 4) :
    verticalCombinationDirect (-1) (sampleEnv z) = (periodFourOddSixfold z : ℂ) / 6 := by
  simp [verticalCombinationDirect, periodFourOddSixfold]
  ring

@[simp] lemma verticalControlDirect_sample (z : Vertex 4) :
    verticalControlDirect (sampleEnv z) = (periodFourControlDoubled z : ℂ) / 2 := by
  simp [verticalControlDirect, verticalOriginArrow, periodFourControlDoubled]
  ring

@[simp] lemma verticalSaturationDirect_sample (z : Vertex 4) :
    verticalSaturationDirect (sampleEnv z) = (periodFourSaturationValue z : ℂ) := by
  simp [verticalSaturationDirect, verticalOriginArrow, periodFourSaturationValue]

@[simp] lemma norm_sq_verticalCombinationDirect_one_sample (z : Vertex 4) :
    ‖verticalCombinationDirect 1 (sampleEnv z)‖ ^ 2 =
      (periodFourEvenSixfold z : ℝ) ^ 2 / 36 := by
  rw [verticalCombinationDirect_one_sample, norm_div, norm_intCast]
  norm_num [div_pow, sq_abs]

@[simp] lemma norm_sq_verticalCombinationDirect_neg_one_sample (z : Vertex 4) :
    ‖verticalCombinationDirect (-1) (sampleEnv z)‖ ^ 2 =
      (periodFourOddSixfold z : ℝ) ^ 2 / 36 := by
  rw [verticalCombinationDirect_neg_one_sample, norm_div, norm_intCast]
  norm_num [div_pow, sq_abs]

@[simp] lemma norm_sq_verticalControlDirect_sample (z : Vertex 4) :
    ‖verticalControlDirect (sampleEnv z)‖ ^ 2 =
      (periodFourControlDoubled z : ℝ) ^ 2 / 4 := by
  rw [verticalControlDirect_sample, norm_div, norm_intCast]
  norm_num [div_pow, sq_abs]

@[simp] lemma norm_sq_verticalSaturationDirect_sample (z : Vertex 4) :
    ‖verticalSaturationDirect (sampleEnv z)‖ ^ 2 =
      (periodFourSaturationValue z : ℝ) ^ 2 := by
  rw [verticalSaturationDirect_sample, norm_intCast, sq_abs]

private lemma sum_periodFourEvenSixfold_sq :
    (∑ z : Vertex 4, periodFourEvenSixfold z ^ 2) = 256 := by
  rw [Fintype.sum_prod_type]
  decide +kernel

private lemma sum_periodFourOddSixfold_sq :
    (∑ z : Vertex 4, periodFourOddSixfold z ^ 2) = 256 := by
  rw [Fintype.sum_prod_type]
  decide +kernel

private lemma sum_periodFourControlDoubled_sq :
    (∑ z : Vertex 4, periodFourControlDoubled z ^ 2) = 1344 := by
  rw [Fintype.sum_prod_type]
  decide +kernel

private lemma sum_periodFourSaturationValue_sq :
    (∑ z : Vertex 4, periodFourSaturationValue z ^ 2) = 64 := by
  rw [Fintype.sum_prod_type]
  decide +kernel

/-- Exact even base norm square on the four-torus orbit. -/
theorem norm_sq_periodFourBaseCombination_one :
    ‖periodFourBaseCombination 1‖ ^ 2 = 4 / 9 := by
  rw [norm_sq_periodFourBaseCombination]
  unfold orbitUniform
  rw [integral_uniformPmfMeasure]
  simp_rw [norm_sq_verticalCombinationDirect_one_sample]
  have hdiv : (∑ z : Vertex 4, (periodFourEvenSixfold z : ℝ) ^ 2 / 36) =
      (∑ z : Vertex 4, (periodFourEvenSixfold z : ℝ) ^ 2) / 36 := by
    exact (Finset.sum_div Finset.univ (fun z : Vertex 4 =>
      (periodFourEvenSixfold z : ℝ) ^ 2) 36).symm
  have hsum : (∑ z : Vertex 4, (periodFourEvenSixfold z : ℝ) ^ 2) = 256 := by
    exact_mod_cast sum_periodFourEvenSixfold_sq
  rw [hdiv, hsum]
  norm_num

/-- Exact odd base norm square on the same nonzero input. -/
theorem norm_sq_periodFourBaseCombination_neg_one :
    ‖periodFourBaseCombination (-1)‖ ^ 2 = 4 / 9 := by
  rw [norm_sq_periodFourBaseCombination]
  unfold orbitUniform
  rw [integral_uniformPmfMeasure]
  simp_rw [norm_sq_verticalCombinationDirect_neg_one_sample]
  have hdiv : (∑ z : Vertex 4, (periodFourOddSixfold z : ℝ) ^ 2 / 36) =
      (∑ z : Vertex 4, (periodFourOddSixfold z : ℝ) ^ 2) / 36 := by
    exact (Finset.sum_div Finset.univ (fun z : Vertex 4 =>
      (periodFourOddSixfold z : ℝ) ^ 2) 36).symm
  have hsum : (∑ z : Vertex 4, (periodFourOddSixfold z : ℝ) ^ 2) = 256 := by
    exact_mod_cast sum_periodFourOddSixfold_sq
  rw [hdiv, hsum]
  norm_num

/-- The first control has exact squared norm `21`. -/
theorem norm_sq_cutoffThreeControl_periodFour_value :
    ‖cutoffThreeControl model (verticalOriginArrowL2 model)‖ ^ 2 = 21 := by
  rw [norm_sq_cutoffThreeControl_periodFour]
  unfold orbitUniform
  rw [integral_uniformPmfMeasure]
  simp_rw [norm_sq_verticalControlDirect_sample]
  have hdiv : (∑ z : Vertex 4, (periodFourControlDoubled z : ℝ) ^ 2 / 4) =
      (∑ z : Vertex 4, (periodFourControlDoubled z : ℝ) ^ 2) / 4 := by
    exact (Finset.sum_div Finset.univ (fun z : Vertex 4 =>
      (periodFourControlDoubled z : ℝ) ^ 2) 4).symm
  have hsum : (∑ z : Vertex 4, (periodFourControlDoubled z : ℝ) ^ 2) = 1344 := by
    exact_mod_cast sum_periodFourControlDoubled_sq
  rw [hdiv, hsum]
  norm_num

/-- The saturation control has exact nonzero squared norm `4`. -/
theorem norm_sq_cutoffThreeSaturationControl_periodFour_value :
    ‖cutoffThreeSaturationControl model (verticalOriginArrowL2 model)‖ ^ 2 = 4 := by
  rw [norm_sq_cutoffThreeSaturationControl_periodFour]
  unfold orbitUniform
  rw [integral_uniformPmfMeasure]
  simp_rw [norm_sq_verticalSaturationDirect_sample]
  have hsum : (∑ z : Vertex 4, (periodFourSaturationValue z : ℝ) ^ 2) = 64 := by
    exact_mod_cast sum_periodFourSaturationValue_sq
  rw [hsum]
  norm_num

/-- The actual cutoff-three even phase image has squared norm `4/9`. -/
theorem phase_cutoffThree_even_periodFourVertical_norm_sq :
    ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
      (evenLift model 2 (verticalOriginArrowL2 model))‖ ^ 2 = 4 / 9 := by
  rw [phaseSeries_truncatedSheetKernel_three_evenLift, norm_evenLift]
  have hone : periodFourBaseCombination 1 =
      cutoffTwoLong model (verticalOriginArrowL2 model) +
        cutoffThreeNear model (verticalOriginArrowL2 model) := by
    simp [periodFourBaseCombination]
  rw [← hone]
  exact norm_sq_periodFourBaseCombination_one

/-- The actual cutoff-three odd phase image independently has squared norm `4/9`. -/
theorem phase_cutoffThree_odd_periodFourVertical_norm_sq :
    ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
      (oddLift model (verticalOriginArrowL2 model))‖ ^ 2 = 4 / 9 := by
  rw [phaseSeries_truncatedSheetKernel_three_oddLift, (oddLift model).norm_map]
  have hneg : periodFourBaseCombination (-1) =
      cutoffTwoLong model (verticalOriginArrowL2 model) -
        cutoffThreeNear model (verticalOriginArrowL2 model) := by
    simp [periodFourBaseCombination, sub_eq_add_neg]
  rw [← hneg]
  exact norm_sq_periodFourBaseCombination_neg_one

/-- The nonzero period-four input has unit squared norm. -/
theorem norm_sq_periodFourVerticalOriginArrowL2 :
    ‖verticalOriginArrowL2 model‖ ^ 2 = 1 := by
  rw [norm_sq_eq_integral]
  calc
    (∫ ω, ‖(verticalOriginArrowL2 model) ω‖ ^ 2 ∂model.π) =
        ∫ _ω : Environment, (1 : ℝ) ∂model.π := by
      apply integral_congr_ae
      filter_upwards [coeFn_verticalOriginArrowL2 model] with ω hω
      rw [hω]
      rcases arrow_pm 1 ω 0 with h | h <;> simp [verticalOriginArrow, h]
    _ = 1 := by simp

/-- The entire exact budget evaluates to `82/9`, with no discarded defect. -/
theorem periodFour_cutoffThree_full_budget :
    ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
        (evenLift model 2 (verticalOriginArrowL2 model))‖ ^ 2 +
      ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
        (oddLift model (verticalOriginArrowL2 model))‖ ^ 2 +
      (2 / 9 : ℝ) * ‖cutoffThreeControl model (verticalOriginArrowL2 model)‖ ^ 2 +
      (8 / 9 : ℝ) * ‖cutoffThreeSaturationControl model
        (verticalOriginArrowL2 model)‖ ^ 2 = 82 / 9 := by
  rw [phase_cutoffThree_even_periodFourVertical_norm_sq,
    phase_cutoffThree_odd_periodFourVertical_norm_sq,
    norm_sq_cutoffThreeControl_periodFour_value,
    norm_sq_cutoffThreeSaturationControl_periodFour_value]
  norm_num

/-- The nonzero period-four outputs have a strict `74/9` total defect below
the optimal budget. -/
theorem phase_cutoffThree_periodFour_strictly_below_budget :
    ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
        (evenLift model 2 (verticalOriginArrowL2 model))‖ ^ 2 +
      ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
        (oddLift model (verticalOriginArrowL2 model))‖ ^ 2 <
      (82 / 9 : ℝ) * ‖verticalOriginArrowL2 model‖ ^ 2 := by
  rw [phase_cutoffThree_even_periodFourVertical_norm_sq,
    phase_cutoffThree_odd_periodFourVertical_norm_sq,
    norm_sq_periodFourVerticalOriginArrowL2]
  norm_num

/-- If this same four-periodic input saturated cutoff three, it would be zero;
unit norm therefore makes saturation impossible geometrically as well as
numerically. -/
theorem periodFourVertical_eq_zero_of_cutoffThree_saturated
    (hsaturated :
      ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
          (evenLift model 2 (verticalOriginArrowL2 model))‖ ^ 2 +
        ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 3)
          (oddLift model (verticalOriginArrowL2 model))‖ ^ 2 =
      (82 / 9 : ℝ) * ‖verticalOriginArrowL2 model‖ ^ 2) :
    verticalOriginArrowL2 model = 0 :=
  eq_zero_of_translate_four_fixed_of_cutoffThree_saturated model _
    translate_four_verticalOriginArrowL2 hsaturated

end

end DiscreteMikhlin.SingularSheetRawPhaseCutoffThree.Client
