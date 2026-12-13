import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import SquareIce.Height

/-!
# Local observables on a stationary full-plane ice environment

The probability measure in this file is an explicit hypothesis.  We do not
construct the full-plane square-ice Gibbs measure.  We construct the complex
Hilbert space and the continuous operators associated with any stationary
probability measure on the actual full-plane ice environments.

The measurable space is induced by all arrow evaluations, hence is the product
(cylinder) sigma-algebra, not the discrete sigma-algebra on environments.
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace SquareIce
namespace InfiniteVolume

abbrev Lattice := ℤ × ℤ
abbrev Axis := Fin 2

/-- The two positively oriented coordinate steps. -/
def step : Axis → Lattice := ![ (1, 0), (0, 1) ]

@[simp] lemma step_zero : step 0 = (1, 0) := rfl
@[simp] lemma step_one : step 1 = (0, 1) := rfl

/-- The two arrow components, in the convention of `SquareIce.Environment`. -/
def arrow : Axis → Environment → Lattice → ℤ
  | 0, ω, x => ω.omega1 x
  | 1, ω, x => ω.omega2 x

@[simp] lemma arrow_zero (ω : Environment) (x : Lattice) :
    arrow 0 ω x = ω.omega1 x := rfl
@[simp] lemma arrow_one (ω : Environment) (x : Lattice) :
    arrow 1 ω x = ω.omega2 x := rfl

lemma arrow_pm (i : Axis) (ω : Environment) (x : Lattice) :
    arrow i ω x = 1 ∨ arrow i ω x = -1 := by
  fin_cases i
  · exact ω.omega1_pm x
  · exact ω.omega2_pm x

@[simp] lemma arrow_translate (i : Axis) (z : Lattice) (ω : Environment)
    (x : Lattice) : arrow i (translate z ω) x = arrow i ω (x + z) := by
  fin_cases i <;> rfl

@[simp] lemma arrow_reverse (i : Axis) (ω : Environment) (x : Lattice) :
    arrow i (reverse ω) x = -arrow i ω x := by
  fin_cases i <;> rfl

/-- All arrow variables as one function into a product of discrete spaces. -/
def arrowField (ω : Environment) : Axis × Lattice → ℤ :=
  fun q => arrow q.1 ω q.2

/-- The cylinder measurable space on full-plane ice configurations. -/
instance : MeasurableSpace Environment :=
  MeasurableSpace.comap arrowField inferInstance

lemma measurable_arrowField : Measurable (arrowField : Environment → _) :=
  comap_measurable arrowField

lemma measurable_arrow (i : Axis) (x : Lattice) :
    Measurable (fun ω : Environment => arrow i ω x) := by
  exact (measurable_pi_apply (i, x)).comp measurable_arrowField

lemma measurable_arrowComplex (i : Axis) (x : Lattice) :
    Measurable (fun ω : Environment => (arrow i ω x : ℂ)) :=
  Int.cast_continuous.measurable.comp (measurable_arrow i x)

lemma measurable_toEnvironment {α : Type*} [MeasurableSpace α]
    {f : α → Environment}
    (h : ∀ i x, Measurable (fun a => arrow i (f a) x)) : Measurable f := by
  rw [measurable_comap_iff]
  exact measurable_pi_lambda _ (fun q => h q.1 q.2)

lemma measurable_translate (z : Lattice) : Measurable (translate z) := by
  apply measurable_toEnvironment
  intro i x
  simpa only [arrow_translate] using measurable_arrow i (x + z)

/-- Spatial translation is a measurable automorphism with the inverse `-z`. -/
def translateEquiv (z : Lattice) : Environment ≃ᵐ Environment where
  toFun := translate z
  invFun := translate (-z)
  left_inv ω := by simp
  right_inv ω := by simp
  measurable_toFun := measurable_translate z
  measurable_invFun := measurable_translate (-z)

lemma measurable_reverse : Measurable (reverse : Environment → Environment) := by
  apply measurable_toEnvironment
  intro i x
  fin_cases i
  · change Measurable (fun a : Environment => -(arrow 0 a x : ℤ))
    exact (measurable_arrow _ _).neg
  · change Measurable (fun a : Environment => -(arrow 1 a x : ℤ))
    exact (measurable_arrow _ _).neg

/-- Global arrow reversal as a measurable involution. -/
def reverseEquiv : Environment ≃ᵐ Environment where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse
  measurable_toFun := measurable_reverse
  measurable_invFun := measurable_reverse

/-- A real construction dependency: a stationary full-plane probability law.

No existence or weak-limit theorem for this law is asserted here. -/
structure StationaryModel where
  π : Measure Environment
  probability : IsProbabilityMeasure π
  stationary : ∀ z : Lattice, MeasurePreserving (translate z) π π

namespace StationaryModel

variable (D : StationaryModel)

instance : IsProbabilityMeasure D.π := D.probability

/-- The complete complex Hilbert space of square-integrable observables. -/
noncomputable abbrev H := Lp ℂ 2 D.π

/-- The constant observable. -/
noncomputable def one : D.H := Lp.const 2 D.π 1

/-- Expectation as the continuous inner product with the constant vector. -/
noncomputable def expectation : D.H →L[ℂ] ℂ := innerSL ℂ D.one

lemma expectation_apply (v : D.H) : D.expectation v = ∫ ω, v ω ∂D.π := by
  rw [expectation, innerSL_apply_apply, one, ← indicatorConstLp_univ]
  simpa using L2.inner_indicatorConstLp_one (𝕜 := ℂ)
    (μ := D.π) MeasurableSet.univ (measure_ne_top _ _) v

/-- Translation on square-integrable observables, already defined everywhere. -/
noncomputable def translateL (z : Lattice) : D.H →L[ℂ] D.H :=
  (Lp.compMeasurePreservingₗᵢ ℂ (translate z) (D.stationary z)).toContinuousLinearMap

lemma coeFn_translateL (z : Lattice) (v : D.H) :
    D.translateL z v =ᵐ[D.π] fun ω => v (translate z ω) := by
  exact Lp.coeFn_compMeasurePreserving v (D.stationary z)

@[simp] lemma norm_translateL (z : Lattice) (v : D.H) :
    ‖D.translateL z v‖ = ‖v‖ :=
  Lp.norm_compMeasurePreserving v (D.stationary z)

/-- Generic bounded multiplication on the complete `L²` space. -/
noncomputable def mulLinear (a : Lp ℂ ∞ D.π) : D.H →ₗ[ℂ] D.H where
  toFun f := a • f
  map_add' := Lp.add_smul a
  map_smul' c f := (Lp.smul_comm c a f).symm

/-- Continuous extension of multiplication by a bounded measurable observable. -/
noncomputable def mulL (a : Lp ℂ ∞ D.π) : D.H →L[ℂ] D.H :=
  (D.mulLinear a).mkContinuous ‖a‖ (fun f => Lp.norm_smul_le a f)

lemma coeFn_mulL (a : Lp ℂ ∞ D.π) (v : D.H) :
    D.mulL a v =ᵐ[D.π] fun ω => a ω * v ω := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) a v] with ω hω
  simpa only [mulL, mulLinear, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.smul_apply', smul_eq_mul] using hω

/-- Multiplication is bounded by the essential-supremum norm. -/
lemma norm_mulL_le (a : Lp ℂ ∞ D.π) : ‖D.mulL a‖ ≤ ‖a‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _

/-- A measurable bounded function gives elements of every `Lᵖ`, in particular
of `L∞` (for multiplication) and `L²` (for local drift vectors). -/
noncomputable def boundedLp (p : ℝ≥0∞) {f : Environment → ℂ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ ω, ‖f ω‖ ≤ C) : Lp ℂ p D.π :=
  (MemLp.of_bound (μ := D.π) hf.aestronglyMeasurable C
    (ae_of_all _ hC)).toLp f

lemma coeFn_boundedLp (p : ℝ≥0∞) {f : Environment → ℂ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ ω, ‖f ω‖ ≤ C) :
    D.boundedLp p hf C hC =ᵐ[D.π] f :=
  MemLp.coeFn_toLp _

/-- A finite family of coordinates on which a function may depend. -/
def IsCylinder (F : Environment → ℂ) : Prop :=
  ∃ s : Finset (Axis × Lattice), ∃ g : ({q // q ∈ s} → ℤ) → ℂ,
    ∀ ω, F ω = g (fun q => arrow q.1.1 ω q.1.2)

lemma IsCylinder.measurable {F : Environment → ℂ} (hF : IsCylinder F) :
    Measurable F := by
  rcases hF with ⟨s, g, hF⟩
  rw [show F = (fun ω => g (fun q => arrow q.1.1 ω q.1.2)) from funext hF]
  exact Measurable.of_discrete.comp
    (measurable_pi_lambda _ (fun q => measurable_arrow q.1.1 q.1.2))

/-- The explicit local domain: cylinder functions with a uniform bound. -/
structure BoundedCylinder where
  toFun : Environment → ℂ
  cylinder : IsCylinder toFun
  bound : ℝ
  norm_le : ∀ ω, ‖toFun ω‖ ≤ bound

lemma BoundedCylinder.memLp (F : BoundedCylinder) (p : ℝ≥0∞) :
    MemLp F.toFun p D.π :=
  MemLp.of_bound F.cylinder.measurable.aestronglyMeasurable F.bound
    (ae_of_all _ F.norm_le)

/-- Continuous injection of a bounded cylinder observable into `L²`. -/
noncomputable def BoundedCylinder.toL2 (F : BoundedCylinder) : D.H :=
  (F.memLp D 2).toLp F.toFun

/-- Continuous injection of a bounded cylinder observable into `L∞`. -/
noncomputable def BoundedCylinder.toLinfty (F : BoundedCylinder) : Lp ℂ ∞ D.π :=
  (F.memLp D ∞).toLp F.toFun

/-- Change of variables under any spatial translation. -/
lemma integral_translate (z : Lattice) (f : Environment → ℂ) :
    ∫ ω, f (translate z ω) ∂D.π = ∫ ω, f ω ∂D.π := by
  exact MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) f

/-- Translation compensation for a coefficient times a translated observable.
This is the measure-theoretic identity behind `eq:G.first.mean`. -/
lemma integral_mul_translate (z : Lattice) (a v : Environment → ℂ) :
    ∫ ω, a ω * v (translate z ω) ∂D.π =
      ∫ ω, a (translate (-z) ω) * v ω ∂D.π := by
  simpa only [translate_translate, neg_add_cancel, translate_zero] using
    D.integral_translate z (fun ω => a (translate (-z) ω) * v ω)

end StationaryModel
end InfiniteVolume
end SquareIce
