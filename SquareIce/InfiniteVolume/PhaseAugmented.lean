import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Probability.Distributions.Uniform
import SquareIce.InfiniteVolume.Basic

/-!
# The canonical checkerboard-phase action and an `ℓ¹` transfer bound

This module implements `eq:def.augmented.translation` from Nguyen's
`main.tex`: the auxiliary coordinate is the uniform checkerboard phase, and
translation by `z` adds `z.1 + z.2` to it modulo two.  This is deliberately
different from `InfiniteVolume.Auxiliary.augTranslate`, which leaves an
auxiliary coordinate fixed and is therefore not the phase action used in
`lem:mult`.

The last section proves the deterministic part of transference.  An absolutely
summable scalar kernel gives a bounded operator on every `Lᵖ`, `1 ≤ p < ∞`,
by summing translated observables.  Applying the result entrywise treats a
matrix kernel.  No Mikhlin estimate, multiplier smoothness, independence, or
existence of the full-plane Gibbs measure is assumed.  The nonstationary,
unanchored height is not included as an `L²` observable: only stationary
observables on the phase-augmented environment space appear below.
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace SquareIce
namespace InfiniteVolume
namespace PhaseAugmented

noncomputable section

/-- The checkerboard phase in `eq:def.augmented.translation`. -/
abbrev Phase := ZMod 2

instance : MeasurableSpace Phase := ⊤
instance : MeasurableSingletonClass Phase := ⟨fun _ => trivial⟩

/-- The parity of the two coordinates of a lattice translation. -/
def phaseIncrement (z : Lattice) : Phase := (z.1 : Phase) + (z.2 : Phase)

@[simp] lemma phaseIncrement_zero : phaseIncrement 0 = 0 := by
  simp [phaseIncrement]

@[simp] lemma phaseIncrement_add (z w : Lattice) :
    phaseIncrement (z + w) = phaseIncrement z + phaseIncrement w := by
  simp [phaseIncrement, Int.cast_add, add_assoc, add_left_comm]

/-- The exact phase-augmented environment space. -/
abbrev Ω := Environment × Phase

/-- Nguyen's `τ̂_z`: translate arrows and add the lattice parity to the phase. -/
def augTranslate (z : Lattice) : Ω → Ω :=
  fun x => (translate z x.1, phaseIncrement z + x.2)

@[simp] lemma augTranslate_zero (x : Ω) : augTranslate 0 x = x := by
  simp [augTranslate]

lemma augTranslate_add (z w : Lattice) (x : Ω) :
    augTranslate (z + w) x = augTranslate z (augTranslate w x) := by
  ext <;>
    simp [augTranslate, add_comm, add_left_comm]

/-- The augmented translations form a genuine additive `ℤ²`-action. -/
instance : AddAction Lattice Ω where
  vadd := augTranslate
  zero_vadd := augTranslate_zero
  add_vadd z w x := augTranslate_add z w x

lemma measurable_augTranslate (z : Lattice) : Measurable (augTranslate z) := by
  exact ((measurable_translate z).comp measurable_fst).prodMk
    ((Measurable.of_discrete : Measurable (fun σ : Phase => phaseIncrement z + σ)).comp
      measurable_snd)

/-- The measurable inverse is translation by `-z`. -/
def augTranslateEquiv (z : Lattice) : Ω ≃ᵐ Ω where
  toFun := augTranslate z
  invFun := augTranslate (-z)
  left_inv x := by rw [← augTranslate_add]; simp
  right_inv x := by rw [← augTranslate_add]; simp
  measurable_toFun := measurable_augTranslate z
  measurable_invFun := measurable_augTranslate (-z)

/-- The fair checkerboard phase, with no conditioning on the arrows. -/
noncomputable def phaseLaw : Measure Phase :=
  (PMF.uniformOfFintype Phase).toMeasure

instance : IsProbabilityMeasure phaseLaw := by
  unfold phaseLaw
  infer_instance

/-- The exact product law `π̂ = π ⊗ Unif{0,1}`. -/
noncomputable abbrev law (D : StationaryModel) : Measure Ω := D.π.prod phaseLaw

instance (D : StationaryModel) : IsProbabilityMeasure (law D) := inferInstance

/-- Adding a fixed phase is an equivalence of the two-point phase space. -/
def phaseAddEquiv (a : Phase) : Phase ≃ Phase where
  toFun σ := a + σ
  invFun σ := -a + σ
  left_inv σ := by simp only [← add_assoc, neg_add_cancel, zero_add]
  right_inv σ := by simp only [← add_assoc, add_neg_cancel, zero_add]

/-- Uniform finite counting measure is invariant under every self-equivalence. -/
lemma phaseLaw_map_equiv (e : Phase ≃ Phase) : Measure.map e phaseLaw = phaseLaw := by
  classical
  unfold phaseLaw
  ext s hs
  letI := Fintype.ofFinite s
  letI := Fintype.ofFinite (e ⁻¹' s)
  rw [Measure.map_apply Measurable.of_discrete hs]
  rw [PMF.toMeasure_uniformOfFintype_apply _ hs,
    PMF.toMeasure_uniformOfFintype_apply _ (hs.preimage Measurable.of_discrete)]
  have he : (e ⁻¹' s : Set Phase) ≃ s := e.subtypeEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr he]

lemma measurePreserving_phaseAdd (a : Phase) :
    MeasurePreserving (fun σ : Phase => a + σ) phaseLaw phaseLaw := by
  refine ⟨Measurable.of_discrete, ?_⟩
  exact phaseLaw_map_equiv (phaseAddEquiv a)

/-- Stationarity of the base law implies stationarity of the canonical
phase-augmented law.  No separate augmented stationarity axiom is introduced. -/
lemma measurePreserving_augTranslate (D : StationaryModel) (z : Lattice) :
    MeasurePreserving (augTranslate z) (law D) (law D) := by
  change MeasurePreserving
    (Prod.map (translate z) (fun σ : Phase => phaseIncrement z + σ))
    (D.π.prod phaseLaw) (D.π.prod phaseLaw)
  exact (D.stationary z).prod (measurePreserving_phaseAdd (phaseIncrement z))

/-- Transport an almost-everywhere property through a measure-preserving map. -/
lemma ae_comp {β : Type*} [MeasurableSpace β] {μ : Measure Ω}
    {μ' : Measure β} {f : Ω → β} (hf : MeasurePreserving f μ μ')
    {P : β → Prop} (h : ∀ᵐ y ∂μ', P y) : ∀ᵐ x ∂μ, P (f x) :=
  hf.quasiMeasurePreserving.tendsto_ae.eventually h

/-- Finite arrow-and-phase observables.  The arrow variables are exactly the
cylinder coordinates of `InfiniteVolume.StationaryModel.IsCylinder`; the extra
argument is the checkerboard phase, not an invented sign for each component. -/
def IsCylinder (F : Ω → ℂ) : Prop :=
  ∃ s : Finset (Axis × Lattice),
    ∃ g : ({q // q ∈ s} → ℤ) → Phase → ℂ,
      ∀ x, F x = g (fun q => arrow q.1.1 x.1 q.1.2) x.2

lemma IsCylinder.measurable {F : Ω → ℂ} (hF : IsCylinder F) : Measurable F := by
  rcases hF with ⟨s, g, hF⟩
  rw [show F = (fun x => g (fun q => arrow q.1.1 x.1 q.1.2) x.2) from funext hF]
  exact (Measurable.of_discrete : Measurable
      (fun q : ({q // q ∈ s} → ℤ) × Phase => g q.1 q.2)).comp
    ((measurable_pi_lambda _ (fun q : {q // q ∈ s} =>
      (measurable_arrow q.1.1 q.1.2).comp measurable_fst)).prodMk measurable_snd)

/-- A bounded finite observable is in every `Lᵖ` of the augmented law. -/
structure BoundedCylinder where
  toFun : Ω → ℂ
  cylinder : IsCylinder toFun
  bound : ℝ
  norm_le : ∀ x, ‖toFun x‖ ≤ bound

lemma BoundedCylinder.memLp (D : StationaryModel) (F : BoundedCylinder)
    (p : ℝ≥0∞) : MemLp F.toFun p (law D) :=
  MemLp.of_bound F.cylinder.measurable.aestronglyMeasurable F.bound
    (ae_of_all _ F.norm_le)

/-- Include a bounded finite observable in any desired `Lᵖ` space. -/
noncomputable def BoundedCylinder.toLp (D : StationaryModel) (F : BoundedCylinder)
    (p : ℝ≥0∞) : Lp ℂ p (law D) := (F.memLp D p).toLp F.toFun

lemma BoundedCylinder.coeFn_toLp (D : StationaryModel) (F : BoundedCylinder)
    (p : ℝ≥0∞) : F.toLp D p =ᵐ[law D] F.toFun :=
  MemLp.coeFn_toLp _

/-- Composition with the actual augmented translation, on every `Lᵖ`. -/
noncomputable def translateLp (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z : Lattice) : Lp ℂ p (law D) →ₗᵢ[ℂ] Lp ℂ p (law D) :=
  Lp.compMeasurePreservingₗᵢ ℂ (augTranslate z) (measurePreserving_augTranslate D z)

lemma coeFn_translateLp (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z : Lattice) (v : Lp ℂ p (law D)) :
    translateLp D p z v =ᵐ[law D] fun x => v (augTranslate z x) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_augTranslate D z)

@[simp] lemma norm_translateLp (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z : Lattice) (v : Lp ℂ p (law D)) :
    ‖translateLp D p z v‖ = ‖v‖ :=
  Lp.norm_compMeasurePreserving v (measurePreserving_augTranslate D z)

@[simp] lemma translateLp_zero (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : Lp ℂ p (law D)) : translateLp D p 0 v = v := by
  apply Lp.ext
  filter_upwards [coeFn_translateLp D p 0 v] with x hx
  simpa using hx

/-- The induced observable isometries have the correct additive action law.
Precomposition reverses the displayed order; addition on `ℤ²` is commutative. -/
lemma translateLp_add (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z w : Lattice) (v : Lp ℂ p (law D)) :
    translateLp D p (z + w) v = translateLp D p w (translateLp D p z v) := by
  apply Lp.ext
  filter_upwards [coeFn_translateLp D p (z + w) v,
    coeFn_translateLp D p w (translateLp D p z v),
    ae_comp (measurePreserving_augTranslate D w) (coeFn_translateLp D p z v)]
    with x hzw hw hz
  rw [hzw, hw, hz, augTranslate_add]

/-- The scalar convolution coefficient acting on one observable.  In the
application to `lem:mult`, one such operator is used for each matrix entry. -/
noncomputable def convolutionOperator (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (K : Lattice → ℂ) : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) :=
  ∑' z, K z • (translateLp D p z).toContinuousLinearMap

lemma summable_convolutionOperator_terms (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {K : Lattice → ℂ} (hK : Summable K) :
    Summable (fun z => K z • (translateLp D p z).toContinuousLinearMap) := by
  apply Summable.of_norm_bounded hK.norm
  intro z
  calc
    ‖K z • (translateLp D p z).toContinuousLinearMap‖ =
        ‖K z‖ * ‖(translateLp D p z).toContinuousLinearMap‖ := norm_smul _ _
    _ ≤ ‖K z‖ * 1 := mul_le_mul_of_nonneg_left
      (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _)
    _ = ‖K z‖ := mul_one _

/-- **Deterministic `ℓ¹` transfer bound.**  The norm on the right is the actual
`ℓ¹(ℤ²)` norm of the coefficient sequence. -/
theorem norm_convolutionOperator_le (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {K : Lattice → ℂ} (hK : Summable K) :
    ‖convolutionOperator D p K‖ ≤ ∑' z, ‖K z‖ := by
  apply tsum_of_norm_bounded hK.norm.hasSum
  intro z
  calc
    ‖K z • (translateLp D p z).toContinuousLinearMap‖ =
        ‖K z‖ * ‖(translateLp D p z).toContinuousLinearMap‖ := norm_smul _ _
    _ ≤ ‖K z‖ * 1 := mul_le_mul_of_nonneg_left
      (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _)
    _ = ‖K z‖ := mul_one _

/-- Evaluation gives precisely the series `∑ K(x) ψ∘τ̂_x` occurring in
`lem:mult`, with no reversal of the kernel indices. -/
lemma convolutionOperator_apply (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K : Lattice → ℂ} (hK : Summable K) (v : Lp ℂ p (law D)) :
    convolutionOperator D p K v = ∑' z, K z • translateLp D p z v := by
  have h := summable_convolutionOperator_terms D p hK
  exact (ContinuousLinearMap.apply ℂ (Lp ℂ p (law D)) v).map_tsum h

/-- The transferred norm estimate for every individual observable. -/
theorem norm_convolutionOperator_apply_le (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {K : Lattice → ℂ} (hK : Summable K)
    (v : Lp ℂ p (law D)) :
    ‖convolutionOperator D p K v‖ ≤ (∑' z, ‖K z‖) * ‖v‖ := by
  exact (convolutionOperator D p K).le_of_opNorm_le
    (norm_convolutionOperator_le D p hK) v

end
end PhaseAugmented
end InfiniteVolume
end SquareIce
