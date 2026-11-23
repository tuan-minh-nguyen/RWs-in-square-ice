import SquareIce.InfiniteVolume.LocalOperators

/-!
# Independent auxiliary randomness and the arrow-only subspace

Let `ν` be any probability law on an auxiliary measurable space.  The enlarged
law is `π ⊗ ν`; translations and jump rates depend only on the ice environment.
The image of `L²(π)` under composition with the first projection is therefore
an invariant arrow-only subspace, with no additional sign variables invented.
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace SquareIce
namespace InfiniteVolume
namespace Auxiliary

variable (D : StationaryModel) {α : Type*} [MeasurableSpace α]
  (ν : Measure α) [IsProbabilityMeasure ν]

abbrev Ω (α : Type*) := Environment × α
noncomputable abbrev π := D.π.prod ν
noncomputable abbrev H := Lp ℂ 2 (π D ν)

instance : IsProbabilityMeasure (π D ν) := inferInstance

/-- Auxiliary variables are unchanged by a spatial translation. -/
def augTranslate (z : Lattice) : Ω α → Ω α :=
  fun x => (translate z x.1, x.2)

lemma measurable_augTranslate (z : Lattice) : Measurable (augTranslate (α := α) z) :=
  ((measurable_translate z).comp measurable_fst).prodMk measurable_snd

lemma measurePreserving_fst : MeasurePreserving (Prod.fst : Ω α → Environment) (π D ν) D.π :=
  MeasureTheory.measurePreserving_fst

lemma measurePreserving_augTranslate (z : Lattice) :
    MeasurePreserving (augTranslate (α := α) z) (π D ν) (π D ν) := by
  change MeasurePreserving (Prod.map (translate z) id) (D.π.prod ν) (D.π.prod ν)
  exact (D.stationary z).prod (MeasurePreserving.id ν)

/-- The arrow-only inclusion, valid in every `Lᵖ`, in particular in `L²` and
`L∞`.  It is an isometry, not a representative-wise assertion. -/
noncomputable def arrowOnly (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p D.π →ₗᵢ[ℂ] Lp ℂ p (π D ν) :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.fst (measurePreserving_fst D ν)

/-- The arrow-only inclusion as a continuous linear map. -/
noncomputable def arrowOnlyL (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p D.π →L[ℂ] Lp ℂ p (π D ν) :=
  (arrowOnly D ν p).toContinuousLinearMap

lemma coeFn_arrowOnly (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p D.π) :
    arrowOnlyL D ν p v =ᵐ[π D ν] fun x => v x.1 :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_fst D ν)

@[simp] lemma norm_arrowOnly (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p D.π) :
    ‖arrowOnlyL D ν p v‖ = ‖v‖ :=
  Lp.norm_compMeasurePreserving v (measurePreserving_fst D ν)

/-- Transport an almost-everywhere property through a measure-preserving map. -/
lemma ae_comp {β : Type*} [MeasurableSpace β] {μ : Measure (Ω α)}
    {μ' : Measure β} {f : Ω α → β} (hf : MeasurePreserving f μ μ')
    {P : β → Prop} (h : ∀ᵐ y ∂μ', P y) : ∀ᵐ x ∂μ, P (f x) :=
  hf.quasiMeasurePreserving.tendsto_ae.eventually h

/-- Enlarged translation on the complete augmented Hilbert space. -/
noncomputable def augTranslateL (z : Lattice) : H D ν →L[ℂ] H D ν :=
  (Lp.compMeasurePreservingₗᵢ ℂ (augTranslate (α := α) z)
    (measurePreserving_augTranslate D ν z)).toContinuousLinearMap

lemma coeFn_augTranslateL (z : Lattice) (v : H D ν) :
    augTranslateL D ν z v =ᵐ[π D ν] fun x => v (augTranslate z x) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_augTranslate D ν z)

/-- Translations preserve the arrow-only subspace and intertwine exactly with
the base translation operators. -/
theorem augTranslateL_arrowOnly (z : Lattice) (v : D.H) :
    augTranslateL D ν z (arrowOnlyL D ν 2 v) =
      arrowOnlyL D ν 2 (D.translateL z v) := by
  apply Lp.ext
  filter_upwards [coeFn_augTranslateL D ν z (arrowOnlyL D ν 2 v),
    ae_comp (measurePreserving_augTranslate D ν z)
      (coeFn_arrowOnly D ν 2 v),
    coeFn_arrowOnly D ν 2 (D.translateL z v),
    ae_comp (measurePreserving_fst D ν) (D.coeFn_translateL z v)] with x hleft hcomp hright hbase
  change augTranslateL D ν z (arrowOnlyL D ν 2 v) x =
    arrowOnlyL D ν 2 (D.translateL z v) x
  rw [hleft, hcomp, hright, hbase]
  rfl

/-- Generic bounded multiplication on the augmented space. -/
noncomputable def auxMulLinear (a : Lp ℂ ∞ (π D ν)) : H D ν →ₗ[ℂ] H D ν where
  toFun f := a • f
  map_add' := Lp.add_smul a
  map_smul' c f := (Lp.smul_comm c a f).symm

noncomputable def auxMulL (a : Lp ℂ ∞ (π D ν)) : H D ν →L[ℂ] H D ν :=
  (auxMulLinear D ν a).mkContinuous ‖a‖ (fun f => Lp.norm_smul_le a f)

omit [IsProbabilityMeasure ν] in
lemma coeFn_auxMulL (a : Lp ℂ ∞ (π D ν)) (v : H D ν) :
    auxMulL D ν a v =ᵐ[π D ν] fun x => a x * v x := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) a v] with x hx
  simpa only [auxMulL, auxMulLinear, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply', smul_eq_mul] using hx

/-- Multiplication by an arrow-only bounded coefficient preserves the
arrow-only subspace. -/
theorem auxMulL_arrowOnly (a : Lp ℂ ∞ D.π) (v : D.H) :
    auxMulL D ν (arrowOnlyL D ν ∞ a) (arrowOnlyL D ν 2 v) =
      arrowOnlyL D ν 2 (D.mulL a v) := by
  apply Lp.ext
  filter_upwards [coeFn_auxMulL D ν (arrowOnlyL D ν ∞ a) (arrowOnlyL D ν 2 v),
    coeFn_arrowOnly D ν ∞ a, coeFn_arrowOnly D ν 2 v,
    coeFn_arrowOnly D ν 2 (D.mulL a v),
    ae_comp (measurePreserving_fst D ν) (D.coeFn_mulL a v)] with x hmul ha hv hright hbase
  change auxMulL D ν (arrowOnlyL D ν ∞ a) (arrowOnlyL D ν 2 v) x =
    arrowOnlyL D ν 2 (D.mulL a v) x
  rw [hmul, ha, hv, hright, hbase]

/-- Actual forward operator on the enlarged space. -/
noncomputable def augB (i : Axis) : H D ν →L[ℂ] H D ν :=
  (auxMulL D ν (arrowOnlyL D ν ∞ (D.forwardMultiplier i))).comp
    (augTranslateL D ν (step i))

/-- Actual backward operator on the enlarged space. -/
noncomputable def augC (i : Axis) : H D ν →L[ℂ] H D ν :=
  (auxMulL D ν (arrowOnlyL D ν ∞ (D.backwardMultiplier i))).comp
    (augTranslateL D ν (-step i))

/-- The enlarged generator uses exactly the original arrow rates. -/
noncomputable def augG : H D ν →L[ℂ] H D ν :=
  ∑ i : Axis,
    ((augB D ν i - auxMulL D ν (arrowOnlyL D ν ∞ (D.forwardMultiplier i))) +
      (augC D ν i - auxMulL D ν (arrowOnlyL D ν ∞ (D.backwardMultiplier i))))

theorem augB_arrowOnly (i : Axis) (v : D.H) :
    augB D ν i (arrowOnlyL D ν 2 v) = arrowOnlyL D ν 2 (D.B i v) := by
  change auxMulL D ν (arrowOnlyL D ν ∞ (D.forwardMultiplier i))
      (augTranslateL D ν (step i) (arrowOnlyL D ν 2 v)) = _
  rw [augTranslateL_arrowOnly, auxMulL_arrowOnly]
  rfl

theorem augC_arrowOnly (i : Axis) (v : D.H) :
    augC D ν i (arrowOnlyL D ν 2 v) = arrowOnlyL D ν 2 (D.C i v) := by
  change auxMulL D ν (arrowOnlyL D ν ∞ (D.backwardMultiplier i))
      (augTranslateL D ν (-step i) (arrowOnlyL D ν 2 v)) = _
  rw [augTranslateL_arrowOnly, auxMulL_arrowOnly]
  rfl

/-- The arrow-only subspace is invariant under the full enlarged generator. -/
theorem augG_arrowOnly (v : D.H) :
    augG D ν (arrowOnlyL D ν 2 v) = arrowOnlyL D ν 2 (D.G v) := by
  unfold augG StationaryModel.G
  simp only [sum_apply, map_sum,
    add_apply, sub_apply,
    map_add, map_sub]
  apply Finset.sum_congr rfl
  intro i hi
  rw [augB_arrowOnly, augC_arrowOnly, auxMulL_arrowOnly, auxMulL_arrowOnly]

end Auxiliary
end InfiniteVolume
end SquareIce
