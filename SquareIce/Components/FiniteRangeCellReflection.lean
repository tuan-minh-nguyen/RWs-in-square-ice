import SquareIce.Components.ActualBandReflection
import SquareIce.Analysis.FiniteCell.GridReflection
import SquareIce.Components.ActualBandRealization
import SquareIce.Components.PhaseSwitchedActualBand

/-!
# Finite-range realization and actual band reflection on offset cells

The horizontal face coordinate satisfies `r(i)+i+1=N`, so the offset transforms
as `θ ↦ 1-θ`.  All response statements use the literal component-band cell
`data, with no nonzero finite-range realization hypothesis.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce.CelisoReflection

open InfiniteVolume _root_.SquareIce.ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open GridReflection
open FiniteCell.CelisoCorner

noncomputable section

local instance cellReflectionNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance cellReflectionNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

/-- Horizontal reflection of a grid offset, including the face-index shift. -/
def reflectOffset (U : Rect) (θ : GridOffset U) : GridOffset U := (1 - θ.1, θ.2)

/-- Joint environment/offset reflection. -/
def reflectJoint (U : Rect) : Environment × GridOffset U → Environment × GridOffset U
  | (ω, θ) => (reflectEnvironment ω, reflectOffset U θ)

@[simp] lemma reflectPoint_add (x z : Lattice) :
    reflectPoint x + reflectPoint z = reflectPoint (x + z) := by
  apply Prod.ext <;> simp [reflectPoint] <;> abel

@[simp] lemma reflectPoint_add_reflect (x z : Lattice) :
    reflectPoint x + z = reflectPoint (x + reflectPoint z) := by
  apply Prod.ext <;> simp [reflectPoint] <;> abel

/-- Environment reflection reverses the horizontal translation parameter. -/
lemma reflectEnvironment_translate (z : Lattice) (ω : Environment) :
    reflectEnvironment (translate z ω) = translate (reflectPoint z) (reflectEnvironment ω) := by
  apply Environment.ext
  · funext x
    change arrow 0 (translate z ω) (reflectPoint x) =
      arrow 0 (reflectEnvironment ω) (x + reflectPoint z)
    rw [arrow_translate, arrow_reflectEnvironment_zero, reflectPoint_add_reflect]
  · funext x
    change -arrow 1 (translate z ω) (reflectPoint x + (1, 0)) =
      -arrow 1 ω (reflectPoint (x + reflectPoint z) + (1, 0))
    rw [arrow_translate]
    congr 2
    apply Prod.ext <;> simp [reflectPoint] <;> abel

@[simp] lemma reflectOffset_involutive (U : Rect) (θ : GridOffset U) :
    reflectOffset U (reflectOffset U θ) = θ := by
  rcases θ with ⟨a, b⟩
  apply Prod.ext
  · dsimp [reflectOffset]
    abel
  · rfl

/-- Offset reflection as an involutive measurable equivalence. -/
def reflectOffsetEquiv (U : Rect) : GridOffset U ≃ᵐ GridOffset U where
  toFun := reflectOffset U
  invFun := reflectOffset U
  left_inv := reflectOffset_involutive U
  right_inv := reflectOffset_involutive U
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

/-- Joint reflection as a measurable involution. -/
def reflectJointEquiv (U : Rect) :
    (Environment × GridOffset U) ≃ᵐ (Environment × GridOffset U) where
  toFun := reflectJoint U
  invFun := reflectJoint U
  left_inv a := by rcases a with ⟨ω, θ⟩; simp [reflectJoint]
  right_inv a := by rcases a with ⟨ω, θ⟩; simp [reflectJoint]
  measurable_toFun :=
    (measurable_reflectEnvironment.comp measurable_fst).prodMk
      ((measurable_of_finite (reflectOffset U)).comp measurable_snd)
  measurable_invFun :=
    (measurable_reflectEnvironment.comp measurable_fst).prodMk
      ((measurable_of_finite (reflectOffset U)).comp measurable_snd)

/-- A measurable self-equivalence preserves uniform finite counting measure. -/
lemma measurePreserving_uniform_measurableEquiv {α : Type*}
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (e : α ≃ᵐ α) :
    MeasurePreserving e (PMF.uniformOfFintype α).toMeasure
      (PMF.uniformOfFintype α).toMeasure := by
  refine ⟨e.measurable, ?_⟩
  rw [Measure.ext_iff_singleton]
  intro a
  classical
  rw [MeasurableEquiv.map_apply]
  have hs : e ⁻¹' {a} = {e.symm a} := by
    ext x
    exact e.apply_eq_iff_eq_symm_apply
  rw [hs]
  simp

/-- The transformed offset has exactly the same uniform law. -/
lemma measurePreserving_reflectOffset (U : Rect) :
    MeasurePreserving (reflectOffsetEquiv U) (offsetLaw U) (offsetLaw U) := by
  exact measurePreserving_uniform_measurableEquiv (reflectOffsetEquiv U)

/-- The joint product law is invariant when the supplied environment law is
invariant; independence is the actual product law, not an added coupling. -/
lemma measurePreserving_reflectJoint {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ) [SFinite μ] (U : Rect) :
    MeasurePreserving (reflectJointEquiv U) (μ.prod (offsetLaw U))
      (μ.prod (offsetLaw U)) := by
  change MeasurePreserving (fun a : Environment × GridOffset U =>
    (reflectEnvironment a.1, reflectOffset U a.2))
    (μ.prod (offsetLaw U)) (μ.prod (offsetLaw U))
  exact hreflect.prod (measurePreserving_reflectOffset U)

/-! ## The modular face-coordinate identity -/

lemma localCoordinate_reflect_add {N : ℕ} [NeZero N] (θ : ZMod N) (x : ℤ) :
    localCoordinate (1 - θ) (-x) + localCoordinate θ x + 1 = N := by
  let L := localCoordinate (1 - θ) (-x)
  let i := localCoordinate θ x
  have hL : (L : ZMod N) = ((-x : ℤ) : ZMod N) - (1 - θ) := by
    change (((((-x : ℤ) : ZMod N) - (1 - θ)).val : ℕ) : ZMod N) = _
    exact (ZMod.natCast_val (R := ZMod N) (((-x : ℤ) : ZMod N) - (1 - θ))).trans
      (ZMod.cast_id N (((-x : ℤ) : ZMod N) - (1 - θ)))
  have hi : (i : ZMod N) = (x : ZMod N) - θ := by
    change ((((x : ZMod N) - θ).val : ℕ) : ZMod N) = _
    exact (ZMod.natCast_val (R := ZMod N) ((x : ZMod N) - θ)).trans
      (ZMod.cast_id N ((x : ZMod N) - θ))
  have hc : ((L + i + 1 : ℕ) : ZMod N) = 0 := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, hL, hi]
    simp only [Int.cast_neg]
    abel
  have hd : N ∣ L + i + 1 := (ZMod.natCast_eq_zero_iff _ _).mp hc
  obtain ⟨k, hk⟩ := hd
  have hN : 0 < N := NeZero.pos N
  have hLlt : L < N := localCoordinate_lt _ _
  have hilt : i < N := localCoordinate_lt _ _
  have hkpos : 0 < k := by
    by_contra hn
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hn
    subst k
    simp at hk
  have hklt : k < 2 := by
    apply (Nat.mul_lt_mul_left hN).mp
    rw [← hk]
    dsimp [L, i] at *
    omega
  have hk1 : k = 1 := by omega
  subst k
  change L + i + 1 = N
  simpa only [mul_one] using hk

lemma localFaceCoordinate_reflect {N : ℕ} [NeZero N] (θ : ZMod N) (x : ℤ) :
    localFaceCoordinate (1 - θ) (-x) = (localFaceCoordinate θ x).rev := by
  apply Fin.ext
  rw [Fin.val_rev]
  have h := localCoordinate_reflect_add θ x
  change localCoordinate (1 - θ) (-x) = N - (localCoordinate θ x + 1)
  omega

/-- Exact reflected southwest cell anchor. -/
lemma cellAnchor_reflect (U : Rect) (θ : GridOffset U) (x : Lattice) :
    cellAnchor U (reflectOffset U θ) (reflectPoint x) =
      reflectPoint (cellAnchor U θ x) - ((U.m - 1 : ℕ) : ℤ) • (1, 0) := by
  apply Prod.ext
  · dsimp [cellAnchor, reflectPoint, reflectOffset]
    have h := localCoordinate_reflect_add θ.1 x.1
    have hm := U.hm
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.fst_add,
      Prod.fst_sub, Int.ofNat_sub (Nat.one_le_iff_ne_zero.mpr U.hm.ne')]
    omega
  · simp [cellAnchor, reflectPoint, reflectOffset]

/-- A global face field and its reflected cell restriction. -/
lemma cellFaceData_reflect (U : Rect) (θ : GridOffset U) (x : Lattice)
    (H : Lattice → ℝ) :
    cellFaceData U (reflectOffset U θ) (reflectPoint x)
        (fun y => H (reflectPoint y)) =
      reflectFaceHeight U (cellFaceData U θ x H) := by
  funext f
  change H (reflectPoint (cellAnchor U (reflectOffset U θ) (reflectPoint x) +
    ((f.1.val : ℤ), (f.2.val : ℤ)))) =
    H (cellAnchor U θ x + (((f.1.rev).val : ℤ), (f.2.val : ℤ)))
  congr 1
  rw [cellAnchor_reflect]
  have hf := Fin.val_rev f.1
  have hflt := f.1.isLt
  apply Prod.ext
  · simp [reflectPoint]
    omega
  · simp [reflectPoint]

/-! ## Finite-range fields and realizations -/

/-- Reflection of whole face functions. -/
def reflectFaceFunction (H : Lattice → ℝ) : Lattice → ℝ := fun x => H (reflectPoint x)

/-- The reflected bounded finite-range covariant face field. -/
def reflectFiniteRangeFaceField (G : FiniteRangeFaceField) : FiniteRangeFaceField where
  data :=
    { toFun := fun ω => reflectFaceFunction (G.data.toFun (reflectEnvironment ω))
      measurable_toFun := by
        apply measurable_pi_lambda
        intro x
        exact ((measurable_pi_apply (reflectPoint x)).comp G.data.measurable_toFun).comp
          measurable_reflectEnvironment
      finite_range := by
        apply (G.data.finite_range.image reflectFaceFunction).subset
        rintro H ⟨ω, rfl⟩
        exact ⟨G.data.toFun (reflectEnvironment ω), ⟨reflectEnvironment ω, rfl⟩, rfl⟩ }
  covariant z ω x := by
    change G.data.toFun (reflectEnvironment (translate z ω)) (reflectPoint x) =
      G.data.toFun (reflectEnvironment ω) (reflectPoint (x + z))
    rw [reflectEnvironment_translate, G.covariant, reflectPoint_add]

/-- Reflection transports an actual finite-range realization to the accepted
reflected band, with exactly the same scale and no new finiteness premise. -/
def reflectRealization {ι : Type*} {B : ActualBandData ι}
    (R : SameScaleFiniteRangeRealization B) :
    SameScaleFiniteRangeRealization (ComponentBandBridge.ActualBandData.reflect B) where
  field := reflectFiniteRangeFaceField R.field
  value_eq ω x := by
    change R.field.data.toFun (reflectEnvironment ω) (reflectPoint x) =
      (ComponentBandBridge.ActualBandData.reflect B).value x ω
    rw [R.value_eq, ComponentBandBridge.ActualBandData.value_reflect]

/-- Local actual-band data identify exactly with the reflected cell data. -/
lemma bandCellFaceData_reflect {ι : Type*} (B : ActualBandData ι)
    (U : Rect) (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    CelisoSignSymmetry.bandCellFaceData
        (ComponentBandBridge.ActualBandData.reflect B) U
        (reflectOffset U θ) (reflectPoint x) ω =
      reflectFaceHeight U
        (CelisoSignSymmetry.bandCellFaceData B U θ x (reflectEnvironment ω)) := by
  unfold CelisoSignSymmetry.bandCellFaceData
  have hfun : (fun y => (ComponentBandBridge.ActualBandData.reflect B).value y ω) =
      (fun y => B.value (reflectPoint y) (reflectEnvironment ω)) := by
    funext y
    exact ComponentBandBridge.ActualBandData.value_reflect B y ω
  rw [hfun]
  exact cellFaceData_reflect U θ x (fun y => B.value y (reflectEnvironment ω))

/-- The finite-range field version of the same local identification. -/
lemma fieldCellFaceData_reflect (G : FiniteRangeFaceField)
    (U : Rect) (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    fieldCellFaceData (reflectFiniteRangeFaceField G) U
        (reflectEnvironment ω, reflectOffset U θ) (reflectPoint x) =
      reflectFaceHeight U (fieldCellFaceData G U (ω, θ) x) := by
  unfold fieldCellFaceData
  change cellFaceData U (reflectOffset U θ) (reflectPoint x)
      ((reflectFiniteRangeFaceField G).data.toFun (reflectEnvironment ω)) =
    reflectFaceHeight U (cellFaceData U θ x (G.data.toFun ω))
  simp only [reflectFiniteRangeFaceField, reflectFaceFunction,
    reflectEnvironment_involutive]
  exact cellFaceData_reflect U θ x (G.data.toFun ω)

end
end SquareIce.CelisoReflection
