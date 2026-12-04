/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaProtectedWholeInteriorLimitClient
import SquareIce.TorusLimit.SquareIceNativeColoringTransferM7

/-!
# Centre-indexed whole-interior proper-colouring couplings

An origin-centred proper whole-interior coupling is transported to every
lattice centre by the native translation of colourings. The transported
interior is the full biunion of arrow colour supports, and the retained
exterior process is reindexed exactly. No probability sum over arrows or
vertices is used.
-/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace SquareIce.RaySpinka.CenteredWholeInteriorCoupling

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.RaySpinka NativeCellCovariance NativeColoringCoupling
open SquareIce.RaySpinka.WholeInteriorLimit
open SquareIce.RaySpinka.WholeInteriorPower

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The colour support of all arrows in one observation box. -/
abbrev observationColorSupport (a : Lattice) (R : ℕ) : Finset Lattice :=
  (arrowObservationBox a R).biUnion arrowColorSupport

@[simp] lemma nativeColorTranslate_neg_apply (c : ProperColoring)
    (a x : Lattice) :
    (nativeColorTranslate (-a) c).1 x = c.1 (x - a) := by
  rfl

lemma mem_colorCube_zero_sub_iff (a x : Lattice) (R : ℕ) :
    x - a ∈ colorCube 0 R ↔ x ∈ colorCube a R := by
  rw [mem_colorCube, mem_colorCube]
  simp

lemma mem_colorCube_zero_add_iff (a x : Lattice) (R : ℕ) :
    x ∈ colorCube 0 R ↔ x + a ∈ colorCube a R := by
  have h := mem_colorCube_zero_sub_iff a (x + a) R
  simpa using h

/-- Retained exterior indices at centre `a`, expressed in the coordinates of
an origin-centred coupling. -/
def exteriorIndexToZero (a : Lattice) (R : ℕ)
    (x : outsideColorCube a R) : outsideColorCube 0 R where
  val := x.1 - a
  property := by
    change x.1 - a ∉ colorCube 0 R
    rw [mem_colorCube_zero_sub_iff]
    exact x.2

lemma measurable_exteriorIndexToZero_process (a : Lattice) (R : ℕ) :
    Measurable (fun (f : outsideColorCube 0 R → ZMod 3)
      (x : outsideColorCube a R) => f (exteriorIndexToZero a R x)) := by
  apply measurable_pi_lambda
  intro x
  exact measurable_pi_apply (exteriorIndexToZero a R x)

lemma measurable_exteriorColorProcess (a : Lattice) (R : ℕ) :
    Measurable (fun (z : ProperColoring × ProperColoring)
      (x : outsideColorCube a R) => z.1.1 x.1) := by
  apply measurable_pi_lambda
  intro x
  exact (measurable_pi_apply x.1).comp
    (measurable_subtype_coe.comp measurable_fst)

lemma observationColorSupport_sub_mem_zero {a x : Lattice} {R : ℕ}
    (hx : x ∈ observationColorSupport a R) :
    x - a ∈ observationColorSupport 0 R := by
  rcases Finset.mem_biUnion.mp hx with ⟨q, hq, hxq⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨(q.1, q.2 - a), ?_, ?_⟩
  · apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    exact (mem_colorCube_zero_sub_iff a q.2 R).mpr
      ((Finset.mem_product.mp hq).2)
  · simp only [arrowColorSupport, Finset.mem_insert, Finset.mem_singleton] at hxq ⊢
    rcases hxq with rfl | rfl
    · exact Or.inl rfl
    · right
      abel

lemma observationColorSupport_add_mem_center {a x : Lattice} {R : ℕ}
    (hx : x ∈ observationColorSupport 0 R) :
    x + a ∈ observationColorSupport a R := by
  rcases Finset.mem_biUnion.mp hx with ⟨q, hq, hxq⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨(q.1, q.2 + a), ?_, ?_⟩
  · apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    exact (mem_colorCube_zero_add_iff a q.2 R).mp
      ((Finset.mem_product.mp hq).2)
  · simp only [arrowColorSupport, Finset.mem_insert, Finset.mem_singleton] at hxq ⊢
    rcases hxq with rfl | rfl
    · exact Or.inl rfl
    · right
      abel

/-- The full interior disagreement event, not an arrowwise union of its
probabilities, is exactly preserved by native translation. -/
lemma preimage_properInteriorDisagreement_translate (a : Lattice) (R : ℕ) :
    (Prod.map (nativeColorTranslate (-a)) (nativeColorTranslate (-a))) ⁻¹'
      properInteriorDisagreement (observationColorSupport a R) =
    properInteriorDisagreement (observationColorSupport 0 R) := by
  ext z
  simp only [Set.mem_preimage, mem_properInteriorDisagreement_iff]
  constructor
  · rintro ⟨x, hx, hne⟩
    refine ⟨x - a, observationColorSupport_sub_mem_zero hx, hne⟩
  · rintro ⟨x, hx, hne⟩
    refine ⟨x + a, observationColorSupport_add_mem_center hx, ?_⟩
    simpa using hne

/-- Transport an origin-centred whole-interior coupling to centre `a`. Both
marginals use precisely the supplied native-translation invariance. -/
def ProperInteriorExteriorCoupling.translateZeroTo
    {μ : ProbabilityMeasure ProperColoring} {Rext R : ℕ} {ε : ℝ}
    (a : Lattice)
    (htrans : MeasurePreserving (nativeColorTranslate (-a)) μ μ)
    (c : ProperInteriorExteriorCoupling μ
      (outsideColorCube 0 (Rext - 1)) (observationColorSupport 0 R) ε) :
    ProperInteriorExteriorCoupling μ
      (outsideColorCube a (Rext - 1)) (observationColorSupport a R) ε where
  law := c.law.map (htrans.1.prodMap htrans.1).aemeasurable
  map_fst := by
    change Measure.map Prod.fst
      (Measure.map (Prod.map (nativeColorTranslate (-a))
        (nativeColorTranslate (-a))) (c.law : Measure _)) = μ
    rw [Measure.map_map measurable_fst (htrans.1.prodMap htrans.1)]
    change Measure.map (nativeColorTranslate (-a) ∘ Prod.fst)
      (c.law : Measure (ProperColoring × ProperColoring)) = μ
    rw [← Measure.map_map htrans.1 measurable_fst, c.map_fst, htrans.map_eq]
  map_snd := by
    change Measure.map Prod.snd
      (Measure.map (Prod.map (nativeColorTranslate (-a))
        (nativeColorTranslate (-a))) (c.law : Measure _)) = μ
    rw [Measure.map_map measurable_snd (htrans.1.prodMap htrans.1)]
    change Measure.map (nativeColorTranslate (-a) ∘ Prod.snd)
      (c.law : Measure (ProperColoring × ProperColoring)) = μ
    rw [← Measure.map_map htrans.1 measurable_snd, c.map_snd, htrans.map_eq]
  independent := by
    let T := Prod.map (nativeColorTranslate (-a)) (nativeColorTranslate (-a))
    let u := fun (f : outsideColorCube 0 (Rext - 1) → ZMod 3)
      (x : outsideColorCube a (Rext - 1)) =>
        f (exteriorIndexToZero a (Rext - 1) x)
    apply LimitCoupling.indepFun_map_of_comp
      (T := T)
      (X := fun (z : ProperColoring × ProperColoring)
        (x : outsideColorCube 0 (Rext - 1)) => z.1.1 x.1)
      (Y := Prod.snd)
      (X' := fun (z : ProperColoring × ProperColoring)
        (x : outsideColorCube a (Rext - 1)) => z.1.1 x.1)
      (Y' := Prod.snd) (u := u) (v := nativeColorTranslate (-a))
      (htrans.1.prodMap htrans.1)
      (measurable_exteriorIndexToZero_process a (Rext - 1)) htrans.1
      (measurable_exteriorColorProcess a (Rext - 1)) measurable_snd
    · funext z
      funext x
      change z.1.1 (x.1 - a) = (nativeColorTranslate (-a) z.1).1 x.1
      rw [nativeColorTranslate_neg_apply]
    · funext z
      rcases z with ⟨x, y⟩
      simp only [Function.comp_apply, T, Prod.map_apply]
    · exact c.independent
  disagreement_le := by
    change (Measure.map (Prod.map (nativeColorTranslate (-a))
      (nativeColorTranslate (-a))) (c.law : Measure _)).real
      (properInteriorDisagreement (observationColorSupport a R)) ≤ ε
    rw [map_measureReal_apply (htrans.1.prodMap htrans.1)
      (isClopen_properInteriorDisagreement _).1.measurableSet,
      preimage_properInteriorDisagreement_translate]
    exact c.disagreement_le

/-- The centre-indexed family required by the normalized contiguous-cell
covariance theorem, transported from one genuine origin coupling. -/
def centeredFamily
    (μ : ProbabilityMeasure ProperColoring) (Rext R : ℕ) (ε : ℝ)
    (htrans : ∀ a : Lattice,
      MeasurePreserving (nativeColorTranslate (-a)) μ μ)
    (c₀ : ProperInteriorExteriorCoupling μ
      (outsideColorCube 0 (Rext - 1)) (observationColorSupport 0 R) ε) :
    ∀ a : Lattice, ProperInteriorExteriorCoupling μ
      (outsideColorCube a (Rext - 1)) (observationColorSupport a R) ε :=
  fun a => ProperInteriorExteriorCoupling.translateZeroTo a (htrans a) c₀

/-- Balanced full-plane colourings supply the translation invariance without
an additional hypothesis. -/
def balancedCenteredFamily
    (E : E1.BalancedPlaneLimit) (Rext R : ℕ) (ε : ℝ)
    (c₀ : ProperInteriorExteriorCoupling (shiftedColoringLaw E.law)
      (outsideColorCube 0 (Rext - 1)) (observationColorSupport 0 R) ε) :
    ∀ a : Lattice, ProperInteriorExteriorCoupling (shiftedColoringLaw E.law)
      (outsideColorCube a (Rext - 1)) (observationColorSupport a R) ε :=
  centeredFamily (shiftedColoringLaw E.law) Rext R ε
    (fun a => E1.measurePreserving_balanced_nativeColorTranslate E (-a)) c₀

end

end SquareIce.RaySpinka.CenteredWholeInteriorCoupling
