import Mathlib.Topology.Instances.ZMod
import SquareIce.TorusLimit.HeightCylinderIdentification
import SquareIce.HeightColoring
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Full-plane proper colourings as square ice with an independent colour shift

This module gives the exact measurable dictionary between proper three-colourings
of the square lattice and a zero-anchored square-ice height together with one
additional colour. The extra coordinate is the colour at the origin; the
anchored height is the explicit finite-path lift of the centred colouring.

No one of the torus, balanced, zero-winding, or Ray--Spinka limiting laws is
asserted to be another one. Measure-theoretic consequences requiring such an
identification are stated separately below.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Proper three-colourings on the full square lattice, with the induced
cylinder topology and measurable space. -/
abbrev ProperColoring := {c : Lattice → ZMod 3 // IsProperColoring c}

/-- The proper colouring obtained by adding one global colour. -/
def shiftProperColoring (c : ProperColoring) (s : ZMod 3) : ProperColoring where
  val v := c.1 v + s
  property v := by
    constructor
    · intro h
      exact (c.2 v).1 (add_right_cancel h)
    · intro h
      exact (c.2 v).2 (add_right_cancel h)

/-- The zero-anchored proper colouring determined by an ice environment. -/
def iceColoring (ω : Environment) : ProperColoring where
  val v := (normalizedHeightField ω v : ZMod 3)
  property := environment_normalizedHeight_isProperColoring ω

/-- The native square-ice colouring with an additional global colour shift. -/
def shiftedIceColoring (p : Environment × ZMod 3) : ProperColoring :=
  shiftProperColoring (iceColoring p.1) p.2

/-- Subtract the colour at the origin. -/
def centeredColoring (c : ProperColoring) : ProperColoring :=
  shiftProperColoring c (-c.1 0)

/-- The unique zero-anchored integer height lift of a proper colouring after
subtracting its colour at the origin. This is an explicit finite path sum. -/
def disintegratedHeight (c : ProperColoring) : NormalizedHeight where
  val := lift (centeredColoring c).1 0
  property := by
    refine ⟨lift_origin _ _, ?_⟩
    exact (isHeight_iff_oneLipschitz _).mp
      (lift_isHeight _ (centeredColoring c).2 0)

/-- The reconstructed ice environment of a proper colouring. -/
def environmentOfColoring (c : ProperColoring) : Environment :=
  environmentHeightEquiv.symm (disintegratedHeight c)

lemma disintegratedHeight_cast (c : ProperColoring) (v : Lattice) :
    ((disintegratedHeight c).1 v : ZMod 3) = c.1 v - c.1 0 := by
  have h := lift_color (centeredColoring c).1 (centeredColoring c).2 0
    (by
      change (0 : ZMod 3) = (centeredColoring c).1 0
      simp [centeredColoring, shiftProperColoring]) v
  change (((lift (centeredColoring c).1 0 v : ℤ) : ZMod 3)) = c.1 v - c.1 0
  simpa [centeredColoring, shiftProperColoring, sub_eq_add_neg] using h

lemma normalizedHeight_environmentOfColoring (c : ProperColoring) (v : Lattice) :
    normalizedHeight (environmentOfColoring c) v = (disintegratedHeight c).1 v := by
  have h := congrArg (fun h : NormalizedHeight => h.1 v)
    (environmentHeightEquiv.right_inv (disintegratedHeight c))
  exact h

lemma disintegratedHeight_shiftedIceColoring (p : Environment × ZMod 3) :
    disintegratedHeight (shiftedIceColoring p) = environmentHeightEquiv p.1 := by
  apply Subtype.ext
  apply height_ext_of_mod_three
  · exact (isHeight_iff_oneLipschitz _).mpr (disintegratedHeight _).2.2
  · exact (isHeight_iff_oneLipschitz _).mpr (normalizedHeight_oneLipschitz p.1)
  · intro v
    rw [disintegratedHeight_cast]
    simp [shiftedIceColoring, shiftProperColoring, iceColoring,
      normalizedHeightField, sub_eq_add_neg, add_assoc]
    rfl
  · exact (disintegratedHeight _).2.1.trans (normalizedHeight_zero p.1).symm

lemma environmentOfColoring_shiftedIceColoring (p : Environment × ZMod 3) :
    environmentOfColoring (shiftedIceColoring p) = p.1 := by
  rw [environmentOfColoring, disintegratedHeight_shiftedIceColoring]
  exact environmentHeightEquiv.symm_apply_apply p.1

/-- The exact deterministic dictionary. -/
def coloringIceEquiv : (Environment × ZMod 3) ≃ ProperColoring where
  toFun := shiftedIceColoring
  invFun c := (environmentOfColoring c, c.1 0)
  left_inv p := by
    apply Prod.ext
    · exact environmentOfColoring_shiftedIceColoring p
    · simp [shiftedIceColoring, shiftProperColoring, iceColoring,
        normalizedHeightField]
  right_inv c := by
    apply Subtype.ext
    funext v
    change (normalizedHeight (environmentOfColoring c) v : ZMod 3) + c.1 0 = c.1 v
    rw [normalizedHeight_environmentOfColoring, disintegratedHeight_cast]
    exact sub_add_cancel _ _

private lemma measurable_zmod_add_comp {α : Type*} [MeasurableSpace α]
    {a b : α → ZMod 3} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => a x + b x) :=
  (Measurable.of_discrete : Measurable (fun p : ZMod 3 × ZMod 3 => p.1 + p.2)).comp
    (ha.prodMk hb)

lemma measurable_shiftProperColoring :
    Measurable (fun q : ProperColoring × ZMod 3 => shiftProperColoring q.1 q.2) := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro v
  exact measurable_zmod_add_comp
    (((measurable_pi_apply v).comp measurable_subtype_coe).comp measurable_fst)
    measurable_snd

lemma measurable_iceColoring : Measurable iceColoring := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro v
  exact (continuous_of_discreteTopology :
    Continuous (fun z : ℤ => (z : ZMod 3))).measurable.comp
      ((measurable_pi_apply v).comp measurable_normalizedHeightField)

lemma measurable_shiftedIceColoring : Measurable shiftedIceColoring :=
  measurable_shiftProperColoring.comp
    ((measurable_iceColoring.comp measurable_fst).prodMk measurable_snd)

lemma measurable_centeredColoring : Measurable centeredColoring := by
  unfold centeredColoring
  exact measurable_shiftProperColoring.comp (measurable_id.prodMk
    ((((measurable_pi_apply 0).comp measurable_subtype_coe).neg)))

private lemma measurable_colorIncrement_comp {α : Type*} [MeasurableSpace α]
    {a b : α → ZMod 3} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => colorIncrement (a x) (b x)) :=
  (Measurable.of_discrete :
    Measurable (fun p : ZMod 3 × ZMod 3 => colorIncrement p.1 p.2)).comp
      (ha.prodMk hb)

private lemma measurable_centered_eval (v : Lattice) :
    Measurable (fun c : ProperColoring => (centeredColoring c).1 v) :=
  ((measurable_pi_apply v).comp measurable_subtype_coe).comp
    measurable_centeredColoring

private lemma measurable_centered_eastStep (v : Lattice) :
    Measurable (fun c : ProperColoring => eastStep (centeredColoring c).1 v) := by
  exact measurable_colorIncrement_comp (measurable_centered_eval v)
    (measurable_centered_eval (east v))

private lemma measurable_centered_northStep (v : Lattice) :
    Measurable (fun c : ProperColoring => northStep (centeredColoring c).1 v) := by
  exact measurable_colorIncrement_comp (measurable_centered_eval v)
    (measurable_centered_eval (north v))

private lemma measurable_natLineSum_family {α : Type*} [MeasurableSpace α]
    (a : ℤ → α → ℤ) (ha : ∀ z, Measurable (a z)) (n : ℕ) :
    Measurable (fun x => natLineSum (fun z => a z x) n) := by
  induction n with
  | zero => simpa [natLineSum] using (measurable_const : Measurable (fun _ : α => (0 : ℤ)))
  | succ n ih =>
      change Measurable ((fun x => natLineSum (fun z => a z x) n) + a (n : ℤ))
      exact ih.add (ha n)

private lemma measurable_primitive_family {α : Type*} [MeasurableSpace α]
    (a : ℤ → α → ℤ) (ha : ∀ z, Measurable (a z)) (z : ℤ) :
    Measurable (fun x => primitive (fun k => a k x) z) := by
  cases z with
  | ofNat n => exact measurable_natLineSum_family a ha n
  | negSucc n =>
      exact (measurable_natLineSum_family
        (fun k x => a (-k - 1) x) (fun k => ha (-k - 1)) (n + 1)).neg

lemma measurable_disintegratedHeight_apply (v : Lattice) :
    Measurable (fun c : ProperColoring => (disintegratedHeight c).1 v) := by
  change Measurable (fun c : ProperColoring =>
    0 + primitive (fun x => eastStep (centeredColoring c).1 (x, 0)) v.1 +
      primitive (fun y => northStep (centeredColoring c).1 (v.1, y)) v.2)
  exact (measurable_const.add (measurable_primitive_family
    (fun x c => eastStep (centeredColoring c).1 (x, 0))
    (fun x => measurable_centered_eastStep (x, 0)) v.1)).add
      (measurable_primitive_family
        (fun y c => northStep (centeredColoring c).1 (v.1, y))
        (fun y => measurable_centered_northStep (v.1, y)) v.2)

private lemma measurable_reconstructedHeight_eval (v : Lattice) :
    Measurable (fun c : ProperColoring => normalizedHeight (environmentOfColoring c) v) := by
  simp only [normalizedHeight_environmentOfColoring]
  exact measurable_disintegratedHeight_apply v

lemma measurable_environmentOfColoring : Measurable environmentOfColoring := by
  apply InfiniteVolume.measurable_toEnvironment
  intro i x
  fin_cases i
  · change Measurable (fun c : ProperColoring => arrow 0 (environmentOfColoring c) x)
    have heq : (fun c : ProperColoring => arrow 0 (environmentOfColoring c) x) =
        (fun c => normalizedHeight (environmentOfColoring c) x -
          normalizedHeight (environmentOfColoring c) (x - (0, 1))) := by
      funext c
      exact (normalizedHeight_rep (environmentOfColoring c) x).1
    rw [heq]
    exact (measurable_reconstructedHeight_eval x).sub
      (measurable_reconstructedHeight_eval (x - (0, 1)))
  · change Measurable (fun c : ProperColoring => arrow 1 (environmentOfColoring c) x)
    have heq : (fun c : ProperColoring => arrow 1 (environmentOfColoring c) x) =
        (fun c => normalizedHeight (environmentOfColoring c) (x - (1, 0)) -
          normalizedHeight (environmentOfColoring c) x) := by
      funext c
      exact (normalizedHeight_rep (environmentOfColoring c) x).2
    rw [heq]
    exact (measurable_reconstructedHeight_eval (x - (1, 0))).sub
      (measurable_reconstructedHeight_eval x)

/-- The deterministic dictionary respects both product-cylinder sigma-algebras. -/
def coloringIceMeasurableEquiv : (Environment × ZMod 3) ≃ᵐ ProperColoring where
  toEquiv := coloringIceEquiv
  measurable_toFun := measurable_shiftedIceColoring
  measurable_invFun := by
    exact measurable_environmentOfColoring.prodMk
      ((measurable_pi_apply 0).comp measurable_subtype_coe)

end

end SquareIce.TorusLimit.M7
