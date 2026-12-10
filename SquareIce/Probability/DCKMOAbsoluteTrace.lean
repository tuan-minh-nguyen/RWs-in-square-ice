import SquareIce.Probability.DCKMOBoundaryTraceLaw

/-!
# Comparison after observing absolute heights

Fix a finite signed height law and observe the absolute heights on a set
of faces. The conditional absolute laws retain the same component weights.
The supports for two ordered observations are closed under the required
meet and join. This proves the conditional comparison used in DCKMO
Proposition 2.4 and Lemma 3.7.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Set MeasureTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.AbsoluteCrossingSelection
open SquareIce.RaySpinka.SignedCrossingSign

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- The absolute profiles agreeing with the observation on the specified faces. -/
def absoluteTraceEvent {D : Set Lattice} (C : PlanarBoundaryData D) (B : Set D)
    (ζ : AbsoluteHom C) : Set (AbsoluteHom C) :=
  {x | ∀ v ∈ B, x.1.1 v = ζ.1.1 v}

private theorem sum_subtype_mul_eventIndicator {α : Type*} [Fintype α] (A B : Set α)
    [Fintype B] (w : α → ℝ) :
    (∑ x : B, w x.1 * eventIndicator A x.1) = ∑ x : α, w x * eventIndicator (B ∩ A) x := by
  classical
  calc
    _ = ∑ x ∈ Finset.univ.filter (· ∈ B), w x * eventIndicator A x :=
      (Finset.sum_subtype _ (by simp) _).symm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ B <;> simp [eventIndicator, hx]

private theorem conditionalWeight_eq_subtype {α : Type*} [Fintype α] (w : α → ℝ)
    (hZ : 0 < ∑ x, w x) (A B : Set α) [Fintype B] :
    weightedProbability w (B ∩ A) / weightedProbability w B =
      (∑ x : B, w x.1 * eventIndicator A x.1) / ∑ x : B, w x.1 := by
  have h := sum_subtype_mul_eventIndicator Set.univ B w
  simp only [eventIndicator_of_mem (Set.mem_univ _), mul_one, Set.inter_univ] at h
  rw [sum_subtype_mul_eventIndicator, h]
  unfold weightedProbability
  exact div_div_div_cancel_right₀ hZ.ne' _ _

private theorem absoluteTrace_weight_sum_pos {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (B : Set D) (z : AbsoluteHom C)
    [Fintype (absoluteTraceEvent C B z)] :
    0 < ∑ x : absoluteTraceEvent C B z, profileWeight C x.1 := by
  let v : absoluteTraceEvent C B z := ⟨z, fun _ _ => rfl⟩
  exact (profileWeight_pos C v.1).trans_le (Finset.single_le_sum
    (f := fun x : absoluteTraceEvent C B z => profileWeight C x.1)
    (fun x _ => (profileWeight_pos C x.1).le) (Finset.mem_univ v))

private theorem absoluteTrace_weighted_cbc {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (B : Set D)
    (ζ η : AbsoluteHom C) (horder : ∀ v ∈ B, ζ.1.1 v ≤ η.1.1 v)
    (A : Set (AbsoluteHom C)) (hA : IncreasingEvent A)
    [Fintype (absoluteTraceEvent C B ζ)] [Fintype (absoluteTraceEvent C B η)] :
    let w := profileWeight C
    let E := absoluteTraceEvent C B ζ
    let H := absoluteTraceEvent C B η
    (∑ x : E, w x.1 * eventIndicator A x.1) / (∑ x : E, w x.1) ≤
      (∑ x : H, w x.1 * eventIndicator A x.1) / (∑ x : H, w x.1) := by
  intro w E H
  have htrace {a b x y : AbsoluteHom C} (ha : x ∈ absoluteTraceEvent C B a)
      (hb : y ∈ absoluteTraceEvent C B b) (hab : ∀ z ∈ B, a.1.1 z ≤ b.1.1 z) :
      x ⊓ y ∈ absoluteTraceEvent C B a ∧ x ⊔ y ∈ absoluteTraceEvent C B b := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · change min (x.1.1 z) (y.1.1 z) = a.1.1 z
      rw [ha z hz, hb z hz, min_eq_left (hab z hz)]
    · change max (x.1.1 z) (y.1.1 z) = b.1.1 z
      rw [ha z hz, hb z hz, max_eq_right (hab z hz)]
  have hweight (x y : AbsoluteHom C) : w x * w y ≤ w (x ⊓ y) * w (x ⊔ y) := by
    have h := absoluteRawWeight_cross_holley (BoundaryOrder.refl C) x.1 y.1
    change absoluteRawWeight C x.1 * absoluteRawWeight C y.1 ≤
      absoluteRawWeight C (x ⊓ y).1 * absoluteRawWeight C (x ⊔ y).1 at h
    simpa only [w, absoluteRawWeight_eq_profileWeight] using h
  exact normalized_sum_le_of_cross_holley (· ∈ E) (· ∈ H)
    (fun ha hb => htrace ha hb (fun _ _ => le_rfl))
    (fun ha hb => htrace ha hb (fun _ _ => le_rfl))
    (fun ha hb => htrace ha hb horder)
    w w (fun x => (profileWeight_pos C x).le) (fun x => (profileWeight_pos C x).le)
    hweight (eventIndicator A) (monotone_eventIndicator hA) (absoluteTrace_weight_sum_pos C B ζ) (absoluteTrace_weight_sum_pos C B η)

/-- Conditional comparison for increasing events of the absolute height
under the actual signed law. Both observations are realizable. -/
theorem absoluteTrace_probability_le_of_le {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (B : Set D)
    (ζ η : AbsoluteHom C) (horder : ∀ v ∈ B, ζ.1.1 v ≤ η.1.1 v)
    (A : Set (AbsoluteHom C)) (hA : IncreasingEvent A) :
    let μ := planarSignedUniformMeasure C
    let f := absoluteOfSignedHom C
    let T (z : AbsoluteHom C) := f ⁻¹' absoluteTraceEvent C B z
    μ.real (T ζ ∩ f ⁻¹' A) / μ.real (T ζ) ≤ μ.real (T η ∩ f ⁻¹' A) / μ.real (T η) := by
  classical
  intro μ f T
  let w := profileWeight C
  let E := absoluteTraceEvent C B ζ
  let H := absoluteTraceEvent C B η
  let _ : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype H := Fintype.ofFinite H
  have hmu (P : Set (AbsoluteHom C)) : μ.real (f ⁻¹' P) = weightedProbability w P :=
    (planarSignedUniformMeasure_real C _).trans (signedAbsoluteProbability_eq_absoluteProbability C P)
  rw [show T ζ ∩ f ⁻¹' A = f ⁻¹' (E ∩ A) from rfl,
    show T η ∩ f ⁻¹' A = f ⁻¹' (H ∩ A) from rfl,
    show T ζ = f ⁻¹' E from rfl, show T η = f ⁻¹' H from rfl,
    hmu, hmu, hmu, hmu, conditionalWeight_eq_subtype w (profileWeight_sum_pos C),
    conditionalWeight_eq_subtype w (profileWeight_sum_pos C)]
  exact absoluteTrace_weighted_cbc C B ζ η horder A hA

end SquareIce.RaySpinka.DCKMOBoundaryPushing
