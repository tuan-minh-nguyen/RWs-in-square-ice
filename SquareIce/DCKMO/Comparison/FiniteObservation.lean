import SquareIce.DCKMO.Comparison.BoundaryTraceLaw

/-!
# Exact finite observations and reflection

An exact observation below an even cap becomes a nonnegative
boundary after reflection. The equivalence preserves the whole
finite height law. We also average joint estimates over the
observations.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped ENNReal Function
open Set MeasureTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.SignedCrossingSign

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- A lower bound on each disjoint part of an event sums to its joint bound. -/
theorem real_mul_le_inter_of_disjoint_cover {Ω ι : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F G : Set Ω) (A : ι → Set Ω)
    (hcover : (⋃ i, A i) = F) (hdisj : Pairwise (Disjoint on A)) {c : ℝ}
    (h : ∀ i, c * μ.real (A i) ≤ μ.real (A i ∩ G)) :
    c * μ.real F ≤ μ.real (F ∩ G) := by
  rw [← hcover, Set.iUnion_inter, measureReal_iUnion_fintype hdisj (fun _ => MeasurableSet.of_discrete),
    Finset.mul_sum, measureReal_iUnion_fintype
      (fun i j hij => (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left)
      (fun _ => MeasurableSet.of_discrete)]
  exact Finset.sum_le_sum (fun i _ => h i)

/-- Average a lower bound for the joint event over the exact observations. -/
theorem real_mul_le_inter_of_fibres {Ω ι : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Finite Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F G : Set Ω) (f : Ω → ι) {c : ℝ}
    (h : ∀ x ∈ F, c * μ.real (F ∩ f ⁻¹' {f x}) ≤ μ.real ((F ∩ f ⁻¹' {f x}) ∩ G)) :
    c * μ.real F ≤ μ.real (F ∩ G) := by
  classical
  let I := Set.range (fun x : F => f x.1)
  let _ : Fintype I := Fintype.ofFinite I
  let A (i : I) : Set Ω := F ∩ f ⁻¹' {i.1}
  apply real_mul_le_inter_of_disjoint_cover μ F G A
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact hi.1
    · intro hx
      exact Set.mem_iUnion.mpr ⟨⟨f x, ⟨⟨x, hx⟩, rfl⟩⟩, hx, rfl⟩
  · intro i j hne
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hne (Subtype.ext ((show f x = i.1 from hi.2).symm.trans hj.2))
  · intro i
    obtain ⟨x, hx⟩ := i.2
    change f x.1 = i.1 at hx
    simpa only [A, hx] using h x.1 x.2


/-- A uniform upper bound on the probability after conditioning on
each observation also holds on their disjoint union. Only the observed events need to be measurable. -/
theorem measureReal_iUnion_inter_le_mul
    {Ω T : Type*} [MeasurableSpace Ω] [Countable T]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (Obs : T → Set Ω) (High : Set Ω) {c : ℝ} (hc : 0 ≤ c)
    (hObs : ∀ i, MeasurableSet (Obs i)) (hdisj : Pairwise (Disjoint on Obs))
    (hhalf : ∀ i, μ.real (Obs i ∩ High) ≤ c * μ.real (Obs i)) :
    μ.real ((⋃ i, Obs i) ∩ High) ≤ c * μ.real (⋃ i, Obs i) := by
  have hf (i : T) : μ (Obs i ∩ High) ≤ ENNReal.ofReal c * μ (Obs i) := by
    have h := ENNReal.ofReal_le_ofReal (hhalf i)
    change ENNReal.ofReal ((μ (Obs i ∩ High)).toReal) ≤
      ENNReal.ofReal (c * (μ (Obs i)).toReal) at h
    rw [ENNReal.ofReal_mul hc,
      ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_toReal (measure_ne_top μ _)] at h
    exact h
  have hm : μ ((⋃ i, Obs i) ∩ High) ≤ ENNReal.ofReal c * μ (⋃ i, Obs i) := by
    rw [iUnion_inter, measure_iUnion hdisj hObs]
    calc
      μ (⋃ i, Obs i ∩ High) ≤ ∑' i, μ (Obs i ∩ High) := measure_iUnion_le _
      _ ≤ ∑' i, ENNReal.ofReal c * μ (Obs i) := ENNReal.tsum_le_tsum hf
      _ = ENNReal.ofReal c * ∑' i, μ (Obs i) := ENNReal.tsum_mul_left
  have hfin : ENNReal.ofReal c * μ (⋃ i, Obs i) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)
  have h := ENNReal.toReal_mono hfin hm
  simpa only [measureReal_def, ENNReal.toReal_ofReal_mul _ _ hc] using h

section Reflection

variable {E : Set Lattice} (X : NonnegativeExactBoundary E)

/-- The exact values of a realised height on the observed faces. -/
def exactObservationEvent (B : Set E) (g : SignedHom X.data) : Set (SignedHom X.data) :=
  {f | ∀ x ∈ B, f.1.1 x = g.1.1 x}

/-- The observed values after reflection about the even cap. -/
def reflectedObservationBoundary (B : Set E) (g : SignedHom X.data) (c : ℤ)
    (hcap : ∀ x ∈ B, g.1.1 x ≤ c) : NonnegativeExactBoundary E :=
  ⟨B, fun x => c - g.1.1 x, fun x hx => sub_nonneg.mpr (hcap x hx)⟩

def exactObservationReflectEquiv (B : Set E) (hB : X.B ⊆ B)
    (g : SignedHom X.data) (c : ℤ) (he : Even c) (hcap : ∀ x ∈ B, g.1.1 x ≤ c) :
    exactObservationEvent X B g ≃ SignedHom (reflectedObservationBoundary X B g c hcap).data where
  toFun f := ⟨heightReflect c he f.1.1, by
    apply ((reflectedObservationBoundary X B g c hcap).signedCondition_data_iff _).mpr
    intro x hx
    change c - f.1.1.1 x = c - g.1.1 x
    rw [f.2 x hx]⟩
  invFun f := by
    have hv (x : E) (hx : x ∈ B) : f.1.1 x = c - g.1.1 x :=
      ((reflectedObservationBoundary X B g c hcap).signedCondition_data_iff _).mp f.2 x hx
    refine ⟨⟨heightReflect c he f.1, (X.signedCondition_data_iff _).mpr ?_⟩, ?_⟩
    · intro x hx
      change c - f.1.1 x = X.ξ x
      rw [hv x (hB hx), sub_sub_cancel]
      exact (X.signedCondition_data_iff _).mp g.2 x hx
    · intro x hx
      change c - f.1.1 x = g.1.1 x
      rw [hv x hx, sub_sub_cancel]
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact sub_sub_cancel c _
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact sub_sub_cancel c _

theorem reflectedObservationBoundary_admissible [Admissible X.data] (B : Set E)
    (hB : X.B ⊆ B) (g : SignedHom X.data) (c : ℤ) (he : Even c)
    (hcap : ∀ x ∈ B, g.1.1 x ≤ c) :
    Admissible (reflectedObservationBoundary X B g c hcap).data :=
  ⟨Finite.of_equiv _ (exactObservationReflectEquiv X B hB g c he hcap),
    Nonempty.map (exactObservationReflectEquiv X B hB g c he hcap) ⟨⟨g, fun _ _ => rfl⟩⟩⟩

/-- On an exact observation, the reflected event has the probability
given by the uniform law with the reflected boundary. -/
theorem real_inter_exactObservation_eq_mul [Fintype E] [Admissible X.data]
    (B : Set E) (hB : X.B ⊆ B) (g : SignedHom X.data) (c : ℤ) (he : Even c)
    (hcap : ∀ x ∈ B, g.1.1 x ≤ c) (P : (E → ℤ) → Prop) :
    let Y := reflectedObservationBoundary X B g c hcap
    let _ := reflectedObservationBoundary_admissible X B hB g c he hcap
    let μ := planarSignedUniformMeasure X.data
    let F := exactObservationEvent X B g
    μ.real (F ∩ {f | P (fun x => c - f.1.1 x)}) =
      μ.real F * (planarSignedUniformMeasure Y.data).real {f | P f.1.1} := by
  classical
  intro Y hY μ F
  let _ : Admissible Y.data := hY
  let A : Set (SignedHom X.data) := {f | P (fun x => c - f.1.1 x)}
  let Q : Set (SignedHom Y.data) := {f | P f.1.1}
  let e := exactObservationReflectEquiv X B hB g c he hcap
  let eF : (F ∩ A : Set (SignedHom X.data)) ≃ {f : F // f.1 ∈ A} :=
    ⟨fun f => ⟨⟨f.1, f.2.1⟩, f.2.2⟩, fun f => ⟨f.1.1, f.1.2, f.2⟩, fun _ => rfl, fun _ => rfl⟩
  let eQ : {f : F // f.1 ∈ A} ≃ Q := e.subtypeEquiv (fun _ => Iff.rfl)
  change μ.real (F ∩ A) = μ.real F * (planarSignedUniformMeasure Y.data).real Q
  rw [planarSignedUniformMeasure_real_eq_natCard_div, planarSignedUniformMeasure_real_eq_natCard_div,
    planarSignedUniformMeasure_real_eq_natCard_div, Nat.card_congr (eF.trans eQ), Nat.card_congr e]
  have hcard : (Nat.card (SignedHom Y.data) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := SignedHom Y.data)).ne'
  field_simp
  rfl

end Reflection

end SquareIce.RaySpinka.DCKMOBoundaryPushing
