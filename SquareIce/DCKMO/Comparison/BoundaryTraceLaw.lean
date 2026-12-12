import SquareIce.DCKMO.Comparison.FixedExteriorRestriction

set_option warningAsError true

/-!
# Conditioning the uniform planar law on the boundary trace

We identify the exact normalized law of the inner height on a realized
boundary trace. We use the uniform case of the spatial Markov property in
Duminil-Copin, Karrila, Manolescu and Oulamara, Proposition 2.1
(DOI 10.4171/jems/1436). The trace takes arbitrary integer values.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.SignedCrossingSign

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

variable {D E : Set Lattice} {C : PlanarBoundaryData E}

/-- The outer signed configurations with the same boundary trace as `H`. -/
def boundaryTraceEvent (hDE : D ⊆ E) (B : Set D) (H : SignedHom C) :
    Set (SignedHom C) :=
  {g | ∀ u ∈ B, g.1.1 (Set.inclusion hDE u) = H.1.1 (Set.inclusion hDE u)}

/-- Inner signed heights with the exact trace of the outer height `H`. -/
abbrev BoundaryTraceHom (hDE : D ⊆ E) (B : Set D) (H : PlanarHeight E) :=
  {g : PlanarHeight D // ∀ u ∈ B, g.1 u = H.1 (Set.inclusion hDE u)}

variable (hDE : D ⊆ E) (B : Set D) (H : SignedHom C)

/-- The reference configuration belongs to the trace it defines. -/
def boundaryTraceReference : boundaryTraceEvent hDE B H :=
  ⟨H, fun _ _ => rfl⟩

/-- Restriction of an outer configuration that has the prescribed trace. -/
def restrictBoundaryTrace (g : boundaryTraceEvent hDE B H) :
    BoundaryTraceHom hDE B H.1 :=
  ⟨planarHeightRestrict hDE g.1.1, g.2⟩

/-- Outer fillings represented by their unique completion using the
reference inner height. -/
def boundaryTraceExterior : Set (boundaryTraceEvent hDE B H) :=
  {g | restrictBoundaryTrace hDE B H g =
    restrictBoundaryTrace hDE B H (boundaryTraceReference hDE B H)}

variable
    (hsep : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ B)
    (houter : ∀ u : D, Set.inclusion hDE u ∈ C.boundary → u ∈ B)

/-- Replacing the inner height by any completion of the prescribed trace
preserves the outer boundary conditions and the trace. -/
def replaceBoundaryTraceInterior (g : boundaryTraceEvent hDE B H)
    (k : BoundaryTraceHom hDE B H.1) : boundaryTraceEvent hDE B H := by
  have hmatch (u : D) (hu : u ∈ B) : k.1.1 u = g.1.1.1 (Set.inclusion hDE u) :=
    (k.2 u hu).trans (g.2 u hu).symm
  let G := planarHeightPaste hDE B hsep g.1.1 k.1 hmatch
  refine ⟨⟨G, ?_⟩, ?_⟩
  · intro v hv
    by_cases hvD : v.1 ∈ D
    · let u : D := ⟨v.1, hvD⟩
      have hu : Set.inclusion hDE u = v := rfl
      have hval : G.1 v = g.1.1.1 v := by
        rw [← hu, planarHeightPaste_apply_inside]
        exact hmatch u (houter u (hu ▸ hv))
      rw [hval]
      exact g.1.2 v hv
    · rw [planarHeightPaste_apply_outside hDE B hsep g.1.1 k.1 hmatch v hvD]
      exact g.1.2 v hv
  · intro u hu
    change G.1 (Set.inclusion hDE u) = _
    rw [planarHeightPaste_apply_inside]
    exact k.2 u hu

@[simp] theorem restrictBoundaryTrace_replace (g : boundaryTraceEvent hDE B H)
    (k : BoundaryTraceHom hDE B H.1) :
    restrictBoundaryTrace hDE B H (replaceBoundaryTraceInterior hDE B H hsep houter g k) = k := by
  apply Subtype.ext
  apply Subtype.ext
  funext u
  exact planarHeightPaste_apply_inside hDE B hsep g.1.1 k.1
    (fun w hw => (k.2 w hw).trans (g.2 w hw).symm) u

@[simp] theorem replaceBoundaryTraceInterior_apply_outside (g : boundaryTraceEvent hDE B H)
    (k : BoundaryTraceHom hDE B H.1) (v : E) (hv : v.1 ∉ D) :
    (replaceBoundaryTraceInterior hDE B H hsep houter g k).1.1.1 v = g.1.1.1 v :=
  planarHeightPaste_apply_outside hDE B hsep g.1.1 k.1
    (fun w hw => (k.2 w hw).trans (g.2 w hw).symm) v hv

private theorem boundaryTrace_ext {g k : boundaryTraceEvent hDE B H}
    (hinner : restrictBoundaryTrace hDE B H g = restrictBoundaryTrace hDE B H k)
    (houtside : ∀ v : E, v.1 ∉ D → g.1.1.1 v = k.1.1.1 v) : g = k := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext v
  by_cases hv : v.1 ∈ D
  · exact congrArg (fun z : BoundaryTraceHom hDE B H.1 => z.1.1 ⟨v.1, hv⟩) hinner
  · exact houtside v hv

/-- Exact factorization of the outer trace into an inner completion and
an exterior filling. The first coordinate is the restriction. -/
def boundaryTraceEquiv :
    (boundaryTraceEvent hDE B H) ≃
      BoundaryTraceHom hDE B H.1 × (boundaryTraceExterior hDE B H) where
  toFun g :=
    let k := restrictBoundaryTrace hDE B H (boundaryTraceReference hDE B H)
    (restrictBoundaryTrace hDE B H g,
      ⟨replaceBoundaryTraceInterior hDE B H hsep houter g k,
        restrictBoundaryTrace_replace hDE B H hsep houter g k⟩)
  invFun p := replaceBoundaryTraceInterior hDE B H hsep houter p.2.1 p.1
  left_inv g := by
    apply boundaryTrace_ext hDE B H
    · exact restrictBoundaryTrace_replace hDE B H hsep houter _ _
    · intro v hv
      let k := restrictBoundaryTrace hDE B H (boundaryTraceReference hDE B H)
      exact (replaceBoundaryTraceInterior_apply_outside hDE B H hsep houter
        (replaceBoundaryTraceInterior hDE B H hsep houter g k)
        (restrictBoundaryTrace hDE B H g) v hv).trans
        (replaceBoundaryTraceInterior_apply_outside hDE B H hsep houter g k v hv)
  right_inv p := by
    apply Prod.ext
    · exact restrictBoundaryTrace_replace hDE B H hsep houter _ _
    · apply Subtype.ext
      apply boundaryTrace_ext hDE B H
      · exact (restrictBoundaryTrace_replace hDE B H hsep houter _ _).trans p.2.2.symm
      · intro v hv
        let k := restrictBoundaryTrace hDE B H (boundaryTraceReference hDE B H)
        exact (replaceBoundaryTraceInterior_apply_outside hDE B H hsep houter
          (replaceBoundaryTraceInterior hDE B H hsep houter p.2.1 p.1) k v hv).trans
          (replaceBoundaryTraceInterior_apply_outside hDE B H hsep houter p.2.1 p.1 v hv)

include hsep houter in
/-- Every inner completion can be spliced into the actual finite outer
support. -/
theorem finite_boundaryTraceHom [Admissible C] :
    Finite (BoundaryTraceHom hDE B H.1) :=
  Finite.of_injective
    (replaceBoundaryTraceInterior hDE B H hsep houter (boundaryTraceReference hDE B H))
    (fun k g heq => by
      simpa only [restrictBoundaryTrace_replace] using
        congrArg (restrictBoundaryTrace hDE B H) heq)

/-- The uniform planar law of a set is its cardinality divided by the
cardinality of the whole signed support. -/
theorem planarSignedUniformMeasure_real_eq_natCard_div [Fintype E] (C : PlanarBoundaryData E)
    [Admissible C] (S : Set (SignedHom C)) :
    (planarSignedUniformMeasure C).real S =
      (Nat.card S : ℝ) / (Nat.card (SignedHom C) : ℝ) := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [Measure.real_def, planarSignedUniformMeasure,
    PMF.toMeasure_uniformOfFintype_apply S MeasurableSet.of_discrete,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- Conditioning on the trace of a compatible height has a strictly
positive denominator. -/
theorem boundaryTraceEvent_probability_pos [Fintype E] [Admissible C] :
    0 < (planarSignedUniformMeasure C).real (boundaryTraceEvent hDE B H) := by
  let _ : Nonempty (boundaryTraceEvent hDE B H) := ⟨boundaryTraceReference hDE B H⟩
  rw [planarSignedUniformMeasure_real_eq_natCard_div]
  exact div_pos (by exact_mod_cast (Nat.card_pos (α := boundaryTraceEvent hDE B H)))
    (by exact_mod_cast (Nat.card_pos (α := SignedHom C)))

/-- The conditional joint probability on the trace is the product of the
normalized inner and exterior counts for all events on the two factors. -/
theorem boundaryTrace_joint_real [Fintype E] [Admissible C]
    (A : Set (BoundaryTraceHom hDE B H.1)) (F : Set (boundaryTraceExterior hDE B H)) :
    (planarSignedUniformMeasure C).real
        (Subtype.val '' (boundaryTraceEquiv hDE B H hsep houter ⁻¹' (A ×ˢ F))) /
        (planarSignedUniformMeasure C).real (boundaryTraceEvent hDE B H) =
      ((Nat.card A : ℝ) / (Nat.card (BoundaryTraceHom hDE B H.1) : ℝ)) *
        ((Nat.card F : ℝ) / (Nat.card (boundaryTraceExterior hDE B H) : ℝ)) := by
  let e := boundaryTraceEquiv hDE B H hsep houter
  let J := e ⁻¹' (A ×ˢ F)
  let eJ : J ≃ ↥(A ×ˢ F) := e.subtypeEquiv (fun _ => Iff.rfl)
  let eImage := Equiv.Set.image Subtype.val J Subtype.val_injective
  have hJ : Nat.card (Subtype.val '' J) = Nat.card A * Nat.card F := by
    rw [← Nat.card_congr eImage, Nat.card_congr eJ, Nat.card_congr (Equiv.Set.prod A F),
      Nat.card_prod]
  have hTrace : Nat.card (boundaryTraceEvent hDE B H) =
      Nat.card (BoundaryTraceHom hDE B H.1) * Nat.card (boundaryTraceExterior hDE B H) :=
    (Nat.card_congr e).trans (Nat.card_prod _ _)
  have htotal : (Nat.card (SignedHom C) : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast (Nat.card_pos (α := SignedHom C)))
  change (planarSignedUniformMeasure C).real (Subtype.val '' J) / _ = _
  rw [planarSignedUniformMeasure_real_eq_natCard_div,
    planarSignedUniformMeasure_real_eq_natCard_div, div_div_div_cancel_right₀ htotal,
    hJ, hTrace, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

include hsep houter in
/-- The trace condition alone gives the uniform law of the inner exact
signed completions. The exterior is integrated over its full support. -/
theorem boundaryTrace_inner_real [Fintype E] [Admissible C]
    (A : Set (BoundaryTraceHom hDE B H.1)) :
    (planarSignedUniformMeasure C).real (Subtype.val '' (restrictBoundaryTrace hDE B H ⁻¹' A)) /
      (planarSignedUniformMeasure C).real (boundaryTraceEvent hDE B H) =
      (Nat.card A : ℝ) / (Nat.card (BoundaryTraceHom hDE B H.1) : ℝ) := by
  let _ : Nonempty (boundaryTraceExterior hDE B H) :=
    ⟨⟨boundaryTraceReference hDE B H, rfl⟩⟩
  have hcard : (Nat.card (boundaryTraceExterior hDE B H) : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast (Nat.card_pos (α := boundaryTraceExterior hDE B H)))
  have he : restrictBoundaryTrace hDE B H ⁻¹' A =
      boundaryTraceEquiv hDE B H hsep houter ⁻¹' (A ×ˢ Set.univ) := by
    ext g
    change _ ↔ restrictBoundaryTrace hDE B H g ∈ A ∧ _ ∈ Set.univ
    simp
  rw [he, boundaryTrace_joint_real, Nat.card_congr (Equiv.Set.univ _), div_self hcard, mul_one]

/-- An even shift can represent a signed trace in the existing
nonnegative exact-boundary law. The prescription applies along the trace. -/
def shiftedBoundaryTrace (t : ℤ)
    (ht : ∀ u ∈ B, 0 ≤ H.1.1 (Set.inclusion hDE u) + t) : NonnegativeExactBoundary D where
  B := B
  ξ u := H.1.1 (Set.inclusion hDE u) + t
  nonneg := ht

/-- Translation by an even integer is a bijection of the two exact
boundary supports, preserving every increment. -/
def shiftedBoundaryTraceEquiv (t : ℤ) (heven : Even t)
    (ht : ∀ u ∈ B, 0 ≤ H.1.1 (Set.inclusion hDE u) + t) :
    BoundaryTraceHom hDE B H.1 ≃ SignedHom (shiftedBoundaryTrace hDE B H t ht).data where
  toFun g := ⟨heightTranslate t heven g.1, by
    apply ((shiftedBoundaryTrace hDE B H t ht).signedCondition_data_iff _).mpr
    intro u hu
    change g.1.1 u + t = H.1.1 (Set.inclusion hDE u) + t
    rw [g.2 u hu]⟩
  invFun g := ⟨heightTranslate (-t) heven.neg g.1, by
    intro u hu
    have h := ((shiftedBoundaryTrace hDE B H t ht).signedCondition_data_iff _).mp g.2 u hu
    change g.1.1 u = H.1.1 (Set.inclusion hDE u) + t at h
    change g.1.1 u + -t = H.1.1 (Set.inclusion hDE u)
    omega⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    funext u
    change g.1.1 u + t + -t = g.1.1 u
    omega
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    funext u
    change g.1.1 u + -t + t = g.1.1 u
    omega

include hsep houter in
/-- A trace realized by an outer sample gives a finite nonempty shifted
inner law. -/
theorem shiftedBoundaryTrace_admissible [Admissible C] (t : ℤ) (heven : Even t)
    (ht : ∀ u ∈ B, 0 ≤ H.1.1 (Set.inclusion hDE u) + t) :
    Admissible (shiftedBoundaryTrace hDE B H t ht).data :=
  let _ := finite_boundaryTraceHom hDE B H hsep houter
  let e := shiftedBoundaryTraceEquiv hDE B H t heven ht
  ⟨Finite.of_equiv _ e, ⟨e (restrictBoundaryTrace hDE B H (boundaryTraceReference hDE B H))⟩⟩

/-- On any realized signed trace, restriction followed by an even height
shift has exactly the uniform inner law with the shifted trace values. -/
theorem boundaryTrace_shifted_inner_real [Fintype D] [Fintype E] [Admissible C]
    (t : ℤ) (heven : Even t) (ht : ∀ u ∈ B, 0 ≤ H.1.1 (Set.inclusion hDE u) + t)
    (A : Set (SignedHom (shiftedBoundaryTrace hDE B H t ht).data)) :
    letI : Admissible (shiftedBoundaryTrace hDE B H t ht).data :=
      shiftedBoundaryTrace_admissible hDE B H hsep houter t heven ht
    (planarSignedUniformMeasure C).real
        (Subtype.val '' (restrictBoundaryTrace hDE B H ⁻¹'
          (shiftedBoundaryTraceEquiv hDE B H t heven ht ⁻¹' A))) /
      (planarSignedUniformMeasure C).real (boundaryTraceEvent hDE B H) =
        (planarSignedUniformMeasure (shiftedBoundaryTrace hDE B H t ht).data).real A := by
  let _ := shiftedBoundaryTrace_admissible hDE B H hsep houter t heven ht
  let e := shiftedBoundaryTraceEquiv hDE B H t heven ht
  let eA : ↥(e ⁻¹' A) ≃ A := e.subtypeEquiv (fun _ => Iff.rfl)
  rw [boundaryTrace_inner_real hDE B H hsep houter, planarSignedUniformMeasure_real_eq_natCard_div,
    Nat.card_congr eA, Nat.card_congr e]

/-- A boundary face fixed to zero and each of its nearest neighbors have
heights of absolute value at most one. The statement applies to any set
whose faces lie on such a boundary or have a neighbor on it. -/
theorem abs_le_one_on_boundary_or_adjacent
    (X : NonnegativeExactBoundary E) (hzero : ∀ v ∈ X.B, X.ξ v = 0)
    (S : Set E)
    (hS : ∀ v ∈ S, v ∈ X.B ∨ ∃ u ∈ X.B, ColoringAdjacent v.1 u.1)
    (g : SignedHom X.data) (v : E) (hv : v ∈ S) :
    |g.1.1 v| ≤ 1 := by
  have hboundary (u : E) (hu : u ∈ X.B) : g.1.1 u = 0 :=
    ((X.signedCondition_data_iff _).mp g.2 u hu).trans (hzero u hu)
  rcases hS v hv with hb | ⟨u, hu, hadj⟩
  · rw [hboundary v hb, abs_zero]
    norm_num
  · have h := g.1.2.1 hadj
    rw [hboundary u hu, sub_zero] at h
    exact h.le

/-- The geometric trace bound has probability one under the outer finite
uniform law, with the boundary incidence condition explicit. -/
theorem abs_le_one_on_boundary_or_adjacent_real [Fintype E]
    (X : NonnegativeExactBoundary E) [Admissible X.data]
    (hzero : ∀ v ∈ X.B, X.ξ v = 0)
    (S : Set E)
    (hS : ∀ v ∈ S, v ∈ X.B ∨ ∃ u ∈ X.B, ColoringAdjacent v.1 u.1) :
    (planarSignedUniformMeasure X.data).real
      {g | ∀ v ∈ S, |g.1.1 v| ≤ 1} = 1 := by
  have hSet : {g : SignedHom X.data | ∀ v ∈ S, |g.1.1 v| ≤ 1} = Set.univ :=
    Set.eq_univ_of_forall (abs_le_one_on_boundary_or_adjacent X hzero S hS)
  rw [hSet]
  simp

/-- The actual values of an outer configuration on the inner boundary. -/
def boundaryTraceValues (hDE : D ⊆ E) (B : Set D) (g : SignedHom C) : B → ℤ :=
  fun u => g.1.1 (Set.inclusion hDE u.1)

theorem boundaryTraceEvent_eq_preimage :
    boundaryTraceEvent hDE B H =
      boundaryTraceValues hDE B ⁻¹' {boundaryTraceValues hDE B H} := by
  ext g
  change (∀ u ∈ B, g.1.1 (Set.inclusion hDE u) = H.1.1 (Set.inclusion hDE u)) ↔
    boundaryTraceValues hDE B g = boundaryTraceValues hDE B H
  constructor
  · intro h
    funext u
    exact h u.1 u.2
  · intro h u hu
    exact congrFun h ⟨u, hu⟩

/-- Partition the outer probability by the finitely many realized boundary
traces. Every term uses the original outer measure. -/
theorem planarSignedUniformMeasure_real_eq_sum_boundaryTrace [Fintype E] [Admissible C]
    (A : Set (SignedHom C)) :
    let f := boundaryTraceValues (C := C) hDE B
    letI : Fintype (Set.range f) := Fintype.ofFinite _
    (planarSignedUniformMeasure C).real A =
      ∑ ξ : Set.range f, (planarSignedUniformMeasure C).real (A ∩ f ⁻¹' {ξ.1}) := by
  let f := boundaryTraceValues (C := C) hDE B
  let _ : Fintype (Set.range f) := Fintype.ofFinite _
  let part (ξ : Set.range f) : Set (SignedHom C) := A ∩ f ⁻¹' {ξ.1}
  have hcover : (⋃ ξ, part ξ) = A := by
    ext g
    constructor
    · intro hg
      obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.mp hg
      exact hξ.1
    · intro hg
      exact Set.mem_iUnion.mpr ⟨⟨f g, ⟨g, rfl⟩⟩, hg, rfl⟩
  have hd : Pairwise (fun ξ ζ => Disjoint (part ξ) (part ζ)) := by
    intro ξ ζ hne
    refine Set.disjoint_left.mpr ?_
    intro g hg hg'
    apply hne
    apply Subtype.ext
    exact (show f g = ξ.1 from hg.2).symm.trans (show f g = ζ.1 from hg'.2)
  change (planarSignedUniformMeasure C).real A = ∑ ξ, (planarSignedUniformMeasure C).real (part ξ)
  rw [← hcover]
  exact measureReal_iUnion_fintype hd (fun _ => MeasurableSet.of_discrete)

/-- Total probability over realized traces in normalized conditional form.
Each denominator is the positive mass of an actual trace of the outer
height. -/
theorem planarSignedUniformMeasure_real_eq_sum_boundaryTrace_conditional
    [Fintype E] [Admissible C] (A : Set (SignedHom C)) :
    let f := boundaryTraceValues (C := C) hDE B
    letI : Fintype (Set.range f) := Fintype.ofFinite _
    let μ := planarSignedUniformMeasure C
    μ.real A =
      ∑ ξ : Set.range f, (μ.real (A ∩ f ⁻¹' {ξ.1}) / μ.real (f ⁻¹' {ξ.1})) *
        μ.real (f ⁻¹' {ξ.1}) := by
  let f := boundaryTraceValues (C := C) hDE B
  let _ : Fintype (Set.range f) := Fintype.ofFinite _
  let μ := planarSignedUniformMeasure C
  change μ.real A = ∑ ξ : Set.range f, _
  rw [planarSignedUniformMeasure_real_eq_sum_boundaryTrace hDE B A]
  apply Finset.sum_congr rfl
  intro ξ _
  obtain ⟨g, hg⟩ := ξ.2
  have hpos : 0 < μ.real (f ⁻¹' {ξ.1}) := by
    rw [← hg]
    exact (boundaryTraceEvent_eq_preimage hDE B g) ▸ boundaryTraceEvent_probability_pos hDE B g
  rw [div_mul_cancel₀ _ hpos.ne']


end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
