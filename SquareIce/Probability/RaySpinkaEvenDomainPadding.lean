import SquareIce.Probability.RaySpinkaFiniteHeight
import SquareIce.Probability.RaySpinkaExactObservationRecursion

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! A smaller even-boundary height law as an exact absolute-observation
fibre on the larger domain. Outside odd vertices carry independent signs.
This retains exterior sign connections in the larger height law, rather than
assuming an unwired absolute boundary law on the smaller domain. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka.EvenDomainPadding
open SquareIce SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinka.ExactAbsoluteObservation
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Every internal boundary vertex is even. -/
def EvenBoundary (D : Finset (ℤ × ℤ)) : Prop :=
  ∀ v ∈ internalBoundary D, EvenVertex v.1

private lemma adjacent_symm {v w : ℤ × ℤ} (h : ColoringAdjacent v w) :
    ColoringAdjacent w v := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

lemma exists_adjacent_outside_of_mem_boundary {D : Finset (ℤ × ℤ)}
    (v : D) (hv : v ∈ internalBoundary D) :
    ∃ w, w ∉ D ∧ ColoringAdjacent v.1 w := by
  rw [mem_internalBoundary] at hv
  rcases hv with he | hn | hw | hs
  · exact ⟨east v.1, he, Or.inl rfl⟩
  · exact ⟨north v.1, hn, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨west v.1, hw, Or.inr (Or.inl (by simp [east, west]))⟩
  · exact ⟨south v.1, hs, Or.inr (Or.inr (Or.inr (by simp [north, south])))⟩

lemma boundary_restrict {E D : Finset (ℤ × ℤ)} (hED : E ⊆ D)
    (v : D) (hv : v ∈ internalBoundary D) (he : v.1 ∈ E) :
    (⟨v.1, he⟩ : E) ∈ internalBoundary E := by
  obtain ⟨w, hw, ha⟩ := exists_adjacent_outside_of_mem_boundary v hv
  exact boundary_of_adjacent_outside he (fun h => hw (hED h)) ha

lemma height_boundary_zero {D : Finset (ℤ × ℤ)} (hD : EvenBoundary D)
    (h : Height01 D) (v : D) (hv : v ∈ internalBoundary D) : h.1 v = 0 := by
  rw [h.2.2 v hv]
  simp [height01, hD v hv]

/-- The only extra choices in extending the smaller height. -/
abbrev ExteriorOdd (D E : Finset (ℤ × ℤ)) :=
  {v : D // v.1 ∉ E ∧ ¬ EvenVertex v.1}

/-- Exact observations on the complement of the smaller strict interior. -/
def PaddedHeight (D E : Finset (ℤ × ℤ)) :=
  {h : Height01 D // ∀ v : D,
    (v.1 ∉ E ∨ ∃ hv : v.1 ∈ E, (⟨v.1, hv⟩ : E) ∈ internalBoundary E) →
      |h.1 v| = height01 v.1}

/-- Explicit extension, with a sign chosen separately at each odd exterior
vertex; no condition on the unobserved smaller interior is imposed. -/
def paddedValue {D E : Finset (ℤ × ℤ)} (h : Height01 E)
    (s : ExteriorOdd D E → Bool) (v : D) : ℤ :=
  if hv : v.1 ∈ E then h.1 ⟨v.1, hv⟩
  else if he : EvenVertex v.1 then 0
  else if s ⟨v, hv, he⟩ then 1 else -1

lemma paddedValue_outside_abs {D E : Finset (ℤ × ℤ)} (h : Height01 E)
    (s : ExteriorOdd D E → Bool) (v : D) (hv : v.1 ∉ E) :
    |paddedValue h s v| = height01 v.1 := by
  by_cases he : EvenVertex v.1
  · simp [paddedValue, hv, he, height01]
  · simp only [paddedValue, dif_neg hv, dif_neg he, height01, if_neg he]
    split <;> norm_num

private lemma paddedValue_outside_even {D E : Finset (ℤ × ℤ)}
    (h : Height01 E) (s : ExteriorOdd D E → Bool) (v : D)
    (hv : v.1 ∉ E) (he : EvenVertex v.1) : paddedValue h s v = 0 := by
  simp [paddedValue, hv, he]

lemma paddedValue_unit {D E : Finset (ℤ × ℤ)} (hE : EvenBoundary E)
    (h : Height01 E) (s : ExteriorOdd D E → Bool) (v w : D)
    (ha : ColoringAdjacent v.1 w.1) : |paddedValue h s v - paddedValue h s w| = 1 := by
  by_cases hv : v.1 ∈ E
  · by_cases hw : w.1 ∈ E
    · simpa [paddedValue, hv, hw] using h.2.1 ⟨v.1,hv⟩ ⟨w.1,hw⟩ ha
    · have hb := boundary_of_adjacent_outside hv hw ha
      have he := hE ⟨v.1,hv⟩ hb
      have hz := height_boundary_zero hE h ⟨v.1,hv⟩ hb
      have hodd := (evenVertex_iff_not_of_adjacent ha).mp he
      have habs := paddedValue_outside_abs h s w hw
      simp only [height01, if_neg hodd] at habs
      rw [show paddedValue h s v = 0 from by simp [paddedValue,hv,hz], zero_sub, abs_neg]
      exact habs
  · by_cases hw : w.1 ∈ E
    · have hb := boundary_of_adjacent_outside hw hv (adjacent_symm ha)
      have he := hE ⟨w.1,hw⟩ hb
      have hz := height_boundary_zero hE h ⟨w.1,hw⟩ hb
      have hodd := (evenVertex_iff_not_of_adjacent (adjacent_symm ha)).mp he
      have habs := paddedValue_outside_abs h s v hv
      simp only [height01, if_neg hodd] at habs
      rw [show paddedValue h s w = 0 from by simp [paddedValue,hw,hz], sub_zero]
      exact habs
    · by_cases he : EvenVertex v.1
      · have hodd := (evenVertex_iff_not_of_adjacent ha).mp he
        have habs := paddedValue_outside_abs h s w hw
        simp only [height01, if_neg hodd] at habs
        rw [paddedValue_outside_even h s v hv he, zero_sub, abs_neg]
        exact habs
      · have hew : EvenVertex w.1 := by
          by_contra hn
          exact he ((evenVertex_iff_not_of_adjacent ha).mpr hn)
        have habs := paddedValue_outside_abs h s v hv
        simp only [height01, if_neg he] at habs
        rw [paddedValue_outside_even h s w hw hew, sub_zero]
        exact habs

/-- The explicit extension belongs to the original larger zero-boundary law
and satisfies all the additional exact absolute observations. -/
def pad {D E : Finset (ℤ × ℤ)} (hED : E ⊆ D)
    (hD : EvenBoundary D) (hE : EvenBoundary E)
    (h : Height01 E) (s : ExteriorOdd D E → Bool) : PaddedHeight D E := by
  refine ⟨⟨paddedValue h s, paddedValue_unit hE h s, ?_⟩, ?_⟩
  · intro v hv
    have he := hD v hv
    rw [show height01 v.1 = 0 from by simp [height01, he]]
    by_cases hvE : v.1 ∈ E
    · have hb := boundary_restrict hED v hv hvE
      simp [paddedValue, hvE, height_boundary_zero hE h ⟨v.1,hvE⟩ hb]
    · exact paddedValue_outside_even h s v hvE he
  · intro v hv
    rcases hv with hout | ⟨he,hb⟩
    · exact paddedValue_outside_abs h s v hout
    · simp [paddedValue, he, height_boundary_zero hE h ⟨v.1,he⟩ hb,
        height01, hE ⟨v.1,he⟩ hb]

/-- The inverse is the exact restriction to the smaller domain. -/
def restrict {D E : Finset (ℤ × ℤ)} (hED : E ⊆ D)
    (hE : EvenBoundary E) (h : PaddedHeight D E) : Height01 E := by
  refine ⟨fun v => h.1.1 ⟨v.1,hED v.2⟩, ?_, ?_⟩
  · intro v w ha
    exact h.1.2.1 ⟨v.1,hED v.2⟩ ⟨w.1,hED w.2⟩ ha
  · intro v hv
    have ha := h.2 ⟨v.1,hED v.2⟩ (Or.inr ⟨v.2,hv⟩)
    change |h.1.1 ⟨v.1,hED v.2⟩| = height01 v.1 at ha
    have hz : height01 v.1 = 0 := by simp [height01, hE v hv]
    rw [hz] at ha ⊢
    exact abs_eq_zero.mp ha

/-- The exterior sign is recovered from the actual height. -/
def exteriorSigns {D E : Finset (ℤ × ℤ)} (h : PaddedHeight D E) :
    ExteriorOdd D E → Bool := fun v => decide (0 < h.1.1 v.1)

lemma outside_value_of_abs {D E : Finset (ℤ × ℤ)} (h : PaddedHeight D E)
    (v : D) (hv : v.1 ∉ E) :
    (if he : EvenVertex v.1 then 0 else if exteriorSigns h ⟨v,hv,he⟩ then 1 else -1) = h.1.1 v := by
  have ha := h.2 v (Or.inl hv)
  by_cases he : EvenVertex v.1
  · simp only [height01, if_pos he] at ha
    simp [he, abs_eq_zero.mp ha]
  · simp only [height01, if_neg he] at ha
    have hv' := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp ha
    rcases hv' with hp | hn
    · simp [he, exteriorSigns, hp]
    · simp [he, exteriorSigns, hn]

/-- The padded fibre is exactly a product of the smaller height carrier
and the independent exterior sign choices. -/
def paddingEquiv {D E : Finset (ℤ × ℤ)} (hED : E ⊆ D)
    (hD : EvenBoundary D) (hE : EvenBoundary E) :
    Height01 E × (ExteriorOdd D E → Bool) ≃ PaddedHeight D E where
  toFun p := pad hED hD hE p.1 p.2
  invFun h := (restrict hED hE h, exteriorSigns h)
  left_inv p := by
    rcases p with ⟨h,s⟩
    apply Prod.ext
    · apply Subtype.ext
      funext v
      change paddedValue h s ⟨v.1,hED v.2⟩ = h.1 v
      simp [paddedValue,v.2]
    · funext v
      change decide (0 < paddedValue h s v.1) = s v
      have hv := v.2.1
      have he := v.2.2
      simp only [paddedValue, dif_neg hv, dif_neg he]
      cases s v <;> simp
  right_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    change paddedValue (restrict hED hE h) (exteriorSigns h) v = h.1.1 v
    by_cases hv : v.1 ∈ E
    · simp [paddedValue, hv, restrict]
    · simp only [paddedValue, dif_neg hv]
      exact outside_value_of_abs h v hv

/-- Uniform-law transport, without a configuration-dependent multiplicity. -/
theorem uniform_padding_map {D E : Finset (ℤ × ℤ)} (hED : E ⊆ D)
    (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    [Fintype (PaddedHeight D E)] [Nonempty (PaddedHeight D E)] :
    (PMF.uniformOfFintype (Height01 E × (ExteriorOdd D E → Bool))).map
      (paddingEquiv hED hD hE) = PMF.uniformOfFintype (PaddedHeight D E) :=
  map_uniform_equiv (paddingEquiv hED hD hE)

end
end SquareIce.RaySpinka.EvenDomainPadding
