import SquareIce.RaySpinka.Finite.EvenDomainPadding
import SquareIce.Components.Signs.SpinSigns

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! Exact signed exterior fibres at a discovered level circuit. A boundary
level divisible by six is removed by translation without changing colours.
Both absolute observations and subsequent signed observations are retained
outside the current strict interior. -/
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka.SignedExteriorSplice
open SquareIce SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.ExactAbsoluteObservation
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Vertices on which the signed height is retained. -/
def Retained {D E : Finset (ℤ × ℤ)} (v : D) : Prop :=
  v.1 ∉ E ∨ ∃ hv : v.1 ∈ E, (⟨v.1,hv⟩ : E) ∈ internalBoundary E

/-- The literal exterior fibre of the uniform larger height law. -/
abbrev ExteriorFibre {D E : Finset (ℤ × ℤ)} (h : Height01 D) :=
  {g : Height01 D // ∀ v : D, Retained (E := E) v → g.1 v = h.1 v}

variable {D E : Finset (ℤ × ℤ)}

/-- Signed boundary of the smaller domain has one integer level. -/
def LevelOnBoundary (hED : E ⊆ D) (h : Height01 D) (H : ℤ) : Prop :=
  ∀ v ∈ internalBoundary E, h.1 ⟨v.1,hED v.2⟩ = H

/-- Translate the smaller zero-boundary height by the actual revealed level. -/
def spliceValue (h : Height01 D) (k : Height01 E) (H : ℤ) (v : D) : ℤ :=
  if hv : v.1 ∈ E then k.1 ⟨v.1,hv⟩ + H else h.1 v

private lemma adjacent_symm {v w : ℤ × ℤ} (h : ColoringAdjacent v w) :
    ColoringAdjacent w v := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

lemma spliceValue_retained (hED : E ⊆ D) (hE : EvenBoundary E)
    (h : Height01 D) (H : ℤ) (hH : LevelOnBoundary hED h H)
    (k : Height01 E) (v : D) (hv : Retained (E := E) v) :
    spliceValue h k H v = h.1 v := by
  rcases hv with hn | ⟨he,hb⟩
  · simp [spliceValue,hn]
  · have hz := height_boundary_zero hE k ⟨v.1,he⟩ hb
    have hlev := hH ⟨v.1,he⟩ hb
    simpa [spliceValue,he,hz] using hlev.symm

lemma spliceValue_unit (hED : E ⊆ D) (hE : EvenBoundary E)
    (h : Height01 D) (H : ℤ) (hH : LevelOnBoundary hED h H)
    (k : Height01 E) (v w : D) (ha : ColoringAdjacent v.1 w.1) :
    |spliceValue h k H v - spliceValue h k H w| = 1 := by
  by_cases hv : v.1 ∈ E
  · by_cases hw : w.1 ∈ E
    · have he := k.2.1 ⟨v.1,hv⟩ ⟨w.1,hw⟩ ha
      simpa [spliceValue,hv,hw] using he
    · have hb := boundary_of_adjacent_outside hv hw ha
      rw [spliceValue_retained hED hE h H hH k v (Or.inr ⟨hv,hb⟩),
        spliceValue_retained hED hE h H hH k w (Or.inl hw)]
      exact h.2.1 v w ha
  · by_cases hw : w.1 ∈ E
    · have hb := boundary_of_adjacent_outside hw hv (adjacent_symm ha)
      rw [spliceValue_retained hED hE h H hH k v (Or.inl hv),
        spliceValue_retained hED hE h H hH k w (Or.inr ⟨hw,hb⟩)]
      exact h.2.1 v w ha
    · rw [spliceValue_retained hED hE h H hH k v (Or.inl hv),
        spliceValue_retained hED hE h H hH k w (Or.inl hw)]
      exact h.2.1 v w ha

/-- A whole interior resample leaves the actual signed exterior unchanged. -/
def splice (hED : E ⊆ D) (hE : EvenBoundary E)
    (h : Height01 D) (H : ℤ) (hH : LevelOnBoundary hED h H)
    (k : Height01 E) : ExteriorFibre (E := E) h := by
  refine ⟨⟨spliceValue h k H, spliceValue_unit hED hE h H hH k, ?_⟩,
    spliceValue_retained hED hE h H hH k⟩
  intro v hv
  have hr : Retained (E := E) v := by
    by_cases he : v.1 ∈ E
    · exact Or.inr ⟨he,boundary_restrict hED v hv he⟩
    · exact Or.inl he
  rw [spliceValue_retained hED hE h H hH k v hr]
  exact h.2.2 v hv

/-- Recover the zero-boundary smaller height from a member of the fibre. -/
def normalize (hED : E ⊆ D) (hE : EvenBoundary E)
    (h : Height01 D) (H : ℤ) (hH : LevelOnBoundary hED h H)
    (g : ExteriorFibre (E := E) h) : Height01 E := by
  refine ⟨fun v => g.1.1 ⟨v.1,hED v.2⟩ - H, ?_, ?_⟩
  · intro v w ha
    simpa using g.1.2.1 ⟨v.1,hED v.2⟩ ⟨w.1,hED w.2⟩ ha
  · intro v hv
    have hg := g.2 ⟨v.1,hED v.2⟩ (Or.inr ⟨v.2,hv⟩)
    change g.1.1 ⟨v.1,hED v.2⟩ - H = height01 v.1
    rw [hg,hH v hv,sub_self]
    simp [height01,hE v hv]

/-- Exact bijection, so the conditional uniform law is not a weighted
survival-conditioned law. -/
def exteriorFibreEquiv (hED : E ⊆ D) (hE : EvenBoundary E)
    (h : Height01 D) (H : ℤ) (hH : LevelOnBoundary hED h H) :
    Height01 E ≃ ExteriorFibre (E := E) h where
  toFun := splice hED hE h H hH
  invFun := normalize hED hE h H hH
  left_inv k := by
    apply Subtype.ext
    funext v
    change spliceValue h k H ⟨v.1,hED v.2⟩ - H = k.1 v
    simp [spliceValue,v.2]
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    change spliceValue h (normalize hED hE h H hH g) H v = g.1.1 v
    by_cases hv : v.1 ∈ E
    · simp [spliceValue,hv,normalize]
    · rw [spliceValue_retained hED hE h H hH _ v (Or.inl hv)]
      exact (g.2 v (Or.inl hv)).symm

/-- Every extra absolute observation on the retained set is constant on this
entire fibre. It cannot reweight the new interior law. -/
theorem abs_observation_preserved (h : Height01 D)
    (g : ExteriorFibre (E := E) h) (S : Set D)
    (hS : ∀ v ∈ S, Retained (E := E) v) :
    ∀ v ∈ S, |g.1.1 v| = |h.1 v| := by
  intro v hv
  rw [g.2 v (hS v hv)]

/-- The complete signed exterior conditional law is the uniform smaller
height law transported by the literal splice. -/
theorem uniform_splice_map (hED : E ⊆ D) (hE : EvenBoundary E)
    (h : Height01 D) (H : ℤ) (hH : LevelOnBoundary hED h H)
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    [Fintype (ExteriorFibre (E := E) h)] [Nonempty (ExteriorFibre (E := E) h)] :
    (PMF.uniformOfFintype (Height01 E)).map (exteriorFibreEquiv hED hE h H hH) =
      PMF.uniformOfFintype (ExteriorFibre (E := E) h) :=
  map_uniform_equiv (exteriorFibreEquiv hED hE h H hH)

/-- Different revealed multiples of six have the same effect on colours.
One common normalized interior makes every colour in E agree at once. -/
theorem splice_color_agreement {D' : Finset (ℤ × ℤ)} (hED : E ⊆ D)
    (hED' : E ⊆ D') (h : Height01 D) (h' : Height01 D')
    (k : Height01 E) (m n : ℤ) (v : E) :
    (spliceValue h k (6*m) ⟨v.1,hED v.2⟩ : ZMod 3) =
      (spliceValue h' k (6*n) ⟨v.1,hED' v.2⟩ : ZMod 3) := by
  simp only [spliceValue,dif_pos v.2,Int.cast_add,Int.cast_mul]
  have h6 : ((6 : ℤ) : ZMod 3) = 0 := by decide
  simp only [h6, zero_mul, add_zero]

end
end SquareIce.RaySpinka.SignedExteriorSplice
