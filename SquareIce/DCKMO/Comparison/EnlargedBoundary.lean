import SquareIce.DCKMO.Comparison.MinimumAbsoluteConditioning

set_option warningAsError true

/-!
# Comparison on the enlarged boundary

We use the finite uniform signed law and the signed comparison of boundary
conditions already proved in RaySpinkaPlanarFKG. Adding two makes all the
boundary intervals strictly positive. The lower endpoint is the level-raised
minimum and the upper endpoint is its absolute value, both translated by two.
The original exact boundary is preserved.

Source: Duminil-Copin, Karrila, Manolescu and Oulamara, JEMS 26 (2024),
Proposition 2.6, DOI 10.4171/JEMS/1436. This is the zero-level, same-domain
comparison step. The crossing probability transport and Corollary 2.7 are
separate obligations.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.AbsoluteCrossingSelection

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing.NonnegativeExactBoundary

noncomputable section

variable {D : Set Lattice} [Fintype D]
variable (X : NonnegativeExactBoundary D) [Admissible X.data]

/-- The lower endpoint of the translated boundary intervals. -/
def raisedValue (v : D) : ℤ :=
  (levelRaisedMinimum X 0 X.nonneg).1.1 v

lemma raisedValue_lower (v : D) : -1 ≤ raisedValue X v := by
  simpa only [raisedValue, zero_sub] using levelRaisedMinimum_lower X 0 X.nonneg v

lemma raisedValue_eq_on_boundary (v : D) (hv : v ∈ X.B) :
    raisedValue X v = X.ξ v :=
  levelRaisedMinimum_exact_boundary X 0 X.nonneg v hv

/-- A translated boundary with prescribed lower endpoint and variable upper
endpoint. Off the enlarged boundary there is no height constraint. -/
def translatedBoundaryData (B' : Set D) (u : D → ℤ)
    (hu : ∀ v, raisedValue X v ≤ u v) : PlanarBoundaryData D where
  Bpos := B'
  Bsym := ∅
  lower v := (raisedValue X v + 2 : ℤ)
  upper v := (u v + 2 : ℤ)
  ordered v := WithBotTop.coe_le_coe.mpr (by have := hu v; omega)
  disjoint := by simp
  positive := by
    intro v _ z hz
    change (↑(raisedValue X v + 2) : EInt) ≤ (z : EInt) ∧
      (z : EInt) ≤ (↑(u v + 2) : EInt) at hz
    have hz' := WithBotTop.coe_le_coe.mp hz.1
    change 1 ≤ z
    have h := raisedValue_lower X v
    omega
  symmetric := by simp

lemma translatedBoundaryData_condition_iff (B' : Set D) (u : D → ℤ)
    (hu : ∀ v, raisedValue X v ≤ u v) (g : PlanarHeight D) :
    SignedCondition (translatedBoundaryData X B' u hu) g ↔
      ∀ v ∈ B', raisedValue X v + 2 ≤ g.1 v ∧ g.1 v ≤ u v + 2 := by
  constructor
  · intro hg v hv
    have hv' : v ∈ (translatedBoundaryData X B' u hu).boundary := by
      simp [PlanarBoundaryData.boundary, translatedBoundaryData, hv]
    have h := hg v hv'
    change (↑(raisedValue X v + 2) : EInt) ≤ (g.1 v : EInt) ∧
      (g.1 v : EInt) ≤ (↑(u v + 2) : EInt) at h
    exact ⟨WithBotTop.coe_le_coe.mp h.1, WithBotTop.coe_le_coe.mp h.2⟩
  · intro hg v hv
    have hv' : v ∈ B' := by
      simpa [PlanarBoundaryData.boundary, translatedBoundaryData] using hv
    have h := hg v hv'
    change (↑(raisedValue X v + 2) : EInt) ≤ (g.1 v : EInt) ∧
      (g.1 v : EInt) ≤ (↑(u v + 2) : EInt)
    exact ⟨WithBotTop.coe_le_coe.mpr h.1, WithBotTop.coe_le_coe.mpr h.2⟩

/-- Translation by minus two preserves the old exact boundary, provided the
upper endpoint coincides there with the lower endpoint. -/
def untranslateBoundaryHom (B' : Set D) (hB : X.B ⊆ B')
    (u : D → ℤ) (hu : ∀ v, raisedValue X v ≤ u v)
    (huB : ∀ v ∈ X.B, u v = raisedValue X v)
    (g : SignedHom (translatedBoundaryData X B' u hu)) : SignedHom X.data where
  val := heightTranslate (-2) (by norm_num) g.1
  property := by
    apply (X.signedCondition_data_iff _).mpr
    intro v hv
    have hg := (translatedBoundaryData_condition_iff X B' u hu g.1).mp g.2 v (hB hv)
    have he := huB v hv
    have hm := raisedValue_eq_on_boundary X v hv
    change g.1.1 v + -2 = X.ξ v
    omega

/-- Admissibility of the translated laws is inherited from the actual old
finite law; the translated raised minimum is a compatible witness. -/
theorem translatedBoundaryData_admissible (B' : Set D) (hB : X.B ⊆ B')
    (u : D → ℤ) (hu : ∀ v, raisedValue X v ≤ u v)
    (huB : ∀ v ∈ X.B, u v = raisedValue X v) :
    Admissible (translatedBoundaryData X B' u hu) where
  finite := Finite.of_injective (untranslateBoundaryHom X B' hB u hu huB) (by
    intro g k he
    apply Subtype.ext
    apply Subtype.ext
    funext v
    have h := congrArg (fun a : SignedHom X.data => a.1.1 v) he
    change g.1.1 v + -2 = k.1.1 v + -2 at h
    omega)
  nonempty := ⟨⟨heightTranslate 2 (by norm_num) (levelRaisedMinimum X 0 X.nonneg).1, by
    apply (translatedBoundaryData_condition_iff X B' u hu _).mpr
    intro v _
    change raisedValue X v + 2 ≤ raisedValue X v + 2 ∧
      raisedValue X v + 2 ≤ u v + 2
    exact ⟨le_rfl, add_le_add_left (hu v) 2⟩⟩⟩

/-- The signed interval law has precisely the translated restricted
absolute-height configurations, with no extra configurations at odd faces. -/
def translatedMinimumAbsoluteEquiv (hD : OddParityPropagating D)
    (B' : Set D) (hB : X.B ⊆ B') :
    {h : SignedHom X.data // absoluteOfSignedHom X.data h ∈ minimumAbsoluteEvent X B'} ≃
      SignedHom (translatedBoundaryData X B' (fun v => |raisedValue X v|)
        (fun v => le_abs_self (raisedValue X v))) where
  toFun h := ⟨heightTranslate 2 (by norm_num) h.1.1, by
    apply (translatedBoundaryData_condition_iff X B' _ _ _).mpr
    intro v hv
    have he := (mem_minimumAbsoluteEvent_iff X hD B' _).mp h.2 v hv
    change |h.1.1.1 v| = |raisedValue X v| at he
    have hl := levelRaisedMinimum_zero_le_of_abs_eq X h.1 v he
    change raisedValue X v + 2 ≤ h.1.1.1 v + 2 ∧
      h.1.1.1 v + 2 ≤ |raisedValue X v| + 2
    exact ⟨add_le_add_left hl 2,
      add_le_add_left ((le_abs_self _).trans_eq he) 2⟩⟩
  invFun g := by
    have huB : ∀ v ∈ X.B, |raisedValue X v| = raisedValue X v := by
      intro v hv
      rw [raisedValue_eq_on_boundary X v hv]
      exact abs_of_nonneg (X.nonneg v hv)
    let h := untranslateBoundaryHom X B' hB (fun v => |raisedValue X v|)
      (fun v => le_abs_self (raisedValue X v)) huB g
    refine ⟨h, ?_⟩
    intro v hv
    have hg := (translatedBoundaryData_condition_iff X B' _ _ g.1).mp g.2 v hv
    change |g.1.1 v + -2| ≤ |raisedValue X v|
    apply abs_le.mpr
    have hl := neg_abs_le (raisedValue X v)
    omega
  left_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext v
    change h.1.1.1 v + 2 + -2 = h.1.1.1 v
    omega
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    change g.1.1 v + -2 + 2 = g.1.1 v
    omega

/-- Comparison with the exact raised boundary, on the same finite domain,
for every increasing signed-height observable. -/
theorem translatedMinimumBoundary_compare (B' : Set D) (hB : X.B ⊆ B')
    (F : PlanarHeight D → ℝ) (hF : Monotone F) :
    let C := translatedBoundaryData X B' (raisedValue X) (fun _ => le_rfl)
    let C' := translatedBoundaryData X B' (fun v => |raisedValue X v|)
      (fun v => le_abs_self (raisedValue X v))
    letI : Admissible C := translatedBoundaryData_admissible X B' hB _ _ (fun _ _ => rfl)
    letI : Admissible C' := translatedBoundaryData_admissible X B' hB _ _ (by
      intro v hv
      rw [raisedValue_eq_on_boundary X v hv]
      exact abs_of_nonneg (X.nonneg v hv))
    (∑ g : SignedHom C, F g.1) / (Fintype.card (SignedHom C) : ℝ) ≤
      (∑ g : SignedHom C', F g.1) / (Fintype.card (SignedHom C') : ℝ) := by
  let C := translatedBoundaryData X B' (raisedValue X) (fun _ => le_rfl)
  let C' := translatedBoundaryData X B' (fun v => |raisedValue X v|)
    (fun v => le_abs_self (raisedValue X v))
  let _ : Admissible C := translatedBoundaryData_admissible X B' hB _ _ (fun _ _ => rfl)
  let _ : Admissible C' := translatedBoundaryData_admissible X B' hB _ _ (by
    intro v hv
    rw [raisedValue_eq_on_boundary X v hv]
    exact abs_of_nonneg (X.nonneg v hv))
  have hCC' : SignedBoundaryOrder C C' := by
    refine ⟨rfl, fun _ => le_rfl, ?_⟩
    intro v
    exact WithBotTop.coe_le_coe.mpr (add_le_add_left (le_abs_self (raisedValue X v)) 2)
  exact signedHom_cbc C C' hCC' F hF

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing.NonnegativeExactBoundary
