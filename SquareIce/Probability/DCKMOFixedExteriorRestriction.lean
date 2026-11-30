import SquareIce.Probability.DCKMOBoundaryPushing

set_option warningAsError true

/-!
# Restriction of the uniform planar law with a fixed exterior

We identify the signed finite law obtained by fixing the exterior of a
subdomain and its boundary with the uniform signed law on the subdomain.
The boundary contains every face of the subdomain incident to a face in
the exterior. Exact nonnegative boundary values suffice for the translated
minimum in Duminil-Copin, Karrila, Manolescu and Oulamara, Corollary 2.7.
-/

open scoped BigOperators
open MeasureTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.AbsoluteCrossingSelection
open SquareIce.RaySpinka.SignedCrossingSign

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

variable {D E : Set Lattice}

/-- Exact values on the inner boundary, copied from the reference height. -/
def restrictedExactBoundary (hDE : D ⊆ E) (B : Set D)
    (H : PlanarHeight E) (hH : ∀ v, 0 ≤ H.1 v) : NonnegativeExactBoundary D where
  B := B
  ξ v := H.1 (Set.inclusion hDE v)
  nonneg v _ := hH (Set.inclusion hDE v)

/-- The exterior and the inner boundary fixed to the reference height. -/
def fixedExteriorBoundary (hDE : D ⊆ E) (B : Set D)
    (H : PlanarHeight E) (hH : ∀ v, 0 ≤ H.1 v) : NonnegativeExactBoundary E where
  B := Set.inclusion hDE '' B ∪ {v | v.1 ∉ D}
  ξ := H.1
  nonneg v _ := hH v

/-- Restrict a planar height to an induced subdomain. -/
def planarHeightRestrict (hDE : D ⊆ E) (h : PlanarHeight E) : PlanarHeight D where
  val := RaySpinkaGeneralHeight.restrictToSubset hDE h.1
  property := ⟨RaySpinkaGeneralHeight.isHeightOn_restrict hDE h.2.1,
    fun _ hv => h.2.2 _ hv⟩

/-- Paste an inner height to an outer height along a separating boundary
on which they agree. The two heights may have arbitrary signs. -/
def planarHeightPaste (hDE : D ⊆ E) (B : Set D)
    (hB : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ B)
    (H : PlanarHeight E) (g : PlanarHeight D)
    (hmatch : ∀ u ∈ B, g.1 u = H.1 (Set.inclusion hDE u)) : PlanarHeight E := by
  classical
  let height (v : E) : ℤ := if hv : v.1 ∈ D then g.1 ⟨v.1, hv⟩ else H.1 v
  have hinside (v : E) (hv : v.1 ∈ D) : height v = g.1 ⟨v.1, hv⟩ := by
    simp [height, hv]
  have houtside (v : E) (hv : v.1 ∉ D) : height v = H.1 v := by
    simp [height, hv]
  refine ⟨height, ⟨?_, ?_⟩⟩
  · intro u v huv
    by_cases hu : u.1 ∈ D <;> by_cases hv : v.1 ∈ D
    · rw [hinside u hu, hinside v hv]
      exact g.2.1 (v := ⟨u.1, hu⟩) (w := ⟨v.1, hv⟩) huv
    · rw [hinside u hu, houtside v hv, hmatch _ (hB ⟨u.1, hu⟩ v hv huv)]
      exact H.2.1 huv
    · have hvu : ColoringAdjacent v.1 u.1 :=
        (show RaySpinkaGeneralHeight.latticeGraph.Adj u.1 v.1 from huv).symm
      rw [houtside u hu, hinside v hv, hmatch _ (hB ⟨v.1, hv⟩ u hu hvu)]
      exact H.2.1 huv
    · rw [houtside u hu, houtside v hv]
      exact H.2.1 huv
  · intro v hv
    by_cases hD : v.1 ∈ D
    · rw [hinside v hD]
      exact g.2.2 ⟨v.1, hD⟩ hv
    · rw [houtside v hD]
      exact H.2.2 v hv

@[simp] theorem planarHeightPaste_apply_inside (hDE : D ⊆ E) (B : Set D)
    (hB : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ B)
    (H : PlanarHeight E) (g : PlanarHeight D)
    (hmatch : ∀ u ∈ B, g.1 u = H.1 (Set.inclusion hDE u)) (u : D) :
    (planarHeightPaste hDE B hB H g hmatch).1 (Set.inclusion hDE u) = g.1 u := by
  classical
  exact dif_pos u.2

@[simp] theorem planarHeightPaste_apply_outside (hDE : D ⊆ E) (B : Set D)
    (hB : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ B)
    (H : PlanarHeight E) (g : PlanarHeight D)
    (hmatch : ∀ u ∈ B, g.1 u = H.1 (Set.inclusion hDE u)) (v : E) (hv : v.1 ∉ D) :
    (planarHeightPaste hDE B hB H g hmatch).1 v = H.1 v := by
  classical
  exact dif_neg hv

/-- Restricting a signed height with a fixed exterior and extending by the
reference height are inverse bijections of the actual finite-law supports. -/
def fixedExteriorRestrictEquiv (hDE : D ⊆ E) (B : Set D)
    (hB : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ B)
    (H : PlanarHeight E) (hH : ∀ v, 0 ≤ H.1 v) :
    SignedHom (fixedExteriorBoundary hDE B H hH).data ≃
      SignedHom (restrictedExactBoundary hDE B H hH).data where
  toFun h := ⟨planarHeightRestrict hDE h.1, by
    apply ((restrictedExactBoundary hDE B H hH).signedCondition_data_iff _).mpr
    intro v hv
    exact ((fixedExteriorBoundary hDE B H hH).signedCondition_data_iff _).mp h.2
      _ (Or.inl ⟨v, hv, rfl⟩)⟩
  invFun g := by
    have hfixed (u : D) (hu : u ∈ B) : g.1.1 u = H.1 (Set.inclusion hDE u) :=
      ((restrictedExactBoundary hDE B H hH).signedCondition_data_iff _).mp g.2 u hu
    refine ⟨planarHeightPaste hDE B hB H g.1 hfixed, ?_⟩
    apply ((fixedExteriorBoundary hDE B H hH).signedCondition_data_iff _).mpr
    intro v hv
    change (planarHeightPaste hDE B hB H g.1 hfixed).1 v = H.1 v
    rcases hv with ⟨u, hu, rfl⟩ | hv
    · rw [planarHeightPaste_apply_inside]
      exact hfixed u hu
    · exact planarHeightPaste_apply_outside hDE B hB H g.1 hfixed v hv
  left_inv h := by
    classical
    apply Subtype.ext
    apply Subtype.ext
    funext v
    change (if hv : v.1 ∈ D then h.1.1 (Set.inclusion hDE ⟨v.1, hv⟩)
      else H.1 v) = h.1.1 v
    by_cases hv : v.1 ∈ D
    · exact dif_pos hv
    · rw [dif_neg hv]
      exact (((fixedExteriorBoundary hDE B H hH).signedCondition_data_iff _).mp h.2
        v (Or.inr hv)).symm
  right_inv g := by
    classical
    apply Subtype.ext
    apply Subtype.ext
    funext v
    change (if hv : v.1 ∈ D then g.1.1 ⟨v.1, hv⟩ else H.1
      (Set.inclusion hDE v)) = g.1.1 v
    exact dif_pos v.2

/-- The smaller law is finite and nonempty whenever the corresponding
larger fixed-exterior law is finite and nonempty. -/
theorem restrictedExactBoundary_admissible (hDE : D ⊆ E) (B : Set D)
    (hB : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ B)
    (H : PlanarHeight E) (hH : ∀ v, 0 ≤ H.1 v)
    [Admissible (fixedExteriorBoundary hDE B H hH).data] :
    Admissible (restrictedExactBoundary hDE B H hH).data where
  finite := Finite.of_equiv _ (fixedExteriorRestrictEquiv hDE B hB H hH)
  nonempty := Nonempty.map (fixedExteriorRestrictEquiv hDE B hB H hH) inferInstance

/-- An equivalence of signed supports transports normalized uniform
probabilities between the corresponding planar laws. -/
theorem planarSignedUniformMeasure_real_preimage_equiv {D E : Set Lattice}
    [Fintype D] [Fintype E] {C : PlanarBoundaryData D} {C' : PlanarBoundaryData E}
    [Admissible C] [Admissible C'] (e : SignedHom C ≃ SignedHom C')
    (A : Set (SignedHom C')) :
    (planarSignedUniformMeasure C).real (e ⁻¹' A) =
      (planarSignedUniformMeasure C').real A := by
  rw [planarSignedUniformMeasure_real, planarSignedUniformMeasure_real]
  simp only [eventIndicator_preimage]
  rw [Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e (eventIndicator A)

/-- Exact normalized law of the restriction, stated on every event of the
actual admissible signed heights on the subdomain. -/
theorem fixedExterior_real_preimage (hDE : D ⊆ E) [Fintype D] [Fintype E] (B : Set D)
    (hB : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ B)
    (H : PlanarHeight E) (hH : ∀ v, 0 ≤ H.1 v)
    [Admissible (fixedExteriorBoundary hDE B H hH).data]
    (A : Set (SignedHom (restrictedExactBoundary hDE B H hH).data)) :
    letI : Admissible (restrictedExactBoundary hDE B H hH).data :=
      restrictedExactBoundary_admissible hDE B hB H hH
    (planarSignedUniformMeasure (fixedExteriorBoundary hDE B H hH).data).real
      ((fixedExteriorRestrictEquiv hDE B hB H hH) ⁻¹' A) =
        (planarSignedUniformMeasure (restrictedExactBoundary hDE B H hH).data).real A := by
  let _ := restrictedExactBoundary_admissible hDE B hB H hH
  exact planarSignedUniformMeasure_real_preimage_equiv
    (fixedExteriorRestrictEquiv hDE B hB H hH) A

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
