import SquareIce.Probability.DCKMOCrossingComparison
import SquareIce.Probability.DCKMOFixedExteriorRestriction

set_option warningAsError true

/-!
# The crossing comparison between nested finite planar domains

We prove the ordinary-crossing form of the comparison in Duminil-Copin,
Karrila, Manolescu and Oulamara, Corollary 2.7 (DOI 10.4171/jems/1436),
for the uniform square-ice law on induced face graphs at reference level zero. Both the spatial restriction and the
change of the crossing threshold are explicit.
-/

open MeasureTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.RaySpinka.AbsoluteCrossingSelection

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

private lemma exists_list_map_eq_of_mem_image {α β : Type*} (f : α → β) (S : Set α)
    (γ : List β) (hγ : ∀ v ∈ γ, v ∈ f '' S) : ∃ δ : List α, δ.map f = γ := by
  induction γ with
  | nil => exact ⟨[], rfl⟩
  | cons v γ ih =>
    obtain ⟨u, _, rfl⟩ := hγ v (by simp)
    obtain ⟨δ, rfl⟩ := ih (fun w hw => hγ w (List.mem_cons_of_mem _ hw))
    exact ⟨u :: δ, rfl⟩

private lemma isCrossingPath_map_iff {α β : Type*} (f : α → β)
    (hf : Function.Injective f) (S A B : Set α) (r : β → β → Prop) (P : β → Prop)
    (γ : List α) :
    IsCrossingPath (f '' S) (f '' A) (f '' B) r P (γ.map f) ↔
      IsCrossingPath S A B (fun u v => r (f u) (f v)) (P ∘ f) γ := by
  have himage {T : Set α} {u : α} : f u ∈ f '' T ↔ u ∈ T :=
    hf.mem_set_image
  constructor
  · rintro ⟨hne, hhead, hlast, hmem, hchain⟩
    have hne' : γ ≠ [] := by simpa using hne
    refine ⟨hne', ?_, ?_, ?_, (List.isChain_map f).mp hchain⟩
    · exact himage.mp (by simpa only [List.head_map] using hhead)
    · exact himage.mp (by simpa only [List.getLast_map] using hlast)
    · intro v hv
      have hv' := hmem (f v) (List.mem_map.mpr ⟨v, hv, rfl⟩)
      exact ⟨himage.mp hv'.1, hv'.2⟩
  · rintro ⟨hne, hhead, hlast, hmem, hchain⟩
    have hne' : γ.map f ≠ [] := by simpa using hne
    refine ⟨hne', ?_, ?_, ?_, (List.isChain_map f).mpr hchain⟩
    · simpa only [List.head_map] using (himage.mpr hhead)
    · simpa only [List.getLast_map] using (himage.mpr hlast)
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact ⟨himage.mpr (hmem u hu).1, (hmem u hu).2⟩

variable {D E : Set Lattice}

/-- An adjacent crossing in a subdomain is exactly an adjacent crossing in
its image, with the same visited faces and the same height predicate. -/
theorem crossing_image_inclusion_iff (hDE : D ⊆ E) (S A B : Set D) (P : E → Prop) :
    Crossing (Set.inclusion hDE '' S) (Set.inclusion hDE '' A) (Set.inclusion hDE '' B)
      (planarGraph E).Adj P ↔
    Crossing S A B (planarGraph D).Adj (P ∘ Set.inclusion hDE) := by
  let f := Set.inclusion hDE
  have hmap := isCrossingPath_map_iff f (Set.inclusion_injective hDE)
    S A B (planarGraph E).Adj P
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨δ, rfl⟩ := exists_list_map_eq_of_mem_image f S γ
      (fun v hv => (hγ.choose_spec.2.2.1 v hv).1)
    exact ⟨δ, (hmap δ).mp hγ⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨γ.map f, (hmap γ).mpr hγ⟩

namespace NonnegativeExactBoundary

variable [Fintype E] (X : NonnegativeExactBoundary E) [Admissible X.data]

/-- The lifted minimum is shifted by two so its trace is a nonnegative
exact boundary on both domains. -/
def shiftedRaisedHeight : PlanarHeight E :=
  heightTranslate 2 (by decide) (levelRaisedMinimum X 0 X.nonneg).1

lemma shiftedRaisedHeight_nonneg (v : E) : 0 ≤ (shiftedRaisedHeight X).1 v := by
  have h := raisedValue_lower X v
  change 0 ≤ raisedValue X v + 2
  omega

/-- The exact boundary on the inner domain induced by the shifted raised
minimum on the outer domain. -/
abbrev shiftedRaisedRestrictedBoundary (hDE : D ⊆ E) (B : Set D) :
    NonnegativeExactBoundary D :=
  restrictedExactBoundary hDE B (shiftedRaisedHeight X) (shiftedRaisedHeight_nonneg X)

/-- The boundary of the enlarged outer law fixes the exterior and the
separating boundary. -/
def fixedExteriorFaces (hDE : D ⊆ E) (B : Set D) : Set E :=
  Set.inclusion hDE '' B ∪ {v | v.1 ∉ D}

omit [Fintype E] [Admissible X.data] in
lemma subset_fixedExteriorFaces (hDE : D ⊆ E) (B : Set D)
    (hB : ∀ u : D, Set.inclusion hDE u ∈ X.B → u ∈ B) :
    X.B ⊆ fixedExteriorFaces hDE B := by
  intro v hv
  by_cases hd : v.1 ∈ D
  · exact Or.inl ⟨⟨v.1, hd⟩, hB ⟨v.1, hd⟩ hv, rfl⟩
  · exact Or.inr hd

/-- On actual compatible heights, the enlarged exact boundary imposed by
the signed comparison is the exterior condition used for restriction. -/
def shiftedRaisedRestrictionEquiv (hDE : D ⊆ E) (B : Set D)
    (hB : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ B) :
    SignedHom (translatedBoundaryData X (fixedExteriorFaces hDE B)
      (raisedValue X) (fun _ => le_rfl)) ≃
    SignedHom (shiftedRaisedRestrictedBoundary X hDE B).data :=
  (Equiv.subtypeEquivRight fun g => by
    rw [translatedBoundaryData_condition_iff, (fixedExteriorBoundary hDE B
      (shiftedRaisedHeight X) (shiftedRaisedHeight_nonneg X)).signedCondition_data_iff]
    exact forall₂_congr fun _ _ => ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩).trans
      (fixedExteriorRestrictEquiv hDE B hB (shiftedRaisedHeight X) (shiftedRaisedHeight_nonneg X))

lemma shiftedRaisedRestrictionEquiv_apply (hDE : D ⊆ E) (B : Set D)
    (hB : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ B)
    (g : SignedHom (translatedBoundaryData X (fixedExteriorFaces hDE B)
      (raisedValue X) (fun _ => le_rfl))) (v : D) :
    (shiftedRaisedRestrictionEquiv X hDE B hB g).1.1 v = g.1.1 (Set.inclusion hDE v) := rfl

/-- Admissibility of the shifted trace law follows by restriction from
the finite enlarged law. -/
theorem shiftedRaisedRestrictedBoundary_admissible (hDE : D ⊆ E) (B : Set D)
    (hsep : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ B)
    (hB : X.B ⊆ fixedExteriorFaces hDE B) :
    Admissible (shiftedRaisedRestrictedBoundary X hDE B).data := by
  let _ := translatedBoundaryData_admissible X _ hB (raisedValue X) (fun _ => le_rfl)
    (fun _ _ => rfl)
  let e := shiftedRaisedRestrictionEquiv X hDE B hsep
  exact ⟨Finite.of_equiv _ e, Nonempty.map e inferInstance⟩

/-- Restricting the enlarged law transports the exact positive-crossing
probability at level `k + 2` to the shifted trace law. -/
theorem raisedBoundaryCrossingProbability_eq_restricted [Fintype D]
    (hDE : D ⊆ E) (B : Set D)
    (hsep : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ B)
    (hB : X.B ⊆ fixedExteriorFaces hDE B) (S A T : Set D) (k : ℤ) :
    letI : Admissible (shiftedRaisedRestrictedBoundary X hDE B).data :=
      shiftedRaisedRestrictedBoundary_admissible X hDE B hsep hB
    raisedBoundaryCrossingProbability X (fixedExteriorFaces hDE B) hB
      (Set.inclusion hDE '' S) (Set.inclusion hDE '' A) (Set.inclusion hDE '' T)
      (planarGraph E).Adj k =
    (planarSignedUniformMeasure (shiftedRaisedRestrictedBoundary X hDE B).data).real
      (posCrossingEvent S A T (planarGraph D).Adj
        (fun (g : SignedHom (shiftedRaisedRestrictedBoundary X hDE B).data) v => g.1.1 v)
        (k + 2)) := by
  let _ := shiftedRaisedRestrictedBoundary_admissible X hDE B hsep hB
  let C := translatedBoundaryData X (fixedExteriorFaces hDE B) (raisedValue X)
    (fun _ => le_rfl)
  let _ : Admissible C := translatedBoundaryData_admissible X _ hB (raisedValue X)
    (fun _ => le_rfl) (fun _ _ => rfl)
  let e := shiftedRaisedRestrictionEquiv X hDE B hsep
  let A' := posCrossingEvent S A T (planarGraph D).Adj
    (fun (g : SignedHom (shiftedRaisedRestrictedBoundary X hDE B).data) v => g.1.1 v)
    (k + 2)
  have hpre : posCrossingEvent (Set.inclusion hDE '' S) (Set.inclusion hDE '' A)
      (Set.inclusion hDE '' T) (planarGraph E).Adj (fun (g : SignedHom C) v => g.1.1 v)
      (k + 2) = e ⁻¹' A' := by
    ext g
    exact crossing_image_inclusion_iff hDE S A T (fun v => k + 2 ≤ g.1.1 v)
  unfold raisedBoundaryCrossingProbability
  change (planarSignedUniformMeasure C).real _ = _
  rw [hpre]
  exact planarSignedUniformMeasure_real_preimage_equiv e A'

omit [Fintype E] [Admissible X.data] in
/-- The inner boundary agrees with the outer one on the shared faces and
is the least admissible nonnegative boundary with that agreement. -/
def IsMinimalRestrictedBoundary (hDE : D ⊆ E) (Y : NonnegativeExactBoundary D) : Prop :=
  (∀ v ∈ Y.B, Set.inclusion hDE v ∈ X.B → Y.ξ v = X.ξ (Set.inclusion hDE v)) ∧
  ∀ g : PlanarHeight D, (∀ v ∈ Y.B, 0 ≤ g.1 v) →
    (∀ v ∈ Y.B, Set.inclusion hDE v ∈ X.B → g.1 v = X.ξ (Set.inclusion hDE v)) →
    ∀ v ∈ Y.B, Y.ξ v ≤ g.1 v

/-- The least admissible inner boundary is at most two units above the
restriction of the outer raised minimum. Raising the restricted height
to the parity-compatible nonnegative floor leaves every shared
boundary value unchanged. -/
theorem minimalRestrictedBoundary_le_shiftedRaised (hE : OddParityPropagating E)
    (hDE : D ⊆ E) (Y : NonnegativeExactBoundary D)
    (hmin : IsMinimalRestrictedBoundary X hDE Y) (v : D) (hv : v ∈ Y.B) :
    Y.ξ v ≤ (shiftedRaisedRestrictedBoundary X hDE Y.B).ξ v := by
  classical
  let ζ := (levelRaisedMinimum X 0 X.nonneg).1
  let g := planarHeightRestrict hDE ζ ⊔ levelFloor (D := D) 0
  have hg_nonneg (u : D) (_ : u ∈ Y.B) : 0 ≤ g.1 u :=
    (le_levelFloor 0 u).trans (le_max_right _ _)
  have hg_agree (u : D) (_ : u ∈ Y.B) (hu : Set.inclusion hDE u ∈ X.B) :
      g.1 u = X.ξ (Set.inclusion hDE u) := by
    have hζ : ζ.1 (Set.inclusion hDE u) = X.ξ (Set.inclusion hDE u) :=
      raisedValue_eq_on_boundary X (Set.inclusion hDE u) hu
    change max (ζ.1 (Set.inclusion hDE u)) (levelFloorValue 0 u) = _
    rw [hζ, max_eq_left]
    have hnonneg := X.nonneg _ hu
    by_cases heven : EvenVertex u.1
    · simpa [levelFloorValue, heven] using hnonneg
    · have hodd := odd_height_value_of_oddParityPropagating hE ζ (Set.inclusion hDE u) heven
      rw [hζ] at hodd
      obtain ⟨j, hj⟩ := hodd
      have hpos : 1 ≤ X.ξ (Set.inclusion hDE u) := by omega
      simpa [levelFloorValue, heven] using hpos
  have h := hmin.2 g hg_nonneg hg_agree v hv
  refine h.trans ?_
  change max (raisedValue X (Set.inclusion hDE v)) (levelFloorValue 0 v) ≤
    raisedValue X (Set.inclusion hDE v) + 2
  have hfloor := levelFloorValue_le_add_one 0 v
  have hlower := raisedValue_lower X (Set.inclusion hDE v)
  exact max_le (by omega) (by omega)

/-- Compare a trace bounded by the restriction of the shifted raised
height to the law conditioned on that height in the exterior. -/
theorem boundaryCrossingProbability_le_raisedOuter_of_le [Fintype D]
    (hDE : D ⊆ E)
    (Y : NonnegativeExactBoundary D) [Admissible Y.data]
    (horder : ∀ v ∈ Y.B, Y.ξ v ≤ (shiftedRaisedRestrictedBoundary X hDE Y.B).ξ v)
    (hsep : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ Y.B)
    (hB : X.B ⊆ fixedExteriorFaces hDE Y.B) (S A T : Set D) (k : ℤ) :
    (planarSignedUniformMeasure Y.data).real
      (posCrossingEvent S A T (planarGraph D).Adj (fun (g : SignedHom Y.data) v => g.1.1 v)
        (k + 2)) ≤
    raisedBoundaryCrossingProbability X (fixedExteriorFaces hDE Y.B) hB
      (Set.inclusion hDE '' S) (Set.inclusion hDE '' A) (Set.inclusion hDE '' T)
      (planarGraph E).Adj k := by
  let Z := shiftedRaisedRestrictedBoundary X hDE Y.B
  let _ : Admissible Z.data := shiftedRaisedRestrictedBoundary_admissible X hDE Y.B hsep hB
  rw [raisedBoundaryCrossingProbability_eq_restricted X hDE Y.B hsep hB,
    planarSignedUniformMeasure_real, planarSignedUniformMeasure_real]
  let G := posCrossingEvent S A T (planarGraph D).Adj
    (fun (g : PlanarHeight D) (v : D) => g.1 v) (k + 2)
  exact signedHom_cbc Y.data Z.data
    (Y.data_mono rfl horder)
    (eventIndicator G)
    (monotone_eventIndicator (increasing_posCrossingEvent_planarHeight S A T _ (k + 2)))

/-- Boundary pushing when a path touches the original boundary and
the trace lies below the shifted raised height. -/
theorem boundaryCrossingProbability_le_outer_of_contact_of_le [Fintype D]
    (hE : OddParityPropagating E) (hDE : D ⊆ E)
    (Y : NonnegativeExactBoundary D) [Admissible Y.data]
    (horder : ∀ v ∈ Y.B, Y.ξ v ≤ (shiftedRaisedRestrictedBoundary X hDE Y.B).ξ v)
    (hsep : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ Y.B)
    (hshared : ∀ u : D, Set.inclusion hDE u ∈ X.B → u ∈ Y.B)
    (S A T : Set D) (k : ℤ) (hk : 0 < k)
    (hcontact : ∀ γ : List D, IsCrossingPath S A T (planarGraph D).Adj (fun _ => True) γ →
      ∃ v ∈ γ, Set.inclusion hDE v ∈ X.B) :
    (planarSignedUniformMeasure Y.data).real
      (posCrossingEvent S A T (planarGraph D).Adj (fun (g : SignedHom Y.data) v => g.1.1 v) (k + 2)) ≤
    (planarSignedUniformMeasure X.data).real
      (posCrossingEvent (Set.inclusion hDE '' S) (Set.inclusion hDE '' A)
        (Set.inclusion hDE '' T) (planarGraph E).Adj (fun (g : SignedHom X.data) v => g.1.1 v) k) := by
  let hB := subset_fixedExteriorFaces X hDE Y.B hshared
  refine (boundaryCrossingProbability_le_raisedOuter_of_le X hDE Y horder hsep hB
    S A T k).trans ?_
  apply raisedBoundaryAdjacentCrossingProbability_le_pos_of_boundary_contact X hE _ hB _ _ _ k hk
  intro γ hγ
  let f := Set.inclusion hDE
  obtain ⟨δ, rfl⟩ := exists_list_map_eq_of_mem_image f S γ
    (fun v hv => (hγ.choose_spec.2.2.1 v hv).1)
  have hδ := (isCrossingPath_map_iff f (Set.inclusion_injective hDE) S A T
    (planarGraph E).Adj (fun _ => True) δ).mp hγ
  obtain ⟨v, hv, hvB⟩ := hcontact δ hδ
  exact ⟨f v, List.mem_map.mpr ⟨v, hv, rfl⟩, hvB⟩

/-- The ordinary-crossing comparison of Corollary 2.7 on induced face
graphs, for uniform square-ice weights and reference level zero. The inner boundary is the least admissible
nonnegative boundary agreeing with the outer boundary on shared faces. -/
theorem minimalBoundaryCrossingProbability_le_two_mul_outer [Fintype D]
    (hE : OddParityPropagating E) (hDE : D ⊆ E)
    (Y : NonnegativeExactBoundary D) [Admissible Y.data]
    (hmin : IsMinimalRestrictedBoundary X hDE Y)
    (hsep : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ Y.B)
    (hshared : ∀ u : D, Set.inclusion hDE u ∈ X.B → u ∈ Y.B)
    (S A T : Set D) (k : ℤ) (hk : 0 < k) :
    (planarSignedUniformMeasure Y.data).real
      (posCrossingEvent S A T (planarGraph D).Adj (fun (g : SignedHom Y.data) v => g.1.1 v)
        (k + 2)) ≤
    2 * (planarSignedUniformMeasure X.data).real
      (posCrossingEvent (Set.inclusion hDE '' S) (Set.inclusion hDE '' A)
        (Set.inclusion hDE '' T) (planarGraph E).Adj (fun (g : SignedHom X.data) v => g.1.1 v)
        k) := by
  let hB := subset_fixedExteriorFaces X hDE Y.B hshared
  exact (boundaryCrossingProbability_le_raisedOuter_of_le X hDE Y
    (minimalRestrictedBoundary_le_shiftedRaised X hE hDE Y hmin) hsep hB
    S A T k).trans (raisedBoundaryAdjacentCrossingProbability_le_two_mul_pos X hE _ hB _ _ _ k hk)

/-- The domain-change comparison has factor one if every crossing path
in the subdomain meets the original outer boundary. -/
theorem minimalBoundaryCrossingProbability_le_outer_of_boundary_contact [Fintype D]
    (hE : OddParityPropagating E) (hDE : D ⊆ E)
    (Y : NonnegativeExactBoundary D) [Admissible Y.data]
    (hmin : IsMinimalRestrictedBoundary X hDE Y)
    (hsep : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ Y.B)
    (hshared : ∀ u : D, Set.inclusion hDE u ∈ X.B → u ∈ Y.B)
    (S A T : Set D) (k : ℤ) (hk : 0 < k)
    (hcontact : ∀ γ : List D, IsCrossingPath S A T (planarGraph D).Adj (fun _ => True) γ →
      ∃ v ∈ γ, Set.inclusion hDE v ∈ X.B) :
    (planarSignedUniformMeasure Y.data).real
      (posCrossingEvent S A T (planarGraph D).Adj (fun (g : SignedHom Y.data) v => g.1.1 v)
        (k + 2)) ≤
    (planarSignedUniformMeasure X.data).real
      (posCrossingEvent (Set.inclusion hDE '' S) (Set.inclusion hDE '' A)
        (Set.inclusion hDE '' T) (planarGraph E).Adj (fun (g : SignedHom X.data) v => g.1.1 v)
        k) := by
  exact boundaryCrossingProbability_le_outer_of_contact_of_le X hE hDE Y
    (minimalRestrictedBoundary_le_shiftedRaised X hE hDE Y hmin) hsep hshared S A T k hk hcontact

end NonnegativeExactBoundary

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
