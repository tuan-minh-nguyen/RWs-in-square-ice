import SquareIce.Components.Annuli.ContinuousSquareAnnulusPolygon
import SquareIce.InfiniteVolume.Basic

/-! # Filled bounded subsets of the plane -/

open Set Metric

namespace SquareIce

/-- A face in a centred box can be joined to its centre by nearest-neighbour
steps inside the same box. -/
theorem reflTransGen_adjacent_mem_centeredFaceBox
    (x : ℤ × ℤ) (r : ℕ) {y : ℤ × ℤ} (hy : y ∈ centeredFaceBox x r) :
    Relation.ReflTransGen
      (fun u v => Adjacent u v ∧ u ∈ centeredFaceBox x r ∧ v ∈ centeredFaceBox x r)
      x y := by
  let dist (z : ℤ × ℤ) := (z.1 - x.1).natAbs + (z.2 - x.2).natAbs
  have hc : ∀ n : ℕ, ∀ z ∈ centeredFaceBox x r, dist z = n →
      Relation.ReflTransGen
        (fun u v => Adjacent u v ∧ u ∈ centeredFaceBox x r ∧ v ∈ centeredFaceBox x r)
        x z := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z hz hn
      rcases eq_or_ne z x with rfl | hne
      · exact .refl
      have hstep : ∃ w ∈ centeredFaceBox x r, dist w < n ∧ Adjacent w z := by
        rw [mem_centeredFaceBox] at hz
        change (z.1 - x.1).natAbs + (z.2 - x.2).natAbs = n at hn
        rcases lt_trichotomy x.1 z.1 with h₁ | h₁ | h₁
        · refine ⟨(z.1 - 1, z.2), ?_, ?_, Or.inl ?_⟩
          · rw [mem_centeredFaceBox]
            omega
          · dsimp [dist]
            omega
          · apply Prod.ext <;> simp
        · rcases lt_trichotomy x.2 z.2 with h₂ | h₂ | h₂
          · refine ⟨(z.1, z.2 - 1), ?_, ?_, Or.inr (Or.inr (Or.inl ?_))⟩
            · rw [mem_centeredFaceBox]
              omega
            · dsimp [dist]
              omega
            · apply Prod.ext <;> simp
          · exact (hne (Prod.ext h₁.symm h₂.symm)).elim
          · refine ⟨(z.1, z.2 + 1), ?_, ?_, Or.inr (Or.inr (Or.inr ?_))⟩
            · rw [mem_centeredFaceBox]
              omega
            · dsimp [dist]
              omega
            · apply Prod.ext <;> simp
        · refine ⟨(z.1 + 1, z.2), ?_, ?_, Or.inr (Or.inl ?_)⟩
          · rw [mem_centeredFaceBox]
            omega
          · dsimp [dist]
            omega
          · apply Prod.ext <;> simp
      obtain ⟨w, hw, hd, ha⟩ := hstep
      exact (ih (dist w) hd w hw rfl).tail ⟨ha, hw, hz⟩
  exact hc (dist y) y hy rfl

end SquareIce

namespace SquareIce.TorusLimit

open InfiniteVolume

/-- A face in the lattice box belongs to the same closed planar box. -/
theorem toReal_mem_closedBall_of_mem_centeredFaceBox
    {seed v : Lattice} {R : ℕ} (hv : v ∈ centeredFaceBox seed R) :
    Pick.toReal v ∈ closedBall (Pick.toReal seed) (R : ℝ) := by
  rw [mem_centeredFaceBox] at hv
  have hx : |v.1 - seed.1| ≤ (R : ℤ) := abs_le.mpr hv.1
  have hy : |v.2 - seed.2| ≤ (R : ℤ) := abs_le.mpr hv.2
  simp only [mem_closedBall, Prod.dist_eq, Real.dist_eq, Pick.toReal, max_le_iff]
  exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩

private theorem isPreconnected_compl_planarClosedBall (c : ℝ × ℝ) (r : ℝ) :
    IsPreconnected (closedBall c r)ᶜ := by
  let right : Set (ℝ × ℝ) := {p | c.1 + r < p.1}
  let top : Set (ℝ × ℝ) := {p | c.2 + r < p.2}
  let left : Set (ℝ × ℝ) := {p | p.1 < c.1 - r}
  let bottom : Set (ℝ × ℝ) := {p | p.2 < c.2 - r}
  have hfst : IsLinearMap ℝ (Prod.fst : ℝ × ℝ → ℝ) :=
    (LinearMap.fst ℝ ℝ ℝ).isLinear
  have hsnd : IsLinearMap ℝ (Prod.snd : ℝ × ℝ → ℝ) :=
    (LinearMap.snd ℝ ℝ ℝ).isLinear
  have hr : IsPreconnected right := (convex_halfSpace_gt hfst _).isPreconnected
  have ht : IsPreconnected top := (convex_halfSpace_gt hsnd _).isPreconnected
  have hl : IsPreconnected left := (convex_halfSpace_lt hfst _).isPreconnected
  have hb : IsPreconnected bottom := (convex_halfSpace_lt hsnd _).isPreconnected
  have hrt : (right ∩ top).Nonempty := by
    refine ⟨(c.1 + r + 1, c.2 + r + 1), ?_, ?_⟩ <;>
      simp only [right, top, mem_ofPred_eq] <;> linarith
  have hrtl : ((right ∪ top) ∩ left).Nonempty := by
    refine ⟨(c.1 - r - 1, c.2 + r + 1), Or.inr ?_, ?_⟩ <;>
      simp only [top, left, mem_ofPred_eq] <;> linarith
  have hrtlb : (((right ∪ top) ∪ left) ∩ bottom).Nonempty := by
    refine ⟨(c.1 - r - 1, c.2 - r - 1), Or.inr ?_, ?_⟩ <;>
      simp only [left, bottom, mem_ofPred_eq] <;> linarith
  have heq : (closedBall c r)ᶜ = ((right ∪ top) ∪ left) ∪ bottom := by
    ext p
    simp only [mem_compl_iff, mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff,
      abs_le, mem_union, right, top, left, bottom, mem_ofPred_eq]
    simp only [not_and_or, not_le]
    constructor
    · rintro ((hl' | hr') | (hb' | ht'))
      · exact Or.inl (Or.inr (by linarith))
      · exact Or.inl (Or.inl (Or.inl (by linarith)))
      · exact Or.inr (by linarith)
      · exact Or.inl (Or.inl (Or.inr (by linarith)))
    · rintro (((hr' | ht') | hl') | hb')
      · exact Or.inl (Or.inr (by linarith))
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inl (Or.inl (by linarith))
      · exact Or.inr (Or.inl (by linarith))
  rw [heq]
  exact IsPreconnected.union' hrtlb
    (IsPreconnected.union' hrtl (IsPreconnected.union' hrt hr ht) hl) hb

private theorem not_isBounded_compl_planarClosedBall (c : ℝ × ℝ) (r : ℝ) :
    ¬ Bornology.IsBounded (closedBall c r)ᶜ := by
  intro h
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall c).mp h
  let a := max 0 (max R r) + 1
  have ha : 0 ≤ a := by dsimp [a]; linarith [le_max_left (0 : ℝ) (max R r)]
  have hra : r < a := by dsimp [a]; linarith [le_max_right R r, le_max_right (0 : ℝ) (max R r)]
  have hRa : R < a := by dsimp [a]; linarith [le_max_left R r, le_max_right (0 : ℝ) (max R r)]
  let p := (c.1 + a, c.2)
  have hdist : dist p c = a := by
    simp [p, Prod.dist_eq, abs_of_nonneg ha, max_eq_left ha]
  have hp : p ∈ (closedBall c r)ᶜ := by
    simpa only [mem_compl_iff, mem_closedBall, hdist, not_le] using hra
  exact (not_le_of_gt hRa) (by simpa only [mem_closedBall, hdist] using hR hp)

private theorem not_isBounded_connectedComponentIn_of_outside
    {K : Set (ℝ × ℝ)} {c : ℝ × ℝ} {r : ℝ} {p : ℝ × ℝ}
    (hK : K ⊆ closedBall c r) (hp : p ∈ (closedBall c r)ᶜ) :
    ¬ Bornology.IsBounded (connectedComponentIn Kᶜ p) := by
  intro h
  exact not_isBounded_compl_planarClosedBall c r
    (h.subset ((isPreconnected_compl_planarClosedBall c r).subset_connectedComponentIn
      hp (compl_subset_compl.mpr hK)))

/-- A bounded complementary component of a set in a closed box lies entirely
inside that box. -/
theorem connectedComponentIn_subset_closedBall_of_isBounded
    {K : Set (ℝ × ℝ)} {c p : ℝ × ℝ} {r : ℝ}
    (hK : K ⊆ closedBall c r)
    (hp : Bornology.IsBounded (connectedComponentIn Kᶜ p)) :
    connectedComponentIn Kᶜ p ⊆ closedBall c r := by
  intro q hq
  by_contra hout
  exact not_isBounded_connectedComponentIn_of_outside hK hout
    (by rwa [← connectedComponentIn_eq hq])

/-- The closure of the region together with all bounded components of the
complement of the closure. -/
def filledPlanarRegion (C : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | Bornology.IsBounded (connectedComponentIn (closure C)ᶜ p)}

theorem subset_filledPlanarRegion (C : Set (ℝ × ℝ)) : C ⊆ filledPlanarRegion C := by
  intro p hp
  change Bornology.IsBounded (connectedComponentIn (closure C)ᶜ p)
  rw [connectedComponentIn_eq_empty (by simpa only [mem_compl_iff, not_not] using subset_closure hp)]
  exact Bornology.isBounded_empty

theorem filledPlanarRegion_subset_closedBall {C : Set (ℝ × ℝ)} {c : ℝ × ℝ} {r : ℝ}
    (hC : C ⊆ closedBall c r) : filledPlanarRegion C ⊆ closedBall c r := by
  intro p hp
  by_contra h
  exact not_isBounded_connectedComponentIn_of_outside
    (closure_minimal hC isClosed_closedBall) h hp

/-- The union of the straight segments representing the agreement edges.
Face centres are placed at their integer indices, a common translation of
the embedding with half-integer centres. -/
def embeddedAgreementEdges (h : Lattice → ℤ) : Set (ℝ × ℝ) :=
  {p | ∃ u z : Lattice, AgreementDiagonal h u z ∧
    p ∈ segment ℝ (Pick.toReal u) (Pick.toReal z)}

/-- The planar component of the seed stays on its side of any agreement
circuit. -/
theorem planarComponent_subset_of_surroundingAgreementCircuit
    {h : Lattice → ℤ} {seed : Lattice} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) :
    connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) ⊆
      connectedComponentIn (agreementCircuitPolygon C).boundaryᶜ (Pick.toReal seed) := by
  apply connectedComponentIn_mono
  intro p hp hedge
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hedge
  exact hp ⟨(agreementCircuitPolygon C).vert i, (agreementCircuitPolygon C).vert (i + 1),
    agreementCircuitPolygon_cyclic_agreement C i, hi⟩

/-- A circuit in a real annulus bounds the filled component of any seed
in the closed inner box. -/
theorem filledPlanarComponent_subset_closedBall_of_annulus
    {h : Lattice → ℤ} {center seed : Lattice} {κ : ℤ}
    {γ : List Lattice} {r R : ℝ}
    (C : SignedAgreementCircuit h κ γ)
    (hann : (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus (Pick.toReal center) r R)
    (hin : Pick.toReal center ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hr : 0 ≤ r) (hseed : Pick.toReal seed ∈ closedBall (Pick.toReal center) r) :
    filledPlanarRegion (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)) ⊆
      closedBall (Pick.toReal center) R := by
  have hboundary : (agreementCircuitPolygon C).boundary ⊆ closedBall (Pick.toReal center) R :=
    fun x hx => mem_closedBall.mpr (hann hx).2
  have hinside := closedBall_subset_boundedComplementInterior_of_annulus hann hin hr le_rfl hseed
  apply filledPlanarRegion_subset_closedBall
  exact (planarComponent_subset_of_surroundingAgreementCircuit C).trans
    (connectedComponentIn_subset_closedBall_of_isBounded hboundary hinside.2)

/-- The planar component at the seed is unbounded or the radius of its fill
exceeds the specified threshold. -/
def PlanarComponentRadiusGt (h : Lattice → ℤ) (seed : Lattice) (L : ℝ) : Prop :=
  let C := connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)
  ¬ Bornology.IsBounded C ∨ L < 1 + diam (filledPlanarRegion C)

/-- Filling the bounded complementary components preserves the diameter. -/
theorem diam_filledPlanarRegion (C : Set (ℝ × ℝ)) (hC : Bornology.IsBounded C) :
    diam (filledPlanarRegion C) = diam C := by
  let d := diam C
  have hd : 0 ≤ d := diam_nonneg
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hC
  apply le_antisymm
  · apply diam_le_of_forall_dist_le hd
    intro p hp q hq
    have hball : C ⊆ closedBall q d := by
      intro x hx
      rw [mem_closedBall, dist_comm]
      exact filledPlanarRegion_subset_closedBall
        (fun y hy => mem_closedBall.mpr (dist_le_diam_of_mem hC hy hx)) hq
    exact filledPlanarRegion_subset_closedBall hball hp
  · exact diam_mono (subset_filledPlanarRegion C)
      (isBounded_closedBall.subset (filledPlanarRegion_subset_closedBall hR))

/-- For a bounded planar region, the fill is the complement of its unbounded
exterior component. Any point outside an enclosing box locates that component. -/
theorem filledPlanarRegion_eq_compl_exterior {C : Set (ℝ × ℝ)} {c p : ℝ × ℝ} {r : ℝ}
    (hC : C ⊆ closedBall c r) (hp : p ∈ (closedBall c r)ᶜ) :
    filledPlanarRegion C = (connectedComponentIn (closure C)ᶜ p)ᶜ := by
  have hK := closure_minimal hC isClosed_closedBall
  have hsub : (closedBall c r)ᶜ ⊆ (closure C)ᶜ := compl_subset_compl.mpr hK
  have houter := (isPreconnected_compl_planarClosedBall c r).subset_connectedComponentIn hp hsub
  ext q
  constructor
  · intro hq hqp
    have hu := not_isBounded_connectedComponentIn_of_outside hK hp
    have heq := connectedComponentIn_eq hqp
    change Bornology.IsBounded (connectedComponentIn (closure C)ᶜ q) at hq
    exact hu (by rwa [heq])
  · intro hnot
    by_contra hq
    change ¬ Bornology.IsBounded (connectedComponentIn (closure C)ᶜ q) at hq
    have hqK : q ∈ (closure C)ᶜ := by
      by_contra h
      apply hq
      rw [connectedComponentIn_eq_empty h]
      exact Bornology.isBounded_empty
    have hnotSub : ¬ connectedComponentIn (closure C)ᶜ q ⊆ closedBall c r :=
      fun hs => hq (isBounded_closedBall.subset hs)
    obtain ⟨z, hz, hout⟩ := Set.not_subset.mp hnotSub
    have heq := (connectedComponentIn_eq hz).trans (connectedComponentIn_eq (houter hout)).symm
    have hmem := mem_connectedComponentIn hqK
    rw [heq] at hmem
    exact hnot hmem

end SquareIce.TorusLimit
