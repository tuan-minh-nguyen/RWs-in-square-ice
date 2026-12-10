import SquareIce.Probability.DCKMOSlitTrace
import SquareIce.Probability.DCKMOGeneratedStrip
import SquareIce.Probability.DCKMOBoundaryTraceLaw

/-!
# Comparison laws for the reflected slit restriction

After reversing the sign of the height, the capped trace on the
reflected region is constructed as the least nonnegative trace with
the common boundary values. A finite sublattice of clipped heights
realises this trace. We then apply DCKMO Corollary 2.7 on paths touching
the common boundary (DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory SimpleGraph
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.RaySpinkaPlanarFKG SquareIce.DCKMOStripBoundary
open SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private theorem le_floor_at_of_le_succ {D : Set Lattice}
    (hD : OddParityPropagating D) (f : PlanarHeight D) (a : ℤ) {x : D}
    (hf : f.1 x ≤ a + 1) : f.1 x ≤ levelFloorValue a x := by
  by_cases hx : EvenVertex x.1
  · by_cases ha : Even a
    · have hne : f.1 x ≠ a + 1 := fun h =>
        (Int.even_add_one.mp (h ▸ f.2.2 x hx)) ha
      simp only [levelFloorValue, if_pos hx, if_pos ha]
      omega
    · simpa only [levelFloorValue, if_pos hx, if_neg ha] using hf
  · by_cases ha : Even a
    · simpa only [levelFloorValue, if_neg hx, if_pos ha] using hf
    · have ho := odd_height_value_of_oddParityPropagating hD f x hx
      have hne : f.1 x ≠ a + 1 := fun h => (Int.not_odd_iff_even.mpr (Int.even_add_one.mpr ha)) (h ▸ ho)
      simp only [levelFloorValue, if_neg hx, if_neg ha]
      omega

private theorem zeroFloor_le_at_of_nonneg {D : Set Lattice} (hD : OddParityPropagating D)
    (f : PlanarHeight D) {u : D} (hu : 0 ≤ f.1 u) : levelFloorValue 0 u ≤ f.1 u := by
  by_cases hv : EvenVertex u.1
  · simpa [levelFloorValue, hv] using hu
  · obtain ⟨j, hj⟩ := odd_height_value_of_oddParityPropagating hD f u hv
    simp [levelFloorValue, hv]
    omega

private noncomputable def clampPlanarHeight {D : Set Lattice} (K : ℤ) (f : PlanarHeight D) : PlanarHeight D :=
  (f ⊓ levelFloor (K - 1)) ⊔ levelFloor 0

private theorem clampPlanarHeight_bounds {D : Set Lattice} {K : ℤ}
    (hK : 1 ≤ K) (f : PlanarHeight D) (u : D) :
    0 ≤ (clampPlanarHeight K f).1 u ∧ (clampPlanarHeight K f).1 u ≤ K := by
  change 0 ≤ max (min (f.1 u) (levelFloorValue (K - 1) u)) (levelFloorValue 0 u) ∧
    max (min (f.1 u) (levelFloorValue (K - 1) u)) (levelFloorValue 0 u) ≤ K
  exact ⟨(le_levelFloorValue 0 u).trans (le_max_right _ _),
    max_le ((min_le_right _ _).trans (by simpa using levelFloorValue_le_add_one (K - 1) u))
      ((levelFloorValue_le_add_one 0 u).trans (by simpa using hK))⟩

private theorem clampPlanarHeight_apply_eq {D : Set Lattice} (hD : OddParityPropagating D)
    {K : ℤ} (f : PlanarHeight D) {u : D} (hlo : 0 ≤ f.1 u) (hhi : f.1 u ≤ K) :
    (clampPlanarHeight K f).1 u = f.1 u := by
  change max (min (f.1 u) (levelFloorValue (K - 1) u)) (levelFloorValue 0 u) = f.1 u
  have hle := le_floor_at_of_le_succ hD f (K - 1) (by simpa using hhi)
  rw [min_eq_left hle, max_eq_left (zeroFloor_le_at_of_nonneg hD f hlo)]

/-- The least nonnegative trace on an included generated domain
matching a capped outer trace is attained, and still obeys the cap. -/
theorem exists_minimal_capped_restricted_exactBoundary {V W : Set Lattice}
    (hVW : V ⊆ W) [Fintype (generatedFaceDomain V)]
    (X : NonnegativeExactBoundary (generatedFaceDomain W)) [Admissible X.data]
    {K : ℤ} (hK : 1 ≤ K) (hcap : ∀ v ∈ X.B, X.ξ v ≤ K) :
    ∃ Y : NonnegativeExactBoundary (generatedFaceDomain V),
      Admissible Y.data ∧ Y.B = generatedFaceBoundary V ∧
      (∀ v, Y.ξ v ≤ K) ∧ X.IsMinimalRestrictedBoundary (generatedFaceDomain_mono hVW) Y := by
  classical
  let D := generatedFaceDomain V
  let i := generatedFaceDomain_mono hVW
  let S : Sublattice (PlanarHeight D) :=
    { carrier := {f : PlanarHeight D | (∀ u, 0 ≤ f.1 u ∧ f.1 u ≤ K) ∧
        ∀ u ∈ generatedFaceBoundary V, Set.inclusion i u ∈ X.B → f.1 u = X.ξ (Set.inclusion i u)}
      infClosed' := by
        intro f hf g hg
        exact ⟨fun u => ⟨le_min (hf.1 u).1 (hg.1 u).1, (min_le_left _ _).trans (hf.1 u).2⟩,
          fun u hu hx => show min (f.1 u) (g.1 u) = _ by rw [hf.2 u hu hx, hg.2 u hu hx, min_self]⟩
      supClosed' := by
        intro f hf g hg
        exact ⟨fun u => ⟨(hf.1 u).1.trans (le_max_left _ _), max_le (hf.1 u).2 (hg.1 u).2⟩,
          fun u hu hx => show max (f.1 u) (g.1 u) = _ by rw [hf.2 u hu hx, hg.2 u hu hx, max_self]⟩ }
  let G := Classical.choice (Admissible.nonempty (C := X.data))
  let f := planarHeightRestrict i G.1
  let hD := oddParityPropagating_generatedFaceDomain V
  have hmem (g : PlanarHeight D)
      (hg : ∀ u ∈ generatedFaceBoundary V, Set.inclusion i u ∈ X.B → g.1 u = X.ξ (Set.inclusion i u)) :
      clampPlanarHeight K g ∈ S := by
    refine ⟨clampPlanarHeight_bounds hK g, ?_⟩
    intro u hu hs
    have he := hg u hu hs
    rw [clampPlanarHeight_apply_eq hD g (he.symm ▸ X.nonneg _ hs) (he.symm ▸ hcap _ hs), he]
  let _ : Nonempty ↥S := ⟨⟨clampPlanarHeight K f,
    hmem f (fun u _ hs => (X.signedCondition_data_iff G.1).mp G.2 (Set.inclusion i u) hs)⟩⟩
  let _ : Finite (Set.Icc (0 : ℤ) K) := Set.finite_Icc _ _
  let _ : Finite ↥S := Finite.of_injective
    (fun g : S => fun u : D => (⟨g.1.1 u, g.2.1 u⟩ : Set.Icc (0 : ℤ) K))
    (fun _ _ h => Subtype.ext (Subtype.ext (funext fun u => congrArg Subtype.val (congrFun h u))))
  let _ : Fintype ↥S := Fintype.ofFinite _
  let m := Finset.inf' Finset.univ Finset.univ_nonempty (id : S → S)
  have hm (g : S) : m ≤ g := Finset.inf'_le id (Finset.mem_univ g)
  let Y : NonnegativeExactBoundary D := ⟨generatedFaceBoundary V, m.1.1, fun u _ => (m.2.1 u).1⟩
  refine ⟨Y, generatedFace_exactBoundary_admissible m.1 (fun u _ => (m.2.1 u).1),
    rfl, fun u => (m.2.1 u).2, ⟨m.2.2, ?_⟩⟩
  intro g hlo hmatch u hu
  let g' : S := ⟨clampPlanarHeight K g, hmem g hmatch⟩
  have hle : m.1.1 u ≤ (clampPlanarHeight K g).1 u := (hm g' : m.1 ≤ g'.1) u
  exact hle.trans (show max (min (g.1 u) (levelFloorValue (K - 1) u)) (levelFloorValue 0 u) ≤ g.1 u
    from max_le (min_le_left _ _) (zeroFloor_le_at_of_nonneg hD g (hlo u hu)))


/-- The even reflection of the exact signed height law transports any
event by pointwise height reflection. -/
theorem reflected_exactBoundary_measureReal {D : Set Lattice} [Fintype D]
    (X : NonnegativeExactBoundary D) [Admissible X.data] {K : ℤ} (hKe : Even K)
    (hcap : ∀ u ∈ X.B, X.ξ u ≤ K) (P : (D → ℤ) → Prop) :
    let Z := X.reflect K hcap
    let _ : Admissible Z.data := reflectAdmissible X K hcap hKe
    (planarSignedUniformMeasure Z.data).real {g | P g.1.1} =
      (planarSignedUniformMeasure X.data).real {g | P (fun u => K - g.1.1 u)} := by
  intro Z _
  let e := reflectEquiv X K hcap hKe
  exact (planarSignedUniformMeasure_real_preimage_equiv e {g | P g.1.1}).symm

/-- Pull the outer trace into the included domain. At every starting
face on the common boundary the comparison for low crossings has
factor one and costs two height units. -/
theorem exists_slit_pulled_low_comparison {V W : Set Lattice} (hVW : V ⊆ W)
    [Fintype (generatedFaceDomain V)] [Fintype (generatedFaceDomain W)]
    (X : NonnegativeExactBoundary (generatedFaceDomain W)) [Admissible X.data]
    (hXB : X.B = generatedFaceBoundary W) {K : ℤ} (hKe : Even K)
    (hK : 1 ≤ K) (hcap : ∀ u ∈ X.B, X.ξ u ≤ K) :
    let D := generatedFaceDomain V
    let E := generatedFaceDomain W
    let i := Set.inclusion (generatedFaceDomain_mono hVW)
    ∃ (Y : NonnegativeExactBoundary D) (hY : Admissible Y.data),
      let _ : Admissible Y.data := hY
      Y.B = generatedFaceBoundary V ∧
      (∀ u ∈ Y.B, Y.ξ u ≤ K) ∧
      (∀ u ∈ Y.B, i u ∈ X.B → Y.ξ u = X.ξ (i u)) ∧
      ∀ (S A B : Set D) (t : ℤ), t < K → (∀ u ∈ A, i u ∈ X.B) →
        (planarSignedUniformMeasure Y.data).real
          {f | Crossing S A B (planarGraph D).Adj (fun u => f.1.1 u ≤ t - 2)} ≤
        (planarSignedUniformMeasure X.data).real
          {g | Crossing (i '' S) (i '' A) (i '' B) (planarGraph E).Adj (fun u => g.1.1 u ≤ t)} := by
  intro D E i
  let Z := X.reflect K hcap
  let _ : Admissible Z.data := reflectAdmissible X K hcap hKe
  obtain ⟨T, hT, hTB, hTcap, hTmin⟩ := exists_minimal_capped_restricted_exactBoundary hVW Z hK
    (fun u hu => by
      change K - X.ξ u ≤ K
      have := X.nonneg u hu
      omega)
  let _ : Admissible T.data := hT
  have hcapT (u : D) (_ : u ∈ T.B) : T.ξ u ≤ K := hTcap u
  let Y := T.reflect K hcapT
  let hY : Admissible Y.data := reflectAdmissible T K hcapT hKe
  let _ : Admissible Y.data := hY
  refine ⟨Y, hY, hTB, ?_, ?_, ?_⟩
  · intro u hu
    change K - T.ξ u ≤ K
    have := T.nonneg u hu
    omega
  · intro u hu hs
    change K - T.ξ u = X.ξ (i u)
    have he := hTmin.1 u hu hs
    change T.ξ u = K - X.ξ (i u) at he
    omega
  · intro S A B t ht hA
    have hsep (u : D) (v : E) (hv : v.1 ∉ D) (hadj : ColoringAdjacent u.1 v.1) : u ∈ T.B := by
      rw [hTB]
      exact mem_generatedFaceBoundary_of_adjacent_outside u hv hadj
    have hshared (u : D) (hu : i u ∈ Z.B) : u ∈ T.B := by
      rw [hTB]
      apply mem_generatedFaceBoundary_of_outer_boundary hVW u
      change i u ∈ X.B at hu
      exact hXB ▸ hu
    have hcontact (γ : List D) (hγ : IsCrossingPath S A B (planarGraph D).Adj (fun _ => True) γ) :
        ∃ v ∈ γ, i v ∈ Z.B := by
      obtain ⟨hne, hstart, _⟩ := hγ
      exact ⟨γ.head hne, List.head_mem hne, hA _ hstart⟩
    have hcomp := NonnegativeExactBoundary.minimalBoundaryCrossingProbability_le_outer_of_boundary_contact Z
      (oddParityPropagating_generatedFaceDomain W) (generatedFaceDomain_mono hVW)
      T hTmin hsep hshared S A B (K - t) (sub_pos.mpr ht) hcontact
    have hInner : (planarSignedUniformMeasure Y.data).real
        {f | Crossing S A B (planarGraph D).Adj (fun u => f.1.1 u ≤ t - 2)} =
        (planarSignedUniformMeasure T.data).real (posCrossingEvent S A B (planarGraph D).Adj
          (fun (f : SignedHom T.data) u => f.1.1 u) (K - t + 2)) := by
      rw [reflected_exactBoundary_measureReal T hKe hcapT
        (fun f => Crossing S A B (planarGraph D).Adj (fun u => f u ≤ t - 2))]
      unfold posCrossingEvent
      congr 1
      ext f
      have he : (fun u : D => K - f.1.1 u ≤ t - 2) = fun u => K - t + 2 ≤ f.1.1 u :=
        funext fun _ => propext (by omega)
      simp only [Set.mem_ofPred_eq]
      rw [he]
    have hOuter : (planarSignedUniformMeasure Z.data).real
        (posCrossingEvent (i '' S) (i '' A) (i '' B) (planarGraph E).Adj
          (fun (g : SignedHom Z.data) u => g.1.1 u) (K - t)) =
        (planarSignedUniformMeasure X.data).real
          {g | Crossing (i '' S) (i '' A) (i '' B) (planarGraph E).Adj (fun u => g.1.1 u ≤ t)} := by
      unfold posCrossingEvent
      rw [reflected_exactBoundary_measureReal X hKe hcap
        (fun g => Crossing (i '' S) (i '' A) (i '' B) (planarGraph E).Adj (fun u => K - t ≤ g u))]
      congr 1
      ext g
      have he : (fun u : E => K - t ≤ K - g.1.1 u) = fun u => g.1.1 u ≤ t :=
        funext fun _ => propext (by omega)
      change (Crossing (i '' S) (i '' A) (i '' B) (planarGraph E).Adj
        (fun u => K - t ≤ K - g.1.1 u)) ↔
        Crossing (i '' S) (i '' A) (i '' B) (planarGraph E).Adj (fun u => g.1.1 u ≤ t)
      rw [he]
    exact hInner.trans_le (hcomp.trans_eq hOuter)


private theorem evenVertex_iff_even_add (u : Lattice) : EvenVertex u ↔ Even (u.1 + u.2) := by
  rfl

private theorem planarHeight_mod_two_generated {V : Set Lattice}
    (h : PlanarHeight (generatedFaceDomain V)) (u : generatedFaceDomain V) :
    h.1 u % 2 = (u.1.1 + u.1.2) % 2 := by
  by_cases hu : EvenVertex u.1
  · rw [Int.even_iff.mp (h.2.2 u hu), Int.even_iff.mp ((evenVertex_iff_even_add u.1).mp hu)]
  · have hodd := odd_height_value_of_oddParityPropagating (oddParityPropagating_generatedFaceDomain V) h u hu
    have hsum := Int.not_even_iff_odd.mp (fun h => hu ((evenVertex_iff_even_add u.1).mpr h))
    rw [Int.odd_iff.mp hodd, Int.odd_iff.mp hsum]

/-- For a realised exact nonnegative trace the generated and induced
representations have the same height configurations. The prescribed
values already satisfy the increments across missing dual edges. -/
noncomputable def generatedFaceExactBoundaryEquivSigned {V : Set Lattice}
    (X : NonnegativeExactBoundary (generatedFaceDomain V)) (hXB : X.B = generatedFaceBoundary V)
    [Admissible X.data] :
    ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) X.ξ ≃ SignedHom X.data := by
  let g := Classical.choice (Admissible.nonempty (C := X.data))
  have hg := (X.signedCondition_data_iff g.1).mp g.2
  have hξ (u v : generatedFaceDomain V) (hxy : ColoringAdjacent u.1 v.1)
      (hmiss : ¬ generatedFaceAdjacent V u.1 v.1) : |X.ξ u - X.ξ v| = 1 := by
    obtain ⟨hu, hv⟩ := mem_generatedFaceBoundary_of_missing_edge u v hxy hmiss
    rw [← hg u (hXB.symm ▸ hu), ← hg v (hXB.symm ▸ hv)]
    exact g.1.2.1 hxy
  let e := generatedFaceTraceEquiv X.ξ hξ
  let toSigned (f : ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) X.ξ) : SignedHom X.data := by
    let h : PlanarHeight (generatedFaceDomain V) :=
      ⟨f.1, (e.symm f).2.1, fun u hu =>
        Int.even_iff.mpr ((f.2.2.1 u).trans (Int.even_iff.mp ((evenVertex_iff_even_add u.1).mp hu)))⟩
    exact ⟨h, (X.signedCondition_data_iff h).mpr (fun u hu => f.2.2.2 u (hXB ▸ hu))⟩
  let fromSigned (f : SignedHom X.data) : ExactBoundaryHeight (generatedFaceGraph V)
      (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) X.ξ :=
    ⟨f.1.1, (fun _ _ h => f.1.2.1 h.1), planarHeight_mod_two_generated f.1,
      (fun u hu => (X.signedCondition_data_iff f.1).mp f.2 u (hXB.symm ▸ hu))⟩
  exact ⟨toSigned, fromSigned, fun _ => rfl, fun _ => rfl⟩

/-- Both representations compute the same uniform probability for an
event of the actual height values. -/
theorem generatedFace_exactBoundary_mass_eq_measureReal {V : Set Lattice}
    [Fintype (generatedFaceDomain V)]
    (X : NonnegativeExactBoundary (generatedFaceDomain V)) (hXB : X.B = generatedFaceBoundary V)
    [Admissible X.data] (P : (generatedFaceDomain V → ℤ) → Prop) :
    let C := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) X.ξ
    let _ : Finite C := Finite.of_equiv (SignedHom X.data) (generatedFaceExactBoundaryEquivSigned X hXB).symm
    let _ : Nonempty C := Nonempty.map (generatedFaceExactBoundaryEquivSigned X hXB).symm inferInstance
    finiteUniformMass (fun g : C => P g.1) = (planarSignedUniformMeasure X.data).real {g | P g.1.1} := by
  intro C _ _
  rw [planarSignedUniformMeasure_real_eq_natCard_div]
  unfold finiteUniformMass
  let e := generatedFaceExactBoundaryEquivSigned X hXB
  have eP : {g : C // P g.1} ≃ {g : SignedHom X.data // P g.1.1} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  rw [Nat.card_congr eP, Nat.card_congr e]
  rfl

/-- Raising the two low sides and enlarging the domain bounds the
high crossing by its probability in the larger domain at level `t - 2`.
The prescribed starting faces belong to the bottom boundary. -/
theorem exists_slit_pushed_high_comparison {a b c d : Lattice}
    (L : latticeGraph.Walk a b) (R : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2)
    (hγ : (stripBetweenCycle L R hac hbd ha hb).IsCycle)
    {V W : Set Lattice} (hV : V = latticeCycleInterior (stripBetweenCycle L R hac hbd ha hb))
    (hVW : V ⊆ W) [Fintype (generatedFaceDomain V)] [Fintype (generatedFaceDomain W)]
    (hrowsV : ∀ x ∈ generatedFaceDomain V, a.2 ≤ x.2 ∧ x.2 ≤ b.2)
    (hrowsW : ∀ x ∈ generatedFaceDomain W, a.2 ≤ x.2 ∧ x.2 ≤ b.2)
    (g : PlanarHeight (generatedFaceDomain V))
    (hlo : ∀ x : generatedFaceDomain V, x.1 ∈ L.support ∨ x.1 ∈ R.support → g.1 x ≤ 1)
    {K : ℤ} (hK : 1 ≤ K) (hhi : ∀ x ∈ generatedFaceBoundary V, g.1 x ≤ K)
    [Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) g.1)]
    [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) g.1)] :
    let D := generatedFaceDomain V
    let E := generatedFaceDomain W
    let i := Set.inclusion (generatedFaceDomain_mono hVW)
    ∃ (X : NonnegativeExactBoundary E) (hX : Admissible X.data),
      let _ : Admissible X.data := hX
      X.B = generatedFaceBoundary W ∧ (∀ x ∈ X.B, X.ξ x ≤ K) ∧
      (∀ x : E, x.1 ∉ D → X.ξ x = levelFloorValue 0 x) ∧
      (∀ x : D, i x ∈ X.B → X.ξ (i x) = max (g.1 x) (levelFloorValue 0 x)) ∧
      ∀ (S A B : Set D) (t : ℤ), 2 < t → (∀ u ∈ A, u.1.2 = a.2) →
        finiteUniformMass (fun f : ExactBoundaryHeight (generatedFaceGraph V)
          (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) g.1 =>
            Crossing S A B (planarGraph D).Adj (fun u => t ≤ f.1 u)) ≤
        (planarSignedUniformMeasure X.data).real
          (posCrossingEvent (i '' S) (i '' A) (i '' B) (planarGraph E).Adj
            (fun (f : SignedHom X.data) u => f.1.1 u) (t - 2)) := by
  intro D E i
  obtain ⟨X, Y, hX, hY, hXB, hYB, hXcap, hXout, hYval, hmin⟩ :=
    exists_slit_raised_exactBoundaries L R hac hbd ha hb hγ hV hVW hrowsV hrowsW g hlo hK hhi
  let _ : Admissible X.data := hX
  let _ : Admissible Y.data := hY
  have hshared (u : D) (hu : i u ∈ X.B) : u ∈ Y.B :=
    hYB.symm ▸ mem_generatedFaceBoundary_of_outer_boundary hVW u (hXB ▸ hu)
  refine ⟨X, hX, hXB, hXcap, hXout,
    fun x hx => (hmin.1 x (hshared x hx) hx).symm.trans (hYval x), ?_⟩
  intro S A B t ht hA
  let C := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
    (generatedFaceBoundary V) Y.ξ
  let e := generatedFaceExactBoundaryEquivSigned Y hYB
  let _ : Finite C := Finite.of_equiv (SignedHom Y.data) e.symm
  let _ : Nonempty C := Nonempty.map e.symm inferInstance
  let P (f : D → ℤ) := Crossing S A B (planarGraph D).Adj (fun u => t ≤ f u)
  have hcbc := exactBoundaryHeight_cbc (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
    (generatedFaceBoundary V) g.1 Y.ξ (fun x _ => (le_max_left _ _).trans_eq (hYval x).symm)
    P (by
      rintro f f' hle ⟨path, hn, hs, he, hpts, hc⟩
      exact ⟨path, hn, hs, he, fun x hx => ⟨(hpts x hx).1, (hpts x hx).2.trans (hle x)⟩, hc⟩)
  rw [generatedFace_exactBoundary_mass_eq_measureReal Y hYB P] at hcbc
  have hsep (u : D) (v : E) (hv : v.1 ∉ D) (huv : ColoringAdjacent u.1 v.1) : u ∈ Y.B :=
    hYB.symm ▸ mem_generatedFaceBoundary_of_adjacent_outside u hv huv
  have hcontact (γ : List D) (hγ : IsCrossingPath S A B (planarGraph D).Adj (fun _ => True) γ) :
      ∃ u ∈ γ, i u ∈ X.B := by
    obtain ⟨hn, hs, _⟩ := hγ
    exact ⟨γ.head hn, List.head_mem hn, hXB.symm ▸
      mem_generatedFaceBoundary_of_extremal_row hrowsW (i (γ.head hn)) (Or.inl (hA _ hs))⟩
  have hp := NonnegativeExactBoundary.minimalBoundaryCrossingProbability_le_outer_of_boundary_contact X
    (oddParityPropagating_generatedFaceDomain W) (generatedFaceDomain_mono hVW)
    Y hmin hsep hshared S A B (t - 2) (sub_pos.mpr ht) hcontact
  rw [sub_add_cancel] at hp
  exact hcbc.trans hp

/-- The even changes of normalization for the two comparisons preserve
the height margin in Lemma 3.5 for every integer `k ≥ 44`. -/
theorem slit_even_levels {k : ℤ} (hk : 44 ≤ k) :
    let a := 2 * (k / 8)
    let K := 2 * ((k + 1) / 2) - a
    let hi := (3 * k + 3) / 4 - a
    Even a ∧ Even K ∧ k / 4 - a ≤ 1 ∧ k - a ≤ K ∧
      1 ≤ K ∧ 1 < hi - 2 ∧ hi - 3 < K ∧
      K + 1 ≤ 2 * (hi - 5) := by
  dsimp
  refine ⟨⟨k / 8, by omega⟩,
    ⟨(k + 1) / 2 - k / 8, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try omega
  by_cases hk' : 56 ≤ k
  · omega
  · interval_cases k <;> decide

end SquareIce.RaySpinka.DCKMOBoundaryPushing
