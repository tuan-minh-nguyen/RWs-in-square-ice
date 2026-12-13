import SquareIce.DKKLM.Circuit.IntermediateLevelSeparation
import SquareIce.DKKLM.Circuit.CircuitChain
import SquareIce.TorusLimit.PartialCircuitBlocking
import SquareIce.Components.Annuli.ActualContinuousCircuitDefect

/-! # Exterior selection of a positive circuit

We explore odd faces from outside a finite set, crossing only diagonals
which do not meet a marked even edge. The dual interface of the enclosed
odd faces has marked edges. Changing marked edges strictly inside an
enclosing circuit preserves the exterior exploration.

This is the geometric selection used before the spatial Markov step
in DKKLM (299), arXiv:2603.06268v1.
-/

set_option warningAsError true

open Set
open SquareIce InfiniteVolume TorusLimit
open SquareIce.RaySpinka.PlanarDuality SquareIce.DKKLMIntermediateLevelGeometry

namespace SquareIce.TorusLimit.DKKLMExteriorCircuit

/-- An odd diagonal step available to the exterior exploration. -/
def exteriorOddStep (A : Lattice → Lattice → Prop) (v w : Lattice) : Prop :=
  (DiagonalAdjacent v w ∧ OddFace v) ∧ ¬ ∃ a b, A a b ∧ a + b = v + w

/-- The sites reached from outside the prescribed finite set. -/
def exteriorOddReachable (A : Lattice → Lattice → Prop) (V : Set Lattice) : Set Lattice :=
  {v | ∃ w ∉ V, Relation.ReflTransGen (exteriorOddStep A) w v}

/-- The odd faces separated from the exterior by marked edges. -/
def enclosedOddFaces (A : Lattice → Lattice → Prop) (V : Set Lattice) : Set Lattice :=
  {v | OddFace v ∧ v ∉ exteriorOddReachable A V}

private def diagonalComponent (S : Set Lattice) (seed : Lattice) : Set Lattice :=
  {v | Relation.ReflTransGen (fun x y => DiagonalAdjacent x y ∧ y ∈ S) seed v}

/-- The diagonal component of enclosed odd faces reached from the seed. -/
def enclosedOddComponent (A : Lattice → Lattice → Prop) (V : Set Lattice) (seed : Lattice) :
    Set Lattice :=
  diagonalComponent (enclosedOddFaces A V) seed

private structure SurroundingDualCycle (F : Set Lattice) where
  root : Lattice
  walk : (dualBoundaryGraph F).Walk root root
  isCycle : walk.IsCycle
  surrounds : ∀ {h : Lattice → ℤ} {k : ℤ} (C : SignedAgreementCircuit h k walk.support),
    ∀ v ∈ F, Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon C)

private noncomputable def selectDualCircuit? (S : Set Lattice) (seed : Lattice) :
    Option (List Lattice) := by
  classical
  exact if he : seed ∈ S ∧ Nonempty (SurroundingDualCycle (diagonalComponent S seed))
    then some (Classical.choice he.2).walk.support else none

/-- A choice of enclosing circuit made from the set of enclosed odd faces. -/
noncomputable def exteriorCircuit? (A : Lattice → Lattice → Prop) (V : Set Lattice)
    (seed : Lattice) : Option (List Lattice) :=
  selectDualCircuit? (enclosedOddFaces A V) seed

private lemma enclosedOddFaces_subset {A : Lattice → Lattice → Prop} {V : Set Lattice} :
    enclosedOddFaces A V ⊆ V :=
  fun v hv => by
    by_contra hv'
    exact hv.2 ⟨v, hv', Relation.ReflTransGen.refl⟩

private lemma enclosedOddComponent_subset {A : Lattice → Lattice → Prop} {V : Set Lattice}
    {seed : Lattice} (hseed : seed ∈ enclosedOddFaces A V) :
    enclosedOddComponent A V seed ⊆ enclosedOddFaces A V := by
  intro v hv
  cases hv with
  | refl => exact hseed
  | tail _ hstep => exact hstep.2

/-- Every edge on the dual interface of the component was marked. -/
theorem marked_of_dualBoundaryAdj_enclosedOddComponent
    {A : Lattice → Lattice → Prop} (hAsymm : Std.Symm A)
    (hA : ∀ ⦃u z⦄, A u z → DiagonalAdjacent u z ∧ EvenFace u)
    {V : Set Lattice} {seed : Lattice} (hseed : seed ∈ enclosedOddFaces A V)
    {u z : Lattice} (he : dualBoundaryAdj (enclosedOddComponent A V seed) u z) :
    A u z := by
  let F := enclosedOddComponent A V seed
  obtain ⟨hd, hu, _, v, w, hv, hw, hcut, hmid⟩ := he
  have hmarked {v w : Lattice} (hw : OddFace w) (hd : DiagonalAdjacent w v)
      (hvF : v ∈ F) (hwF : w ∉ F) : ∃ a b, A a b ∧ a + b = w + v := by
    by_contra hmiss
    have hwReach : w ∈ exteriorOddReachable A V := by
      by_contra hex
      exact hwF (hvF.tail ⟨diagonalAdjacent_symm hd, hw, hex⟩)
    obtain ⟨j, hj, hjw⟩ := hwReach
    exact (enclosedOddComponent_subset hseed hvF).2 ⟨j, hj, hjw.tail ⟨⟨hd, hw⟩, hmiss⟩⟩
  have hex : ∃ a b, A a b ∧ a + b = u + z := by
    rcases hcut.2 with ⟨hvF, hwF⟩ | ⟨hwF, hvF⟩
    · obtain ⟨a, b, hab, hm⟩ := hmarked hw (diagonalAdjacent_symm hcut.1) hvF hwF
      exact ⟨a, b, hab, hm.trans ((add_comm _ _).trans hmid.symm)⟩
    · obtain ⟨a, b, hab, hm⟩ := hmarked hv hcut.1 hwF hvF
      exact ⟨a, b, hab, hm.trans hmid.symm⟩
  obtain ⟨a, b, hab, hm⟩ := hex
  rcases eq_or_swap_of_diagonal_midpoint hd (hA hab).1 hu (hA hab).2 hm.symm with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact hAsymm.symm _ _ hab

/-- An odd step avoiding the marked edges avoids any circuit of marked edges. -/
private lemma exteriorOddStep_avoidingCircuit {A : Lattice → Lattice → Prop}
    {h : Lattice → ℤ} {γ : List Lattice} (hγ : ∀ ⦃a b⦄, CircuitDiagonal h γ a b → A a b)
    {v w : Lattice} (he : exteriorOddStep A v w) : AvoidingOddStep h γ v w :=
  ⟨he.1, fun ⟨a, b, hab, hmid⟩ => he.2 ⟨a, b, hγ hab, hmid⟩⟩

private lemma odd_of_exteriorOddWalk_start {A : Lattice → Lattice → Prop} {v w : Lattice}
    (p : Relation.ReflTransGen (exteriorOddStep A) v w) (hw : OddFace w) :
    OddFace v := by
  induction p with
  | refl => exact hw
  | tail _ he ih => exact ih he.1.2

private lemma winding_eq_of_exteriorOddWalk {A : Lattice → Lattice → Prop}
    {h : Lattice → ℤ} {k : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h k γ)
    (hγ : ∀ ⦃a b⦄, CircuitDiagonal h γ a b → A a b) {v w : Lattice}
    (p : Relation.ReflTransGen (exteriorOddStep A) v w) :
    (agreementCircuitPolygon C).winding (Pick.toReal v) =
      (agreementCircuitPolygon C).winding (Pick.toReal w) := by
  induction p with
  | refl => rfl
  | tail _ he ih =>
    exact ih.trans (winding_eq_of_avoidingOddStep_source C (exteriorOddStep_avoidingCircuit hγ he))

/-- Every odd face inside an enclosing marked circuit is separated from
the exterior, when the initial sites are on its unbounded side. -/
theorem mem_enclosedOddFaces_of_mem_interior {A : Lattice → Lattice → Prop} {V : Set Lattice}
    {h : Lattice → ℤ} {k : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h k γ)
    (hγ : ∀ ⦃a b⦄, CircuitDiagonal h γ a b → A a b)
    (hV : ∀ v ∉ V, OddFace v → (agreementCircuitPolygon C).winding (Pick.toReal v) = 0)
    {v : Lattice} (hv : OddFace v)
    (hvI : Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon C)) :
    v ∈ enclosedOddFaces A V := by
  refine ⟨hv, ?_⟩
  rintro ⟨w, hwV, hwv⟩
  have hw0 := hV w hwV (odd_of_exteriorOddWalk_start hwv hv)
  exact ((mem_boundedComplementInterior_iff_winding _ (agreementCircuitPolygon_isSimple C) _).mp
    hvI).2 ((winding_eq_of_exteriorOddWalk C hγ hwv).symm.trans hw0)

private lemma interior_of_mem_preconnected {P : Pick.LatticePolygon} {T : Set (ℝ × ℝ)}
    (hT : IsPreconnected T) (hTP : T ⊆ P.boundaryᶜ) {x y : ℝ × ℝ}
    (hx : x ∈ T) (hxI : x ∈ boundedComplementInterior P) (hy : y ∈ T) :
    y ∈ boundedComplementInterior P :=
  ⟨hTP hy, connectedComponentIn_eq (hT.subset_connectedComponentIn hx hTP hy) ▸ hxI.2⟩

private lemma segment_subset_boundary_of_consecutive
    {h : Lattice → ℤ} {k : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h k γ)
    {a b : Lattice} (he : ConsecutivePair γ a b) :
    segment ℝ (Pick.toReal a) (Pick.toReal b) ⊆ (agreementCircuitPolygon C).boundary := by
  obtain ⟨i, hi, hj⟩ := exists_agreementCircuitPolygon_edge_of_consecutivePair C he
  intro q hq
  apply mem_iUnion.mpr
  refine ⟨i, ?_⟩
  change q ∈ segment ℝ (Pick.toReal ((agreementCircuitPolygon C).vert i))
    (Pick.toReal ((agreementCircuitPolygon C).vert (i + (1 : ZMod γ.dropLast.length))))
  rwa [hi, hj]

private lemma segment_subset_boundary_of_circuitDiagonal
    {h : Lattice → ℤ} {k : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h k γ)
    {a b : Lattice} (he : CircuitDiagonal h γ a b) :
    segment ℝ (Pick.toReal a) (Pick.toReal b) ⊆ (agreementCircuitPolygon C).boundary := by
  rcases he.2 with hs | hs
  · exact segment_subset_boundary_of_consecutive C hs
  · rw [segment_symm]
    exact segment_subset_boundary_of_consecutive C hs

private lemma diagonal_ne_of_mem_interior
    {h : Lattice → ℤ} {k : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h k γ)
    {a b u z : Lattice} (he : ConsecutivePair γ u z)
    {q : ℝ × ℝ} (hq : q ∈ segment ℝ (Pick.toReal a) (Pick.toReal b))
    (hqI : q ∈ boundedComplementInterior (agreementCircuitPolygon C)) :
    ¬ (a = u ∧ b = z) ∧ ¬ (a = z ∧ b = u) := by
  constructor <;> rintro ⟨rfl, rfl⟩
  · exact hqI.1 (segment_subset_boundary_of_consecutive C he hq)
  · exact hqI.1 (segment_subset_boundary_of_consecutive C he (by rw [segment_symm]; exact hq))

private lemma midpoint_mem_interior_of_even_segment
    {h : Lattice → ℤ} {k : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h k γ)
    {a b : Lattice} (hab : DiagonalAdjacent a b) (ha : EvenFace a)
    {q : ℝ × ℝ} (hq : q ∈ segment ℝ (Pick.toReal a) (Pick.toReal b))
    (hqI : q ∈ boundedComplementInterior (agreementCircuitPolygon C)) :
    midpoint ℝ (Pick.toReal a) (Pick.toReal b) ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
  let P := agreementCircuitPolygon C
  have hne : Pick.toReal a ≠ Pick.toReal b := by
    intro e
    have hd := dist_toReal_unitDiagonal hab
    rw [e, dist_self] at hd
    norm_num at hd
  let T := openSegment ℝ (Pick.toReal a) (Pick.toReal b)
  have hT : T ⊆ P.boundaryᶜ := by
    intro y hy hyB
    obtain ⟨i, hi, hy'⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hyB
    have hc := SquareIce.PartialCircuitBlocking.consecutive_getElem hi
    have hadj := Consecutive.rel C.path.2 hc
    rcases even_diagonal_segment_intersection_eq_endpoint_or_same hab ha hadj.1 hadj.2.1
        ⟨openSegment_subset_segment ℝ _ _ hy, hy'⟩ with rfl | rfl | e | e
    · exact hne (left_mem_openSegment_iff.mp hy)
    · exact hne (right_mem_openSegment_iff.mp hy)
    · exact (diagonal_ne_of_mem_interior C hc hq hqI).1 e
    · exact (diagonal_ne_of_mem_interior C hc hq hqI).2 e
  have hpre : IsPreconnected (T ∪ {q}) :=
    (convex_openSegment (𝕜 := ℝ) (Pick.toReal a) (Pick.toReal b)).isPreconnected.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.mpr (segment_subset_closure_openSegment hq)))
  exact interior_of_mem_preconnected hpre (union_subset hT (singleton_subset_iff.mpr hqI.1))
      (mem_union_right _ rfl) hqI
      (mem_union_left _ (midpoint_mem_openSegment (𝕜 := ℝ) _ _))

private lemma oddSides_mem_interior_of_even_segment
    {h : Lattice → ℤ} {k : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h k γ)
    {a b v w : Lattice} (hab : DiagonalAdjacent a b) (ha : EvenFace a)
    (hvw : DiagonalAdjacent v w) (hv : OddFace v) (hmid : a + b = v + w)
    {q : ℝ × ℝ} (hq : q ∈ segment ℝ (Pick.toReal a) (Pick.toReal b))
    (hqI : q ∈ boundedComplementInterior (agreementCircuitPolygon C)) :
    Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon C) ∧
      Pick.toReal w ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
  let P := agreementCircuitPolygon C
  have hmidI := midpoint_mem_interior_of_even_segment C hab ha hq hqI
  have hmidEq : midpoint ℝ (Pick.toReal a) (Pick.toReal b) =
      midpoint ℝ (Pick.toReal v) (Pick.toReal w) := by
    rw [midpoint_eq_smul_add, midpoint_eq_smul_add, ← Pick.toReal_add, ← Pick.toReal_add, hmid]
  rw [hmidEq] at hmidI
  have hoff : segment ℝ (Pick.toReal v) (Pick.toReal w) ⊆ P.boundaryᶜ := by
    intro y hy hyB
    obtain ⟨i, hi, hy'⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hyB
    have hc := SquareIce.PartialCircuitBlocking.consecutive_getElem hi
    have hadj := Consecutive.rel C.path.2 hc
    have hsum := even_odd_segment_intersection_eq_midpoint hadj.1 hadj.2.1 hvw hv ⟨hy', hy⟩
    exact (eq_or_swap_of_diagonal_midpoint hab hadj.1 ha hadj.2.1 (hmid.trans hsum.symm)).elim
      (diagonal_ne_of_mem_interior C hc hq hqI).1 (diagonal_ne_of_mem_interior C hc hq hqI).2
  exact ⟨interior_of_mem_preconnected (convex_segment _ _).isPreconnected hoff
      (midpoint_mem_segment (𝕜 := ℝ) _ _) hmidI (left_mem_segment ℝ _ _),
    interior_of_mem_preconnected (convex_segment _ _).isPreconnected hoff
      (midpoint_mem_segment (𝕜 := ℝ) _ _) hmidI (right_mem_segment ℝ _ _)⟩

/-- An enclosing cycle of the selected dual interface surrounds the
interior of every marked circuit surrounding the seed. -/
theorem interior_subset_of_enclosedOddComponent_dualCycle
    {A : Lattice → Lattice → Prop} {V : Set Lattice} {seed r : Lattice}
    {p : (dualBoundaryGraph (enclosedOddComponent A V seed)).Walk r r}
    {h : Lattice → ℤ} {k l : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h k p.support) (D : SignedAgreementCircuit h l γ)
    (hD : ∀ ⦃a b⦄, CircuitDiagonal h γ a b → A a b)
    (hV : ∀ v ∉ V, OddFace v → (agreementCircuitPolygon D).winding (Pick.toReal v) = 0)
    (hsC : Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hsD : Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon D)) :
    boundedComplementInterior (agreementCircuitPolygon D) ⊆
      boundedComplementInterior (agreementCircuitPolygon C) := by
  have hoff : boundedComplementInterior (agreementCircuitPolygon D) ⊆
      (agreementCircuitPolygon C).boundaryᶜ := by
    intro q hq hqB
    obtain ⟨i, hi, hseg⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hqB
    have he := List.isChain_iff_getElem.mp p.isChain_adj_support i hi
    obtain ⟨hd, ha, _, v, w, hv, hw, hcut, hmid⟩ := he
    obtain ⟨hvI, hwI⟩ := oddSides_mem_interior_of_even_segment D hd ha hcut.1 hv hmid hseg hq
    have hvE := mem_enclosedOddFaces_of_mem_interior D hD hV hv hvI
    have hwE := mem_enclosedOddFaces_of_mem_interior D hD hV hw hwI
    rcases hcut.2 with ⟨hvF, hwF⟩ | ⟨hwF, hvF⟩
    · exact hwF (hvF.tail ⟨hcut.1, hwE⟩)
    · exact hvF (hwF.tail ⟨diagonalAdjacent_symm hcut.1, hvE⟩)
  exact fun q hq => interior_of_mem_preconnected
    (isPreconnected_boundedComplementInterior _ (agreementCircuitPolygon_isSimple D))
    hoff hsD hsC hq

/-- The selected circuit of the prescribed sign encloses every other marked circuit
around the seed whose exterior contains the initial sites of the exploration. -/
theorem exteriorCircuit_some
    {A : Lattice → Lattice → Prop} (hAsymm : Std.Symm A)
    {h : Lattice → ℤ} {k : ℤ}
    (hA : ∀ ⦃u z⦄, A u z → AgreementDiagonal h u z ∧ evenSpin h u = k)
    {V : Set Lattice} (hfin : V.Finite) {seed : Lattice} (hseed : seed ∈ enclosedOddFaces A V) :
    ∃ (γ : List Lattice) (C : SignedAgreementCircuit h k γ),
      exteriorCircuit? A V seed = some γ ∧
      Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon C) ∧
      (∀ ⦃u z⦄, CircuitDiagonal h γ u z → A u z) ∧
      ∀ {l : ℤ} {δ : List Lattice} (D : SignedAgreementCircuit h l δ),
        (∀ ⦃a b⦄, CircuitDiagonal h δ a b → A a b) →
        (∀ v ∉ V, OddFace v → (agreementCircuitPolygon D).winding (Pick.toReal v) = 0) →
        Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon D) →
        boundedComplementInterior (agreementCircuitPolygon D) ⊆
          boundedComplementInterior (agreementCircuitPolygon C) := by
  classical
  let F := enclosedOddComponent A V seed
  have hF : F.Finite := hfin.subset ((enclosedOddComponent_subset hseed).trans enclosedOddFaces_subset)
  have hodd (v : Lattice) (hv : v ∈ F) : OddFace v := (enclosedOddComponent_subset hseed hv).1
  have hconn (v : Lattice) (hv : v ∈ F) :
      Relation.ReflTransGen (fun x y => DiagonalAdjacent x y ∧ y ∈ F) seed v := by
    induction hv with
    | refl => exact Relation.ReflTransGen.refl
    | tail hprev hstep ih => exact ih.tail ⟨hstep.1, hprev.tail hstep⟩
  have hsel : seed ∈ enclosedOddFaces A V ∧ Nonempty (SurroundingDualCycle F) := by
    obtain ⟨r, p, hp, hinside⟩ := exists_dualBoundaryCycle_surrounding_connectedOddSet
      hF hodd Relation.ReflTransGen.refl hconn
    exact ⟨hseed, ⟨⟨r, p, hp, hinside⟩⟩⟩
  let p := Classical.choice hsel.2
  have hcut {u z} (he : (dualBoundaryGraph F).Adj u z) : A u z :=
    marked_of_dualBoundaryAdj_enclosedOddComponent hAsymm
      (fun {_ _} ha => ⟨(hA ha).1.1, (hA ha).1.2.1⟩) hseed he
  have hroot : evenSpin h p.root = k := (hA (hcut (p.walk.adj_snd p.isCycle.not_nil))).2
  have C : SignedAgreementCircuit h k p.walk.support := by
    rw [← hroot]
    exact signedAgreementCircuit_support_of_agreementDualCycle p.isCycle (fun he => (hA (hcut he)).1)
  have hsC := p.surrounds C seed Relation.ReflTransGen.refl
  refine ⟨p.walk.support, C, ?_, hsC, ?_, ?_⟩
  · unfold exteriorCircuit? selectDualCircuit?
    exact dif_pos hsel
  · intro u z he
    rcases he.2 with he | he
    · exact hcut (Consecutive.rel p.walk.isChain_adj_support he)
    · exact hAsymm.symm _ _ (hcut (Consecutive.rel p.walk.isChain_adj_support he))
  · intro l δ D hD hV hsD
    exact interior_subset_of_enclosedOddComponent_dualCycle C D hD hV hsC hsD

private lemma exteriorOddReachable_mono_of_exterior_marked
    {A B : Lattice → Lattice → Prop} {V : Set Lattice}
    {h : Lattice → ℤ} {k : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h k γ)
    (hγ : ∀ ⦃a b⦄, CircuitDiagonal h γ a b → A a b)
    (hV : ∀ v ∉ V, OddFace v → (agreementCircuitPolygon C).winding (Pick.toReal v) = 0)
    (hAB : ∀ a b, midpoint ℝ (Pick.toReal a) (Pick.toReal b) ∉
      boundedComplementInterior (agreementCircuitPolygon C) → B a b → A a b)
    {v : Lattice} (hv : OddFace v) (hvA : v ∈ exteriorOddReachable A V) :
    v ∈ exteriorOddReachable B V := by
  obtain ⟨w, hw, p⟩ := hvA
  have hw0 := hV w hw (odd_of_exteriorOddWalk_start p hv)
  refine ⟨w, hw, ?_⟩
  suffices hgo : ∀ {v}, Relation.ReflTransGen (exteriorOddStep A) w v →
      Relation.ReflTransGen (exteriorOddStep B) w v from hgo p
  intro z p'
  induction p' with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u z path he ih =>
    refine ih.tail ⟨he.1, ?_⟩
    rintro ⟨a, b, hab, habmid⟩
    have hmid : midpoint ℝ (Pick.toReal a) (Pick.toReal b) =
        midpoint ℝ (Pick.toReal u) (Pick.toReal z) := by
      rw [midpoint_eq_smul_add, midpoint_eq_smul_add, ← Pick.toReal_add, ← Pick.toReal_add, habmid]
    have hseg := avoidingOddStep_subset_compl_agreementCircuitPolygon_boundary C
      (exteriorOddStep_avoidingCircuit hγ he)
    have hwinding := Pick.winding_const_of_isPreconnected _ hseg (convex_segment _ _).isPreconnected
      (left_mem_segment ℝ _ _) (midpoint_mem_segment (𝕜 := ℝ) _ _)
    have hzero := (hwinding.symm.trans (winding_eq_of_exteriorOddWalk C hγ path).symm).trans hw0
    have hnot : midpoint ℝ (Pick.toReal a) (Pick.toReal b) ∉
        boundedComplementInterior (agreementCircuitPolygon C) := by
      rw [hmid]
      exact fun hx => ((mem_boundedComplementInterior_iff_winding _
        (agreementCircuitPolygon_isSimple C) _).mp hx).2 hzero
    exact he.2 ⟨a, b, hAB a b hnot hab, habmid⟩

/-- Keeping the edges on a fixed circuit and the marked edges outside its
interior preserves the entire set of enclosed odd faces. -/
theorem enclosedOddFaces_eq_of_eq_exterior_marked
    {A B : Lattice → Lattice → Prop} {V : Set Lattice}
    {h : Lattice → ℤ} {k : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h k γ)
    (hγA : ∀ ⦃a b⦄, CircuitDiagonal h γ a b → A a b)
    (hγB : ∀ ⦃a b⦄, CircuitDiagonal h γ a b → B a b)
    (hV : ∀ v ∉ V, OddFace v → (agreementCircuitPolygon C).winding (Pick.toReal v) = 0)
    (hAB : ∀ a b, midpoint ℝ (Pick.toReal a) (Pick.toReal b) ∉
      boundedComplementInterior (agreementCircuitPolygon C) → (A a b ↔ B a b)) :
    enclosedOddFaces A V = enclosedOddFaces B V := by
  ext v
  change (OddFace v ∧ v ∉ exteriorOddReachable A V) ↔
    (OddFace v ∧ v ∉ exteriorOddReachable B V)
  exact ⟨fun hv => ⟨hv.1, fun hB => hv.2 (exteriorOddReachable_mono_of_exterior_marked
      C hγB hV (fun a b h => (hAB a b h).mp) hv.1 hB)⟩,
    fun hv => ⟨hv.1, fun hA => hv.2 (exteriorOddReachable_mono_of_exterior_marked
      C hγA hV (fun a b h => (hAB a b h).mpr) hv.1 hA)⟩⟩

/-- Agreement of the exterior observations preserves the selected circuit. -/
theorem exteriorCircuit_eq_of_eq_exterior_marked
    {A B : Lattice → Lattice → Prop} {V : Set Lattice} {seed : Lattice}
    {h : Lattice → ℤ} {k : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h k γ)
    (hγA : ∀ ⦃a b⦄, CircuitDiagonal h γ a b → A a b)
    (hγB : ∀ ⦃a b⦄, CircuitDiagonal h γ a b → B a b)
    (hV : ∀ v ∉ V, OddFace v → (agreementCircuitPolygon C).winding (Pick.toReal v) = 0)
    (hAB : ∀ a b, midpoint ℝ (Pick.toReal a) (Pick.toReal b) ∉
      boundedComplementInterior (agreementCircuitPolygon C) → (A a b ↔ B a b)) :
    exteriorCircuit? A V seed = exteriorCircuit? B V seed := by
  simp only [exteriorCircuit?, enclosedOddFaces_eq_of_eq_exterior_marked C hγA hγB hV hAB]

/-- A positive agreement edge with its entire segment in the real annulus. -/
def positiveAnnulusEdge (h : Lattice → ℤ) (x : ℝ × ℝ) (r R : ℝ) (a b : Lattice) : Prop :=
  AgreementDiagonal h a b ∧ evenSpin h a = 1 ∧
    segment ℝ (Pick.toReal a) (Pick.toReal b) ⊆ realSquareAnnulus x r R

private lemma positiveAnnulusEdge_symm (h : Lattice → ℤ) (x : ℝ × ℝ) (r R : ℝ) :
    Std.Symm (positiveAnnulusEdge h x r R) := by
  constructor
  intro a b ⟨hab, ha, hseg⟩
  exact ⟨agreementDiagonal_symm hab, hab.2.2.symm.trans ha, by rwa [segment_symm]⟩

private lemma positiveAnnulusEdge_of_circuitDiagonal {h : Lattice → ℤ}
    {x : ℝ × ℝ} {r R : ℝ} {γ : List Lattice} (C : SignedAgreementCircuit h 1 γ)
    (hC : (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r R)
    {a b : Lattice} (he : CircuitDiagonal h γ a b) : positiveAnnulusEdge h x r R a b := by
  have ha : a ∈ γ := he.2.elim
    (fun e => Consecutive.left_mem (show Consecutive γ a b from e))
    (fun e => Consecutive.right_mem (show Consecutive γ b a from e))
  exact ⟨he.1, (List.forall_iff_forall_mem.mp C.path.1 a ha).2,
    (segment_subset_boundary_of_circuitDiagonal C he).trans hC⟩

private def outerSquareFaces (x : ℝ × ℝ) (R : ℝ) : Set Lattice :=
  Pick.toReal ⁻¹' Metric.closedBall x R

private lemma finite_outerSquareFaces (x : ℝ × ℝ) (R : ℝ) : (outerSquareFaces x R).Finite :=
  ((Real.isometry_intCast.prodMap Real.isometry_intCast).isClosedEmbedding.isCompact_preimage
    (isCompact_closedBall x R)).finite_of_discrete

private lemma winding_zero_of_outside_outerSquare {P : Pick.LatticePolygon}
    {x : ℝ × ℝ} {R : ℝ} (hP : P.boundary ⊆ Metric.closedBall x R)
    {v : Lattice} (hv : v ∉ outerSquareFaces x R) : P.winding (Pick.toReal v) = 0 := by
  have hvertices (i : ZMod P.n) :
      |(P.vert i).1 - x.1| ≤ R ∧ |(P.vert i).2 - x.2| ≤ R := by
    have hvB : Pick.toReal (P.vert i) ∈ P.boundary :=
      Set.mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩
    simpa only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Pick.toReal, max_le_iff] using hP hvB
  have hv' : R < |(v.1 : ℝ) - x.1| ∨ R < |(v.2 : ℝ) - x.2| := by
    simpa only [outerSquareFaces, mem_preimage, Metric.mem_closedBall, not_le, Prod.dist_eq,
      Real.dist_eq, Pick.toReal, lt_max_iff] using hv
  rcases hv' with hv' | hv'
  · by_cases h : 0 ≤ (v.1 : ℝ) - x.1
    · rw [abs_of_nonneg h] at hv'
      exact Pick.winding_eq_zero_of_right P _ fun i => by
        change ((P.vert i).1 : ℝ) < (v.1 : ℝ)
        linarith [(abs_le.mp (hvertices i).1).2]
    · rw [abs_of_neg (lt_of_not_ge h)] at hv'
      exact Pick.winding_eq_zero_of_left P _ fun i => by
        change (v.1 : ℝ) < ((P.vert i).1 : ℝ)
        linarith [(abs_le.mp (hvertices i).1).1]
  · by_cases h : 0 ≤ (v.2 : ℝ) - x.2
    · rw [abs_of_nonneg h] at hv'
      exact Pick.winding_eq_zero_of_above P _ fun i => by
        change ((P.vert i).2 : ℝ) ≤ (v.2 : ℝ)
        linarith [(abs_le.mp (hvertices i).2).2]
    · rw [abs_of_neg (lt_of_not_ge h)] at hv'
      exact Pick.winding_eq_zero_of_below P _ fun i => by
        change (v.2 : ℝ) < ((P.vert i).2 : ℝ)
        linarith [(abs_le.mp (hvertices i).2).1]

/-- The bounded side of a circuit in the annulus lies within the outer square. -/
theorem dist_le_outer_of_mem_agreementCircuitInterior
    {h : Lattice → ℤ} {k : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h k γ)
    {x : ℝ × ℝ} {r R : ℝ} (hC : (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r R)
    {v : Lattice} (hv : Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon C)) :
    dist (Pick.toReal v) x ≤ R := by
  by_contra hn
  have hw : (agreementCircuitPolygon C).winding (Pick.toReal v) = 0 := by
    apply winding_zero_of_outside_outerSquare _ hn
    intro z hz
    simpa only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq] using (hC hz).2
  exact ((mem_boundedComplementInterior_iff_winding _ (agreementCircuitPolygon_isSimple C) _).mp hv).2 hw

private noncomputable def annulusSeed (x : ℝ × ℝ) : Lattice :=
  Classical.choose (exists_oddFace_mem_closedOddDiamond x)

private lemma annulusSeed_spec (x : ℝ × ℝ) :
    OddFace (annulusSeed x) ∧ dist (Pick.toReal (annulusSeed x)) x ≤ 1 := by
  obtain ⟨hodd, hdist⟩ := Classical.choose_spec (exists_oddFace_mem_closedOddDiamond x)
  exact ⟨hodd, (dist_comm _ _).trans_le ((dist_le_l1Dist _ _).trans hdist)⟩

/-- Same-sign local circuits give a circuit around the centre if their inner
squares cover a one-step band separating the centre from the exterior. -/
theorem exists_signedAgreementCircuit_of_annulus_cover
    {ι : Type*} {h : Lattice → ℤ} {k : ℤ}
    {x : ℝ × ℝ} {r R b a : ℝ} (hr : 1 ≤ r) (hb : 1 ≤ b) (hbR : b ≤ R)
    (ha : 0 ≤ a) (y : ι → ℝ × ℝ)
    (hcircuits : ∀ i, ∃ (γ : List Lattice) (C : SignedAgreementCircuit h k γ),
      (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus (y i) a (2 * a) ∧
        y i ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hAnn : ∀ i, realSquareAnnulus (y i) a (2 * a) ⊆ realSquareAnnulus x r R)
    (hcover : ∀ z : Lattice, b - 1 < dist (Pick.toReal z) x →
      dist (Pick.toReal z) x ≤ b → ∃ i, Pick.toReal z ∈ Metric.closedBall (y i) a) :
    ∃ (γ : List Lattice) (C : SignedAgreementCircuit h k γ),
      (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r R ∧
        x ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
  let A (u v : Lattice) : Prop := AgreementDiagonal h u v ∧ evenSpin h u = k ∧
    segment ℝ (Pick.toReal u) (Pick.toReal v) ⊆ realSquareAnnulus x r R
  let V := outerSquareFaces x R
  have hsymm : Std.Symm A := by
    constructor
    rintro u v ⟨he, hu, hseg⟩
    exact ⟨agreementDiagonal_symm he, he.2.2.symm.trans hu, by rwa [segment_symm]⟩
  have hblocked {v : Lattice} (hlo : b - 1 < dist (Pick.toReal v) x)
      (hhi : dist (Pick.toReal v) x ≤ b) : v ∉ exteriorOddReachable A V := by
    rintro ⟨w, hw, p⟩
    obtain ⟨i, hi⟩ := hcover v hlo hhi
    obtain ⟨δ, C, hC, hy⟩ := hcircuits i
    have hv := DKKLMCircuitChain.closedBall_subset_interior C ha hC hy hi
    have hmark {u z} (he : CircuitDiagonal h δ u z) : A u z := by
      have hu : u ∈ δ := he.2.elim
        (fun e => Consecutive.left_mem (show Consecutive δ u z from e))
        (fun e => Consecutive.right_mem (show Consecutive δ z u from e))
      exact ⟨he.1, (List.forall_iff_forall_mem.mp C.path.1 u hu).2,
        (segment_subset_boundary_of_circuitDiagonal C he).trans (hC.trans (hAnn i))⟩
    have hw₀ : (agreementCircuitPolygon C).winding (Pick.toReal w) = 0 := by
      apply winding_zero_of_outside_outerSquare _ hw
      intro z hz
      simpa only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq] using
        (hAnn i (hC hz)).2
    exact ((mem_boundedComplementInterior_iff_winding _ (agreementCircuitPolygon_isSimple C)
      _).mp hv).2 ((winding_eq_of_exteriorOddWalk (A := A) C (fun ⦃u z⦄ he => hmark (u := u) (z := z) he) p).symm.trans hw₀)
  have hout {v : Lattice} (hv : v ∈ exteriorOddReachable A V) :
      b < dist (Pick.toReal v) x := by
    obtain ⟨w, hw, p⟩ := hv
    induction p with
    | refl =>
      exact hbR.trans_lt (lt_of_not_ge hw)
    | @tail u v p he ih =>
      by_contra! hv
      have hd := dist_toReal_unitDiagonal he.1.1
      have htri := dist_triangle (Pick.toReal u) (Pick.toReal v) x
      exact hblocked (by linarith) hv ⟨w, hw, p.tail he⟩
  have hseed : annulusSeed x ∈ enclosedOddFaces A V :=
    ⟨(annulusSeed_spec x).1, fun H => (not_lt_of_ge ((annulusSeed_spec x).2.trans hb)) (hout H)⟩
  obtain ⟨γ, C, _, hs, hmarked, _⟩ :=
    exteriorCircuit_some hsymm (fun {_ _} ha => ⟨ha.1, ha.2.1⟩)
      (finite_outerSquareFaces x R) hseed
  have hbound : (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r R := by
    intro z hz
    obtain ⟨i, hi, hz⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hz
    have he := SquareIce.PartialCircuitBlocking.consecutive_getElem hi
    exact (hmarked ⟨Consecutive.rel C.path.2 he, Or.inl he⟩).2.2 hz
  refine ⟨γ, C, hbound, ?_⟩
  refine interior_of_mem_preconnected (convex_closedBall x 1).isPreconnected
    (fun z hz hzB => ?_) (annulusSeed_spec x).2 hs (Metric.mem_closedBall_self zero_le_one)
  have hdist := (hbound hzB).1
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hz
  exact (not_lt_of_ge (hz.trans hr)) hdist

/-- The positive circuit selected from the real annulus. -/
noncomputable def annulusExteriorCircuit? (h : Lattice → ℤ) (x : ℝ × ℝ)
    (r R : ℝ) : Option (List Lattice) :=
  exteriorCircuit? (positiveAnnulusEdge h x r R) (outerSquareFaces x R) (annulusSeed x)

private lemma boundary_subset_annulus_of_marked {h : Lattice → ℤ}
    {x : ℝ × ℝ} {r R : ℝ} {γ : List Lattice} (C : SignedAgreementCircuit h 1 γ)
    (hmark : ∀ ⦃a b⦄, CircuitDiagonal h γ a b → positiveAnnulusEdge h x r R a b) :
    (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r R := by
  intro z hz
  obtain ⟨i, hi, hz⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hz
  have he := SquareIce.PartialCircuitBlocking.consecutive_getElem hi
  exact (hmark ⟨Consecutive.rel C.path.2 he, Or.inl he⟩).2.2 hz

private theorem annulusExteriorCircuit_seed_spec
    {h : Lattice → ℤ} {x : ℝ × ℝ} {r R : ℝ} {γ : List Lattice}
    (hselected : annulusExteriorCircuit? h x r R = some γ) :
    ∃ C : SignedAgreementCircuit h 1 γ,
      (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r R ∧
      Pick.toReal (annulusSeed x) ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
  have hseed : annulusSeed x ∈ enclosedOddFaces (positiveAnnulusEdge h x r R) (outerSquareFaces x R) := by
    by_contra hs
    unfold annulusExteriorCircuit? exteriorCircuit? selectDualCircuit? at hselected
    rw [dif_neg (fun hs' => hs hs'.1)] at hselected
    cases hselected
  obtain ⟨δ, D, hδ, hinside, hmark, _⟩ := exteriorCircuit_some (positiveAnnulusEdge_symm h x r R)
    (fun {_ _} he => ⟨he.1, he.2.1⟩) (finite_outerSquareFaces x R) hseed
  have heq : δ = γ := Option.some.inj (hδ.symm.trans hselected)
  subst δ
  exact ⟨D, boundary_subset_annulus_of_marked D hmark, hinside⟩

/-- A selected circuit is an actual positive agreement circuit in the real
annulus on the configuration from which it was selected. -/
theorem annulusExteriorCircuit_spec
    {h : Lattice → ℤ} {x : ℝ × ℝ} {r R : ℝ} {γ : List Lattice}
    (hselected : annulusExteriorCircuit? h x r R = some γ) :
    ∃ C : SignedAgreementCircuit h 1 γ,
      (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r R := by
  obtain ⟨C, hann, _⟩ := annulusExteriorCircuit_seed_spec hselected
  exact ⟨C, hann⟩

/-- Exterior selection in the all-positive configuration supplies a single
covering circuit for every selectable positive contour of the annulus. -/
theorem exists_annulusExteriorCircuit_cover_of_all_positive
    {g : Lattice → ℤ} (hg : ∀ u, EvenFace u → evenSpin g u = 1)
    {x : ℝ × ℝ} {r R : ℝ} {h : Lattice → ℤ} {γ : List Lattice}
    (hselected : annulusExteriorCircuit? h x r R = some γ) :
    ∃ (β : List Lattice) (B : SignedAgreementCircuit g 1 β),
      annulusExteriorCircuit? g x r R = some β ∧
      ∀ {H : Lattice → ℤ} {δ : List Lattice} (C : SignedAgreementCircuit H 1 δ),
        annulusExteriorCircuit? H x r R = some δ →
        boundedComplementInterior (agreementCircuitPolygon C) ⊆
          boundedComplementInterior (agreementCircuitPolygon B) := by
  let A := positiveAnnulusEdge g x r R
  let V := outerSquareFaces x R
  have hflat {H : Lattice → ℤ} {δ : List Lattice} (C : SignedAgreementCircuit H 1 δ)
      (hs : annulusExteriorCircuit? H x r R = some δ) :
      ∃ F : SignedAgreementCircuit g 1 δ,
        (∀ ⦃u v⦄, CircuitDiagonal g δ u v → A u v) ∧
        (∀ u ∉ V, OddFace u → (agreementCircuitPolygon F).winding (Pick.toReal u) = 0) ∧
        Pick.toReal (annulusSeed x) ∈ boundedComplementInterior (agreementCircuitPolygon F) := by
    obtain ⟨C', hann, hseed⟩ := annulusExteriorCircuit_seed_spec hs
    have F : SignedAgreementCircuit g 1 δ := by
      refine ⟨⟨C.path.1.imp (fun {_} he => ⟨he.1, hg _ he.1⟩), ?_⟩,
        C.2.1, C.2.2.1, C.2.2.2⟩
      apply C.path.2.imp
      intro u v he
      exact ⟨he.1, he.2.1, (hg u he.2.1).trans (hg v (evenFace_of_diagonal he.1 he.2.1)).symm⟩
    refine ⟨F, fun {_ _} he => positiveAnnulusEdge_of_circuitDiagonal F hann he, ?_, hseed⟩
    intro u hu _
    apply winding_zero_of_outside_outerSquare _ hu
    intro z hz
    simpa only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq] using (hann hz).2
  obtain ⟨C, _⟩ := annulusExteriorCircuit_spec hselected
  obtain ⟨F, hmarked, hfar, hseed⟩ := hflat C hselected
  have hs := mem_enclosedOddFaces_of_mem_interior F hmarked hfar (annulusSeed_spec x).1 hseed
  obtain ⟨β, B, hβ, _, _, hmax⟩ := exteriorCircuit_some (positiveAnnulusEdge_symm g x r R)
    (fun {_ _} he => ⟨he.1, he.2.1⟩) (finite_outerSquareFaces x R) hs
  refine ⟨β, B, hβ, ?_⟩
  intro H δ C hδ
  obtain ⟨F, hmarked, hfar, hseed⟩ := hflat C hδ
  exact hmax F hmarked hfar hseed

private lemma exists_oddDiagonal_across_evenDiagonal {a b : Lattice}
    (hab : DiagonalAdjacent a b) (ha : EvenFace a) :
    ∃ v w : Lattice, OddFace v ∧ OddFace w ∧ DiagonalAdjacent v w ∧ a + b = v + w ∧
      Adjacent a v ∧ Adjacent a w := by
  let v := (a.1, b.2)
  let w := (b.1, a.2)
  have hv : Adjacent a v := by
    rw [adjacent_iff_coords]
    dsimp [v]
    rcases diagonalAdjacent_iff_coords.mp hab with hs | hs | hs | hs <;> omega
  have hw : Adjacent a w := by
    rw [adjacent_iff_coords]
    dsimp [w]
    rcases diagonalAdjacent_iff_coords.mp hab with hs | hs | hs | hs <;> omega
  refine ⟨v, w, oddFace_of_even_adjacent hv ha, oddFace_of_even_adjacent hw ha, ?_, ?_, hv, hw⟩
  · rw [diagonalAdjacent_iff_coords]
    dsimp [v, w]
    rcases diagonalAdjacent_iff_coords.mp hab with hs | hs | hs | hs <;> omega
  · exact Prod.ext rfl (add_comm _ _)

private lemma one_odd_side_mem_interior
    {h : Lattice → ℤ} {k : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h k γ) {a b v w : Lattice}
    (he : CircuitDiagonal h γ a b) (hv : OddFace v) (hw : OddFace w)
    (hvw : DiagonalAdjacent v w) (hsum : a + b = v + w) :
    Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon C) ∨
      Pick.toReal w ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
  have hwind := winding_ne_of_circuitDiagonal C he hvw hv hsum
  have hodd_off (u : Lattice) (hu : OddFace u) :
      Pick.toReal u ∉ (agreementCircuitPolygon C).boundary := by
    intro huB
    obtain ⟨i, hi, huB⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C huB
    exact (notMem_embeddedAgreementEdges_of_l1Dist_lt (h := h) hu (by simp [l1Dist]))
      ⟨γ[i], γ[i + 1], List.isChain_iff_getElem.mp C.path.2 i hi, huB⟩
  rw [mem_boundedComplementInterior_iff_winding _ (agreementCircuitPolygon_isSimple C),
    mem_boundedComplementInterior_iff_winding _ (agreementCircuitPolygon_isSimple C)]
  by_cases h0 : (agreementCircuitPolygon C).winding (Pick.toReal v) = 0
  · exact Or.inr ⟨hodd_off w hw, fun h => hwind (h0.trans h.symm)⟩
  · exact Or.inl ⟨hodd_off v hv, h0⟩

/-- Every vertex on the circuit has an adjacent odd face in its strict
interior. -/
theorem exists_oddAdjacent_mem_interior_of_mem_circuit
    {h : Lattice → ℤ} {k : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h k γ) {a : Lattice} (ha : a ∈ γ) :
    ∃ v, OddFace v ∧ Adjacent a v ∧
      Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
  obtain ⟨b, hab⟩ : ∃ b, CircuitDiagonal h γ a b := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    by_cases hnext : i + 1 < γ.length
    · have hp := SquareIce.PartialCircuitBlocking.consecutive_getElem (γ := γ) hnext
      exact ⟨γ[i + 1], Consecutive.rel C.path.2 hp, Or.inl hp⟩
    · have hlength := C.2.2.2
      have hpred : i - 1 + 1 = i := by omega
      have hprev : i - 1 + 1 < γ.length := by omega
      have hp : Consecutive γ γ[i - 1] γ[i] := by
        simpa only [hpred] using
          SquareIce.PartialCircuitBlocking.consecutive_getElem (γ := γ) hprev
      exact ⟨γ[i - 1], agreementDiagonal_symm (Consecutive.rel C.path.2 hp), Or.inr hp⟩
  obtain ⟨v, w, hv, hw, hvw, hsum, hav, haw⟩ :=
    exists_oddDiagonal_across_evenDiagonal hab.1.1 hab.1.2.1
  rcases one_odd_side_mem_interior C hab hv hw hvw hsum with hI | hI
  · exact ⟨v, hv, hav, hI⟩
  · exact ⟨w, hw, haw, hI⟩

private lemma disjoint_pathTrace_of_oppositeSigns
    {h : Lattice → ℤ} {k l : ℤ} {γ δ : List Lattice} (C : SignedAgreementCircuit h k γ)
    (D : SignedAgreementCircuit h l δ) (hkl : k ≠ l) :
    Disjoint (PathTrace γ) (PathTrace δ) := by
  refine disjoint_left.mpr fun q hqγ hqδ => ?_
  obtain ⟨u, huγ, huδ⟩ := SquareIce.PartialCircuitBlocking.exists_common_vertex_of_signedAgreementPath_trace_intersection
    C.path D.path ⟨hqγ, hqδ⟩
  exact hkl (((List.forall_iff_forall_mem.mp C.path.1 u huγ).2).symm.trans
    (List.forall_iff_forall_mem.mp D.path.1 u huδ).2)

/-- The entire trace of a nested circuit of the other sign lies inside the
outer polygon. -/
theorem pathTrace_subset_interior_of_nested_oppositeSigns
    {h : Lattice → ℤ} {k l : ℤ} {γ δ : List Lattice} (C : SignedAgreementCircuit h k γ)
    (D : SignedAgreementCircuit h l δ) (hkl : k ≠ l)
    (hnest : boundedComplementInterior (agreementCircuitPolygon D) ⊆
      boundedComplementInterior (agreementCircuitPolygon C)) :
    PathTrace δ ⊆ boundedComplementInterior (agreementCircuitPolygon C) := by
  have hdis := disjoint_pathTrace_of_oppositeSigns C D hkl
  have hoff : PathTrace δ ⊆ (agreementCircuitPolygon C).boundaryᶜ := fun _ hz hb =>
    disjoint_left.mp hdis
      (SquareIce.PartialCircuitBlocking.agreementCircuitPolygon_boundary_subset_pathTrace C hb) hz
  have hi : 0 + 1 < δ.length := by have := D.2.2.2; omega
  let a := δ[0]'(by omega)
  let b := δ[1]'(by omega)
  have hab : Consecutive δ a b := SquareIce.PartialCircuitBlocking.consecutive_getElem hi
  have he := Consecutive.rel D.path.2 hab
  obtain ⟨v, w, hv, hw, hvw, hsum, _, _⟩ := exists_oddDiagonal_across_evenDiagonal he.1 he.2.1
  have hine := one_odd_side_mem_interior D ⟨he, Or.inl hab⟩ hv hw hvw hsum
  have hseg : segment ℝ (Pick.toReal v) (Pick.toReal w) ⊆
      (agreementCircuitPolygon C).boundaryᶜ := by
    intro q hq hqC
    obtain ⟨i, hi, hqC'⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hqC
    have ha := List.isChain_iff_getElem.mp C.path.2 i hi
    have hm := even_odd_segment_intersection_eq_midpoint ha.1 ha.2.1 hvw hv ⟨hqC', hq⟩
    rcases eq_or_swap_of_diagonal_midpoint ha.1 he.1 ha.2.1 he.2.1 (hm.trans hsum.symm) with
      ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂] at hqC'
      exact hoff ⟨a, b, hab, hqC'⟩ hqC
    · rw [h₁, h₂, segment_symm] at hqC'
      exact hoff ⟨a, b, hab, hqC'⟩ hqC
  have hmid : midpoint ℝ (Pick.toReal v) (Pick.toReal w) =
      midpoint ℝ (Pick.toReal a) (Pick.toReal b) := by
    rw [midpoint_eq_smul_add, midpoint_eq_smul_add, ← Pick.toReal_add, ← Pick.toReal_add, hsum]
  have hmidC : midpoint ℝ (Pick.toReal v) (Pick.toReal w) ∈
      boundedComplementInterior (agreementCircuitPolygon C) := by
    rcases hine with hvI | hwI
    · exact interior_of_mem_preconnected (convex_segment _ _).isPreconnected hseg
        (left_mem_segment ℝ _ _) (hnest hvI) (midpoint_mem_segment (𝕜 := ℝ) _ _)
    · exact interior_of_mem_preconnected (convex_segment _ _).isPreconnected hseg
        (right_mem_segment ℝ _ _) (hnest hwI) (midpoint_mem_segment (𝕜 := ℝ) _ _)
  have hmidTrace : midpoint ℝ (Pick.toReal v) (Pick.toReal w) ∈ PathTrace δ := by
    rw [hmid]
    exact ⟨a, b, hab, midpoint_mem_segment (𝕜 := ℝ) _ _⟩
  exact fun _ h => interior_of_mem_preconnected (isPreconnected_pathTrace δ) hoff hmidTrace hmidC h

/-- An interior negative circuit enclosing the centre and its positive
boundary form an alternating pair in the real annulus. -/
theorem continuousNestedCircuit_of_interiorNegative
    {h : Lattice → ℤ} {γ δ : List Lattice} {x : ℝ × ℝ} {r R : ℝ}
    (C : SignedAgreementCircuit h 1 γ) (D : SignedAgreementCircuit h (-1) δ)
    (hC : (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r R)
    (hD : (agreementCircuitPolygon D).boundary ⊆ realSquareAnnulus x r R)
    (hx : x ∈ boundedComplementInterior (agreementCircuitPolygon D))
    (hvertices : ∀ u ∈ δ, Pick.toReal u ∈ boundedComplementInterior (agreementCircuitPolygon C)) :
    continuousNestedCircuit h x r R 1 (-1) := by
  have hbC := SquareIce.PartialCircuitBlocking.agreementCircuitPolygon_boundary_subset_pathTrace C
  have hbD := SquareIce.PartialCircuitBlocking.agreementCircuitPolygon_boundary_subset_pathTrace D
  have hdis := disjoint_pathTrace_of_oppositeSigns C D (by norm_num)
  have hoff : PathTrace δ ⊆ (agreementCircuitPolygon C).boundaryᶜ := fun _ hz hb =>
    disjoint_left.mp hdis (hbC hb) hz
  have hi : 0 + 1 < δ.length := by have := D.2.2.2; omega
  have hstart := SquareIce.PartialCircuitBlocking.consecutive_getElem hi
  have htr : PathTrace δ ⊆ boundedComplementInterior (agreementCircuitPolygon C) :=
    fun _ hz => interior_of_mem_preconnected (isPreconnected_pathTrace δ) hoff
      (mem_pathTrace_of_consecutive hstart).1 (hvertices _ (Consecutive.left_mem hstart)) hz
  refine ⟨γ, δ, C.2.2.2, D.2.2.2, C, D, hC, hD, hdis.mono hbC hbD, hx, ?_⟩
  intro z hz
  apply mem_interior_of_bounded_component_of_inside_trace (agreementCircuitPolygon C)
    (agreementCircuitPolygon_isSimple C) htr (isPreconnected_pathTrace γ) hbC
    (disjoint_left.mp hdis)
  exact hz.2.subset (connectedComponentIn_mono z (compl_subset_compl.mpr hbD))

/-- The positive circuit selected from the exterior keeps a negative circuit
from an alternating pair in its bounded side. -/
theorem annulusExteriorCircuit_some_of_continuousNestedCircuit
    {h : Lattice → ℤ} {x : ℝ × ℝ} {r R : ℝ} (hr : 1 ≤ r)
    (hpair : continuousNestedCircuit h x r R 1 (-1)) :
    ∃ (γ δ : List Lattice) (C : SignedAgreementCircuit h 1 γ) (D : SignedAgreementCircuit h (-1) δ),
      annulusExteriorCircuit? h x r R = some γ ∧
      (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r R ∧
      (agreementCircuitPolygon D).boundary ⊆ realSquareAnnulus x r R ∧
      x ∈ boundedComplementInterior (agreementCircuitPolygon D) ∧
      PathTrace δ ⊆ boundedComplementInterior (agreementCircuitPolygon C) ∧
      boundedComplementInterior (agreementCircuitPolygon D) ⊆
        boundedComplementInterior (agreementCircuitPolygon C) := by
  obtain ⟨α, β, _, _, C, D, hC, hD, _, hxD, hnest⟩ := hpair
  let A := positiveAnnulusEdge h x r R
  let V := outerSquareFaces x R
  let seed := annulusSeed x
  obtain ⟨hseed, hd⟩ := annulusSeed_spec x
  have hdist : dist (Pick.toReal seed) x ≤ r := hd.trans hr
  have hmarked : ∀ ⦃a b : Lattice⦄, CircuitDiagonal h α a b → A a b :=
    fun {_ _} he => positiveAnnulusEdge_of_circuitDiagonal C hC he
  have hball : Metric.closedBall x r ⊆ (agreementCircuitPolygon C).boundaryᶜ := by
    intro q hq hqB
    have hqr : dist q x ≤ r := hq
    have hqR : r < dist q x := by
      simpa only [Prod.dist_eq, Real.dist_eq] using (hC hqB).1
    exact (not_lt_of_ge hqr) hqR
  have hseedI : Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon C) :=
    interior_of_mem_preconnected (convex_closedBall _ _).isPreconnected hball
      (Metric.mem_closedBall_self ((dist_nonneg (x := Pick.toReal seed) (y := x)).trans hdist))
      (hnest hxD) hdist
  have hfar (v : Lattice) (hv : v ∉ V) (_ : OddFace v) :
      (agreementCircuitPolygon C).winding (Pick.toReal v) = 0 := by
    apply winding_zero_of_outside_outerSquare _ hv
    intro z hz
    simpa only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq] using (hC hz).2
  have hseedE := mem_enclosedOddFaces_of_mem_interior C hmarked hfar hseed hseedI
  obtain ⟨γ, G, hselected, _, hG, hmax⟩ := exteriorCircuit_some (positiveAnnulusEdge_symm h x r R)
    (fun {_ _} he => ⟨he.1, he.2.1⟩) (finite_outerSquareFaces x R) hseedE
  have hDG := hnest.trans (hmax C hmarked hfar hseedI)
  exact ⟨γ, β, G, D, hselected, boundary_subset_annulus_of_marked G hG, hD, hxD,
    pathTrace_subset_interior_of_nested_oppositeSigns G D (by norm_num) hDG, hDG⟩

/-- On the real annulus, the selected circuit is unchanged when the even
spins on and outside that circuit are kept fixed. -/
theorem annulusExteriorCircuit_eq_of_evenSpin_eq_exterior
    {h g : Lattice → ℤ} {x : ℝ × ℝ} {r R : ℝ}
    {γ : List Lattice} (C : SignedAgreementCircuit h 1 γ)
    (hC : (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r R)
    (hspin : ∀ u, dist (Pick.toReal u) x ≤ R →
      Pick.toReal u ∉ boundedComplementInterior (agreementCircuitPolygon C) →
      evenSpin h u = evenSpin g u) :
    annulusExteriorCircuit? h x r R = annulusExteriorCircuit? g x r R := by
  let A := positiveAnnulusEdge h x r R
  let B := positiveAnnulusEdge g x r R
  let P := agreementCircuitPolygon C
  have hexterior (a b : Lattice) (hz : midpoint ℝ (Pick.toReal a) (Pick.toReal b) ∉
      boundedComplementInterior P) (hab : DiagonalAdjacent a b) (ha : EvenFace a)
      (hseg : segment ℝ (Pick.toReal a) (Pick.toReal b) ⊆ realSquareAnnulus x r R) :
      evenSpin h a = evenSpin g a ∧ evenSpin h b = evenSpin g b := by
    have habox : dist (Pick.toReal a) x ≤ R := by
      simpa only [Prod.dist_eq, Real.dist_eq] using (hseg (left_mem_segment ℝ _ _)).2
    have hbbox : dist (Pick.toReal b) x ≤ R := by
      simpa only [Prod.dist_eq, Real.dist_eq] using (hseg (right_mem_segment ℝ _ _)).2
    exact ⟨hspin a habox fun haI => hz (midpoint_mem_interior_of_even_segment C hab ha
      (left_mem_segment ℝ _ _) haI),
      hspin b hbbox fun hbI => hz (midpoint_mem_interior_of_even_segment C hab ha
        (right_mem_segment ℝ _ _) hbI)⟩
  have heq (a b : Lattice) (hz : midpoint ℝ (Pick.toReal a) (Pick.toReal b) ∉
      boundedComplementInterior P) : A a b ↔ B a b := by
    constructor
    · intro he
      obtain ⟨ha, hb⟩ := hexterior a b hz he.1.1 he.1.2.1 he.2.2
      exact ⟨⟨he.1.1, he.1.2.1, ha.symm.trans (he.1.2.2.trans hb)⟩,
        ha.symm.trans he.2.1, he.2.2⟩
    · intro he
      obtain ⟨ha, hb⟩ := hexterior a b hz he.1.1 he.1.2.1 he.2.2
      exact ⟨⟨he.1.1, he.1.2.1, ha.trans (he.1.2.2.trans hb.symm)⟩,
        ha.trans he.2.1, he.2.2⟩
  apply exteriorCircuit_eq_of_eq_exterior_marked C
    (fun {_ _} he => positiveAnnulusEdge_of_circuitDiagonal C hC he) ?_ ?_ heq
  · intro a b he
    have hm := segment_subset_boundary_of_circuitDiagonal C he (midpoint_mem_segment (𝕜 := ℝ) _ _)
    exact (heq a b (fun hi => hi.1 hm)).mp (positiveAnnulusEdge_of_circuitDiagonal C hC he)
  · intro v hv _
    apply winding_zero_of_outside_outerSquare _ hv
    intro z hz
    simpa only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq] using (hC hz).2

end SquareIce.TorusLimit.DKKLMExteriorCircuit
