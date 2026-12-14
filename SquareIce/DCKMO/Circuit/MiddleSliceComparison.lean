import SquareIce.DCKMO.Circuit.CappedComponentLaw
import SquareIce.DCKMO.Circuit.FixedCylinderSlice
import SquareIce.DCKMO.Circuit.SliceComparison
import SquareIce.DCKMO.Circuit.OuterSliceFences

/-!
# The middle crossings after observing paths from the outer rows

In Lemma 4.5 of Duminil-Copin, Karrila, Manolescu and Oulamara
(doi:10.4171/JEMS/1436), the fences isolate selected middle domains.
When a connected middle domain stays unobserved, all its possible
crossings use the same component of the remaining random heights.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology SquareIce InfiniteVolume SimpleGraph
open SquareIce.Environment.Torus.SixVertexRowTrace
open SquareIce.RaySpinka.HeightRSW SquareIce.RaySpinka.AbsoluteCrossingSelection
open SquareIce.DCKMOStripBoundary
open SquareIce.RaySpinka.DCKMOCylinderComponentLaw
open scoped Classical

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

variable {N m k : ℕ}

private abbrev Face (N m : ℕ) := Fin (N + 1) × Fin (m + 1)

private theorem middleCrossing_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (i : G →g H) {A B : Set V} {A' B' D' : Set W} {P : V → Prop} {Q : W → Prop}
    (ha : MapsTo i A A') (hb : MapsTo i B B') (hD : ∀ v, i v ∈ D')
    (hp : ∀ v, P v → Q (i v)) (h : Crossing univ A B G.Adj P) :
    Crossing D' A' B' H.Adj Q := by
  obtain ⟨p, hne, hstart, hend, hval, hchain⟩ := h
  have hn : p.map i ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
  refine ⟨p.map i, hn, ?_, ?_, ?_, ?_⟩
  · rw [List.head_map]
    exact ha hstart
  · rw [List.getLast_map]
    exact hb hend
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ⟨hD v, hp v (hval v hv).2⟩
  · exact List.isChain_map_of_isChain i (fun _ _ hxy => i.map_adj hxy) hchain

/-- A high crossing of a selected middle domain is bounded by the crossing
probability of the entire strip. The observation need only retain the
domain in one component, since comparison permits other free faces. -/
theorem cylinderComponentHeights_middleRegion_crossing_le {R : ℕ} (hR : 0 < R)
    (hhalf : 2 * k = N + 1) (hN : 2 < N + 1)
    {E M : Finset (Face N m)} (c : (cylinderFaceGraph E).ConnectedComponent)
    {η : Fin (N + 1) → Fin (m + 1) → ℤ} (hη : η ∈ cylinderHeightFinset N m k 0)
    (e : cylinderComponentClosure c ↪ Lattice)
    (he : ∀ u v : cylinderComponentClosure c, CylinderFaceAdjacent u.1 v.1 ↔ ColoringAdjacent (e u) (e v))
    {left : ℤ} (hl : Even left)
    (hcol : ∀ v : cylinderComponentClosure c, cylinderColumn (N + 1) ((e v).1 + left) = v.1.1)
    {offset : ℤ} (ho : Even offset) (ho₀ : 0 ≤ offset) (ho₁ : offset + 3 * (R : ℤ) ≤ m)
    (hrow : ∀ v : cylinderComponentClosure c, (e v).2 + offset = (v.1.2.val : ℤ))
    (hrows : ∀ u : c.supp, 0 < (cylinderComponentPlanarFace c e u).1.2 ∧
      (cylinderComponentPlanarFace c e u).1.2 < 3 * (R : ℤ))
    {cap level : ℤ} (hcap : Even cap) (hcap₀ : 0 ≤ cap) (hlevel : 0 < level)
    (htrace : ∀ v ∈ cylinderComponentClosure c, v ∉ E → η v.1 v.2 ≤ cap)
    (I : Set ℤ) {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * R)))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * R))
      (flatStripReference_parity (3 * R)) (flatStripReference_bound (3 * R))
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    (i : cylinderFaceGraph M →g c.toSimpleGraph)
    (hface : ∀ x : M, (i x).1.1 = x.1)
    (hM : ∀ x : M, offset + (R : ℤ) ≤ (x.1.2.val : ℤ) ∧
      (x.1.2.val : ℤ) ≤ offset + 2 * (R : ℤ))
    (hbottom : ∀ x : M, (x.1.2.val : ℤ) = offset + (R : ℤ) →
      (cylinderComponentPlanarFace c e (i x)).1.1 ∈ I) :
    let A := cylinderComponentHeights N m k 0 E η c
    let P (g : c.supp → ℤ) := Crossing univ
      {x : M | (x.1.2.val : ℤ) = offset + (R : ℤ)}
      {x | (x.1.2.val : ℤ) = offset + 2 * (R : ℤ)}
      (cylinderFaceGraph M).Adj (fun x => level + 2 + cap ≤ g (i x))
    (((A.filter P).card : ℕ) : ℝ) / A.card ≤
      2 * (ν : Measure (StripHeights (flatStripReference (3 * R)))).real (middleStripVerticalEvent I level) := by
  intro A P
  let _ : Nonempty ↥A := (cylinderComponentHeights_nonempty 0 E hη c).coe_sort
  let loc := cylinderComponentPlanarFace c e
  let Q (g : A) := Crossing
    {x | (R : ℤ) ≤ (loc x).1.2 ∧ (loc x).1.2 ≤ 2 * (R : ℤ)}
    {x | (loc x).1.2 = (R : ℤ) ∧ (loc x).1.1 ∈ I} {x | (loc x).1.2 = 2 * (R : ℤ)}
    c.toSimpleGraph.Adj (fun x => level + 2 + cap ≤ g.1 x)
  have horigin (x : M) : (loc (i x)).1.2 + offset = (x.1.2.val : ℤ) := by
    let u : cylinderComponentClosure c := ⟨(i x).1.1, Or.inl ⟨i x, rfl⟩⟩
    change (e u).2 + offset = (x.1.2.val : ℤ)
    exact (hrow u).trans (congrArg (fun v : Face N m => (v.2.val : ℤ)) (hface x))
  have hcross (g : A) (hg : P g.1) : Q g := by
    apply middleCrossing_map i _ _ _ (fun _ h => h) hg
    · intro x hx
      have hx' : (x.1.2.val : ℤ) = offset + (R : ℤ) := hx
      have hloc := horigin x
      exact ⟨by omega, hbottom x hx'⟩
    · intro x hx
      have hx' : (x.1.2.val : ℤ) = offset + 2 * (R : ℤ) := hx
      have hloc := horigin x
      change (loc (i x)).1.2 = 2 * (R : ℤ)
      omega
    · intro x
      have hx := hM x
      have hloc := horigin x
      exact ⟨by omega, by omega⟩
  let incl : ↥(A.filter P) → {g : A // Q g} := fun g =>
    ⟨⟨g.1, (Finset.mem_filter.mp g.2).1⟩, hcross _ (Finset.mem_filter.mp g.2).2⟩
  have hcount : (Nat.card ↥(A.filter P) : ℝ) ≤ Nat.card {g : A // Q g} := by
    exact_mod_cast Nat.card_le_card_of_injective incl (fun _ _ h =>
      Subtype.ext (congrArg (fun z : {g : A // Q g} => z.1.1) h))
  have hratio : ((A.filter P).card : ℝ) / A.card ≤ finiteUniformMass Q := by
    unfold finiteUniformMass
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at hcount ⊢
    exact div_le_div_of_nonneg_right hcount (by positivity)
  exact hratio.trans (cylinderComponentHeights_crossing_le_middleStrip c e hR hhalf hN hη
    he hl hcol ho ho₀ ho₁ hrow hrows hcap hcap₀ hlevel htrace I hφ hν)

/-- For a connected middle region contained in the unobserved faces,
its inclusion lands in one component for every filling of the exterior. -/
def cylinderMiddleRegionInclusion {E M : Finset (Face N m)}
    (hME : M ⊆ E) (hconn : (cylinderFaceGraph M).Connected) (seed : M) :
    let v : E := ⟨seed.1, hME seed.2⟩
    cylinderFaceGraph M →g ((cylinderFaceGraph E).connectedComponentMk v).toSimpleGraph := by
  intro v
  let along : cylinderFaceGraph M →g cylinderFaceGraph E :=
    ⟨fun x => ⟨x.1, hME x.2⟩,
      fun {_ _} h => ⟨fun he => h.1 (Subtype.ext (congrArg (fun u : E => u.1) he)), h.2⟩⟩
  exact ⟨fun x => ⟨along x, ConnectedComponent.sound ((hconn x seed).map along)⟩,
    fun h => along.map_adj h⟩

@[simp] theorem cylinderMiddleRegionInclusion_face {E M : Finset (Face N m)}
    (hME : M ⊆ E) (hconn : (cylinderFaceGraph M).Connected) (seed x : M) :
    ((cylinderMiddleRegionInclusion hME hconn seed) x).1.1 = x.1 := rfl

/-- Once the middle regions lie in distinct unobserved components, we
multiply their crossing probability bounds on the same exterior. -/
theorem conditionedCylinderHeights_middleRegions_probability_le_pow {ι : Type*} [Fintype ι]
    (hhalf : 2 * k = N + 1) (E : Finset (Face N m))
    {η : Fin (N + 1) → Fin (m + 1) → ℤ} (hη : η ∈ cylinderHeightFinset N m k 0)
    (c : ι ↪ (cylinderFaceGraph E).ConnectedComponent) (middle : ι → Finset (Face N m))
    (i : ∀ p, cylinderFaceGraph (middle p) →g (c p).toSimpleGraph)
    (hi : ∀ (p : ι) (x : middle p), (i p x).1.1 = x.1)
    (P : ∀ p : ι, (middle p → ℤ) → Prop) {q : ℝ}
    (hbound : ∀ p, let A := cylinderComponentHeights N m k 0 E η (c p)
      ((A.filter (fun g => P p (g ∘ i p))).card : ℝ) / A.card ≤ q) :
    let A := conditionedCylinderHeights N m k 0 E η
    ((@Finset.filter _ (fun f => ∀ p, P p (fun x => f x.1.1 x.1.2))
      (fun _ => Classical.propDecidable _) A).card : ℝ) / A.card ≤ q ^ Fintype.card ι := by
  intro A
  let J := (Finset.univ : Finset ι).map c
  let Q (d : (cylinderFaceGraph E).ConnectedComponent) (g : d.supp → ℤ) :=
    ∀ (p : ι) (h : c p = d), P p (fun x => g (h ▸ i p x))
  have hQ (d : (cylinderFaceGraph E).ConnectedComponent) (hd : d ∈ J) :
      let B := cylinderComponentHeights N m k 0 E η d
      ((@Finset.filter _ (Q d) (fun _ => Classical.propDecidable _) B).card : ℝ) / B.card ≤ q := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hd
    intro B
    have hsub : @Finset.filter _ (Q (c p)) (fun _ => Classical.propDecidable _) B ⊆
        B.filter (fun g => P p (g ∘ i p)) := by
      intro g hg
      obtain ⟨hgB, hgQ⟩ :=
        (@Finset.mem_filter _ (Q (c p)) (fun _ => Classical.propDecidable _) B g).mp hg
      exact Finset.mem_filter.mpr ⟨hgB, hgQ p rfl⟩
    exact (div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card hsub) (by positivity)).trans (hbound p)
  have hP (f : Fin (N + 1) → Fin (m + 1) → ℤ) (_ : f ∈ A)
      (hf : ∀ p, P p (fun x => f x.1.1 x.1.2))
      (d : (cylinderFaceGraph E).ConnectedComponent) (_ : d ∈ J) :
      Q d (fun x => f x.1.1.1 x.1.1.2) := by
    intro p hp
    subst d
    simp only [hi p]
    exact hf p
  have hbound' := conditionedCylinderHeights_probability_le_pow hhalf 0 E hη J
    (fun f => ∀ p, P p (fun x => f x.1.1 x.1.2)) Q hP (q := q) hQ
  simpa only [A, J, Finset.card_map, Finset.card_univ] using hbound'

/-- For each selected triple and original component we retain a connected
middle domain between that triple's two middle rows. -/
structure CylinderMiddleDomains (D : Finset (Face N m)) (R t : ℕ) where
  good : Finset (Fin t × (cylinderFaceGraph D).ConnectedComponent)
  domain : good → Finset (Face N m)
  subset (p : good) : domain p ⊆ D
  connected (p : good) : (cylinderFaceGraph (domain p)).Connected
  component (p : good) (x : domain p) :
    (cylinderFaceGraph D).connectedComponentMk ⟨x.1, subset p x.2⟩ = p.1.2
  rows (p : good) (x : domain p) :
    p.1.1.val * (3 * R) + R ≤ x.1.2.val ∧ x.1.2.val ≤ p.1.1.val * (3 * R) + 2 * R

namespace CylinderMiddleDomains

variable {D : Finset (Face N m)} {R t : ℕ} (M : CylinderMiddleDomains D R t)

private def offset (p : M.good) : ℕ := p.1.1.val * (3 * R)

/-- A high crossing in every selected middle domain. -/
def ridge (level : ℤ) (f : Fin (N + 1) → Fin (m + 1) → ℤ) : Prop :=
  ∀ p : M.good, Crossing univ
    {x : M.domain p | (x.1.2.val : ℤ) = (M.offset p : ℤ) + (R : ℤ)}
    {x | (x.1.2.val : ℤ) = (M.offset p : ℤ) + 2 * (R : ℤ)}
    (cylinderFaceGraph (M.domain p)).Adj (fun x => level ≤ f x.1.1 x.1.2)

/-- The observation leaves all the selected middle domains free. -/
def unobserved (starts : Set D) (cap : ℤ) (f : Fin (N + 1) → Fin (m + 1) → ℤ) : Prop :=
  ∀ p : M.good, M.domain p ⊆ cylinderSuperlevelInterior D starts cap f

/-- The revealed zero-crossing clusters determine one middle domain
per selected component and triple of slices. The alternating event
forces the ordinary ridge in every chosen domain. -/
theorem exists_fixed_middle_domains_of_alternatingRevelation
    {n R t : ℕ} (hhalf : 2 * k = N + 1) (hN : 2 < N + 1) (hR : 0 < R)
    (hm : 3 * t * R ≤ m + 1)
    {S : Fin (2 * n) → Fin (N + 1)} {K : ℤ} (hK : 3 < K)
    {ξ : Fin (N + 1) → Fin (m + 2) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N (m + 1) k 0)
    (hA : HasCylinderAlternatingCrossingsAt ξ K n S) :
    let Z := cylinderAlternatingZeroStarts (m := m) S
    let V := ((cylinderLowerCluster ξ 1 Z)ᶜ : Finset (Face N (m + 1)))
    let D := (cylinderClosedLowerCluster ξ 1 Z)ᶜ
    let I := {i : Fin (2 * n) // i.val % 2 ≠ 0}
    let c := cylinderAlternatingHighComponent hhalf (by omega : 2 < K) hξ hA
    ∀ (base : V ↪ Lattice)
      (_ : ∀ u : V, cylinderColumn (N + 1) (base u).1 = u.1.1 ∧ (base u).2 = (u.1.2.val : ℤ))
      (_ : ∀ u v : V, CylinderFaceAdjacent u.1 v.1 ↔ ColoringAdjacent (base u) (base v))
      (pairs : Finset (Fin t × I)),
      ∃ M : CylinderMiddleDomains D R t,
        M.good = pairs.image (fun p => (p.1, c p.2)) ∧
        ∀ η ∈ conditionedCylinderHeights N (m + 1) k 0 D ξ,
          HasCylinderAlternatingCrossingsAt η K n S → M.ridge (K - 1) η := by
  intro Z V D I c base hbase hadj pairs
  let C := conditionedCylinderHeights N (m + 1) k 0 D ξ
  have hRevel := cylinderAlternatingRevelation_eq_conditioned hhalf hξ hA
  have hξC : ξ ∈ C := Finset.mem_filter.mpr ⟨hξ, fun _ _ => rfl⟩
  let root (i : I) : (c i).supp :=
    ⟨⟨(S i.1, 0), alternatingHighStart_mem_unrevealed hhalf (by omega) hξ hA i.1 i.2⟩, rfl⟩
  have hcross (η : Fin (N + 1) → Fin (m + 2) → ℤ) (hη : η ∈ C)
      (hηA : HasCylinderAlternatingCrossingsAt η K n S) (i : I) :
      HasComponentVerticalLevelCrossing (c i) (fun v => η v.1.1.1 v.1.1.2) (S i.1) K :=
    (alternatingCrossingsAt_iff_componentEvents hhalf hK hξ hA
      (hRevel.symm ▸ hη)).mp hηA (c i) i.1 i.2 ⟨root i, rfl⟩
  let lo (p : pairs) := p.1.1.val * (3 * R) + R
  let hi (p : pairs) := p.1.1.val * (3 * R) + 2 * R
  have hchoose (p : pairs) : ∃ (F : Finset (Face N (m + 1))) (hsub : F ⊆ D),
      (cylinderFaceGraph F).Connected ∧
      (∀ z : F, (cylinderFaceGraph D).connectedComponentMk ⟨z.1, hsub z.2⟩ = c p.1.2 ∧
        lo p ≤ z.1.2.val ∧ z.1.2.val ≤ hi p) ∧
      ∀ η ∈ C, HasCylinderAlternatingCrossingsAt η K n S →
        Crossing univ {x : F | x.1.2.val = lo p} {y | y.1.2.val = hi p}
          (cylinderFaceGraph F).Adj (fun z => K - 1 ≤ η z.1.1 z.1.2) := by
    let i := p.1.2
    let e := cylinderComponentExteriorLift base (c i)
    have heproj (w : (c i).supp) : cylinderColumn (N + 1) (e w).1 = w.1.1.1 ∧
        (e w).2 = (w.1.1.2.val : ℤ) := hbase _
    let intoExterior (w : (c i).supp) : V := ⟨w.1.1, Finset.mem_compl.mpr (fun h =>
      Finset.mem_compl.mp w.1.2 (cylinderLowerCluster_subset_closed ξ 1 Z h))⟩
    have heAdj (u v : (c i).supp) :
        CylinderFaceAdjacent u.1.1 v.1.1 ↔ ColoringAdjacent (e u) (e v) :=
      hadj (intoExterior u) (intoExterior v)
    obtain ⟨len, w, _, htop, _, _⟩ := hcross ξ hξC hA i
    have hne : (range e).Nonempty := ⟨e (root i), mem_range_self _⟩
    obtain ⟨zl, _, hzl⟩ := Set.exists_min_image (range e) Prod.fst (Set.finite_range e) hne
    obtain ⟨zr, _, hzr⟩ := Set.exists_max_image (range e) Prod.fst (Set.finite_range e) hne
    have hwide (v : (c i).supp) : (e v).1 ∈ Ioc (zl.1 - 1) zr.1 :=
      ⟨lt_of_lt_of_le (by omega) (hzl _ (mem_range_self v)), hzr _ (mem_range_self v)⟩
    have hlo : 0 < lo p := by dsimp only [lo]; omega
    have hlohi : lo p ≤ hi p := by dsimp only [lo, hi]; omega
    have hupper : hi p < m + 1 := by
      have hj : p.1.1.val + 1 ≤ t := p.1.1.isLt
      have ht' : (p.1.1.val + 1) * (3 * R) ≤ m + 1 := calc
        _ = (3 * (p.1.1.val + 1)) * R := by ring
        _ ≤ (3 * t) * R := Nat.mul_le_mul_right R (Nat.mul_le_mul_left 3 hj)
        _ ≤ _ := hm
      have higap : hi p < (p.1.1.val + 1) * (3 * R) := by
        dsimp only [hi]
        rw [Nat.add_mul, Nat.one_mul]
        omega
      exact higap.trans_le ht'
    obtain ⟨F, hsub, hconn, hgeom, hforce⟩ :=
      exists_fixed_cylinder_slice_for_rooted_crossings hhalf hN
        (fun _ hr => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr; rfl) hξ
        (c i) e heproj heAdj (zl.1 - 1) zr.1 hwide (lo p) (hi p) hlo hlohi hupper
        (root i) (w (Fin.last len)) (S i.1) rfl htop
    exact ⟨F, hsub, hconn, hgeom, fun η hη hηA => hforce η hη hK (hcross η hη hηA i)⟩
  choose F hsub hconn hgeom hforce using hchoose
  have hinj : Function.Injective c := cylinderAlternatingHighComponent_injective hhalf (by omega) hξ hA
  let embed : Fin t × I ↪ Fin t × (cylinderFaceGraph D).ConnectedComponent :=
    ⟨fun p => (p.1, c p.2), fun {p q} h => by
      have hfst := congrArg (fun z : Fin t × (cylinderFaceGraph D).ConnectedComponent => z.1) h
      have hsnd := congrArg (fun z : Fin t × (cylinderFaceGraph D).ConnectedComponent => z.2) h
      exact Prod.ext (show p.1 = q.1 from hfst) (hinj (show c p.2 = c q.2 from hsnd))⟩
  let j (p : pairs.map embed) : pairs := (Finset.equivMap (s := pairs) (f := embed)).symm p
  have hj (p : pairs.map embed) : embed (j p).1 = p.1 :=
    congrArg Subtype.val ((Finset.equivMap (s := pairs) (f := embed)).apply_symm_apply p)
  let M : CylinderMiddleDomains D R t :=
    { good := pairs.map embed
      domain := fun p => F (j p)
      subset := fun p => hsub (j p)
      connected := fun p => hconn (j p)
      component := fun p z => (hgeom (j p) z).1.trans (congrArg Prod.snd (hj p))
      rows := fun p z => (congrArg Prod.fst (hj p)) ▸ (hgeom (j p) z).2 }
  refine ⟨M, Finset.map_eq_image embed pairs, ?_⟩
  intro η hη hηA p
  obtain ⟨w, hw, hstart, hend, hvals, hchain⟩ := hforce (j p) η hη hηA
  have he : (j p).1.1 = p.1.1 := congrArg Prod.fst (hj p)
  have hlo : lo (j p) = p.1.1.val * (3 * R) + R := by dsimp only [lo]; rw [he]
  have hhi : hi (j p) = p.1.1.val * (3 * R) + 2 * R := by dsimp only [hi]; rw [he]
  refine ⟨w, hw, ?_, ?_, hvals, hchain⟩
  · change ((w.head hw).1.2.val : ℤ) = (M.offset p : ℤ) + (R : ℤ)
    change (w.head hw).1.2.val = lo (j p) at hstart
    rw [hlo] at hstart
    dsimp only [offset]
    exact_mod_cast hstart
  · change ((w.getLast hw).1.2.val : ℤ) = (M.offset p : ℤ) + 2 * (R : ℤ)
    change (w.getLast hw).1.2.val = hi (j p) at hend
    rw [hhi] at hend
    dsimp only [offset]
    exact_mod_cast hend


/-- The narrow-row count and the fixed middle domains can be used on
the same pairs of components and triples. On those pairs the
alternating event forces the ordinary ridge. -/
theorem exists_half_fixed_middle_domains_of_alternatingRevelation
    {n R t : ℕ} (hhalf : 2 * k = N + 1) (hN : 2 < N + 1) (hn : 0 < n)
    (hR : 0 < R) (hm : 3 * t * R ≤ m + 1)
    {S : Fin (2 * n) → Fin (N + 1)} {K : ℤ} (hK : 3 < K)
    {ξ : Fin (N + 1) → Fin (m + 2) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N (m + 1) k 0)
    (hA : HasCylinderAlternatingCrossingsAt ξ K n S) :
    let Z := cylinderAlternatingZeroStarts (m := m) S
    let V := ((cylinderLowerCluster ξ 1 Z)ᶜ : Finset (Face N (m + 1)))
    let D := (cylinderClosedLowerCluster ξ 1 Z)ᶜ
    ∃ (base : V ↪ Lattice),
      (∀ u : V, cylinderColumn (N + 1) (base u).1 = u.1.1 ∧ (base u).2 = (u.1.2.val : ℤ)) ∧
      (∀ u v : V, CylinderFaceAdjacent u.1 v.1 ↔ ColoringAdjacent (base u) (base v)) ∧
      ∃ M : CylinderMiddleDomains D R t, n * t ≤ 2 * M.good.card ∧
        (∀ p ∈ M.good, ∀ (j : Fin 4) (row : Fin (m + 2)),
          row.val = (3 * p.1.val + j.val) * R →
          n * (cylinderComponentRow p.2 row).card ≤ 12 * (N + 1)) ∧
        ∀ η ∈ conditionedCylinderHeights N (m + 1) k 0 D ξ,
          HasCylinderAlternatingCrossingsAt η K n S → M.ridge (K - 1) η := by
  intro Z V D
  have hK' : 2 < K := by omega
  let c := cylinderAlternatingHighComponent hhalf hK' hξ hA
  obtain ⟨pairs, hcard, hrows⟩ := exists_half_alternatingHighComponents_narrow_slice_triples
    hhalf hK' hξ hA hm
  obtain ⟨base, hbase, hAdj⟩ := exists_planarEmbedding_alternatingExterior hhalf hn hK' hξ hA
  have hadj (u v : V) : CylinderFaceAdjacent u.1 v.1 ↔ ColoringAdjacent (base u) (base v) :=
    (hAdj u v).trans (coloringAdjacent_iff _ _).symm
  obtain ⟨M, hM, hridge⟩ := exists_fixed_middle_domains_of_alternatingRevelation
    hhalf hN hR hm hK hξ hA base hbase hadj pairs
  have hcard' : M.good.card = pairs.card := by
    have hinj : Function.Injective c := cylinderAlternatingHighComponent_injective hhalf hK' hξ hA
    rw [hM]
    apply Finset.card_image_of_injective
    intro p q he
    have h1 := congrArg (fun z : Fin t × (cylinderFaceGraph D).ConnectedComponent => z.1) he
    have h2 := congrArg (fun z : Fin t × (cylinderFaceGraph D).ConnectedComponent => z.2) he
    exact Prod.ext (show p.1 = q.1 from h1) (hinj (show c p.2 = c q.2 from h2))
  refine ⟨base, hbase, hadj, M, hcard' ▸ hcard, ?_, hridge⟩
  intro p hp j row hrow
  rw [hM] at hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  have h := hrows q hq j
  have he : row = ⟨(3 * q.1.val + j.val) * R, by
      have ht : 3 * q.1.val + j.val ≤ 3 * t := by
        have := q.1.isLt
        have := j.isLt
        omega
      exact lt_of_le_of_lt ((Nat.mul_le_mul_right R ht).trans hm) (by omega)⟩ :=
    Fin.ext hrow
  rw [he]
  exact h

private theorem band_eq_of_row (hR : 0 < R) {j row : ℕ}
    (hlo : j * (3 * R) ≤ row) (hhi : row < (j + 1) * (3 * R)) :
    row / (3 * R) = j :=
  le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr hhi))
    ((Nat.le_div_iff_mul_le (by omega)).mpr hlo)

private theorem div_row (hR : 0 < R) (p : M.good) (x : M.domain p) :
    x.1.2.val / (3 * R) = p.1.1.val := by
  obtain ⟨hl, hr⟩ := M.rows p x
  refine band_eq_of_row hR (by omega) ?_
  rw [Nat.add_mul, one_mul]
  omega

private theorem exists_component_inclusions (hR : 0 < R) (hm : m = t * (3 * R))
    (starts : Set D) (hstarts : ∀ x : D, 3 * R ∣ x.1.2.val → x ∈ starts)
    (cap : ℤ) (η : Fin (N + 1) → Fin (m + 1) → ℤ) (hfree : M.unobserved starts cap η) :
    let E := cylinderSuperlevelInterior D starts cap η
    ∃ c : M.good ↪ (cylinderFaceGraph E).ConnectedComponent,
      ∃ i : ∀ p, cylinderFaceGraph (M.domain p) →g (c p).toSimpleGraph,
        ∀ (p : M.good) (x : M.domain p), (i p x).1.1 = x.1 := by
  intro E
  let G := cylinderFaceGraph E
  let seed (p : M.good) : M.domain p := Classical.choice (M.connected p).nonempty
  let v (p : M.good) : E := ⟨(seed p).1, hfree p (seed p).2⟩
  have hseed (p : M.good) : p.1.1.val * (3 * R) < (v p).1.2.val ∧
      (v p).1.2.val < (p.1.1.val + 1) * (3 * R) ∧
      (cylinderFaceGraph D).connectedComponentMk
        ⟨(v p).1, cylinderSuperlevelInterior_subset D starts cap η (v p).2⟩ = p.1.2 := by
    obtain ⟨hl, hr⟩ := M.rows p (seed p)
    have htop : (p.1.1.val + 1) * (3 * R) = p.1.1.val * (3 * R) + 3 * R := by rw [Nat.add_mul, one_mul]
    exact ⟨lt_of_lt_of_le (by omega : p.1.1.val * (3 * R) < p.1.1.val * (3 * R) + R) hl,
      lt_of_le_of_lt hr (by omega), M.component p (seed p)⟩
  have hinj := cylinderSuperlevelComponents_injective_of_slice_pairs
    D starts cap η hR hm hstarts M.good v hseed
  exact ⟨⟨fun p => G.connectedComponentMk (v p), hinj⟩,
    fun p => cylinderMiddleRegionInclusion (hfree p) (M.connected p) (seed p),
    fun _ _ => rfl⟩

end CylinderMiddleDomains

/-- The upper count in DCKMO Lemma 4.5 for the actual alternating cylinder
revelation, given the selected connected middle domains and their short
entrance intervals. We observe high paths from the outer rows, compare the
crossing probabilities in the resulting components, and sum over the
observations. -/
theorem conditionedCylinderHeights_middle_count_upper_of_alternatingRevelation
    {s R t : ℕ} (hhalf : 2 * k = N + 1) (hN : 2 < N + 1) (hs : 0 < s)
    (hR : 0 < R) (hRe : Even R) (hm : m + 1 = t * (3 * R))
    {S : Fin (2 * s) → Fin (N + 1)} {K : ℤ} (hK : 2 < K)
    {ξ : Fin (N + 1) → Fin (m + 2) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N (m + 1) k 0)
    (hA : HasCylinderAlternatingCrossingsAt ξ K s S)
    {cap level : ℤ} (hcap : Even cap) (hcap₂ : 2 ≤ cap) (hlevel : 0 < level)
    (I : Set ℤ) {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * R)))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * R))
      (flatStripReference_parity (3 * R)) (flatStripReference_bound (3 * R))
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    let Z := cylinderAlternatingZeroStarts (m := m) S
    let D := (cylinderClosedLowerCluster ξ 1 Z)ᶜ
    ∃ base : ((cylinderLowerCluster ξ 1 Z)ᶜ : Finset (Face N (m + 1))) ↪ Lattice,
      (∀ c : (cylinderFaceGraph D).ConnectedComponent,
        HasLiftedComponentBoundary (cylinderComponentExteriorLift base c)
          (conditionedCylinderHeights N (m + 1) k 0 D ξ) 4) ∧
      ∀ (starts : Set D) (_ : ∀ x : D, 3 * R ∣ x.1.2.val → x ∈ starts)
        (M : CylinderMiddleDomains D R t) (left : M.good → ℤ) (_ : ∀ p, Even (left p))
        (_ : ∀ (p : M.good) (x : M.domain p)
          (v : ((cylinderLowerCluster ξ 1 Z)ᶜ : Finset (Face N (m + 1)))),
          v.1 = x.1 → x.1.2.val = p.1.1.val * (3 * R) + R → (base v).1 - left p ∈ I),
        let C := conditionedCylinderHeights N (m + 1) k 0 D ξ
        let fence := M.unobserved starts cap
        let ridge := M.ridge (level + 2 + cap)
        ((C.filter (fun f => ridge f ∧ fence f)).card : ℝ) ≤
          (2 * (ν : Measure (StripHeights (flatStripReference (3 * R)))).real
            (middleStripVerticalEvent I level)) ^ M.good.card * (C.filter fence).card := by
  intro Z D
  obtain ⟨base, hcircuit, hbase⟩ :=
    exists_planar_capped_components_of_alternatingRevelation hhalf hs hR hm hK hξ hA hcap₂
  refine ⟨base, hcircuit hN, ?_⟩
  intro starts hstarts M left hleft hbottom C fence ridge
  apply conditionedCylinderHeights_count_upper_of_stable_exterior 0 D ξ ridge fence
    (cylinderSuperlevelInterior D starts cap)
  · intro η _
    exact cylinderSuperlevelInterior_subset D starts cap η
  · intro η hη f hf
    have hηC := (Finset.mem_filter.mp hη).1
    have hf' := (conditionedCylinderHeights_filter_superlevelObservation 0 D starts cap hηC).symm ▸ hf
    have he := cylinderSuperlevelInterior_eq_of_observation_eq (Finset.mem_filter.mp hf').2
    exact ⟨fun p => he.symm ▸ (Finset.mem_filter.mp hη).2 p, he⟩
  · intro η hη
    let E := cylinderSuperlevelInterior D starts cap η
    have hηC : η ∈ C := (Finset.mem_filter.mp hη).1
    have hηH : η ∈ cylinderHeightFinset N (m + 1) k 0 := (Finset.mem_filter.mp hηC).1
    obtain ⟨c, i, hi⟩ := M.exists_component_inclusions hR hm starts hstarts cap η (Finset.mem_filter.mp hη).2
    let P (p : M.good) (h : M.domain p → ℤ) := Crossing univ
      {x : M.domain p | (x.1.2.val : ℤ) = (M.offset p : ℤ) + (R : ℤ)}
      {x | (x.1.2.val : ℤ) = (M.offset p : ℤ) + 2 * (R : ℤ)}
      (cylinderFaceGraph (M.domain p)).Adj (fun x => level + 2 + cap ≤ h x)
    have hRidge : ridge = (fun f => ∀ p, P p (fun x => f x.1.1 x.1.2)) := rfl
    rw [hRidge, ← Fintype.card_coe]
    have hlocal : ∀ p : M.good,
        let A := cylinderComponentHeights N (m + 1) k 0 E η (c p)
        ((A.filter (fun g => P p (g ∘ i p))).card : ℝ) / A.card ≤
          2 * (ν : Measure (StripHeights (flatStripReference (3 * R)))).real
            (middleStripVerticalEvent I level) := by
      intro p
      obtain ⟨j, hj, e, he, hadj, hcoords, hstrip, htrace⟩ :=
        hbase starts hstarts η hηC (c p) (left p)
      let x : M.domain p := Classical.choice (M.connected p).nonempty
      let w : cylinderComponentClosure (c p) := ⟨x.1, Or.inl ⟨i p x, hi p x⟩⟩
      have hrow := (hcoords w).2
      have hstripx := hstrip (i p x)
      have heq : (cylinderComponentPlanarFace (c p) e (i p x)).1 = e w := by
        change e _ = e _
        congr 1
        exact Subtype.ext (hi p x)
      rw [heq] at hstripx
      change (e w).2 + ((j * (3 * R) : ℕ) : ℤ) = (x.1.2.val : ℤ) at hrow
      have hlo : j * (3 * R) ≤ x.1.2.val := by exact_mod_cast (show
        ((j * (3 * R) : ℕ) : ℤ) ≤ (x.1.2.val : ℤ) by omega)
      have hhi : x.1.2.val < (j + 1) * (3 * R) := by
        rw [Nat.add_mul, one_mul]
        exact_mod_cast (show (x.1.2.val : ℤ) < ((j * (3 * R) : ℕ) : ℤ) + 3 * (R : ℤ) by omega)
      have hj' : p.1.1.val = j := (M.div_row hR p x).symm.trans
        (CylinderMiddleDomains.band_eq_of_row hR hlo hhi)
      have hshift : M.offset p = j * (3 * R) := by simp only [CylinderMiddleDomains.offset, hj']
      have ho : Even (M.offset p : ℤ) := by
        rw [hshift]
        exact_mod_cast (show Even (j * (3 * R)) by simpa only [Nat.mul_assoc] using hRe.mul_left (j * 3))
      have ho' : (M.offset p : ℤ) + 3 * (R : ℤ) ≤ (m + 1 : ℕ) := by
        rw [hshift]
        exact_mod_cast (show j * (3 * R) + 3 * R ≤ m + 1 by
          rw [hm, show j * (3 * R) + 3 * R = (j + 1) * (3 * R) by rw [Nat.add_mul, one_mul]]
          exact Nat.mul_le_mul_right _ (by omega))
      have hrow' (y : cylinderComponentClosure (c p)) :
          (e y).2 + (M.offset p : ℤ) = (y.1.2.val : ℤ) := by
        rw [hshift]
        exact (hcoords y).2
      have hM (y : M.domain p) : (M.offset p : ℤ) + (R : ℤ) ≤ (y.1.2.val : ℤ) ∧
          (y.1.2.val : ℤ) ≤ (M.offset p : ℤ) + 2 * (R : ℤ) := by
        obtain ⟨hl, hu⟩ := M.rows p y
        exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
      have hentry (y : M.domain p) (hy : (y.1.2.val : ℤ) = (M.offset p : ℤ) + (R : ℤ)) :
          (cylinderComponentPlanarFace (c p) e (i p y)).1.1 ∈ I := by
        let v : cylinderComponentClosure (c p) := ⟨(i p y).1.1, Or.inl ⟨i p y, rfl⟩⟩
        obtain ⟨u, hu, hv⟩ := he v
        change (e v).1 ∈ I
        rw [hv]
        exact hbottom p y u (hu.trans (hi p y)) (by exact_mod_cast hy)
      exact cylinderComponentHeights_middleRegion_crossing_le hR hhalf hN (c p) hηH
          e hadj (hleft p) (fun v => (hcoords v).1) ho (by positivity) ho' hrow'
          hstrip hcap (by omega) hlevel htrace I hφ hν (i p) (hi p) hM hentry
    dsimp only
    exact conditionedCylinderHeights_middleRegions_probability_le_pow
      hhalf E hηH c M.domain i hi P hlocal


namespace CylinderMiddleDomains

variable {D : Finset (Face N m)} {R t : ℕ} (M : CylinderMiddleDomains D R t)

private def tripleFaces (p : M.good) : Finset (Fin (N + 1) × Fin (m + 1)) :=
  D.filter fun v => p.1.1.val * (3 * R) ≤ v.2.val ∧ v.2.val ≤ (p.1.1.val + 1) * (3 * R)

private def intoTriple (p : M.good) : cylinderFaceGraph (M.domain p) →g cylinderFaceGraph (M.tripleFaces p) :=
  ⟨fun x => ⟨x.1, by
    obtain ⟨hl, hr⟩ := M.rows p x
    have hh : (p.1.1.val + 1) * (3 * R) = p.1.1.val * (3 * R) + 3 * R := by rw [Nat.add_mul, one_mul]
    exact Finset.mem_filter.mpr ⟨M.subset p x.2, by omega, by omega⟩⟩,
    fun {_ _} h => ⟨fun he => h.1 (Subtype.ext (congrArg (fun z : M.tripleFaces p => z.1) he)), h.2⟩⟩

private def tripleComponent (p : M.good) : (cylinderFaceGraph (M.tripleFaces p)).ConnectedComponent :=
  (cylinderFaceGraph (M.tripleFaces p)).connectedComponentMk
    (M.intoTriple p (Classical.choice (M.connected p).nonempty))

/-- No high crossing in the lower or upper slice of the triple component
that contains the selected middle domain. -/
def outerFenced (p : M.good) (upper : Bool) (cap : ℤ) (f : Fin (N + 1) → Fin (m + 1) → ℤ) : Prop :=
  let L := p.1.1.val * (3 * R)
  ¬ cylinderSliceCrossing (M.tripleComponent p) (if upper then L + 2 * R else L)
    (if upper then (p.1.1.val + 1) * (3 * R) else L + R) cap f

theorem outerFenced_antitone (p : M.good) (upper : Bool) (cap : ℤ) :
    Antitone (M.outerFenced p upper cap) := by
  intro f g hfg hg hf
  exact hg (cylinderSliceCrossing_mono _ _ _ _ hfg hf)

theorem unobserved_of_outerFenced (hR : 0 < R) (cap : ℤ)
    {f : Fin (N + 1) → Fin (m + 1) → ℤ} (hf : IsCylinderHeight f)
    (hF : ∀ (p : M.good) (b : Bool), M.outerFenced p b cap f) :
    M.unobserved {x | 3 * R ∣ x.1.2.val} cap f := by
  intro p v hv
  let x : M.domain p := ⟨v, hv⟩
  have heq : (cylinderFaceGraph (M.tripleFaces p)).connectedComponentMk (M.intoTriple p x) =
      M.tripleComponent p :=
    ConnectedComponent.sound ((M.connected p x _).map (M.intoTriple p))
  obtain ⟨hl, hu⟩ := M.rows p x
  refine middleRow_mem_superlevelInterior_of_no_outerCrossings hR hf
    (x := (⟨v, M.subset p hv⟩ : D)) hl hu (M.intoTriple p x).2 ?_ ?_
  · change ¬ cylinderSliceCrossing
      ((cylinderFaceGraph (M.tripleFaces p)).connectedComponentMk (M.intoTriple p x)) _ _ cap f
    rw [heq]
    exact hF p false
  · change ¬ cylinderSliceCrossing
      ((cylinderFaceGraph (M.tripleFaces p)).connectedComponentMk (M.intoTriple p x)) _ _ cap f
    rw [heq]
    exact hF p true

/-- The two outer-slice bounds of Lemma 4.4 apply to the same middle-domain
event used for Lemma 4.5. With a lower bound on each outer-slice event
after the middle observations, association gives the joint count. -/
theorem conditionedCylinderHeights_unobserved_count_lower
    {ι : Type*} (hhalf : 2 * k = N + 1) (hR : 0 < R)
    (ξ : Fin (N + 1) → Fin (m + 1) → ℤ)
    (slices : ι → Finset (Fin (N + 1) × Fin (m + 1))) (starts : ∀ j, Set (slices j))
    (K cap : ℤ) (ridge : (Fin (N + 1) → Fin (m + 1) → ℤ) → Prop) {q : ℝ} (hq : 0 ≤ q) :
    let C := conditionedCylinderHeights N m k 0 D ξ
    let observe (f : Fin (N + 1) → Fin (m + 1) → ℤ) (j : ι) :=
      sublevelObservationValues (cylinderFaceGraph (slices j)) (starts j) (fun x => f x.1.1 x.1.2) (K - 1)
    (∀ η ∈ C.filter ridge, ∀ f ∈ C, observe f = observe η → ridge f) →
    (∀ η ∈ C.filter ridge, ∀ (p : M.good) (b : Bool),
      let E := C.filter (fun f => observe f = observe η)
      q * (E.card : ℝ) ≤ ((E.filter (M.outerFenced p b cap)).card : ℝ)) →
    q ^ (2 * M.good.card) * ((C.filter ridge).card : ℝ) ≤
      ((C.filter (fun f => ridge f ∧ M.unobserved {x | 3 * R ∣ x.1.2.val} cap f)).card : ℝ) := by
  intro C observe hridge hlocal
  let J : Finset (M.good × Bool) := Finset.univ
  let fence (p : M.good × Bool) := M.outerFenced p.1 p.2 cap
  have hanti (p : M.good × Bool) : Antitone (fence p) := M.outerFenced_antitone p.1 p.2 cap
  have h := conditionedCylinderHeights_antitone_count_lower_after_observations hhalf 0 (K - 1)
    D slices starts ξ J ridge fence hanti hq hridge (fun η hη p _ => hlocal η hη p.1 p.2)
  have hJ : J.card = 2 * M.good.card := by simp [J, Fintype.card_prod, Nat.mul_comm]
  rw [hJ] at h
  refine h.trans ?_
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro f hf
  simp only [Finset.mem_filter] at hf
  obtain ⟨hfC, hfR, hfF⟩ := hf
  have hfvalid := ((mem_cylinderHeightFinset_iff hhalf 0).mp (Finset.mem_filter.mp hfC).1).2
  exact Finset.mem_filter.mpr ⟨hfC, hfR,
    M.unobserved_of_outerFenced hR cap hfvalid (fun p b => hfF (p, b) (Finset.mem_univ _))⟩

end CylinderMiddleDomains

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
