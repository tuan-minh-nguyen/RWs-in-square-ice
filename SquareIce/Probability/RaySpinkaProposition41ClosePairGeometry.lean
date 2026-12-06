import SquareIce.Probability.RaySpinkaProposition41SelectedRadii
import SquareIce.Probability.RaySpinkaTentaclesConditionalDecay
import SquareIce.Probability.RaySpinkaSimpleDiagonalGeometry
import SquareIce.Probability.DCKMOBoundaryPushing

set_option warningAsError true

/-!
# Realized close-pair crossings for Proposition 4.1

The close-pair inequality is used with the natural base radius
`⌊2 ^ (-r) * ℓ⌋₊`.  The `+10` inner padding absorbs the floor error and the
floor keeps every padded outer radius below the parent's rightmost radius.
No crossing event or tentacles probability is assumed.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Proposition41ClosePairGeometry

open SquareIce SquareIce.RaySpinka
open Environment InfiniteVolume
open SquareIce.RaySpinka.Proposition41ContemporaryRadii
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open SquareIce.RaySpinka.Proposition41AnnulusGeometry
open SquareIce.RaySpinka.StoppedProposition41
open SquareIce.RaySpinka.Proposition41SelectedRadii
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.TentaclesConditionalDecay
open SquareIce.RaySpinkaPlanarFKG SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.DCKMOBoundaryPushing
open LoopGeometry

noncomputable section

local instance closePairGeometryPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- A prefix ending at the first available boundary point.  The boundary
step rule says that a non-boundary point cannot immediately leave the region. -/
private theorem exists_prefix_to_boundary {V : Type*} {r : V → V → Prop}
    {I B : V → Prop}
    (hstep : ∀ {x y}, r x y → I x → ¬B x → I y) :
    ∀ (L : List V) (hne : L ≠ []), L.IsChain r →
      I (L.head hne) → ¬ I (L.getLast hne) →
      ∃ p : List V, ∃ hp : p ≠ [],
        (∀ z ∈ p, z ∈ L) ∧ p.IsChain r ∧
        p.head hp = L.head hne ∧ B (p.getLast hp)
  | [], hne, _, _, _ => (hne rfl).elim
  | [x], _hne, _hchain, hstart, hend => by
      simp only [List.head_cons, List.getLast_singleton'] at hstart hend
      exact (hend hstart).elim
  | x :: y :: ys, hne, hchain, hstart, hend => by
      by_cases hxB : B x
      · refine ⟨[x], by simp, ?_, List.IsChain.singleton x, ?_, ?_⟩
        · intro z hz
          simp only [List.mem_singleton] at hz
          subst z
          simp
        · simp
        · simpa using hxB
      · have hstart' : I x := by simpa using hstart
        have hyI : I y := hstep hchain.rel hstart' hxB
        obtain ⟨p, hp, hpmem, hpchain, hphead, hpB⟩ :=
          exists_prefix_to_boundary (r := r) (I := I) (B := B) hstep (y :: ys) (by simp) hchain.tail
            (by simpa using hyI) (by simpa using hend)
        refine ⟨x :: p, by simp, ?_, ?_, ?_, ?_⟩
        · intro z hz
          have hz' : z = x ∨ z ∈ p := by simpa only [List.mem_cons] using hz
          rcases hz' with rfl | hz'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (hpmem z hz')
        · apply hpchain.cons_of_ne_nil hp
          have hxy : r x y := hchain.rel
          rwa [hphead]
        · simp
        · rw [List.getLast_cons hp]
          exact hpB

/-- A suffix starting at a boundary point, preserving the original final
point. -/
private theorem exists_suffix_from_boundary {V : Type*} {r : V → V → Prop}
    {I B : V → Prop}
    (hstep : ∀ {x y}, r x y → I x → ¬B x → I y) :
    ∀ (L : List V) (hne : L ≠ []), L.IsChain r →
      I (L.head hne) → ¬ I (L.getLast hne) →
      ∃ p : List V, ∃ hp : p ≠ [],
        (∀ z ∈ p, z ∈ L) ∧ p.IsChain r ∧
        I (p.head hp) ∧ B (p.head hp) ∧ p.getLast hp = L.getLast hne
  | [], hne, _, _, _ => (hne rfl).elim
  | [x], _hne, _hchain, hstart, hend => by
      simp only [List.head_cons, List.getLast_singleton'] at hstart hend
      exact (hend hstart).elim
  | x :: y :: ys, hne, hchain, hstart, hend => by
      by_cases hxB : B x
      · exact ⟨x :: y :: ys, hne, by simp, hchain, by simpa using hstart,
          by simpa using hxB, rfl⟩
      · have hstart' : I x := by simpa using hstart
        have hyI : I y := hstep hchain.rel hstart' hxB
        obtain ⟨p, hp, hpmem, hpchain, hpI, hpB, hplast⟩ :=
          exists_suffix_from_boundary (r := r) (I := I) (B := B) hstep (y :: ys) (by simp) hchain.tail
            (by simpa using hyI) (by simpa using hend)
        refine ⟨p, hp, ?_, hpchain, hpI, hpB, ?_⟩
        · intro z hz
          exact List.mem_cons_of_mem x (hpmem z hz)
        · simpa using hplast

/-- Trim an actual chain to endpoints at the inner and outer boundaries. -/
private theorem exists_boundary_subchain {V : Type*} {r : V → V → Prop}
    {I J A B : V → Prop} (hIJ : ∀ z, I z → J z)
    (hstepI : ∀ {x y}, r x y → I x → ¬A x → I y)
    (hstepJ : ∀ {x y}, r x y → J x → ¬B x → J y)
    {L : List V} (hne : L ≠ []) (hchain : L.IsChain r)
    (hstart : I (L.head hne)) (hend : ¬ J (L.getLast hne)) :
    ∃ p : List V, ∃ hp : p ≠ [],
      (∀ z ∈ p, z ∈ L) ∧ p.IsChain r ∧
      A (p.head hp) ∧ B (p.getLast hp) := by
  have hendI : ¬ I (L.getLast hne) := by
    intro hI
    exact hend (hIJ _ hI)
  obtain ⟨s, hs, hsmem, hschain, hsI, hsA, hslast⟩ :=
    exists_suffix_from_boundary (r := r) (I := I) (B := A) hstepI
      L hne hchain hstart hendI
  have hendJ : ¬ J (s.getLast hs) := by
    rw [hslast]
    exact hend
  obtain ⟨p, hp, hpmem, hpchain, hphead, hpB⟩ :=
    exists_prefix_to_boundary (r := r) (I := J) (B := B) hstepJ
      s hs hschain (hIJ _ hsI) hendJ
  refine ⟨p, hp, ?_, hpchain, ?_, hpB⟩
  · intro z hz
    exact hsmem z (hpmem z hz)
  · rw [hphead]
    exact hsA


/-- A diagonal edge leaving a `vertexBox` starts on its literal internal
boundary. -/
private lemma tentacle_mem_internalBoundary_of_diagonal_of_not_mem
    {v x y : Lattice} {n : ℕ} (hx : x ∈ vertexBox v n)
    (hy : y ∉ vertexBox v n) (hxy : DiagonalAdjacent x y) :
    x ∈ TentacleInternalBoundary v n := by
  refine ⟨⟨x, hx⟩, ?_, rfl⟩
  rw [mem_internalBoundary]
  simp only [vertexBox, east, north, west, south,
    Finset.mem_product, Finset.mem_Icc] at hx hy ⊢
  rcases hxy with h | h | h | h
  · have hfst : (x + (1, 1)).1 = x.1 + 1 := rfl
    have hsnd : (x + (1, 1)).2 = x.2 + 1 := rfl
    rw [h, hfst, hsnd] at hy
    omega
  · have hfst : (x - (1, 1)).1 = x.1 - 1 := rfl
    have hsnd : (x - (1, 1)).2 = x.2 - 1 := rfl
    rw [h, hfst, hsnd] at hy
    omega
  · have hfst : (x + (1, -1)).1 = x.1 + 1 := rfl
    have hsnd : (x + (1, -1)).2 = x.2 + (-1 : ℤ) := rfl
    rw [h, hfst, hsnd] at hy
    omega
  · have hfst : (x - (1, -1)).1 = x.1 - 1 := rfl
    have hsnd : (x - (1, -1)).2 = x.2 - (-1 : ℤ) := rfl
    rw [h, hfst, hsnd] at hy
    omega


/-- The natural dyadic base attached to the real close-pair scale. -/
def closePairBaseRadius (r ℓ : ℕ) : ℕ :=
  ⌊closenessSlack r * (ℓ : ℝ)⌋₊

lemma closePairBaseRadius_pos_scale_nonneg (r ℓ : ℕ) :
    0 ≤ closenessSlack r * (ℓ : ℝ) := by
  exact mul_nonneg (closenessSlack_pos r).le (Nat.cast_nonneg _)

lemma one_hundred_le_closePairBaseRadius {r ℓ : ℕ}
    (hscale : (100 : ℝ) ≤ closenessSlack r * (ℓ : ℝ)) :
    100 ≤ closePairBaseRadius r ℓ := by
  exact Nat.le_floor hscale

lemma two_pow_mul_closePairBaseRadius_le_real (r ℓ : ℕ) :
    (((2 ^ r * closePairBaseRadius r ℓ : ℕ) : ℝ)) ≤ (ℓ : ℝ) := by
  have hs : (2 : ℝ) ^ r * closenessSlack r = 1 := by
    unfold closenessSlack
    exact mul_inv_cancel₀ (by positivity)
  calc
    (((2 ^ r * closePairBaseRadius r ℓ : ℕ) : ℝ)) =
        (2 : ℝ) ^ r * (closePairBaseRadius r ℓ : ℝ) := by
          norm_num only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ r * (closenessSlack r * (ℓ : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Nat.floor_le (closePairBaseRadius_pos_scale_nonneg r ℓ)
    _ = ((2 : ℝ) ^ r * closenessSlack r) * (ℓ : ℝ) := by ring
    _ = (ℓ : ℝ) := by rw [hs, one_mul]

lemma two_pow_mul_closePairBaseRadius_le (r ℓ : ℕ) :
    2 ^ r * closePairBaseRadius r ℓ ≤ ℓ := by
  exact_mod_cast two_pow_mul_closePairBaseRadius_le_real r ℓ

/-- In a close pair, the integer drop is at most the floor of the real slack. -/
lemma nat_sub_le_closePairBaseRadius {r parent child : ℕ} (hchild : child ≤ parent)
    (hclose : (1 - closenessSlack r) * (parent : ℝ) ≤ (child : ℝ)) :
    parent - child ≤ closePairBaseRadius r parent := by
  have hdrop : (((parent - child : ℕ) : ℝ)) ≤ closenessSlack r * (parent : ℝ) := by
    rw [Nat.cast_sub hchild]
    nlinarith
  have hlt : (((parent - child : ℕ) : ℝ)) <
      (((closePairBaseRadius r parent + 1 : ℕ) : ℝ)) := by
    calc
      (((parent - child : ℕ) : ℝ)) ≤ closenessSlack r * (parent : ℝ) := hdrop
      _ < (((closePairBaseRadius r parent + 1 : ℕ) : ℝ)) := by
        simpa only [closePairBaseRadius, Nat.cast_add, Nat.cast_one] using
          Nat.lt_floor_add_one (closenessSlack r * (parent : ℝ))
  have hn : parent - child < closePairBaseRadius r parent + 1 := by
    exact_mod_cast hlt
  omega

/-- Convert a genuine source-simple essential child into a height-two
crossing as soon as two of its circuit vertices have the required endpoint
positions. -/
private theorem heightTwo_tentacleCrossing_of_sourceSimple_child
    {h : Lattice → ℤ} (parent child : EssentialLoopDatum h 0)
    (hstep : EssentialLoopStep parent child)
    (hsimple : SimpleDiagonalLoop (essentialGeometry child))
    {v : Lattice} {inner outer : ℕ} (hIO : inner ≤ outer)
    {e w : Lattice} (he : e ∈ child.certificate.circuit)
    (hw : w ∈ child.certificate.circuit)
    (heI : e ∈ vertexBox v inner) (hwO : w ∉ vertexBox v outer)
    (g : PlanarHeight (parent.certificate.enclosed : Set Lattice))
    (hg : ∀ z (hz : z ∈ parent.certificate.enclosed), g.1 ⟨z, hz⟩ = h z) :
    heightTranslate (2 - child.height) (by
      rcases (Int.dvd_iff_emod_eq_zero).2 child.height_even with ⟨t, ht⟩
      exact ⟨1 - t, by omega⟩) g ∈
      tentacleEnclosingCrossingEvent (parent.certificate.enclosed : Set Lattice)
        v inner outer := by
  let D : Set Lattice := parent.certificate.enclosed
  let C : Set Lattice := {z | z ∈ child.certificate.circuit}
  let R : Lattice → Lattice → Prop := fun a b =>
    DiagonalAdjacent a b ∧ a ∈ C ∧ b ∈ C
  have hrel : PathWithin DiagonalAdjacent C e w := by
    apply pathWithin_of_mem_of_isChain child.certificate.circuit_ne hsimple.chain
        (fun _ _ hab => diagonalAdjacent_symm hab) he hw
  obtain ⟨L, hL, hchain, hhead, hlast⟩ :=
    List.exists_isChain_ne_nil_of_relationReflTransGen hrel
  change L.IsChain R at hchain
  have hmem : ∀ z ∈ L, z ∈ C := by
    intro z hz
    have hbase : L.head hL ∈ C := by
      rw [hhead]
      exact he
    exact hchain.induction (fun z => z ∈ C) _
      (fun _ _ hxy _ => hxy.2.2) (fun _ => hbase) z hz
  have hIJ : ∀ z, z ∈ vertexBox v inner → z ∈ vertexBox v outer := by
    intro z hz
    exact (vertexBox_subset_vertexBox v hIO) hz
  have hstepI : ∀ {x y}, R x y → x ∈ vertexBox v inner →
      x ∉ TentacleInternalBoundary v inner → y ∈ vertexBox v inner := by
    intro x y hxy hxI hxA
    by_contra hyI
    exact hxA (tentacle_mem_internalBoundary_of_diagonal_of_not_mem hxI hyI hxy.1)
  have hstepJ : ∀ {x y}, R x y → x ∈ vertexBox v outer →
      x ∉ TentacleInternalBoundary v outer → y ∈ vertexBox v outer := by
    intro x y hxy hxJ hxB
    by_contra hyJ
    exact hxB (tentacle_mem_internalBoundary_of_diagonal_of_not_mem hxJ hyJ hxy.1)
  have hstart : L.head hL ∈ vertexBox v inner := by
    rw [hhead]
    exact heI
  have hend : L.getLast hL ∉ vertexBox v outer := by
    rw [hlast]
    exact hwO
  obtain ⟨p, hp, hpmem, hpchain, hpA, hpB⟩ :=
    exists_boundary_subchain (r := R)
      (I := fun z => z ∈ vertexBox v inner)
      (J := fun z => z ∈ vertexBox v outer)
      (A := fun z => z ∈ TentacleInternalBoundary v inner)
      (B := fun z => z ∈ TentacleInternalBoundary v outer)
      hIJ hstepI hstepJ hL hchain hstart hend
  have hparent : ∀ z ∈ L, z ∈ D := by
    intro z hz
    exact hstep.2 (child.certificate.circuit_subset z (hmem z hz))
  have hparentP : ∀ z ∈ p, z ∈ D := by
    intro z hz
    exact hparent z (hpmem z hz)
  let f : Lattice → D := fun z =>
    if hz : z ∈ D then ⟨z, hz⟩ else ⟨0, parent.certificate.target_mem⟩
  let q : List D := p.map f
  have hq : q ≠ [] := by simp [q, hp]
  have hfst (z : Lattice) (hz : z ∈ D) : (f z).1 = z := by
    simp [f, hz]
  have hfull {z : Lattice} (hz : z ∈ D) :
      f z = (⟨z, hz⟩ : D) := by
    apply Subtype.ext
    exact hfst z hz
  refine ⟨q, hq, ?_, ?_, ?_, ?_⟩
  · change (q.head hq).1 ∈ TentacleInternalBoundary v inner
    have hxD := hparentP (p.head hp) (List.head_mem hp)
    simpa only [q, List.head_map, hfst _ hxD] using hpA
  · change (q.getLast hq).1 ∈ TentacleInternalBoundary v outer
    have hxD := hparentP (p.getLast hp) (List.getLast_mem hp)
    simpa only [q, List.getLast_map, hfst _ hxD] using hpB
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    refine ⟨Set.mem_univ _, ?_⟩
    have hxD := hparentP x hx
    change g.1 (f x) + (2 - child.height) = 2
    rw [hfull hxD, hg x hxD, child.exact_level x (hmem x (hpmem x hx))]
    ring
  · apply List.isChain_map_of_isChain f _ hpchain
    intro a b hab
    have haD : a ∈ D := hstep.2 (child.certificate.circuit_subset a hab.2.1)
    have hbD : b ∈ D := hstep.2 (child.certificate.circuit_subset b hab.2.2)
    change DiagonalAdjacent (f a).1 (f b).1
    rw [hfst a haD, hfst b hbD]
    exact hab.1


/-- **Realized close-pair inclusion into the literal padded tentacle event.**
On a source-simple child with complete diamond boundary and positive canonical
rightmost radius, every dyadic scale through `r` is crossed after translating
its exact level to two. -/
theorem sourceSimple_closePair_tentacleCrossing
    {h : Lattice → ℤ} {parent child : EssentialLoopDatum h 0}
    (hstep : EssentialLoopStep parent child)
    (hsimple : SimpleDiagonalLoop (essentialGeometry child))
    (hdom : child.certificate.enclosed = diamond (selectedEastRadius child))
    (hcircuit : ∀ z ∈ child.certificate.circuit,
      z ∈ repeatedCircuit (selectedEastRadius child))
    (hpositive : 0 < selectedEastRadius child)
    {r j : ℕ} (hjr : j + 1 ≤ r)
    (hclose : ¬ IsNotClosePair r (selectedEastRadius parent : ℝ)
      (selectedEastRadius child : ℝ))
    (hscale : (100 : ℝ) ≤
      closenessSlack r * (selectedEastRadius parent : ℝ))
    (g : PlanarHeight (parent.certificate.enclosed : Set Lattice))
    (hg : ∀ z (hz : z ∈ parent.certificate.enclosed), g.1 ⟨z, hz⟩ = h z) :
    heightTranslate (2 - child.height) (by
      rcases (Int.dvd_iff_emod_eq_zero).2 child.height_even with ⟨t, ht⟩
      exact ⟨1 - t, by omega⟩) g ∈
      tentacleCrossingEvent (parent.certificate.enclosed : Set Lattice)
        ((selectedEastRadius parent : ℤ), 0)
        (closePairBaseRadius r (selectedEastRadius parent)) (j + 1) := by
  let pR := selectedEastRadius parent
  let cR := selectedEastRadius child
  let k := closePairBaseRadius r pR
  have hanti : cR ≤ pR := by
    exact rightmostEastCrossing_anti_of_enclosed_subset hstep.2
      (selectedEastRadius_spec parent) (selectedEastRadius_spec child)
  have hclose' : (1 - closenessSlack r) * (pR : ℝ) ≤ (cR : ℝ) := by
    exact not_lt.mp hclose
  have hdrop : pR - cR ≤ k := by
    exact nat_sub_le_closePairBaseRadius hanti hclose'
  have hk : 100 ≤ k := by
    exact one_hundred_le_closePairBaseRadius hscale
  have hq : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hkq : k ≤ 2 ^ j * k := by
    nlinarith
  have hdouble : 2 ^ (j + 1) * k = 2 * (2 ^ j * k) := by
    rw [pow_succ]
    ring
  have hIO : 2 ^ j * k + 10 ≤ 2 ^ (j + 1) * k - 10 := by
    rw [hdouble]
    omega
  have hpow : 2 ^ (j + 1) ≤ 2 ^ r :=
    Nat.pow_le_pow_right (by decide) hjr
  have hOuter : 2 ^ (j + 1) * k - 10 ≤ pR := by
    calc
      2 ^ (j + 1) * k - 10 ≤ 2 ^ (j + 1) * k := Nat.sub_le _ _
      _ ≤ 2 ^ r * k := Nat.mul_le_mul_right _ hpow
      _ ≤ pR := two_pow_mul_closePairBaseRadius_le r pR
  have he : (((cR : ℤ), 0) : Lattice) ∈ child.certificate.circuit :=
    (selectedEastRadius_spec child).1
  have hwrep : (((-(cR : ℤ)), 0) : Lattice) ∈
      repeatedCircuit (selectedEastRadius child) := by
    rw [mem_repeatedCircuit_iff]
    simp [latticeRadius, cR]
  have hw : (((-(cR : ℤ)), 0) : Lattice) ∈ child.certificate.circuit :=
    mem_certified_circuit_of_mem_repeatedCircuit hdom hcircuit hwrep
  have heI : (((cR : ℤ), 0) : Lattice) ∈
      vertexBox ((pR : ℤ), 0) (2 ^ j * k + 10) := by
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
    omega
  have hwO : (((-(cR : ℤ)), 0) : Lattice) ∉
      vertexBox ((pR : ℤ), 0) (2 ^ (j + 1) * k - 10) := by
    intro hwmem
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc] at hwmem
    omega
  unfold tentacleCrossingEvent
  exact heightTwo_tentacleCrossing_of_sourceSimple_child parent child hstep
    hsimple hIO he hw heI hwO g hg


/-- The full literal `r`-scale tentacle intersection used by the conditional
product estimate, obtained without any probability premise. -/
theorem sourceSimple_closePair_mem_tentacleIntersection
    {h : Lattice → ℤ} {parent child : EssentialLoopDatum h 0}
    (hstep : EssentialLoopStep parent child)
    (hsimple : SimpleDiagonalLoop (essentialGeometry child))
    (hdom : child.certificate.enclosed = diamond (selectedEastRadius child))
    (hcircuit : ∀ z ∈ child.certificate.circuit,
      z ∈ repeatedCircuit (selectedEastRadius child))
    (hpositive : 0 < selectedEastRadius child) {r : ℕ}
    (hclose : ¬ IsNotClosePair r (selectedEastRadius parent : ℝ)
      (selectedEastRadius child : ℝ))
    (hscale : (100 : ℝ) ≤
      closenessSlack r * (selectedEastRadius parent : ℝ))
    (g : PlanarHeight (parent.certificate.enclosed : Set Lattice))
    (hg : ∀ z (hz : z ∈ parent.certificate.enclosed), g.1 ⟨z, hz⟩ = h z) :
    heightTranslate (2 - child.height) (by
      rcases (Int.dvd_iff_emod_eq_zero).2 child.height_even with ⟨t, ht⟩
      exact ⟨1 - t, by omega⟩) g ∈
      AbsoluteCrossingSelection.finiteInter (Finset.range r)
        (fun i => tentacleCrossingEvent (parent.certificate.enclosed : Set Lattice)
          ((selectedEastRadius parent : ℤ), 0)
          (closePairBaseRadius r (selectedEastRadius parent)) (i + 1)) := by
  intro i hi
  exact sourceSimple_closePair_tentacleCrossing hstep hsimple hdom hcircuit
    hpositive (Nat.succ_le_of_lt (Finset.mem_range.mp hi)) hclose hscale g hg

/-- Where the actual loopwise annulus-crossing geometry is available, the
native outside count is *equal* to the annulus-intersection count, not merely
bounded by it.  This is the exact static `N'` dictionary; no tail estimate is
part of the statement. -/
theorem outsideCount_eq_annulusIntersectionCount_of_loopwise
    {h : Lattice → ℤ} {v : Lattice} {inner outer : Finset Lattice}
    {L : List (EssentialLoopDatum h v)}
    (hcross : ∀ γ ∈ L, ¬γ.certificate.enclosed ⊆ inner →
      LoopIntersectsAnnulus inner outer γ) :
    outsideCount inner (essentialDomains L) =
      annulusIntersectionCount inner outer L := by
  apply Nat.le_antisymm
  · exact outsideCount_le_annulusIntersectionCount_of_loopwise inner outer L hcross
  · exact annulusIntersectionCount_le_outsideCount inner outer L

/-- Exact `N' = n` event conversion induced by the preceding count identity. -/
theorem outsideCount_eq_iff_annulusIntersectionCount_eq_of_loopwise
    {h : Lattice → ℤ} {v : Lattice} {inner outer : Finset Lattice}
    {L : List (EssentialLoopDatum h v)}
    (hcross : ∀ γ ∈ L, ¬γ.certificate.enclosed ⊆ inner →
      LoopIntersectsAnnulus inner outer γ) (n : ℕ) :
    outsideCount inner (essentialDomains L) = n ↔
      annulusIntersectionCount inner outer L = n := by
  rw [outsideCount_eq_annulusIntersectionCount_of_loopwise hcross]

end
end SquareIce.RaySpinka.Proposition41ClosePairGeometry
