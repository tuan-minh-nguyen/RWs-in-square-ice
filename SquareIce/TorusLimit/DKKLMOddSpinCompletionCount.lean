import SquareIce.TorusLimit.E8ModEightInverse
import SquareIce.TorusLimit.DKKLMModEightForward
import SquareIce.TorusLimit.DKKLMOddGraphs
import SquareIce.TorusLimit.DKKLMCompletionNormalization

/-!
# Fixed-fibre identification for the two component-sign graphs

This module connects the forward modulo-eight fields, the inverse residue
lift, and the two odd-face graphs. The ambient event remains the literal E8
and auxiliary-admissibility event from `DKKLMCompletionNormalization`.
-/

open scoped BigOperators
open SquareIce.Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.OddSpinCompletion

open InfiniteVolume SimpleGraph ModEightInverse

variable {L : ℕ}

/-- The even diagonal is compatible with changing a representative. -/
lemma vertexMod_evenDiagonal_fst [NeZero L] (hL : Even L) (z : Lattice) :
    vertexMod L (evenDiagonal (vertexRep L (vertexMod L z))).1 =
      vertexMod L (evenDiagonal z).1 := by
  have hp := evenFace_iff_of_vertexMod_eq hL (vertexMod_vertexRep L (vertexMod L z))
  by_cases hz : EvenFace z
  · have hr : EvenFace (vertexRep L (vertexMod L z)) := hp.mpr hz
    simp only [evenDiagonal, if_pos hz, if_pos hr, vertexMod_vertexRep]
  · have hr : ¬EvenFace (vertexRep L (vertexMod L z)) := fun h => hz (hp.mp h)
    simp only [evenDiagonal, if_neg hz, if_neg hr, vertexMod_add, vertexMod_vertexRep]

/-- The second endpoint of the even diagonal is likewise representative-free. -/
lemma vertexMod_evenDiagonal_snd [NeZero L] (hL : Even L) (z : Lattice) :
    vertexMod L (evenDiagonal (vertexRep L (vertexMod L z))).2 =
      vertexMod L (evenDiagonal z).2 := by
  have hp := evenFace_iff_of_vertexMod_eq hL (vertexMod_vertexRep L (vertexMod L z))
  by_cases hz : EvenFace z
  · have hr : EvenFace (vertexRep L (vertexMod L z)) := hp.mpr hz
    simp only [evenDiagonal, if_pos hz, if_pos hr, vertexMod_add, vertexMod_vertexRep]
  · have hr : ¬EvenFace (vertexRep L (vertexMod L z)) := fun h => hz (hp.mp h)
    simp only [evenDiagonal, if_neg hz, if_neg hr, vertexMod_add, vertexMod_vertexRep]

/-- A square with a plus endpoint of its even diagonal cannot be minus-open. -/
lemma not_mem_openMinus_of_even_true [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L)) (z : Lattice) {x : Lattice}
    (hz : x = (evenDiagonal z).1 ∨ x = (evenDiagonal z).2)
    (hs : torusSpin a (vertexMod L x) = true) : vertexMod L z ∉ openMinusEdges a B := by
  intro hm
  have hm' := (mem_openMinusEdges a B (vertexMod L z)).mp hm
  rcases hz with rfl | rfl
  · have hf := hm'.2.1
    rw [vertexMod_evenDiagonal_fst hL z, hs] at hf
    contradiction
  · have hf := hm'.2.2
    rw [vertexMod_evenDiagonal_snd hL z, hs] at hf
    contradiction

/-- A square with a minus endpoint of its even diagonal cannot be plus-open. -/
lemma not_mem_openPlus_of_even_false [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L)) (z : Lattice) {x : Lattice}
    (hz : x = (evenDiagonal z).1 ∨ x = (evenDiagonal z).2)
    (hs : torusSpin a (vertexMod L x) = false) : vertexMod L z ∉ openPlusEdges a B := by
  intro hm
  have hm' := (mem_openPlusEdges a B (vertexMod L z)).mp hm
  rcases hz with rfl | rfl
  · have hf := hm'.2.1
    rw [vertexMod_evenDiagonal_fst hL z, hs] at hf
    contradiction
  · have hf := hm'.2.2
    rw [vertexMod_evenDiagonal_snd hL z, hs] at hf
    contradiction

/-- A three-edge local path connects every odd neighbour of an even face to
its eastern neighbour whenever all three squares are present. -/
lemma oddStarReachable_of_notMem [NeZero L] (hL : Even L)
    (B : Finset (Vertex L))
    {x : Lattice} (hx : EvenFace x)
    (hB : ∀ z : Lattice, x = (evenDiagonal z).1 ∨ x = (evenDiagonal z).2 →
      vertexMod L z ∉ B)
    {y : Lattice} (hy : OddFace y) (hxy : Adjacent x y) :
    (oddOpenGraph B).Reachable (oddVertexOf hL y hy)
      (oddVertexOf hL (x + (1, 0)) (oddFace_of_even_adjacent (Or.inl rfl) hx)) := by
  let E : Lattice := x + (1, 0)
  let N : Lattice := x + (0, 1)
  let W : Lattice := x - (1, 0)
  let S : Lattice := x - (0, 1)
  have hE : OddFace E := oddFace_of_even_adjacent (Or.inl rfl) hx
  have hN : OddFace N := oddFace_of_even_adjacent (Or.inr (Or.inr (Or.inl rfl))) hx
  have hW : OddFace W := oddFace_of_even_adjacent (Or.inr (Or.inl (by dsimp [W]; abel))) hx
  have hS : OddFace S := oddFace_of_even_adjacent
    (Or.inr (Or.inr (Or.inr (by dsimp [S]; abel)))) hx
  have hxB : vertexMod L (E - (1, 0)) ∉ B := by
    have heq : E - (1, 0) = x := by dsimp [E]; abel
    rw [heq]
    exact hB x (Or.inl (by simp only [evenDiagonal, if_pos hx]))
  have hEN := (oddOpenGraph_adj_northwest hL E hE B hxB).reachable
  have hEN' : (oddOpenGraph B).Reachable (oddVertexOf hL E hE) (oddVertexOf hL N hN) := by
    have heq := oddVertexOf_congr hL (show E + (-1, 1) = N by dsimp [E, N]; abel)
      (oddFace_of_diagonal (show DiagonalAdjacent E (E + (-1, 1)) from
        Or.inr (Or.inr (Or.inr (by abel)))) hE) hN
    rw [heq] at hEN
    exact hEN
  have hwB : vertexMod L W ∉ B := by
    apply hB W
    left
    rw [evenDiagonal, if_neg (not_evenFace_of_oddFace hW)]
    dsimp [W]
    abel
  have hNW := (oddOpenGraph_adj_northeast hL W hW B hwB).symm.reachable
  have hNW' : (oddOpenGraph B).Reachable (oddVertexOf hL N hN) (oddVertexOf hL W hW) := by
    have heq := oddVertexOf_congr hL (show W + (1, 1) = N by dsimp [W, N]; abel)
      (oddFace_of_diagonal (show DiagonalAdjacent W (W + (1, 1)) from Or.inl rfl) hW) hN
    rw [heq] at hNW
    exact hNW
  have hsB : vertexMod L S ∉ B := by
    apply hB S
    right
    rw [evenDiagonal, if_neg (not_evenFace_of_oddFace hS)]
    dsimp [S]
    abel
  have hSE := (oddOpenGraph_adj_northeast hL S hS B hsB).reachable
  have hSE' : (oddOpenGraph B).Reachable (oddVertexOf hL S hS) (oddVertexOf hL E hE) := by
    have heq := oddVertexOf_congr hL (show S + (1, 1) = E by dsimp [S, E]; abel)
      (oddFace_of_diagonal (show DiagonalAdjacent S (S + (1, 1)) from Or.inl rfl) hS) hE
    rw [heq] at hSE
    exact hSE
  have hyE : oddVertexOf hL y hy = oddVertexOf hL E hE ∨
      oddVertexOf hL y hy = oddVertexOf hL W hW ∨
      oddVertexOf hL y hy = oddVertexOf hL N hN ∨
      oddVertexOf hL y hy = oddVertexOf hL S hS := by
    rcases hxy with hxy | hxy | hxy | hxy
    · exact Or.inl (oddVertexOf_congr hL hxy hy hE)
    · exact Or.inr (Or.inl (oddVertexOf_congr hL (by dsimp [W]; rw [hxy]; abel) hy hW))
    · exact Or.inr (Or.inr (Or.inl (oddVertexOf_congr hL hxy hy hN)))
    · exact Or.inr (Or.inr (Or.inr (oddVertexOf_congr hL
        (by dsimp [S]; rw [hxy]; abel) hy hS)))
  rcases hyE with he | he | he | he
  · rw [he]
  · rw [he]
    exact hNW'.symm.trans hEN'.symm
  · rw [he]
    exact hEN'.symm
  · rw [he]
    exact hSE'

/-- The signed local path for a plus even face. -/
lemma oddStarReachable_openMinus [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    {x : Lattice} (hx : EvenFace x) (hs : torusSpin a (vertexMod L x) = true)
    {y : Lattice} (hy : OddFace y) (hxy : Adjacent x y) :
    (oddOpenGraph (openMinusEdges a B)).Reachable (oddVertexOf hL y hy)
      (oddVertexOf hL (x + (1, 0)) (oddFace_of_even_adjacent (Or.inl rfl) hx)) := by
  exact oddStarReachable_of_notMem hL _ hx (fun z hz =>
    not_mem_openMinus_of_even_true hL a B z hz hs) hy hxy

/-- The signed local path for a minus even face. -/
lemma oddStarReachable_openPlus [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    {x : Lattice} (hx : EvenFace x) (hs : torusSpin a (vertexMod L x) = false)
    {y : Lattice} (hy : OddFace y) (hxy : Adjacent x y) :
    (oddOpenGraph (openPlusEdges a B)).Reachable (oddVertexOf hL y hy)
      (oddVertexOf hL (x + (1, 0)) (oddFace_of_even_adjacent (Or.inl rfl) hx)) := by
  exact oddStarReachable_of_notMem hL _ hx (fun z hz =>
    not_mem_openPlus_of_even_false hL a B z hz hs) hy hxy

/-- The prescribed even spins on the plane. -/
noncomputable def planeEvenSpins [NeZero L] (a : E8Environment L × Bool) (x : Lattice) : Bool :=
  torusSpin a (vertexMod L x)

/-- Lift a sign on odd torus faces to a plane function which is irrelevant
on even faces. -/
noncomputable def planeZeta [NeZero L] (hL : Even L)
    (ζ : OddVertex L → Bool) (x : Lattice) : Bool := by
  classical
  exact if hx : OddFace x then ζ (oddVertexOf hL x hx) else false

lemma planeEvenSpins_vertexMod [NeZero L] (a : E8Environment L × Bool)
    {x y : Lattice} (hxy : vertexMod L x = vertexMod L y) :
    planeEvenSpins a x = planeEvenSpins a y := congrArg (torusSpin a) hxy

lemma planeZeta_vertexMod [NeZero L] (hL : Even L) (ζ : OddVertex L → Bool)
    {x y : Lattice} (hxy : vertexMod L x = vertexMod L y) :
    planeZeta hL ζ x = planeZeta hL ζ y := by
  classical
  have he := evenFace_iff_of_vertexMod_eq hL hxy
  by_cases hx : OddFace x
  · have hy : OddFace y := (evenFace_or_oddFace y).resolve_left
      (fun hey => not_evenFace_of_oddFace hx (he.mpr hey))
    simp only [planeZeta, dif_pos hx, dif_pos hy]
    have hv : oddVertexOf hL x hx = oddVertexOf hL y hy := by
      apply Subtype.ext
      exact hxy
    exact congrArg ζ hv
  · have hy : ¬OddFace y := fun hy => hx ((evenFace_or_oddFace x).resolve_left
      (fun hex => not_evenFace_of_oddFace hy (he.mp hex)))
    simp only [planeZeta, dif_neg hx, dif_neg hy]

/-- Component-constant signs have exactly the local condition used by B's
inverse residue reconstruction. -/
lemma signDataCompatible_of_componentSigns [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (sp : ComponentSigns (oddPlusGraph (openPlusEdges a B)))
    (sm : ComponentSigns (oddMinusGraph (openMinusEdges a B))) :
    SignDataCompatible (planeEvenSpins a) (planeZeta hL sp.1) (planeZeta hL sm.1) := by
  classical
  intro x hx y hxy
  have hy : OddFace y := oddFace_of_even_adjacent hxy hx
  have hE : OddFace (x + (1, 0)) := oddFace_of_even_adjacent (Or.inl rfl) hx
  by_cases hs : planeEvenSpins a x
  · rw [if_pos hs]
    have hr := oddStarReachable_openMinus hL a B hx hs hy hxy
    have heq := sm.2 _ _ hr
    simpa only [planeZeta, dif_pos hy, dif_pos hE] using heq
  · rw [if_neg hs]
    have hs' : planeEvenSpins a x = false := by simpa only [Bool.not_eq_true] using hs
    have hr := oddStarReachable_openPlus hL a B hx hs' hy hxy
    have heq := sp.2 _ _ hr
    simpa only [planeZeta, dif_pos hy, dif_pos hE] using heq

/-- The two permitted integer anchors of the E8 gauge. -/
def normalizedAnchor (s : Bool) : ℤ := if s then 0 else 2

/-- A global residue shift of zero or four. -/
def anchorShift (q : Bool) : Residue := if q then 0 else 4

/-- Normalize a residue field by a global shift of zero or four. -/
def normalizedResidue (c : Lattice → Residue) (q : Bool) : Lattice → Residue :=
  fun x => c x + anchorShift q

lemma normalizedAnchor_zero_or_two (s : Bool) : normalizedAnchor s = 0 ∨ normalizedAnchor s = 2 := by
  cases s <;> simp [normalizedAnchor]

lemma normalizedAnchor_cast (s q : Bool) :
    ((normalizedAnchor s : ℤ) : Residue) = evenResidue s q + anchorShift q := by
  cases s <;> cases q <;> decide

lemma unitStep_normalizedResidue {c : Lattice → Residue} (hc : UnitStep c) (q : Bool) :
    UnitStep (normalizedResidue c q) := by
  intro x y hxy
  rcases hc x y hxy with h | h
  · exact Or.inl (by simp only [normalizedResidue]; linear_combination h)
  · exact Or.inr (by simp only [normalizedResidue]; linear_combination h)

lemma parityCompatible_normalizedResidue {c : Lattice → Residue}
    (hc : UnitStep c) (hp : ParityCompatible c) (q : Bool) :
    ParityCompatible (normalizedResidue c q) := by
  cases q
  · change ParityCompatible (fun x => c x + 4)
    exact (translateFour ⟨c, hc, hp⟩).parity
  · change ParityCompatible (fun x => c x + 0)
    simpa only [add_zero] using hp

lemma spinField_normalizedResidue (c : Lattice → Residue) (q : Bool) :
    spinField (normalizedResidue c q) = spinField c := by
  cases q
  · change spinField (fun x => c x + 4) = spinField c
    exact spinField_add_four c
  · change spinField (fun x => c x + 0) = spinField c
    simp only [add_zero]

/-- Raw residue field reconstructed from component signs. -/
noncomputable def rawResidue [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (sp : ComponentSigns (oddPlusGraph (openPlusEdges a B)))
    (sm : ComponentSigns (oddMinusGraph (openMinusEdges a B))) : Lattice → Residue :=
  residueOfSigns (planeEvenSpins a) (planeZeta hL sp.1) (planeZeta hL sm.1)

lemma rawResidue_vertexMod [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (sp : ComponentSigns (oddPlusGraph (openPlusEdges a B)))
    (sm : ComponentSigns (oddMinusGraph (openMinusEdges a B)))
    {x y : Lattice} (hxy : vertexMod L x = vertexMod L y) :
    rawResidue hL a B sp sm x = rawResidue hL a B sp sm y := by
  classical
  have he := evenFace_iff_of_vertexMod_eq hL hxy
  have heast : vertexMod L (x + (1, 0)) = vertexMod L (y + (1, 0)) := by
    rw [vertexMod_add, vertexMod_add, hxy]
  by_cases hx : EvenFace x
  · have hy : EvenFace y := he.mp hx
    simp only [rawResidue, residueOfSigns, if_pos hx, if_pos hy, guideSign,
      planeEvenSpins_vertexMod a hxy]
    by_cases hs : planeEvenSpins a y
    · simpa only [hs, if_true] using congrArg (evenResidue true)
        (planeZeta_vertexMod hL sm.1 heast)
    · simpa only [hs, Bool.false_eq_true, if_false] using congrArg (evenResidue false)
        (planeZeta_vertexMod hL sp.1 heast)
  · have hy : ¬EvenFace y := fun hy => hx (he.mpr hy)
    simp only [rawResidue, residueOfSigns, if_neg hx, if_neg hy,
      planeZeta_vertexMod hL sp.1 hxy, planeZeta_vertexMod hL sm.1 hxy]

/-- Integer-residue anchor after normalizing the reconstructed residue. -/
lemma normalizedAnchor_rawResidue [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (sp : ComponentSigns (oddPlusGraph (openPlusEdges a B)))
    (sm : ComponentSigns (oddMinusGraph (openMinusEdges a B))) :
    ((normalizedAnchor (planeEvenSpins a 0) : ℤ) : Residue) =
      normalizedResidue (rawResidue hL a B sp sm)
        (guideSign (planeEvenSpins a) (planeZeta hL sp.1) (planeZeta hL sm.1) 0) 0 := by
  have hz : EvenFace (0 : Lattice) := by norm_num [EvenFace]
  simp only [normalizedResidue, rawResidue, residueOfSigns, if_pos hz]
  exact normalizedAnchor_cast _ _

/-- The spins on torus faces determined by a periodic residue field. -/
noncomputable def completionSpinField (c : Lattice → Residue) (v : Vertex L) : Bool :=
  spinField c (vertexRep L v)

lemma completionSpinField_vertexMod [NeZero L] (hL : Even L) {c : Lattice → Residue}
    (hc : ∀ x y, vertexMod L x = vertexMod L y → c x = c y) (x : Lattice) :
    completionSpinField c (vertexMod L x) = spinField c x := by
  simp only [completionSpinField, spinField, spinAt]
  rw [hc _ _ (vertexMod_vertexRep L (vertexMod L x)),
    evenFace_iff_of_vertexMod_eq hL (vertexMod_vertexRep L (vertexMod L x))]

/-- The normalized reconstructed height proves the literal E8 property. -/
theorem isE8SpinField_rawResidue [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (sp : ComponentSigns (oddPlusGraph (openPlusEdges a B)))
    (sm : ComponentSigns (oddMinusGraph (openMinusEdges a B))) :
    IsE8SpinField L (completionSpinField (rawResidue hL a B sp sm)) := by
  let c := rawResidue hL a B sp sm
  let q := guideSign (planeEvenSpins a) (planeZeta hL sp.1) (planeZeta hL sm.1) 0
  let s := planeEvenSpins a 0
  let d := normalizedResidue c q
  let h0 := normalizedAnchor s
  let h := heightLift d h0
  have hc : UnitStep c := unitStep_residueOfSigns (signDataCompatible_of_componentSigns hL a B sp sm)
  have hcp : ParityCompatible c := parityCompatible_residueOfSigns _ _ _
  have hd : UnitStep d := unitStep_normalizedResidue hc q
  have hdp : ParityCompatible d := parityCompatible_normalizedResidue hc hcp q
  have hh0 : ((h0 : ℤ) : Residue) = d 0 := normalizedAnchor_rawResidue hL a B sp sm
  have hcp0 : ∀ x y, vertexMod L x = vertexMod L y → c x = c y :=
    fun _ _ hxy => rawResidue_vertexMod hL a B sp sm hxy
  have hdp0 : ∀ x y, vertexMod L x = vertexMod L y → d x = d y := by
    intro x y hxy
    simp only [d, normalizedResidue, hcp0 x y hxy]
  refine ⟨h, oneLipschitz_heightLift hd h0, ?_, ?_, ?_⟩
  · simpa only [h, heightLift_zero] using normalizedAnchor_zero_or_two s
  · intro x y hxy
    exact eight_dvd_heightLift_sub_of_periodic hd h0 hh0 hdp0 hxy
  · intro x
    have hh := sign_eq_faceSpin_of_intCast_eq (heightLift_cast hd h0 hh0) hdp x
    rw [spinField_normalizedResidue c q] at hh
    change (if completionSpinField c (vertexMod L x) then (1 : ℤ) else -1) = faceSpin h x
    rw [completionSpinField_vertexMod hL hcp0 x]
    exact hh

lemma planeZeta_at_vertexRep [NeZero L] (hL : Even L)
    (ζ : OddVertex L → Bool) (u : OddVertex L) :
    planeZeta hL ζ (vertexRep L u.1) = ζ u := by
  classical
  simp only [planeZeta, dif_pos u.2]
  apply congrArg ζ
  apply Subtype.ext
  exact vertexMod_vertexRep L u.1

/-- Sum modulo two is the Boolean form of the source sign product. -/
lemma boolSignMul_eq_spinPair (p q : Bool) : boolSignMul p q = !(Bool.xor p q) := by
  cases p <;> cases q <;> rfl

@[simp] lemma spinField_rawResidue_even [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (sp : ComponentSigns (oddPlusGraph (openPlusEdges a B)))
    (sm : ComponentSigns (oddMinusGraph (openMinusEdges a B)))
    {x : Lattice} (hx : EvenFace x) :
    spinField (rawResidue hL a B sp sm) x = planeEvenSpins a x := by
  exact spinAt_residueOfSigns_even hx

@[simp] lemma spinField_rawResidue_odd [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (sp : ComponentSigns (oddPlusGraph (openPlusEdges a B)))
    (sm : ComponentSigns (oddMinusGraph (openMinusEdges a B)))
    {x : Lattice} (hx : OddFace x) :
    spinField (rawResidue hL a B sp sm) x =
      boolSignMul (planeZeta hL sp.1 x) (planeZeta hL sm.1 x) := by
  exact spinAt_residueOfSigns_odd hx

/-- On odd torus faces, the inverse map recovers the component-sign product. -/
lemma completionSpinField_rawResidue_odd [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (sp : ComponentSigns (oddPlusGraph (openPlusEdges a B)))
    (sm : ComponentSigns (oddMinusGraph (openMinusEdges a B))) (u : OddVertex L) :
    completionSpinField (rawResidue hL a B sp sm) u.1 = spinPair (sp, sm) u := by
  rw [completionSpinField, spinField_rawResidue_odd hL a B sp sm u.2,
    planeZeta_at_vertexRep, planeZeta_at_vertexRep]
  exact boolSignMul_eq_spinPair _ _

/-- The recovered even spins are exactly the prescribed ones. -/
theorem sameEvenSpins_rawResidue [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (sp : ComponentSigns (oddPlusGraph (openPlusEdges a B)))
    (sm : ComponentSigns (oddMinusGraph (openMinusEdges a B))) :
    SameEvenSpins (torusSpin a) (completionSpinField (rawResidue hL a B sp sm)) := by
  intro v hv
  rw [completionSpinField, spinField_rawResidue_even hL a B sp sm hv]
  exact congrArg (torusSpin a) (vertexMod_vertexRep L v).symm

lemma oddDiagonal_faces (x : Lattice) :
    DiagonalAdjacent (oddDiagonal x).1 (oddDiagonal x).2 ∧
      OddFace (oddDiagonal x).1 ∧ OddFace (oddDiagonal x).2 := by
  by_cases hx : EvenFace x
  · have ho := oddFace_of_even_adjacent (show Adjacent x (x + (1, 0)) from Or.inl rfl) hx
    have hd : DiagonalAdjacent (x + (1, 0)) (x + (0, 1)) :=
      Or.inr (Or.inr (Or.inr (by abel)))
    simpa only [oddDiagonal, if_pos hx] using ⟨hd, ho, oddFace_of_diagonal hd ho⟩
  · have ho := (evenFace_or_oddFace x).resolve_left hx
    have hd : DiagonalAdjacent x (x + (1, 1)) := Or.inl rfl
    simpa only [oddDiagonal, if_neg hx] using ⟨hd, ho, oddFace_of_diagonal hd ho⟩

/-- The edge indexed by a particular square in the odd open graph. -/
lemma oddOpenGraph_adj_of_square [NeZero L] (hL : Even L)
    (B : Finset (Vertex L)) (x : Vertex L) (hx : x ∉ B) :
    (oddOpenGraph B).Adj
      (oddVertexOf hL (oddDiagonal (vertexRep L x)).1 (oddDiagonal_faces _).2.1)
      (oddVertexOf hL (oddDiagonal (vertexRep L x)).2 (oddDiagonal_faces _).2.2) := by
  have hne : oddVertexOf hL (oddDiagonal (vertexRep L x)).1 (oddDiagonal_faces _).2.1 ≠
      oddVertexOf hL (oddDiagonal (vertexRep L x)).2 (oddDiagonal_faces _).2.2 := by
    intro heq
    exact vertexMod_ne_of_even_of_diagonalAdjacent hL (oddDiagonal_faces _).1
      (congrArg Subtype.val heq)
  exact ⟨hne, Or.inl ⟨x, hx, rfl, rfl⟩⟩

/-- Both component products agree across a square where neither signed piece
has been deleted. -/
lemma spinPair_eq_of_notMem [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (sp : ComponentSigns (oddPlusGraph (openPlusEdges a B)))
    (sm : ComponentSigns (oddMinusGraph (openMinusEdges a B)))
    (x : Vertex L) (hxp : x ∉ openPlusEdges a B) (hxm : x ∉ openMinusEdges a B) :
    spinPair (sp, sm) (oddVertexOf hL (oddDiagonal (vertexRep L x)).1 (oddDiagonal_faces _).2.1) =
      spinPair (sp, sm) (oddVertexOf hL (oddDiagonal (vertexRep L x)).2 (oddDiagonal_faces _).2.2) := by
  have hp := sp.2 _ _ (oddOpenGraph_adj_of_square hL _ x hxp).reachable
  have hm := sm.2 _ _ (oddOpenGraph_adj_of_square hL _ x hxm).reachable
  simp only [spinPair]
  rw [hp, hm]

/-- Recovered odd spins agree across every closed even edge. -/
lemma completionSpinField_eq_of_notMem [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (sp : ComponentSigns (oddPlusGraph (openPlusEdges a B)))
    (sm : ComponentSigns (oddMinusGraph (openMinusEdges a B)))
    (x : Vertex L) (hxp : x ∉ openPlusEdges a B) (hxm : x ∉ openMinusEdges a B) :
    completionSpinField (rawResidue hL a B sp sm)
        (vertexMod L (oddDiagonal (vertexRep L x)).1) =
      completionSpinField (rawResidue hL a B sp sm)
        (vertexMod L (oddDiagonal (vertexRep L x)).2) := by
  let u := oddVertexOf hL (oddDiagonal (vertexRep L x)).1 (oddDiagonal_faces _).2.1
  let v := oddVertexOf hL (oddDiagonal (vertexRep L x)).2 (oddDiagonal_faces _).2.2
  change completionSpinField (rawResidue hL a B sp sm) u.1 =
    completionSpinField (rawResidue hL a B sp sm) v.1
  rw [completionSpinField_rawResidue_odd hL a B sp sm u,
    completionSpinField_rawResidue_odd hL a B sp sm v]
  simpa only [u, v] using spinPair_eq_of_notMem hL a B sp sm x hxp hxm

/-- The SpinState constructed from component signs. -/
noncomputable def componentSpinState [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (sp : ComponentSigns (oddPlusGraph (openPlusEdges a B)))
    (sm : ComponentSigns (oddMinusGraph (openMinusEdges a B))) : SpinState L :=
  (completionSpinField (rawResidue hL a B sp sm), B)

lemma spinEvenAgreements_torusSpin [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) :
    spinEvenAgreements (torusSpin a) = evenAgreements a.1.1 := by
  classical
  ext x
  simpa only [spinEvenAgreements, Finset.mem_filter, Finset.mem_univ, true_and] using
    (mem_evenAgreements_iff_torusSpin hL a x).symm

/-- The inverse construction is a valid member of the fixed fibre. -/
theorem componentSpinState_valid [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B)
    (sp : ComponentSigns (oddPlusGraph (openPlusEdges a B)))
    (sm : ComponentSigns (oddMinusGraph (openMinusEdges a B))) :
    componentSpinState hL a B sp sm ∈ FixedEvenSpinEvent (torusSpin a) B ∧
      ValidOddSpinCompletion (componentSpinState hL a B sp sm) := by
  classical
  have hsame := sameEvenSpins_rawResidue hL a B sp sm
  have hA : spinEvenAgreements (completionSpinField (rawResidue hL a B sp sm)) =
      evenAgreements a.1.1 := by
    rw [spinEvenAgreements_eq_of_sameEvenSpins hL hsame, spinEvenAgreements_torusSpin hL a]
  refine ⟨⟨hsame, rfl⟩, isE8SpinField_rawResidue hL a B sp sm, ?_⟩
  constructor
  · change B ⊆ spinEvenAgreements (completionSpinField (rawResidue hL a B sp sm))
    rw [hA]
    exact hadm.1
  · apply Finset.eq_univ_iff_forall.mpr
    intro x
    by_cases hxB : x ∈ B
    · exact Finset.mem_union.mpr (Or.inl hxB)
    · apply Finset.mem_union.mpr
      right
      simp only [spinOddAgreements, Finset.mem_filter, Finset.mem_univ, true_and]
      have hxp : x ∉ openPlusEdges a B := fun hx => hxB (openPlusEdges_subset a B hx)
      have hxm : x ∉ openMinusEdges a B := fun hx => hxB (openMinusEdges_subset a B hx)
      exact completionSpinField_eq_of_notMem hL a B sp sm x hxp hxm

/-- The fixed and valid completion fibre used for cardinality. -/
abbrev ValidFixedSpinFibre [NeZero L] (a : E8Environment L × Bool)
    (B : Finset (Vertex L)) : Type :=
  {s : SpinState L // s ∈ FixedEvenSpinEvent (torusSpin a) B ∧ ValidOddSpinCompletion s}

/-- The inverse map into the fixed and valid completion fibre. -/
noncomputable def componentSignsCompletion [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B)
    (s : ComponentSigns (oddPlusGraph (openPlusEdges a B)) ×
      ComponentSigns (oddMinusGraph (openMinusEdges a B))) : ValidFixedSpinFibre a B :=
  ⟨componentSpinState hL a B s.1 s.2, componentSpinState_valid hL a hadm s.1 s.2⟩

lemma spinOddAgreements_torusSpin [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) :
    spinOddAgreements (torusSpin a) = oddAgreements a.1.1 := by
  classical
  ext x
  simpa only [spinOddAgreements, Finset.mem_filter, Finset.mem_univ, true_and] using
    (mem_oddAgreements_iff_torusSpin hL a x).symm

lemma SameEvenSpins_evenDiagonal_fst [NeZero L] (hL : Even L)
    {σ τ : Vertex L → Bool} (h : SameEvenSpins σ τ) (x : Vertex L) :
    σ (vertexMod L (evenDiagonal (vertexRep L x)).1) =
      τ (vertexMod L (evenDiagonal (vertexRep L x)).1) := by
  apply h
  exact (evenFace_iff_of_vertexMod_eq hL (vertexMod_vertexRep L _)).mpr
    (evenFace_evenDiagonal_fst x)

lemma SameEvenSpins_evenDiagonal_snd [NeZero L] (hL : Even L)
    {σ τ : Vertex L → Bool} (h : SameEvenSpins σ τ) (x : Vertex L) :
    σ (vertexMod L (evenDiagonal (vertexRep L x)).2) =
      τ (vertexMod L (evenDiagonal (vertexRep L x)).2) := by
  apply h
  exact (evenFace_iff_of_vertexMod_eq hL (vertexMod_vertexRep L _)).mpr
    (evenFace_evenDiagonal_snd x)

lemma openPlusEdges_eq_of_sameEvenSpins [NeZero L] (hL : Even L)
    {a b : E8Environment L × Bool} (B : Finset (Vertex L))
    (h : SameEvenSpins (torusSpin a) (torusSpin b)) :
    openPlusEdges a B = openPlusEdges b B := by
  classical
  ext x
  simp only [mem_openPlusEdges]
  rw [SameEvenSpins_evenDiagonal_fst hL h, SameEvenSpins_evenDiagonal_snd hL h]

lemma openMinusEdges_eq_of_sameEvenSpins [NeZero L] (hL : Even L)
    {a b : E8Environment L × Bool} (B : Finset (Vertex L))
    (h : SameEvenSpins (torusSpin a) (torusSpin b)) :
    openMinusEdges a B = openMinusEdges b B := by
  classical
  ext x
  simp only [mem_openMinusEdges]
  rw [SameEvenSpins_evenDiagonal_fst hL h, SameEvenSpins_evenDiagonal_snd hL h]

/-- The E8 gauge of a valid completion. -/
noncomputable def e8OfValid [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (t : ValidFixedSpinFibre a B) : E8Environment L × Bool := by
  classical
  exact Classical.choose ((isE8SpinField_iff_exists_torusSpin hL t.1.1).mp t.2.2.1)

lemma torusSpin_e8OfValid [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (t : ValidFixedSpinFibre a B) : torusSpin (e8OfValid hL a B t) = t.1.1 := by
  classical
  exact Classical.choose_spec ((isE8SpinField_iff_exists_torusSpin hL t.1.1).mp t.2.2.1)

lemma sameEvenSpins_e8OfValid [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (t : ValidFixedSpinFibre a B) :
    SameEvenSpins (torusSpin a) (torusSpin (e8OfValid hL a B t)) := by
  rw [torusSpin_e8OfValid hL a B t]
  exact t.2.1.1

lemma admissible_e8OfValid [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (t : ValidFixedSpinFibre a B) :
    Admissible (evenAgreements (e8OfValid hL a B t).1.1)
      (oddAgreements (e8OfValid hL a B t).1.1) B := by
  have hv := t.2.2.2
  rw [← torusSpin_e8OfValid hL a B t, t.2.1.2,
    spinEvenAgreements_torusSpin hL, spinOddAgreements_torusSpin hL] at hv
  exact hv

/-- A's forward first field, packaged using C's graph components. -/
noncomputable def forwardPlusSigns [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (t : ValidFixedSpinFibre a B) :
    ComponentSigns (oddPlusGraph (openPlusEdges a B)) := by
  classical
  let b := e8OfValid hL a B t
  have hop : openPlusEdges a B = openPlusEdges b B :=
    openPlusEdges_eq_of_sameEvenSpins hL B (sameEvenSpins_e8OfValid hL a B t)
  apply componentSignsOfAdjacent (fun u => decide (torusZetaPlusField b u.1 = 1))
  intro u v huv
  change (oddOpenGraph (openPlusEdges a B)).Adj u v at huv
  rw [oddOpenGraph, SimpleGraph.fromRel_adj] at huv
  have hconst (x : Vertex L) (hx : x ∉ openPlusEdges a B) :
      torusZetaPlusField b (vertexMod L (oddDiagonal (vertexRep L x)).1) =
        torusZetaPlusField b (vertexMod L (oddDiagonal (vertexRep L x)).2) :=
    torusZetaPlusField_eq_of_not_mem_openPlusEdges hL b
      (admissible_e8OfValid hL a B t) x (hop ▸ hx)
  rcases huv with ⟨_, h | h⟩
  · obtain ⟨x, hx, hu, hv⟩ := h
    change decide (torusZetaPlusField b u.1 = 1) = decide (torusZetaPlusField b v.1 = 1)
    rw [hu, hv]
    exact congrArg (fun z : ℤ => decide (z = 1)) (hconst x hx)
  · obtain ⟨x, hx, hu, hv⟩ := h
    change decide (torusZetaPlusField b u.1 = 1) = decide (torusZetaPlusField b v.1 = 1)
    rw [hu, hv]
    exact congrArg (fun z : ℤ => decide (z = 1)) (hconst x hx).symm

/-- A's forward second field, packaged using C's graph components. -/
noncomputable def forwardMinusSigns [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (t : ValidFixedSpinFibre a B) :
    ComponentSigns (oddMinusGraph (openMinusEdges a B)) := by
  classical
  let b := e8OfValid hL a B t
  have hom : openMinusEdges a B = openMinusEdges b B :=
    openMinusEdges_eq_of_sameEvenSpins hL B (sameEvenSpins_e8OfValid hL a B t)
  apply componentSignsOfAdjacent (fun u => decide (torusZetaMinusField b u.1 = 1))
  intro u v huv
  change (oddOpenGraph (openMinusEdges a B)).Adj u v at huv
  rw [oddOpenGraph, SimpleGraph.fromRel_adj] at huv
  have hconst (x : Vertex L) (hx : x ∉ openMinusEdges a B) :
      torusZetaMinusField b (vertexMod L (oddDiagonal (vertexRep L x)).1) =
        torusZetaMinusField b (vertexMod L (oddDiagonal (vertexRep L x)).2) :=
    torusZetaMinusField_eq_of_not_mem_openMinusEdges hL b
      (admissible_e8OfValid hL a B t) x (hom ▸ hx)
  rcases huv with ⟨_, h | h⟩
  · obtain ⟨x, hx, hu, hv⟩ := h
    change decide (torusZetaMinusField b u.1 = 1) = decide (torusZetaMinusField b v.1 = 1)
    rw [hu, hv]
    exact congrArg (fun z : ℤ => decide (z = 1)) (hconst x hx)
  · obtain ⟨x, hx, hv, hu⟩ := h
    change decide (torusZetaMinusField b u.1 = 1) = decide (torusZetaMinusField b v.1 = 1)
    rw [hu, hv]
    exact congrArg (fun z : ℤ => decide (z = 1)) (hconst x hx).symm

/-- The forward sign pairs on a fixed fibre. -/
noncomputable def forwardComponentSigns [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (t : ValidFixedSpinFibre a B) :
    ComponentSigns (oddPlusGraph (openPlusEdges a B)) ×
      ComponentSigns (oddMinusGraph (openMinusEdges a B)) :=
  (forwardPlusSigns hL a B t, forwardMinusSigns hL a B t)

/-- A gives exact round-trip recovery of every odd spin. -/
lemma spinPair_forwardComponentSigns [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (t : ValidFixedSpinFibre a B) (u : OddVertex L) :
    spinPair (forwardComponentSigns hL a B t) u = t.1.1 u.1 := by
  let b := e8OfValid hL a B t
  have hs := torusSpin_vertexMod hL b (vertexRep L u.1)
  simp only [faceSpin, if_neg (not_evenFace_of_oddFace u.2)] at hs
  rw [oddSpin_eq_zetaFields (gaugeHeight_zero_even b) (gaugeHeight_oneLipschitz b) u.2,
    vertexMod_vertexRep] at hs
  change (if torusSpin b u.1 then (1 : ℤ) else -1) =
    torusZetaPlusField b u.1 * torusZetaMinusField b u.1 at hs
  have hp : torusZetaPlusField b u.1 = 1 ∨ torusZetaPlusField b u.1 = -1 :=
    zetaPlus_eq_or _
  have hm : torusZetaMinusField b u.1 = 1 ∨ torusZetaMinusField b u.1 = -1 :=
    zetaMinus_eq_or _
  rw [← torusSpin_e8OfValid hL a B t]
  simp only [forwardComponentSigns, spinPair]
  have hpval : (forwardPlusSigns hL a B t).1 u = decide (torusZetaPlusField b u.1 = 1) := rfl
  have hmval : (forwardMinusSigns hL a B t).1 u = decide (torusZetaMinusField b u.1 = 1) := rfl
  rw [hpval, hmval]
  cases ht : torusSpin b u.1 <;> rcases hp with hp | hp <;> rcases hm with hm | hm <;>
    simp [ht, hp, hm] at hs ⊢

/-- Equality of the reconstructed states is exactly equality of sign products. -/
theorem componentSignsCompletion_eq_iff_spinPair_eq [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B)
    (s t : ComponentSigns (oddPlusGraph (openPlusEdges a B)) ×
      ComponentSigns (oddMinusGraph (openMinusEdges a B))) :
    componentSignsCompletion hL a hadm s = componentSignsCompletion hL a hadm t ↔
      spinPair s = spinPair t := by
  constructor
  · intro h
    funext u
    have he := congrArg (fun z : ValidFixedSpinFibre a B => z.1.1 u.1) h
    change completionSpinField (rawResidue hL a B s.1 s.2) u.1 =
      completionSpinField (rawResidue hL a B t.1 t.2) u.1 at he
    rw [completionSpinField_rawResidue_odd hL a B s.1 s.2 u,
      completionSpinField_rawResidue_odd hL a B t.1 t.2 u] at he
    exact he
  · intro h
    apply Subtype.ext
    apply Prod.ext
    · funext v
      rcases evenFace_or_oddFace (vertexRep L v) with hv | hv
      · change completionSpinField (rawResidue hL a B s.1 s.2) v =
          completionSpinField (rawResidue hL a B t.1 t.2) v
        exact (sameEvenSpins_rawResidue hL a B s.1 s.2 v hv).symm.trans
          (sameEvenSpins_rawResidue hL a B t.1 t.2 v hv)
      · let u : OddVertex L := ⟨v, hv⟩
        change completionSpinField (rawResidue hL a B s.1 s.2) u.1 =
          completionSpinField (rawResidue hL a B t.1 t.2) u.1
        rw [completionSpinField_rawResidue_odd hL a B s.1 s.2 u,
          completionSpinField_rawResidue_odd hL a B t.1 t.2 u]
        exact congrFun h u
    · rfl

/-- The forward and inverse maps are mutually inverse on the actual fibre. -/
theorem componentSignsCompletion_forward [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B)
    (t : ValidFixedSpinFibre a B) :
    componentSignsCompletion hL a hadm (forwardComponentSigns hL a B t) = t := by
  apply Subtype.ext
  apply Prod.ext
  · funext v
    rcases evenFace_or_oddFace (vertexRep L v) with hv | hv
    · exact (sameEvenSpins_rawResidue hL a B (forwardPlusSigns hL a B t)
        (forwardMinusSigns hL a B t) v hv).symm.trans (t.2.1.1 v hv)
    · let u : OddVertex L := ⟨v, hv⟩
      change completionSpinField (rawResidue hL a B (forwardPlusSigns hL a B t)
        (forwardMinusSigns hL a B t)) u.1 = t.1.1 u.1
      rw [completionSpinField_rawResidue_odd hL a B (forwardPlusSigns hL a B t)
        (forwardMinusSigns hL a B t) u]
      exact spinPair_forwardComponentSigns hL a B t u
  · exact t.2.1.2.symm

/-- The component-sign construction surjects onto the fixed valid fibre. -/
theorem componentSignsCompletion_surjective [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B) :
    Function.Surjective (componentSignsCompletion hL a hadm) := by
  intro t
  exact ⟨forwardComponentSigns hL a B t, componentSignsCompletion_forward hL a hadm t⟩

/-- Each reconstructed-state fibre is equivalent to its component-product fibre. -/
noncomputable def completionFiberEquiv [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B)
    (y : ValidFixedSpinFibre a B) :
    {s : ComponentSigns (oddPlusGraph (openPlusEdges a B)) ×
        ComponentSigns (oddMinusGraph (openMinusEdges a B)) //
      componentSignsCompletion hL a hadm s = y} ≃
    {s : ComponentSigns (oddPlusGraph (openPlusEdges a B)) ×
        ComponentSigns (oddMinusGraph (openMinusEdges a B)) //
      spinPair s = spinPair (forwardComponentSigns hL a B y)} where
  toFun s := ⟨s.1, (componentSignsCompletion_eq_iff_spinPair_eq hL a hadm _ _).mp
    (s.2.trans (componentSignsCompletion_forward hL a hadm y).symm)⟩
  invFun s := ⟨s.1, ((componentSignsCompletion_eq_iff_spinPair_eq hL a hadm _ _).mpr s.2).trans
    (componentSignsCompletion_forward hL a hadm y)⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_completionFiber [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B)
    (y : ValidFixedSpinFibre a B) :
    Nat.card {s : ComponentSigns (oddPlusGraph (openPlusEdges a B)) ×
        ComponentSigns (oddMinusGraph (openMinusEdges a B)) //
      componentSignsCompletion hL a hadm s = y} = 2 := by
  let _ : Nonempty (OddVertex L) := oddVertex_nonempty hL
  rw [Nat.card_congr (completionFiberEquiv hL a hadm y)]
  exact card_spinPairFiber
    (oddOpenGraph_sup_preconnected_of_disjoint hL (disjoint_openPlusEdges_openMinusEdges a B))
    (forwardComponentSigns hL a B y)

/-- The canonical fixed and valid fibre has the claimed power-of-two size. -/
theorem card_validFixedSpinFibre [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B) :
    Nat.card (ValidFixedSpinFibre a B) =
      2 ^ (Nat.card (oddPlusGraph (openPlusEdges a B)).ConnectedComponent +
        Nat.card (oddMinusGraph (openMinusEdges a B)).ConnectedComponent - 1) := by
  classical
  let α := ComponentSigns (oddPlusGraph (openPlusEdges a B)) ×
    ComponentSigns (oddMinusGraph (openMinusEdges a B))
  let β := ValidFixedSpinFibre a B
  let _ : Nonempty (OddVertex L) := oddVertex_nonempty hL
  let _ := Fintype.ofFinite (OddVertex L)
  let _ := Fintype.ofFinite (oddPlusGraph (openPlusEdges a B)).ConnectedComponent
  let _ := Fintype.ofFinite (oddMinusGraph (openMinusEdges a B)).ConnectedComponent
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let f : α → β := componentSignsCompletion hL a hadm
  have hfibre (y : β) : Nat.card {s : α // f s = y} = 2 := card_completionFiber hL a hadm y
  have hα : Nat.card α =
      2 ^ (Nat.card (oddPlusGraph (openPlusEdges a B)).ConnectedComponent +
        Nat.card (oddMinusGraph (openMinusEdges a B)).ConnectedComponent) := by
    rw [show α = (ComponentSigns (oddPlusGraph (openPlusEdges a B)) ×
      ComponentSigns (oddMinusGraph (openMinusEdges a B))) from rfl, Nat.card_prod,
      card_componentSigns, card_componentSigns, pow_add]
  have hfibre' (y : β) : Fintype.card {s : α // f s = y} = 2 := by
    rw [← Nat.card_eq_fintype_card, hfibre]
  have hcard : Nat.card α = 2 * Nat.card β := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    calc
      Fintype.card α = Fintype.card (Σ y : β, {s : α // f s = y}) :=
        (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm
      _ = ∑ y : β, Fintype.card {s : α // f s = y} := Fintype.card_sigma
      _ = ∑ _y : β, 2 := Finset.sum_congr rfl (fun y _ => hfibre' y)
      _ = 2 * Fintype.card β := by simp [mul_comm]
  have hn₁ : 0 < Nat.card (oddPlusGraph (openPlusEdges a B)).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  have hn₂ : 0 < Nat.card (oddMinusGraph (openMinusEdges a B)).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  obtain ⟨k, hk⟩ : ∃ k, Nat.card (oddPlusGraph (openPlusEdges a B)).ConnectedComponent +
      Nat.card (oddMinusGraph (openMinusEdges a B)).ConnectedComponent = k + 1 :=
    ⟨Nat.card (oddPlusGraph (openPlusEdges a B)).ConnectedComponent +
      Nat.card (oddMinusGraph (openMinusEdges a B)).ConnectedComponent - 1, by omega⟩
  rw [hk, pow_succ] at hα
  have hfinal : Nat.card β = 2 ^ k := by omega
  simpa only [β, hk, Nat.add_sub_cancel] using hfinal

/-- Exact completion count consumed by the finite normalization layer. -/
theorem oddSpinCompletionCount_torusSpin [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B) :
    oddSpinCompletionCount (torusSpin a) B =
      2 ^ (Nat.card (oddPlusGraph (openPlusEdges a B)).ConnectedComponent +
        Nat.card (oddMinusGraph (openMinusEdges a B)).ConnectedComponent - 1) := by
  rw [oddSpinCompletionCount_eq_card_subtype]
  exact card_validFixedSpinFibre hL a hadm

end SquareIce.TorusLimit.DKKLMAuxiliary.OddSpinCompletion
