import SquareIce.SixVertexCylinderHeightOrder
import SquareIce.SixVertexCylinderPathHeight

set_option autoImplicit false
set_option warningAsError true

/-!
# Two vertical height levels with a prescribed bottom face

We rotate the finite cylinder horizontally and re-anchor its height at the
new bottom face. We construct the exact height-space bijection, transport
vertical level paths, and bound the number of unrooted two-level ice
configurations by the width times the rooted count.

Source: Duminil-Copin, Karrila, Manolescu and Oulamara,
DOI 10.4171/JEMS/1436, Section 4.1, the rotation argument in the proof of
Proposition 4.1 (arXiv:2012.13750v2, page 30).
-/

open SquareIce.Environment.Torus.SixVertexBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace
open CylinderHalfEdge
noncomputable section

variable {N m k : ℕ}

/-- Horizontal translation of a cylinder height, normalized at the new root. -/
def cylinderHeightShift (r : Fin (N+1)) (f : Fin (N+1) → Fin (m+1) → ℤ) :
    Fin (N+1) → Fin (m+1) → ℤ := fun i j => f (i+r) j-f r 0

private theorem next_add (i r : Fin (N+1)) : nxt (i+r)=nxt i+r := by
  simp only [nxt,finRotate_apply]
  abel

private theorem cylinderHeightShift_mem (hhalf : 2*k=N+1) (r : Fin (N+1))
    {f : Fin (N+1) → Fin (m+1) → ℤ} (hf : f ∈ cylinderHeightFinset N m k 0) :
    cylinderHeightShift r f ∈ cylinderHeightFinset N m k 0 := by
  apply (mem_cylinderHeightFinset_iff hhalf 0).mpr
  have hunit := ((mem_cylinderHeightFinset_iff hhalf 0).mp hf).2
  constructor
  · simp only [cylinderHeightShift,zero_add,sub_self]
  · constructor
    · intro i j
      change |(f (nxt i+r) j-f r 0)-(f (i+r) j-f r 0)|=1
      rw [←next_add]
      have he : (f (nxt (i+r)) j-f r 0)-(f (i+r) j-f r 0)=f (nxt (i+r)) j-f (i+r) j := by ring
      rw [he]
      exact hunit.1 (i+r) j
    · intro i j
      change |(f (i+r) j.succ-f r 0)-(f (i+r) j.castSucc-f r 0)|=1
      have he : (f (i+r) j.succ-f r 0)-(f (i+r) j.castSucc-f r 0)=f (i+r) j.succ-f (i+r) j.castSucc := by ring
      rw [he]
      exact hunit.2 (i+r) j

def cylinderHeightShiftEquiv (hhalf : 2*k=N+1) (r : Fin (N+1)) :
    cylinderHeightFinset N m k 0 ≃ cylinderHeightFinset N m k 0 where
  toFun f := ⟨cylinderHeightShift r f.1,cylinderHeightShift_mem hhalf r f.2⟩
  invFun f := ⟨cylinderHeightShift (-r) f.1,cylinderHeightShift_mem hhalf (-r) f.2⟩
  left_inv f := by
    apply Subtype.ext
    funext i j
    have h0 := ((mem_cylinderHeightFinset_iff hhalf 0).mp f.2).1
    have hi : (i+(-r))+r=i := by abel
    have hr : (-r)+r=0 := by abel
    change (f.1 ((i+(-r))+r) j-f.1 r 0)-(f.1 ((-r)+r) 0-f.1 r 0)=f.1 i j
    rw [hi,hr,h0]
    ring
  right_inv f := by
    apply Subtype.ext
    funext i j
    have h0 := ((mem_cylinderHeightFinset_iff hhalf 0).mp f.2).1
    have hi : (i+r)+(-r)=i := by abel
    have hr : r+(-r)=0 := by abel
    change (f.1 ((i+r)+(-r)) j-f.1 (-r) 0)-(f.1 (r+(-r)) 0-f.1 (-r) 0)=f.1 i j
    rw [hi,hr,h0]
    ring

@[simp] theorem cylinderHeightShiftEquiv_apply (hhalf : 2*k=N+1) (r : Fin (N+1))
    (f : cylinderHeightFinset N m k 0) (i : Fin (N+1)) (j : Fin (m+1)) :
    (cylinderHeightShiftEquiv hhalf r f).1 i j=f.1 (i+r) j-f.1 r 0 := rfl

private theorem meetAtVertex_add_iff (r : Fin (N+1))
    (x y : Fin (N+1) × Fin (m+2)) :
    meetAtVertex (x.1+r,x.2) (y.1+r,y.2) ↔ meetAtVertex x y := by
  have heq (a b : Fin (N+1)) : a+r=b+r ↔ a=b :=
    ⟨fun h => add_right_cancel h,fun h => congrArg (fun z => z+r) h⟩
  simp only [meetAtVertex,next_add,heq]

/-- A vertical level crossing with prescribed first face at the bottom. -/
def HasRootedVerticalLevelCrossing (f : Fin (N+1) → Fin (m+2) → ℤ)
    (r : Fin (N+1)) (H : ℤ) : Prop :=
  ∃ (n : ℕ) (v : Fin (n+1) → Fin (N+1) × Fin (m+2)), v 0=(r,0) ∧
    (v (Fin.last n)).2=Fin.last (m+1) ∧
      (∀ i, f (v i).1 (v i).2=H) ∧
        ∀ i : Fin n, meetAtVertex (v i.castSucc) (v i.succ)

/-- The rooted two-level event at heights zero and `L`. -/
def HasRootedSeparatedVerticalLevels (f : Fin (N+1) → Fin (m+2) → ℤ) (L : ℕ) : Prop :=
  HasRootedVerticalLevelCrossing f 0 0 ∧ HasVerticalLevelCrossing f (L : ℤ)

private theorem shifted_verticalLevelCrossing {f : Fin (N+1) → Fin (m+2) → ℤ}
    {H : ℤ} (hf : HasVerticalLevelCrossing f H) (r : Fin (N+1)) :
    HasVerticalLevelCrossing (cylinderHeightShift r f) (H-f r 0) := by
  obtain ⟨n,v,h0,h1,hval,hadj⟩ := hf
  let w (i : Fin (n+1)) := ((v i).1-r,(v i).2)
  refine ⟨n,w,h0,h1,?_,?_⟩
  · intro i
    change f ((v i).1-r+r) (v i).2-f r 0=H-f r 0
    rw [sub_add_cancel,hval]
  · intro i
    simpa only [w,sub_eq_add_neg] using
      (meetAtVertex_add_iff (-r) (v i.castSucc) (v i.succ)).mpr (hadj i)

private theorem exists_rooted_shift_of_level {f : Fin (N+1) → Fin (m+2) → ℤ}
    {H : ℤ} (hf : HasVerticalLevelCrossing f H) :
    ∃ r : Fin (N+1), f r 0=H ∧ HasRootedVerticalLevelCrossing (cylinderHeightShift r f) 0 0 := by
  obtain ⟨n,v,h0,h1,hval,hadj⟩ := hf
  let r := (v 0).1
  have hr : f r 0=H := by simpa only [r,h0] using hval 0
  let w (i : Fin (n+1)) := ((v i).1-r,(v i).2)
  refine ⟨r,hr,n,w,?_,h1,?_,?_⟩
  · change ((v 0).1-r,(v 0).2)=(0,0)
    simp only [r,sub_self,h0]
  · intro i
    change f ((v i).1-r+r) (v i).2-f r 0=0
    rw [sub_add_cancel,hval,hr,sub_self]
  · intro i
    simpa only [w,sub_eq_add_neg] using
      (meetAtVertex_add_iff (-r) (v i.castSucc) (v i.succ)).mpr (hadj i)

theorem exists_shift_rooted_separated_levels {f : Fin (N+1) → Fin (m+2) → ℤ} {L : ℕ}
    (hf : ∃ H : ℤ, HasVerticalLevelCrossing f H ∧ HasVerticalLevelCrossing f (H+L)) :
    ∃ r : Fin (N+1), HasRootedSeparatedVerticalLevels (cylinderHeightShift r f) L := by
  obtain ⟨H,hlo,hhi⟩ := hf
  obtain ⟨r,hr,hroot⟩ := exists_rooted_shift_of_level hlo
  refine ⟨r,hroot,?_⟩
  have hu := shifted_verticalLevelCrossing hhi r
  have he : H+(L : ℤ)-f r 0=(L : ℤ) := by rw [hr];ring
  rw [he] at hu
  exact hu

private theorem card_le_of_equiv_cover {α ι : Type*} [Finite α] [Finite ι]
    (A B : α → Prop) (e : ι → α ≃ α) (hcover : ∀ x, B x → ∃ i, A (e i x)) :
    Nat.card {x : α // B x} ≤ Nat.card ι*Nat.card {x : α // A x} := by
  classical
  choose r hr using fun x : {x : α // B x} => hcover x.1 x.2
  let f (x : {x : α // B x}) : ι × {x : α // A x} := (r x,⟨e (r x) x.1,hr x⟩)
  have hinj : Function.Injective f := by
    intro x y heq
    have hindex := congrArg Prod.fst heq
    have hvalue := congrArg (fun p : ι × {x : α // A x} => p.2.1) heq
    change r x=r y at hindex
    change e (r x) x.1=e (r y) y.1 at hvalue
    rw [←hindex] at hvalue
    exact Subtype.ext ((e (r x)).injective hvalue)
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective f hinj

private def cylinderHeightEventEquiv (hhalf : 2*k=N+1)
    (P : (Fin (N+1) → Fin (m+1) → ℤ) → Prop) :
    {ω : CylinderSectorConfig (N+1) m k // ω.IceRule ∧ P ω.heightFunction} ≃
      {f : cylinderHeightFinset N m k 0 // P f.1} := by
  let e := cylinderHeightEquiv (m := m) hhalf 0
  let e0 : {ω : CylinderSectorConfig (N+1) m k // ω.IceRule ∧ P ω.heightFunction} ≃
      {ω : {ω : CylinderSectorConfig (N+1) m k // ω.IceRule} // P ω.1.heightFunction} :=
   {toFun ω := ⟨⟨ω.1,ω.2.1⟩,ω.2.2⟩
    invFun ω := ⟨ω.1.1,ω.1.2,ω.2⟩
    left_inv _ := rfl
    right_inv _ := rfl}
  apply e0.trans
  apply e.subtypeEquiv
  intro ω
  have he : (e ω).1=ω.1.heightFunction := by funext i j;simp [e]
  rw [he]

theorem card_cylinder_rooted_levels_lower (hhalf : 2*k=N+1) (L : ℕ) :
    Nat.card {ω : CylinderSectorConfig (N+1) (m+1) k // ω.IceRule ∧ HasSeparatedVerticalLevels ω L} ≤
      (N+1)*Nat.card {ω : CylinderSectorConfig (N+1) (m+1) k //
        ω.IceRule ∧ HasRootedSeparatedVerticalLevels ω.heightFunction L} := by
  let A (f : cylinderHeightFinset N (m+1) k 0) := HasRootedSeparatedVerticalLevels f.1 L
  let B (f : cylinderHeightFinset N (m+1) k 0) :=
    ∃ H : ℤ, HasVerticalLevelCrossing f.1 H ∧ HasVerticalLevelCrossing f.1 (H+L)
  have hcover (f : cylinderHeightFinset N (m+1) k 0) (hf : B f) :
      ∃ r : Fin (N+1), A (cylinderHeightShiftEquiv hhalf r f) :=
    exists_shift_rooted_separated_levels hf
  have h := card_le_of_equiv_cover A B (cylinderHeightShiftEquiv hhalf) hcover
  have heB := Nat.card_congr (cylinderHeightEventEquiv (m := m+1) hhalf
    (fun f => ∃ H : ℤ, HasVerticalLevelCrossing f H ∧ HasVerticalLevelCrossing f (H+L)))
  have heA := Nat.card_congr (cylinderHeightEventEquiv (m := m+1) hhalf (fun f => HasRootedSeparatedVerticalLevels f L))
  rw [←heA,←heB,Nat.card_fin] at h
  exact h

end
end SquareIce.Environment.Torus.SixVertexRowTrace
