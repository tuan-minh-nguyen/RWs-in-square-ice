import SquareIce.SixVertexCylinderHeightOrder
import Mathlib.Logic.Relation

/-!
# Revealing low-height clusters of the square-ice cylinder

We reveal the union of sublevel components meeting prescribed faces and the
heights on this union. We prove that the resulting finite ensemble is exactly
the height ensemble with the closed explored set fixed. The heights on the
outer boundary of this set all equal the threshold plus one. If the explored
set contains the root, reflection outside it is an explicit involution of the
actual conditional ensemble.

The cluster revelation and reflection argument follows Duminil-Copin,
Karrila, Manolescu and Oulamara, DOI 10.4171/JEMS/1436, Section 4.1.
We do not assume a conditional law, stability of the explored set, or reflection
invariance. The canonical ordered crossing exploration remains a separate
geometric obligation.
-/

set_option autoImplicit false
set_option warningAsError true

open Finset
open SquareIce.Environment.Torus.SixVertexBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace
noncomputable section
variable {N m k : ℕ}

private def belowStep (f : Fin (N+1) → Fin (m+1) → ℤ) (t : ℤ)
    (u v : Fin (N+1) × Fin (m+1)) : Prop :=
  CylinderFaceAdjacent u v ∧ f u.1 u.2 ≤ t ∧ f v.1 v.2 ≤ t

/-- The union of the sublevel components meeting the prescribed faces. -/
def cylinderLowerCluster (f : Fin (N+1) → Fin (m+1) → ℤ) (t : ℤ)
    (R : Finset (Fin (N+1) × Fin (m+1))) : Finset (Fin (N+1) × Fin (m+1)) := by
  classical
  exact univ.filter fun v => f v.1 v.2 ≤ t ∧
    ∃ r ∈ R, Relation.ReflTransGen (belowStep f t) r v

/-- The explored cluster together with all its adjacent faces. -/
def cylinderClosedLowerCluster (f : Fin (N+1) → Fin (m+1) → ℤ) (t : ℤ)
    (R : Finset (Fin (N+1) × Fin (m+1))) : Finset (Fin (N+1) × Fin (m+1)) := by
  classical
  exact univ.filter fun v => v ∈ cylinderLowerCluster f t R ∨
    ∃ u ∈ cylinderLowerCluster f t R,CylinderFaceAdjacent u v

private theorem mem_lower {f : Fin (N+1) → Fin (m+1) → ℤ} {t : ℤ}
    {R : Finset (Fin (N+1) × Fin (m+1))} {v : Fin (N+1) × Fin (m+1)} :
    v ∈ cylinderLowerCluster f t R ↔ f v.1 v.2 ≤ t ∧
      ∃ r ∈ R, Relation.ReflTransGen (belowStep f t) r v := by
  classical
  simp only [cylinderLowerCluster,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem mem_closed {f : Fin (N+1) → Fin (m+1) → ℤ} {t : ℤ}
    {R : Finset (Fin (N+1) × Fin (m+1))} {v : Fin (N+1) × Fin (m+1)} :
    v ∈ cylinderClosedLowerCluster f t R ↔ v ∈ cylinderLowerCluster f t R ∨
      ∃ u ∈ cylinderLowerCluster f t R,CylinderFaceAdjacent u v := by
  classical
  simp only [cylinderClosedLowerCluster,Finset.mem_filter,Finset.mem_univ,true_and]

theorem cylinderLowerCluster_root {f : Fin (N+1) → Fin (m+1) → ℤ} {t : ℤ}
    {R : Finset (Fin (N+1) × Fin (m+1))} {r : Fin (N+1) × Fin (m+1)}
    (hr : r ∈ R) (ht : f r.1 r.2 ≤ t) : r ∈ cylinderLowerCluster f t R :=
  mem_lower.mpr ⟨ht,r,hr,Relation.ReflTransGen.refl⟩

theorem cylinderLowerCluster_step {f : Fin (N+1) → Fin (m+1) → ℤ} {t : ℤ}
    {R : Finset (Fin (N+1) × Fin (m+1))} {u v : Fin (N+1) × Fin (m+1)}
    (hu : u ∈ cylinderLowerCluster f t R) (huv : CylinderFaceAdjacent u v)
    (hv : f v.1 v.2 ≤ t) : v ∈ cylinderLowerCluster f t R := by
  obtain ⟨hut,r,hr,hpath⟩ := mem_lower.mp hu
  exact mem_lower.mpr ⟨hv,r,hr,hpath.tail ⟨huv,hut,hv⟩⟩

theorem cylinderLowerCluster_subset_closed (f : Fin (N+1) → Fin (m+1) → ℤ) (t : ℤ)
    (R : Finset (Fin (N+1) × Fin (m+1))) :
    cylinderLowerCluster f t R ⊆ cylinderClosedLowerCluster f t R :=
  fun _ h => mem_closed.mpr (Or.inl h)

private theorem adjacent_mem_closed {f : Fin (N+1) → Fin (m+1) → ℤ} {t : ℤ}
    {R : Finset (Fin (N+1) × Fin (m+1))} {u v : Fin (N+1) × Fin (m+1)}
    (hu : u ∈ cylinderLowerCluster f t R) (huv : CylinderFaceAdjacent u v) :
    v ∈ cylinderClosedLowerCluster f t R := mem_closed.mpr (Or.inr ⟨u,hu,huv⟩)

theorem cylinderLowerCluster_eq_of_agree_closed
    {f g : Fin (N+1) → Fin (m+1) → ℤ} {t : ℤ} {R : Finset (Fin (N+1) × Fin (m+1))}
    (hR : ∀ r ∈ R,f r.1 r.2 ≤ t)
    (hagree : ∀ v ∈ cylinderClosedLowerCluster f t R,g v.1 v.2=f v.1 v.2) :
    cylinderLowerCluster g t R=cylinderLowerCluster f t R := by
  classical
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨hgval,r,hr,hpath⟩ := mem_lower.mp hv
    clear hv hgval
    induction hpath with
    | refl => exact cylinderLowerCluster_root hr (hR r hr)
    | @tail u v hpre hstep ih =>
      have hvclosed := adjacent_mem_closed ih hstep.1
      have hvlow : f v.1 v.2 ≤ t := by rw [←hagree v hvclosed];exact hstep.2.2
      exact cylinderLowerCluster_step ih hstep.1 hvlow
  · intro v hv
    obtain ⟨hvt,r,hr,hpath⟩ := mem_lower.mp hv
    have hwalk : Relation.ReflTransGen (belowStep g t) r v := by
      clear hv hvt
      induction hpath with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v hpre hstep ih =>
        have hu : u ∈ cylinderLowerCluster f t R := mem_lower.mpr ⟨hstep.2.1,r,hr,hpre⟩
        have hv : v ∈ cylinderLowerCluster f t R := mem_lower.mpr ⟨hstep.2.2,r,hr,hpre.tail hstep⟩
        apply ih.tail
        refine ⟨hstep.1,?_,?_⟩
        · rw [hagree u (cylinderLowerCluster_subset_closed f t R hu)]
          exact hstep.2.1
        · rw [hagree v (cylinderLowerCluster_subset_closed f t R hv)]
          exact hstep.2.2
    refine mem_lower.mpr ⟨?_,r,hr,hwalk⟩
    rw [hagree v (cylinderLowerCluster_subset_closed f t R (mem_lower.mpr ⟨hvt,r,hr,hpath⟩))]
    exact hvt

theorem cylinderClosedLowerCluster_eq_of_agree_closed
    {f g : Fin (N+1) → Fin (m+1) → ℤ} {t : ℤ} {R : Finset (Fin (N+1) × Fin (m+1))}
    (hR : ∀ r ∈ R,f r.1 r.2 ≤ t)
    (hagree : ∀ v ∈ cylinderClosedLowerCluster f t R,g v.1 v.2=f v.1 v.2) :
    cylinderClosedLowerCluster g t R=cylinderClosedLowerCluster f t R := by
  unfold cylinderClosedLowerCluster
  rw [cylinderLowerCluster_eq_of_agree_closed hR hagree]

theorem cylinderHeight_adjacent_unit {f : Fin (N+1) → Fin (m+1) → ℤ}
    (hf : IsCylinderHeight f) {u v : Fin (N+1) × Fin (m+1)} (huv : CylinderFaceAdjacent u v) :
    |f u.1 u.2-f v.1 v.2|=1 := by
  rcases huv with ⟨hrow,hcol | hcol⟩ | ⟨hcol,hrow | hrow⟩
  · rw [hrow,hcol]
    exact hf.1 v.1 v.2
  · rw [hrow,hcol,abs_sub_comm]
    exact hf.1 u.1 v.2
  · let j : Fin m := ⟨u.2.val,by have h := v.2.isLt;omega⟩
    have hu : u.2=j.castSucc := Fin.ext rfl
    have hv : v.2=j.succ := Fin.ext hrow.symm
    rw [hu,hv,hcol,abs_sub_comm]
    exact hf.2 v.1 j
  · let j : Fin m := ⟨v.2.val,by have h := u.2.isLt;omega⟩
    have hu : u.2=j.succ := Fin.ext hrow.symm
    have hv : v.2=j.castSucc := Fin.ext rfl
    rw [hu,hv,hcol]
    exact hf.2 v.1 j

theorem cylinderClosedLowerCluster_boundary_height
    {f : Fin (N+1) → Fin (m+1) → ℤ} (hf : IsCylinderHeight f) (t : ℤ)
    (R : Finset (Fin (N+1) × Fin (m+1))) {v : Fin (N+1) × Fin (m+1)}
    (hv : v ∈ cylinderClosedLowerCluster f t R) (hvnot : v ∉ cylinderLowerCluster f t R) :
    f v.1 v.2=t+1 := by
  obtain hv' | ⟨u,hu,huv⟩ := mem_closed.mp hv
  · exact (hvnot hv').elim
  have huval := (mem_lower.mp hu).1
  have hunit := cylinderHeight_adjacent_unit hf huv
  have hvgt : t < f v.1 v.2 := by
    by_contra h
    exact hvnot (cylinderLowerCluster_step hu huv (by omega))
  rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hunit with h | h <;> omega

theorem cylinderLowerCluster_height_le
    {f : Fin (N+1) → Fin (m+1) → ℤ} {t : ℤ}
    {R : Finset (Fin (N+1) × Fin (m+1))} {v : Fin (N+1) × Fin (m+1)}
    (hv : v ∈ cylinderLowerCluster f t R) : f v.1 v.2 ≤ t := (mem_lower.mp hv).1

theorem cylinderClosedLowerCluster_height_le
    {f : Fin (N+1) → Fin (m+1) → ℤ} (hf : IsCylinderHeight f) (t : ℤ)
    (R : Finset (Fin (N+1) × Fin (m+1))) {v : Fin (N+1) × Fin (m+1)}
    (hv : v ∈ cylinderClosedLowerCluster f t R) : f v.1 v.2 ≤ t+1 := by
  by_cases hvlow : v ∈ cylinderLowerCluster f t R
  · have h := cylinderLowerCluster_height_le hvlow
    omega
  · exact (cylinderClosedLowerCluster_boundary_height hf t R hv hvlow).le


theorem cylinderClosedLowerCluster_exterior_height
    {f : Fin (N+1) → Fin (m+1) → ℤ} (hf : IsCylinderHeight f) (t : ℤ)
    (R : Finset (Fin (N+1) × Fin (m+1))) {u v : Fin (N+1) × Fin (m+1)}
    (hu : u ∈ cylinderClosedLowerCluster f t R) (hv : v ∉ cylinderClosedLowerCluster f t R)
    (huv : CylinderFaceAdjacent u v) : f u.1 u.2=t+1 := by
  apply cylinderClosedLowerCluster_boundary_height hf t R hu
  intro hu'
  exact hv (adjacent_mem_closed hu' huv)

/-- The exact finite ensemble after observing the explored domain and its heights. -/
def cylinderClusterRevelation (N m k : ℕ) (ξ : Fin (N+1) → Fin (m+1) → ℤ) (t : ℤ)
    (R : Finset (Fin (N+1) × Fin (m+1))) : Finset (Fin (N+1) → Fin (m+1) → ℤ) := by
  classical
  exact (cylinderHeightFinset N m k 0).filter fun f =>
    cylinderLowerCluster f t R=cylinderLowerCluster ξ t R ∧
      ∀ v ∈ cylinderLowerCluster ξ t R,f v.1 v.2=ξ v.1 v.2

theorem cylinderClusterRevelation_nonempty
    {ξ : Fin (N+1) → Fin (m+1) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N m k 0)
    (t : ℤ) (R : Finset (Fin (N+1) × Fin (m+1))) :
    (cylinderClusterRevelation N m k ξ t R).Nonempty := by
  classical
  exact ⟨ξ,Finset.mem_filter.mpr ⟨hξ,rfl,fun _ _ => rfl⟩⟩

theorem cylinderClusterRevelation_eq_conditioned (hhalf : 2*k=N+1)
    {ξ : Fin (N+1) → Fin (m+1) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N m k 0)
    (t : ℤ) (R : Finset (Fin (N+1) × Fin (m+1)))
    (hR : ∀ r ∈ R,ξ r.1 r.2 ≤ t) :
    cylinderClusterRevelation N m k ξ t R =
      conditionedCylinderHeights N m k 0 (cylinderClosedLowerCluster ξ t R)ᶜ ξ := by
  classical
  ext f
  simp only [Finset.mem_filter,conditionedCylinderHeights,cylinderClusterRevelation]
  constructor
  · rintro ⟨hf,hcluster,hag⟩
    have hunitf := ((mem_cylinderHeightFinset_iff hhalf 0).mp hf).2
    have hunitξ := ((mem_cylinderHeightFinset_iff hhalf 0).mp hξ).2
    have hclosed : cylinderClosedLowerCluster f t R=cylinderClosedLowerCluster ξ t R := by
      unfold cylinderClosedLowerCluster
      rw [hcluster]
    refine ⟨hf,fun v hv => ?_⟩
    have hvclosed : v ∈ cylinderClosedLowerCluster ξ t R := by
      simpa only [Finset.mem_compl,not_not] using hv
    by_cases hvlower : v ∈ cylinderLowerCluster ξ t R
    · exact hag v hvlower
    · rw [cylinderClosedLowerCluster_boundary_height hunitξ t R hvclosed hvlower]
      apply cylinderClosedLowerCluster_boundary_height hunitf t R
      · rwa [hclosed]
      · rwa [hcluster]
  · rintro ⟨hf,hag⟩
    have hag' : ∀ v ∈ cylinderClosedLowerCluster ξ t R,f v.1 v.2=ξ v.1 v.2 := by
      intro v hv
      apply hag v
      simpa only [Finset.mem_compl,not_not] using hv
    exact ⟨hf,cylinderLowerCluster_eq_of_agree_closed hR hag',
      fun v hv => hag' v (cylinderLowerCluster_subset_closed ξ t R hv)⟩

/-- Reflect the unrevealed heights and retain all explored heights. -/
def cylinderClusterReflection (ξ : Fin (N+1) → Fin (m+1) → ℤ) (t : ℤ)
    (R : Finset (Fin (N+1) × Fin (m+1)))
    (f : Fin (N+1) → Fin (m+1) → ℤ) : Fin (N+1) → Fin (m+1) → ℤ := by
  classical
  exact fun i j => if (i,j) ∈ cylinderClosedLowerCluster ξ t R then f i j
    else 2*(t+1)-f i j

theorem cylinderClusterReflection_involutive
    (ξ : Fin (N+1) → Fin (m+1) → ℤ) (t : ℤ)
    (R : Finset (Fin (N+1) × Fin (m+1))) :
    Function.Involutive (cylinderClusterReflection ξ t R) := by
  classical
  intro f
  funext i j
  simp only [cylinderClusterReflection]
  split <;> omega

private theorem cluster_adjacent_symm {u v : Fin (N+1) × Fin (m+1)}
    (h : CylinderFaceAdjacent u v) : CylinderFaceAdjacent v u := by
  rcases h with ⟨hrow,hcol⟩ | ⟨hcol,hrow⟩
  · exact Or.inl ⟨hrow.symm,hcol.symm⟩
  · exact Or.inr ⟨hcol.symm,hrow.symm⟩

private theorem clusterReflection_isCylinderHeight
    {ξ f : Fin (N+1) → Fin (m+1) → ℤ}
    (hξ : IsCylinderHeight ξ) (hf : IsCylinderHeight f) (t : ℤ)
    (R : Finset (Fin (N+1) × Fin (m+1)))
    (hag : ∀ v ∈ cylinderClosedLowerCluster ξ t R,f v.1 v.2=ξ v.1 v.2) :
    IsCylinderHeight (cylinderClusterReflection ξ t R f) := by
  classical
  have hedge {u v : Fin (N+1) × Fin (m+1)} (huv : CylinderFaceAdjacent u v) :
      |cylinderClusterReflection ξ t R f u.1 u.2-
        cylinderClusterReflection ξ t R f v.1 v.2|=1 := by
    have hunit := cylinderHeight_adjacent_unit hf huv
    by_cases hu : u ∈ cylinderClosedLowerCluster ξ t R <;>
      by_cases hv : v ∈ cylinderClosedLowerCluster ξ t R
    · simpa only [cylinderClusterReflection,if_pos hu,if_pos hv] using hunit
    · have hq : f u.1 u.2=t+1 :=
        (hag u hu).trans (cylinderClosedLowerCluster_exterior_height hξ t R hu hv huv)
      simp only [cylinderClusterReflection,if_pos hu,if_neg hv,hq] at *
      rw [show t+1-(2*(t+1)-f v.1 v.2)=-(t+1-f v.1 v.2) by ring,abs_neg]
      exact hunit
    · have hq : f v.1 v.2=t+1 :=
        (hag v hv).trans (cylinderClosedLowerCluster_exterior_height hξ t R hv hu
          (cluster_adjacent_symm huv))
      simp only [cylinderClusterReflection,if_neg hu,if_pos hv,hq] at *
      rw [show 2*(t+1)-f u.1 u.2-(t+1)=-(f u.1 u.2-(t+1)) by ring,abs_neg]
      exact hunit
    · simp only [cylinderClusterReflection,if_neg hu,if_neg hv]
      rw [show 2*(t+1)-f u.1 u.2-(2*(t+1)-f v.1 v.2)=-(f u.1 u.2-f v.1 v.2) by ring,abs_neg]
      exact hunit
  constructor
  · intro i j
    exact hedge (u := (nxt i,j)) (v := (i,j)) (Or.inl ⟨rfl,Or.inl rfl⟩)
  · intro i j
    exact hedge (u := (i,j.succ)) (v := (i,j.castSucc)) (Or.inr ⟨rfl,Or.inr rfl⟩)

theorem cylinderClusterReflection_mem_of_root_or_zero (hhalf : 2*k=N+1)
    {ξ f : Fin (N+1) → Fin (m+1) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N m k 0)
    (t : ℤ) (R : Finset (Fin (N+1) × Fin (m+1)))
    (hR : ∀ r ∈ R,ξ r.1 r.2 ≤ t)
    (hroot : (0,0) ∈ cylinderClosedLowerCluster ξ t R ∨ t+1=0)
    (hf : f ∈ cylinderClusterRevelation N m k ξ t R) :
    cylinderClusterReflection ξ t R f ∈ cylinderClusterRevelation N m k ξ t R := by
  classical
  rw [cylinderClusterRevelation_eq_conditioned hhalf hξ t R hR] at hf ⊢
  obtain ⟨hfh,hag⟩ := Finset.mem_filter.mp hf
  have hag' : ∀ v ∈ cylinderClosedLowerCluster ξ t R,f v.1 v.2=ξ v.1 v.2 := by
    intro v hv
    apply hag v
    simpa only [Finset.mem_compl,not_not] using hv
  obtain ⟨hf0,hunitf⟩ := (mem_cylinderHeightFinset_iff hhalf 0).mp hfh
  have hunitξ := ((mem_cylinderHeightFinset_iff hhalf 0).mp hξ).2
  refine Finset.mem_filter.mpr ⟨(mem_cylinderHeightFinset_iff hhalf 0).mpr ⟨?_,?_⟩,?_⟩
  · rcases hroot with hroot | hzero
    · simpa only [cylinderClusterReflection,if_pos hroot] using hf0
    · simp only [cylinderClusterReflection, hzero, hf0, mul_zero, sub_zero]
      split <;> rfl
  · exact clusterReflection_isCylinderHeight hunitξ hunitf t R hag'
  · intro v hv
    have hvC : v ∈ cylinderClosedLowerCluster ξ t R := by
      simpa only [Finset.mem_compl,not_not] using hv
    simpa only [cylinderClusterReflection,if_pos hvC] using hag' v hvC

theorem cylinderClusterReflection_mem (hhalf : 2*k=N+1)
    {ξ f : Fin (N+1) → Fin (m+1) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N m k 0)
    (t : ℤ) (R : Finset (Fin (N+1) × Fin (m+1)))
    (hR : ∀ r ∈ R,ξ r.1 r.2 ≤ t)
    (hroot : (0,0) ∈ cylinderClosedLowerCluster ξ t R)
    (hf : f ∈ cylinderClusterRevelation N m k ξ t R) :
    cylinderClusterReflection ξ t R f ∈ cylinderClusterRevelation N m k ξ t R :=
  cylinderClusterReflection_mem_of_root_or_zero hhalf hξ t R hR (Or.inl hroot) hf

/-- The actual conditional ensemble is invariant under reflection off the
constant explored boundary. -/
def cylinderClusterReflectionEquiv (hhalf : 2*k=N+1)
    {ξ : Fin (N+1) → Fin (m+1) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N m k 0)
    (t : ℤ) (R : Finset (Fin (N+1) × Fin (m+1)))
    (hR : ∀ r ∈ R,ξ r.1 r.2 ≤ t)
    (hroot : (0,0) ∈ cylinderClosedLowerCluster ξ t R) :
    cylinderClusterRevelation N m k ξ t R ≃ cylinderClusterRevelation N m k ξ t R where
  toFun f := ⟨cylinderClusterReflection ξ t R f.1,
    cylinderClusterReflection_mem hhalf hξ t R hR hroot f.2⟩
  invFun f := ⟨cylinderClusterReflection ξ t R f.1,
    cylinderClusterReflection_mem hhalf hξ t R hR hroot f.2⟩
  left_inv f := Subtype.ext (cylinderClusterReflection_involutive ξ t R f.1)
  right_inv f := Subtype.ext (cylinderClusterReflection_involutive ξ t R f.1)


theorem cylinderClusterRevelation_sum_reflection (hhalf : 2*k=N+1)
    {ξ : Fin (N+1) → Fin (m+1) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N m k 0)
    (t : ℤ) (R : Finset (Fin (N+1) × Fin (m+1)))
    (hR : ∀ r ∈ R,ξ r.1 r.2 ≤ t)
    (hroot : (0,0) ∈ cylinderClosedLowerCluster ξ t R)
    (F : (Fin (N+1) → Fin (m+1) → ℤ) → ℝ) :
    (∑ f ∈ cylinderClusterRevelation N m k ξ t R,F (cylinderClusterReflection ξ t R f))=
      ∑ f ∈ cylinderClusterRevelation N m k ξ t R,F f := by
  classical
  have h := (cylinderClusterReflectionEquiv hhalf hξ t R hR hroot).sum_comp (fun f => F f.1)
  change (∑ f : cylinderClusterRevelation N m k ξ t R,F (cylinderClusterReflection ξ t R f.1))=
    ∑ f : cylinderClusterRevelation N m k ξ t R,F f.1 at h
  rw [Finset.sum_coe_sort (cylinderClusterRevelation N m k ξ t R)
    (fun f => F (cylinderClusterReflection ξ t R f)),
    Finset.sum_coe_sort (cylinderClusterRevelation N m k ξ t R) F] at h
  exact h


end
end SquareIce.Environment.Torus.SixVertexRowTrace
