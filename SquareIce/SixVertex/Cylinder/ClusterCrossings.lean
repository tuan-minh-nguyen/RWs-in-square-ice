import SquareIce.SixVertex.Cylinder.ClusterRevelation
import SquareIce.SixVertex.Cylinder.RootedLevels

/-!
# Cylinder crossings under the root-cluster reflection

We prove that constant-height walks from the prescribed faces remain in the
revealed sublevel components. We reflect high crossings outside the closed
explored set and compare their actual conditional counts. We then compute the
explored set from each input height and prove that the resulting map is an
involution of the entire balanced height ensemble. Through the height/arrow
bijection, this is a permutation of actual ice configurations. It preserves a
rooted zero crossing and constructs the crossing at the reflected height.

Source: Duminil-Copin, Karrila, Manolescu and Oulamara,
DOI 10.4171/JEMS/1436, Section 4.1. We construct the intermediate crossings
in `SquareIce.SixVertex.Cylinder.IntermediateLevels` and extend them to an
alternating family in `SquareIce.SixVertex.Cylinder.AlternatingCrossings`.
-/

set_option autoImplicit false
set_option warningAsError true

open Finset
open SquareIce.Environment.Torus.SixVertexBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace
open CylinderHalfEdge
open scoped Classical
noncomputable section
variable {N m k : ℕ}

private theorem meet_lowerCluster_step
    {f : Fin (N+1) → Fin (m+2) → ℤ} (hf : IsCylinderHeight f) {t H : ℤ}
    {R : Finset (Fin (N+1) × Fin (m+2))} {u v : Fin (N+1) × Fin (m+2)}
    (hu : u ∈ cylinderLowerCluster f t R) (huH : f u.1 u.2=H)
    (hvH : f v.1 v.2=H) (ht : H+1 ≤ t) (hadj : meetAtVertex u v) :
    v ∈ cylinderLowerCluster f t R := by
  let w := (v.1,u.2)
  have hw : w ∈ cylinderLowerCluster f t R := by
    rcases hadj.1 with hcol | hcol | hcol
    · have hwu : w=u := Prod.ext hcol.symm rfl
      rwa [hwu]
    · have huwadj : CylinderFaceAdjacent u w := Or.inl ⟨rfl,Or.inr hcol.symm⟩
      apply cylinderLowerCluster_step hu huwadj
      have hunit := cylinderHeight_adjacent_unit hf huwadj
      rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hunit with h | h <;> omega
    · have huwadj : CylinderFaceAdjacent u w := Or.inl ⟨rfl,Or.inl hcol.symm⟩
      apply cylinderLowerCluster_step hu huwadj
      have hunit := cylinderHeight_adjacent_unit hf huwadj
      rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hunit with h | h <;> omega
  by_cases hrow : u.2=v.2
  · have hwv : w=v := Prod.ext rfl hrow
    rwa [hwv] at hw
  · have hrow' : u.2.val+1=v.2.val ∨ v.2.val+1=u.2.val := by
      have hne : u.2.val≠v.2.val := fun h => hrow (Fin.ext h)
      obtain ⟨_,h1,h2⟩ := hadj
      omega
    exact cylinderLowerCluster_step hw (Or.inr ⟨rfl,hrow'⟩) (by omega)

theorem cylinderLowerCluster_constant_walk
    {f : Fin (N+1) → Fin (m+2) → ℤ} (hf : IsCylinderHeight f) {t H : ℤ}
    (ht : H+1 ≤ t) (R : Finset (Fin (N+1) × Fin (m+2)))
    {n : ℕ} (v : Fin (n+1) → Fin (N+1) × Fin (m+2)) (hr : v 0 ∈ R)
    (hlevel : ∀ i,f (v i).1 (v i).2=H)
    (hwalk : ∀ i : Fin n,meetAtVertex (v i.castSucc) (v i.succ)) :
    ∀ i,v i ∈ cylinderLowerCluster f t R := by
  intro i
  induction i using Fin.induction with
  | zero => exact cylinderLowerCluster_root hr (by rw [hlevel];omega)
  | succ i ih => exact meet_lowerCluster_step hf ih (hlevel _) (hlevel _) ht (hwalk i)

/-- Constant-height walks from prescribed faces are fully observed once the
threshold exceeds their height by at least one. -/
theorem rootedVerticalLevelCrossing_of_cluster_revelation
    {ξ f : Fin (N+1) → Fin (m+2) → ℤ} (hξ : IsCylinderHeight ξ) {t H : ℤ}
    (ht : H+1 ≤ t) (R : Finset (Fin (N+1) × Fin (m+2)))
    (r : Fin (N+1)) (hr : (r,0) ∈ R)
    (hf : f ∈ cylinderClusterRevelation N (m+1) k ξ t R)
    (hcross : HasRootedVerticalLevelCrossing ξ r H) :
    HasRootedVerticalLevelCrossing f r H := by
  classical
  obtain ⟨_,_,hag⟩ := Finset.mem_filter.mp hf
  obtain ⟨n,v,hstart,hend,hlevel,hwalk⟩ := hcross
  have hcontained := cylinderLowerCluster_constant_walk hξ ht R v (by rwa [hstart]) hlevel hwalk
  refine ⟨n,v,hstart,hend,?_,hwalk⟩
  intro i
  exact (hag (v i) (hcontained i)).trans (hlevel i)

private theorem cluster_revelation_agree_closed (hhalf : 2*k=N+1)
    {ξ f : Fin (N+1) → Fin (m+1) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N m k 0)
    (t : ℤ) (R : Finset (Fin (N+1) × Fin (m+1)))
    (hR : ∀ r ∈ R,ξ r.1 r.2 ≤ t)
    (hf : f ∈ cylinderClusterRevelation N m k ξ t R) :
    ∀ v ∈ cylinderClosedLowerCluster ξ t R,f v.1 v.2=ξ v.1 v.2 := by
  classical
  rw [cylinderClusterRevelation_eq_conditioned hhalf hξ t R hR] at hf
  intro v hv
  apply (Finset.mem_filter.mp hf).2 v
  simpa only [Finset.mem_compl,not_not] using hv

/-- Crossings at the reflection height are fixed face by face. -/
theorem cylinderClusterReflection_midlevel_crossing
    (ξ f : Fin (N+1) → Fin (m+2) → ℤ) (t : ℤ)
    (R : Finset (Fin (N+1) × Fin (m+2)))
    (hcross : HasVerticalLevelCrossing f (t+1)) :
    HasVerticalLevelCrossing (cylinderClusterReflection ξ t R f) (t+1) := by
  classical
  obtain ⟨n,v,hstart,hend,hlevel,hwalk⟩ := hcross
  refine ⟨n,v,hstart,hend,?_,hwalk⟩
  intro i
  simp only [cylinderClusterReflection,hlevel i]
  split <;> omega

/-- A crossing above the explored boundary is reflected into a crossing at
the reflected height, with the same faces. -/
theorem cylinderClusterReflection_verticalLevelCrossing (hhalf : 2*k=N+1)
    {ξ f : Fin (N+1) → Fin (m+2) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N (m+1) k 0)
    (t : ℤ) (R : Finset (Fin (N+1) × Fin (m+2)))
    (hR : ∀ r ∈ R,ξ r.1 r.2 ≤ t) {H : ℤ} (hH : t+1 < H)
    (hf : f ∈ cylinderClusterRevelation N (m+1) k ξ t R)
    (hcross : HasVerticalLevelCrossing f H) :
    HasVerticalLevelCrossing (cylinderClusterReflection ξ t R f) (2*(t+1)-H) := by
  classical
  have hag := cluster_revelation_agree_closed hhalf hξ t R hR hf
  have hunit := ((mem_cylinderHeightFinset_iff hhalf 0).mp hξ).2
  obtain ⟨n,v,hstart,hend,hlevel,hwalk⟩ := hcross
  refine ⟨n,v,hstart,hend,?_,hwalk⟩
  intro i
  have hv : v i ∉ cylinderClosedLowerCluster ξ t R := by
    intro hv
    have hbound := cylinderClosedLowerCluster_height_le hunit t R hv
    rw [←hag (v i) hv,hlevel i] at hbound
    omega
  simp only [cylinderClusterReflection,if_neg hv,hlevel i]

/-- The actual conditional high-crossing count is at most the reflected
low-crossing count. No conditional law or invariance premise is needed. -/
theorem cylinderClusterRevelation_verticalLevelCrossing_card (hhalf : 2*k=N+1)
    {ξ : Fin (N+1) → Fin (m+2) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N (m+1) k 0)
    (t : ℤ) (R : Finset (Fin (N+1) × Fin (m+2)))
    (hR : ∀ r ∈ R,ξ r.1 r.2 ≤ t)
    (hroot : (0,0) ∈ cylinderClosedLowerCluster ξ t R) {H : ℤ} (hH : t+1 < H) :
    ((cylinderClusterRevelation N (m+1) k ξ t R).filter
      (fun f => HasVerticalLevelCrossing f H)).card ≤
    ((cylinderClusterRevelation N (m+1) k ξ t R).filter
      (fun f => HasVerticalLevelCrossing f (2*(t+1)-H))).card := by
  classical
  apply Finset.card_le_card_of_injOn (cylinderClusterReflection ξ t R)
  · intro f hf
    obtain ⟨hf,hcross⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨cylinderClusterReflection_mem hhalf hξ t R hR hroot hf,
      cylinderClusterReflection_verticalLevelCrossing hhalf hξ t R hR hH hf hcross⟩
  · intro f _ g _ heq
    exact (cylinderClusterReflection_involutive ξ t R).injective heq


/-- Reflect outside the closed low-height component of the root. The
explored set is computed from the input height itself. -/
def cylinderRootClusterReflection (t : ℤ) (f : Fin (N+1) → Fin (m+1) → ℤ) :
    Fin (N+1) → Fin (m+1) → ℤ :=
  cylinderClusterReflection f t {(0,0)} f

theorem cylinderRootClusterReflection_mem_revelation (hhalf : 2*k=N+1)
    {f : Fin (N+1) → Fin (m+1) → ℤ} (hf : f ∈ cylinderHeightFinset N m k 0)
    (t : ℤ) (ht : 0 ≤ t) :
    cylinderRootClusterReflection t f ∈ cylinderClusterRevelation N m k f t {(0,0)} := by
  classical
  have hf0 := ((mem_cylinderHeightFinset_iff hhalf 0).mp hf).1
  have hR : ∀ r ∈ ({(0,0)} : Finset (Fin (N+1) × Fin (m+1))),f r.1 r.2 ≤ t := by
    intro r hr
    have hr' : r=(0,0) := Finset.mem_singleton.mp hr
    subst r
    simpa only [hf0] using ht
  have hroot := cylinderLowerCluster_subset_closed f t {(0,0)}
    (cylinderLowerCluster_root (Finset.mem_singleton_self _) (by simpa only [hf0] using ht))
  apply cylinderClusterReflection_mem hhalf hf t {(0,0)} hR hroot
  exact Finset.mem_filter.mpr ⟨hf,rfl,fun _ _ => rfl⟩

theorem cylinderRootClusterReflection_mem (hhalf : 2*k=N+1)
    {f : Fin (N+1) → Fin (m+1) → ℤ} (hf : f ∈ cylinderHeightFinset N m k 0)
    (t : ℤ) (ht : 0 ≤ t) :
    cylinderRootClusterReflection t f ∈ cylinderHeightFinset N m k 0 :=
  (Finset.mem_filter.mp (cylinderRootClusterReflection_mem_revelation hhalf hf t ht)).1

theorem cylinderRootClusterReflection_involutive (hhalf : 2*k=N+1)
    {f : Fin (N+1) → Fin (m+1) → ℤ} (hf : f ∈ cylinderHeightFinset N m k 0)
    (t : ℤ) (ht : 0 ≤ t) :
    cylinderRootClusterReflection t (cylinderRootClusterReflection t f)=f := by
  classical
  have hmem := cylinderRootClusterReflection_mem_revelation hhalf hf t ht
  have hcluster := (Finset.mem_filter.mp hmem).2.1
  have hclosed : cylinderClosedLowerCluster (cylinderRootClusterReflection t f) t {(0,0)}=
      cylinderClosedLowerCluster f t {(0,0)} := by
    unfold cylinderClosedLowerCluster
    rw [hcluster]
  have hswap : cylinderClusterReflection (cylinderRootClusterReflection t f) t {(0,0)}=
      cylinderClusterReflection f t {(0,0)} := by
    funext g i j
    simp only [cylinderClusterReflection,hclosed]
  change cylinderClusterReflection (cylinderRootClusterReflection t f) t {(0,0)}
    (cylinderRootClusterReflection t f)=f
  rw [hswap]
  exact cylinderClusterReflection_involutive f t {(0,0)} f

/-- A permutation of the actual balanced cylinder height ensemble. -/
def cylinderRootClusterReflectionEquiv (hhalf : 2*k=N+1) (t : ℤ) (ht : 0 ≤ t) :
    cylinderHeightFinset N m k 0 ≃ cylinderHeightFinset N m k 0 where
  toFun f := ⟨cylinderRootClusterReflection t f.1,cylinderRootClusterReflection_mem hhalf f.2 t ht⟩
  invFun f := ⟨cylinderRootClusterReflection t f.1,cylinderRootClusterReflection_mem hhalf f.2 t ht⟩
  left_inv f := Subtype.ext (cylinderRootClusterReflection_involutive hhalf f.2 t ht)
  right_inv f := Subtype.ext (cylinderRootClusterReflection_involutive hhalf f.2 t ht)

/-- Reflection of the actual root cluster preserves the rooted zero crossing
and changes a crossing above `t+1` into one at height `2*(t+1)-H`. -/
theorem cylinderRootClusterReflection_rooted_levels (hhalf : 2*k=N+1)
    {f : Fin (N+1) → Fin (m+2) → ℤ} (hf : f ∈ cylinderHeightFinset N (m+1) k 0)
    (t : ℤ) (ht : 1 ≤ t) {H : ℤ} (hH : t+1 < H)
    (hlevels : HasRootedVerticalLevelCrossing f 0 0 ∧ HasVerticalLevelCrossing f H) :
    HasRootedVerticalLevelCrossing (cylinderRootClusterReflection t f) 0 0 ∧
      HasVerticalLevelCrossing (cylinderRootClusterReflection t f) (2*(t+1)-H) := by
  classical
  have hg := cylinderRootClusterReflection_mem_revelation hhalf hf t (by omega)
  have hfunit := ((mem_cylinderHeightFinset_iff hhalf 0).mp hf).2
  have hf0 := ((mem_cylinderHeightFinset_iff hhalf 0).mp hf).1
  have hR : ∀ r ∈ ({(0,0)} : Finset (Fin (N+1) × Fin (m+2))),f r.1 r.2 ≤ t := by
    intro r hr
    have hr' : r=(0,0) := Finset.mem_singleton.mp hr
    subst r
    rw [hf0]
    omega
  constructor
  · exact rootedVerticalLevelCrossing_of_cluster_revelation hfunit ht {(0,0)} 0
      (Finset.mem_singleton_self _) hg hlevels.1
  · exact cylinderClusterReflection_verticalLevelCrossing hhalf hf t {(0,0)} hR hH
      (Finset.mem_filter.mpr ⟨hf,rfl,fun _ _ => rfl⟩) hlevels.2


/-- The same permutation expressed on actual ice configurations. -/
def cylinderRootClusterReflectionConfigEquiv (hhalf : 2*k=N+1) (t : ℤ) (ht : 0 ≤ t) :
    {ω : CylinderSectorConfig (N+1) m k // ω.IceRule} ≃
      {ω : CylinderSectorConfig (N+1) m k // ω.IceRule} :=
  (cylinderHeightEquiv hhalf 0).trans
    ((cylinderRootClusterReflectionEquiv hhalf t ht).trans (cylinderHeightEquiv hhalf 0).symm)

theorem cylinderRootClusterReflectionConfigEquiv_height (hhalf : 2*k=N+1)
    (t : ℤ) (ht : 0 ≤ t) (ω : {ω : CylinderSectorConfig (N+1) m k // ω.IceRule}) :
    (cylinderRootClusterReflectionConfigEquiv hhalf t ht ω).1.heightFunction=
      cylinderRootClusterReflection t ω.1.heightFunction := by
  let e := cylinderHeightEquiv (m := m) hhalf 0
  have h := congrArg Subtype.val (e.apply_symm_apply
    (cylinderRootClusterReflectionEquiv hhalf t ht (e ω)))
  change (e (cylinderRootClusterReflectionConfigEquiv hhalf t ht ω)).1=
    cylinderRootClusterReflection t (e ω).1 at h
  have he (η : {ω : CylinderSectorConfig (N+1) m k // ω.IceRule}) :
      (e η).1=η.1.heightFunction := by
    funext i j
    exact zero_add _
  simpa only [he] using h

/-- An unconditioned inequality on actual ice configurations. Both the
rooted zero crossing and the reflected additional crossing are constructed. -/
theorem card_cylinder_rooted_reflected_levels (hhalf : 2*k=N+1)
    (t : ℤ) (ht : 1 ≤ t) {H : ℤ} (hH : t+1 < H) :
    Nat.card {ω : CylinderSectorConfig (N+1) (m+1) k // ω.IceRule ∧
      HasRootedVerticalLevelCrossing ω.heightFunction 0 0 ∧
        HasVerticalLevelCrossing ω.heightFunction H} ≤
    Nat.card {ω : CylinderSectorConfig (N+1) (m+1) k // ω.IceRule ∧
      HasRootedVerticalLevelCrossing ω.heightFunction 0 0 ∧
        HasVerticalLevelCrossing ω.heightFunction (2*(t+1)-H)} := by
  classical
  let A := {ω : CylinderSectorConfig (N+1) (m+1) k // ω.IceRule ∧
    HasRootedVerticalLevelCrossing ω.heightFunction 0 0 ∧ HasVerticalLevelCrossing ω.heightFunction H}
  let B := {ω : CylinderSectorConfig (N+1) (m+1) k // ω.IceRule ∧
    HasRootedVerticalLevelCrossing ω.heightFunction 0 0 ∧
      HasVerticalLevelCrossing ω.heightFunction (2*(t+1)-H)}
  let e := cylinderRootClusterReflectionConfigEquiv (m := m+1) hhalf t (by omega)
  have hmem (ω : {ω : CylinderSectorConfig (N+1) (m+1) k // ω.IceRule}) :
      ω.1.heightFunction ∈ cylinderHeightFinset N (m+1) k 0 :=
    Finset.mem_image.mpr ⟨ω,Finset.mem_univ _,by funext i j;exact zero_add _⟩
  let g : A → B := fun ω =>
    ⟨(e ⟨ω.1,ω.2.1⟩).1,(e ⟨ω.1,ω.2.1⟩).2,by
      rw [cylinderRootClusterReflectionConfigEquiv_height]
      exact cylinderRootClusterReflection_rooted_levels hhalf (hmem ⟨ω.1,ω.2.1⟩) t ht hH ω.2.2⟩
  apply Nat.card_le_card_of_injective g
  intro ω χ heq
  have hval := congrArg (fun x : B => x.1) heq
  change (e ⟨ω.1,ω.2.1⟩).1=(e ⟨χ.1,χ.2.1⟩).1 at hval
  have hvalid := e.injective (Subtype.ext hval)
  exact Subtype.ext (congrArg
    (fun η : {ω : CylinderSectorConfig (N+1) (m+1) k // ω.IceRule} => η.1) hvalid)


end
end SquareIce.Environment.Torus.SixVertexRowTrace
