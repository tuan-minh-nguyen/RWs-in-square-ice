import SquareIce.SixVertexCylinderClusterCrossings

set_option autoImplicit false
set_option warningAsError true

open Finset
open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexRowTrace
open SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge
open scoped BigOperators Classical

private theorem actual_height_mem {N m k : ℕ}
    (ω : {ω : CylinderSectorConfig (N+1) m k // ω.IceRule}) :
    ω.1.heightFunction ∈ cylinderHeightFinset N m k 0 :=
  Finset.mem_image.mpr ⟨ω,Finset.mem_univ _,by funext i j;exact zero_add _⟩

private theorem actual_root_conditions {N m k : ℕ} (hhalf : 2*k=N+1)
    (ω : {ω : CylinderSectorConfig (N+1) m k // ω.IceRule}) (t : ℤ) (ht : 0 ≤ t) :
    (∀ r ∈ ({(0,0)} : Finset (Fin (N+1) × Fin (m+1))),ω.1.heightFunction r.1 r.2 ≤ t) ∧
      (0,0) ∈ cylinderClosedLowerCluster ω.1.heightFunction t {(0,0)} := by
  classical
  have h0 := ((mem_cylinderHeightFinset_iff hhalf 0).mp (actual_height_mem ω)).1
  constructor
  · intro r hr
    have hr' : r=(0,0) := Finset.mem_singleton.mp hr
    subst r
    simpa only [h0] using ht
  · apply cylinderLowerCluster_subset_closed
    exact cylinderLowerCluster_root (Finset.mem_singleton_self _) (by simpa only [h0] using ht)

example {N m k : ℕ} (hhalf : 2*k=N+1)
    (ω : {ω : CylinderSectorConfig (N+1) m k // ω.IceRule}) (t : ℤ) (ht : 0 ≤ t) :
    cylinderClusterRevelation N m k ω.1.heightFunction t {(0,0)}=
      conditionedCylinderHeights N m k 0
        (cylinderClosedLowerCluster ω.1.heightFunction t {(0,0)})ᶜ ω.1.heightFunction :=
  cylinderClusterRevelation_eq_conditioned hhalf (actual_height_mem ω) t {(0,0)}
    (actual_root_conditions hhalf ω t ht).1

example {N m k : ℕ} (ω : {ω : CylinderSectorConfig (N+1) m k // ω.IceRule})
    (t : ℤ) (R : Finset (Fin (N+1) × Fin (m+1))) :
    0 < (cylinderClusterRevelation N m k ω.1.heightFunction t R).card :=
  Finset.card_pos.mpr (cylinderClusterRevelation_nonempty (actual_height_mem ω) t R)

example {N m k : ℕ} (hhalf : 2*k=N+1)
    (ω : {ω : CylinderSectorConfig (N+1) m k // ω.IceRule}) (t : ℤ) (ht : 0 ≤ t)
    (F : (Fin (N+1) → Fin (m+1) → ℤ) → ℝ) :
    (∑ f ∈ cylinderClusterRevelation N m k ω.1.heightFunction t {(0,0)},
      F (cylinderClusterReflection ω.1.heightFunction t {(0,0)} f))=
    ∑ f ∈ cylinderClusterRevelation N m k ω.1.heightFunction t {(0,0)},F f :=
  cylinderClusterRevelation_sum_reflection hhalf (actual_height_mem ω) t {(0,0)}
    (actual_root_conditions hhalf ω t ht).1 (actual_root_conditions hhalf ω t ht).2 F

example {N m k : ℕ} (hhalf : 2*k=N+1)
    (ω : {ω : CylinderSectorConfig (N+1) m k // ω.IceRule}) (t : ℤ) (ht : 0 ≤ t) :
    cylinderRootClusterReflection t (cylinderRootClusterReflection t ω.1.heightFunction)=
      ω.1.heightFunction :=
  cylinderRootClusterReflection_involutive hhalf (actual_height_mem ω) t ht

example {N m k : ℕ} (hhalf : 2*k=N+1) (t : ℤ) (ht : 0 ≤ t)
    (ω : {ω : CylinderSectorConfig (N+1) m k // ω.IceRule}) :
    (cylinderRootClusterReflectionConfigEquiv hhalf t ht ω).1.heightFunction=
      cylinderClusterReflection ω.1.heightFunction t {(0,0)} ω.1.heightFunction :=
  cylinderRootClusterReflectionConfigEquiv_height hhalf t ht ω

example {N m k : ℕ} (hhalf : 2*k=N+1) (t : ℤ) (ht : 1 ≤ t) {H : ℤ} (hH : t+1 < H) :
    Nat.card {ω : CylinderSectorConfig (N+1) (m+1) k // ω.IceRule ∧
      HasRootedVerticalLevelCrossing ω.heightFunction 0 0 ∧
        HasVerticalLevelCrossing ω.heightFunction H} ≤
    Nat.card {ω : CylinderSectorConfig (N+1) (m+1) k // ω.IceRule ∧
      HasRootedVerticalLevelCrossing ω.heightFunction 0 0 ∧
        HasVerticalLevelCrossing ω.heightFunction (2*(t+1)-H)} :=
  card_cylinder_rooted_reflected_levels hhalf t ht hH

example {N m k : ℕ} (hhalf : 2*k=N+1)
    (ω : {ω : CylinderSectorConfig (N+1) (m+1) k // ω.IceRule})
    (t : ℤ) (ht : 0 ≤ t) {H : ℤ} (hH : t+1 < H) :
    let S := cylinderClusterRevelation N (m+1) k ω.1.heightFunction t {(0,0)}
    0 < S.card ∧
      ((S.filter (fun f => HasVerticalLevelCrossing f H)).card : ℝ)/(S.card : ℝ) ≤
      ((S.filter (fun f => HasVerticalLevelCrossing f (2*(t+1)-H))).card : ℝ)/(S.card : ℝ) := by
  classical
  dsimp only
  constructor
  · exact Finset.card_pos.mpr
      (cylinderClusterRevelation_nonempty (actual_height_mem ω) t {(0,0)})
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast cylinderClusterRevelation_verticalLevelCrossing_card hhalf (actual_height_mem ω)
      t {(0,0)} (actual_root_conditions hhalf ω t ht).1 (actual_root_conditions hhalf ω t ht).2 hH

example {N m k : ℕ} (ξ : Fin (N+1) → Fin (m+2) → ℤ)
    (ω : {ω : CylinderSectorConfig (N+1) (m+1) k // ω.IceRule})
    (t : ℤ) (R : Finset (Fin (N+1) × Fin (m+2)))
    (hcross : HasVerticalLevelCrossing ω.1.heightFunction (t+1)) :
    HasVerticalLevelCrossing (cylinderClusterReflection ξ t R ω.1.heightFunction) (t+1) :=
  cylinderClusterReflection_midlevel_crossing ξ ω.1.heightFunction t R hcross

example {N m k : ℕ} (hhalf : 2*k=N+1)
    (ω : {ω : CylinderSectorConfig (N+1) (m+1) k // ω.IceRule}) {t H : ℤ} (ht : H+1 ≤ t)
    (R : Finset (Fin (N+1) × Fin (m+2))) {n : ℕ}
    (v : Fin (n+1) → Fin (N+1) × Fin (m+2)) (hr : v 0 ∈ R)
    (hlevel : ∀ i,ω.1.heightFunction (v i).1 (v i).2=H)
    (hwalk : ∀ i : Fin n,meetAtVertex (v i.castSucc) (v i.succ)) :
    ∀ i,v i ∈ cylinderLowerCluster ω.1.heightFunction t R :=
  cylinderLowerCluster_constant_walk
    ((mem_cylinderHeightFinset_iff hhalf 0).mp (actual_height_mem ω)).2 ht R v hr hlevel hwalk

#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderLowerCluster
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClosedLowerCluster
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderLowerCluster_root
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderLowerCluster_step
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderLowerCluster_subset_closed
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderLowerCluster_eq_of_agree_closed
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClosedLowerCluster_eq_of_agree_closed
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderHeight_adjacent_unit
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClosedLowerCluster_boundary_height
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderLowerCluster_height_le
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClosedLowerCluster_height_le
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClosedLowerCluster_exterior_height
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClusterRevelation
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClusterRevelation_nonempty
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClusterRevelation_eq_conditioned
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClusterReflection
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClusterReflection_involutive
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClusterReflection_mem
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClusterReflectionEquiv
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClusterRevelation_sum_reflection
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderLowerCluster_constant_walk
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.rootedVerticalLevelCrossing_of_cluster_revelation
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClusterReflection_midlevel_crossing
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClusterReflection_verticalLevelCrossing
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClusterRevelation_verticalLevelCrossing_card
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderRootClusterReflection
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderRootClusterReflection_mem_revelation
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderRootClusterReflection_mem
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderRootClusterReflection_involutive
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderRootClusterReflectionEquiv
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderRootClusterReflection_rooted_levels
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderRootClusterReflectionConfigEquiv
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderRootClusterReflectionConfigEquiv_height
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.card_cylinder_rooted_reflected_levels
