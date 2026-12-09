import SquareIce.SixVertexCylinderAlternatingBethe

set_option autoImplicit false
set_option warningAsError true

open Filter
open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexRowTrace
open SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge
open scoped Topology

example {N m k : ℕ} {ω : CylinderSectorConfig (N + 1) (m + 1) k} (hω : ω.IceRule)
    (hhalf : 2 * k = N + 1) {a b H : ℤ} (hab : a < b) (hH : 2 < H)
    (ha : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) a) 0)
    (hb : HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) b) H) :
    ∃ z : ℤ, a < z ∧ z < b ∧
      HasRootedVerticalLevelCrossing ω.heightFunction (cylinderColumn (N + 1) z) 2 :=
  exists_intermediate_rootedVerticalLevelCrossing hω hhalf 1 hab (Or.inl ⟨by decide, hH⟩) ha hb

example {N m k : ℕ} (hhalf : 2 * k = N + 1) (K r : ℕ) (hK : 2 ≤ K) :
    ∃ S : Fin (2 * (r + 1)) → Fin (N + 1),
      Nat.card {ω : CylinderSectorConfig (N + 1) (m + 1) k //
        ω.IceRule ∧ HasRootedSeparatedVerticalLevels ω.heightFunction ((r + 1) * K)} ≤
      ((2 ^ (N + 1)) ^ r * (N + 1) ^ (2 * (r + 1))) *
        Nat.card {ω : CylinderSectorConfig (N + 1) (m + 1) k //
          ω.IceRule ∧ HasCylinderAlternatingCrossingsAt ω.heightFunction (K : ℤ) (r + 1) S} :=
  exists_card_cylinderAlternatingCrossingsAt_lower_config hhalf K r hK

example {N m k n : ℕ} {ω : CylinderSectorConfig (N + 1) (m + 1) k}
    {K : ℤ} {S : Fin (2 * n) → Fin (N + 1)}
    (h : HasCylinderAlternatingCrossingsAt ω.heightFunction K n S) :
    Function.Injective S ∧ ∀ i, HasRootedVerticalLevelCrossing ω.heightFunction (S i)
      (if i.val % 2 = 0 then 0 else K) :=
  ⟨h.starts_injective, (Exists.choose_spec h).2.2.2⟩

-- An instance with four distinct prescribed starts and a positive count.
example : ∀ᶠ m : ℕ in atTop, ∃ S : Fin 4 → Fin 8, Function.Injective S ∧
    0 < Nat.card {ω : CylinderSectorConfig 8 (m + 1) 4 //
      ω.IceRule ∧ HasCylinderAlternatingCrossingsAt ω.heightFunction 2 2 S} := by
  filter_upwards [eventually_cylinder_alternating_bethe_lower (N := 7) (K := 2) (r := 1)
    (by decide) (by decide) (by decide) (by decide) (ε := 1) (by norm_num)] with m hm
  obtain ⟨S, hS⟩ := hm
  have hpos : 0 < Nat.card {ω : CylinderSectorConfig 8 (m + 1) 4 //
      ω.IceRule ∧ HasCylinderAlternatingCrossingsAt ω.heightFunction 2 2 S} := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    change Real.exp _ ≤ (Nat.card {ω : CylinderSectorConfig 8 (m + 1) 4 //
      ω.IceRule ∧ HasCylinderAlternatingCrossingsAt ω.heightFunction 2 2 S} : ℝ) /
        cylinderSectorPartition 1 8 (m + 1) 4 at hS
    rw [hz, Nat.cast_zero, zero_div] at hS
    exact not_le_of_gt (Real.exp_pos _) hS
  obtain ⟨⟨ω, hω⟩⟩ := (Nat.card_ne_zero.mp hpos.ne').1
  exact ⟨S, hω.2.starts_injective, hpos⟩

#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderColumn_succ
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderColumn_period
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderColumn_cast
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge.touches_boundary_iff
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge.mem_pathEdges_vert_zero_iff
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge.mem_pathEdges_vert_last_iff
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge.pathEdges_vert_zero_of_upward
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge.pathEdges_subset_sideValueEdges
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge.leftCompanion_bottom
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge.exists_throughPath_leftCompanion_levelWalk
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge.exists_leftCompanion_levelCrossing
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderHeightEventEquiv
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClusterReflection_mem_of_root_or_zero
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderSectorConfig.heightFunction_sideValuesAgree
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.HasRootedVerticalLevelCrossing.height_bottom
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.exists_intermediate_rootedVerticalLevelCrossing
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.exists_intermediate_rootedVerticalLevelCrossing_of_mem
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.HasCylinderAlternatingPrefix
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.card_cylinderAlternatingPrefix_le_succ
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.HasCylinderAlternatingCrossingsAt
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.exists_alternatingCrossingsAt_of_finalPrefix
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.exists_card_cylinderAlternatingCrossingsAt_lower
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.HasCylinderAlternatingCrossingsAt.starts_injective
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.exists_card_cylinderAlternatingCrossingsAt_lower_config
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.eventually_cylinder_alternating_bethe_lower
