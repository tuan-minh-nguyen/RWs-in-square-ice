import SquareIce.SixVertexCylinderRootedLevels

set_option autoImplicit false
set_option warningAsError true

open SquareIce.Environment.Torus.SixVertexRowTrace
open SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge

example {N m k : ℕ} (hhalf : 2*k=N+1) (r : Fin (N+1)) :
    ∃ e : cylinderHeightFinset N m k 0 ≃ cylinderHeightFinset N m k 0,
      ∀ (f : cylinderHeightFinset N m k 0) (i : Fin (N+1)) (j : Fin (m+1)),
        (e f).1 i j=f.1 (i+r) j-f.1 r 0 :=
  ⟨cylinderHeightShiftEquiv hhalf r,fun _ _ _ => rfl⟩

example {N m : ℕ} {f : Fin (N+1) → Fin (m+2) → ℤ} {L : ℕ}
    (hf : ∃ H : ℤ, HasVerticalLevelCrossing f H ∧ HasVerticalLevelCrossing f (H+L)) :
    ∃ r : Fin (N+1), HasRootedVerticalLevelCrossing (cylinderHeightShift r f) 0 0 ∧
      HasVerticalLevelCrossing (cylinderHeightShift r f) (L : ℤ) :=
  exists_shift_rooted_separated_levels hf

example {N m k : ℕ} (hhalf : 2*k=N+1) (L : ℕ) :
    Nat.card {ω : CylinderSectorConfig (N+1) (m+1) k // ω.IceRule ∧ HasSeparatedVerticalLevels ω L} ≤
      (N+1)*Nat.card {ω : CylinderSectorConfig (N+1) (m+1) k //
        ω.IceRule ∧ HasRootedSeparatedVerticalLevels ω.heightFunction L} :=
  card_cylinder_rooted_levels_lower hhalf L

#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderHeightShift
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderHeightShiftEquiv
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderHeightShiftEquiv_apply
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.HasRootedVerticalLevelCrossing
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.HasRootedSeparatedVerticalLevels
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.exists_shift_rooted_separated_levels
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.card_cylinder_rooted_levels_lower
