import SquareIce.SixVertexCylinderHeightOrder

set_option autoImplicit false
set_option warningAsError true

open Finset
open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexRowTrace
open scoped BigOperators

example {N m k : ℕ} (hhalf : 2*k=N+1) (a : ℤ)
    (f : Fin (N+1) → Fin (m+1) → ℤ) :
    f ∈ cylinderHeightFinset N m k a ↔
      f 0 0=a ∧ (∀ i j, |f (nxt i) j-f i j|=1) ∧
        ∀ i (j : Fin m), |f i j.succ-f i j.castSucc|=1 :=
  mem_cylinderHeightFinset_iff hhalf a

example {N m k : ℕ} (hhalf : 2*k=N+1) (a : ℤ) :
    (cylinderHeightFinset N m k a).card =
      Nat.card {ω : CylinderSectorConfig (N+1) m k // ω.IceRule} :=
  cylinderHeightFinset_card hhalf a

example {N m k : ℕ} (hhalf : 2*k=N+1) {a b : ℤ}
    (hab : a ≤ b) (hpar : a ≡ b [ZMOD 2])
    (D : Finset (Fin (N+1) × Fin (m+1)))
    (ω χ : {ω : CylinderSectorConfig (N+1) m k // ω.IceRule})
    (horder : ∀ u v, u ∉ D → v ∈ D → CylinderFaceAdjacent u v →
      a+ω.1.heightFunction u.1 u.2 ≤ b+χ.1.heightFunction u.1 u.2)
    (F : (D → ℤ) → ℝ) (hF0 : 0 ≤ F) (hF : Monotone F) :
    let ξ := fun i j => a+ω.1.heightFunction i j
    let η := fun i j => b+χ.1.heightFunction i j
    (∑ f ∈ conditionedCylinderHeights N m k a D ξ,F (fun v : D => f v.1.1 v.1.2)) /
        (conditionedCylinderHeights N m k a D ξ).card ≤
      (∑ f ∈ conditionedCylinderHeights N m k b D η,F (fun v : D => f v.1.1 v.1.2)) /
        (conditionedCylinderHeights N m k b D η).card := by
  classical
  apply cylinderHeight_realizedBoundary_holley hhalf hab hpar D
    (Finset.mem_image.mpr ⟨ω,Finset.mem_univ _,rfl⟩)
    (Finset.mem_image.mpr ⟨χ,Finset.mem_univ _,rfl⟩) horder F hF0 hF

example {N m k : ℕ} (hhalf : 2*k=N+1) (q : ℤ) (hq : 0 ≤ q)
    (D : Finset (Fin (N+1) × Fin (m+1)))
    (ω : {ω : CylinderSectorConfig (N+1) m k // ω.IceRule})
    (hboundary : ∀ u v, u ∉ D → v ∈ D → CylinderFaceAdjacent u v → ω.1.heightFunction u.1 u.2 ≤ q)
    (F : (D → ℤ) → ℝ) (hF0 : 0 ≤ F) (hF : Monotone F) :
    (∑ f ∈ conditionedCylinderHeights N m k 0 D ω.1.heightFunction,
      F (fun v : D => f v.1.1 v.1.2)) /
        (conditionedCylinderHeights N m k 0 D ω.1.heightFunction).card ≤
      (∑ f ∈ conditionedCylinderHeights N m k 0 D ω.1.heightFunction,
        F (fun v : D => 2*q-f v.1.1 v.1.2)) /
        (conditionedCylinderHeights N m k 0 D ω.1.heightFunction).card := by
  classical
  have hmem : ω.1.heightFunction ∈ cylinderHeightFinset N m k 0 :=
    Finset.mem_image.mpr ⟨ω,Finset.mem_univ _,by funext i j; exact zero_add _⟩
  exact cylinderHeight_conditional_reflection hhalf q hq D hmem hboundary F hF0 hF

#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderSectorConfig.heightFunction
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderSectorConfig.heightFunction_east
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderSectorConfig.heightFunction_north
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.IsCylinderHeight
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderSectorConfig.isCylinderHeight
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderSectorConfig.heightFunction_injective
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderHeightFinset
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.mem_cylinderHeightFinset_iff
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderHeightFinset_card
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderFaceAdjacent
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.conditionedCylinderHeights
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderHeight_realizedBoundary_holley
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderHeight_conditional_reflection

#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderHeightEquiv
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderHeightEquiv_apply
