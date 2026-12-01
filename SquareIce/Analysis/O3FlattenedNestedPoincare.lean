import SquareIce.Analysis.O3NestedPoincare

/-!
# Flattened nested square partitions

The two nested finite tilings are one literal tiling of the same square.  This
module proves the finite-index and face-restriction transport, then obtains the
global Poincare estimate from the fine-cell coefficient bound and the single
full-square scale inequality.  The cutoff corollary removes the coarse-cell
coefficient bound and the former outer scale inequality; its intermediate
local scale inequality is retained explicitly.
-/


namespace SquareIce.CellGrid.Rect

open scoped BigOperators InnerProductSpace
noncomputable section

/-- Nested `tileIndex` has the same natural value after associativity. -/
theorem tileIndex_nest_val {N M k : ℕ} (a : Fin N) (b : Fin M) (i : Fin k) :
    (tileIndex (N := N * M) (r := k) (tileIndex a b) i).val =
      (tileIndex (N := N) (r := M * k) a (tileIndex b i)).val := by
  change (a.val * M + b.val) * k + i.val =
    a.val * (M * k) + (b.val * k + i.val)
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

private theorem nestedSquare_eq (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k) :
    largeSquare N (M*k) hN (Nat.mul_pos hM hk) =
      largeSquare (N*M) k (Nat.mul_pos hN hM) hk := by
  simp only [largeSquare, partitionSquare, ← Nat.mul_assoc]

/-- Transport a face field to the associated flattened square. -/
def nestedFaceTransport (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
    (g : Face (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ) :
    Face (largeSquare (N*M) k (Nat.mul_pos hN hM) hk) → ℝ :=
  cast (congrArg (fun U : Rect => (Face U → ℝ)) (nestedSquare_eq N M k hN hM hk)) g

private theorem face_heq_of_val {n m : ℕ} (h : n = m)
    (x : Fin n × Fin n) (y : Fin m × Fin m)
    (hx : x.1.val = y.1.val) (hy : x.2.val = y.2.val) : HEq x y := by
  cases h
  apply heq_of_eq
  apply Prod.ext <;> apply Fin.ext
  · exact hx
  · exact hy

private theorem cast_apply_of_heq {R : Type} {A B : Type}
    (h : (A → R) = (B → R)) (g : A → R) {x : A} {y : B} (hxy : HEq y x) :
    (cast h g) y = g x := by
  have hAB : A = B := (type_eq_of_heq hxy).symm
  cases hAB
  cases h
  have hyx : y = x := eq_of_heq hxy
  cases hyx
  rfl

/-- A flattened face restriction is the corresponding iterated restriction
of the original nested field. -/
theorem restrictTileFace_nest
    (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
    (g : Face (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ)
    (q : Fin N × Fin N) (p : Fin M × Fin M) :
    restrictTileFace (N*M) k (Nat.mul_pos hN hM) hk
      (tileIndex q.1 p.1,tileIndex q.2 p.2)
      (nestedFaceTransport N M k hN hM hk g) =
    restrictTileFace M k hM hk p
      (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q g) := by
  funext z
  apply cast_apply_of_heq
    (congrArg (fun U : Rect => (Face U → ℝ)) (nestedSquare_eq N M k hN hM hk)) g
  apply face_heq_of_val (Nat.mul_assoc N M k)
  · exact tileIndex_nest_val q.1 p.1 z.1
  · exact tileIndex_nest_val q.2 p.2 z.2

end
end SquareIce.CellGrid.Rect

namespace SquareIce.CellGrid.Rect

/-- Every flattened interval index has nested coordinates. -/
theorem tileIndex_surjective {N M : ℕ} (x : Fin (N*M)) :
    ∃ q : Fin N × Fin M, tileIndex q.1 q.2 = x := by
  obtain ⟨q,hq⟩ := (finProdFinEquiv : Fin N × Fin M ≃ Fin (N*M)).surjective x
  refine ⟨q, ?_⟩
  apply Fin.ext
  have hv := congrArg Fin.val hq
  change q.1.val*M+q.2.val = x.val
  change q.2.val+M*q.1.val = x.val at hv
  rw [Nat.mul_comm,Nat.add_comm]
  exact hv

/-- Cast a face field along equality of rectangular cells. -/
def castFace {U V : Rect} (h : U = V) (g : Face U → ℝ) : Face V → ℝ :=
  cast (congrArg (fun W : Rect => (Face W → ℝ)) h) g

/-- Cast a vertex field along equality of rectangular cells. -/
def castVertex {U V : Rect} (h : U = V) (w : Vertex U → ℝ) : Vertex V → ℝ :=
  cast (congrArg (fun W : Rect => (Vertex W → ℝ)) h) w

/-- Transport a vertex field to the associated flattened square. -/
def nestedVertexTransport (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
    (w : Vertex (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ) :
    Vertex (largeSquare (N*M) k (Nat.mul_pos hN hM) hk) → ℝ :=
  castVertex (nestedSquare_eq N M k hN hM hk) w

private theorem castFace_def (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
    (g : Face (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ) :
    nestedFaceTransport N M k hN hM hk g =
      castFace (show largeSquare N (M*k) hN (Nat.mul_pos hM hk) =
        largeSquare (N*M) k (Nat.mul_pos hN hM) hk from
          by simp only [largeSquare, partitionSquare, ← Nat.mul_assoc]) g := by
  rfl

end SquareIce.CellGrid.Rect

namespace SquareIce.FiniteCell.Grid

open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

private theorem harmonic_cast {U V : Rect} (h : U = V)
    (ν : ℝ) (g : Face U → ℝ) (w : Vertex U → ℝ)
    (hw : gradient U w ∈ adjointHarmonic ν (streamOperator U g) (pot U) (potZero U)) :
    gradient V (castVertex h w) ∈
      adjointHarmonic ν (streamOperator V (castFace h g)) (pot V) (potZero V) := by
  cases h
  exact hw

private theorem global_sq_cast {U V : Rect} (h : U = V) (C : ℝ)
    (w : Vertex U → ℝ)
    (hbound : vertexInner V
      (fun x => castVertex h w x-vertexMean V (castVertex h w))
      (fun x => castVertex h w x-vertexMean V (castVertex h w)) ≤
      C*‖gradient V (castVertex h w)‖^2) :
    vertexInner U (fun x => w x-vertexMean U w) (fun x => w x-vertexMean U w) ≤
      C*‖gradient U w‖^2 := by
  cases h
  exact hbound

/-- squared global estimate from the literal nested fine-cell bounds. -/
theorem flattened_adjointHarmonic_global_poincare_sq
    (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
    (g : Face (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ)
    (ν : ℝ) (hν : 0 < ν) {s C₀ : ℝ} (hs : 0 < s) (hC₀ : 0 ≤ C₀)
    (w : Vertex (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ)
    (hw : gradient (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) w ∈
      adjointHarmonic ν (streamOperator (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) g)
        (pot (largeSquare N (M*k) hN (Nat.mul_pos hM hk)))
        (potZero (largeSquare N (M*k) hN (Nat.mul_pos hM hk))))
    (hA : ∀ (q : Fin N × Fin N) (p : Fin M × Fin M) (P : Datum2),
      inner ℝ P (coarseOperator ν hν
        (streamOperator (smallSquare k hk)
          (restrictTileFace M k hM hk p
            (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q g)))
        (datumConstant (smallSquare k hk)) (potZero (smallSquare k hk))
        (solZero (smallSquare k hk)) P) ≤
      C₀*(s*‖WithLp.fst P‖^2+s⁻¹*‖WithLp.snd P‖^2))
    (hscale : (k : ℝ) ≤ Real.sqrt (2*C₀*ν/s)*((N*(M*k) : ℕ) : ℝ)) :
    vertexInner (largeSquare N (M*k) hN (Nat.mul_pos hM hk))
      (fun x => w x-vertexMean (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) w)
      (fun x => w x-vertexMean (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) w) ≤
    8*C₀*((N*(M*k) : ℕ) : ℝ)^2*(ν/s)*‖gradient
      (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) w‖^2 := by
  let hU : largeSquare N (M*k) hN (Nat.mul_pos hM hk) =
      largeSquare (N*M) k (Nat.mul_pos hN hM) hk := by
    simp only [largeSquare, partitionSquare, ← Nat.mul_assoc]
  let g' := castFace hU g
  let w' := castVertex hU w
  have hw' : gradient (largeSquare (N*M) k (Nat.mul_pos hN hM) hk) w' ∈
      adjointHarmonic ν
        (streamOperator (largeSquare (N*M) k (Nat.mul_pos hN hM) hk) g')
        (pot (largeSquare (N*M) k (Nat.mul_pos hN hM) hk))
        (potZero (largeSquare (N*M) k (Nat.mul_pos hN hM) hk)) :=
    harmonic_cast hU ν g w hw
  have hA' : ∀ (x : Fin (N*M) × Fin (N*M)) (P : Datum2),
      inner ℝ P (coarseOperator ν hν
        (streamOperator (smallSquare k hk)
          (restrictTileFace (N*M) k (Nat.mul_pos hN hM) hk x g'))
        (datumConstant (smallSquare k hk)) (potZero (smallSquare k hk))
        (solZero (smallSquare k hk)) P) ≤
      C₀*(s*‖WithLp.fst P‖^2+s⁻¹*‖WithLp.snd P‖^2) := by
    rintro ⟨x,y⟩ P
    obtain ⟨q,rfl⟩ := tileIndex_surjective x
    obtain ⟨p,rfl⟩ := tileIndex_surjective y
    have hg : g' = nestedFaceTransport N M k hN hM hk g :=
      (castFace_def N M k hN hM hk g).symm
    rw [hg,restrictTileFace_nest N M k hN hM hk g
      (q.1,p.1) (q.2,p.2)]
    exact hA (q.1,p.1) (q.2,p.2) P
  have hflat := actual_tiled_adjointHarmonic_poincare_sq_of_scale
    (N*M) k (Nat.mul_pos hN hM) hk g' ν hν hs hC₀ w' hw' hA'
    (show (k : ℝ) ≤ Real.sqrt (2*C₀*ν/s)*((N*M*k : ℕ) : ℝ) from by
      simpa only [Nat.mul_assoc] using hscale)
  apply global_sq_cast hU (8*C₀*((N*(M*k) : ℕ) : ℝ)^2*(ν/s)) w
  simpa only [Nat.mul_assoc] using hflat

end
end SquareIce.FiniteCell.Grid

namespace SquareIce.FiniteCell.Grid

open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

/-- Flattened polynomial-cutoff estimate.  In contrast with the nested
version, no coarse-cell coefficient bound is assumed.  The global
scale is the full-square one; the intermediate local scale is retained. -/
theorem flattened_polynomial_cutoff_oscillation
    (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
    (hL : 2 ≤ N*(M*k)) (ν : ℝ) (hν : 0 < ν) {s C₀ : ℝ}
    (hs : ν ≤ s) (hC₀ : 0 ≤ C₀)
    (g : Face (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ)
    (w : Vertex (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ)
    (hmean : vertexMean (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) w = 0)
    (hw : gradient (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) w ∈
      adjointHarmonic ν (streamOperator (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) g)
        (pot (largeSquare N (M*k) hN (Nat.mul_pos hM hk)))
        (potZero (largeSquare N (M*k) hN (Nat.mul_pos hM hk))))
    (hA : ∀ (q : Fin N × Fin N) (p : Fin M × Fin M) (P : Datum2),
      inner ℝ P (coarseOperator ν hν
        (streamOperator (smallSquare k hk)
          (restrictTileFace M k hM hk p
            (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q g)))
        (datumConstant (smallSquare k hk)) (potZero (smallSquare k hk))
        (solZero (smallSquare k hk)) P) ≤
      C₀*(s*‖WithLp.fst P‖^2+s⁻¹*‖WithLp.snd P‖^2))
    (hscale : (k : ℝ) ≤
      Real.sqrt (2*C₀*ν/s)*((N*(M*k) : ℕ) : ℝ))
    (hlocalScale : (k : ℝ) ≤
      Real.sqrt (2*C₀*ν/s)*((M*k : ℕ) : ℝ)) :
    let U := largeSquare N (M*k) hN (Nat.mul_pos hM hk)
    let F := gradient U w
    let χ := squareCutoff (N*(M*k)) (Nat.mul_pos hN (Nat.mul_pos hM hk))
    let V := cellAverageMul U w (gradient U χ)
    s*‖V‖^2 ≤ (200*Real.sqrt (8*C₀))^2*ν*‖F‖^2 ∧
    s*(∑ q : Fin N × Fin N,tileMass N (M*k) hN (Nat.mul_pos hM hk)*
      ‖centeredEdge (smallSquare (M*k) (Nat.mul_pos hM hk))
        (restrictTileEdge N (M*k) hN (Nat.mul_pos hM hk) q V)‖^2) ≤
      (200*Real.sqrt (8*C₀))^2*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ))^2*ν*‖F‖^2 := by
  dsimp only
  have hs0 : 0 < s := hν.trans_le hs
  let U := largeSquare N (M*k) hN (Nat.mul_pos hM hk)
  let C := Real.sqrt (8*C₀)
  have hC : C^2 = 8*C₀ := Real.sq_sqrt (by positivity)
  change vertexMean U w = 0 at hmean
  have hg := flattened_adjointHarmonic_global_poincare_sq
    N M k hN hM hk g ν hν hs0 hC₀ w hw hA hscale
  have hglobal : vertexInner U w w ≤
      C^2*((N*(M*k) : ℕ) : ℝ)^2*(ν/s)*‖gradient U w‖^2 := by
    change vertexInner U (fun x => w x-vertexMean U w)
      (fun x => w x-vertexMean U w) ≤ _ at hg
    simp only [hmean,sub_zero] at hg
    rw [hC]
    exact hg
  have hl := nested_adjointHarmonic_local_poincare_sq N M k hN hM hk
    g ν hν hs0 hC₀ w hw hA hlocalScale
  have hlocal : (∑ q : Fin N × Fin N,tileMass N (M*k) hN (Nat.mul_pos hM hk)*
      vertexInner (smallSquare (M*k) (Nat.mul_pos hM hk))
        (fun x => restrictTileVertex N (M*k) hN (Nat.mul_pos hM hk) q w x-
          vertexMean (smallSquare (M*k) (Nat.mul_pos hM hk))
            (restrictTileVertex N (M*k) hN (Nat.mul_pos hM hk) q w))
        (fun x => restrictTileVertex N (M*k) hN (Nat.mul_pos hM hk) q w x-
          vertexMean (smallSquare (M*k) (Nat.mul_pos hM hk))
            (restrictTileVertex N (M*k) hN (Nat.mul_pos hM hk) q w))) ≤
      C^2*((M*k : ℕ) : ℝ)^2*(ν/s)*‖gradient U w‖^2 := by
    rw [hC]
    exact hl
  have h := polynomial_cutoff_oscillation N (M*k) hN (Nat.mul_pos hM hk)
    hL ν hν hs (Real.sqrt_nonneg _) w hglobal hlocal
  dsimp only at h
  exact h

/-- Actual-dual-gradient client of the flattened cutoff estimate. -/
theorem flattened_actual_dualGradient_cutoff_oscillation
    (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
    (hL : 2 ≤ N*(M*k)) (ν : ℝ) (hν : 0 < ν) {s C₀ : ℝ}
    (hs : ν ≤ s) (hC₀ : 0 ≤ C₀) (P : Datum2)
    (g : Face (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ)
    (z : Vertex (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ)
    (hmean : vertexMean (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) z = 0)
    (hz : gradient (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) z =
      cellDualGradient (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) g ν hν P)
    (hA : ∀ (q : Fin N × Fin N) (p : Fin M × Fin M) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare k hk)
          (restrictTileFace M k hM hk p
            (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q g)))
        (datumConstant (smallSquare k hk)) (potZero (smallSquare k hk))
        (solZero (smallSquare k hk)) X) ≤
      C₀*(s*‖WithLp.fst X‖^2+s⁻¹*‖WithLp.snd X‖^2))
    (hscale : (k : ℝ) ≤
      Real.sqrt (2*C₀*ν/s)*((N*(M*k) : ℕ) : ℝ))
    (hlocalScale : (k : ℝ) ≤
      Real.sqrt (2*C₀*ν/s)*((M*k : ℕ) : ℝ)) :
    let U := largeSquare N (M*k) hN (Nat.mul_pos hM hk)
    let F := cellDualGradient U g ν hν P
    let χ := squareCutoff (N*(M*k)) (Nat.mul_pos hN (Nat.mul_pos hM hk))
    let V := cellAverageMul U z (gradient U χ)
    s*‖V‖^2 ≤ (200*Real.sqrt (8*C₀))^2*ν*‖F‖^2 ∧
    s*(∑ q : Fin N × Fin N,tileMass N (M*k) hN (Nat.mul_pos hM hk)*
      ‖centeredEdge (smallSquare (M*k) (Nat.mul_pos hM hk))
        (restrictTileEdge N (M*k) hN (Nat.mul_pos hM hk) q V)‖^2) ≤
      (200*Real.sqrt (8*C₀))^2*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ))^2*ν*‖F‖^2 := by
  dsimp only
  have hw : gradient (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) z ∈
      adjointHarmonic ν (streamOperator (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) g)
        (pot (largeSquare N (M*k) hN (Nat.mul_pos hM hk)))
        (potZero (largeSquare N (M*k) hN (Nat.mul_pos hM hk))) := by
    rw [hz]
    exact cellDualGradient_harmonic _ _ _ _ _
  have h := flattened_polynomial_cutoff_oscillation N M k hN hM hk
    hL ν hν hs hC₀ g z hmean hw hA hscale hlocalScale
  dsimp only at h
  rw [← hz]
  exact h

end
end SquareIce.FiniteCell.Grid
