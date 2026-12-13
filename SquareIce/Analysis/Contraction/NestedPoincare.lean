import SquareIce.Analysis.Contraction.SingleScaleLocalized

/-!
# Nested tiled Poincare estimates for the single-scale proof

An outer cell of side `N * (M * k)` is partitioned into cells of side
`M * k`, and each of these is partitioned by the actual finite-grid
construction into cells of side `k`.  The local estimate below applies
`actual_tiled_adjointHarmonic_poincare` inside every outer cell and then
sums with the original trapezoidal tile masses.
-/

namespace SquareIce.FiniteCell.Grid

open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

variable (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)

/-- Squared form of the actual tiled Poincare estimate after absorbing
its fine-cell radius.  The centered potential and every coefficient are
kept explicit. -/
theorem actual_tiled_adjointHarmonic_poincare_sq_of_scale
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0 < ν) {s C₀ : ℝ} (hs : 0 < s) (hC₀ : 0 ≤ C₀)
    (w : Vertex (largeSquare N r hN hr) → ℝ)
    (hw : gradient (largeSquare N r hN hr) w ∈
      adjointHarmonic ν (streamOperator (largeSquare N r hN hr) g)
        (pot (largeSquare N r hN hr)) (potZero (largeSquare N r hN hr)))
    (hA : ∀ (q : Fin N × Fin N) (P : Datum2),
      inner ℝ P (coarseOperator ν hν
        (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g))
        (datumConstant (smallSquare r hr)) (potZero (smallSquare r hr))
        (solZero (smallSquare r hr)) P) ≤
      C₀*(s*‖WithLp.fst P‖^2+s⁻¹*‖WithLp.snd P‖^2))
    (hscale : (r : ℝ) ≤ Real.sqrt (2*C₀*ν/s)*((N*r : ℕ) : ℝ)) :
    vertexInner (largeSquare N r hN hr)
      (fun x => w x-vertexMean (largeSquare N r hN hr) w)
      (fun x => w x-vertexMean (largeSquare N r hN hr) w) ≤
    8*C₀*((N*r : ℕ) : ℝ)^2*(ν/s)*‖gradient (largeSquare N r hN hr) w‖^2 := by
  let U := largeSquare N r hN hr
  let L := ((N*r : ℕ) : ℝ)
  let a := Real.sqrt (2*C₀*ν/s)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have harg : 0 ≤ 2*C₀*ν/s := by positivity
  have ha : a^2 = 2*C₀*ν/s := Real.sq_sqrt harg
  have h := actual_tiled_adjointHarmonic_poincare N r hN hr g ν hν hs hC₀ w hw hA
  dsimp only at h
  change Real.sqrt (vertexInner U (fun x => w x-vertexMean U w)
    (fun x => w x-vertexMean U w)) ≤ (a*(U.m : ℝ)+(r : ℝ))*‖gradient U w‖ at h
  have hrad : a*(U.m : ℝ)+(r : ℝ) ≤ 2*a*L := by
    change (r : ℝ) ≤ a*L at hscale
    change a*L+(r : ℝ) ≤ 2*a*L
    linarith only [hscale]
  have hle : Real.sqrt (vertexInner U (fun x => w x-vertexMean U w)
      (fun x => w x-vertexMean U w)) ≤ (2*a*L)*‖gradient U w‖ := by
    calc
      _ ≤ (a*(U.m : ℝ)+(r : ℝ))*‖gradient U w‖ := h
      _ ≤ (2*a*L)*‖gradient U w‖ := mul_le_mul_of_nonneg_right hrad (norm_nonneg _)
  have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg _)
    (mul_nonneg (by positivity : 0 ≤ 2*a*L) (norm_nonneg _))).mpr hle
  rw [Real.sq_sqrt (weighted_vertex_self_nonneg U _)] at hsquare
  change vertexInner U (fun x => w x-vertexMean U w)
    (fun x => w x-vertexMean U w) ≤ 8*C₀*L^2*(ν/s)*‖gradient U w‖^2
  calc
    _ ≤ (2*a*L*‖gradient U w‖)^2 := by nlinarith only [hsquare]
    _ = _ := by
      calc
        _ = 4*a^2*L^2*‖gradient U w‖^2 := by ring
        _ = _ := by rw [ha]; ring

private theorem tiled_adjointHarmonic_poincare_sq_of_side
    (A k L : ℕ) (hA : 0 < A) (hk : 0 < k) (hL : 0 < L) (hside : A * k = L)
    (g : Face (partitionSquare L hL) → ℝ)
    (ν : ℝ) (hν : 0 < ν) {s C₀ : ℝ} (hs : 0 < s) (hC₀ : 0 ≤ C₀)
    (w : Vertex (partitionSquare L hL) → ℝ)
    (hw : gradient (partitionSquare L hL) w ∈
      adjointHarmonic ν (streamOperator (partitionSquare L hL) g)
        (pot (partitionSquare L hL)) (potZero (partitionSquare L hL)))
    (hcoarse : ∀ (q : Fin A × Fin A) (P : Datum2),
      inner ℝ P (coarseOperator ν hν (streamOperator (smallSquare k hk)
        (restrictTileFace A k hA hk q (fun f => g (Fin.cast hside f.1, Fin.cast hside f.2))))
        (datumConstant (smallSquare k hk)) (potZero (smallSquare k hk))
        (solZero (smallSquare k hk)) P) ≤ C₀ * (s * ‖WithLp.fst P‖ ^ 2 +
          s⁻¹ * ‖WithLp.snd P‖ ^ 2))
    (hscale : (k : ℝ) ≤ Real.sqrt (2 * C₀ * ν / s) * L) :
    vertexInner (partitionSquare L hL)
      (fun x => w x - vertexMean (partitionSquare L hL) w)
      (fun x => w x - vertexMean (partitionSquare L hL) w) ≤
    8 * C₀ * (L : ℝ) ^ 2 * (ν / s) * ‖gradient (partitionSquare L hL) w‖ ^ 2 := by
  subst L
  exact actual_tiled_adjointHarmonic_poincare_sq_of_scale A k hA hk g ν hν hs hC₀ w hw
    hcoarse hscale

private theorem tileIndex_assoc {N M k : ℕ} (q : Fin N) (j : Fin M) (f : Fin k) :
    Fin.cast (Nat.mul_assoc N M k) (tileIndex (finProdFinEquiv (q, j)) f) =
      tileIndex q (tileIndex j f) := by
  apply Fin.ext
  change (j.val + M * q.val) * k + f.val = q.val * (M * k) + (j.val * k + f.val)
  ring

/-- For the global Poincaré inequality, we use the original fine tiles across
the whole square. The scale condition on the fine tiles inside each middle
square also suffices on the whole square. -/
theorem nested_adjointHarmonic_global_poincare_sq
    (g : Face (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ)
    (ν : ℝ) (hν : 0 < ν) {s C₀ : ℝ} (hs : 0 < s) (hC₀ : 0 ≤ C₀)
    (w : Vertex (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ)
    (hw : gradient (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) w ∈
      adjointHarmonic ν (streamOperator (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) g)
        (pot (largeSquare N (M*k) hN (Nat.mul_pos hM hk)))
        (potZero (largeSquare N (M*k) hN (Nat.mul_pos hM hk))))
    (hcoarse : ∀ (q : Fin N × Fin N) (j : Fin M × Fin M) (P : Datum2),
      inner ℝ P (coarseOperator ν hν (streamOperator (smallSquare k hk)
        (restrictTileFace M k hM hk j (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q g)))
        (datumConstant (smallSquare k hk)) (potZero (smallSquare k hk))
        (solZero (smallSquare k hk)) P) ≤ C₀ * (s * ‖WithLp.fst P‖ ^ 2 +
          s⁻¹ * ‖WithLp.snd P‖ ^ 2))
    (hscale : (k : ℝ) ≤ Real.sqrt (2 * C₀ * ν / s) * ((M*k : ℕ) : ℝ)) :
    let U := largeSquare N (M*k) hN (Nat.mul_pos hM hk)
    vertexInner U (fun x => w x - vertexMean U w) (fun x => w x - vertexMean U w) ≤
      8 * C₀ * ((N*(M*k) : ℕ) : ℝ) ^ 2 * (ν / s) * ‖gradient U w‖ ^ 2 := by
  apply tiled_adjointHarmonic_poincare_sq_of_side (N*M) k (N*(M*k))
    (Nat.mul_pos hN hM) hk (Nat.mul_pos hN (Nat.mul_pos hM hk)) (Nat.mul_assoc N M k)
    g ν hν hs hC₀ w hw
  · rintro ⟨a, b⟩ P
    obtain ⟨⟨q₁, j₁⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨q₂, j₂⟩, rfl⟩ := finProdFinEquiv.surjective b
    have hface : restrictTileFace (N*M) k (Nat.mul_pos hN hM) hk
        (finProdFinEquiv (q₁, j₁), finProdFinEquiv (q₂, j₂))
        (fun f => g (Fin.cast (Nat.mul_assoc N M k) f.1, Fin.cast (Nat.mul_assoc N M k) f.2)) =
        restrictTileFace M k hM hk (j₁, j₂)
          (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) (q₁, q₂) g) := by
      funext f
      exact congrArg g (Prod.ext (tileIndex_assoc q₁ j₁ f.1) (tileIndex_assoc q₂ j₂ f.2))
    rw [hface]
    exact hcoarse (q₁, q₂) (j₁, j₂) P
  · have hlen : ((M*k : ℕ) : ℝ) ≤ ((N*(M*k) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left (M*k) hN
    exact hscale.trans (mul_le_mul_of_nonneg_left hlen (Real.sqrt_nonneg _))

/-- The summed local potential-square estimate in the single-scale proof.
The coefficient premise is on every literal `k`-cell in the two-level
partition.  The scale inequality says that the fine-cell radius is
absorbed by the mean term on each outer cell. -/
theorem nested_adjointHarmonic_local_poincare_sq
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
    (hscale : (k : ℝ) ≤ Real.sqrt (2*C₀*ν/s) * ((M*k : ℕ) : ℝ)) :
    (∑ q : Fin N × Fin N,tileMass N (M*k) hN (Nat.mul_pos hM hk)*
      vertexInner (smallSquare (M*k) (Nat.mul_pos hM hk))
        (fun x => restrictTileVertex N (M*k) hN (Nat.mul_pos hM hk) q w x-
          vertexMean (smallSquare (M*k) (Nat.mul_pos hM hk))
            (restrictTileVertex N (M*k) hN (Nat.mul_pos hM hk) q w))
        (fun x => restrictTileVertex N (M*k) hN (Nat.mul_pos hM hk) q w x-
          vertexMean (smallSquare (M*k) (Nat.mul_pos hM hk))
            (restrictTileVertex N (M*k) hN (Nat.mul_pos hM hk) q w))) ≤
      8*C₀*((M*k : ℕ) : ℝ)^2*(ν/s)*
        ‖gradient (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) w‖^2 := by
  let U := largeSquare N (M*k) hN (Nat.mul_pos hM hk)
  let Q := smallSquare (M*k) (Nat.mul_pos hM hk)
  let R := ((M*k : ℕ) : ℝ)
  let a := Real.sqrt (2*C₀*ν/s)
  let wq := fun q => restrictTileVertex N (M*k) hN (Nat.mul_pos hM hk) q w
  let V := fun q : Fin N × Fin N => vertexInner Q
    (fun x => wq q x-vertexMean Q (wq q)) (fun x => wq q x-vertexMean Q (wq q))
  let Aq := fun q : Fin N × Fin N =>
    restrictTileEdge N (M*k) hN (Nat.mul_pos hM hk) q (gradient U w)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hR0 : 0 < R := by
    dsimp [R]
    exact_mod_cast Nat.mul_pos hM hk
  have harg : 0 ≤ 2*C₀*ν/s := by positivity
  have ha : a^2 = 2*C₀*ν/s := Real.sq_sqrt harg
  have hcoeff (x : ℝ) : (2*a*R*x)^2 = 8*C₀*R^2*(ν/s)*x^2 := by
    calc
      _ = 4*a^2*R^2*x^2 := by ring
      _ = _ := by rw [ha]; ring
  have hlocal (q : Fin N × Fin N) : V q ≤ 8*C₀*R^2*(ν/s)*‖Aq q‖^2 := by
    have hq := restrictTile_adjointHarmonic N (M*k) hN (Nat.mul_pos hM hk)
      ν g w hw q
    have h := actual_tiled_adjointHarmonic_poincare M k hM hk
      (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q g) ν hν hs hC₀
      (wq q) hq (hA q)
    dsimp only at h
    have hrad : a*R+(k : ℝ) ≤ 2*a*R := by
      linarith only [hscale]
    have hnorm : Real.sqrt (V q) ≤ (2*a*R)*‖Aq q‖ := by
      calc
        _ ≤ (a*((largeSquare M k hM hk).m : ℝ)+(k : ℝ))*
            ‖gradient (largeSquare M k hM hk) (wq q)‖ := h
        _ = (a*R+(k : ℝ))*‖Aq q‖ := by
          rw [← restrictTile_gradient N (M*k) hN (Nat.mul_pos hM hk) q w]
          rfl
        _ ≤ (2*a*R)*‖Aq q‖ :=
          mul_le_mul_of_nonneg_right hrad (norm_nonneg _)
        _ = _ := by ring
    have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg (by positivity : 0 ≤ 2*a*R) (norm_nonneg _))).mpr hnorm
    rw [Real.sq_sqrt (weighted_vertex_self_nonneg Q _)] at hsquare
    calc
      _ ≤ (2*a*R*‖Aq q‖)^2 := by nlinarith only [hsquare]
      _ = _ := hcoeff _
  change (∑ q : Fin N × Fin N,tileMass N (M*k) hN (Nat.mul_pos hM hk)*V q) ≤
    8*C₀*R^2*(ν/s)*‖gradient U w‖^2
  calc
    _ ≤ ∑ q : Fin N × Fin N,tileMass N (M*k) hN (Nat.mul_pos hM hk)*
        (8*C₀*R^2*(ν/s)*‖Aq q‖^2) :=
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hlocal q)
        (tileMass_nonneg N (M*k) hN (Nat.mul_pos hM hk))
    _ = 8*C₀*R^2*(ν/s)*
        (∑ q : Fin N × Fin N,tileMass N (M*k) hN (Nat.mul_pos hM hk)*‖Aq q‖^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = _ := by rw [sum_tileNormSq N (M*k) hN (Nat.mul_pos hM hk) (gradient U w)]


/-- Concrete polynomial-cutoff client on the nested actual square.  Both
Poincare inputs of `polynomial_cutoff_oscillation` are proved here.  The
potential is centered, as in the single-scale manuscript argument. -/
theorem nested_polynomial_cutoff_oscillation
    (hL : 2 ≤ N*(M*k)) (ν : ℝ) (hν : 0 < ν) {s C₀ : ℝ}
    (hs : ν ≤ s) (hC₀ : 0 ≤ C₀)
    (g : Face (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ)
    (w : Vertex (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ)
    (hmean : vertexMean (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) w = 0)
    (hw : gradient (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) w ∈
      adjointHarmonic ν (streamOperator (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) g)
        (pot (largeSquare N (M*k) hN (Nat.mul_pos hM hk)))
        (potZero (largeSquare N (M*k) hN (Nat.mul_pos hM hk))))
    (hAouter : ∀ (q : Fin N × Fin N) (P : Datum2),
      inner ℝ P (coarseOperator ν hν
        (streamOperator (smallSquare (M*k) (Nat.mul_pos hM hk))
          (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q g))
        (datumConstant (smallSquare (M*k) (Nat.mul_pos hM hk)))
        (potZero (smallSquare (M*k) (Nat.mul_pos hM hk)))
        (solZero (smallSquare (M*k) (Nat.mul_pos hM hk))) P) ≤
      C₀*(s*‖WithLp.fst P‖^2+s⁻¹*‖WithLp.snd P‖^2))
    (hAfine : ∀ (q : Fin N × Fin N) (p : Fin M × Fin M) (P : Datum2),
      inner ℝ P (coarseOperator ν hν
        (streamOperator (smallSquare k hk)
          (restrictTileFace M k hM hk p
            (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q g)))
        (datumConstant (smallSquare k hk)) (potZero (smallSquare k hk))
        (solZero (smallSquare k hk)) P) ≤
      C₀*(s*‖WithLp.fst P‖^2+s⁻¹*‖WithLp.snd P‖^2))
    (hglobalScale : ((M*k : ℕ) : ℝ) ≤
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
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hC : C^2 = 8*C₀ := Real.sq_sqrt (by positivity)
  change vertexMean U w = 0 at hmean
  have hg := actual_tiled_adjointHarmonic_poincare_sq_of_scale
    N (M*k) hN (Nat.mul_pos hM hk) g ν hν hs0 hC₀ w hw hAouter hglobalScale
  have hglobal : vertexInner U w w ≤
      C^2*((N*(M*k) : ℕ) : ℝ)^2*(ν/s)*‖gradient U w‖^2 := by
    change vertexInner U (fun x => w x-vertexMean U w)
      (fun x => w x-vertexMean U w) ≤ _ at hg
    simp only [hmean,sub_zero] at hg
    rw [hC]
    exact hg
  have hl := nested_adjointHarmonic_local_poincare_sq N M k hN hM hk
    g ν hν hs0 hC₀ w hw hAfine hlocalScale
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
    hL ν hν hs hC0 w hglobal hlocal
  dsimp only at h
  exact h



/-- Literal actual-dual-gradient version of the nested cutoff estimate.
The only potential-specific premises are its exact residual-gradient
identity and the manuscript's zero-mean normalization. -/
theorem nested_actual_dualGradient_cutoff_oscillation
    (hL : 2 ≤ N*(M*k)) (ν : ℝ) (hν : 0 < ν) {s C₀ : ℝ}
    (hs : ν ≤ s) (hC₀ : 0 ≤ C₀) (P : Datum2)
    (g : Face (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ)
    (z : Vertex (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ)
    (hmean : vertexMean (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) z = 0)
    (hz : gradient (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) z =
      cellDualGradient (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) g ν hν P)
    (hAouter : ∀ (q : Fin N × Fin N) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare (M*k) (Nat.mul_pos hM hk))
          (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q g))
        (datumConstant (smallSquare (M*k) (Nat.mul_pos hM hk)))
        (potZero (smallSquare (M*k) (Nat.mul_pos hM hk)))
        (solZero (smallSquare (M*k) (Nat.mul_pos hM hk))) X) ≤
      C₀*(s*‖WithLp.fst X‖^2+s⁻¹*‖WithLp.snd X‖^2))
    (hAfine : ∀ (q : Fin N × Fin N) (p : Fin M × Fin M) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare k hk)
          (restrictTileFace M k hM hk p
            (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q g)))
        (datumConstant (smallSquare k hk)) (potZero (smallSquare k hk))
        (solZero (smallSquare k hk)) X) ≤
      C₀*(s*‖WithLp.fst X‖^2+s⁻¹*‖WithLp.snd X‖^2))
    (hglobalScale : ((M*k : ℕ) : ℝ) ≤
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
  have h := nested_polynomial_cutoff_oscillation N M k hN hM hk hL ν hν hs hC₀
    g z hmean hw hAouter hAfine hglobalScale hlocalScale
  dsimp only at h
  rw [← hz]
  exact h


end
end SquareIce.FiniteCell.Grid
