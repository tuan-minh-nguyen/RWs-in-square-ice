/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Reflection/fibre mechanism adapted from
`nitromannitol/Percolation-Cluster-Homogenization`, revision
`14d0d209af3261da9a24da0e3f41426c69237885`,
`PercolationClusterHomogenization/Proofs/Cluster/SobolevFold.lean`,
Apache 2.0, upstream Lean 4.32.0; natively re-elaborated here.
-/
import SquareIce.Analysis.CellJoinedReflectedFold

/-!
# Weighted Dirichlet energy under the native reflected fold

Edges on reflection seams collapse and are sent to `none`.  Every other edge
is sent to a target edge of the same axis.  The pullback gradient uses that
optional target, retaining the exact native transverse endpoint weights.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
noncomputable section

private lemma foldCoord_step {N i : ℕ} (hN : 0 < N) (hi : i + 1 < 3 * N) :
    foldCoord N (i + 1) = foldCoord N i ∨
    foldCoord N (i + 1) = foldCoord N i + 1 ∨
    foldCoord N i = foldCoord N (i + 1) + 1 := by
  unfold foldCoord
  split_ifs <;> omega

/-- A noncollapsed one-coordinate edge, indexed by its smaller folded
endpoint.  A collapsed reflection-seam edge has no target. -/
def foldEdgeCoord {N i : ℕ} (hN : 0 < N) (hi : i + 1 < 3 * N) : Option (Fin (N - 1)) :=
  if h : foldCoord N i = foldCoord N (i + 1) then none
  else some ⟨min (foldCoord N i) (foldCoord N (i + 1)), by
    have ha : foldCoord N i < N := foldCoord_lt hN (by omega)
    have hb : foldCoord N (i + 1) < N := foldCoord_lt hN (by omega)
    have hs := foldCoord_step hN hi
    omega⟩

/-- Horizontal-edge transport on the actual native cell. -/
def foldHEdge (U : Rect) (e : HEdge (reflectedTriple U)) : Option (HEdge U) :=
  match foldEdgeCoord (N := U.m + 1) (i := e.1.val) (by omega)
      (by
        have h := e.1.isLt
        change e.1.val < 3 * (U.m + 1) - 1 at h
        omega) with
  | none => none
  | some i => some (i, ⟨foldCoord (U.n + 1) e.2.val, foldCoord_lt (by omega) e.2.isLt⟩)

/-- Vertical-edge transport on the actual native cell. -/
def foldVEdge (U : Rect) (e : VEdge (reflectedTriple U)) : Option (VEdge U) :=
  match foldEdgeCoord (N := U.n + 1) (i := e.2.val) (by omega)
      (by
        have h := e.2.isLt
        change e.2.val < 3 * (U.n + 1) - 1 at h
        omega) with
  | none => none
  | some j => some (⟨foldCoord (U.m + 1) e.1.val, foldCoord_lt (by omega) e.1.isLt⟩, j)

/-- Axis-preserving optional transport of native positive bonds. -/
def foldEdge (U : Rect) : Edge (reflectedTriple U) → Option (Edge U)
  | Sum.inl e => (foldHEdge U e).map Sum.inl
  | Sum.inr e => (foldVEdge U e).map Sum.inr

/-- Pull back a target gradient; collapsed edges have exactly zero pullback. -/
def foldedGradient (U : Rect) (f : Vertex U → ℝ) (e : Edge (reflectedTriple U)) : ℝ :=
  match foldEdge U e with
  | none => 0
  | some e' => gradient U f e'

private lemma foldedGradient_sq_h (U : Rect) (f : Vertex U → ℝ)
    (e : HEdge (reflectedTriple U)) :
    foldedGradient U f (Sum.inl e) ^ 2 =
      gradient (reflectedTriple U) (fun x => f (foldVertex U x)) (Sum.inl e) ^ 2 := by
  have hi : e.1.val + 1 < 3 * (U.m + 1) := by
    have h := e.1.isLt
    change e.1.val < 3 * (U.m + 1) - 1 at h
    omega
  have hs := foldCoord_step (N := U.m + 1) (i := e.1.val) (by omega) hi
  simp only [foldedGradient, foldEdge, foldHEdge, foldEdgeCoord]
  split_ifs with h
  · simp [gradient_eq_endpoints, leftEndpoint, rightEndpoint, foldVertex, h]
  · simp only [Option.map_some, gradient_eq_endpoints, leftEndpoint, rightEndpoint, foldVertex]
    rcases hs with hs | hs | hs
    · exact (h hs.symm).elim
    · have hle : foldCoord (U.m + 1) e.1.val ≤ foldCoord (U.m + 1) (e.1.val + 1) := by
        omega
      simp only [min_eq_left hle]
      simp only [Fin.succ_mk, Fin.castSucc_mk]
      simp only [Fin.val_succ, Fin.val_castSucc, hs]
    · have hle : foldCoord (U.m + 1) (e.1.val + 1) ≤ foldCoord (U.m + 1) e.1.val := by
        omega
      simp only [min_eq_right hle]
      simp only [Fin.succ_mk, Fin.castSucc_mk]
      simp only [Fin.val_succ, Fin.val_castSucc, hs]
      ring

private lemma foldedGradient_sq_v (U : Rect) (f : Vertex U → ℝ)
    (e : VEdge (reflectedTriple U)) :
    foldedGradient U f (Sum.inr e) ^ 2 =
      gradient (reflectedTriple U) (fun x => f (foldVertex U x)) (Sum.inr e) ^ 2 := by
  have hi : e.2.val + 1 < 3 * (U.n + 1) := by
    have h := e.2.isLt
    change e.2.val < 3 * (U.n + 1) - 1 at h
    omega
  have hs := foldCoord_step (N := U.n + 1) (i := e.2.val) (by omega) hi
  simp only [foldedGradient, foldEdge, foldVEdge, foldEdgeCoord]
  split_ifs with h
  · simp [gradient_eq_endpoints, leftEndpoint, rightEndpoint, foldVertex, h]
  · simp only [Option.map_some, gradient_eq_endpoints, leftEndpoint, rightEndpoint,
      foldVertex]
    rcases hs with hs | hs | hs
    · exact (h hs.symm).elim
    · have hle : foldCoord (U.n + 1) e.2.val ≤ foldCoord (U.n + 1) (e.2.val + 1) := by
        omega
      simp only [min_eq_left hle]
      simp only [Fin.succ_mk, Fin.castSucc_mk]
      simp only [Fin.val_succ, Fin.val_castSucc, hs]
    · have hle : foldCoord (U.n + 1) (e.2.val + 1) ≤ foldCoord (U.n + 1) e.2.val := by
        omega
      simp only [min_eq_right hle]
      simp only [Fin.succ_mk, Fin.castSucc_mk]
      simp only [Fin.val_succ, Fin.val_castSucc, hs]
      ring

/-- Squared-gradient transport on every native edge.  Collapsed edges and
orientation reversal are both retained exactly. -/
theorem foldedGradient_sq (U : Rect) (f : Vertex U → ℝ) (e : Edge (reflectedTriple U)) :
    foldedGradient U f e ^ 2 =
      gradient (reflectedTriple U) (fun x => f (foldVertex U x)) e ^ 2 := by
  cases e with
  | inl e => exact foldedGradient_sq_h U f e
  | inr e => exact foldedGradient_sq_v U f e

private lemma coord_mem_three {N x w : ℕ} (hw : w < N) (hx : x < 3 * N)
    (h : foldCoord N x = w) :
    x = N - 1 - w ∨ x = N + w ∨ x = 3 * N - 1 - w := by
  unfold foldCoord at h
  split_ifs at h <;> omega

private lemma edgeStart_mem_three {N i k : ℕ} (hi : i + 1 < 3 * N) (_hk : k < N - 1)
    (hne : foldCoord N i ≠ foldCoord N (i + 1))
    (h : min (foldCoord N i) (foldCoord N (i + 1)) = k) :
    i = N - 2 - k ∨ i = N + k ∨ i = 3 * N - 2 - k := by
  rcases le_total (foldCoord N i) (foldCoord N (i + 1)) with hle | hle
  · rw [min_eq_left hle] at h
    unfold foldCoord at h hle hne
    split_ifs at h hle hne <;> omega
  · rw [min_eq_right hle] at h
    unfold foldCoord at h hle hne
    split_ifs at h hle hne <;> omega

/-- A horizontal target bond has at most three source bonds in its gradient
coordinate and three in its transverse coordinate.  Seams are omitted by the
optional transport, so the whole fibre has at most nine bonds. -/
theorem card_foldHEdge_fiber_le_nine (U : Rect) (w : HEdge U) :
    (Finset.univ.filter fun e : HEdge (reflectedTriple U) => foldHEdge U e = some w).card ≤ 9 := by
  classical
  let sx : Finset ℕ := {(U.m + 1) - 2 - w.1.val, (U.m + 1) + w.1.val,
    3 * (U.m + 1) - 2 - w.1.val}
  let sy : Finset ℕ := {(U.n + 1) - 1 - w.2.val, (U.n + 1) + w.2.val,
    3 * (U.n + 1) - 1 - w.2.val}
  have hmaps : Set.MapsTo (fun e : HEdge (reflectedTriple U) => (e.1.val, e.2.val))
      (↑(Finset.univ.filter fun e : HEdge (reflectedTriple U) => foldHEdge U e = some w) : Set _)
      (↑(sx ×ˢ sy) : Set _) := by
    intro e he
    have hfold := (Finset.mem_filter.1 he).2
    have hi : e.1.val + 1 < 3 * (U.m + 1) := by
      have h := e.1.isLt
      change e.1.val < 3 * (U.m + 1) - 1 at h
      omega
    have hx : e.2.val < 3 * (U.n + 1) := by
      have h := e.2.isLt
      change e.2.val < (3 * (U.n + 1) - 1) + 1 at h
      omega
    simp only [foldHEdge, foldEdgeCoord] at hfold
    split_ifs at hfold with hc
    have hw' := Option.some.inj hfold
    have hxmin : min (foldCoord (U.m + 1) e.1.val)
          (foldCoord (U.m + 1) (e.1.val + 1)) = w.1.val := by
        exact congrArg (fun z : HEdge U => z.1.val) hw'
    have hy : foldCoord (U.n + 1) e.2.val = w.2.val := by
        exact congrArg (fun z : HEdge U => z.2.val) hw'
    have hxmem := edgeStart_mem_three hi w.1.isLt hc hxmin
    have hymem := coord_mem_three w.2.isLt hx hy
    simp only [Finset.mem_coe, Finset.mem_product]
    change e.1.val ∈ sx ∧ e.2.val ∈ sy
    simpa only [sx, sy, Finset.mem_insert, Finset.mem_singleton] using And.intro hxmem hymem
  have hinj : Set.InjOn (fun e : HEdge (reflectedTriple U) => (e.1.val, e.2.val))
      (↑(Finset.univ.filter fun e : HEdge (reflectedTriple U) => foldHEdge U e = some w) : Set _) := by
    intro e _ e' _ h
    apply Prod.ext
    · apply Fin.ext
      exact congrArg Prod.fst h
    · apply Fin.ext
      exact congrArg Prod.snd h
  calc
    _ ≤ (sx ×ˢ sy).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = sx.card * sy.card := Finset.card_product sx sy
    _ ≤ 3 * 3 := Nat.mul_le_mul (Finset.card_le_three) (Finset.card_le_three)
    _ = 9 := by norm_num

/-- The same nine-fibre bound for vertical bonds, with the gradient and
transverse coordinates interchanged. -/
theorem card_foldVEdge_fiber_le_nine (U : Rect) (w : VEdge U) :
    (Finset.univ.filter fun e : VEdge (reflectedTriple U) => foldVEdge U e = some w).card ≤ 9 := by
  classical
  let sx : Finset ℕ := {(U.m + 1) - 1 - w.1.val, (U.m + 1) + w.1.val,
    3 * (U.m + 1) - 1 - w.1.val}
  let sy : Finset ℕ := {(U.n + 1) - 2 - w.2.val, (U.n + 1) + w.2.val,
    3 * (U.n + 1) - 2 - w.2.val}
  have hmaps : Set.MapsTo (fun e : VEdge (reflectedTriple U) => (e.1.val, e.2.val))
      (↑(Finset.univ.filter fun e : VEdge (reflectedTriple U) => foldVEdge U e = some w) : Set _)
      (↑(sx ×ˢ sy) : Set _) := by
    intro e he
    have hfold := (Finset.mem_filter.1 he).2
    have hi : e.2.val + 1 < 3 * (U.n + 1) := by
      have h := e.2.isLt
      change e.2.val < 3 * (U.n + 1) - 1 at h
      omega
    have hxbound : e.1.val < 3 * (U.m + 1) := by
      have h := e.1.isLt
      change e.1.val < (3 * (U.m + 1) - 1) + 1 at h
      omega
    simp only [foldVEdge, foldEdgeCoord] at hfold
    split_ifs at hfold with hc
    have hw' := Option.some.inj hfold
    have hxval : foldCoord (U.m + 1) e.1.val = w.1.val := by
      exact congrArg (fun z : VEdge U => z.1.val) hw'
    have hymin : min (foldCoord (U.n + 1) e.2.val)
        (foldCoord (U.n + 1) (e.2.val + 1)) = w.2.val := by
      exact congrArg (fun z : VEdge U => z.2.val) hw'
    have hxmem := coord_mem_three w.1.isLt hxbound hxval
    have hymem := edgeStart_mem_three hi w.2.isLt hc hymin
    simp only [Finset.mem_coe, Finset.mem_product]
    change e.1.val ∈ sx ∧ e.2.val ∈ sy
    simpa only [sx, sy, Finset.mem_insert, Finset.mem_singleton] using And.intro hxmem hymem
  have hinj : Set.InjOn (fun e : VEdge (reflectedTriple U) => (e.1.val, e.2.val))
      (↑(Finset.univ.filter fun e : VEdge (reflectedTriple U) => foldVEdge U e = some w) : Set _) := by
    intro e _ e' _ h
    apply Prod.ext
    · apply Fin.ext
      exact congrArg Prod.fst h
    · apply Fin.ext
      exact congrArg Prod.snd h
  calc
    _ ≤ (sx ×ˢ sy).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = sx.card * sy.card := Finset.card_product sx sy
    _ ≤ 3 * 3 := Nat.mul_le_mul (Finset.card_le_three) (Finset.card_le_three)
    _ = 9 := by norm_num

private lemma foldedGradient_h_of_eq (U : Rect) (f : Vertex U → ℝ)
    (e : HEdge (reflectedTriple U)) (w : HEdge U) (h : foldHEdge U e = some w) :
    foldedGradient U f (Sum.inl e) = gradient U f (Sum.inl w) := by
  simp [foldedGradient, foldEdge, h]

private lemma foldedGradient_v_of_eq (U : Rect) (f : Vertex U → ℝ)
    (e : VEdge (reflectedTriple U)) (w : VEdge U) (h : foldVEdge U e = some w) :
    foldedGradient U f (Sum.inr e) = gradient U f (Sum.inr w) := by
  simp [foldedGradient, foldEdge, h]

private lemma sum_foldOption_le_18 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (g : ι → Option κ) (a : ι → ℝ) (b : κ → ℝ)
    (hb : ∀ k, 0 ≤ b k)
    (hnone : ∀ i, g i = none → a i = 0)
    (hsome : ∀ i k, g i = some k → a i ≤ 2 * b k)
    (hcard : ∀ k, (Finset.univ.filter fun i => g i = some k).card ≤ 9) :
    (∑ i, a i) ≤ 18 * ∑ k, b k := by
  classical
  let B : Option κ → ℝ
    | none => 0
    | some k => 18 * b k
  calc
    (∑ i, a i) = ∑ o : Option κ, ∑ i ∈ Finset.univ.filter (fun i => g i = o), a i := by
      rw [Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
        (t := (Finset.univ : Finset (Option κ))) (g := g)
        (fun _ _ => Finset.mem_univ _)]
    _ ≤ ∑ o, B o := by
      apply Finset.sum_le_sum
      intro o _
      cases o with
      | none =>
          change (∑ i ∈ Finset.univ.filter (fun i => g i = none), a i) ≤ 0
          have hz : (∑ i ∈ Finset.univ.filter (fun i => g i = none), a i) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            exact hnone i (Finset.mem_filter.1 hi).2
          exact hz.le
      | some k =>
          change (∑ i ∈ Finset.univ.filter (fun i => g i = some k), a i) ≤ 18 * b k
          calc
            _ ≤ ∑ i ∈ Finset.univ.filter (fun i => g i = some k), 2 * b k := by
              apply Finset.sum_le_sum
              intro i hi
              exact hsome i k (Finset.mem_filter.1 hi).2
            _ = ((Finset.univ.filter fun i => g i = some k).card : ℝ) * (2 * b k) := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (9 : ℝ) * (2 * b k) := by
              apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) (hb k))
              exact_mod_cast hcard k
            _ = 18 * b k := by ring
    _ = 18 * ∑ k, b k := by
      rw [Fintype.sum_option]
      simp only [B, zero_add, Finset.mul_sum]

/-- Horizontal native weighted energy after reflection.  The factor is nine
bond fibres times the transverse endpoint-weight factor two. -/
theorem horizontalEnergy_fold_le_18 (U : Rect) (f : Vertex U → ℝ) :
    horizontalEnergy (reflectedTriple U) (gradient (reflectedTriple U) (fun x => f (foldVertex U x))) ≤
      18 * horizontalEnergy U (gradient U f) := by
  let a : HEdge (reflectedTriple U) → ℝ := fun e =>
    coordWeight (reflectedTriple U).n e.2 * foldedGradient U f (Sum.inl e) ^ 2
  let b : HEdge U → ℝ := fun w =>
    coordWeight U.n w.2 * gradient U f (Sum.inl w) * gradient U f (Sum.inl w)
  have hsum : (∑ e, a e) ≤ 18 * ∑ w, b w := by
    apply sum_foldOption_le_18 (foldHEdge U) a b
    · intro w
      have hg : 0 ≤ gradient U f (Sum.inl w) * gradient U f (Sum.inl w) := mul_self_nonneg _
      simpa only [b, mul_assoc] using mul_nonneg (coordWeight_pos _).le hg
    · intro e he
      simp [a, foldedGradient, foldEdge, he]
    · intro e w he
      have hw := coordWeight_le_two_coordWeight (reflectedTriple U).n U.n e.2 w.2
      have hg := foldedGradient_h_of_eq U f e w he
      change a e ≤ 2 * b w
      unfold a b
      rw [hg]
      calc
        _ ≤ (2 * coordWeight U.n w.2) * gradient U f (Sum.inl w) ^ 2 :=
          mul_le_mul_of_nonneg_right hw (sq_nonneg _)
        _ = _ := by ring
    · exact card_foldHEdge_fiber_le_nine U
  calc
    _ = ∑ e, a e := by
      unfold horizontalEnergy a
      apply Finset.sum_congr rfl
      intro e _
      have hs := foldedGradient_sq_h U f e
      calc
        _ = coordWeight (reflectedTriple U).n e.2 *
            gradient (reflectedTriple U) (fun x => f (foldVertex U x)) (Sum.inl e) ^ 2 := by ring
        _ = _ := by rw [← hs]
    _ ≤ 18 * ∑ w, b w := hsum
    _ = 18 * horizontalEnergy U (gradient U f) := by
      rw [horizontalEnergy, Finset.mul_sum]

/-- Vertical native weighted energy after reflection, including collapsed
horizontal-coordinate seams and exact transverse weights. -/
theorem verticalEnergy_fold_le_18 (U : Rect) (f : Vertex U → ℝ) :
    verticalEnergy (reflectedTriple U) (gradient (reflectedTriple U) (fun x => f (foldVertex U x))) ≤
      18 * verticalEnergy U (gradient U f) := by
  let a : VEdge (reflectedTriple U) → ℝ := fun e =>
    coordWeight (reflectedTriple U).m e.1 * foldedGradient U f (Sum.inr e) ^ 2
  let b : VEdge U → ℝ := fun w =>
    coordWeight U.m w.1 * gradient U f (Sum.inr w) * gradient U f (Sum.inr w)
  have hsum : (∑ e, a e) ≤ 18 * ∑ w, b w := by
    apply sum_foldOption_le_18 (foldVEdge U) a b
    · intro w
      have hg : 0 ≤ gradient U f (Sum.inr w) * gradient U f (Sum.inr w) := mul_self_nonneg _
      simpa only [b, mul_assoc] using mul_nonneg (coordWeight_pos _).le hg
    · intro e he
      simp [a, foldedGradient, foldEdge, he]
    · intro e w he
      have hw := coordWeight_le_two_coordWeight (reflectedTriple U).m U.m e.1 w.1
      have hg := foldedGradient_v_of_eq U f e w he
      change a e ≤ 2 * b w
      unfold a b
      rw [hg]
      calc
        _ ≤ (2 * coordWeight U.m w.1) * gradient U f (Sum.inr w) ^ 2 :=
          mul_le_mul_of_nonneg_right hw (sq_nonneg _)
        _ = _ := by ring
    · exact card_foldVEdge_fiber_le_nine U
  calc
    _ = ∑ e, a e := by
      unfold verticalEnergy a
      apply Finset.sum_congr rfl
      intro e _
      have hs := foldedGradient_sq_v U f e
      calc
        _ = coordWeight (reflectedTriple U).m e.1 *
            gradient (reflectedTriple U) (fun x => f (foldVertex U x)) (Sum.inr e) ^ 2 := by ring
        _ = _ := by rw [← hs]
    _ ≤ 18 * ∑ w, b w := hsum
    _ = 18 * verticalEnergy U (gradient U f) := by
      rw [verticalEnergy, Finset.mul_sum]

/-- Full native positive-bond Dirichlet energy after reflection.  Both axes,
all collapsed seams, orientation reversals, and endpoint half-weights are
retained; no free-cube or solenoidal hypothesis is used. -/
theorem unnormalizedEnergy_fold_le_18 (U : Rect) (f : Vertex U → ℝ) :
    unnormalizedEnergy (reflectedTriple U)
        (gradient (reflectedTriple U) (fun x => f (foldVertex U x))) ≤
      18 * unnormalizedEnergy U (gradient U f) := by
  rw [unnormalizedEnergy_eq, unnormalizedEnergy_eq, mul_add]
  exact add_le_add (horizontalEnergy_fold_le_18 U f) (verticalEnergy_fold_le_18 U f)

end

end SquareIce.CellGrid.Rect
