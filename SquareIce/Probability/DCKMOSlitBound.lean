import SquareIce.Probability.DCKMOSlitAligned

/-!
# The strip slit bound

For nearby slits, a common interval contains both after an even
translation. For distant slits, reflecting a high crossing in space
and height gives a low crossing with the opposite order of endpoints.
This is the displacement argument of DCKMO Proposition 3.4.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology SimpleGraph
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOStripBoundary SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing
open SlitCrossingFamilies

/-- Clipped strip crossings with prescribed bottom and top intervals. -/
def offsetSlitPaths {n : ℕ} (w b t : ℤ) : Set (ClippedStripCrossing n) :=
  {p | p.start.1 ∈ Set.Icc b (b + w) ∧ p.finish.1 ∈ Set.Icc t (t + w)}

/-- High crossings from a bottom slit to a displaced top slit. -/
def offsetSlitHighEvent {n : ℕ} {f : stripFaces n → ℤ} (w i t : ℤ) : Set (StripHeights f) :=
  clippedStripCrossingEvent (offsetSlitPaths w 0 i) (Set.Ici t)

private theorem stripRowTrace_le_two_of_slit_endpoint {n : ℕ} {f : stripFaces n → ℤ}
    (hf : IsHeightOn (stripFaces n) f) (X : stripBoundary n) {b w : ℤ}
    (hflat : ∀ Y : stripBoundary n, Y.1.2 = X.1.2 → Y.1.1 ∉ Set.Icc b (b + w) →
      stripRowTrace f Y = (Y.1.1 + Y.1.2) % 2)
    (hX : X.1.1 = b ∨ X.1.1 = b + w) : stripRowTrace f X ≤ 2 := by
  have h (Y : stripBoundary n) (hY : Y.1.2 = X.1.2) (hout : Y.1.1 ∉ Set.Icc b (b + w))
      (hXY : ColoringAdjacent X.1 Y.1) : stripRowTrace f X ≤ 2 := by
    have hstep := hf (v := ⟨X.1, stripBoundary_subset_stripFaces n X.2⟩)
      (w := ⟨Y.1, stripBoundary_subset_stripFaces n Y.2⟩) hXY
    have hle := (abs_le.mp hstep.le).2
    change stripRowTrace f X - stripRowTrace f Y ≤ 1 at hle
    rw [hflat Y hY hout] at hle
    omega
  rcases hX with hX | hX
  · let Y : stripBoundary n := ⟨(X.1.1 - 1, X.1.2), X.2⟩
    apply h Y rfl
    · intro hY
      have hh : b ≤ X.1.1 - 1 := hY.1
      omega
    · exact Or.inr (Or.inl (Prod.ext (by change X.1.1 - 1 + 1 = X.1.1; omega) rfl))
  · let Y : stripBoundary n := ⟨east X.1, X.2⟩
    apply h Y rfl
    · intro hY
      have hh : X.1.1 + 1 ≤ b + w := hY.2
      omega
    · exact Or.inl rfl

private theorem offsetSlit_row_flat {n : ℕ} {f : stripFaces n → ℤ} {w i k b : ℤ}
    (hξ : stripRowTrace f ∈ cappedSlitBoundaries n (Finset.Icc 0 w) (Finset.Icc i (i + w)) k)
    {X : stripBoundary n}
    (hrow : (X.1.2 = 0 ∧ b = 0) ∨ (X.1.2 = (n : ℤ) ∧ b = i))
    (Y : stripBoundary n) (hY : Y.1.2 = X.1.2) (hYout : Y.1.1 ∉ Set.Icc b (b + w)) :
    stripRowTrace f Y = (Y.1.1 + Y.1.2) % 2 := by
  apply hξ.2.1
  rcases hrow with ⟨hrow, rfl⟩ | ⟨hrow, rfl⟩
  · exact Or.inl ⟨hY.trans hrow, fun h => hYout (by simpa only [Set.mem_Icc, zero_add] using Finset.mem_Icc.mp h)⟩
  · exact Or.inr ⟨hY.trans hrow, fun h => hYout (Finset.mem_Icc.mp h)⟩

private theorem stripHeightExtension_eq_rowTrace {n : ℕ} {f : stripFaces n → ℤ}
    (g : StripHeights f) (X : stripBoundary n) :
    stripHeightExtension g.1 X.1 = stripRowTrace f X := by
  rw [stripHeightExtension, dif_pos (stripBoundary_subset_stripFaces n X.2)]
  exact g.2.2.2 _ X.2

private theorem offsetSlitHighEvent_eq_empty_of_small_width {n : ℕ} {f : stripFaces n → ℤ} {w i k t : ℤ}
    (hw : w ≤ 1) (ht : 2 < t) (hf : IsHeightOn (stripFaces n) f)
    (hξ : stripRowTrace f ∈ cappedSlitBoundaries n (Finset.Icc 0 w) (Finset.Icc i (i + w)) k) :
    offsetSlitHighEvent (f := f) w i t = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro g hg
  obtain ⟨p, hp, hh⟩ := hg
  let X : stripBoundary n := ⟨p.start, Or.inl p.start_row⟩
  have hX : X.1.1 = 0 ∨ X.1.1 = 0 + w := by
    have h : 0 ≤ X.1.1 ∧ X.1.1 ≤ 0 + w := hp.1
    omega
  have hsmall := stripRowTrace_le_two_of_slit_endpoint hf X
    (offsetSlit_row_flat hξ (Or.inl ⟨p.start_row, rfl⟩)) hX
  have h : t ≤ stripHeightExtension g.1 X.1 := hh p.start p.walk.start_mem_support
  rw [stripHeightExtension_eq_rowTrace] at h
  omega

private theorem offsetSlit_near_mem_aligned {n : ℕ} {f : stripFaces n → ℤ} {w i k : ℤ}
    (hi : -w ≤ i ∧ i ≤ w)
    (hf : IsHeightOn (stripFaces n) f) (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hξ : stripRowTrace f ∈ cappedSlitBoundaries n (Finset.Icc 0 w) (Finset.Icc i (i + w)) k) :
    stripRowTrace (transportStripHeight (2 * w) (Equiv.refl ℤ) f) ∈
      cappedSlitBoundaries n (slitIndexSet (4 * w) 0) (slitIndexSet (4 * w) 0) k := by
  let F := transportStripHeight (2 * w) (Equiv.refl ℤ) f
  have hF := isHeightOn_transportStripHeight (2 * w) (Equiv.refl ℤ) (fun _ _ => rfl) hf
  have hP := parity_transportStripHeight (show Even (2 * w) from ⟨w, by omega⟩)
    (Equiv.refl ℤ) (fun _ => rfl) hfpar
  let Y (X : stripBoundary n) : stripBoundary n := ⟨(X.1.1 - 2 * w, X.1.2), X.2⟩
  have hY (X : stripBoundary n) : stripRowTrace F X = stripRowTrace f (Y X) := by
    change f ⟨(X.1.1 + -(2 * w), X.1.2), _⟩ = f ⟨(X.1.1 - 2 * w, X.1.2), _⟩
    exact congrArg f (Subtype.ext (Prod.ext (by change X.1.1 + -(2 * w) = X.1.1 - 2 * w; omega) rfl))
  refine ⟨fun X => (hY X).trans_le (hξ.1 (Y X)), ?_, ⟨F, hF, hP, fun _ => rfl⟩⟩
  intro X hX
  have hOut := hX.elim And.right And.right
  have hy : (Y X).1.1 ∉ Finset.Icc 0 w ∧ (Y X).1.1 ∉ Finset.Icc i (i + w) := by
    simp only [slitIndexSet, Finset.mem_Icc, zero_mul, zero_add, one_mul] at hOut
    simp only [Finset.mem_Icc]
    change ¬ (0 ≤ X.1.1 - 2 * w ∧ X.1.1 - 2 * w ≤ w) ∧
      ¬ (i ≤ X.1.1 - 2 * w ∧ X.1.1 - 2 * w ≤ i + w)
    omega
  have hflat := hξ.2.1 (Y X) (X.2.elim (fun h => Or.inl ⟨h, hy.1⟩) (fun h => Or.inr ⟨h, hy.2⟩))
  rw [hY, hflat]
  change (X.1.1 - 2 * w + X.1.2) % 2 = (X.1.1 + X.1.2) % 2
  omega

private theorem offsetSlit_near_probability_le {n M : ℕ} {f : stripFaces n → ℤ} {w i k : ℤ}
    (hw : 1 < w) (hn : 68 * w ≤ (n : ℤ)) (hi : -w ≤ i ∧ i ≤ w) (hk : 44 ≤ k) (hke : Even k)
    (hf : IsHeightOn (stripFaces n) f) (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hξ : stripRowTrace f ∈ cappedSlitBoundaries n (Finset.Icc 0 w) (Finset.Icc i (i + w)) k)
    (hfbound : ∀ x, x.1.2 = 0 → |f x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights f)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability hf hfpar hfbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    (ν : Measure (StripHeights f)).real (offsetSlitHighEvent w i ((3 * k + 3) / 4)) ≤ 1 - 1 / 7776 := by
  let F := transportStripHeight (2 * w) (Equiv.refl ℤ) f
  have hd : Even (2 * w) := ⟨w, by omega⟩
  have hF := isHeightOn_transportStripHeight (2 * w) (Equiv.refl ℤ) (fun _ _ => rfl) hf
  have hP := parity_transportStripHeight hd (Equiv.refl ℤ) (fun _ => rfl) hfpar
  have hB (x : stripFaces n) (hx : x.1.2 = 0) : |F x| ≤ (M : ℤ) :=
    hfbound (horizontalShiftStrip (-(2 * w)) x) hx
  obtain ⟨νF, ψ, hψ, hνF⟩ := exists_referenceStripProbability_subseq hF hP hB
  have hpaths (p : ClippedStripCrossing n) (hp : p ∈ offsetSlitPaths w 0 i) :
      p.horizontalMotion false (2 * w) ∈ clippedSlitPaths (4 * w) 0 Set.univ := by
    have hs : 0 ≤ p.start.1 ∧ p.start.1 ≤ w := by simpa only [Set.mem_Icc, zero_add] using hp.1
    have ht : i ≤ p.finish.1 ∧ p.finish.1 ≤ i + w := hp.2
    refine ⟨?_, ?_, fun _ _ => Set.mem_univ _⟩
    · change 0 * (4 * w) ≤ p.start.1 + 2 * w ∧ p.start.1 + 2 * w ≤ (0 + 1) * (4 * w)
      omega
    · change 0 * (4 * w) ≤ p.finish.1 + 2 * w ∧ p.finish.1 + 2 * w ≤ (0 + 1) * (4 * w)
      omega
  refine (clippedStripCrossingEvent_limit_transport_le false hd (Equiv.refl ℤ) (fun _ _ => rfl)
    (fun _ => rfl) hf hfpar hfbound hφ hν rfl hF hP hB hψ hνF _ _
    (Set.Ici ((3 * k + 3) / 4)) (Set.Ici ((3 * k + 3) / 4)) hpaths (fun _ hx => hx)).trans ?_
  exact aligned_even_slit_probability_le ⟨2 * w, by omega⟩ (by omega) (by omega) hk hke hF hP
    (offsetSlit_near_mem_aligned hi hf hfpar hξ) hB hψ hνF

private theorem reflected_offsetSlit_rows_le {n : ℕ} {f : stripFaces n → ℤ} {w i k : ℤ}
    (hw : 0 ≤ w) (hi : i < -w ∨ w < i) (hk : 44 ≤ k) (hke : Even k)
    (hf : IsHeightOn (stripFaces n) f) (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hξ : stripRowTrace f ∈ cappedSlitBoundaries n (Finset.Icc 0 w) (Finset.Icc i (i + w)) k)
    (X : stripBoundary n) :
    let m := if 0 < i then w else 0
    stripRowTrace f ⟨(2 * m - X.1.1, X.1.2), X.2⟩ ≤ k - stripRowTrace f X := by
  intro m
  let Y : stripBoundary n := ⟨(2 * m - X.1.1, X.1.2), X.2⟩
  change stripRowTrace f Y ≤ k - stripRowTrace f X
  have hXk := hξ.1 X
  have hYk := hξ.1 Y
  have hXe := hfpar ⟨X.1, stripBoundary_subset_stripFaces n X.2⟩
  have hYe := hfpar ⟨Y.1, stripBoundary_subset_stripFaces n Y.2⟩
  change stripRowTrace f X % 2 = (X.1.1 + X.1.2) % 2 at hXe
  change stripRowTrace f Y % 2 = (2 * m - X.1.1 + X.1.2) % 2 at hYe
  have hEven := Int.even_iff.mp hke
  obtain ⟨b, hrow⟩ : ∃ b, (X.1.2 = 0 ∧ b = 0) ∨ (X.1.2 = (n : ℤ) ∧ b = i) :=
    X.2.elim (fun h => ⟨0, Or.inl ⟨h, rfl⟩⟩) (fun h => ⟨i, Or.inr ⟨h, rfl⟩⟩)
  have hflat := offsetSlit_row_flat hξ hrow
  by_cases hx : X.1.1 ∈ Set.Icc b (b + w)
  · by_cases hy : Y.1.1 ∈ Set.Icc b (b + w)
    · change b ≤ X.1.1 ∧ X.1.1 ≤ b + w at hx
      change b ≤ 2 * m - X.1.1 ∧ 2 * m - X.1.1 ≤ b + w at hy
      have he : X.1.1 = m ∧ (X.1.1 = b ∨ X.1.1 = b + w) := by
        have hbi : b = 0 ∨ b = i := hrow.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
        rcases hi with hi | hi
        · have hm : m = 0 := if_neg (by omega)
          rcases hbi with rfl | rfl <;> omega
        · have hm : m = w := if_pos (by omega)
          rcases hbi with rfl | rfl <;> omega
      have heq : Y = X := Subtype.ext (Prod.ext (by change 2 * m - X.1.1 = X.1.1; omega) rfl)
      have h₂ := stripRowTrace_le_two_of_slit_endpoint hf X hflat he.2
      rw [heq]
      omega
    · have h := hflat Y rfl hy
      change stripRowTrace f Y = (2 * m - X.1.1 + X.1.2) % 2 at h
      omega
  · have h := hflat X rfl hx
    omega

private theorem offsetSlit_far_probability_le_half {n M : ℕ} {f : stripFaces n → ℤ} {w i k : ℤ}
    (hn : 0 < n) (hw : 0 ≤ w) (hi : i < -w ∨ w < i) (hk : 44 ≤ k) (hke : Even k)
    (hf : IsHeightOn (stripFaces n) f) (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hξ : stripRowTrace f ∈ cappedSlitBoundaries n (Finset.Icc 0 w) (Finset.Icc i (i + w)) k)
    (hfbound : ∀ x, x.1.2 = 0 → |f x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights f)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability hf hfpar hfbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    (ν : Measure (StripHeights f)).real (offsetSlitHighEvent w i ((3 * k + 3) / 4)) ≤ 1 / 2 := by
  let m := if 0 < i then w else 0
  let t := (3 * k + 3) / 4
  let P := offsetSlitPaths (n := n) w 0 i
  let Q := offsetSlitPaths (n := n) w (2 * m - w) (2 * m - i - w)
  let F := transportStripHeight (2 * m) (Equiv.refl ℤ) f true
  let G := transportStripHeight 0 (stripHeightReflection k) f
  have hd : Even (2 * m) := ⟨m, by omega⟩
  have heven : Even (0 : ℤ) := by norm_num
  have hF := isHeightOn_transportStripHeight (2 * m) (Equiv.refl ℤ) (fun _ _ => rfl) hf true
  have hFP := parity_transportStripHeight hd (Equiv.refl ℤ) (fun _ => rfl) hfpar true
  have hFB (x : stripFaces n) (hx : x.1.2 = 0) : |F x| ≤ (M : ℤ) :=
    hfbound ⟨(2 * m - x.1.1, x.1.2), ⟨Set.mem_univ _, x.2.2⟩⟩ hx
  have hG := isHeightOn_transportStripHeight 0 (stripHeightReflection k) (stripHeightReflection_abs_sub k) hf
  have hGP := parity_transportStripHeight heven (stripHeightReflection k) (stripHeightReflection_mod_two hke) hfpar
  have hGref (x : stripFaces n) : G x = k - f x := transportStripHeight_reflect_zero_apply k f x
  have hGB (x : stripFaces n) (hx : x.1.2 = 0) : |G x| ≤ ((k.toNat + M : ℕ) : ℤ) := by
    rw [hGref, Nat.cast_add, Int.toNat_of_nonneg (by omega)]
    exact (abs_sub_le _ _ _ : |k - f x| ≤ |k - 0| + |0 - f x|).trans
      (by simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (show 0 ≤ k by omega)]
        using add_le_add_right (hfbound x hx) k)
  obtain ⟨νF, ψ, hψ, hνF⟩ := exists_referenceStripProbability_subseq hF hFP hFB
  obtain ⟨νG, χ, hχ, hνG⟩ := exists_referenceStripProbability_subseq hG hGP hGB
  have hPQ (p : ClippedStripCrossing n) (hp : p ∈ P) : p.horizontalMotion true (2 * m) ∈ Q := by
    have hs : 0 ≤ p.start.1 ∧ p.start.1 ≤ 0 + w := hp.1
    have ht : i ≤ p.finish.1 ∧ p.finish.1 ≤ i + w := hp.2
    constructor
    · change 2 * m - w ≤ 2 * m - p.start.1 ∧ 2 * m - p.start.1 ≤ 2 * m - w + w
      omega
    · change 2 * m - i - w ≤ 2 * m - p.finish.1 ∧ 2 * m - p.finish.1 ≤ 2 * m - i - w + w
      omega
  have h₁ := clippedStripCrossingEvent_limit_transport_le true hd (Equiv.refl ℤ) (fun _ _ => rfl)
    (fun _ => rfl) hf hfpar hfbound hφ hν rfl hF hFP hFB hψ hνF P Q (Set.Ici t) (Set.Ici t)
    hPQ (fun _ hx => hx)
  have hrows (x : stripFaces n) (hx : x.1 ∈ stripBoundary n) : F x ≤ G x := by
    rw [hGref]
    exact reflected_offsetSlit_rows_le hw hi hk hke hf hfpar hξ ⟨x.1, hx⟩
  have h₂ := clippedStripCrossingEvent_limit_cbc hF hG hFP hGP hFB hGB hψ hχ hνF hνG hrows Q t
  have hback : f = transportStripHeight 0 (stripHeightReflection k) G := by
    funext x
    rw [transportStripHeight_reflect_zero_apply, hGref, sub_sub_cancel]
  have h₃ := clippedStripCrossingEvent_limit_transport_le false heven (stripHeightReflection k)
    (stripHeightReflection_abs_sub k) (stripHeightReflection_mod_two hke) hG hGP hGB hχ hνG
    hback hf hfpar hfbound hφ hν Q Q (Set.Ici t) (Set.Iic (k / 4))
    (fun p hp => by
      change (p.start.1 + 0 ∈ Set.Icc _ _) ∧ (p.finish.1 + 0 ∈ Set.Icc _ _)
      change p.start.1 ∈ Set.Icc (2 * m - w) (2 * m - w + w) ∧
        p.finish.1 ∈ Set.Icc (2 * m - i - w) (2 * m - i - w + w) at hp
      simpa only [add_zero] using hp)
    (fun x hx => by change k - x ≤ k / 4; change t ≤ x at hx; dsimp only [t] at hx; omega)
  let μ : Measure (StripHeights f) := ν
  let H := clippedStripCrossingEvent (ref := f) P (Set.Ici t)
  let L := clippedStripCrossingEvent (ref := f) Q (Set.Iic (k / 4))
  have hHL : μ.real H ≤ μ.real L := h₁.trans (h₂.trans h₃)
  have hdis : Disjoint H L := by
    refine Set.disjoint_left.mpr ?_
    intro g hg hl
    obtain ⟨p, hp, hh⟩ := hg
    obtain ⟨q, hq, hlow⟩ := hl
    have hp₀ : 0 ≤ p.start.1 ∧ p.start.1 ≤ 0 + w := hp.1
    have hp₁ : i ≤ p.finish.1 ∧ p.finish.1 ≤ i + w := hp.2
    have hq₀ : 2 * m - w ≤ q.start.1 ∧ q.start.1 ≤ 2 * m - w + w := hq.1
    have hq₁ : 2 * m - i - w ≤ q.finish.1 ∧ q.finish.1 ≤ 2 * m - i - w + w := hq.2
    have hord : (p.start.1 ≤ q.start.1 ∧ q.finish.1 ≤ p.finish.1) ∨
        (q.start.1 ≤ p.start.1 ∧ p.finish.1 ≤ q.finish.1) := by
      rcases hi with hi | hi
      · have hm : m = 0 := if_neg (by omega)
        omega
      · have hm : m = w := if_pos (by omega)
        omega
    have hab : p.start.2 < p.finish.2 := by rw [p.start_row, p.finish_row]; exact_mod_cast hn
    obtain ⟨x, hx, hx'⟩ := stripCrossings_intersect_of_reversed_order p.walk p.isPath hab
      (by simpa only [p.start_row, p.finish_row] using p.rows)
      (fun _ hx h => p.bottom _ hx (h.trans p.start_row))
      (fun _ hx h => p.top _ hx (h.trans p.finish_row)) q.walk
      (q.start_row.trans p.start_row.symm) (q.finish_row.trans p.finish_row.symm)
      (by simpa only [p.start_row, p.finish_row] using q.rows) hord
    have hh' : t ≤ stripHeightExtension g.1 x := hh x hx
    have hl' : stripHeightExtension g.1 x ≤ k / 4 := hlow x hx'
    dsimp only [t] at hh'
    omega
  have hu : μ.real H + μ.real L ≤ 1 := by
    rw [← measureReal_union hdis (measurableSet_clippedStripCrossingEvent Q measurableSet_Iic)]
    simpa only [probReal_univ] using measureReal_mono (μ := μ) (Set.subset_univ (H ∪ L))
  change μ.real H ≤ _
  linarith

/-- The uniform slit estimate for every top slit displacement and every
nonnegative width at most the strip height divided by 68. -/
theorem offset_even_slit_probability_le {n M : ℕ} {f : stripFaces n → ℤ} {w i k : ℤ}
    (hw : 0 ≤ w) (hn : 68 * w ≤ (n : ℤ)) (hk : 44 ≤ k) (hke : Even k)
    (hf : IsHeightOn (stripFaces n) f) (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hξ : stripRowTrace f ∈ cappedSlitBoundaries n (Finset.Icc 0 w) (Finset.Icc i (i + w)) k)
    (hfbound : ∀ x, x.1.2 = 0 → |f x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights f)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability hf hfpar hfbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    (ν : Measure (StripHeights f)).real (offsetSlitHighEvent w i ((3 * k + 3) / 4)) ≤ 1 - 1 / 7776 := by
  by_cases hwidth : w ≤ 1
  · rw [offsetSlitHighEvent_eq_empty_of_small_width hwidth (by omega) hf hξ, measureReal_empty]
    norm_num
  by_cases hi : -w ≤ i ∧ i ≤ w
  · exact offsetSlit_near_probability_le (by omega) hn hi hk hke hf hfpar hξ hfbound hφ hν
  exact (offsetSlit_far_probability_le_half (by omega) hw (by omega) hk hke hf hfpar hξ hfbound hφ hν).trans
    (by norm_num)

/-- The strip crossing event before clipping its row contacts. -/
def highSlitCrossingEvent {n : ℕ} {f : stripFaces n → ℤ} (w i t : ℤ) : Set (StripHeights f) :=
  {g | ∃ a b : Lattice, ∃ p : latticeGraph.Walk a b,
    a.2 = 0 ∧ b.2 = (n : ℤ) ∧ a.1 ∈ Set.Icc 0 w ∧ b.1 ∈ Set.Icc i (i + w) ∧
    ∀ x ∈ p.support, x ∈ stripFaces n ∧ t ≤ stripHeightExtension g.1 x}

/-- Clipping a high crossing retains its slit endpoints because no
off-slit face on either row can have height larger than one. -/
theorem highSlitCrossingEvent_eq_offsetSlitHighEvent {n : ℕ} {f : stripFaces n → ℤ} {w i k t : ℤ}
    (ht : 1 < t)
    (hξ : stripRowTrace f ∈ cappedSlitBoundaries n (Finset.Icc 0 w) (Finset.Icc i (i + w)) k) :
    highSlitCrossingEvent (f := f) w i t = offsetSlitHighEvent w i t := by
  ext g
  constructor
  · rintro ⟨a, b, p, ha, hb, _, _, hp⟩
    obtain ⟨u, v, q, hu, hv, hpath, hsub, _, hbot, htop⟩ :=
      exists_clipped_stripCrossing p.bypass p.bypass_isPath ha hb
    have hq (x : Lattice) (hx : x ∈ q.support) := hp x (p.support_bypass_subset_support (hsub hx))
    have hsu : u.1 ∈ Set.Icc 0 w := by
      by_contra h
      let U : stripBoundary n := ⟨u, Or.inl hu⟩
      have hflat := offsetSlit_row_flat hξ (X := U) (b := 0) (Or.inl ⟨hu, rfl⟩)
        U rfl (by simpa only [zero_add] using h)
      have hhigh : t ≤ stripHeightExtension g.1 U.1 := (hq u q.start_mem_support).2
      rw [stripHeightExtension_eq_rowTrace, hflat] at hhigh
      omega
    have hsv : v.1 ∈ Set.Icc i (i + w) := by
      by_contra h
      let V : stripBoundary n := ⟨v, Or.inr hv⟩
      have hflat := offsetSlit_row_flat hξ (X := V) (b := i) (Or.inr ⟨hv, rfl⟩) V rfl h
      have hhigh : t ≤ stripHeightExtension g.1 V.1 := (hq v q.end_mem_support).2
      rw [stripHeightExtension_eq_rowTrace, hflat] at hhigh
      omega
    refine ⟨⟨u, v, q, hu, hv, hpath, fun x hx => (hq x hx).1.2, hbot, htop⟩, ⟨?_, hsv⟩,
      fun x hx => (hq x hx).2⟩
    simpa only [zero_add] using hsu
  · rintro ⟨p, hp, hh⟩
    refine ⟨p.start, p.finish, p.walk, p.start_row, p.finish_row, ?_, hp.2,
      fun x hx => ⟨⟨Set.mem_univ _, p.rows x hx⟩, hh x hx⟩⟩
    simpa only [Set.mem_Icc, zero_add] using hp.1

/-- DCKMO Proposition 3.4 with `δ = 1/68` and `c = 1/7776`.
The integer threshold is the ceiling of `(1 - c) * k`. The estimate
holds for all admissible boundaries, including the greatest one. -/
theorem highSlitCrossing_probability_le {n M : ℕ} {f : stripFaces n → ℤ} {w i k : ℤ}
    (hw : 0 ≤ w) (hn : 68 * w ≤ (n : ℤ)) (hk : 7776 ≤ k)
    (hf : IsHeightOn (stripFaces n) f) (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hξ : stripRowTrace f ∈ cappedSlitBoundaries n (Finset.Icc 0 w) (Finset.Icc i (i + w)) k)
    (hfbound : ∀ x, x.1.2 = 0 → |f x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights f)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability hf hfpar hfbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    (ν : Measure (StripHeights f)).real (highSlitCrossingEvent w i ((7775 * k + 7775) / 7776)) ≤
      1 - 1 / 7776 := by
  let K := 2 * ((k + 1) / 2)
  have hkK : k ≤ K := by dsimp only [K]; omega
  have hK : Even K := ⟨(k + 1) / 2, by dsimp only [K]; omega⟩
  have hξK : stripRowTrace f ∈ cappedSlitBoundaries n (Finset.Icc 0 w) (Finset.Icc i (i + w)) K :=
    ⟨fun x => (hξ.1 x).trans hkK, hξ.2⟩
  have ht : (3 * K + 3) / 4 ≤ (7775 * k + 7775) / 7776 := by
    dsimp only [K]
    omega
  rw [highSlitCrossingEvent_eq_offsetSlitHighEvent (by omega) hξ]
  refine (measureReal_mono (show offsetSlitHighEvent w i ((7775 * k + 7775) / 7776) ⊆
      offsetSlitHighEvent w i ((3 * K + 3) / 4) from ?_)).trans ?_
  · rintro g ⟨p, hp, hh⟩
    exact ⟨p, hp, fun x hx => ht.trans (hh x hx)⟩
  · exact offset_even_slit_probability_le hw hn (by omega) hK hf hfpar hξK hfbound hφ hν

/-- The greatest slit boundary and its strip law realize the estimate
of DCKMO Proposition 3.4. The probability is a weak limit of the actual
uniform heights with that boundary. -/
theorem exists_greatestSlitProbability_high_crossing_le (n : ℕ) (w i k : ℤ)
    (hw : 0 ≤ w) (hn : 68 * w ≤ (n : ℤ)) (hk : 7776 ≤ k) :
    ∃ (f : stripFaces n → ℤ) (hf : IsHeightOn (stripFaces n) f)
      (hpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
      (hbound : ∀ x, x.1.2 = 0 → |f x| ≤ (k.toNat : ℤ))
      (ν : ProbabilityMeasure (StripHeights f)) (φ : ℕ → ℕ),
      IsGreatest (cappedSlitBoundaries n (Finset.Icc 0 w) (Finset.Icc i (i + w)) k) (stripRowTrace f) ∧
      StrictMono φ ∧
      Tendsto (fun j => referenceStripProbability hf hpar hbound (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν) ∧
      (ν : Measure (StripHeights f)).real (highSlitCrossingEvent w i ((7775 * k + 7775) / 7776)) ≤
        1 - 1 / 7776 := by
  obtain ⟨ξ, hξ, _⟩ := existsUnique_greatest_slit_boundary n (Finset.Icc 0 w)
    (Finset.Icc i (i + w)) k (by omega)
  obtain ⟨f, hf, hpar, hrows⟩ := hξ.1.2.2
  have hF : IsGreatest (cappedSlitBoundaries n (Finset.Icc 0 w) (Finset.Icc i (i + w)) k)
      (stripRowTrace f) := by rwa [show stripRowTrace f = ξ from funext hrows]
  have hbound := greatestSlit_bottom_abs_le (by omega : 1 ≤ k) hF
  obtain ⟨ν, φ, hφ, hν⟩ := exists_referenceStripProbability_subseq hf hpar hbound
  exact ⟨f, hf, hpar, hbound, ν, φ, hF, hφ, hν,
    highSlitCrossing_probability_le hw hn hk hf hpar hF.1 hbound hφ hν⟩

end SquareIce.RaySpinka.DCKMOBoundaryPushing
