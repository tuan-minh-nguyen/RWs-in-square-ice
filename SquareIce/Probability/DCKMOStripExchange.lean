import SquareIce.Probability.DCKMOStripBlock

/-!
# Exchanging the heights between two common columns

Exchange two sampled heights between matching columns. The samples can
have different fixed traces and can occupy different strip rectangles.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SquareIce.RaySpinkaGeneralHeight

namespace SquareIce.DCKMOStripBoundary

/-- The trace of a height on column a agrees with the fixed strip height. -/
def matchesStripColumn {l r : ℤ} {n : ℕ} (h : stripRectangle l r n → ℤ)
    (g : stripFaces n → ℤ) (a : ℤ) : Prop :=
  ∀ x, x.1.1 = a → h x = g (Set.inclusion (stripRectangle_subset_stripFaces l r n) x)

private abbrev intoRectangle {l a b r : ℤ} {n : ℕ} {x : ℤ × ℤ}
    (hl : l ≤ a) (hr : b ≤ r) (hx : x.1 ∈ Set.Icc a b) (hy : x.2 ∈ Set.Icc 0 (n : ℤ)) :
    stripRectangle l r n :=
  ⟨x, ⟨hl.trans hx.1, hx.2.trans hr⟩, hy⟩

private noncomputable def exchangeBand {l₁ r₁ l₂ r₂ a b : ℤ} {n : ℕ} (hl : l₂ ≤ a) (hr : b ≤ r₂)
    (f : stripRectangle l₁ r₁ n → ℤ) (g : stripRectangle l₂ r₂ n → ℤ)
    (x : stripRectangle l₁ r₁ n) : ℤ :=
  if hx : x.1.1 ∈ Set.Icc a b then g (intoRectangle hl hr hx x.2.2) else f x

private theorem exchangeBand_mem {l₁ r₁ l₂ r₂ a b : ℤ} {n : ℕ} {hl : l₂ ≤ a} {hr : b ≤ r₂}
    {S : Set (stripRectangle l₁ r₁ n)} {f : stripRectangle l₁ r₁ n → ℤ}
    {T : Set (stripRectangle l₂ r₂ n)} {g : stripRectangle l₂ r₂ n → ℤ}
    (p : heightsWithTrace S f) (q : heightsWithTrace T g)
    (hcut : ∀ x (hx : x.1.1 ∈ Set.Icc a b),
      x.1.1 = a ∨ x.1.1 = b → q.1 (intoRectangle hl hr hx x.2.2) = p.1 x)
    (hfixed : ∀ x (hx : x.1.1 ∈ Set.Icc a b),
      x ∈ S → q.1 (intoRectangle hl hr hx x.2.2) = f x) :
    exchangeBand hl hr p.1 q.1 ∈ heightsWithTrace S f := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    have hdist : |x.1.1 - y.1.1| ≤ 1 := by
      simp only [ColoringAdjacent, east, north, Prod.ext_iff] at hxy
      rw [abs_le]
      rcases hxy with h | h | h | h <;> omega
    have hadj (u v : ℤ) (hu : u ∈ Set.Icc a b) (hv : v ∉ Set.Icc a b)
        (hd : |u - v| ≤ 1) : u = a ∨ u = b := by
      obtain ⟨_, _⟩ := hu
      have := abs_le.mp hd
      simp only [Set.mem_Icc, not_and_or, not_le] at hv
      omega
    unfold exchangeBand
    by_cases hx : x.1.1 ∈ Set.Icc a b <;> by_cases hy : y.1.1 ∈ Set.Icc a b
    · rw [dif_pos hx, dif_pos hy]
      exact q.2.1 (v := intoRectangle hl hr hx x.2.2)
        (w := intoRectangle hl hr hy y.2.2) hxy
    · rw [dif_pos hx, dif_neg hy, hcut x hx (hadj _ _ hx hy hdist)]
      exact p.2.1 hxy
    · rw [abs_sub_comm] at hdist
      rw [dif_neg hx, dif_pos hy, hcut y hy (hadj _ _ hy hx hdist)]
      exact p.2.1 hxy
    · rw [dif_neg hx, dif_neg hy]
      exact p.2.1 hxy
  · intro x
    unfold exchangeBand
    split
    · exact q.2.2.1 _
    · exact p.2.2.1 x
  · intro x hx
    unfold exchangeBand
    split
    · exact hfixed x ‹_› hx
    · exact p.2.2.2 x hx

/-- If both heights agree with the reference on one column in each of
the two sets, exchange their restrictions to the observation rectangle.
The sets of columns with common reference traces are preserved.
The involution is on the exact product of the conditioned height sets. -/
theorem exists_strip_exchange {l₁ r₁ l₂ r₂ s t u v : ℤ} {n : ℕ}
    {S : Set (stripRectangle l₁ r₁ n)} {f : stripRectangle l₁ r₁ n → ℤ}
    {T : Set (stripRectangle l₂ r₂ n)} {g : stripRectangle l₂ r₂ n → ℤ}
    (ref : stripFaces n → ℤ) {L R : Finset ℤ}
    (hL : ∀ a ∈ L, s ≤ a ∧ a ≤ u) (hR : ∀ b ∈ R, v ≤ b ∧ b ≤ t)
    (hs₁ : l₁ ≤ s) (ht₁ : t ≤ r₁) (hs₂ : l₂ ≤ s) (ht₂ : t ≤ r₂)
    (hfix₁ : ∀ x ∈ S, x.1.1 ∈ Set.Icc s t → x.1 ∈ stripBoundary n)
    (hfix₂ : ∀ x ∈ T, x.1.1 ∈ Set.Icc s t → x.1 ∈ stripBoundary n)
    (hrows₁ : ∀ x, x.1 ∈ stripBoundary n → x ∈ S ∧
      f x = ref (Set.inclusion (stripRectangle_subset_stripFaces l₁ r₁ n) x))
    (hrows₂ : ∀ x, x.1 ∈ stripBoundary n → x ∈ T ∧
      g x = ref (Set.inclusion (stripRectangle_subset_stripFaces l₂ r₂ n) x)) :
    ∀ (hsu : s ≤ u) (hvt : v ≤ t),
    let P := heightsWithTrace S f × heightsWithTrace T g
    let good (p : P) (z : ℤ) :=
      matchesStripColumn p.1.1 ref z ∧ matchesStripColumn p.2.1 ref z
    let G := {p : P // (∃ a ∈ L, good p a) ∧ ∃ b ∈ R, good p b}
    let i₁ := Set.inclusion (stripRectangle_subset n (hs₁.trans hsu) (hvt.trans ht₁))
    let i₂ := Set.inclusion (stripRectangle_subset n (hs₂.trans hsu) (hvt.trans ht₂))
    ∃ e : G → G, Function.Involutive e ∧
      ∀ p, (e p).1.1.1 ∘ i₁ = p.1.2.1 ∘ i₂ ∧ (e p).1.2.1 ∘ i₂ = p.1.1.1 ∘ i₁ := by
  classical
  intro hsu hvt P good G i₁ i₂
  let available (U : Finset ℤ) (p : P) := U.filter (good p)
  have havail (p : G) : (available L p.1).Nonempty ∧ (available R p.1).Nonempty := by
    simpa only [available, Finset.Nonempty, Finset.mem_filter] using p.2
  let a (p : G) := (available L p.1).min' (havail p).1
  let b (p : G) := (available R p.1).min' (havail p).2
  have ha (p : G) : a p ∈ L ∧ good p.1 (a p) :=
    Finset.mem_filter.mp (Finset.min'_mem _ _)
  have hb (p : G) : b p ∈ R ∧ good p.1 (b p) :=
    Finset.mem_filter.mp (Finset.min'_mem _ _)
  have hbounds (p : G) : s ≤ a p ∧ a p ≤ u ∧ v ≤ b p ∧ b p ≤ t :=
    ⟨(hL _ (ha p).1).1, (hL _ (ha p).1).2, (hR _ (hb p).1).1, (hR _ (hb p).1).2⟩
  let left₁ (p : G) := hs₁.trans (hbounds p).1
  let right₁ (p : G) := (hbounds p).2.2.2.trans ht₁
  let left₂ (p : G) := hs₂.trans (hbounds p).1
  let right₂ (p : G) := (hbounds p).2.2.2.trans ht₂
  have hinside (p : G) {x : ℤ} (hx : x ∈ Set.Icc (a p) (b p)) : x ∈ Set.Icc s t :=
    ⟨(hbounds p).1.trans hx.1, hx.2.trans (hbounds p).2.2.2⟩
  let replace (p : G) : P :=
    (⟨exchangeBand (left₂ p) (right₂ p) p.1.1.1 p.1.2.1,
      exchangeBand_mem p.1.1 p.1.2
        (fun x hx hc => by
          have h : good p.1 x.1.1 := hc.elim (fun e => e ▸ (ha p).2) (fun e => e ▸ (hb p).2)
          exact (h.2 _ rfl).trans (h.1 x rfl).symm)
        (fun x hx hS => by
          have h := hfix₁ x hS (hinside p hx)
          let y := intoRectangle (left₂ p) (right₂ p) hx x.2.2
          exact (p.1.2.2.2.2 y (hrows₂ y h).1).trans ((hrows₂ y h).2.trans (hrows₁ x h).2.symm))⟩,
    ⟨exchangeBand (left₁ p) (right₁ p) p.1.2.1 p.1.1.1,
      exchangeBand_mem p.1.2 p.1.1
        (fun x hx hc => by
          have h : good p.1 x.1.1 := hc.elim (fun e => e ▸ (ha p).2) (fun e => e ▸ (hb p).2)
          exact (h.1 _ rfl).trans (h.2 x rfl).symm)
        (fun x hx hT => by
          have h := hfix₂ x hT (hinside p hx)
          let y := intoRectangle (left₁ p) (right₁ p) hx x.2.2
          exact (p.1.1.2.2.2 y (hrows₁ y h).1).trans ((hrows₁ y h).2.trans (hrows₂ x h).2.symm))⟩)
  have hpreserve (p : G) (z : ℤ) : good (replace p) z ↔ good p.1 z := by
    by_cases hz : z ∈ Set.Icc (a p) (b p)
    · constructor <;> intro h
      · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · have hh := h.2 (intoRectangle (left₂ p) (right₂ p) (hx ▸ hz) x.2.2) hx
          simpa only [replace, exchangeBand, dif_pos (show x.1.1 ∈ Set.Icc (a p) (b p) from hx ▸ hz)]
            using hh
        · have hh := h.1 (intoRectangle (left₁ p) (right₁ p) (hx ▸ hz) x.2.2) hx
          simpa only [replace, exchangeBand, dif_pos (show x.1.1 ∈ Set.Icc (a p) (b p) from hx ▸ hz)]
            using hh
      · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · simpa only [replace, exchangeBand, dif_pos (show x.1.1 ∈ Set.Icc (a p) (b p) from hx ▸ hz)]
            using h.2 (intoRectangle (left₂ p) (right₂ p) (hx ▸ hz) x.2.2) hx
        · simpa only [replace, exchangeBand, dif_pos (show x.1.1 ∈ Set.Icc (a p) (b p) from hx ▸ hz)]
            using h.1 (intoRectangle (left₁ p) (right₁ p) (hx ▸ hz) x.2.2) hx
    · constructor <;> intro h
      · exact ⟨fun x hx => by simpa only [replace, exchangeBand, dif_neg (hx ▸ hz)] using h.1 x hx,
          fun x hx => by simpa only [replace, exchangeBand, dif_neg (hx ▸ hz)] using h.2 x hx⟩
      · exact ⟨fun x hx => by simpa only [replace, exchangeBand, dif_neg (hx ▸ hz)] using h.1 x hx,
          fun x hx => by simpa only [replace, exchangeBand, dif_neg (hx ▸ hz)] using h.2 x hx⟩
  let e (p : G) : G := ⟨replace p,
    ⟨⟨a p, (ha p).1, (hpreserve p _).mpr (ha p).2⟩,
      b p, (hb p).1, (hpreserve p _).mpr (hb p).2⟩⟩
  have he (U : Finset ℤ) (p : G) : available U (e p).1 = available U p.1 := by
    ext z
    simp only [available, Finset.mem_filter, e, hpreserve]
  have ha' (p : G) : a (e p) = a p := by
    unfold a
    congr 1
    exact he L p
  have hb' (p : G) : b (e p) = b p := by
    unfold b
    congr 1
    exact he R p
  refine ⟨e, ?_, ?_⟩
  · intro p
    apply Subtype.ext (Prod.ext (Subtype.ext (funext fun x => ?_)) (Subtype.ext (funext fun x => ?_)))
    all_goals
      change exchangeBand _ _ _ _ x = _
      unfold exchangeBand
      by_cases hx : x.1.1 ∈ Set.Icc (a p) (b p)
      · have h : x.1.1 ∈ Set.Icc (a (e p)) (b (e p)) := by simpa only [ha', hb'] using hx
        rw [dif_pos h]
        exact dif_pos hx
      · have h : x.1.1 ∉ Set.Icc (a (e p)) (b (e p)) := by simpa only [ha', hb'] using hx
        rw [dif_neg h]
        exact dif_neg hx
  · intro p
    have h (x : stripRectangle u v n) : x.1.1 ∈ Set.Icc (a p) (b p) :=
      ⟨(hbounds p).2.1.trans x.2.1.1, x.2.1.2.trans (hbounds p).2.2.1⟩
    exact ⟨funext fun x => dif_pos (h x), funext fun x => dif_pos (h x)⟩

end SquareIce.DCKMOStripBoundary

