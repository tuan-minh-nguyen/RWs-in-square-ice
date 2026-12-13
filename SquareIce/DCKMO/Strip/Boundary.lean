import Mathlib.Data.Int.ConditionallyCompleteOrder
import SquareIce.RaySpinka.Finite.GeneralHeight

/-!
# Height extensions for strip boundaries

We extend prescribed heights by minimizing integer cones for the lattice
distance. This supplies the admissible boundary values used in the strip
comparisons of Duminil-Copin, Karrila, Manolescu and Oulamara, Sections 3.1
and 3.3, DOI 10.4171/JEMS/1436.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SquareIce.RaySpinkaGeneralHeight

namespace SquareIce.DCKMOStripBoundary

private abbrev Face := ℤ × ℤ

private def faceDistance (u v : Face) : ℤ := |u.1 - v.1| + |u.2 - v.2|

private theorem faceDistance_symm (u v : Face) :
    faceDistance u v = faceDistance v u := by
  rw [faceDistance, faceDistance, abs_sub_comm u.1 v.1, abs_sub_comm u.2 v.2]

private theorem faceDistance_triangle (u v w : Face) :
    faceDistance u w ≤ faceDistance u v + faceDistance v w := by
  have h₁ : |u.1 - w.1| ≤ |u.1 - v.1| + |v.1 - w.1| := abs_sub_le _ _ _
  have h₂ : |u.2 - w.2| ≤ |u.2 - v.2| + |v.2 - w.2| := abs_sub_le _ _ _
  unfold faceDistance
  omega

private theorem abs_sub_le_of_unit_steps {S : Set ℤ} [S.OrdConnected] (f : S → ℤ)
    (hstep : ∀ a b : S, b.1 = a.1 + 1 → |f a - f b| = 1) (a b : S) :
    |f a - f b| ≤ |a.1 - b.1| := by
  have forward (u v : S) (huv : u.1 ≤ v.1) : |f u - f v| ≤ v.1 - u.1 := by
    have along (n : ℕ) : ∀ t : S, t.1 = u.1 + (n : ℤ) → |f u - f t| ≤ (n : ℤ) := by
      induction n with
      | zero =>
        intro t ht
        have h : t = u := Subtype.ext (by simpa only [Nat.cast_zero, add_zero] using ht)
        simp [h]
      | succ n ih =>
        intro t ht
        have hm : u.1 + (n : ℤ) ∈ S := by
          apply Set.OrdConnected.out (inferInstanceAs (S.OrdConnected)) u.2 t.2
          exact ⟨by omega, by omega⟩
        let s : S := ⟨u.1 + (n : ℤ), hm⟩
        have hs := ih s rfl
        have hst : t.1 = s.1 + 1 := by
          change t.1 = u.1 + (n : ℤ) + 1
          omega
        calc
          |f u - f t| ≤ |f u - f s| + |f s - f t| := abs_sub_le _ _ _
          _ ≤ (n : ℤ) + 1 := by rw [hstep s t hst]; exact add_le_add hs le_rfl
          _ = (n.succ : ℤ) := by simp only [Nat.cast_succ]
    let n := (v.1 - u.1).toNat
    have hn : (n : ℤ) = v.1 - u.1 := Int.toNat_of_nonneg (sub_nonneg.mpr huv)
    have h := along n v (by omega)
    rwa [hn] at h
  by_cases h : a.1 ≤ b.1
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact forward a b h
  · rw [abs_sub_comm (f a) (f b), abs_of_nonneg (by omega : 0 ≤ a.1 - b.1)]
    exact forward b a (by omega)

/-- Within a rectangle or strip, unit edge increments bound the difference
of two heights by the lattice distance. The two straight paths used in
the proof stay within the two intervals. -/
theorem abs_height_sub_le_latticeDistance {X Y : Set ℤ} [X.OrdConnected] [Y.OrdConnected]
    {h : (X ×ˢ Y) → ℤ} (hh : IsHeightOn (X ×ˢ Y) h) (u v : X ×ˢ Y) :
    |h u - h v| ≤ |u.1.1 - v.1.1| + |u.1.2 - v.1.2| := by
  let z : X ×ˢ Y := ⟨(v.1.1, u.1.2), v.2.1, u.2.2⟩
  let horizontal (x : X) := h ⟨(x.1, u.1.2), x.2, u.2.2⟩
  let vertical (y : Y) := h ⟨(v.1.1, y.1), v.2.1, y.2⟩
  have hhorizontal (a b : X) (hs : b.1 = a.1 + 1) :
      |horizontal a - horizontal b| = 1 := by
    apply hh
    exact Or.inl (Prod.ext hs rfl)
  have hvertical (a b : Y) (hs : b.1 = a.1 + 1) :
      |vertical a - vertical b| = 1 := by
    apply hh
    exact Or.inr (Or.inr (Or.inl (Prod.ext rfl hs)))
  have hu : |h u - h z| ≤ |u.1.1 - v.1.1| :=
    abs_sub_le_of_unit_steps horizontal hhorizontal ⟨u.1.1, u.2.1⟩ ⟨v.1.1, v.2.1⟩
  have hv : |h z - h v| ≤ |u.1.2 - v.1.2| :=
    abs_sub_le_of_unit_steps vertical hvertical ⟨u.1.2, u.2.2⟩ ⟨v.1.2, v.2.2⟩
  exact (abs_sub_le (h u) (h z) (h v)).trans (add_le_add hu hv)

private theorem faceDistance_of_adjacent {u v : Face} (h : ColoringAdjacent u v) :
    faceDistance u v = 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [faceDistance, east, north]

private theorem faceDistance_modEq (u v : Face) :
    faceDistance u v ≡ u.1 + u.2 - (v.1 + v.2) [ZMOD 2] := by
  unfold faceDistance
  simpa only [show (u.1 - v.1) + (u.2 - v.2) = u.1 + u.2 - (v.1 + v.2) by ring] using
    (Int.abs_modEq_two (a := u.1 - v.1)).add (Int.abs_modEq_two (a := u.2 - v.2))

private theorem isHeight_of_steps_and_parity {h : Face → ℤ}
    (hL : ∀ u v, ColoringAdjacent u v → |h u - h v| ≤ 1)
    (hp : ∀ u, h u ≡ u.1 + u.2 [ZMOD 2]) : IsHeight h := by
  apply (isHeight_iff_adjacent h).mpr
  intro u v huv
  have hdist := faceDistance_of_adjacent huv
  have hunit := hL u v huv
  have hmod := ((Int.abs_modEq_two (a := h u - h v)).trans ((hp u).sub (hp v))).trans
    (faceDistance_modEq u v).symm
  rw [hdist] at hmod
  have hnonneg := abs_nonneg (h u - h v)
  change |h u - h v| % 2 = 1 % 2 at hmod
  omega

private theorem coneValues_bddBelow {B : Set Face} {ξ : B → ℤ}
    (hB : B.Nonempty) (hlen : ∀ a b : B, |ξ a - ξ b| ≤ faceDistance a.1 b.1)
    (x : Face) :
    BddBelow (Set.range fun b : B => ξ b + faceDistance x b.1) := by
  obtain ⟨a, ha⟩ := hB
  let a₀ : B := ⟨a, ha⟩
  refine ⟨ξ a₀ - faceDistance x a, ?_⟩
  rintro _ ⟨b, rfl⟩
  have h₁ := (abs_le.mp (hlen a₀ b)).2
  have h₂ := faceDistance_triangle a x b.1
  rw [faceDistance_symm a x] at h₂
  change ξ a₀ - ξ b ≤ faceDistance a b.1 at h₁
  change ξ a₀ - faceDistance x a ≤ ξ b + faceDistance x b.1
  omega

/-- Pairwise lattice-distance bounds and checkerboard parity on a
nonempty prescribed set give an extension to the plane. The least cone
value is attained and determines the extension at every face. -/
theorem existsUnique_maximal_height_extension (B : Set (ℤ × ℤ)) (hB : B.Nonempty)
    (ξ : B → ℤ) (hpar : ∀ b : B, ξ b ≡ b.1.1 + b.1.2 [ZMOD 2])
    (hlen : ∀ a b : B, |ξ a - ξ b| ≤ |a.1.1 - b.1.1| + |a.1.2 - b.1.2|) :
    ∃! h : (ℤ × ℤ) → ℤ, IsHeight h ∧ (∀ x, h x ≡ x.1 + x.2 [ZMOD 2]) ∧
      (∀ b : B, h b.1 = ξ b) ∧
      ∀ x, IsLeast (Set.range fun b : B => ξ b + (|x.1 - b.1.1| + |x.2 - b.1.2|)) (h x) := by
  let S (x : Face) := Set.range fun b : B => ξ b + faceDistance x b.1
  let H (x : Face) := sInf (S x)
  have hS (x : Face) : (S x).Nonempty := by
    obtain ⟨a, ha⟩ := hB
    exact ⟨_, ⟨⟨a, ha⟩, rfl⟩⟩
  have hbelow (x : Face) : BddBelow (S x) := coneValues_bddBelow hB hlen x
  have hmin (x : Face) : IsLeast (S x) (H x) :=
    ⟨Int.csInf_mem (hS x) (hbelow x), fun _ hy => csInf_le (hbelow x) hy⟩
  have hlip (x y : Face) : H x ≤ H y + faceDistance x y := by
    obtain ⟨b, hb⟩ := (hmin y).1
    calc
      H x ≤ ξ b + faceDistance x b.1 := (hmin x).2 ⟨b, rfl⟩
      _ ≤ H y + faceDistance x y := by
        have ht := faceDistance_triangle x y b.1
        change ξ b + faceDistance y b.1 = H y at hb
        omega
  have hparH (x : Face) : H x ≡ x.1 + x.2 [ZMOD 2] := by
    obtain ⟨b, hb⟩ := (hmin x).1
    change ξ b + faceDistance x b.1 = H x at hb
    rw [← hb]
    have hp := (hpar b).add (faceDistance_modEq x b.1)
    convert hp using 1
    ring
  have hheight : IsHeight H := by
    apply isHeight_of_steps_and_parity _ hparH
    intro u v huv
    rw [← faceDistance_of_adjacent huv]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hv := hlip v u
      rw [faceDistance_symm v u] at hv
      omega
    · have hu := hlip u v
      omega
  have hfix (b : B) : H b.1 = ξ b := by
    apply le_antisymm
    · simpa [faceDistance] using (hmin b.1).2 (show ξ b + faceDistance b.1 b.1 ∈ S b.1 from ⟨b, rfl⟩)
    · obtain ⟨a, ha⟩ := (hmin b.1).1
      change ξ a + faceDistance b.1 a.1 = H b.1 at ha
      have hs := (abs_le.mp (hlen b a)).2
      change ξ b - ξ a ≤ faceDistance b.1 a.1 at hs
      omega
  refine ⟨H, ⟨hheight, hparH, hfix, hmin⟩, ?_⟩
  intro g hg
  funext x
  exact hg.2.2.2 x |>.unique (hmin x)

private def parityCap (k : ℤ) (x : Face) : ℤ :=
  k - ((k - (x.1 + x.2)) % 2)

private theorem parityCap_modEq (k : ℤ) (x : Face) :
    parityCap k x ≡ x.1 + x.2 [ZMOD 2] := by
  change (k - ((k - (x.1 + x.2)) % 2)) % 2 = (x.1 + x.2) % 2
  omega

private theorem parityCap_bounds (k : ℤ) (x : Face) :
    k - 1 ≤ parityCap k x ∧ parityCap k x ≤ k := by
  unfold parityCap
  omega

private theorem le_parityCap {k a : ℤ} {x : Face}
    (ha : a ≤ k) (hp : a ≡ x.1 + x.2 [ZMOD 2]) :
    a ≤ parityCap k x := by
  have hm := parityCap_modEq k x
  obtain ⟨hlo, hhi⟩ := parityCap_bounds k x
  simp only [Int.ModEq] at hp hm
  omega

/-- The capped extension dominates every value of the correct parity
that lies below the cap and every upper cone from the prescribed set. -/
theorem exists_capped_height_ge_of_cones {X Y : Set ℤ}
    (B : Set (ℤ × ℤ)) (hB : B.Nonempty) (hBXY : B ⊆ X ×ˢ Y)
    (ξ : B → ℤ) (k : ℤ) (hξ : ∀ b : B, ξ b ≤ k)
    (hpar : ∀ b : B, ξ b ≡ b.1.1 + b.1.2 [ZMOD 2])
    (hlen : ∀ a b : B, |ξ a - ξ b| ≤ |a.1.1 - b.1.1| + |a.1.2 - b.1.2|) :
    ∃ h : (X ×ˢ Y) → ℤ, IsHeightOn (X ×ˢ Y) h ∧
      (∀ x, h x ≡ x.1.1 + x.1.2 [ZMOD 2]) ∧
      (∀ b : B, h ⟨b.1, hBXY b.2⟩ = ξ b) ∧ (∀ x, h x ≤ k) ∧
      ∀ (x : X ×ˢ Y) (a : ℤ), a ≤ k → (a ≡ x.1.1 + x.1.2 [ZMOD 2]) →
        (∀ b : B, a ≤ ξ b + (|x.1.1 - b.1.1| + |x.1.2 - b.1.2|)) → a ≤ h x := by
  obtain ⟨H, ⟨hH, hHpar, hHfix, hHmin⟩, _⟩ :=
    existsUnique_maximal_height_extension B hB ξ hpar hlen
  let F (x : Face) := min (H x) (parityCap k x)
  have hFpar (x : Face) : F x ≡ x.1 + x.2 [ZMOD 2] := by
    rcases le_total (H x) (parityCap k x) with hl | hr
    · simpa only [F, min_eq_left hl] using hHpar x
    · simpa only [F, min_eq_right hr] using parityCap_modEq k x
  have hF : IsHeight F := by
    refine isHeight_of_steps_and_parity ?_ hFpar
    intro u v huv
    have hh := (isHeight_iff_adjacent H).mp hH u v huv
    have hHuv := abs_le.mp hh.le
    have hu := parityCap_bounds k u
    have hv := parityCap_bounds k v
    unfold F
    rw [abs_le]
    rcases le_total (H u) (parityCap k u) with h₁ | h₁ <;>
      rcases le_total (H v) (parityCap k v) with h₂ | h₂
    · rw [min_eq_left h₁, min_eq_left h₂]
      exact hHuv
    · rw [min_eq_left h₁, min_eq_right h₂]
      omega
    · rw [min_eq_right h₁, min_eq_left h₂]
      omega
    · rw [min_eq_right h₁, min_eq_right h₂]
      omega
  refine ⟨fun x => F x.1, ⟨?_, fun x => hFpar x.1, ?_, ?_, ?_⟩⟩
  · intro u v huv
    exact (isHeight_iff_adjacent F).mp hF _ _ huv
  · intro b
    change min (H b.1) (parityCap k b.1) = ξ b
    rw [hHfix, min_eq_left (le_parityCap (hξ b) (hpar b))]
  · intro x
    exact (min_le_right _ _).trans (parityCap_bounds k x.1).2
  · intro x a ha hap hac
    obtain ⟨b, hb⟩ := (hHmin x.1).1
    exact le_min (hb ▸ hac b) (le_parityCap ha hap)

/-- Among admissible heights with the prescribed values, the capped
extension is pointwise greatest wherever a competing height is at most
the cap. The competing height may exceed the cap at other faces. -/
theorem exists_greatest_capped_height_on_rectangle {X Y : Set ℤ} [X.OrdConnected] [Y.OrdConnected]
    (B : Set (ℤ × ℤ)) (hB : B.Nonempty) (hBXY : B ⊆ X ×ˢ Y)
    (ξ : B → ℤ) (k : ℤ) (hξ : ∀ b : B, ξ b ≤ k)
    (hpar : ∀ b : B, ξ b ≡ b.1.1 + b.1.2 [ZMOD 2])
    (hlen : ∀ a b : B, |ξ a - ξ b| ≤ |a.1.1 - b.1.1| + |a.1.2 - b.1.2|) :
    ∃ h : (X ×ˢ Y) → ℤ, IsHeightOn (X ×ˢ Y) h ∧
      (∀ x, h x ≡ x.1.1 + x.1.2 [ZMOD 2]) ∧
      (∀ b : B, h ⟨b.1, hBXY b.2⟩ = ξ b) ∧ (∀ x, h x ≤ k) ∧
      ∀ g : (X ×ˢ Y) → ℤ, IsHeightOn (X ×ˢ Y) g →
        (∀ x, g x ≡ x.1.1 + x.1.2 [ZMOD 2]) →
        (∀ b : B, g ⟨b.1, hBXY b.2⟩ = ξ b) →
        ∀ x, g x ≤ k → g x ≤ h x := by
  obtain ⟨h, hh, hhp, hfix, hcap, hmax⟩ :=
    exists_capped_height_ge_of_cones B hB hBXY ξ k hξ hpar hlen
  refine ⟨h, hh, hhp, hfix, hcap, fun g hg hgpar hgfix x hx => hmax x (g x) hx (hgpar x) ?_⟩
  intro b
  have hd := (abs_le.mp (abs_height_sub_le_latticeDistance hg x ⟨b.1, hBXY b.2⟩)).2
  rw [hgfix b] at hd
  change g x - ξ b ≤ |x.1.1 - b.1.1| + |x.1.2 - b.1.2| at hd
  omega

/-- The horizontal strip with face rows from zero through n. -/
def stripFaces (n : ℕ) : Set (ℤ × ℤ) := Set.univ ×ˢ Set.Icc 0 (n : ℤ)

/-- The two fixed rows of the strip. -/
def stripBoundary (n : ℕ) : Set (ℤ × ℤ) := {x | x.2 = 0 ∨ x.2 = (n : ℤ)}

theorem stripBoundary_subset_stripFaces (n : ℕ) : stripBoundary n ⊆ stripFaces n := by
  intro x hx
  change x.2 = 0 ∨ x.2 = (n : ℤ) at hx
  exact ⟨Set.mem_univ _, by rcases hx with hx | hx <;> exact ⟨by omega, by omega⟩⟩

/-- Admissible values on the two rows, with a height cap and the flat
values away from the two slits. The finite sets list the exposed slit
positions on the bottom and top rows. -/
def cappedSlitBoundaries (n : ℕ) (I J : Finset ℤ) (k : ℤ) : Set (stripBoundary n → ℤ) :=
  {ξ | (∀ x, ξ x ≤ k) ∧
    (∀ x : stripBoundary n,
      (x.1.2 = 0 ∧ x.1.1 ∉ I) ∨ (x.1.2 = (n : ℤ) ∧ x.1.1 ∉ J) →
      ξ x = (x.1.1 + x.1.2) % 2) ∧
    ∃ g : stripFaces n → ℤ, IsHeightOn (stripFaces n) g ∧
      (∀ x, g x ≡ x.1.1 + x.1.2 [ZMOD 2]) ∧
      ∀ b : stripBoundary n, g ⟨b.1, stripBoundary_subset_stripFaces n b.2⟩ = ξ b}

/-- The raised slit boundary in DCKMO Proposition 3.4 is well-defined.
This covers the single intervals used there and arbitrary finite slits,
with any displacement of the two slits. -/
theorem existsUnique_greatest_slit_boundary (n : ℕ) (I J : Finset ℤ) (k : ℤ) (hk : 1 ≤ k) :
    ∃! ξ : stripBoundary n → ℤ, IsGreatest (cappedSlitBoundaries n I J k) ξ := by
  let B : Set Face :=
    {x | (x.2 = 0 ∧ x.1 ∉ I) ∨ (x.2 = (n : ℤ) ∧ x.1 ∉ J)}
  have hB : B.Nonempty := by
    obtain ⟨x, _, hx⟩ := (Set.infinite_univ : (Set.univ : Set ℤ).Infinite).exists_notMem_finset I
    exact ⟨(x, 0), Or.inl ⟨rfl, hx⟩⟩
  have hBD : B ⊆ stripBoundary n := by
    intro x hx
    exact hx.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hBXY := hBD.trans (stripBoundary_subset_stripFaces n)
  let ξ (b : B) := (b.1.1 + b.1.2) % 2
  have hξ (b : B) : ξ b ≤ k := by
    dsimp only [ξ]
    omega
  have hpar (b : B) : ξ b ≡ b.1.1 + b.1.2 [ZMOD 2] := by
    change ((b.1.1 + b.1.2) % 2) % 2 = (b.1.1 + b.1.2) % 2
    omega
  have hlen (a b : B) : |ξ a - ξ b| ≤ |a.1.1 - b.1.1| + |a.1.2 - b.1.2| := by
    by_cases hab : a = b
    · subst b
      simp
    · have hne : a.1.1 ≠ b.1.1 ∨ a.1.2 ≠ b.1.2 := by
        by_contra! hh
        exact hab (Subtype.ext (Prod.ext hh.1 hh.2))
      dsimp only [ξ]
      have h₁ := abs_nonneg (a.1.1 - b.1.1)
      have h₂ := abs_nonneg (a.1.2 - b.1.2)
      rcases hne with hne | hne
      · have hn : |a.1.1 - b.1.1| ≠ 0 := fun h => hne (sub_eq_zero.mp (abs_eq_zero.mp h))
        rw [abs_le]
        omega
      · have hn : |a.1.2 - b.1.2| ≠ 0 := fun h => hne (sub_eq_zero.mp (abs_eq_zero.mp h))
        rw [abs_le]
        omega
  obtain ⟨H, hH, hHpar, hHfix, hHcap, hHmax⟩ :=
    exists_greatest_capped_height_on_rectangle B hB hBXY ξ k hξ hpar hlen
  let ζ (x : stripBoundary n) := H ⟨x.1, stripBoundary_subset_stripFaces n x.2⟩
  have hζ : IsGreatest (cappedSlitBoundaries n I J k) ζ := by
    constructor
    · refine ⟨fun _ => hHcap _, ?_, ⟨H, hH, hHpar, fun _ => rfl⟩⟩
      intro x hx
      exact hHfix ⟨x.1, hx⟩
    · intro η hη x
      obtain ⟨hcap, hflat, g, hg, hgpar, htrace⟩ := hη
      have hfix (b : B) : g ⟨b.1, hBXY b.2⟩ = ξ b :=
        (htrace ⟨b.1, hBD b.2⟩).trans (hflat ⟨b.1, hBD b.2⟩ b.2)
      rw [← htrace x]
      exact hHmax g hg hgpar hfix _ ((htrace x).trans_le (hcap x))
  exact ⟨ζ, hζ, fun _ h => h.unique hζ⟩

/-- A fixed bottom row bounds all heights in a finite or infinite strip. -/
theorem abs_height_le_of_bounded_bottom {X : Set ℤ} [X.OrdConnected] {n : ℕ}
    {h : (X ×ˢ Set.Icc 0 (n : ℤ)) → ℤ}
    (hh : IsHeightOn (X ×ˢ Set.Icc 0 (n : ℤ)) h) {M : ℕ}
    (hbottom : ∀ u, u.1.2 = 0 → |h u| ≤ (M : ℤ)) (v : X ×ˢ Set.Icc 0 (n : ℤ)) :
    |h v| ≤ (M : ℤ) + n := by
  let u : X ×ˢ Set.Icc 0 (n : ℤ) := ⟨(v.1.1, 0), v.2.1, le_rfl, Nat.cast_nonneg n⟩
  have hd := abs_height_sub_le_latticeDistance hh v u
  change |h v - h u| ≤ |v.1.1 - v.1.1| + |v.1.2 - 0| at hd
  rw [sub_self, abs_zero, zero_add, sub_zero, abs_of_nonneg v.2.2.1] at hd
  have hv := v.2.2.2
  have hb := hbottom u rfl
  have hdiff := abs_add_le (h v - h u) (h u)
  rw [sub_add_cancel] at hdiff
  omega

/-- A reference column can be realized while fixing both boundary rows
and all faces sufficiently far from that column. The required width
depends only on the strip height and the bound on its bottom row. -/
theorem exists_strip_height_with_reference_column {X : Set ℤ} [X.OrdConnected]
    {n M : ℕ} (a : ℤ)
    {f g : (X ×ˢ Set.Icc 0 (n : ℤ)) → ℤ}
    (hf : IsHeightOn (X ×ˢ Set.Icc 0 (n : ℤ)) f)
    (hg : IsHeightOn (X ×ˢ Set.Icc 0 (n : ℤ)) g)
    (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hgpar : ∀ x, g x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hrows : ∀ x, x.1 ∈ stripBoundary n → f x = g x)
    (hbottom : ∀ x, x.1.2 = 0 → |f x| ≤ (M : ℤ))
    (ha : a ∈ X) :
    ∃ H : (X ×ˢ Set.Icc 0 (n : ℤ)) → ℤ, IsHeightOn (X ×ˢ Set.Icc 0 (n : ℤ)) H ∧
      (∀ x, H x ≡ x.1.1 + x.1.2 [ZMOD 2]) ∧
      (∀ x, x.1 ∈ stripBoundary n ∨ 2 * ((M : ℤ) + n) + 1 ≤ |x.1.1 - a| → H x = f x) ∧
      (∀ x, x.1.1 = a → H x = g x) ∧
      ∀ x, |H x| ≤ (M : ℤ) + n := by
  let D : Set Face := X ×ˢ Set.Icc 0 (n : ℤ)
  let B : Set Face :=
    {x ∈ D | x ∈ stripBoundary n ∨ 2 * ((M : ℤ) + n) + 1 ≤ |x.1 - a| ∨ x.1 = a}
  have hB : B.Nonempty := ⟨(a, 0), ⟨⟨ha, le_rfl, Nat.cast_nonneg n⟩, Or.inr (Or.inr rfl)⟩⟩
  have hBD : ∀ b : B, b.1 ∈ D := fun b => b.2.1
  let i (b : B) : D := ⟨b.1, hBD b⟩
  let ξ (b : B) := if b.1.1 = a then g (i b) else f (i b)
  have hpar (b : B) : ξ b ≡ b.1.1 + b.1.2 [ZMOD 2] := by
    unfold ξ
    split
    · exact hgpar (i b)
    · exact hfpar (i b)
  have hfbound (x : D) : |f x| ≤ (M : ℤ) + n :=
    abs_height_le_of_bounded_bottom hf hbottom x
  have hgbound (x : D) : |g x| ≤ (M : ℤ) + n := by
    apply abs_height_le_of_bounded_bottom hg _ x
    intro u hu
    rw [← hrows u (Or.inl hu)]
    exact hbottom u hu
  have hmix (u v : B) (hu : u.1.1 = a) (hv : v.1.1 ≠ a) :
      |g (i u) - f (i v)| ≤ faceDistance u.1 v.1 := by
    rcases v.2.2 with hboundary | hfar | hcolumn
    · rw [hrows (i v) hboundary]
      exact abs_height_sub_le_latticeDistance hg (i u) (i v)
    · have hd₁ := (abs_le.mp (hgbound (i u))).2
      have hd₂ := (abs_le.mp (hgbound (i u))).1
      have hd₃ := (abs_le.mp (hfbound (i v))).2
      have hd₄ := (abs_le.mp (hfbound (i v))).1
      unfold faceDistance
      rw [hu, abs_sub_comm a v.1.1, abs_le]
      have hy := abs_nonneg (u.1.2 - v.1.2)
      omega
    · exact (hv hcolumn).elim
  have hlen (u v : B) : |ξ u - ξ v| ≤ faceDistance u.1 v.1 := by
    by_cases hu : u.1.1 = a <;> by_cases hv : v.1.1 = a
    · simp only [ξ, if_pos hu, if_pos hv]
      exact abs_height_sub_le_latticeDistance hg (i u) (i v)
    · simpa only [ξ, if_pos hu, if_neg hv] using hmix u v hu hv
    · simp only [ξ, if_neg hu, if_pos hv]
      rw [abs_sub_comm, faceDistance_symm]
      exact hmix v u hv hu
    · simp only [ξ, if_neg hu, if_neg hv]
      exact abs_height_sub_le_latticeDistance hf (i u) (i v)
  obtain ⟨K, ⟨hK, hpK, hKfix, _⟩, _⟩ :=
    existsUnique_maximal_height_extension B hB ξ hpar hlen
  let H (v : D) := K v.1
  have hH : IsHeightOn D H :=
    fun {_ _} h => (isHeight_iff_adjacent K).mp hK _ _ h
  have hfixed (v : D) (hv : v.1 ∈ stripBoundary n ∨
      2 * ((M : ℤ) + n) + 1 ≤ |v.1.1 - a|) : H v = f v := by
    let b : B := ⟨v.1, v.2, hv.imp_right Or.inl⟩
    have h := hKfix b
    change H v = if v.1.1 = a then g v else f v at h
    by_cases hcol : v.1.1 = a
    · have hb : v.1 ∈ stripBoundary n := by
        refine hv.resolve_right ?_
        rw [hcol, sub_self, abs_zero]
        omega
      exact (by simpa only [if_pos hcol, ← hrows v hb] using h)
    · simpa only [if_neg hcol] using h
  refine ⟨H, hH, fun x => hpK x.1, hfixed, ?_, ?_⟩
  · intro x hx
    have h := hKfix ⟨x.1, x.2, Or.inr (Or.inr hx)⟩
    change H x = if x.1.1 = a then g x else f x at h
    simpa only [if_pos hx] using h
  · apply abs_height_le_of_bounded_bottom hH
    intro u hu
    rw [hfixed u (Or.inl (Or.inl hu))]
    exact hbottom u hu

end SquareIce.DCKMOStripBoundary
