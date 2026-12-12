import SquareIce.RaySpinka.Estimates.AnnulusCount

set_option autoImplicit false
set_option warningAsError true

/-!
# Entry into an annulus

We follow Step 2 of the proof of Ray–Spinka, Proposition 4.1, (4.2).
Among successive essential loops enclosing the inner box we count
separately those contained in the annulus and those meeting the next
annulus. The comparison also applies after a restart at a larger scale.
-/

open SquareIce InfiniteVolume RaySpinkaGeneralHeight
namespace SquareIce.RaySpinka.SelectedZero
open FiniteHeight MaximalEvenDomain DiagonalLoop

variable {E D A C : Finset Lattice} {y : Height01 E} {L : ℤ}
variable {r R T q l m n : ℕ}

private theorem adjacent_box {x z : Lattice} (e : ColoringAdjacent x z)
    (hr : R < T) (hx : corner x ∈ vertexBox 0 R) : corner z ∈ vertexBox 0 T := by
  simp only [ColoringAdjacent, east, north, corner, vertexBox, Finset.mem_product,
    Finset.mem_Icc, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at e hx ⊢
  omega

/-- Once a loop meets the largest box, either it meets the outer
annulus or all its vertices lie in the middle box. -/
private theorem support_inside {γ : DiagonalLoop} (hr : R < T)
    (ho : 0 ∈ γ.enclosed) (hout : ¬ vertexBox 0 T ⊆ γ.enclosed)
    (hn : ¬ Intersects R T γ) : ∀ z ∈ γ.walk.support, corner z ∈ vertexBox 0 R := by
  obtain ⟨w, hw, hw'⟩ := Finset.not_subset.mp hout
  obtain ⟨v, hv, hv'⟩ := hit_boundary (box_connected _) (center_mem_vertexBox 0 _) hw ho hw'
  obtain ⟨z, hz, rfl⟩ := γ.boundary hv
  let P := fun t => corner t ∈ vertexBox 0 R
  have step {t} (ht : t ∈ γ.walk.support) (h : corner t ∈ vertexBox 0 T) : P t :=
    by_contra fun h' => hn ⟨t, ht, h, h'⟩
  let a := γ.walk.support.head γ.walk.support_ne_nil
  have same : ∀ t ∈ γ.walk.support, P t ↔ P a := by
    apply (List.IsChain.iff_mem.mp γ.walk.isChain_adj_support).induction
    · rintro x t ⟨hx, ht, e⟩ ih
      exact Iff.trans ⟨fun h => step hx (adjacent_box (coloringAdjacent_symm e) hr h),
        fun h => step ht (adjacent_box e hr h)⟩ ih
    · intro _
      exact Iff.rfl
  exact fun t ht => (same t ht).mpr ((same z hz).mp (step hz hv'))

private theorem shrink {γ : DiagonalLoop} {K : ℤ} (h : Outermost y D L γ K)
    (ha : A ⊆ D) (hg : γ.enclosed ⊆ A) : Outermost y A L γ K :=
  ⟨{ h.1 with sub := hg }, fun δ H t => h.2 δ H { t with sub := t.sub.trans ha }⟩

/-- We allow two different starting sets between the present domain
and its next maximal subdomain. After a restart we count intersections
in the present domain, and contained loops in the preceding enclosure. -/
theorem count_split (hr : r < 2 ^ q) (ht : R < T)
    (hout : ¬ vertexBox 0 T ⊆ D) (h : HasEssentialBoundaries q y l D L)
    (hl : m + n ≤ l + 1) (hcd : C ⊆ D) (hc : ∀ B K, Next y D L B K → B ⊆ C)
    (had : A ⊆ D) (ha : ∀ B K, Next y D L B K → B ⊆ A) :
    CountAtLeast (Intersects R T) y m C L ∨ CountAtLeast (Contained r R) y n A L := by
  induction l generalizing D C A L m n with
  | zero =>
    by_cases hm : m = 0
    · subst m
      exact Or.inl .zero
    · have hn : n = 0 := by omega
      subst n
      exact Or.inr .zero
  | succ l ih =>
    cases m with
    | zero => exact Or.inl .zero
    | succ m =>
      cases n with
      | zero => exact Or.inr .zero
      | succ n =>
        obtain ⟨B, K, s, hnext⟩ := h
        have hi := (vertexBox_subset_vertexBox 0 hr).trans (contains_box hnext)
        obtain ⟨γ, ho, hγ, hs⟩ := exists_outermost s s.level.1 (Finset.Subset.refl _)
          ((vertexBox_subset_vertexBox 0 (show 1 ≤ r + 1 by omega)).trans hi)
        have hn : ¬ vertexBox 0 T ⊆ B := fun h => hout (h.trans s.level.1)
        have cap := fun F H (t : Next y B K F H) => next_inside s t ho.1.origin hs
        have ho₁ := shrink ho hcd (hγ.trans (hc _ _ s))
        have ho₂ := shrink ho had (hγ.trans (ha _ _ s))
        by_cases he : Intersects R T γ
        · rcases ih (m := m) (n := n + 1) hn hnext (by omega) hγ cap hγ cap with hm | hn'
          · exact Or.inl (.take ho₁ he hm)
          · exact Or.inr (.skip ho₂ hn')
        · have hb := support_inside ht ho.1.origin (fun h => hn (h.trans hγ)) he
          rcases ih (m := m + 1) (n := n) hn hnext (by omega) hγ cap hγ cap with hm | hn'
          · exact Or.inl (.skip ho₁ hm)
          · exact Or.inr (.take ho₂ (fun z hz => ⟨hb z hz, outside_inner_box (hs z hz) hi⟩) hn')

end SquareIce.RaySpinka.SelectedZero
