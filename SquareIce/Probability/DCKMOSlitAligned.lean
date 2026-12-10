import SquareIce.Probability.DCKMOStripTransport

/-!
# Raised boundaries for the aligned slit estimate

The auxiliary row trace allows raised heights on the three even
slits. We compare it with translates of the single raised slit,
using the height reflection for the odd slits.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology SimpleGraph
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing
open SlitCrossingFamilies

/-- The finite interval of indices used in a prescribed slit trace. -/
noncomputable def slitIndexSet (w j : ℤ) : Finset ℤ := Finset.Icc (j * w) ((j + 1) * w)

/-- The three raised intervals of the auxiliary boundary condition. -/
noncomputable def threeSlitIndexSet (w : ℤ) : Finset ℤ := slitIndexSet w (-2) ∪ slitIndexSet w 0 ∪ slitIndexSet w 2

theorem mem_slitIndexSet {w j x : ℤ} : x ∈ slitIndexSet w j ↔ x ∈ slitColumns w j := Finset.mem_Icc

private theorem mem_threeSlitIndexSet {w x : ℤ} :
    x ∈ threeSlitIndexSet w ↔ x ∈ slitColumns w (-2) ∨ x ∈ slitColumns w 0 ∨ x ∈ slitColumns w 2 := by
  simp [threeSlitIndexSet, mem_slitIndexSet]

private theorem mem_oddSlit_of_mem_four {j : ℤ} (hj : j ∈ ({-3, -1, 1, 3} : Finset ℤ)) :
    j = -3 ∨ j = -1 ∨ j = 1 ∨ j = 3 := by simpa using hj

private theorem oddSlit_interior_disjoint_three {w j x : ℤ}
    (hj : j ∈ ({-3, -1, 1, 3} : Finset ℤ))
    (hlo : j * w < x) (hhi : x < (j + 1) * w) :
    x ∉ threeSlitIndexSet w := by
  intro h
  rcases mem_oddSlit_of_mem_four hj with rfl | rfl | rfl | rfl <;>
    rcases mem_threeSlitIndexSet.mp h with h | h | h <;>
    simp only [slitColumns, Set.mem_Icc] at h <;> omega

private theorem oddSlit_meets_even_at_endpoint {w j x : ℤ}
    (hj : j ∈ ({-3, -1, 1, 3} : Finset ℤ))
    (hx : x ∈ slitColumns w j) (hy : x ∈ threeSlitIndexSet w) :
    x = j * w ∨ x = (j + 1) * w := by
  by_contra! h
  exact oddSlit_interior_disjoint_three hj (lt_of_le_of_ne hx.1 h.1.symm)
    (lt_of_le_of_ne hx.2 h.2) hy

private theorem stripFlatHeight_isHeight {n : ℕ} :
    IsHeightOn (stripFaces n) (fun x => (x.1.1 + x.1.2) % 2) := by
  intro x y h
  simp only [ColoringAdjacent, east, north, Prod.ext_iff] at h
  change |(x.1.1 + x.1.2) % 2 - (y.1.1 + y.1.2) % 2| = 1
  rcases h with h | h | h | h <;> rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] <;> omega

private theorem rowTrace_nonnegative_of_greatest {n : ℕ} {I J : Finset ℤ}
    {k : ℤ} (hk : 1 ≤ k) {ζ : stripBoundary n → ℤ}
    (hζ : IsGreatest (cappedSlitBoundaries n I J k) ζ) (x : stripBoundary n) : 0 ≤ ζ x := by
  let f (b : stripBoundary n) := (b.1.1 + b.1.2) % 2
  have hf : f ∈ cappedSlitBoundaries n I J k :=
    ⟨fun _ => by dsimp only [f]; omega, fun _ _ => rfl,
      ⟨fun x => (x.1.1 + x.1.2) % 2, stripFlatHeight_isHeight,
        fun x => by change ((x.1.1 + x.1.2) % 2) % 2 = (x.1.1 + x.1.2) % 2; omega,
        fun _ => rfl⟩⟩
  exact (Int.emod_nonneg _ (by norm_num)).trans (hζ.2 hf x)

private theorem height_on_row_le_two_of_adjacent_flat {n : ℕ} {g : stripFaces n → ℤ}
    (hg : IsHeightOn (stripFaces n) g) (x y : stripBoundary n) (hxy : ColoringAdjacent x.1 y.1)
    (hy : g ⟨y.1, stripBoundary_subset_stripFaces n y.2⟩ ≤ 1) :
    g ⟨x.1, stripBoundary_subset_stripFaces n x.2⟩ ≤ 2 := by
  have h := hg (v := ⟨x.1, stripBoundary_subset_stripFaces n x.2⟩)
    (w := ⟨y.1, stripBoundary_subset_stripFaces n y.2⟩) hxy
  have h' := (abs_le.mp h.le).2
  omega

private theorem threeSlit_row_le_two_of_odd {n : ℕ} {w k j : ℤ} (hw : 1 < w)
    (hj : j ∈ ({-3, -1, 1, 3} : Finset ℤ))
    {ζ : stripBoundary n → ℤ}
    (hζ : ζ ∈ cappedSlitBoundaries n (threeSlitIndexSet w) (threeSlitIndexSet w) k)
    (x : stripBoundary n) (hx : x.1.1 ∈ slitColumns w j) : ζ x ≤ 2 := by
  have hflat (b : stripBoundary n) (hb : b.1.1 ∉ threeSlitIndexSet w) : ζ b ≤ 1 := by
    rw [hζ.2.1 b (b.2.elim (fun h => Or.inl ⟨h, hb⟩) (fun h => Or.inr ⟨h, hb⟩))]
    omega
  by_cases hy : x.1.1 ∈ threeSlitIndexSet w
  · obtain ⟨g, hg, _, heq⟩ := hζ.2.2
    have hxe := oddSlit_meets_even_at_endpoint hj hx hy
    rcases hxe with h | h
    · let y : stripBoundary n := ⟨east x.1, x.2⟩
      have hy' : y.1.1 ∉ threeSlitIndexSet w :=
        oddSlit_interior_disjoint_three hj (by change j * w < x.1.1 + 1; omega)
          (by change x.1.1 + 1 < (j + 1) * w; rw [add_mul]; omega)
      rw [← heq x]
      exact height_on_row_le_two_of_adjacent_flat hg x y (Or.inl rfl) ((heq y).trans_le (hflat y hy'))
    · let y : stripBoundary n := ⟨(x.1.1 - 1, x.1.2), x.2⟩
      have hy' : y.1.1 ∉ threeSlitIndexSet w :=
        oddSlit_interior_disjoint_three hj (by change j * w < x.1.1 - 1; rw [add_mul] at h; omega)
          (by change x.1.1 - 1 < (j + 1) * w; omega)
      rw [← heq x]
      exact height_on_row_le_two_of_adjacent_flat hg x y
        (Or.inr (Or.inl (Prod.ext (by change x.1.1 - 1 + 1 = x.1.1; omega) rfl)))
        ((heq y).trans_le (hflat y hy'))
  · exact (hflat x hy).trans (by norm_num)

/-- The two prescribed rows of a strip height. -/
def stripRowTrace {n : ℕ} (f : stripFaces n → ℤ) (x : stripBoundary n) : ℤ :=
  f ⟨x.1, stripBoundary_subset_stripFaces n x.2⟩

/-- The bottom trace of the greatest admissible slit boundary has
absolute value bounded by the cap. -/
theorem greatestSlit_bottom_abs_le {n : ℕ} {f : stripFaces n → ℤ} {I J : Finset ℤ} {k : ℤ}
    (hk : 1 ≤ k) (hξ : IsGreatest (cappedSlitBoundaries n I J k) (stripRowTrace f))
    (x : stripFaces n) (hx : x.1.2 = 0) : |f x| ≤ (k.toNat : ℤ) := by
  let X : stripBoundary n := ⟨x.1, Or.inl hx⟩
  have hnonneg : 0 ≤ f x := rowTrace_nonnegative_of_greatest hk hξ X
  rw [abs_of_nonneg hnonneg, Int.toNat_of_nonneg (by omega)]
  exact hξ.1.1 X

private theorem single_flat_after_shift {n : ℕ} {f : stripFaces n → ℤ} {w j k : ℤ}
    (hw : Even w)
    (hf : stripRowTrace f ∈ cappedSlitBoundaries n (slitIndexSet w 0) (slitIndexSet w 0) k)
    (x : stripBoundary n) (hx : x.1.1 ∉ slitColumns w j) :
    stripRowTrace (transportStripHeight (j * w) (Equiv.refl ℤ) f) x = (x.1.1 + x.1.2) % 2 := by
  let y : stripBoundary n := ⟨horizontalShift (-(j * w)) x.1, x.2⟩
  have hy : y.1.1 ∉ slitIndexSet w 0 := by
    intro h
    have h' := mem_slitIndexSet.mp h
    apply hx
    change j * w ≤ x.1.1 ∧ x.1.1 ≤ (j + 1) * w
    change 0 * w ≤ x.1.1 + -(j * w) ∧ x.1.1 + -(j * w) ≤ (0 + 1) * w at h'
    rw [add_mul]
    omega
  have hz := hf.2.1 y (y.2.elim (fun h => Or.inl ⟨h, hy⟩) (fun h => Or.inr ⟨h, hy⟩))
  have hd := Int.even_iff.mp (hw.mul_left j)
  change (stripRowTrace f y) = (x.1.1 + -(j * w) + x.1.2) % 2 at hz
  change stripRowTrace f y = _
  rw [hz]
  omega

private theorem single_shift_cap {n : ℕ} {f : stripFaces n → ℤ} {w j k : ℤ}
    (hf : stripRowTrace f ∈ cappedSlitBoundaries n (slitIndexSet w 0) (slitIndexSet w 0) k)
    (x : stripBoundary n) :
    stripRowTrace (transportStripHeight (j * w) (Equiv.refl ℤ) f) x ≤ k :=
  hf.1 ⟨horizontalShift (-(j * w)) x.1, x.2⟩

/-- On both rows, the auxiliary trace dominates each of the even
translates of the single raised slit. -/
theorem translated_single_rows_le_three {n : ℕ} {f g : stripFaces n → ℤ} {w j k : ℤ}
    (hw : Even w) (hj : j ∈ ({-2, 0, 2} : Finset ℤ))
    (hf : IsHeightOn (stripFaces n) f) (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hξ : stripRowTrace f ∈ cappedSlitBoundaries n (slitIndexSet w 0) (slitIndexSet w 0) k)
    (hζ : IsGreatest (cappedSlitBoundaries n (threeSlitIndexSet w) (threeSlitIndexSet w) k) (stripRowTrace g))
    (x : stripFaces n) (hx : x.1 ∈ stripBoundary n) :
    transportStripHeight (j * w) (Equiv.refl ℤ) f false x ≤ g x := by
  let F := transportStripHeight (j * w) (Equiv.refl ℤ) f
  have hF : IsHeightOn (stripFaces n) F :=
    isHeightOn_transportStripHeight _ _ (fun _ _ => rfl) hf
  have hp : ∀ x, F x ≡ x.1.1 + x.1.2 [ZMOD 2] :=
    parity_transportStripHeight (hw.mul_left j) _ (fun _ => rfl) hfpar
  have hj' : j = -2 ∨ j = 0 ∨ j = 2 := by simpa using hj
  have hobs : stripRowTrace F ∈ cappedSlitBoundaries n (threeSlitIndexSet w) (threeSlitIndexSet w) k := by
    refine ⟨single_shift_cap hξ, ?_, ⟨F, hF, hp, fun _ => rfl⟩⟩
    intro y hy
    apply single_flat_after_shift hw hξ
    intro hy'
    have hi : y.1.1 ∈ threeSlitIndexSet w := mem_threeSlitIndexSet.mpr
      (hj'.elim (fun h => Or.inl (h ▸ hy')) (fun h => Or.inr (h.elim (fun he => Or.inl (he ▸ hy'))
        (fun he => Or.inr (he ▸ hy')))))
    exact (hy.elim And.right And.right) hi
  exact hζ.2 hobs ⟨x.1, hx⟩

private theorem single_shift_endpoint_le_two {n : ℕ} {f : stripFaces n → ℤ} {w j k : ℤ}
    (hw : Even w)
    (hf : IsHeightOn (stripFaces n) f)
    (hξ : stripRowTrace f ∈ cappedSlitBoundaries n (slitIndexSet w 0) (slitIndexSet w 0) k)
    (x : stripBoundary n) (hx : x.1.1 = j * w ∨ x.1.1 = (j + 1) * w) :
    stripRowTrace (transportStripHeight (j * w) (Equiv.refl ℤ) f) x ≤ 2 := by
  let F := transportStripHeight (j * w) (Equiv.refl ℤ) f
  have hF : IsHeightOn (stripFaces n) F :=
    isHeightOn_transportStripHeight _ _ (fun _ _ => rfl) hf
  have hflat (y : stripBoundary n) (hy : y.1.1 ∉ slitColumns w j) : stripRowTrace F y ≤ 1 := by
    rw [show stripRowTrace F y = _ from single_flat_after_shift hw hξ y hy]
    omega
  rcases hx with hx | hx
  · let y : stripBoundary n := ⟨(x.1.1 - 1, x.1.2), x.2⟩
    have hy : y.1.1 ∉ slitColumns w j := by
      intro h
      have he : j * w ≤ x.1.1 - 1 := h.1
      omega
    exact height_on_row_le_two_of_adjacent_flat hF x y
      (Or.inr (Or.inl (Prod.ext (by change x.1.1 - 1 + 1 = x.1.1; omega) rfl))) (hflat y hy)
  · let y : stripBoundary n := ⟨east x.1, x.2⟩
    have hy : y.1.1 ∉ slitColumns w j := by
      intro h
      have he : x.1.1 + 1 ≤ (j + 1) * w := h.2
      omega
    exact height_on_row_le_two_of_adjacent_flat hF x y (Or.inl rfl) (hflat y hy)

/-- On the odd slits the reflected auxiliary trace dominates the
translated single-slit trace. At a shared endpoint both heights are
bounded by the adjacent flat value plus one. -/
theorem translated_single_rows_le_reflected_three {n : ℕ} {f g : stripFaces n → ℤ} {w j k : ℤ}
    (hw : Even w) (hwpos : 1 < w) (hk : 44 ≤ k) (hke : Even k)
    (hj : j ∈ ({-3, -1, 1, 3} : Finset ℤ))
    (hf : IsHeightOn (stripFaces n) f) (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hgpar : ∀ x, g x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hξ : stripRowTrace f ∈ cappedSlitBoundaries n (slitIndexSet w 0) (slitIndexSet w 0) k)
    (hζ : stripRowTrace g ∈ cappedSlitBoundaries n (threeSlitIndexSet w) (threeSlitIndexSet w) k)
    (x : stripFaces n) (hx : x.1 ∈ stripBoundary n) :
    transportStripHeight (j * w) (Equiv.refl ℤ) f false x ≤ k - g x := by
  let F := transportStripHeight (j * w) (Equiv.refl ℤ) f
  let X : stripBoundary n := ⟨x.1, hx⟩
  have hF : F x ≤ k := single_shift_cap hξ X
  have hG : g x ≤ k := hζ.1 X
  have hp : F x % 2 = (x.1.1 + x.1.2) % 2 :=
    parity_transportStripHeight (hw.mul_left j) _ (fun _ => rfl) hfpar false x
  have hq : g x % 2 = (x.1.1 + x.1.2) % 2 := hgpar x
  have hk' := Int.even_iff.mp hke
  change F x ≤ k - g x
  by_cases hodd : x.1.1 ∈ slitColumns w j
  · by_cases heven : x.1.1 ∈ threeSlitIndexSet w
    · have he := oddSlit_meets_even_at_endpoint hj hodd heven
      have ha : F x ≤ 2 := single_shift_endpoint_le_two hw hf hξ X he
      have hb : g x ≤ 2 := threeSlit_row_le_two_of_odd hwpos hj hζ X hodd
      omega
    · have hb : g x = (x.1.1 + x.1.2) % 2 :=
        hζ.2.1 X (hx.elim (fun h => Or.inl ⟨h, heven⟩) (fun h => Or.inr ⟨h, heven⟩))
      omega
  · have ha : F x = (x.1.1 + x.1.2) % 2 := single_flat_after_shift hw hξ X hodd
    omega

private theorem clippedSlitPaths_horizontalTranslate {n : ℕ} (w i j : ℤ)
    {p : ClippedStripCrossing n} (hp : p ∈ clippedSlitPaths w i Set.univ) :
    p.horizontalTranslate (j * w) ∈ clippedSlitPaths w (i + j) Set.univ := by
  rcases hp with ⟨hs, hf, _⟩
  refine ⟨?_, ?_, fun _ _ => Set.mem_univ _⟩
  · change (i + j) * w ≤ p.start.1 + j * w ∧ p.start.1 + j * w ≤ (i + j + 1) * w
    change i * w ≤ p.start.1 ∧ p.start.1 ≤ (i + 1) * w at hs
    rw [show (i + j + 1) * w = (i + 1) * w + j * w by ring, add_mul]
    omega
  · change (i + j) * w ≤ p.finish.1 + j * w ∧ p.finish.1 + j * w ≤ (i + j + 1) * w
    change i * w ≤ p.finish.1 ∧ p.finish.1 ≤ (i + 1) * w at hf
    rw [show (i + j + 1) * w = (i + 1) * w + j * w by ring, add_mul]
    omega

private theorem slitExcursionPaths_horizontalTranslate {n : ℕ} (w i j : ℤ) (a : SlitExcursion)
    {p : ClippedStripCrossing n} (hp : p ∈ slitExcursionPaths w i a) :
    p.horizontalTranslate (j * w) ∈ slitExcursionPaths w (i + j) a := by
  refine ⟨clippedSlitPaths_horizontalTranslate w i j hp.1, ?_⟩
  have hleft : (i + j - 5) * w = (i - 5) * w + j * w := by ring
  have hright : (i + j + 6) * w = (i + 6) * w + j * w := by ring
  cases a with
  | bounded =>
      intro x hx
      obtain ⟨y, hy, rfl⟩ := (mem_horizontalTranslate_support p (j * w) x).mp hx
      have h := hp.2 y hy
      change (i + j - 5) * w < y.1 + j * w ∧ y.1 + j * w < (i + j + 6) * w
      rw [hleft, hright]
      omega
  | left =>
      obtain ⟨x, hx, h⟩ := hp.2
      refine ⟨horizontalShift (j * w) x,
        (mem_horizontalTranslate_support p (j * w) _).mpr ⟨x, hx, rfl⟩, ?_⟩
      change x.1 + j * w ≤ (i + j - 5) * w
      rw [hleft]
      omega
  | right =>
      obtain ⟨x, hx, h⟩ := hp.2
      refine ⟨horizontalShift (j * w) x,
        (mem_horizontalTranslate_support p (j * w) _).mpr ⟨x, hx, rfl⟩, ?_⟩
      change (i + j + 6) * w ≤ x.1 + j * w
      rw [hright]
      omega

private theorem shifted_bottom_bound {n M : ℕ} (f : stripFaces n → ℤ)
    (hbound : ∀ x, x.1.2 = 0 → |f x| ≤ (M : ℤ)) (d : ℤ) :
    ∀ x, x.1.2 = 0 → |transportStripHeight d (Equiv.refl ℤ) f false x| ≤ (M : ℤ) :=
  fun x hx => hbound (horizontalShiftStrip (-d) x) hx

/-- Compare the high crossings with their even translates and the
low excursions with the reflected odd translates. -/
theorem aligned_slit_event_comparisons {n M : ℕ}
    {f g : stripFaces n → ℤ} {w k : ℤ}
    (hw : Even w) (hwpos : 1 < w) (hk : 44 ≤ k) (hke : Even k)
    (hf : IsHeightOn (stripFaces n) f) (hg : IsHeightOn (stripFaces n) g)
    (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hgpar : ∀ x, g x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hξ : stripRowTrace f ∈ cappedSlitBoundaries n (slitIndexSet w 0) (slitIndexSet w 0) k)
    (hζ : IsGreatest (cappedSlitBoundaries n (threeSlitIndexSet w) (threeSlitIndexSet w) k) (stripRowTrace g))
    (hfbound : ∀ x, x.1.2 = 0 → |f x| ≤ (M : ℤ))
    (hgbound : ∀ x, x.1.2 = 0 → |g x| ≤ (k.toNat : ℤ))
    {ν : ProbabilityMeasure (StripHeights f)} {ν' : ProbabilityMeasure (StripHeights g)}
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hν : Tendsto (fun j => referenceStripProbability hf hfpar hfbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    (hν' : Tendsto (fun j => referenceStripProbability hg hgpar hgbound
      (-(ψ j : ℤ)) (ψ j : ℤ)) atTop (𝓝 ν')) :
    let μ : Measure (StripHeights f) := ν
    let μ' : Measure (StripHeights g) := ν'
    (∀ j ∈ ({-2, 0, 2} : Finset ℤ), μ.real (slitHighEvent w k 0) ≤ μ'.real (slitHighEvent w k j)) ∧
    ∀ (a : SlitExcursion) (j) (_ : j ∈ ({-3, -1, 1, 3} : Finset ℤ)),
      μ.real (clippedStripCrossingEvent (slitExcursionPaths w 0 a) (Set.Ici ((3 * k + 3) / 4))) ≤
        μ'.real (clippedStripCrossingEvent (slitExcursionPaths w j a) (Set.Iic (k / 4))) := by
  classical
  intro μ μ'
  have hshift (j : ℤ) :=
    isHeightOn_transportStripHeight (j * w) (Equiv.refl ℤ) (fun _ _ => rfl) hf
  have hshiftPar (j : ℤ) :=
    parity_transportStripHeight (hw.mul_left j) (Equiv.refl ℤ) (fun _ => rfl) hfpar
  have hshiftBound (j : ℤ) := shifted_bottom_bound f hfbound (j * w)
  constructor
  · intro j hj
    obtain ⟨μshift, ξ, hξmono, hshiftLimit⟩ :=
      exists_referenceStripProbability_subseq (hshift j) (hshiftPar j) (hshiftBound j)
    refine (clippedStripCrossingEvent_limit_transport_le false (hw.mul_left j)
      (Equiv.refl ℤ) (fun _ _ => rfl) (fun _ => rfl) hf hfpar hfbound hφ hν rfl
      (hshift j) (hshiftPar j) (hshiftBound j) hξmono hshiftLimit
      (clippedSlitPaths w 0 Set.univ) (clippedSlitPaths w j Set.univ)
      (Set.Ici ((3 * k + 3) / 4)) (Set.Ici ((3 * k + 3) / 4)) ?_
      (fun _ hx => hx)).trans ?_
    · intro p hp
      simpa only [zero_add, ClippedStripCrossing.horizontalTranslate] using clippedSlitPaths_horizontalTranslate w 0 j hp
    · exact clippedStripCrossingEvent_limit_cbc (hshift j) hg (hshiftPar j) hgpar
        (hshiftBound j) hgbound hξmono hψ hshiftLimit hν'
        (translated_single_rows_le_three hw hj hf hfpar hξ hζ) _ _
  · intro a j hj
    let G := transportStripHeight 0 (stripHeightReflection k) g
    have hG : IsHeightOn (stripFaces n) G :=
      isHeightOn_transportStripHeight 0 _ (stripHeightReflection_abs_sub k) hg
    have hGpar : ∀ x, G x ≡ x.1.1 + x.1.2 [ZMOD 2] :=
      parity_transportStripHeight (by norm_num : Even (0 : ℤ)) _ (stripHeightReflection_mod_two hke) hgpar
    have hGbound (x : stripFaces n) (hx : x.1.2 = 0) : |G x| ≤ (k.toNat : ℤ) := by
      let X : stripBoundary n := ⟨x.1, Or.inl hx⟩
      have hc : g x ≤ k := hζ.1.1 X
      have h0 : 0 ≤ g x := rowTrace_nonnegative_of_greatest (by omega) hζ X
      change |transportStripHeight 0 (stripHeightReflection k) g false x| ≤ _
      rw [transportStripHeight_reflect_zero_apply, abs_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      omega
    obtain ⟨μshift, ξ, hξmono, hshiftLimit⟩ :=
      exists_referenceStripProbability_subseq (hshift j) (hshiftPar j) (hshiftBound j)
    obtain ⟨κ, η, hηmono, hκ⟩ := exists_referenceStripProbability_subseq hG hGpar hGbound
    let P := slitExcursionPaths (n := n) w j a
    let t := (3 * k + 3) / 4
    have h₁ := clippedStripCrossingEvent_limit_transport_le false (hw.mul_left j)
      (Equiv.refl ℤ) (fun _ _ => rfl) (fun _ => rfl) hf hfpar hfbound hφ hν rfl
      (hshift j) (hshiftPar j) (hshiftBound j) hξmono hshiftLimit (slitExcursionPaths w 0 a) P
      (Set.Ici t) (Set.Ici t)
      (fun p hp => by simpa only [zero_add, ClippedStripCrossing.horizontalTranslate] using slitExcursionPaths_horizontalTranslate w 0 j a hp)
      (fun _ hx => hx)
    have h₂ := clippedStripCrossingEvent_limit_cbc (hshift j) hG (hshiftPar j) hGpar
      (hshiftBound j) hGbound hξmono hηmono hshiftLimit hκ
      (fun x hx => by
        change _ ≤ transportStripHeight 0 (stripHeightReflection k) g false x
        rw [transportStripHeight_reflect_zero_apply]
        exact translated_single_rows_le_reflected_three hw hwpos hk hke hj hf hfpar hgpar hξ hζ.1 x hx) P t
    have hback : g = transportStripHeight 0 (stripHeightReflection k) G := by
      funext x
      change _ = transportStripHeight 0 (stripHeightReflection k)
        (transportStripHeight 0 (stripHeightReflection k) g) false x
      simp only [transportStripHeight_reflect_zero_apply, sub_sub_cancel]
    have h₃ := clippedStripCrossingEvent_limit_transport_le false (by norm_num : Even (0 : ℤ))
      (stripHeightReflection k) (stripHeightReflection_abs_sub k) (stripHeightReflection_mod_two hke)
      hG hGpar hGbound hηmono hκ hback hg hgpar hgbound hψ hν'
      P P (Set.Ici t) (Set.Iic (k / 4))
      (fun p hp => by
        simpa only [zero_mul, add_zero, ClippedStripCrossing.horizontalTranslate] using slitExcursionPaths_horizontalTranslate w j 0 a hp)
      (fun x hx => by change k - x ≤ k / 4; change t ≤ x at hx; dsimp only [t] at hx; omega)
    exact h₁.trans (h₂.trans h₃)

private theorem slitHighEvent_eq_iUnion_excursions {n : ℕ} {f : stripFaces n → ℤ} (w k j : ℤ) :
    slitHighEvent (ref := f) w k j =
      ⋃ a : SlitExcursion, clippedStripCrossingEvent (slitExcursionPaths w j a) (Set.Ici ((3 * k + 3) / 4)) := by
  ext g
  constructor
  · rintro ⟨p, hp, hh⟩
    by_cases hL : ∃ x ∈ p.walk.support, x.1 ≤ (j - 5) * w
    · exact Set.mem_iUnion.mpr ⟨.left, p, ⟨hp, hL⟩, hh⟩
    by_cases hR : ∃ x ∈ p.walk.support, (j + 6) * w ≤ x.1
    · exact Set.mem_iUnion.mpr ⟨.right, p, ⟨hp, hR⟩, hh⟩
    exact Set.mem_iUnion.mpr ⟨.bounded, p, ⟨hp, fun x hx =>
      ⟨lt_of_not_ge (fun h => hL ⟨x, hx, h⟩), lt_of_not_ge (fun h => hR ⟨x, hx, h⟩)⟩⟩, hh⟩
  · intro h
    obtain ⟨a, p, hp, hh⟩ := Set.mem_iUnion.mp h
    exact ⟨p, hp.1, hh⟩

private theorem exists_slitExcursion_probability_ge_third {n : ℕ} {f : stripFaces n → ℤ}
    (μ : Measure (StripHeights f)) [IsFiniteMeasure μ] (w k j : ℤ) :
    ∃ a : SlitExcursion, μ.real (slitHighEvent w k j) / 3 ≤
      μ.real (clippedStripCrossingEvent (slitExcursionPaths w j a) (Set.Ici ((3 * k + 3) / 4))) := by
  let F (a : SlitExcursion) := clippedStripCrossingEvent (ref := f) (slitExcursionPaths w j a)
    (Set.Ici ((3 * k + 3) / 4))
  have h : μ.real (slitHighEvent w k j) ≤ ∑ a : SlitExcursion, μ.real (F a) := by
    rw [slitHighEvent_eq_iUnion_excursions]
    exact measureReal_iUnion_fintype_le F
  by_contra! hc
  have h₀ := hc .bounded
  have hL := hc .left
  have hR := hc .right
  have hcard : (Finset.univ : Finset SlitExcursion) = {.bounded, .left, .right} := by decide
  rw [hcard] at h
  simp only [Finset.sum_insert (by decide : SlitExcursion.bounded ∉ {SlitExcursion.left, .right}),
    Finset.sum_insert (by decide : SlitExcursion.left ∉ {SlitExcursion.right}), Finset.sum_singleton] at h
  change μ.real (F .bounded) < _ at h₀
  change μ.real (F .left) < _ at hL
  change μ.real (F .right) < _ at hR
  linarith

/-- The aligned even-width, even-cap slit bound at height
`⌈3k/4⌉`, with an explicit uniform deficit. The input boundary may be
any admissible capped boundary for the aligned slit. -/
theorem aligned_even_slit_probability_le {n M : ℕ} {f : stripFaces n → ℤ} {w k : ℤ}
    (hw : Even w) (hwpos : 1 < w) (hn : 17 * w ≤ (n : ℤ)) (hk : 44 ≤ k) (hke : Even k)
    (hf : IsHeightOn (stripFaces n) f) (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hξ : stripRowTrace f ∈ cappedSlitBoundaries n (slitIndexSet w 0) (slitIndexSet w 0) k)
    (hfbound : ∀ x, x.1.2 = 0 → |f x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights f)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability hf hfpar hfbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    (ν : Measure (StripHeights f)).real (slitHighEvent w k 0) ≤ 1 - 1 / 7776 := by
  classical
  let μ : Measure (StripHeights f) := ν
  let p := μ.real (slitHighEvent w k 0)
  change p ≤ _
  by_cases hp : p ≤ 1 / 2
  · exact hp.trans (by norm_num)
  obtain ⟨ζ, hζ, _⟩ := existsUnique_greatest_slit_boundary n
    (threeSlitIndexSet w) (threeSlitIndexSet w) k (by omega)
  obtain ⟨g, hg, hgpar, htrace⟩ := hζ.1.2.2
  have hgGreat : IsGreatest (cappedSlitBoundaries n (threeSlitIndexSet w)
      (threeSlitIndexSet w) k) (stripRowTrace g) := by
    rwa [show stripRowTrace g = ζ from funext htrace]
  have hcap (x : stripFaces n) (hx : x.1 ∈ stripBoundary n) : g x ≤ k := hgGreat.1.1 ⟨x.1, hx⟩
  have hgbound := greatestSlit_bottom_abs_le (by omega : 1 ≤ k) hgGreat
  have hlow (x : stripFaces n) (hx : x.1 ∈ stripBoundary n)
      (hxslit : x.1.1 ∈ slitColumns w (-1) ∪ slitColumns w 1) : g x ≤ k / 4 := by
    have htwo : g x ≤ 2 := by
      rcases hxslit with h | h
      · exact threeSlit_row_le_two_of_odd hwpos (by decide : (-1 : ℤ) ∈ ({-3, -1, 1, 3} : Finset ℤ))
          hgGreat.1 ⟨x.1, hx⟩ h
      · exact threeSlit_row_le_two_of_odd hwpos (by decide : (1 : ℤ) ∈ ({-3, -1, 1, 3} : Finset ℤ))
          hgGreat.1 ⟨x.1, hx⟩ h
    omega
  obtain ⟨νg, ψ, hψ, hνg⟩ := exists_referenceStripProbability_subseq hg hgpar hgbound
  obtain ⟨hhi, hlo⟩ :=
    aligned_slit_event_comparisons hw hwpos hk hke hf hg hfpar hgpar hξ hgGreat hfbound hgbound hφ hψ hν hνg
  obtain ⟨a, ha⟩ := exists_slitExcursion_probability_ge_third μ w k 0
  let μg : Measure (StripHeights g) := νg
  let s : Finset ℤ := {-3, -1, 1, 3}
  let L (j : ℤ) := clippedStripCrossingEvent (ref := g) (slitExcursionPaths w j a) (Set.Iic (k / 4))
  have hL (j : ℤ) (hj : j ∈ s) : (1 / 6 : ℝ) ≤ μg.real (L j) := by
    refine le_trans ?_ (ha.trans (hlo a j hj))
    change (1 / 6 : ℝ) ≤ p / 3
    linarith
  have hprod := clippedStripCrossingEvents_low_fkg hg hgpar hgbound hψ hνg
    (fun j => slitExcursionPaths w j a) (k / 4) s
  have hset : {x | ∀ j ∈ s, x ∈ L j} = slitFourLowEvents (ref := g) w k a := by
    ext x
    constructor
    · intro hx
      exact ⟨hx (-3) (by decide), hx (-1) (by decide), hx 1 (by decide), hx 3 (by decide)⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩ j hj
      rcases mem_oddSlit_of_mem_four hj with rfl | rfl | rfl | rfl <;> assumption
  have hfour : (1 / 6 : ℝ) ^ 4 ≤ μg.real (slitFourLowEvents w k a) := by
    change (∏ j ∈ s, μg.real (L j)) ≤ μg.real {x | ∀ j ∈ s, x ∈ L j} at hprod
    rw [hset] at hprod
    have hs : s.card = 4 := by decide
    calc
      (1 / 6 : ℝ) ^ 4 = ∏ _ ∈ s, (1 / 6 : ℝ) := by rw [Finset.prod_const, hs]
      _ ≤ ∏ j ∈ s, μg.real (L j) := Finset.prod_le_prod (fun _ _ => by norm_num) hL
      _ ≤ _ := hprod
  obtain ⟨j, hj, hdef⟩ :=
    exists_slitHighEvent_le_one_sub_sixth hg hgpar hgbound hψ hνg (by omega) hn hk a hcap hlow
  have hp' : p ≤ 1 - μg.real (slitFourLowEvents w k a) / 6 := (hhi j hj).trans hdef
  linarith

end SquareIce.RaySpinka.DCKMOBoundaryPushing
