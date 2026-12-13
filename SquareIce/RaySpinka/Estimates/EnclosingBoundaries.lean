import SquareIce.RaySpinka.Estimates.AnnulusReflection

set_option autoImplicit false
set_option warningAsError true

/-!
# Essential boundaries enclosing a fixed box

We follow Ray–Spinka, §4.1. Given a boundary at height $6m$ enclosing
a box, we construct at least $3|m|$ successive essential boundaries
enclosing the same box.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero

open FiniteAlternating (FiniteSimplyConnected VertexConnected height01_even_iff)
open FiniteHeight FiniteColoringModel MaximalEvenDomain Coupling

variable {E D G : Finset Lattice} {L R : ℤ}

private theorem difference_constant {S : Set Lattice} (hS : VertexConnected S)
    {f g : Lattice → ℤ} (hf : IsHeight f) (hg : IsHeight g)
    (hc : ∀ v ∈ S, (f v : ZMod 3) = (g v : ZMod 3))
    {v w : Lattice} (hv : v ∈ S) (hw : w ∈ S) : f v - g v = f w - g w := by
  have hp := hS.2 v hv w hw
  clear hw
  induction hp with
  | refl => rfl
  | @tail u w _ e ih =>
    have h := eq_of_abs_one_of_cast_eq
      ((isHeight_iff_adjacent _).mp hf u w e.1)
      ((isHeight_iff_adjacent _).mp hg u w e.1)
      (by rw [Int.cast_sub, Int.cast_sub, hc u e.2.1, hc w e.2.2])
    omega

/-- If the two possible boundary heights differ by four, all boundary
vertices must have the same height. We extend the colours modulo three
by the alternating colours outside, then compare the two lifts. -/
theorem same_level (hD : FiniteSimplyConnected D) {h : Lattice → ℤ} (hh : IsHeight h)
    (hb : ∀ v ∈ bd D, EvenVertex v ∧ |h v - L| = 2) :
    ∃ K : ℤ, |K - L| = 2 ∧ ∀ v ∈ bd D, h v = K := by
  classical
  let f := fun v => h v - L
  let g := fun v => height01 v - 1
  let c := fun v => if v ∈ D then (f v : ZMod 3) else (g v : ZMod 3)
  have step {k : Lattice → ℤ} (hk : IsHeight k) (z : ℤ) : IsHeight (fun v => k v - z) := by
    rw [isHeight_iff_adjacent]
    intro v w e
    simpa only [sub_sub_sub_cancel_right] using (isHeight_iff_adjacent _).mp hk v w e
  have hf : IsHeight f := step hh L
  have hg : IsHeight g := step height01_isHeight 1
  have cross {v w : Lattice} (hv : v ∈ D) (hw : w ∉ D) (e : ColoringAdjacent v w) :
      g w = 0 ∧ c v ≠ c w := by
    have b := hb v (mem_bd_iff.mpr ⟨hv,w,hw,e⟩)
    have hz : g w = 0 := by
      simp only [g, height01, if_neg ((evenVertex_iff_not_of_adjacent e).mp b.1), sub_self]
    refine ⟨hz, ?_⟩
    simp only [c, if_pos hv, if_neg hw, hz, Int.cast_zero, f]
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 2)).mp b.2 with e | e <;> rw [e] <;> decide
  have hc : IsProperColoring c := by
    rw [isProperColoring_iff_adjacent]
    intro v w e
    by_cases hv : v ∈ D <;> by_cases hw : w ∈ D
    · simpa only [c, if_pos hv, if_pos hw] using
        (isProperColoring_iff_adjacent _).mp (height_isProperColoring f hf) v w e
    · exact (cross hv hw e).2
    · exact (cross hw hv (coloringAdjacent_symm e)).2.symm
    · simpa only [c, if_neg hv, if_neg hw] using
        (isProperColoring_iff_adjacent _).mp (height_isProperColoring g hg) v w e
  obtain ⟨k, ⟨hk, _, hkc⟩, _⟩ :=
    existsUnique_height_of_properColoring c hc ((c (0, 0)).val : ℤ) (by simp)
  obtain ⟨v, hv⟩ := internalBoundary_nonempty (D := D) hD.domain.1
  have hvb : v.1 ∈ bd D := Finset.mem_image.mpr ⟨v, hv, rfl⟩
  refine ⟨h v.1, (hb v.1 hvb).2, fun w hw => ?_⟩
  obtain ⟨_, i, hi, ei⟩ := mem_bd_iff.mp hvb
  obtain ⟨hwD, j, hj, ej⟩ := mem_bd_iff.mp hw
  have hi' := (cross v.2 hi ei).1
  have hj' := (cross hwD hj ej).1
  have d := difference_constant hD.domain hk hf
    (fun u hu => (hkc u).trans (if_pos hu)) v.2 hwD
  have d' := difference_constant hD.complement hk hg
    (fun u hu => (hkc u).trans (if_neg hu)) hi hj
  have s := abs_le.mp ((isHeight_iff_adjacent _).mp hk _ _ ei).le
  have t := abs_le.mp ((isHeight_iff_adjacent _).mp hk _ _ ej).le
  have u := (hb v.1 hvb).2
  have z := (hb w hw).2
  rw [abs_eq (by decide : (0 : ℤ) ≤ 2)] at u z
  unfold f at d
  omega

/-- Starting from $G$, we adjoin the vertices of $D$ where the height differs
from $L$ by at least two. We take the component of the origin and fill
its bounded complementary components. -/
private theorem intermediate {a : Lattice} (hD : FiniteSimplyConnected D) (ha : a ∉ D)
    {y : Height01 E} (hDE : D ⊆ E) (hL : Even L)
    (hb : ∀ v ∈ bd D, extendHeight E y v = L)
    (hg : Admissible D 0 (fun v => 2 ≤ |extendHeight E y v - L|) G) :
    ∃ J, Admissible D 0 (fun v => |extendHeight E y v - L| = 2) J ∧ G ⊆ J := by
  let h := extendHeight E y
  let U := D.filter (fun v => v ∈ G ∨ 2 ≤ |h v - L|)
  have hGU : G ⊆ U := fun _ hv => Finset.mem_filter.mpr ⟨hg.1 hv, Or.inl hv⟩
  let V := rootComponent U 0
  have hGV : G ⊆ V := by
    intro v hv
    have p := hg.2.2.1.domain.2 0 hg.2.1 v hv
    refine mem_rootComponent.mpr ⟨hGU hv, ?_⟩
    clear hv
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail ⟨e.1, hGU e.2.1, hGU e.2.2⟩
  have hVD : V ⊆ D := fun _ hv => (Finset.mem_filter.mp (mem_rootComponent.mp hv).1).1
  have hs := subset_fill hVD a
  refine ⟨fill D V a, ⟨fill_subset _ _ _, hs (hGV hg.2.1),
    simplyConnected_fill hVD hD (rootComponent_connected (hGU hg.2.1)) ha, ?_⟩, hGV.trans hs⟩
  intro v hv
  have hU : v ∈ bd U := bd_rootComponent_subset (bd_fill_subset hVD hD.complement ha hv)
  obtain ⟨hvU, w, hwU, he⟩ := mem_bd_iff.mp hU
  obtain ⟨hvD, hor⟩ := Finset.mem_filter.mp hvU
  have hbig : 2 ≤ |h v - L| := by
    rcases hor with hvG | hbig
    · exact (hg.2.2.2 v (mem_bd_of_subset hGU hU hvG)).2
    · exact hbig
  have hwD : w ∈ D := by
    by_contra hw
    have h0 : h v = L := hb v (mem_bd_iff.mpr ⟨hvD, w, hw, he⟩)
    rw [h0, sub_self, abs_zero] at hbig
    omega
  have hsmall : |h w - L| < 2 :=
    lt_of_not_ge fun ht => hwU (Finset.mem_filter.mpr ⟨hwD, Or.inr ht⟩)
  have hstep : |h v - h w| = 1 :=
    (isHeight_iff_adjacent _).mp (extendHeight_isHeight E y) _ _ he
  have heq : |h v - L| = 2 := by
    have htri := abs_sub_le (h v) (h w) L
    omega
  refine ⟨(height01_even_iff E y ⟨v, hDE hvD⟩).mp ?_, heq⟩
  change |extendHeight E y v - L| = 2 at heq
  rw [extendHeight, dif_pos (hDE hvD), abs_eq (by decide : (0 : ℤ) ≤ 2)] at heq
  rw [Int.even_iff] at hL ⊢
  omega

/-- On the boundary of $G$ the height may vary. If it differs from $L$
by at least two everywhere, we enclose $G$ by an essential boundary. -/
theorem next_enclosing_of_abs (hD : FiniteSimplyConnected D) {y : Height01 E}
    (hDE : D ⊆ E) (hL : Even L) (hb : ∀ v ∈ bd D, extendHeight E y v = L)
    (hg : Admissible D 0 (fun v => 2 ≤ |extendHeight E y v - L|) G) :
    ∃ B K, Next y D L B K ∧ G ⊆ B := by
  obtain ⟨a, ha⟩ := hD.complement.1
  obtain ⟨J, hJ, hGJ⟩ := intermediate hD ha hDE hL hb hg
  obtain ⟨B, hB, hm⟩ := exists_largest hD ha ⟨J, hJ⟩
  obtain ⟨K, hK, hbk⟩ := same_level hB.2.2.1 (extendHeight_isHeight E y) hB.2.2.2
  have hk : Even K := by
    rw [Int.even_iff] at hL ⊢
    rw [abs_eq (by decide : (0 : ℤ) ≤ 2)] at hK
    omega
  exact ⟨B, K, ⟨hD, hk, hK, ⟨hB.1, hB.2.1, hB.2.2.1,
    fun v hv => ⟨(hB.2.2.2 v hv).1, hbk v hv⟩⟩, hm⟩, hGJ.trans (hm J hJ)⟩

/-- We specialise to a constant boundary height $R$ on $G$. -/
theorem next_enclosing (hD : FiniteSimplyConnected D) {y : Height01 E}
    (hDE : D ⊆ E) (hL : Even L) (hb : ∀ v ∈ bd D, extendHeight E y v = L)
    (hg : Admissible D 0 (fun v => extendHeight E y v = R) G) (hr : 2 ≤ |R - L|) :
    ∃ B K, Next y D L B K ∧ G ⊆ B := by
  refine next_enclosing_of_abs hD hDE hL hb ⟨hg.1, hg.2.1, hg.2.2.1, ?_⟩
  intro v hv
  obtain ⟨he, h⟩ := hg.2.2.2 v hv
  exact ⟨he, by simpa only [h] using hr⟩

/-- We can take $n$ essential steps from the boundary of $D$ at height $L$
while still enclosing the box of radius $2^q$. Each next domain is the
largest admissible one on whose boundary the height differs by two. -/
def HasEssentialBoundaries (q : ℕ) (y : Height01 E) : ℕ → Finset Lattice → ℤ → Prop
  | 0, D, _ => vertexBox 0 (2 ^ q) ⊆ D
  | n + 1, D, L => ∃ J K, Next y D L J K ∧ HasEssentialBoundaries q y n J K

private theorem enclosing_steps {q : ℕ} {y : Height01 E}
    (hG : vertexBox 0 (2 ^ q) ⊆ G) (n : ℕ) (hD : FiniteSimplyConnected D)
    (hDE : D ⊆ E) (hL : Even L) (hb : ∀ v ∈ bd D, extendHeight E y v = L)
    (hg : Admissible D 0 (fun v => extendHeight E y v = R) G)
    (hr : 2 * (n : ℤ) ≤ |R - L|) :
    HasEssentialBoundaries q y n D L := by
  induction n generalizing D L with
  | zero => exact hG.trans hg.1
  | succ n ih =>
    obtain ⟨B, K, s, hGB⟩ := next_enclosing hD hDE hL hb hg (by omega)
    have hnext : 2 * (n : ℤ) ≤ |R - K| := by
      have htri := abs_sub_le R K L
      have := s.jump
      omega
    exact ⟨B, K, s, ih s.level.2.2.1 (s.level.1.trans hDE) s.even
      (fun v hv => (s.level.2.2.2 v hv).2) ⟨hGB, hg.2⟩ hnext⟩

open EvenDomainPadding

/-- To exclude a large boundary level we only need an upper tail for the
number of essential boundaries enclosing the same deterministic box. -/
theorem probability_high_le [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (hE : FiniteSimplyConnected E) (he : EvenBoundary E) (q M : ℕ) :
    probability (PMF.uniformOfFintype (Height01 E)) {y | high q M y} ≤
    probability (PMF.uniformOfFintype (Height01 E))
      {y | HasEssentialBoundaries q y (3 * (M + 1)) E 0} := by
  apply probability_mono
  rintro y ⟨G, hG, m, hm, hg⟩
  have hb (v : Lattice) (hv : v ∈ bd E) : extendHeight E y v = 0 := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    rw [extendHeight, dif_pos u.2]
    exact height_boundary_zero he y u hu
  apply enclosing_steps hG _ hE (Finset.Subset.refl E) Even.zero hb hg
  rw [sub_zero, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 6)]
  omega

end SquareIce.RaySpinka.SelectedZero
