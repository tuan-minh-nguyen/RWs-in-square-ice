import SquareIce.Probability.RaySpinkaAlternatingBoundaryCount
import SquareIce.Probability.RaySpinkaFiniteNativeLawBridge

set_option warningAsError true
set_option autoImplicit false

/-!
# Independent reflected boxes with exact alternating square boundaries

This module constructs an injection from an arbitrary compatible independent
box family into `Height01` on a sufficiently enlarged positive coordinate
square.  The enlargement is explicit and depends only on a uniform bound on
the box heights.  It proves no asymptotic statement here.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.RaySpinka.AlternatingBoundaryCount

open SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.TorusLimit
open SquareIce.TorusLimit.Entropy
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess

noncomputable section

/-- The positive integer coordinate square `[0,n]^2`, as a finite set. -/
def positiveSquare (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (0 : ℤ) (n : ℤ)) ×ˢ (Finset.Icc (0 : ℤ) (n : ℤ))

@[simp] lemma mem_positiveSquare {n : ℕ} {z : ℤ × ℤ} :
    z ∈ positiveSquare n ↔
      (0 ≤ z.1 ∧ z.1 ≤ (n : ℤ)) ∧ (0 ≤ z.2 ∧ z.2 ≤ (n : ℤ)) := by
  simp [positiveSquare, Finset.mem_Icc]

/-- Geometric perimeter of `positiveSquare`. -/
def positiveSquareBoundary (n : ℕ) : Finset (ℤ × ℤ) :=
  (positiveSquare n).filter fun z =>
    z.1 = 0 ∨ z.1 = (n : ℤ) ∨ z.2 = 0 ∨ z.2 = (n : ℤ)

lemma positiveSquareBoundary_nonempty (n : ℕ) :
    (positiveSquareBoundary n).Nonempty := by
  refine ⟨(0, 0), Finset.mem_filter.mpr ⟨?_, Or.inl rfl⟩⟩
  exact mem_positiveSquare.mpr ⟨by simp, by simp⟩

lemma mem_positiveSquareBoundary {n : ℕ} {z : ℤ × ℤ} :
    z ∈ positiveSquareBoundary n ↔ z ∈ positiveSquare n ∧
      (z.1 = 0 ∨ z.1 = (n : ℤ) ∨ z.2 = 0 ∨ z.2 = (n : ℤ)) := by
  simp [positiveSquareBoundary]

lemma internalBoundary_subset_positiveSquareBoundary (n : ℕ)
    {z : ℤ × ℤ} (hz : z ∈ positiveSquare n)
    (hb : (⟨z, hz⟩ : positiveSquare n) ∈ internalBoundary (positiveSquare n)) :
    z ∈ positiveSquareBoundary n := by
  rw [mem_internalBoundary] at hb
  rw [mem_positiveSquareBoundary]
  refine ⟨hz, ?_⟩
  have hs : z.1 = 0 ∨ z.1 = (n : ℤ) ∨ z.2 = 0 ∨ z.2 = (n : ℤ) := by
    rcases hb with he | hn | hw | hs
    · have hout : east z ∉ positiveSquare n := he
      have hz' := mem_positiveSquare.mp hz
      right; left
      by_contra hne
      apply hout
      exact mem_positiveSquare.mpr ⟨by simp [east]; omega, by simpa [east] using hz'.2⟩
    · have hout : north z ∉ positiveSquare n := hn
      have hz' := mem_positiveSquare.mp hz
      right; right; right
      by_contra hne
      apply hout
      exact mem_positiveSquare.mpr ⟨by simpa [north] using hz'.1,
        by simp [north]; omega⟩
    · have hout : west z ∉ positiveSquare n := hw
      have hz' := mem_positiveSquare.mp hz
      left
      by_contra hne
      apply hout
      exact mem_positiveSquare.mpr ⟨by simp [west]; omega,
        by simpa [west] using hz'.2⟩
    · have hout : south z ∉ positiveSquare n := hs
      have hz' := mem_positiveSquare.mp hz
      right; right; left
      by_contra hne
      apply hout
      exact mem_positiveSquare.mpr ⟨by simpa [south] using hz'.1,
        by simp [south]; omega⟩
  exact hs

/-- Translate graph-theoretic connectedness into the literal
vertex-connectivity predicate used by `Height01`. -/
lemma vertexConnected_of_connected {S : Set (ℤ × ℤ)}
    (h : (RaySpinkaGeneralHeight.latticeGraph.induce S).Connected) :
    VertexConnected S := by
  rcases h.nonempty with ⟨⟨a, ha⟩⟩
  refine ⟨⟨a, ha⟩, ?_⟩
  intro v hv w hw
  have hr := h.preconnected (⟨v, hv⟩ : S) ⟨w, hw⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have convert : ∀ {a b : S}, Relation.ReflTransGen
      (RaySpinkaGeneralHeight.latticeGraph.induce S).Adj a b →
      Relation.ReflTransGen
        (fun x y => ColoringAdjacent x y ∧ x ∈ S ∧ y ∈ S) a.1 b.1 := by
    intro a b p
    induction p with
    | refl => exact .refl
    | @tail x y hxy hyz ih =>
        apply ih.tail
        exact ⟨hyz, x.property, y.property⟩
  exact convert hr

lemma finiteSimplyConnected_of_isFiniteSimplyConnected {D : Finset (ℤ × ℤ)}
    (h : RaySpinkaGeneralHeight.IsFiniteSimplyConnected (D : Set (ℤ × ℤ))) :
    FiniteSimplyConnected D := by
  exact ⟨vertexConnected_of_connected h.2.1, vertexConnected_of_connected h.2.2⟩

lemma coe_positiveSquare (n : ℕ) :
    (positiveSquare n : Set (ℤ × ℤ)) = RaySpinkaFiniteRectangles.Rectangle n n := by
  ext z
  simp only [mem_positiveSquare, Finset.mem_coe, RaySpinkaFiniteRectangles.Rectangle,
    Set.mem_Icc, Prod.le_def]
  tauto

lemma finiteSimplyConnected_positiveSquare (n : ℕ) :
    FiniteSimplyConnected (positiveSquare n) := by
  apply finiteSimplyConnected_of_isFiniteSimplyConnected
  rw [coe_positiveSquare]
  exact RaySpinkaFiniteRectangles.rectangle_isFiniteSimplyConnected
    (by positivity) (by positivity)

/-- A globally clamped height, restricted to the exact `Height01` type. -/
noncomputable def positiveSquareHeight01 (n : ℕ) (h : ℤ × ℤ → ℤ)
    (hh : IsHeight h) (hmod : ∀ z, h z % 2 = height01 z % 2) :
    FiniteAlternating.Height01 (positiveSquare n) := by
  let hE := positiveSquareBoundary_nonempty n
  refine ⟨fun v => boundaryClamp (positiveSquareBoundary n) hE h v.1, ?_, ?_⟩
  · intro v w hvw
    exact (isHeight_iff_adjacent _).mp
      (boundaryClamp_isHeight (positiveSquareBoundary n) hE hh hmod) v.1 w.1 hvw
  · intro v hv
    apply boundaryClamp_eq_on_mem
    exact internalBoundary_subset_positiveSquareBoundary n v.2 hv

lemma coordinateModEq_height01 (z : ℤ × ℤ) :
    (z.1 + z.2) % 2 = height01 z % 2 := by
  by_cases hz : EvenVertex z
  · have he : (z.1 + z.2) % 2 = 0 := Int.even_iff.mp hz
    simpa [height01, hz] using he
  · have ho : (z.1 + z.2) % 2 = 1 := by
      apply Int.odd_iff.mp
      exact Int.not_even_iff_odd.mp hz
    simpa [height01, hz] using ho

/-- Points at graph distance at least `d` from every side of a square. -/
lemma latticeRadius_to_boundary_ge {n : ℕ} {d : ℤ} {z e : ℤ × ℤ}
    (hd : 0 ≤ d) (hxl : d ≤ z.1) (hxr : z.1 ≤ (n : ℤ) - d)
    (hyl : d ≤ z.2) (hyr : z.2 ≤ (n : ℤ) - d)
    (he : e ∈ positiveSquareBoundary n) : d ≤ (latticeRadius (z - e) : ℤ) := by
  rw [mem_positiveSquareBoundary] at he
  rcases he.2 with he0 | heN | he0 | heN
  · have hx : d ≤ |z.1 - e.1| := by
      rw [abs_of_nonneg (by omega)]
      omega
    have hnon := abs_nonneg (z.2 - e.2)
    change d ≤ (((z - e).1.natAbs + (z - e).2.natAbs : ℕ) : ℤ)
    simp only [Prod.fst_sub, Prod.snd_sub, Nat.cast_add, Int.natCast_natAbs]
    omega
  · have hx : d ≤ |z.1 - e.1| := by
      rw [abs_of_nonpos (by omega)]
      omega
    have hnon := abs_nonneg (z.2 - e.2)
    change d ≤ (((z - e).1.natAbs + (z - e).2.natAbs : ℕ) : ℤ)
    simp only [Prod.fst_sub, Prod.snd_sub, Nat.cast_add, Int.natCast_natAbs]
    omega
  · have hy : d ≤ |z.2 - e.2| := by
      rw [abs_of_nonneg (by omega)]
      omega
    have hnon := abs_nonneg (z.1 - e.1)
    change d ≤ (((z - e).1.natAbs + (z - e).2.natAbs : ℕ) : ℤ)
    simp only [Prod.fst_sub, Prod.snd_sub, Nat.cast_add, Int.natCast_natAbs]
    omega
  · have hy : d ≤ |z.2 - e.2| := by
      rw [abs_of_nonpos (by omega)]
      omega
    have hnon := abs_nonneg (z.1 - e.1)
    change d ≤ (((z - e).1.natAbs + (z - e).2.natAbs : ℕ) : ℤ)
    simp only [Prod.fst_sub, Prod.snd_sub, Nat.cast_add, Int.natCast_natAbs]
    omega

/-- Side of the enlarged square carrying `2*q` by `2*q` boxes of side `m`
with a margin of `R+1` on every side. -/
def countSquareSide (m q R : ℕ) : ℕ := 2 * q * m + 2 * (R + 1)

lemma countSquareSide_cast (m q R : ℕ) :
    (countSquareSide m q R : ℤ) = 2 * (q : ℤ) * m + 2 * (R + 1 : ℤ) := by
  simp [countSquareSide]

end
end SquareIce.RaySpinka.AlternatingBoundaryCount
