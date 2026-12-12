import SquareIce.RaySpinka.Estimates.NestedLoss
import SquareIce.RaySpinka.Estimates.SelectedReflection
import SquareIce.RaySpinka.Finite.CertifiedEvenDomainClient

set_option autoImplicit false
set_option warningAsError true

/-!
# Selection at height zero in a single uniform height

In the application of Ray–Spinka, §4.2, after (4.8), the search domain
can be any intermediate domain containing the given box. We bound the
probability of exact zero for the first selected boundary. The two events
in the hypotheses depend only on the height and the deterministic box sizes.
-/

open SquareIce InfiniteVolume ProbabilityTheory MeasureTheory
namespace SquareIce.RaySpinka.SelectedZero

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel MaximalEvenDomain MaximalDomainSelectionFibre
open NestedSearch NestedLoss Coupling

variable {E F : Finset Lattice} {a : Lattice}

/-- A boundary at height $6m$ with $|m|>M$ encloses the box of radius $2^q$. -/
def high (q M : ℕ) (y : Height01 E) : Prop :=
  ∃ G, vertexBox 0 (2 ^ q) ⊆ G ∧ ∃ m : ℤ, (M : ℤ) < |m| ∧
    Admissible E 0 (fun v => extendHeight E y v = 6 * m) G

private theorem selected_level (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (hFE : F ⊆ E) {G : Finset Lattice} {y : Height01 E}
    (hs : search 0 hF ha y = some G) :
    ∃ m : ℤ, Admissible E 0 (fun v => extendHeight E y v = 6 * m) G := by
  have hg := (largestActual_some hF ha hs).1
  have hGE := hg.1.trans hFE
  have hb (v : G) (hv : v ∈ internalBoundary G) :
      EvenVertex v.1 ∧ extendHeight E y v.1 % 6 = 0 := by
    have hh := hg.2.2.2 v.1 (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    have hd := hh.2.2
    rw [heightGood, dif_pos (hGE v.2), dvd_abs] at hd
    rw [extendHeight, dif_pos (hGE v.2)]
    exact ⟨hh.1, Int.emod_eq_zero_of_dvd hd⟩
  obtain ⟨L, h6, hL⟩ := exists_constant_boundary_height_six hg.2.2.1
    (fun v : G => extendHeight E y v.1)
    (fun _ _ e => (isHeight_iff_adjacent _).mp (extendHeight_isHeight E y) _ _ e)
    hb ⟨0, hg.2.1⟩
  obtain ⟨m, rfl⟩ := Int.dvd_of_emod_eq_zero h6
  refine ⟨m, hGE, hg.2.1, hg.2.2.1, fun v hv => ⟨(hg.2.2.2 v hv).1, ?_⟩⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  exact hL w hw

/-- We exclude the two exceptional events and then reflect each remaining
possible boundary level to zero, preserving the selected domain. -/
theorem probability_zero [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (hF : FiniteSimplyConnected F) (ha : a ∉ F) (hFE : F ⊆ E) {q u M : ℕ}
    (hbox : vertexBox 0 (2 ^ (q + u)) ⊆ F)
    (hmiss : probability (PMF.uniformOfFintype (Height01 E)) {y | miss q u y} ≤ 1 / 4)
    (hhigh : probability (PMF.uniformOfFintype (Height01 E)) {y | high q M y} ≤ 1 / 4) :
    1 / (2 * (2 * (M : ℝ) + 1)) ≤ probability (PMF.uniformOfFintype (Height01 E))
      {y | ∃ G, search 0 hF ha y = some G ∧ ∀ v ∈ bd G, extendHeight E y v = 0} := by
  let p := PMF.uniformOfFintype (Height01 E)
  let A := {y : Height01 E | miss q u y}
  let B := {y : Height01 E | high q M y}
  have hu : probability p (A ∪ B) ≤ 1 / 2 := by
    let _ : MeasurableSpace (Height01 E) := ⊤
    have eq (S : Set (Height01 E)) : probability p S = p.toMeasure.real S := by
      rw [probability_eq_toOuterMeasure_toReal, measureReal_def,
        p.toMeasure_apply_eq_toOuterMeasure_apply (show MeasurableSet S from trivial)]
    rw [eq]
    refine (measureReal_union_le _ _).trans ?_
    rw [← eq A, ← eq B]
    exact (add_le_add hmiss hhigh).trans (by norm_num)
  have hc : 1 / 2 ≤ probability p (A ∪ B)ᶜ := by
    linarith only [probability_add_compl p (A ∪ B), hu]
  rw [div_mul_eq_div_div,
    div_le_iff₀ (by positivity), mul_comm]
  refine hc.trans ((probability_mono ?_).trans
    (SelectedReflection.probability_bounded_le 0 hF ha hFE M))
  intro y hy
  obtain ⟨G, hs, hG⟩ := search_contains hF ha hbox (fun h => hy (Or.inl h))
  obtain ⟨m, hm⟩ := selected_level hF ha hFE hs
  exact ⟨G, hs, m, le_of_not_gt (fun h => hy (Or.inr ⟨G, hG, m, h, hm⟩)),
    fun v hv => (hm.2.2.2 v hv).2⟩

end SquareIce.RaySpinka.SelectedZero
