import SquareIce.RaySpinka.Exploration.NestedSearch
import SquareIce.RaySpinka.Limit.Covariance

set_option autoImplicit false
set_option warningAsError true

/-!
# Reflection at half the selected boundary height

In the success estimate of Ray–Spinka, §4.2, after (4.8), we need height
zero on the boundary selected by the search at multiples of six. We
reflect across level $3m$ on the components separated from the exterior
by that level. We preserve the search and send height $6m$ to zero.
-/

open SquareIce InfiniteVolume ProbabilityTheory
open scoped Classical
namespace SquareIce.RaySpinka.SelectedReflection
open FiniteHeight FiniteColoringModel Coupling

noncomputable section

variable {E F : Finset Lattice} {a : Lattice}

private def accessible (m : ℤ) (x : Height01 E) (v : E) : Prop :=
  ∃ b ∈ internalBoundary E, Relation.ReflTransGen
    (fun u w : E => ColoringAdjacent u.1 w.1 ∧ x.1 w ≠ 3 * m) b v

private theorem accessible_bound {m : ℤ} {x : Height01 E} {v : E}
    (h : accessible m x v) :
    (0 < m → x.1 v < 3 * m) ∧ (m < 0 → 3 * m < x.1 v) := by
  obtain ⟨b, hb, p⟩ := h
  induction p with
  | refl =>
    rw [x.2.2 b hb, height01]
    split <;> omega
  | @tail u w _ e ih =>
    have hs := abs_le.mp (x.2.1 u w e.1).le
    have hn := e.2
    constructor
    · intro h
      have := ih.1 h
      omega
    · intro h
      have := ih.2 h
      omega

private theorem edge_level {m : ℤ} {x : Height01 E} {u v : E}
    (e : ColoringAdjacent u.1 v.1) (hu : accessible m x u) (hv : ¬ accessible m x v) :
    x.1 v = 3 * m := by
  obtain ⟨b, hb, p⟩ := hu
  exact Classical.byContradiction fun h => hv ⟨b, hb, p.tail ⟨e, h⟩⟩

private def reflect (m : ℤ) (x : Height01 E) : Height01 E := by
  refine ⟨fun v => if accessible m x v then x.1 v else 6 * m - x.1 v, ?_, ?_⟩
  · intro u v e
    dsimp only
    have h := x.2.1 u v e
    by_cases hu : accessible m x u <;> by_cases hv : accessible m x v
    · simpa only [if_pos hu, if_pos hv] using h
    · rw [if_pos hu, if_neg hv, show 6 * m - x.1 v = x.1 v by
        have := edge_level e hu hv
        omega]
      exact h
    · have rev : ColoringAdjacent v.1 u.1 :=
        RaySpinkaGeneralHeight.latticeGraph.adj_symm e
      rw [if_neg hu, if_pos hv, show 6 * m - x.1 u = x.1 u by
        have := edge_level rev hv hu
        omega]
      exact h
    · rw [if_neg hu, if_neg hv, sub_sub_sub_cancel_left, abs_sub_comm]
      exact h
  · intro v hv
    dsimp only
    rw [if_pos (show accessible m x v from ⟨v, hv, .refl⟩)]
    exact x.2.2 v hv

private theorem reflect_apply (m : ℤ) (x : Height01 E) (v : E) :
    (reflect m x).1 v = if accessible m x v then x.1 v else 6 * m - x.1 v := by
  rfl

private theorem reflect_involutive (m : ℤ) :
    Function.Involutive (reflect (E := E) m) := by
  intro x
  have h (v : E) : (reflect m x).1 v ≠ 3 * m ↔ x.1 v ≠ 3 * m := by
    rw [reflect_apply]
    split <;> omega
  have eq : accessible m (reflect m x) = accessible m x := by
    funext v
    simp only [accessible, h]
  apply Subtype.ext
  funext v
  rw [reflect_apply, eq, reflect_apply]
  split <;> omega

private theorem reflect_zero (m : ℤ) (x : Height01 E) (v : E) (hv : x.1 v = 6 * m) :
    (reflect m x).1 v = 0 := by
  rw [reflect_apply]
  split
  next h =>
    have hl := accessible_bound h
    omega
  next => omega

private theorem reflect_dvd (m : ℤ) (x : Height01 E) (v : E) :
    (6 : ℤ) ∣ |(reflect m x).1 v| ↔ (6 : ℤ) ∣ |x.1 v| := by
  rw [dvd_abs, dvd_abs, reflect_apply]
  split <;> omega

private theorem uniform_preimage {X : Type} [Fintype X] [Nonempty X] (e : X ≃ X) (A : Set X) :
    probability (PMF.uniformOfFintype X) (e ⁻¹' A) = probability (PMF.uniformOfFintype X) A := by
  unfold probability
  rw [← Equiv.sum_comp e (fun z => A.indicator (fun w => (PMF.uniformOfFintype X w).toReal) z)]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Set.indicator_apply, Set.mem_preimage, PMF.uniformOfFintype_apply]

private theorem probability_cover {X : Type} [Fintype X] (p : PMF X)
    (A : Set X) (B : ℤ → Set X) (M : ℕ)
    (h : ∀ x ∈ A, ∃ m : ℤ, |m| ≤ (M : ℤ) ∧ x ∈ B m) {c : ℝ}
    (hc : ∀ m, probability p (B m) ≤ c) :
    probability p A ≤ (2 * (M : ℝ) + 1) * c := by
  let I := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hi : I.card = 2 * M + 1 := by
    rw [Int.card_Icc]
    omega
  calc
    probability p A ≤ ∑ m ∈ I, probability p (B m) := by
      unfold probability
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro x _
      have hn (m : ℤ) (_ : m ∈ I) :
          0 ≤ (B m).indicator (fun w => (p w).toReal) x :=
        Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _
      by_cases hx : x ∈ A
      · obtain ⟨m, hm, hxm⟩ := h x hx
        refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_Icc.mpr (abs_le.mp hm)))
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxm]
      · rw [Set.indicator_of_notMem hx]
        exact Finset.sum_nonneg hn
    _ ≤ ∑ _m ∈ I, c := Finset.sum_le_sum fun m _ => hc m
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hi]; push_cast; rfl

open NestedSearch MaximalDomainSelectionFibre MaximalEvenDomain
open FiniteAlternating (FiniteSimplyConnected)

/-- We compare each possible selected level to zero under the same
uniform height law. In particular we keep the actual maximal domain. -/
theorem probability_level_le (root : Lattice) (hF : FiniteSimplyConnected F)
    (ha : a ∉ F) (hFE : F ⊆ E) (m : ℤ) [Fintype (Height01 E)] [Nonempty (Height01 E)] :
    probability (PMF.uniformOfFintype (Height01 E))
      {y | ∃ G, search root hF ha y = some G ∧ ∀ v ∈ bd G, extendHeight E y v = 6 * m} ≤
    probability (PMF.uniformOfFintype (Height01 E))
      {y | ∃ G, search root hF ha y = some G ∧ ∀ v ∈ bd G, extendHeight E y v = 0} := by
  let e := (reflect_involutive (E := E) m).toPerm (reflect m)
  rw [← uniform_preimage e {y | ∃ G, search root hF ha y = some G ∧
    ∀ v ∈ bd G, extendHeight E y v = 0}]
  apply probability_mono
  rintro y ⟨G, hG, h⟩
  refine ⟨G, Eq.trans ?_ hG, ?_⟩
  · refine largestPossible_congr hF ha root (fun _ => True)
      (heightGood (fun r => (6 : ℤ) ∣ r) (reflect m y))
      (heightGood (fun r => (6 : ℤ) ∣ r) y) F ?_
    intro v hv
    rw [heightGood, dif_pos (hFE hv), heightGood, dif_pos (hFE hv)]
    exact reflect_dvd m y _
  · intro v hv
    have hvE := hFE ((largestActual_some hF ha hG).1.1 (bd_subset G hv))
    have hvy := h v hv
    rw [extendHeight, dif_pos hvE] at hvy ⊢
    exact reflect_zero m y _ hvy

/-- We only need to control the size of the selected level with positive
probability to bound the probability that the selected level is zero. -/
theorem probability_bounded_le (root : Lattice) (hF : FiniteSimplyConnected F)
    (ha : a ∉ F) (hFE : F ⊆ E) (M : ℕ) [Fintype (Height01 E)] [Nonempty (Height01 E)] :
    probability (PMF.uniformOfFintype (Height01 E))
      {y | ∃ G, search root hF ha y = some G ∧
        ∃ m : ℤ, |m| ≤ (M : ℤ) ∧ ∀ v ∈ bd G, extendHeight E y v = 6 * m} ≤
    (2 * (M : ℝ) + 1) * probability (PMF.uniformOfFintype (Height01 E))
      {y | ∃ G, search root hF ha y = some G ∧ ∀ v ∈ bd G, extendHeight E y v = 0} := by
  refine probability_cover _ _ (fun m => {y | ∃ G, search root hF ha y = some G ∧
      ∀ v ∈ bd G, extendHeight E y v = 6 * m}) M ?_ (fun m => probability_level_le root hF ha hFE m)
  rintro y ⟨G, hG, m, hm, h⟩
  exact ⟨m, hm, G, hG, h⟩

end
end SquareIce.RaySpinka.SelectedReflection
