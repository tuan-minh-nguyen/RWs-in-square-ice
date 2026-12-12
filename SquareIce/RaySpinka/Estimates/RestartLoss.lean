import SquareIce.RaySpinka.Coupling.RestartLaw
import SquareIce.RaySpinka.Estimates.NestedLoss
import SquareIce.RaySpinka.Exploration.HistoryProbability

set_option autoImplicit false
set_option warningAsError true

/-!
# Loss of scale after each restart

We follow Ray–Spinka, §4.2, proof of (4.7). At the start of each pair
of searches we apply the two annulus estimates to the uniform marginal
laws. We average over the observations and test every event determined
by the preceding stages.
-/

open scoped ENNReal
open SquareIce InfiniteVolume ProbabilityTheory MeasureTheory
namespace SquareIce.RaySpinka.NestedLoss

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight EvenDomainPadding NestedHistory ProtectedIteration.SourceProcess Coupling

variable {a : Lattice} {X : Type}

/-- When the first stage is fixed, a time-zero event is constant. -/
theorem zero_event (f : X → ℕ → Stage a) (s : Stage a) (hs : ∀ x, f x 0 = s)
    (B : Set (ℕ → Stage a)) (hB : ∀ w v, (∀ j ≤ 0, w j = v j) → w ∈ B → v ∈ B) :
    f ⁻¹' B = Set.univ ∨ f ⁻¹' B = ∅ := by
  rcases (f ⁻¹' B).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inr h
  left
  apply Set.eq_univ_of_forall
  intro y
  refine hB (f x) (f y) ?_ hx
  intro j hj
  rw [Nat.eq_zero_of_le_zero hj, hs, hs]

/-- After removing the common first stage we can test the same event
one time earlier on the remaining path. We preserve its intersection
with every event of the remaining path. -/
theorem tail_event (p : PMF X) (f : X → ℕ → Stage a) (s : Stage a) (hs : ∀ x, f x 0 = s)
    (i : ℕ) (B : Set (ℕ → Stage a))
    (hB : ∀ w v, (∀ j ≤ i + 1, w j = v j) → w ∈ B → v ∈ B) :
    ∃ B' : Set (ℕ → Stage a), (∀ w v, (∀ j ≤ i, w j = v j) → w ∈ B' → v ∈ B') ∧
      (p.map f).toOuterMeasure B = (p.map (tail ∘ f)).toOuterMeasure B' ∧
      (∀ A : Set (ℕ → Stage a), (p.map f).toOuterMeasure (B ∩ tail ⁻¹' A) =
        (p.map (tail ∘ f)).toOuterMeasure (B' ∩ A)) ∧
      ∀ w ∈ B', ∃ v ∈ B, tail v = w := by
  let cons (w : ℕ → Stage a) (j : ℕ) := match j with
    | 0 => s
    | k + 1 => w k
  have hc (x : X) : cons (tail (f x)) = f x := by
    funext j
    cases j with
    | zero => exact (hs x).symm
    | succ => rfl
  have he : f ⁻¹' B = (tail ∘ f) ⁻¹' (cons ⁻¹' B) := by
    ext x
    simp only [Set.mem_preimage, Function.comp_apply, hc]
  refine ⟨cons ⁻¹' B, ?_, ?_, ?_, fun w hw => ⟨cons w, hw, rfl⟩⟩
  · intro w v heq
    apply hB (cons w) (cons v)
    intro j hj
    cases j with
    | zero => rfl
    | succ j => exact heq j (Nat.le_of_succ_le_succ hj)
  · rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, he]
  · intro A
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, Set.preimage_inter,
      Set.preimage_inter, he]
    rfl

private theorem mass_le {Y : Type} [Fintype Y] {q : PMF Y} {A : Set Y} {r : ℝ}
    (h : probability q A ≤ r) : q.toOuterMeasure A ≤ ENNReal.ofReal r := by
  rw [probability_eq_toOuterMeasure_toReal] at h
  refine (ENNReal.ofReal_toReal ?_).symm.le.trans (ENNReal.ofReal_le_ofReal h)
  rw [PMF.toOuterMeasure_apply]
  exact q.tsum_coe_indicator_ne_top _

/-- For every history event we bound the probability of losing at least
$2u+1$ dyadic scales in the next pair of searches. On failure or success
the path is constant thereafter. -/
theorem loss_bound {C c : ℝ} (hC : 0 ≤ C)
    (hmiss : ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D → ∀ q u : ℕ, vertexBox 0 (2 ^ (q + u)) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D)) {x | miss q u x} ≤ C * Real.exp (-c * u))
    {U : Finset Lattice} {p : PMF (ℕ → Stage a)} (h : RestartLaw 0 a U p)
    (i u : ℕ) (B : Set (ℕ → Stage a))
    (hB : ∀ w v, (∀ j ≤ i, w j = v j) → w ∈ B → v ∈ B) :
    p.toOuterMeasure (B ∩ {w | 2 * u + 1 ≤
      sourceScale 0 (w i).domain - sourceScale 0 (w (i + 1)).domain}) ≤
      ENNReal.ofReal (2 * C * Real.exp (-c * u)) * p.toOuterMeasure B := by
  classical
  induction h generalizing i B with
  | failed | common =>
    simp [PMF.toOuterMeasure_pure_apply]
  | mix p q _ ih =>
    rw [← one_mul ((p.bind q).toOuterMeasure _)]
    apply RetainedFiltration.bind_le
    intro x hx
    rw [one_mul]
    exact ih x hx i B hB
  | @pair U F E _ _ _ _ hF ha hFE _ heF heE hE p hl hr _ _ ih =>
    let f : Height01 F × Height01 E → ℕ → Stage a := path 0 hF ha
    have hs (z) : f z 0 = .pending F hF ha := rfl
    cases i with
    | zero =>
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, Set.preimage_inter]
      rcases zero_event f _ hs B hB with he | he
      · rw [he, Set.univ_inter, (p.toOuterMeasure_apply_eq_one_iff _).mpr
          (Set.subset_univ _), mul_one]
        exact mass_le (pair_probability hF ha hFE p hl hr hC
          (hmiss F hF heF) (hmiss E hE heE) u)
      · rw [he, Set.empty_inter, measure_empty, mul_zero]
    | succ i =>
      obtain ⟨B', hb', hmass, hinter, _⟩ := tail_event p f _ hs i B hB
      let A := {w : ℕ → Stage a | 2 * u + 1 ≤
        sourceScale 0 (w i).domain - sourceScale 0 (w (i + 1)).domain}
      change (p.map f).toOuterMeasure (B ∩ tail ⁻¹' A) ≤ _ * (p.map f).toOuterMeasure B
      rw [hinter A, hmass]
      exact ih i B' hb'

/-- We include the initial search in the larger height. We test every
event determined by the stages observed up to the current time. -/
theorem full_loss_bound {C c : ℝ} (hC : 0 ≤ C)
    (hmiss : ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D → ∀ q u : ℕ, vertexBox 0 (2 ^ (q + u)) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D)) {x | miss q u x} ≤ C * Real.exp (-c * u))
    {D E : Finset Lattice} [Fintype (Height01 D)] [Nonempty (Height01 D)]
    (hD : FiniteSimplyConnected D) (heD : EvenBoundary D)
    (hE : FiniteSimplyConnected E) (ha : a ∉ E) (hED : E ⊆ D)
    (p : PMF (Height01 D × Height01 E))
    (hlarge : p.map Prod.fst = PMF.uniformOfFintype (Height01 D))
    (hnext : RestartLaw 0 a E (p.map (fun z => tail (stage 0 hE ha z.1 z.2))))
    (i u : ℕ) (B : Set (ℕ → Stage a))
    (hB : ∀ w v, (∀ j ≤ i, w j = v j) → w ∈ B → v ∈ B) :
    (p.map (fun z => stage 0 hE ha z.1 z.2)).toOuterMeasure (B ∩ {w | 2 * u + 1 ≤
      sourceScale 0 (w i).domain - sourceScale 0 (w (i + 1)).domain}) ≤
      ENNReal.ofReal (2 * C * Real.exp (-c * u)) *
        (p.map (fun z => stage 0 hE ha z.1 z.2)).toOuterMeasure B := by
  let g := fun z : Height01 D × Height01 E => stage 0 hE ha z.1 z.2
  let A (i : ℕ) := {w : ℕ → Stage a | 2 * u + 1 ≤
    sourceScale 0 (w i).domain - sourceScale 0 (w (i + 1)).domain}
  have hs (z) : g z 0 = .pending E hE ha := rfl
  cases i with
  | zero =>
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, Set.preimage_inter]
    rcases zero_event g _ hs B hB with he | he
    · rw [he, Set.univ_inter, (p.toOuterMeasure_apply_eq_one_iff _).mpr
        (Set.subset_univ _), mul_one]
      let H := {x : Height01 D | u + 1 ≤ sourceScale 0 (some E) -
        sourceScale 0 (NestedSearch.search 0 hE ha x)}
      have hsub : g ⁻¹' A 0 ⊆ Prod.fst ⁻¹' H := by
        intro z hz
        change 2 * u + 1 ≤ sourceScale 0 (some E) -
          sourceScale 0 (retained 0 hE ha z.1 z.2 1) at hz
        rw [first] at hz
        exact le_trans (by omega : u + 1 ≤ 2 * u + 1) hz
      refine (p.toOuterMeasure.mono hsub).trans ?_
      change p.toOuterMeasure (Prod.fst ⁻¹' H) ≤ _
      rw [← PMF.toOuterMeasure_map_apply, hlarge]
      have hp := initial_probability hE ha hED hC (hmiss D hD heD) u
      have hc' : C ≤ 2 * C := by rw [two_mul]; exact le_add_of_nonneg_right hC
      exact mass_le (hp.trans (mul_le_mul_of_nonneg_right hc' (Real.exp_pos _).le))
    · rw [he, Set.empty_inter, measure_empty, mul_zero]
  | succ i =>
    obtain ⟨B', hb', hmass, hinter, _⟩ := tail_event p g _ hs i B hB
    change (p.map g).toOuterMeasure (B ∩ tail ⁻¹' A i) ≤
      _ * (p.map g).toOuterMeasure B
    rw [hinter, hmass]
    exact loss_bound hC hmiss hnext i u B' hb'

end SquareIce.RaySpinka.NestedLoss
