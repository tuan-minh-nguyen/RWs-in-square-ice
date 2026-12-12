import SquareIce.RaySpinka.Estimates.SourceScale
import SquareIce.RaySpinka.Exploration.NestedHistory

set_option autoImplicit false
set_option warningAsError true

/-!
# Loss of scale in the alternating exploration

We follow Ray–Spinka, §4.2, proof of (4.7). We test two deterministic
annuli in the two heights. If both contain a suitable boundary, we can
perform both searches and retain a domain containing the inner box.
We allow either search to fail and count the full remaining loss on failure.
-/

open SquareIce InfiniteVolume ProbabilityTheory MeasureTheory
namespace SquareIce.RaySpinka.NestedLoss

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight MaximalDomainSelectionFibre NestedSearch NestedHistory
open MaximalEvenDomain (Admissible largestPossible_none_iff actual_compatible)
open ProtectedIteration.SourceProcess Coupling

variable {D E F : Finset Lattice} {a : Lattice} {q u : ℕ}

/-- We find no simply connected even domain in the outer box that contains
the inner box and has boundary height divisible by six. -/
def miss (q u : ℕ) (x : Height01 D) : Prop :=
  ¬ ∃ I, Admissible (vertexBox 0 (2 ^ (q + u))) 0
    (heightGood (fun r => (6 : ℤ) ∣ r) x) I ∧ vertexBox 0 (2 ^ q) ⊆ I

private theorem box_of_scale (hs : sourceScale 0 (some F) = q + 1) :
    vertexBox 0 (2 ^ q) ⊆ F := by
  by_cases h : vertexBox 0 (2 ^ 0) ⊆ F
  · rw [sourceScale, if_pos h] at hs
    rw [← Nat.succ.inj hs]
    exact vertexBox_enclosedDyadicExponent h
  · rw [sourceScale, if_neg h] at hs
    omega

/-- Whenever the annulus contains a suitable boundary, the search in any
larger domain selects a domain containing the inner box. -/
theorem search_contains (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    {x : Height01 D} (hbox : vertexBox 0 (2 ^ (q + u)) ⊆ F) (hw : ¬ miss q u x) :
    ∃ G, search 0 hF ha x = some G ∧ vertexBox 0 (2 ^ q) ⊆ G := by
  obtain ⟨I, hi, hI⟩ := not_not.mp hw
  let p := fun r => (6 : ℤ) ∣ r
  have h : Admissible F 0 (fun v => True ∧ heightGood p x v) I :=
    ⟨hi.1.trans hbox, hi.2.1, hi.2.2.1,
      fun v hv => ⟨(hi.2.2.2 v hv).1, trivial, (hi.2.2.2 v hv).2⟩⟩
  cases hs : search 0 hF ha x with
  | none =>
    exact ((largestPossible_none_iff hF ha 0 (fun _ => True) (heightGood p x) F).mp
      hs ⟨I, actual_compatible F h⟩).elim
  | some G => exact ⟨G, rfl, hI.trans ((largestActual_some hF ha hs).2 I h)⟩

/-- At time zero we search in the larger height inside the smaller domain. -/
theorem initial_loss (hE : FiniteSimplyConnected E) (ha : a ∉ E) {x : Height01 D}
    (hs : sourceScale 0 (some E) = q + u + 1)
    (hloss : u + 1 ≤ sourceScale 0 (some E) - sourceScale 0 (search 0 hE ha x)) :
    miss q u x := by
  by_contra hw
  obtain ⟨G, hx, hbox⟩ := search_contains hE ha (box_of_scale hs) hw
  rw [hx] at hloss
  have := sourceScale_le_of_gate hbox
  omega

/-- We first search in the height on the larger domain. Inside the
selected domain we search in the other height. Both events on the right
refer to fixed boxes, even though the second search domain is random. -/
theorem pair_loss (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    {x : Height01 D} {y : Height01 E} (hs : sourceScale 0 (some F) = q + u + u + 1)
    (hloss : 2 * u + 1 ≤ sourceScale 0 (some F) -
      sourceScale 0 (advance 0 x y (.pending F hF ha)).domain) :
    miss q u x ∨ miss (q + u) u y := by
  by_cases hy : miss (q + u) u y
  · exact Or.inr hy
  left
  by_contra hx
  obtain ⟨G, hsel, hbox⟩ := search_contains hF ha (box_of_scale hs) hy
  have hG := (largestActual_some hF ha hsel).1
  have haG : a ∉ G := fun hv => ha (hG.1 hv)
  obtain ⟨H, hsel', hinner⟩ := search_contains hG.2.2.1 haG hbox hx
  have hH := (largestActual_some hG.2.2.1 haG hsel').1
  have heq : (advance 0 x y (.pending F hF ha)).domain = some H := by
    rw [advance, select_of_some hG.2.2.1 haG hsel,
      select_of_some hH.2.2.1 (fun hv => haG (hH.1 hv)) hsel']
    split <;> rfl
  rw [heq] at hloss
  have := sourceScale_le_of_gate hinner
  omega

private theorem probability_loss_le_zero {Ω : Type*} [Fintype Ω] (p : PMF Ω) {k s : ℕ}
    (h : ¬ k ≤ s) (f : Ω → ℕ) : probability p {ω | k ≤ s - f ω} ≤ 0 := by
  have he : {ω | k ≤ s - f ω} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
    exact fun hω => h (hω.trans (Nat.sub_le _ _))
  rw [he]
  simp [probability]

/-- The initial search requires just one annulus estimate in the larger height. -/
theorem initial_probability [Fintype (Height01 D)] [Nonempty (Height01 D)]
    (hE : FiniteSimplyConnected E) (ha : a ∉ E) (hED : E ⊆ D) {C c : ℝ} (hC : 0 ≤ C)
    (h : ∀ q u : ℕ, vertexBox 0 (2 ^ (q + u)) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D)) {x | miss q u x} ≤ C * Real.exp (-c * u))
    (u : ℕ) :
    probability (PMF.uniformOfFintype (Height01 D))
      {x | u + 1 ≤ sourceScale 0 (some E) - sourceScale 0 (search 0 hE ha x)} ≤
      C * Real.exp (-c * u) := by
  by_cases hu : u + 1 ≤ sourceScale 0 (some E)
  · let q := sourceScale 0 (some E) - (u + 1)
    have hs : sourceScale 0 (some E) = q + u + 1 := by unfold q; omega
    exact (probability_mono (fun _ hx => initial_loss hE ha hs hx)).trans
      (h q u ((box_of_scale hs).trans hED))
  · exact (probability_loss_le_zero _ hu _).trans (mul_nonneg hC (Real.exp_pos _).le)

/-- For a fresh pair we need only the two marginal laws and the
single-height annulus estimates of Ray–Spinka, Corollary 4.2. -/
theorem pair_probability [Fintype (Height01 F)] [Nonempty (Height01 F)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (hF : FiniteSimplyConnected F) (ha : a ∉ F) (hFE : F ⊆ E)
    (p : PMF (Height01 F × Height01 E))
    (hx : p.map Prod.fst = PMF.uniformOfFintype (Height01 F))
    (hy : p.map Prod.snd = PMF.uniformOfFintype (Height01 E)) {C c : ℝ} (hC : 0 ≤ C)
    (h₁ : ∀ q u : ℕ, vertexBox 0 (2 ^ (q + u)) ⊆ F →
      probability (PMF.uniformOfFintype (Height01 F)) {x | miss q u x} ≤ C * Real.exp (-c * u))
    (h₂ : ∀ q u : ℕ, vertexBox 0 (2 ^ (q + u)) ⊆ E →
      probability (PMF.uniformOfFintype (Height01 E)) {y | miss q u y} ≤ C * Real.exp (-c * u))
    (u : ℕ) :
    probability p {z | 2 * u + 1 ≤ sourceScale 0 (some F) -
      sourceScale 0 (advance 0 z.1 z.2 (.pending F hF ha)).domain} ≤
      2 * C * Real.exp (-c * u) := by
  by_cases hu : 2 * u + 1 ≤ sourceScale 0 (some F)
  · let q := sourceScale 0 (some F) - (2 * u + 1)
    have hs : sourceScale 0 (some F) = q + u + u + 1 := by unfold q; omega
    have houter := box_of_scale hs
    have hmiddle : vertexBox 0 (2 ^ (q + u)) ⊆ F :=
      (vertexBox_subset_vertexBox 0 (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (Nat.le_add_right (q + u) u))).trans houter
    let A := {x : Height01 F | miss q u x}
    let B := {y : Height01 E | miss (q + u) u y}
    let _ : MeasurableSpace (Height01 F × Height01 E) := ⊤
    have eq (S : Set (Height01 F × Height01 E)) : probability p S = p.toMeasure.real S := by
      rw [probability_eq_toOuterMeasure_toReal, measureReal_def,
        p.toMeasure_apply_eq_toOuterMeasure_apply (show MeasurableSet S from trivial)]
    have map {X : Type} [Fintype X] (f : Height01 F × Height01 E → X) (S : Set X) :
        p.toMeasure.real (f ⁻¹' S) = probability (p.map f) S := by
      rw [← eq, probability_eq_toOuterMeasure_toReal, probability_eq_toOuterMeasure_toReal,
        PMF.toOuterMeasure_map_apply]
    refine (probability_mono (T := (Prod.fst ⁻¹' A) ∪ (Prod.snd ⁻¹' B)) ?_).trans ?_
    · exact fun _ hz => pair_loss hF ha hs hz
    · rw [eq, mul_assoc, two_mul]
      refine (measureReal_union_le _ _).trans ?_
      rw [map, map, hx, hy]
      exact add_le_add (h₁ q u hmiddle) (h₂ (q + u) u (houter.trans hFE))
  · exact (probability_loss_le_zero _ hu _).trans
      (mul_nonneg (mul_nonneg (by norm_num) hC) (Real.exp_pos _).le)

end SquareIce.RaySpinka.NestedLoss
