import SquareIce.Probability.DCKMOStripLimit
import SquareIce.Probability.DCKMOQuadProbability

set_option autoImplicit false
set_option warningAsError true

/-!
# Association on finite windows of the infinite strip

The finite rectangular measures with their exact reference trace satisfy
signed FKG. Passing the inequality to a weak strip limit gives positive
association for decreasing events on a finite window. This is the
finite-window FKG property used in DCKMO Section 3.3 (DOI 10.4171/JEMS/1436).
-/

open Filter MeasureTheory Set Topology
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.DCKMOBoundaryPushing

namespace SquareIce.DCKMOStripBoundary

private theorem referenceStripProbability_window_antitone_fkg {n M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {l r u v : ℤ} (hl : l ≤ u) (hr : v ≤ r)
    (P Q : (stripRectangle u v n → ℤ) → Prop)
    (hP : ∀ f g, f ≤ g → P g → P f) (hQ : ∀ f g, f ≤ g → Q g → Q f) :
    let μ : Measure (StripHeights ref) := referenceStripProbability href hpar hbound l r
    μ.real {h | P (restrictToStripRectangle h.1)} *
      μ.real {h | Q (restrictToStripRectangle h.1)} ≤
      μ.real {h | P (restrictToStripRectangle h.1) ∧ Q (restrictToStripRectangle h.1)} := by
  intro μ
  rw [referenceStripProbability_window href hpar hbound hl hr P,
    referenceStripProbability_window href hpar hbound hl hr Q,
    referenceStripProbability_window href hpar hbound hl hr (fun f => P f ∧ Q f)]
  let D := stripRectangle l r n
  let B := stripRectangleBoundary l r n
  let f := restrictToStripRectangle (l := l) (r := r) ref
  let A := heightsWithTrace B f
  let i := Set.inclusion (stripRectangle_subset n hl hr)
  let _ : Finite A := finite_heightsWithTrace_strip (fun _ hx => Or.inl (Or.inl hx))
    (fun x hx => hbound (Set.inclusion (stripRectangle_subset_stripFaces l r n) x) hx)
  have hf : f ∈ A :=
    ⟨fun {_ _} h => href h, fun x => hpar (Set.inclusion (stripRectangle_subset_stripFaces l r n) x),
      fun _ _ => rfl⟩
  let _ : Nonempty A := ⟨⟨f, hf⟩⟩
  let G := latticeGraph.induce D
  let parity (x : D) := x.1.1 + x.1.2
  let _ : Finite (ExactBoundaryHeight G parity B f) := inferInstanceAs (Finite A)
  let _ : Nonempty (ExactBoundaryHeight G parity B f) := inferInstanceAs (Nonempty A)
  exact exactBoundaryHeight_antitone_fkg G parity B f (fun g => P (g ∘ i)) (fun g => Q (g ∘ i))
    (fun _ _ h => hP _ _ (fun x => h (i x))) (fun _ _ h => hQ _ _ (fun x => h (i x)))

/-- Decreasing cylinder events on a common rectangle are positively
associated under a weak limit of the exact finite strip laws. For events
on two different rectangles one can enlarge the observation rectangle
to contain both. -/
theorem referenceStripProbability_limit_antitone_fkg {n M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    {u v : ℤ} (P Q : (stripRectangle u v n → ℤ) → Prop)
    (hP : ∀ f g, f ≤ g → P g → P f) (hQ : ∀ f g, f ≤ g → Q g → Q f) :
    (ν : Measure (StripHeights ref)).real {h | P (restrictToStripRectangle h.1)} *
      (ν : Measure (StripHeights ref)).real {h | Q (restrictToStripRectangle h.1)} ≤
      (ν : Measure (StripHeights ref)).real
        {h | P (restrictToStripRectangle h.1) ∧ Q (restrictToStripRectangle h.1)} := by
  let law (j : ℕ) : ProbabilityMeasure (StripHeights ref) :=
    referenceStripProbability href hpar hbound (-(φ j : ℤ)) (φ j : ℤ)
  have ht (E : (stripRectangle u v n → ℤ) → Prop) :
      Tendsto (fun j => (law j : Measure (StripHeights ref)).real {h | E (restrictToStripRectangle h.1)})
        atTop (𝓝 ((ν : Measure (StripHeights ref)).real {h | E (restrictToStripRectangle h.1)})) := by
    have h := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hν (isClopen_strip_window E)
    simpa only [law, Function.comp_def, measureReal_def,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]
      using (NNReal.continuous_coe.tendsto _).comp h
  refine le_of_tendsto_of_tendsto ((ht P).mul (ht Q)) (ht fun f => P f ∧ Q f) ?_
  filter_upwards [eventually_ge_atTop (u.natAbs + v.natAbs)] with j hj
  have hφj : j ≤ φ j := hφ.id_le j
  have hu : -(φ j : ℤ) ≤ u := by omega
  have hv : v ≤ (φ j : ℤ) := by omega
  exact referenceStripProbability_window_antitone_fkg href hpar hbound hu hv P Q hP hQ

/-- Increasing window events are positively associated as well, by
applying the decreasing-event inequality to their complements. -/
theorem referenceStripProbability_limit_monotone_fkg {n M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    {u v : ℤ} (P Q : (stripRectangle u v n → ℤ) → Prop) (hP : Monotone P) (hQ : Monotone Q) :
    let μ : Measure (StripHeights ref) := ν
    let A := {h | P (restrictToStripRectangle h.1)}
    let B := {h | Q (restrictToStripRectangle h.1)}
    μ.real A * μ.real B ≤ μ.real (A ∩ B) := by
  intro μ A B
  have hmA : MeasurableSet A := (isClopen_strip_window P).1.measurableSet
  have hmB : MeasurableSet B := (isClopen_strip_window Q).1.measurableSet
  have h := referenceStripProbability_limit_antitone_fkg href hpar hbound hφ hν
    (fun f => ¬ P f) (fun f => ¬ Q f) (fun _ _ hle hp h => hp (hP hle h)) (fun _ _ hle hq h => hq (hQ hle h))
  change μ.real Aᶜ * μ.real Bᶜ ≤ μ.real (Aᶜ ∩ Bᶜ) at h
  rw [← compl_union, measureReal_compl hmA, measureReal_compl hmB, measureReal_compl (hmA.union hmB),
    probReal_univ] at h
  have hu := measureReal_union_add_inter (μ := μ) (s := A) hmB (measure_ne_top μ _) (measure_ne_top μ _)
  nlinarith only [h, hu]

/-- Positive association for an increasing exhaustion of two events
passes to their unions. -/
theorem measureReal_mul_iUnion_le_inter_of_monotone {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {A C : ℕ → Set Ω}
    (hA : Monotone A) (hC : Monotone C) (h : ∀ j, μ.real (A j) * μ.real (C j) ≤ μ.real (A j ∩ C j)) :
    μ.real (⋃ j, A j) * μ.real (⋃ j, C j) ≤ μ.real ((⋃ j, A j) ∩ ⋃ j, C j) := by
  have hinter : ((⋃ j, A j) ∩ ⋃ j, C j) = ⋃ j, A j ∩ C j := by
    ext h
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact ⟨max i j, hA (le_max_left _ _) hi, hC (le_max_right _ _) hj⟩
    · rintro ⟨j, hj, hj'⟩
      exact ⟨⟨j, hj⟩, ⟨j, hj'⟩⟩
  have ht {S : ℕ → Set Ω} (hs : Monotone S) :
      Tendsto (fun j => μ.real (S j)) atTop (𝓝 (μ.real (⋃ j, S j))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hs)
  rw [hinter]
  exact le_of_tendsto_of_tendsto' ((ht hA).mul (ht hC))
    (ht (fun _ _ hij => Set.inter_subset_inter (hA hij) (hC hij)))
    h

/-- Positive association also holds for increasing unions of decreasing
window events. In particular, bounded-width approximations may be taken
before passing to a crossing event in the whole strip. -/
theorem referenceStripProbability_limit_antitone_fkg_iUnion {n M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    (P Q : (j : ℕ) → (stripRectangle (-(j : ℤ)) j n → ℤ) → Prop)
    (hP : ∀ j f g, f ≤ g → P j g → P j f) (hQ : ∀ j f g, f ≤ g → Q j g → Q j f) :
    let A (j : ℕ) : Set (StripHeights ref) := {h | P j (restrictToStripRectangle h.1)}
    let C (j : ℕ) : Set (StripHeights ref) := {h | Q j (restrictToStripRectangle h.1)}
    Monotone A → Monotone C →
    (ν : Measure (StripHeights ref)).real (⋃ j, A j) *
      (ν : Measure (StripHeights ref)).real (⋃ j, C j) ≤
      (ν : Measure (StripHeights ref)).real ((⋃ j, A j) ∩ ⋃ j, C j) := by
  intro A C hA hC
  let μ : Measure (StripHeights ref) := ν
  exact measureReal_mul_iUnion_le_inter_of_monotone μ hA hC
    (fun j => referenceStripProbability_limit_antitone_fkg href hpar hbound hφ hν
      (P j) (Q j) (hP j) (hQ j))

end SquareIce.DCKMOStripBoundary

