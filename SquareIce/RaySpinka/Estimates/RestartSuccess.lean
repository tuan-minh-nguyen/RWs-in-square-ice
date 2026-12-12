import SquareIce.RaySpinka.Coupling.FirstPair
import SquareIce.RaySpinka.Estimates.RestartLoss
import SquareIce.RaySpinka.Estimates.SelectedZero

set_option autoImplicit false
set_option warningAsError true

/-!
# Success in two successive iterations

We follow Ray–Spinka, §4.2, (4.8). First we control the decrease in
the dyadic scale. We then apply the reflection estimate in the larger
of the two new domains. We work with the path law of the repeated
coupling, including the initial search and all unsuccessful searches.
-/

open scoped ENNReal
open SquareIce InfiniteVolume ProbabilityTheory MeasureTheory
namespace SquareIce.RaySpinka.RestartSuccess

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight EvenDomainPadding NestedHistory NestedSearch NestedLoss Coupling
open ProtectedIteration ProtectedIteration.SourceProcess IteratedCoupling

variable {a : Lattice} {F E U : Finset Lattice} {q u M q₀ : ℕ} {C c : ℝ}

private theorem box_of_le (h : q + 1 ≤ sourceScale 0 (some F)) :
    vertexBox 0 (2 ^ q) ⊆ F := by
  obtain ⟨j, hj, hd⟩ := dyadicScaleGate_some.mp (sourceScale_gate_of_le
    (C₀ := 2 ^ q) (r := 1) (by rw [mul_one]) h)
  rw [mul_one] at hj
  exact (vertexBox_subset_vertexBox 0 hj).trans hd

private theorem pair_zero [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (hF : FiniteSimplyConnected F) (ha : a ∉ F) (hFE : F ⊆ E)
    (p : PMF (Height01 F × Height01 E))
    (hr : p.map Prod.snd = PMF.uniformOfFintype (Height01 E))
    (run : ∀ z ∈ p.support, Run 0 a hF ha z.1 z.2)
    (hbox : vertexBox 0 (2 ^ (q + u)) ⊆ F)
    (hm : probability (PMF.uniformOfFintype (Height01 E)) {y | miss q u y} ≤ 1 / 4)
    (hh : probability (PMF.uniformOfFintype (Height01 E)) {y | SelectedZero.high q M y} ≤ 1 / 4) :
    ENNReal.ofReal (1 / (2 * (2 * (M : ℝ) + 1))) ≤
      (p.map (path 0 hF ha)).toOuterMeasure {w | (w 1).met} := by
  have hp := SelectedZero.probability_zero hF ha hFE hbox hm hh
  rw [probability_eq_toOuterMeasure_toReal, ← hr, PMF.toOuterMeasure_map_apply] at hp
  rw [PMF.toOuterMeasure_map_apply]
  refine (ENNReal.ofReal_le_ofReal hp).trans (ENNReal.ofReal_toReal_le.trans
    (p.toOuterMeasure_mono ?_))
  rintro z ⟨⟨G, hy, hz⟩, hs⟩
  have adm := (MaximalDomainSelectionFibre.largestActual_some hF ha hy).1
  have hx := same_domain_of_zero (run z hs) hy hz adm.2.2.1 (fun hv => ha (adm.1 hv))
  change (tail (path 0 hF ha (z.1,z.2)) 0).met
  rw [path_common hy hx]
  trivial

variable (hC : 0 ≤ C)
    (hmiss : ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D → ∀ q u : ℕ, vertexBox 0 (2 ^ (q + u)) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D)) {x | miss q u x} ≤ C * Real.exp (-c * u))
    (hu : C * Real.exp (-c * u) ≤ 1 / 4)
    (hhigh : ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D → ∀ q ≥ q₀, vertexBox 0 (2 ^ (q + u)) ⊆ D →
      ¬ vertexBox 0 (2 ^ (q + 3 * u + 1)) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D)) {x | SelectedZero.high q M x} ≤ 1 / 4)

include hmiss hu hhigh in
/-- On domains of comparable scales, we test the first selected boundary
in the higher absolute height. We also count previously successful paths. -/
private theorem next_success {p : PMF (ℕ → Stage a)} (h : RestartLaw 0 a U p)
    (hq : q₀ ≤ q) (hout : ¬ vertexBox 0 (2 ^ (q + 3 * u + 1)) ⊆ U) :
    ENNReal.ofReal (1 / (2 * (2 * (M : ℝ) + 1))) *
        p.toOuterMeasure {w | q + u + 1 ≤ sourceScale 0 (w 0).domain} ≤
      p.toOuterMeasure {w | (w 1).met} := by
  classical
  induction h with
  | failed => simp [PMF.toOuterMeasure_pure_apply, Stage.domain, sourceScale]
  | common =>
    have h₁ : ENNReal.ofReal (1 / (2 * (2 * (M : ℝ) + 1))) ≤ 1 := by
      rw [ENNReal.ofReal_le_one]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) M])
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, Stage.met,
      if_true]
    split
    · rw [mul_one]; exact h₁
    · simp
  | mix p q _ ih =>
    rw [← one_mul ((p.bind q).toOuterMeasure {w | (w 1).met})]
    apply RetainedFiltration.bind_le
    intro x hx
    rw [one_mul]
    exact ih x hx hout
  | @pair U F E _ _ _ _ hF ha hFE hEU _ heE hE p _ hr run _ _ =>
    by_cases hs : q + u + 1 ≤ sourceScale 0 (some F)
    · have box := box_of_le hs
      have sub := box.trans hFE
      have hz := pair_zero hF ha hFE p hr run box ((hmiss E hE heE q u sub).trans hu)
        (hhigh E hE heE q hq sub (fun h => hout (h.trans hEU)))
      refine le_trans ?_ hz
      rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr ?_, mul_one]
      rintro w hw
      obtain ⟨z, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
      exact hs
    · rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr ?_, mul_zero]
      · exact bot_le
      rw [Set.disjoint_left]
      intro w hw
      obtain ⟨z, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
      exact hs

include hmiss hu hhigh in
/-- The common calculation at time zero and at every later restart.
The old smaller domain bounds the new larger domain. -/
private theorem two_steps {X : Type} [Fintype X] (p : PMF X) (f : X → ℕ → Stage a)
    (s : Stage a) (hs : ∀ x, f x 0 = s) (hd : s.domain = some U)
    (next : RestartLaw 0 a U (p.map (tail ∘ f)))
    (loss : (p.map f).toOuterMeasure {w | 2 * u + 1 ≤
      sourceScale 0 (w 0).domain - sourceScale 0 (w 1).domain} ≤
      ENNReal.ofReal (2 * C * Real.exp (-c * u)))
    (B : Set (ℕ → Stage a)) (hB : ∀ w v, (∀ j ≤ 0, w j = v j) → w ∈ B → v ∈ B)
    (gate : ∀ w ∈ B, ¬ (w 0).met ∧ DyadicScaleGate 0 (2 ^ (q₀ + 3 * u)) 1 (w 0).domain) :
    ENNReal.ofReal (1 / (2 * (2 * (M : ℝ) + 1)) * (1 / 2)) * (p.map f).toOuterMeasure B ≤
      (p.map f).toOuterMeasure (B ∩ {w | (w 2).met}) := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, Set.preimage_inter]
  rcases zero_event f s hs B hB with he | he
  · rw [he, Set.univ_inter, (p.toOuterMeasure_apply_eq_one_iff _).mpr
      (Set.subset_univ _), mul_one]
    obtain ⟨x, _⟩ := p.support_nonempty
    have hgate := (gate (f x) (show x ∈ f ⁻¹' B by rw [he]; trivial)).2
    rw [hs, hd] at hgate
    obtain ⟨j, hj, hjU⟩ := dyadicScaleGate_some.mp hgate
    rw [mul_one] at hj
    have hstart := sourceScale_le_of_gate ((vertexBox_subset_vertexBox 0 hj).trans hjU)
    let q := sourceScale 0 (some U) - (3 * u + 1)
    have hq : q₀ ≤ q := by unfold q; omega
    have hout : ¬ vertexBox 0 (2 ^ (q + 3 * u + 1)) ⊆ U := by
      intro h
      have := sourceScale_le_of_gate h
      unfold q at this
      omega
    have hnext := next_success hmiss hu hhigh next hq hout
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply] at hnext
    rw [ENNReal.ofReal_mul (by positivity)]
    refine le_trans (mul_le_mul_right ?_ _) hnext
    let A := (tail ∘ f) ⁻¹' {w : ℕ → Stage a | q + u + 1 ≤ sourceScale 0 (w 0).domain}
    have hbad : probability p Aᶜ ≤ 1 / 2 := by
      rw [PMF.toOuterMeasure_map_apply] at loss
      have hsmall : 2 * C * Real.exp (-c * u) ≤ 1 / 2 := by linarith only [hu]
      apply probability_le_of_toOuterMeasure_le_ofReal
      · norm_num
      refine le_trans (p.toOuterMeasure.mono ?_) (loss.trans (ENNReal.ofReal_le_ofReal hsmall))
      intro z hz
      change ¬ q + u + 1 ≤ sourceScale 0 (f z 1).domain at hz
      change 2 * u + 1 ≤ sourceScale 0 (f z 0).domain - sourceScale 0 (f z 1).domain
      rw [hs, hd]
      unfold q at hz
      omega
    have hgood : 1 / 2 ≤ probability p A := by linarith only [hbad, probability_add_compl p A]
    rw [probability_eq_toOuterMeasure_toReal] at hgood
    exact (ENNReal.ofReal_le_ofReal hgood).trans ENNReal.ofReal_toReal_le
  · rw [he, measure_empty, mul_zero]
    exact bot_le

private theorem whole {p : PMF (ℕ → Stage a)} {d : ℝ≥0∞} {A : Set (ℕ → Stage a)}
    (h : p.toOuterMeasure (Set.univ ∩ A) ≤ d * p.toOuterMeasure Set.univ) :
    p.toOuterMeasure A ≤ d := by
  rwa [Set.univ_inter, (p.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _),
    mul_one] at h

include hC hmiss hu hhigh in
private theorem success_bound {p : PMF (ℕ → Stage a)} (h : RestartLaw 0 a U p)
    (i : ℕ) (B : Set (ℕ → Stage a))
    (hB : ∀ w v, (∀ j ≤ i, w j = v j) → w ∈ B → v ∈ B)
    (gate : ∀ w ∈ B, ¬ (w i).met ∧ DyadicScaleGate 0 (2 ^ (q₀ + 3 * u)) 1 (w i).domain) :
    ENNReal.ofReal (1 / (2 * (2 * (M : ℝ) + 1)) * (1 / 2)) * p.toOuterMeasure B ≤
      p.toOuterMeasure (B ∩ {w | (w (i + 2)).met}) := by
  classical
  induction h generalizing i B with
  | failed =>
    have hn : (fun _ => (.failed : Stage a)) ∉ B := fun hw => not_dyadicScaleGate_none (gate _ hw).2
    simp [PMF.toOuterMeasure_pure_apply, hn]
  | @common _ I =>
    have hn : (fun _ => (.common I : Stage a)) ∉ B := fun hw => (gate _ hw).1 trivial
    simp [PMF.toOuterMeasure_pure_apply, hn]
  | mix p q _ ih =>
    rw [← one_mul ((p.bind q).toOuterMeasure (B ∩ _))]
    apply RetainedFiltration.bind_le
    intro x hx
    rw [one_mul]
    exact ih x hx i B hB gate
  | @pair U F E _ _ _ _ hF ha hFE hEU heF heE hE p hl hr run next ih =>
    let f : Height01 F × Height01 E → ℕ → Stage a := path 0 hF ha
    have hs (z) : f z 0 = .pending F hF ha := rfl
    cases i with
    | zero =>
      have h := RestartLaw.pair hFE hEU heF heE hE p hl hr run next
      exact two_steps hmiss hu hhigh p f _ hs rfl next
        (whole (loss_bound hC hmiss h 0 u Set.univ (fun _ _ _ _ => trivial))) B hB gate
    | succ i =>
      obtain ⟨B', hb', hmass, hinter, hlift⟩ := tail_event p f _ hs i B hB
      let A := {w : ℕ → Stage a | (w (i + 2)).met}
      change _ * (p.map f).toOuterMeasure B ≤ (p.map f).toOuterMeasure (B ∩ tail ⁻¹' A)
      rw [hinter, hmass]
      apply ih i B' hb'
      intro w hw
      obtain ⟨v, hv, rfl⟩ := hlift w hw
      exact gate v hv

include hC hmiss hu hhigh in
/-- We test success against any history event before success on which
the current domain still contains a box of the required size. The bound
holds at every time, including the initial search on the two diamonds. -/
theorem full_success_bound {D : Finset Lattice} [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (hD : FiniteSimplyConnected D) (heD : EvenBoundary D)
    {hE : FiniteSimplyConnected E} {ha : a ∉ E} (hED : E ⊆ D)
    (r : RepeatedLaw D E hE ha 0)
    (i : ℕ) (B : Set (ℕ → Stage a))
    (hB : ∀ w v, (∀ j ≤ i, w j = v j) → w ∈ B → v ∈ B)
    (gate : ∀ w ∈ B, ¬ (w i).met ∧ DyadicScaleGate 0 (2 ^ (q₀ + 3 * u)) 1 (w i).domain) :
    let p := r.law.map (fun z => stage 0 hE ha z.1 z.2)
    ENNReal.ofReal (1 / (2 * (2 * (M : ℝ) + 1)) * (1 / 2)) * p.toOuterMeasure B ≤
      p.toOuterMeasure (B ∩ {w | (w (i + 2)).met}) := by
  let f := fun z : Height01 D × Height01 E => stage 0 hE ha z.1 z.2
  have hs (z) : f z 0 = .pending E hE ha := rfl
  cases i with
  | zero =>
    exact two_steps hmiss hu hhigh r.law f _ hs rfl r.restarts
      (whole (full_loss_bound hC hmiss hD heD hE ha hED r.law r.large_height r.restarts
        0 u Set.univ (fun _ _ _ _ => trivial))) B hB gate
  | succ i =>
    obtain ⟨B', hb', hmass, hinter, hlift⟩ := tail_event r.law f _ hs i B hB
    let A := {w : ℕ → Stage a | (w (i + 2)).met}
    change _ * (r.law.map f).toOuterMeasure B ≤ (r.law.map f).toOuterMeasure (B ∩ tail ⁻¹' A)
    rw [hinter, hmass]
    apply success_bound hC hmiss hu hhigh r.restarts i B' hb'
    intro w hw
    obtain ⟨v, hv, rfl⟩ := hlift w hw
    exact gate v hv

end SquareIce.RaySpinka.RestartSuccess
