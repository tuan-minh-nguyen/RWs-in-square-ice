import SquareIce.Probability.RaySpinkaSimpleDiagonalGeometry

/-!
# Adaptive saturation of a revealed outermost essential shell

Ray--Spinka Section 4.1 (the supplied `3color_bernoulli.tex`, lines
556--565) explores outermost simple diagonal level loops with exact `±2`
increments. This file proves the deterministic observation operation behind
that exploration: if the outermost shell and its exact level have been
revealed, arbitrary resampling of its remaining interior leaves its domain
and level outermost.

A competing new simple diagonal circuit is rerouted by discarding its arcs in
the revealed interior and retaining the revealed circuit. Cardinal paths
cannot use the discarded arcs without crossing the retained circuit. The
rerouted circuit is therefore already eligible before resampling and the old
outermost property contains the competitor. Disjoint circuits use the proved
simple-diagonal nesting alternative.

No probability law, RSW estimate, or additional catalogue selector is
introduced. `SimpleDiagonalChildrenOnly` is the exact adapter from the
repository's broader certified-circuit type to the source's simple `×`-loops.
-/

open scoped BigOperators
namespace SquareIce.RaySpinka.AdaptiveShellSaturation

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.GenuineExplorationLawM2
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Exterior values and the exact old circuit level are fixed; every other
interior value may change. -/
def ShellResampling (δ : LoopGeometry v) (h h' : ℤ × ℤ → ℤ) : Prop :=
  (∀ z, z ∉ δ.enclosed → h' z = h z) ∧
    ∀ z ∈ δ.circuit, h' z = circuitHeight δ h

private lemma avoidingReach_symm {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) w z := by
  induction h with
  | refl => exact .refl
  | tail hzw hxy ih =>
      exact Relation.ReflTransGen.head
        ⟨coloringAdjacent_symm hxy.1, hxy.2.2, hxy.2.1⟩ ih

private lemma avoidingReach_mono {C D : List (ℤ × ℤ)}
    (hCD : ∀ z ∈ D, z ∈ C) {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep D) z w := by
  induction h with
  | refl => exact .refl
  | tail hab hbw ih =>
      exact ih.tail ⟨hbw.1, fun hz => hbw.2.1 (hCD _ hz),
        fun hz => hbw.2.2 (hCD _ hz)⟩

private lemma exterior_reach {h : ℤ × ℤ → ℤ} {q : ℤ}
    (γ : CertifiedLevelLoop h v q) {z : ℤ × ℤ} (hz : z ∉ γ.enclosed) :
    Relation.ReflTransGen (AvoidingColoringStep γ.circuit) z γ.exterior := by
  by_contra hn
  exact hz ((γ.separates z).mpr (Or.inr hn))

private lemma exterior_reach_of_mem_not_circuit {h : ℤ × ℤ → ℤ} {q : ℤ}
    (γ : CertifiedLevelLoop h v q) {z : ℤ × ℤ}
    (hz : z ∈ γ.enclosed) (hzc : z ∉ γ.circuit) :
    ¬ Relation.ReflTransGen (AvoidingColoringStep γ.circuit) z γ.exterior :=
  ((γ.separates z).mp hz).resolve_left hzc

private lemma parent_exterior_not_mem_child {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) :
    parent.certificate.exterior ∉ γ.enclosed := by
  intro hz
  exact parent.certificate.exterior_not_mem (hγ.1 hz)

private lemma mem_child_enclosed_iff_not_reach_parent {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) {z : ℤ × ℤ}
    (hzc : z ∉ γ.circuit) :
    z ∈ γ.enclosed ↔
      ¬ Relation.ReflTransGen (AvoidingColoringStep γ.circuit)
        z parent.certificate.exterior := by
  have hpe := parent_exterior_not_mem_child hγ
  constructor
  · intro hz hp
    have hn := exterior_reach_of_mem_not_circuit γ hz hzc
    exact hn (hp.trans (exterior_reach γ hpe))
  · intro hn
    by_contra hz
    exact hn ((exterior_reach γ hz).trans
      (avoidingReach_symm (exterior_reach γ hpe)))

private lemma outside_child_reach_parent {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) {z : ℤ × ℤ}
    (hz : z ∉ γ.enclosed) :
    Relation.ReflTransGen (AvoidingColoringStep γ.circuit)
      z parent.certificate.exterior :=
  (exterior_reach γ hz).trans
    (avoidingReach_symm (exterior_reach γ (parent_exterior_not_mem_child hγ)))

/-- Fill a prescribed list of circuit vertices inside the old parent. -/
private def shellFill {h : ℤ × ℤ → ℤ} (parent : EssentialLoopDatum h v)
    (C : List (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  parent.certificate.enclosed.filter fun z =>
    z ∈ C ∨ ¬ Relation.ReflTransGen (AvoidingColoringStep C)
      z parent.certificate.exterior

private lemma avoidingReach_outside_parent_mono {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {C : List (ℤ × ℤ)}
    (hC : ∀ z ∈ C, z ∈ parent.certificate.enclosed)
    {z w : ℤ × ℤ} (hz : z ∉ parent.certificate.enclosed)
    (p : Relation.ReflTransGen
      (AvoidingColoringStep parent.certificate.circuit) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) z w := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head x y hxy hyw ih =>
      have hy : y ∉ parent.certificate.enclosed := by
        intro hy
        have hmem := mem_circuit_of_adjacent_not_mem hy hz
          (coloringAdjacent_symm hxy.1)
        exact hxy.2.2 hmem
      apply Relation.ReflTransGen.head
        ⟨hxy.1, fun hxC => hz (hC x hxC), fun hyC => hy (hC y hyC)⟩
      exact ih hy

private lemma mem_shellFill_iff {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {C : List (ℤ × ℤ)}
    (hC : ∀ z ∈ C, z ∈ parent.certificate.enclosed) (z : ℤ × ℤ) :
    z ∈ shellFill parent C ↔
      z ∈ C ∨ ¬ Relation.ReflTransGen (AvoidingColoringStep C)
        z parent.certificate.exterior := by
  constructor
  · intro hz
    exact (Finset.mem_filter.mp hz).2
  · intro hz
    have hzP : z ∈ parent.certificate.enclosed := by
      rcases hz with hzC | hn
      · exact hC z hzC
      · by_contra hzP
        exact hn (avoidingReach_outside_parent_mono hC hzP
          (exterior_reach parent.certificate hzP))
    exact Finset.mem_filter.mpr ⟨hzP, hz⟩

private lemma shellFill_subset {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (C : List (ℤ × ℤ)) :
    shellFill parent C ⊆ parent.certificate.enclosed := by
  intro z hz
  exact (Finset.mem_filter.mp hz).1

private def shellFillGeometry {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (C : List (ℤ × ℤ))
    (hC : ∀ z ∈ C, z ∈ parent.certificate.enclosed)
    (hne : C ≠ [])
    (htarget : v ∈ C ∨ ¬ Relation.ReflTransGen (AvoidingColoringStep C)
      v parent.certificate.exterior) : LoopGeometry v where
  circuit := C
  enclosed := shellFill parent C
  exterior := parent.certificate.exterior
  target_mem := (mem_shellFill_iff hC v).mpr htarget
  circuit_subset := by
    intro z hz
    exact (mem_shellFill_iff hC z).mpr (Or.inl hz)
  exterior_not_mem := by
    intro hz
    exact parent.certificate.exterior_not_mem (shellFill_subset parent C hz)
  exterior_not_circuit := by
    intro hz
    exact parent.certificate.exterior_not_mem (hC _ hz)
  separates := fun z => mem_shellFill_iff hC z
  level := by intro z hz; simp
  circuit_ne := hne

private lemma mem_shellFill_of_mem_child {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) {C : List (ℤ × ℤ)}
    (hC : ∀ z ∈ C, z ∈ parent.certificate.enclosed)
    (hγC : ∀ z ∈ γ.circuit, z ∈ C)
    {z : ℤ × ℤ} (hz : z ∈ γ.enclosed) : z ∈ shellFill parent C := by
  apply (mem_shellFill_iff hC z).mpr
  by_cases hzc : z ∈ C
  · exact Or.inl hzc
  · right
    intro hp
    have hzγ : z ∉ γ.circuit := fun hzγ => hzc (hγC z hzγ)
    have hmono := avoidingReach_mono hγC hp
    exact ((mem_child_enclosed_iff_not_reach_parent hγ hzγ).mp hz) hmono

/-- Keep the whole revealed circuit and only the competitor's exterior arcs. -/
private def rerouteCircuit (δ η : LoopGeometry v) : List (ℤ × ℤ) :=
  δ.circuit ++ η.circuit.filter (fun z => z ∉ δ.enclosed)

private lemma mem_rerouteCircuit_left {δ η : LoopGeometry v}
    {z : ℤ × ℤ} (hz : z ∈ δ.circuit) : z ∈ rerouteCircuit δ η :=
  List.mem_append_left _ hz

private lemma mem_rerouteCircuit_right {δ η : LoopGeometry v}
    {z : ℤ × ℤ} (hz : z ∈ η.circuit) (hzδ : z ∉ δ.enclosed) :
    z ∈ rerouteCircuit δ η := by
  apply List.mem_append_right
  simp [hz, hzδ]

/-- Starting outside the revealed domain, every cardinal path avoiding the
rerouted list also avoids the whole competitor. It cannot enter the revealed
interior without meeting the retained revealed circuit. -/
private lemma reach_avoiding_competitor_of_reroute {δ η : LoopGeometry v}
    {z e : ℤ × ℤ} (hzδ : z ∉ δ.enclosed)
    (p : Relation.ReflTransGen (AvoidingColoringStep (rerouteCircuit δ η)) z e) :
    Relation.ReflTransGen (AvoidingColoringStep η.circuit) z e := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head x y hxy hye ih =>
      have hyδ : y ∉ δ.enclosed := by
        intro hy
        have hyc : y ∈ δ.circuit :=
          mem_circuit_of_adjacent_not_mem hy hzδ (coloringAdjacent_symm hxy.1)
        exact hxy.2.2 (mem_rerouteCircuit_left hyc)
      have hxη : x ∉ η.circuit := by
        intro hx
        exact hxy.2.1 (mem_rerouteCircuit_right hx hzδ)
      have hyη : y ∉ η.circuit := by
        intro hy
        exact hxy.2.2 (mem_rerouteCircuit_right hy hyδ)
      exact Relation.ReflTransGen.head ⟨hxy.1, hxη, hyη⟩ (ih hyδ)

private lemma mem_shellFill_reroute {h h' : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    {δ η : LoopGeometry v}
    (hδ : EssentialChildGeometry δ parent)
    (hη : EssentialChildGeometry η parent')
    (hexterior : parent'.certificate.exterior = parent.certificate.exterior)
    (hC : ∀ z ∈ rerouteCircuit δ η, z ∈ parent.certificate.enclosed)
    {z : ℤ × ℤ} (hz : z ∈ η.enclosed) : z ∈ shellFill parent (rerouteCircuit δ η) := by
  by_cases hzδ : z ∈ δ.enclosed
  · exact mem_shellFill_of_mem_child hδ hC
      (fun w hw => mem_rerouteCircuit_left hw) hzδ
  · apply (mem_shellFill_iff hC z).mpr
    by_cases hzC : z ∈ rerouteCircuit δ η
    · exact Or.inl hzC
    · right
      intro hp
      have hzη : z ∉ η.circuit := by
        intro hzη
        exact hzC (mem_rerouteCircuit_right hzη hzδ)
      have hn := (mem_child_enclosed_iff_not_reach_parent hη hzη).mp hz
      apply hn
      rw [hexterior]
      exact reach_avoiding_competitor_of_reroute hzδ hp

/-- Same-level competitors have an old eligible envelope containing both
domains. Its circuit uses no resampled value. -/
private lemma exists_old_rerouted_envelope {h h' : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    {δ η : LoopGeometry v}
    (hδ : EssentialChildGeometry δ parent)
    (hη : EssentialChildGeometry η parent')
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hexterior : parent'.certificate.exterior = parent.certificate.exterior)
    (hR : ShellResampling δ h h')
    (hlevel : circuitHeight η h' = circuitHeight δ h) :
    ∃ ε : LoopGeometry v, EssentialChildGeometry ε parent ∧
      δ.enclosed ∪ η.enclosed ⊆ ε.enclosed := by
  let C := rerouteCircuit δ η
  have hC : ∀ z ∈ C, z ∈ parent.certificate.enclosed := by
    intro z hz
    change z ∈ rerouteCircuit δ η at hz
    rcases List.mem_append.mp hz with hzδ | hzη
    · exact hδ.1 (δ.circuit_subset z hzδ)
    · have hzη' := (List.mem_filter.mp hzη).1
      rw [← hdomains]
      exact hη.1 (η.circuit_subset z hzη')
  have hCne : C ≠ [] := by
    simp [C, rerouteCircuit, δ.circuit_ne]
  have hδC : ∀ z ∈ δ.circuit, z ∈ C := by
    intro z hz
    exact mem_rerouteCircuit_left hz
  have htarget : v ∈ C ∨ ¬ Relation.ReflTransGen (AvoidingColoringStep C)
      v parent.certificate.exterior := by
    have hv : v ∈ shellFill parent C :=
      mem_shellFill_of_mem_child hδ hC hδC δ.target_mem
    exact (mem_shellFill_iff hC v).mp hv
  let ε : LoopGeometry v := shellFillGeometry parent C hC hCne htarget
  have hεhead : circuitHeight ε h = circuitHeight δ h := by
    simp [ε, shellFillGeometry, circuitHeight, C, rerouteCircuit, δ.circuit_ne]
  have hε : EssentialChildGeometry ε parent := by
    refine ⟨shellFill_subset parent C, ?_, ?_⟩
    · rw [hεhead]
      exact hδ.2.1
    · intro z hz
      change z ∈ rerouteCircuit δ η at hz
      rw [hεhead]
      rcases List.mem_append.mp hz with hzδ | hzη
      · exact hδ.2.2 z hzδ
      · have hzη' := (List.mem_filter.mp hzη).1
        have hzδ' : z ∉ δ.enclosed := by
          simpa using (List.mem_filter.mp hzη).2
        calc
          h z = h' z := (hR.1 z hzδ').symm
          _ = circuitHeight η h' := hη.2.2 z hzη'
          _ = circuitHeight δ h := hlevel
  refine ⟨ε, hε, ?_⟩
  intro z hz
  rcases Finset.mem_union.mp hz with hzδ | hzη
  · exact mem_shellFill_of_mem_child hδ hC hδC hzδ
  · exact mem_shellFill_reroute hδ hη hexterior hC hzη

private lemma circuitHeight_eq_of_shellResampling {δ : LoopGeometry v}
    {h h' : ℤ × ℤ → ℤ} (hR : ShellResampling δ h h') :
    circuitHeight δ h' = circuitHeight δ h := by
  exact hR.2 _ (List.head_mem δ.circuit_ne)

/-- The revealed circuit remains an exact `±2` eligible child after any
interior resampling. -/
theorem essentialChildGeometry_shellResampling {h h' : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    {δ : LoopGeometry v} (hδ : EssentialChildGeometry δ parent)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = parent.height)
    (hR : ShellResampling δ h h') : EssentialChildGeometry δ parent' := by
  have hc := circuitHeight_eq_of_shellResampling hR
  refine ⟨?_, ?_, ?_⟩
  · rw [hdomains]
    exact hδ.1
  · rw [hc, hheight]
    exact hδ.2.1
  · intro z hz
    rw [hR.2 z hz, hc]

/-- Ray--Spinka's exact-level reflection inside a revealed shell. -/
def shellReflection (δ : LoopGeometry v) (h : ℤ × ℤ → ℤ) : ℤ × ℤ → ℤ :=
  reflectHeightWithin δ.enclosed (circuitHeight δ h) h

@[simp] theorem shellReflection_of_not_mem (δ : LoopGeometry v)
    (h : ℤ × ℤ → ℤ) {z : ℤ × ℤ} (hz : z ∉ δ.enclosed) :
    shellReflection δ h z = h z := by
  simp [shellReflection, reflectHeightWithin_of_not_mem hz]

@[simp] theorem shellReflection_of_mem (δ : LoopGeometry v)
    (h : ℤ × ℤ → ℤ) {z : ℤ × ℤ} (hz : z ∈ δ.enclosed) :
    shellReflection δ h z = 2 * circuitHeight δ h - h z := by
  simp [shellReflection, reflectHeightWithin_of_mem hz]

/-- The literal reflection is an admissible shell-resampling transformation;
no extra conditioning event is involved. -/
theorem shellResampling_shellReflection (δ : LoopGeometry v)
    (h : ℤ × ℤ → ℤ)
    (hlevel : ∀ z ∈ δ.circuit, h z = circuitHeight δ h) :
    ShellResampling δ h (shellReflection δ h) := by
  constructor
  · intro z hz
    exact shellReflection_of_not_mem δ h hz
  · intro z hz
    rw [shellReflection_of_mem δ h (δ.circuit_subset z hz), hlevel z hz]
    ring

private lemma diagonalAdjacent_symm {z w : ℤ × ℤ}
    (h : DiagonalAdjacent z w) : DiagonalAdjacent w z := by
  rcases h with h | h | h | h
  · right; left; rw [h]; abel
  · left; rw [h]; abel
  · right; right; right; rw [h]; abel
  · right; right; left; rw [h]; abel

private lemma not_even_add_one_zero {z : ℤ × ℤ} (hz : EvenVertex z) :
    ¬ EvenVertex (z + (1, 0)) := by
  rw [EvenVertex, Int.even_iff] at hz ⊢
  simp only [Prod.fst_add, Prod.snd_add]
  omega

private lemma not_even_sub_one_zero {z : ℤ × ℤ} (hz : EvenVertex z) :
    ¬ EvenVertex (z - (1, 0)) := by
  rw [EvenVertex, Int.even_iff] at hz ⊢
  simp only [Prod.fst_sub, Prod.snd_sub]
  omega

/-- Subdivide a diagonal edge through an odd cardinal neighbour. -/
private lemma diagonalStep_avoiding {D : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (hzw : DiagonalAdjacent z w) (hz : EvenVertex z)
    (hD : D.Forall EvenVertex) (hzD : z ∉ D) (hwD : w ∉ D) :
    Relation.ReflTransGen (AvoidingColoringStep D) z w := by
  have hEvenD : ∀ d ∈ D, EvenVertex d := List.forall_iff_forall_mem.mp hD
  rcases hzw with h | h | h | h
  · subst w
    let m := z + (1, 0)
    have hm : ¬ EvenVertex m := not_even_add_one_zero hz
    have hmD : m ∉ D := fun hmD => hm (hEvenD m hmD)
    exact Relation.ReflTransGen.head
      ⟨Or.inl (by apply Prod.ext <;> simp [east, m]), hzD, hmD⟩
      (Relation.ReflTransGen.single
        ⟨Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [north, m]))),
          hmD, hwD⟩)
  · subst w
    let m := z - (1, 0)
    have hm : ¬ EvenVertex m := not_even_sub_one_zero hz
    have hmD : m ∉ D := fun hmD => hm (hEvenD m hmD)
    exact Relation.ReflTransGen.head
      ⟨Or.inr (Or.inl (by apply Prod.ext <;> simp [east, m])), hzD, hmD⟩
      (Relation.ReflTransGen.single
        ⟨Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [north, m]))),
          hmD, hwD⟩)
  · subst w
    let m := z + (1, 0)
    have hm : ¬ EvenVertex m := not_even_add_one_zero hz
    have hmD : m ∉ D := fun hmD => hm (hEvenD m hmD)
    exact Relation.ReflTransGen.head
      ⟨Or.inl (by apply Prod.ext <;> simp [east, m]), hzD, hmD⟩
      (Relation.ReflTransGen.single
        ⟨Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [north, m]))),
          hmD, hwD⟩)
  · subst w
    let m := z - (1, 0)
    have hm : ¬ EvenVertex m := not_even_sub_one_zero hz
    have hmD : m ∉ D := fun hmD => hm (hEvenD m hmD)
    exact Relation.ReflTransGen.head
      ⟨Or.inr (Or.inl (by apply Prod.ext <;> simp [east, m])), hzD, hmD⟩
      (Relation.ReflTransGen.single
        ⟨Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [north, m]))),
          hmD, hwD⟩)

private lemma head_chainReach_avoiding {L D : List (ℤ × ℤ)} (hne : L ≠ [])
    (hchain : L.IsChain DiagonalAdjacent) (hEven : L.Forall EvenVertex)
    (hD : D.Forall EvenVertex) (hdis : L.Disjoint D)
    {u : ℤ × ℤ} (hu : u ∈ L) :
    Relation.ReflTransGen (AvoidingColoringStep D) (L.head hne) u := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons a t =>
      induction t generalizing a with
      | nil =>
          simp only [List.mem_singleton] at hu
          subst u
          exact .refl
      | cons b t ih =>
          rw [List.isChain_cons_cons] at hchain
          have hEvenA : EvenVertex a :=
            List.forall_iff_forall_mem.mp hEven a (by simp)
          have haD : a ∉ D := List.disjoint_left.mp hdis (by simp)
          have hbD : b ∉ D := List.disjoint_left.mp hdis (by simp)
          have hstep := diagonalStep_avoiding hchain.1 hEvenA hD haD hbD
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hu
          · exact .refl
          · apply hstep.trans
            have hEvenTail : (b :: t).Forall EvenVertex :=
              List.forall_iff_forall_mem.mpr (fun x hx =>
                List.forall_iff_forall_mem.mp hEven x (by simp [hx]))
            have hdisTail : (b :: t).Disjoint D :=
              List.disjoint_left.mpr (fun x hx =>
                List.disjoint_left.mp hdis (by simp [hx]))
            exact ih b (by simp) hchain.2 hEvenTail hdisTail (by simpa using hu)

private lemma simpleLoop_reach_avoiding {γ : LoopGeometry v}
    (hγ : SimpleDiagonalLoop γ) {D : List (ℤ × ℤ)}
    (hD : D.Forall EvenVertex) (hdis : γ.circuit.Disjoint D)
    {z w : ℤ × ℤ} (hz : z ∈ γ.circuit) (hw : w ∈ γ.circuit) :
    Relation.ReflTransGen (AvoidingColoringStep D) z w := by
  have hzw := head_chainReach_avoiding γ.circuit_ne hγ.chain hγ.even hD hdis hw
  have hzz := head_chainReach_avoiding γ.circuit_ne hγ.chain hγ.even hD hdis hz
  exact (avoidingReach_symm hzz).trans hzw

private lemma exists_circuit_suffix {C D : List (ℤ × ℤ)} {z e : ℤ × ℤ}
    (hnC : ¬ Relation.ReflTransGen (AvoidingColoringStep C) z e)
    (p : Relation.ReflTransGen (AvoidingColoringStep D) z e) :
    ∃ c ∈ C, Relation.ReflTransGen (AvoidingColoringStep D) c e := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl =>
      by_cases hz : e ∈ C
      · exact ⟨e, hz, .refl⟩
      · exact (hnC .refl).elim
  | @head x y hxy hye ih =>
      by_cases hx : x ∈ C
      · exact ⟨x, hx, .head hxy hye⟩
      · by_cases hy : y ∈ C
        · exact ⟨y, hy, hye⟩
        · apply ih
          intro hne
          apply hnC
          exact .head ⟨hxy.1, hx, hy⟩ hne

private lemma enclosed_subset_of_circuit_inside {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ δ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent)
    (hδ : EssentialChildGeometry δ parent)
    (hdis : γ.circuit.Disjoint δ.circuit)
    (hin : ∀ z ∈ γ.circuit, z ∈ δ.enclosed) : γ.enclosed ⊆ δ.enclosed := by
  intro z hz
  by_contra hze
  by_cases hzc : z ∈ γ.circuit
  · exact hze (hin z hzc)
  · have hnC := (mem_child_enclosed_iff_not_reach_parent hγ hzc).mp hz
    have hp := outside_child_reach_parent hδ hze
    obtain ⟨c, hc, hcp⟩ := exists_circuit_suffix hnC hp
    have hcD : c ∉ δ.circuit := List.disjoint_left.mp hdis hc
    have hnD := (mem_child_enclosed_iff_not_reach_parent hδ hcD).mp (hin c hc)
    exact hnD hcp

private lemma circuit_outside_of_not_inside {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ δ : LoopGeometry v}
    (_hγ : EssentialChildGeometry γ parent)
    (hδ : EssentialChildGeometry δ parent)
    (hγs : SimpleDiagonalLoop γ) (hδeven : δ.circuit.Forall EvenVertex)
    (hdis : γ.circuit.Disjoint δ.circuit)
    (hnot : ¬ ∀ z ∈ γ.circuit, z ∈ δ.enclosed) :
    ∀ z ∈ γ.circuit, z ∉ δ.enclosed := by
  intro z hz hze
  apply hnot
  intro w hw
  by_contra hwe
  have hwD : w ∉ δ.circuit := List.disjoint_left.mp hdis hw
  have hzD : z ∉ δ.circuit := List.disjoint_left.mp hdis hz
  have hnr := (mem_child_enclosed_iff_not_reach_parent hδ hzD).mp hze
  have hp := (simpleLoop_reach_avoiding hγs hδeven hdis hz hw).trans
    (outside_child_reach_parent hδ hwe)
  exact hnr hp

/-- Every simple-diagonal eligible competitor after resampling is contained
in the domain that was outermost before resampling. Only the new competitor
needs the full closed-list structure; evenness of the revealed circuit is
sufficient in the disjoint case. -/
theorem enclosed_subset_revealed_of_shellResampling_simple {h h' : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    {δ η : LoopGeometry v}
    (henv : EssentialChildEnvelope parent)
    (hselect : genuineOutermostEssentialGeometry? parent = some δ)
    (hη : EssentialChildGeometry η parent')
    (hδeven : δ.circuit.Forall EvenVertex)
    (hηs : SimpleDiagonalLoop η)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hexterior : parent'.certificate.exterior = parent.certificate.exterior)
    (hheight : parent'.height = parent.height)
    (hR : ShellResampling δ h h') : η.enclosed ⊆ δ.enclosed := by
  have hδ := genuineOutermostEssentialGeometry?_eligible hselect
  have hδ' := essentialChildGeometry_shellResampling hδ hdomains hheight hR
  by_cases hdis : δ.circuit.Disjoint η.circuit
  · by_cases hin : ∀ z ∈ η.circuit, z ∈ δ.enclosed
    · exact enclosed_subset_of_circuit_inside hη hδ' hdis.symm hin
    · have hout := circuit_outside_of_not_inside hη hδ'
        hηs hδeven hdis.symm hin
      have hc : circuitHeight η h = circuitHeight η h' := by
        exact (hR.1 _ (hout _ (List.head_mem η.circuit_ne))).symm
      have hηold : EssentialChildGeometry η parent := by
        refine ⟨?_, ?_, ?_⟩
        · rw [← hdomains]
          exact hη.1
        · rw [hc, ← hheight]
          exact hη.2.1
        · intro z hz
          rw [hc, ← hR.1 z (hout z hz), hη.2.2 z hz]
      exact genuineOutermostEssentialGeometry?_subset_of_envelopes
        henv hselect hηold
  · rw [List.disjoint_left] at hdis
    push Not at hdis
    obtain ⟨z, hzδ, hzη⟩ := hdis
    have hcδ := circuitHeight_eq_of_shellResampling hR
    have hlevel : circuitHeight η h' = circuitHeight δ h := by
      calc
        circuitHeight η h' = h' z := (hη.2.2 z hzη).symm
        _ = circuitHeight δ h' := hδ'.2.2 z hzδ
        _ = circuitHeight δ h := hcδ
    obtain ⟨ε, hε, hcontain⟩ := exists_old_rerouted_envelope
      hδ hη hdomains hexterior hR hlevel
    have hsub := genuineOutermostEssentialGeometry?_subset_of_envelopes
      henv hselect hε
    intro w hw
    exact hsub (hcontain (Finset.mem_union_right _ hw))

/-- Catalogue-wide source form of competitor containment. -/
theorem enclosed_subset_revealed_of_shellResampling {h h' : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    {δ η : LoopGeometry v}
    (hS : SimpleDiagonalChildrenOnly parent)
    (hS' : SimpleDiagonalChildrenOnly parent')
    (hselect : genuineOutermostEssentialGeometry? parent = some δ)
    (hη : EssentialChildGeometry η parent')
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hexterior : parent'.certificate.exterior = parent.certificate.exterior)
    (hheight : parent'.height = parent.height)
    (hR : ShellResampling δ h h') : η.enclosed ⊆ δ.enclosed := by
  have hδ := genuineOutermostEssentialGeometry?_eligible hselect
  exact enclosed_subset_revealed_of_shellResampling_simple
    (essentialChildEnvelope_of_simpleDiagonalChildrenOnly hS) hselect hη
    (hS δ hδ).even (hS' η hη) hdomains hexterior hheight hR

/-- Outermost selection itself is saturated: after every interior resampling
some selected representative has exactly the old domain and exact level. -/
theorem exists_genuineOutermost_shellResampling {h h' : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    {δ : LoopGeometry v}
    (hS : SimpleDiagonalChildrenOnly parent)
    (hS' : SimpleDiagonalChildrenOnly parent')
    (hselect : genuineOutermostEssentialGeometry? parent = some δ)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hexterior : parent'.certificate.exterior = parent.certificate.exterior)
    (hheight : parent'.height = parent.height)
    (hR : ShellResampling δ h h') :
    ∃ ε : LoopGeometry v, genuineOutermostEssentialGeometry? parent' = some ε ∧
      ε.enclosed = δ.enclosed ∧ circuitHeight ε h' = circuitHeight δ h := by
  have hδ := genuineOutermostEssentialGeometry?_eligible hselect
  have hδ' := essentialChildGeometry_shellResampling hδ hdomains hheight hR
  cases hnext : genuineOutermostEssentialGeometry? parent' with
  | none =>
      have hnone := (genuineOutermostEssentialGeometry?_none_iff
        (parent := parent')).mp hnext δ hδ'
      exact hnone.elim
  | some ε =>
      have hε := genuineOutermostEssentialGeometry?_eligible hnext
      have hεδ := enclosed_subset_revealed_of_shellResampling
        hS hS' hselect hε hdomains hexterior hheight hR
      have hδε := genuineOutermostEssentialGeometry?_subset_of_envelopes
        (essentialChildEnvelope_of_simpleDiagonalChildrenOnly hS') hnext hδ'
      have hdom : ε.enclosed = δ.enclosed := Finset.Subset.antisymm hεδ hδε
      have hlevel : circuitHeight ε h' = circuitHeight δ h := by
        rw [essentialChildHeightUnique_of_simpleDiagonalChildrenOnly hS'
          ε δ hε hδ' hdom, circuitHeight_eq_of_shellResampling hR]
      exact ⟨ε, by rfl, hdom, hlevel⟩

/-- Exact one-step covariance of the genuine source trace on the revealed
shell fibre. The integer level is preserved, not reflected. -/
theorem genuineEssentialTrace_one_shellResampling {h h' : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    {δ : LoopGeometry v}
    (hS : SimpleDiagonalChildrenOnly parent)
    (hS' : SimpleDiagonalChildrenOnly parent')
    (hselect : genuineOutermostEssentialGeometry? parent = some δ)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hexterior : parent'.certificate.exterior = parent.certificate.exterior)
    (hheight : parent'.height = parent.height)
    (hR : ShellResampling δ h h') :
    (genuineEssentialTrace 1 parent').map
        (fun ζ => (ζ.certificate.enclosed, ζ.height)) =
      (genuineEssentialTrace 1 parent).map
        (fun ζ => (ζ.certificate.enclosed, ζ.height)) := by
  obtain ⟨ε, hnext, hdom, hlevel⟩ := exists_genuineOutermost_shellResampling
    hS hS' hselect hdomains hexterior hheight hR
  rw [genuineEssentialTrace_eq_cons (fuel := 0) hselect,
    genuineEssentialTrace_eq_cons (fuel := 0) hnext]
  simp only [genuineEssentialTrace_zero, List.map_cons, List.map_nil,
    List.cons.injEq]
  exact ⟨Prod.ext hdom hlevel, trivial⟩

/-- The integrated fixed-child `ShellFiber` is literally a shell-resampling
fibre of actual initial-domain extensions. -/
theorem shellResampling_of_shellFiber {γ δ : LoopGeometry v}
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (h₀ : InteriorExtension γ a H)
    (hδ : EssentialChildGeometry δ (interiorRoot γ a H hH h₀))
    (h : ShellFiber γ δ a H hH h₀ hδ) :
    ShellResampling δ (extendedHeight γ h₀) (extendedHeight γ h.1) := by
  constructor
  · intro z hz
    by_cases hzγ : z ∈ γ.enclosed
    · let zz : (γ.enclosed : Set (ℤ × ℤ)) := ⟨z, hzγ⟩
      have heq := h.2.1 zz hz
      simpa [zz, extendedHeight, extendInterior, hzγ] using heq
    · simp [extendedHeight, extendInterior, hzγ]
  · intro z hz
    have hzγ : z ∈ γ.enclosed := hδ.1 (δ.circuit_subset z hz)
    let zz : (γ.enclosed : Set (ℤ × ℤ)) := ⟨z, hzγ⟩
    have heq := h.2.2 zz hz
    simpa [zz, extendedHeight, extendInterior, hzγ, childLevel] using heq

/-- Conditional raw-fibre identity.  The supplied `hδ` contradicts `hS h₀` by
`SourceLoopCatalogueObstruction.not_simpleDiagonalChildrenOnly_of_eligible`.
This is retained as an algebraic raw-list interface, not as a source-faithful
nonterminal saturation theorem. -/
theorem genuineEssentialTrace_one_shellFiber {γ δ : LoopGeometry v}
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (h₀ : InteriorExtension γ a H)
    (hδ : EssentialChildGeometry δ (interiorRoot γ a H hH h₀))
    (hselect : genuineOutermostEssentialGeometry?
      (interiorRoot γ a H hH h₀) = some δ)
    (hS : ∀ h : InteriorExtension γ a H,
      SimpleDiagonalChildrenOnly (interiorRoot γ a H hH h))
    (h : ShellFiber γ δ a H hH h₀ hδ) :
    (genuineEssentialTrace 1 (interiorRoot γ a H hH h.1)).map
        (fun ζ => (ζ.certificate.enclosed, ζ.height)) =
      (genuineEssentialTrace 1 (interiorRoot γ a H hH h₀)).map
        (fun ζ => (ζ.certificate.enclosed, ζ.height)) := by
  exact genuineEssentialTrace_one_shellResampling (hS h₀) (hS h.1)
    hselect rfl rfl rfl (shellResampling_of_shellFiber a H hH h₀ hδ h)

end
end SquareIce.RaySpinka.AdaptiveShellSaturation
