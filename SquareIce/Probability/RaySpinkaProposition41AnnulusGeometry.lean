import SquareIce.Probability.RaySpinkaProposition41StoppedApplicability
import SquareIce.Probability.RaySpinkaMultiscaleConeTrace
import SquareIce.Probability.RaySpinkaInitialLoopPosteriorClient

set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# Planar annulus geometry for Ray--Spinka Proposition 4.1

The unrestricted all-scale comparison is false, even for a genuine selected
multiscale-cone trace. The valid comparison at one scale uses precisely the
Corollary-4.3 non-enclosure hypothesis. We retain finite simple connectivity
of the actual traced enclosed domains and prove the square-annulus path
geometry here rather than citing Corollary 4.3.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Proposition41AnnulusGeometry

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open SquareIce.RaySpinka.Cor43SourceGeometry
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.InitialLoopPosterior.Client
open LoopGeometry

noncomputable section

local instance proposition41AnnulusPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Boolean counting under an implication which may use list membership. -/
theorem countP_le_countP_of_mem_imp {X : Type*} (p q : X → Prop) :
    ∀ (L : List X), (∀ x ∈ L, p x → q x) →
      L.countP (fun x => decide (p x)) ≤ L.countP (fun x => decide (q x))
  | [], _ => by simp
  | x :: L, hpq => by
      have hi := countP_le_countP_of_mem_imp p q L
        (fun y hy => hpq y (List.mem_cons_of_mem x hy))
      by_cases hp : p x
      · have hq : q x := hpq x List.mem_cons_self hp
        simp [hp, hq, Nat.add_le_add_right hi]
      · by_cases hq : q x <;> simp [hp, hq] <;> omega

/-- One located `q`-witness which is not a `p`-witness makes Boolean counting
strict when `p` implies `q`. -/
theorem countP_lt_countP_of_imp_of_mem {X : Type*} (p q : X → Prop)
    (hpq : ∀ x, p x → q x) : ∀ (L : List X) {x : X},
      x ∈ L → q x → ¬p x →
        L.countP (fun y => decide (p y)) < L.countP (fun y => decide (q y))
  | [], x, hx, _, _ => by simp at hx
  | a :: L, x, hx, hqx, hnpx => by
      by_cases hpa : p a
      · have hqa : q a := hpq a hpa
        have hxa : x ≠ a := by
          intro heq
          subst a
          exact hnpx hpa
        have hxL : x ∈ L := by simpa [hxa] using hx
        have hi := countP_lt_countP_of_imp_of_mem p q hpq L hxL hqx hnpx
        simp [hpa, hqa]
        omega
      · by_cases hqa : q a
        · have hi := countP_le_countP_of_imp p q hpq L
          simp [hpa, hqa]
          omega
        · have hxa : x ≠ a := by
            intro heq
            subst a
            exact hqa hqx
          have hxL : x ∈ L := by simpa [hxa] using hx
          have hi := countP_lt_countP_of_imp_of_mem p q hpq L hxL hqx hnpx
          simp [hpa, hqa]
          omega

/-- Boolean counting under an implication on members, without manufacturing
any new `Decidable` instance. -/
theorem bool_countP_le_countP_of_mem_imp {X : Type*} (p q : X → Bool) :
    ∀ (L : List X), (∀ x ∈ L, p x = true → q x = true) →
      L.countP p ≤ L.countP q
  | [], _ => by simp
  | x :: L, hpq => by
      have hi := bool_countP_le_countP_of_mem_imp p q L
        (fun y hy => hpq y (List.mem_cons_of_mem x hy))
      by_cases hp : p x = true
      · have hq : q x = true := hpq x List.mem_cons_self hp
        simp [hp, hq]
        omega
      · by_cases hq : q x = true <;> simp [hp, hq] <;> omega

/-- A member where `q` holds strictly before `p` increases the Boolean count. -/
theorem bool_countP_lt_countP_of_imp_of_mem {X : Type*} (p q : X → Bool)
    (hpq : ∀ x, p x = true → q x = true) : ∀ (L : List X) {x : X},
      x ∈ L → q x = true → p x ≠ true →
        L.countP p < L.countP q
  | [], x, hx, _, _ => by simp at hx
  | a :: L, x, hx, hqx, hnpx => by
      by_cases hpa : p a = true
      · have hqa : q a = true := hpq a hpa
        have hxa : x ≠ a := by
          intro heq
          subst a
          exact hnpx hpa
        have hxL : x ∈ L := by simpa [hxa] using hx
        have hi := bool_countP_lt_countP_of_imp_of_mem p q hpq L hxL hqx hnpx
        simp [hpa, hqa]
        omega
      · by_cases hqa : q a = true
        · have hi := bool_countP_le_countP_of_mem_imp p q L
            (fun y _ hy => hpq y hy)
          simp [hpa, hqa]
          omega
        · have hxa : x ≠ a := by
            intro heq
            subst a
            exact hqa hqx
          have hxL : x ∈ L := by simpa [hxa] using hx
          have hi := bool_countP_lt_countP_of_imp_of_mem p q hpq L hxL hqx hnpx
          simp [hpa, hqa]
          omega

/-- The outside label on essential loops, as a Boolean count on the original
list rather than on its mapped domain list. -/
theorem outsideCount_essentialDomains {h : ℤ × ℤ → ℤ}
    (B : Finset (ℤ × ℤ)) (L : List (EssentialLoopDatum h v)) :
    outsideCount B (essentialDomains L) =
      L.countP (fun γ => decide ¬γ.certificate.enclosed ⊆ B) := by
  rw [outsideCount_eq_rawOutsideCount]
  simp only [rawOutsideCount, essentialDomains, insideTest, List.countP_map]
  apply List.countP_congr
  intro γ _hγ
  by_cases hγ : γ.certificate.enclosed ⊆ B <;> simp [hγ]

/-- Annulus-intersecting loops are outside loops, since their circuits lie in
their enclosed domains. -/
theorem loopIntersectsAnnulus_not_subset {h : ℤ × ℤ → ℤ}
    {inner outer : Finset (ℤ × ℤ)} {γ : EssentialLoopDatum h v}
    (hγ : LoopIntersectsAnnulus inner outer γ) :
    ¬γ.certificate.enclosed ⊆ inner := by
  obtain ⟨z, hz, _hzo, hzi⟩ := hγ
  intro hsub
  exact hzi (hsub (γ.certificate.circuit_subset z hz))

/-- Counting annulus-intersecting loops gives a native lower bound. -/
theorem annulusIntersectionCount_le_outsideCount {h : ℤ × ℤ → ℤ}
    (inner outer : Finset (ℤ × ℤ)) (L : List (EssentialLoopDatum h v)) :
    annulusIntersectionCount inner outer L ≤ outsideCount inner (essentialDomains L) := by
  rw [outsideCount_essentialDomains]
  unfold annulusIntersectionCount
  apply bool_countP_le_countP_of_mem_imp
  intro γ _hγ hγ
  exact decide_eq_true
    (loopIntersectsAnnulus_not_subset (of_decide_eq_true hγ))

/-- A strict count obstruction: one outside loop with no annulus circuit point
makes the requested comparison false. -/
theorem not_outsideCount_le_annulusIntersectionCount_of_mem {h : ℤ × ℤ → ℤ}
    {inner outer : Finset (ℤ × ℤ)} {L : List (EssentialLoopDatum h v)}
    {γ : EssentialLoopDatum h v} (hγ : γ ∈ L)
    (hout : ¬γ.certificate.enclosed ⊆ inner)
    (hnointer : ¬LoopIntersectsAnnulus inner outer γ) :
    ¬outsideCount inner (essentialDomains L) ≤ annulusIntersectionCount inner outer L := by
  rw [outsideCount_essentialDomains]
  unfold annulusIntersectionCount
  apply Nat.not_le.mpr
  apply bool_countP_lt_countP_of_imp_of_mem _ _
    (fun δ hδ => decide_eq_true
      (loopIntersectsAnnulus_not_subset (of_decide_eq_true hδ))) L hγ
  · exact decide_eq_true hout
  · exact fun hδ => hnointer (of_decide_eq_true hδ)

/-- Positive one-scale comparison from a loopwise crossing theorem. -/
theorem outsideCount_le_annulusIntersectionCount_of_loopwise {h : ℤ × ℤ → ℤ}
    (inner outer : Finset (ℤ × ℤ)) (L : List (EssentialLoopDatum h v))
    (hcross : ∀ γ ∈ L, ¬γ.certificate.enclosed ⊆ inner →
      LoopIntersectsAnnulus inner outer γ) :
    outsideCount inner (essentialDomains L) ≤ annulusIntersectionCount inner outer L := by
  rw [outsideCount_essentialDomains]
  unfold annulusIntersectionCount
  apply bool_countP_le_countP_of_mem_imp
  intro γ hγ hout
  exact decide_eq_true (hcross γ hγ (of_decide_eq_true hout))

/-- A nearest-neighbour-or-`r` path whose every used edge stays in `S`.
Endpoints are supplied separately at reflexive paths when needed. -/
def PathWithin (r : (ℤ × ℤ) → (ℤ × ℤ) → Prop)
    (S : Set (ℤ × ℤ)) (z w : ℤ × ℤ) : Prop :=
  Relation.ReflTransGen (fun a b => r a b ∧ a ∈ S ∧ b ∈ S) z w

/-- The cardinal-path specialization used by `CertifiedLevelLoop.separates`. -/
abbrev CardinalPathWithin (S : Set (ℤ × ℤ)) : (ℤ × ℤ) → (ℤ × ℤ) → Prop :=
  PathWithin ColoringAdjacent S

/-- Reverse a constrained path under an explicit symmetry rule. -/
theorem pathWithin_symm {step : (ℤ × ℤ) → (ℤ × ℤ) → Prop}
    {S : Set (ℤ × ℤ)} {a b : ℤ × ℤ}
    (hsymm : ∀ x y, step x y → step y x) (p : PathWithin step S a b) :
    PathWithin step S b a := by
  induction p with
  | refl => exact .refl
  | tail p step ih =>
      exact Relation.ReflTransGen.head
        ⟨hsymm _ _ step.1, step.2.2, step.2.1⟩ ih

/-- A nonempty symmetric circuit chain is connected in the precise sense
required by the annulus geometry. Both membership constraints are retained. -/
theorem pathWithin_of_mem_of_isChain
    {step : (ℤ × ℤ) → (ℤ × ℤ) → Prop} {C : List (ℤ × ℤ)}
    (hne : C ≠ []) (hchain : C.IsChain step)
    (hsymm : ∀ x y, step x y → step y x)
    {a b : ℤ × ℤ} (ha : a ∈ C) (hb : b ∈ C) :
    PathWithin step {z | z ∈ C} a b := by
  let r : (ℤ × ℤ) → (ℤ × ℤ) → Prop :=
    fun x y => step x y ∧ x ∈ C ∧ y ∈ C
  have hchain' : C.IsChain r := hchain.imp_of_mem_imp (by
    intro x y hx hy hxy
    exact ⟨hxy, hx, hy⟩)
  have hhead : ∀ z ∈ C, PathWithin step {w | w ∈ C} (C.head hne) z := by
    exact hchain'.induction _ _ (fun _ _ hxy hp => hp.tail hxy)
      (fun _ => .refl)
  exact (pathWithin_symm hsymm (hhead a ha)).trans (hhead b hb)

/-- Exact geometric input for converting two non-enclosure statements into a
circuit point in `outer \ inner`. The first two paths use the certified
cardinal separation relation. The circuit itself may be connected by its
native `step` relation (for example a source-simple diagonal circuit). No box
connectivity or circuit simplicity is asserted by this definition itself. -/
structure AnnulusCrossingGeometry
    (step : (ℤ × ℤ) → (ℤ × ℤ) → Prop)
    (inner outer : Finset (ℤ × ℤ)) {h : ℤ × ℤ → ℤ}
    (γ : EssentialLoopDatum h v) : Prop where
  target_mem_inner : v ∈ inner
  inner_subset_outer : inner ⊆ outer
  no_outer_to_inner_jump : ∀ a b, step a b → a ∉ outer → b ∈ inner → False
  circuit_path : ∀ {a b}, a ∈ γ.certificate.circuit →
    b ∈ γ.certificate.circuit →
    PathWithin step {z | z ∈ γ.certificate.circuit} a b
  outer_path : ∀ {z}, z ∈ outer → z ∉ γ.certificate.enclosed →
    CardinalPathWithin (outer : Set (ℤ × ℤ)) v z
  complement_path : ∀ {z w}, z ∈ γ.certificate.enclosed → z ∉ inner →
    w ∉ inner → w ∉ γ.certificate.enclosed →
    CardinalPathWithin ((inner : Set (ℤ × ℤ))ᶜ) z w

/-- A cardinal path from the certified interior to its exterior, constrained
to a region, meets the circuit in that same region. -/
theorem exists_circuit_mem_of_cardinalPathWithin {h : ℤ × ℤ → ℤ} {q : ℤ} {v : ℤ × ℤ}
    (γ : CertifiedLevelLoop h v q) {S : Set (ℤ × ℤ)} {a b : ℤ × ℤ}
    (ha : a ∈ γ.enclosed) (hb : b ∉ γ.enclosed) (haS : a ∈ S)
    (p : CardinalPathWithin S a b) :
    ∃ c ∈ γ.circuit, c ∈ S := by
  by_contra hn
  have hno : ∀ c ∈ γ.circuit, c ∉ S := by
    intro c hc hcS
    exact hn ⟨c, hc, hcS⟩
  have havoid : Relation.ReflTransGen (AvoidingColoringStep γ.circuit) a b := by
    clear hb
    induction p with
    | refl => exact .refl
    | tail p step ih =>
        refine ih.tail ⟨step.1, ?_, ?_⟩
        · exact fun hac => hno _ hac step.2.1
        · exact fun hbc => hno _ hbc step.2.2
  have hbext : Relation.ReflTransGen (AvoidingColoringStep γ.circuit)
      b γ.exterior := by
    by_contra hnreach
    exact hb ((γ.separates b).mpr (Or.inr hnreach))
  have haext : Relation.ReflTransGen (AvoidingColoringStep γ.circuit)
      a γ.exterior := havoid.trans hbext
  by_cases hac : a ∈ γ.circuit
  · exact hno a hac haS
  · exact (((γ.separates a).mp ha).resolve_left hac) haext

/-- Along a connected circuit arc, an outer-exterior endpoint and an inner
endpoint force an annulus vertex when no circuit edge jumps over the annulus. -/
theorem exists_circuit_annulus_mem_of_pathWithin
    {step : (ℤ × ℤ) → (ℤ × ℤ) → Prop} {C : List (ℤ × ℤ)}
    {inner outer : Finset (ℤ × ℤ)} {a b : ℤ × ℤ}
    (hsub : inner ⊆ outer)
    (hbuf : ∀ x y, step x y → x ∉ outer → y ∈ inner → False)
    (p : PathWithin step {z | z ∈ C} a b)
    (ha : a ∉ outer) (hb : b ∈ inner) :
    ∃ c ∈ C, c ∈ outer ∧ c ∉ inner := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact (ha (hsub hb)).elim
  | @head x y hxy p ih =>
      by_cases hyo : y ∈ outer
      · by_cases hyi : y ∈ inner
        · exact (hbuf x y hxy.1 ha hyi).elim
        · exact ⟨y, hxy.2.2, hyo, hyi⟩
      · exact ih hyo

/-- Positive loopwise annulus crossing from the explicit path geometry and
both non-enclosure premises. -/
theorem loopIntersectsAnnulus_of_annulusCrossingGeometry
    {step : (ℤ × ℤ) → (ℤ × ℤ) → Prop}
    {inner outer : Finset (ℤ × ℤ)} {h : ℤ × ℤ → ℤ}
    {γ : EssentialLoopDatum h v}
    (G : AnnulusCrossingGeometry step inner outer γ)
    (hout : ¬γ.certificate.enclosed ⊆ inner)
    (hnouter : ¬outer ⊆ γ.certificate.enclosed) :
    LoopIntersectsAnnulus inner outer γ := by
  obtain ⟨z, hzD, hzI⟩ := Finset.not_subset.mp hout
  obtain ⟨w, hw⟩ := Finset.exists_notMem (inner ∪ γ.certificate.enclosed)
  have hwI : w ∉ inner := by
    intro hwmem
    exact hw (Finset.mem_union_left _ hwmem)
  have hwD : w ∉ γ.certificate.enclosed := by
    intro hwmem
    exact hw (Finset.mem_union_right _ hwmem)
  obtain ⟨c, hcC, hcI⟩ := exists_circuit_mem_of_cardinalPathWithin
    γ.certificate hzD hwD hzI (G.complement_path hzD hzI hwI hwD)
  obtain ⟨u, huO, huD⟩ := Finset.not_subset.mp hnouter
  obtain ⟨d, hdC, hdO⟩ := exists_circuit_mem_of_cardinalPathWithin
    γ.certificate γ.certificate.target_mem huD
      (G.inner_subset_outer G.target_mem_inner) (G.outer_path huO huD)
  by_cases hcO : c ∈ outer
  · exact ⟨c, hcC, hcO, hcI⟩
  by_cases hdI : d ∈ inner
  · exact exists_circuit_annulus_mem_of_pathWithin G.inner_subset_outer
      G.no_outer_to_inner_jump (G.circuit_path hcC hdC) hcO hdI
  · exact ⟨d, hdC, hdO, hdI⟩

/-- The comparison on a genuine trace needs only its loopwise crossing rule;
root non-enclosure supplies the other non-enclosure premise through genuine
component containment. -/
theorem outsideCount_le_annulusIntersectionCount_of_root_not_contains
    {h : ℤ × ℤ → ℤ} (inner outer : Finset (ℤ × ℤ)) (fuel : ℕ)
    (root : EssentialLoopDatum h v) (hroot : ¬ outer ⊆ root.certificate.enclosed)
    (hcross : ∀ γ ∈ genuineEssentialTrace fuel root,
      ¬γ.certificate.enclosed ⊆ inner → ¬outer ⊆ γ.certificate.enclosed →
      LoopIntersectsAnnulus inner outer γ) :
    outsideCount inner (genuineDomainTrace fuel root) ≤
      annulusIntersectionCount inner outer (genuineEssentialTrace fuel root) := by
  apply outsideCount_le_annulusIntersectionCount_of_loopwise
  intro γ hγ hout
  exact hcross γ hγ hout (not_outer_subset_of_mem_genuineEssentialTrace hγ hroot)

/-- Fully assembled deterministic one-scale comparison. The circuit arc
can be obtained from `pathWithin_of_mem_of_isChain`; the outer and complement
paths remain explicit planar inputs. -/
theorem outsideCount_le_annulusIntersectionCount_of_annulusCrossingGeometry
    {step : (ℤ × ℤ) → (ℤ × ℤ) → Prop}
    {h : ℤ × ℤ → ℤ} (inner outer : Finset (ℤ × ℤ)) (fuel : ℕ)
    (root : EssentialLoopDatum h v) (hroot : ¬ outer ⊆ root.certificate.enclosed)
    (G : ∀ γ ∈ genuineEssentialTrace fuel root,
      AnnulusCrossingGeometry step inner outer γ) :
    outsideCount inner (genuineDomainTrace fuel root) ≤
      annulusIntersectionCount inner outer (genuineEssentialTrace fuel root) := by
  apply outsideCount_le_annulusIntersectionCount_of_root_not_contains
    inner outer fuel root hroot
  intro γ hγ hout hnouter
  exact loopIntersectsAnnulus_of_annulusCrossingGeometry (G γ hγ) hout hnouter

/-- The inverse event inclusion used to apply the source upper bound for
annulus-intersecting loops to the native outside-loop tail. The reverse
inclusion follows from `annulusIntersectionCount_le_outsideCount`; this is the
additional geometric direction. -/
theorem outsideCount_tail_subset_annulusIntersectionCount_tail
    {α : Type*} {height : α → ℤ × ℤ → ℤ}
    (root : ∀ x, EssentialLoopDatum (height x) v) (stop : α → ℕ)
    (inner outer : Finset (ℤ × ℤ)) (n : ℕ)
    (H : ∀ x, outsideCount inner (genuineDomainTrace (stop x) (root x)) ≤
      annulusIntersectionCount inner outer (genuineEssentialTrace (stop x) (root x))) :
    {x | n ≤ outsideCount inner (genuineDomainTrace (stop x) (root x))} ⊆
      {x | n ≤ annulusIntersectionCount inner outer
        (genuineEssentialTrace (stop x) (root x))} := by
  intro x hx
  exact hx.trans (H x)

/-- Exact probability form of the preceding inclusion on the unconditioned
finite law. No conditional surviving trace is introduced. -/
theorem probability_outsideCount_tail_le_annulusIntersectionCount_tail
    {α : Type*} [Fintype α] (μ : PMF α) (height : α → ℤ × ℤ → ℤ)
    (root : ∀ x, EssentialLoopDatum (height x) v) (stop : α → ℕ)
    (inner outer : Finset (ℤ × ℤ)) (n : ℕ)
    (H : ∀ x, outsideCount inner (genuineDomainTrace (stop x) (root x)) ≤
      annulusIntersectionCount inner outer (genuineEssentialTrace (stop x) (root x))) :
    Coupling.probability μ {x |
      n ≤ outsideCount inner (genuineDomainTrace (stop x) (root x))} ≤
    Coupling.probability μ {x |
      n ≤ annulusIntersectionCount inner outer
        (genuineEssentialTrace (stop x) (root x))} :=
  Coupling.probability_mono
    (outsideCount_tail_subset_annulusIntersectionCount_tail root stop inner outer n H)

/-- A source Proposition-4.1 statistical input needs the comparison only at
its currently quantified scale, not an all-scale `OutsideCountLe...` package. -/
theorem probability_outsideCount_tail_of_source_oneScale {α : Type*} [Fintype α]
    (μ : PMF α) (height : α → ℤ × ℤ → ℤ)
    (root : ∀ x, EssentialLoopDatum (height x) v) (stop : α → ℕ)
    (P : SourceProposition41OnStoppedLaw μ height root stop)
    {k a : ℕ}
    (H : ∀ x, outsideCount (vertexBox v k) (genuineDomainTrace (stop x) (root x)) ≤
      annulusIntersectionCount (vertexBox v k) (vertexBox v (2 ^ a * k))
        (genuineEssentialTrace (stop x) (root x)))
    {n : ℕ} (hk : 200 ≤ k) (ha : 1 ≤ a) (hn : P.outsideC * a ≤ (n : ℝ)) :
    Coupling.probability μ {x |
      n ≤ outsideCount (vertexBox v k) (genuineDomainTrace (stop x) (root x))} ≤
      Real.exp (-P.outsidec * n * Real.log (min a k : ℕ)) := by
  exact (probability_outsideCount_tail_le_annulusIntersectionCount_tail
    μ height root stop (vertexBox v k) (vertexBox v (2 ^ a * k)) n H).trans
      (P.intersecting k a n hk ha hn)

end
end SquareIce.RaySpinka.Proposition41AnnulusGeometry
