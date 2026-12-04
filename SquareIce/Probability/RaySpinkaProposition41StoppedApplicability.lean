import SquareIce.Probability.RaySpinkaEquation48GlobalMass
import SquareIce.Probability.RaySpinkaEquation47GeometryM5

set_option warningAsError true
set_option maxHeartbeats 400000

/-!
# Applicability of Ray--Spinka Proposition 4.1 on a stopped native law

The source proposition counts loops contained in, and intersecting, the
annulus `A(k,2^a*k)`. The existing `Proposition41OnStoppedLaw` instead uses
`insideCount (vertexBox v (2^a*k))` and `outsideCount (vertexBox v k)`. These
are not definitionally the same statistics. This file makes the source
statistics explicit on the actual essential-loop certificates and proves the
deterministic and probabilistic parts of their comparison.

The lower comparison is an enclosure calculation. The upper comparison is
kept as `OutsideCountLeAnnulusIntersection`: it is exactly the planar fact,
used in Corollary 4.3, that when the domain does not contain the outer box,
every loop not contained in the inner box intersects the annulus. No global
non-enclosure assumption is added to the source (4.1) statement itself.

Primary source: Ray--Spinka, arXiv:2004.00028v1, Proposition 4.1, p.8, its
proof pp.13--14 (especially `N_{i,j}`, `N_{0,∞}` and Step 2), and the proof of
Corollary 4.3, pp.9--10. The source sequence `L_1,...,L_M` is the native
`genuineEssentialTrace`; the boundary `L_0` is the root and is not counted in
`M = N+N'` in Corollary 4.3.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Proposition41StoppedApplicability

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.Equation48GlobalMass
open SquareIce.RaySpinka.UnconditionedStoppedReturn
open SquareIce.RaySpinka.Cor43SourceGeometry
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open LoopGeometry

noncomputable section

local instance proposition41ApplicabilityPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- A source loop contained in `A(inner,outer)`: it surrounds the inner box,
its enclosed domain is contained in the outer box, and its circuit lies in the
annulus. These are the properties used for `N_{i,j}` in the source proof. -/
def LoopContainedInAnnulus (inner outer : Finset (ℤ × ℤ))
    {h : ℤ × ℤ → ℤ} (γ : EssentialLoopDatum h v) : Prop :=
  inner ⊆ γ.certificate.enclosed ∧
    γ.certificate.enclosed ⊆ outer ∧
    ∀ z ∈ γ.certificate.circuit, z ∈ outer ∧ z ∉ inner

/-- Literal circuit intersection with `outer \ inner`. -/
def LoopIntersectsAnnulus (inner outer : Finset (ℤ × ℤ))
    {h : ℤ × ℤ → ℤ} (γ : EssentialLoopDatum h v) : Prop :=
  ∃ z ∈ γ.certificate.circuit, z ∈ outer ∧ z ∉ inner

/-- The source `N_{i,j}` count on a native essential trace. -/
def annulusContainedCount (inner outer : Finset (ℤ × ℤ))
    {h : ℤ × ℤ → ℤ} (L : List (EssentialLoopDatum h v)) : ℕ :=
  L.countP fun γ => decide (LoopContainedInAnnulus inner outer γ)

/-- The source intersecting-loop count on a native essential trace. -/
def annulusIntersectionCount (inner outer : Finset (ℤ × ℤ))
    {h : ℤ × ℤ → ℤ} (L : List (EssentialLoopDatum h v)) : ℕ :=
  L.countP fun γ => decide (LoopIntersectsAnnulus inner outer γ)

/-- Predicate monotone Boolean counting, with no cardinality bound. -/
theorem countP_le_countP_of_imp {X : Type*} (p q : X → Prop)
    (hpq : ∀ x, p x → q x) : ∀ L : List X,
    L.countP (fun x => decide (p x)) ≤ L.countP (fun x => decide (q x))
  | [] => by simp
  | x :: L => by
      have hi := countP_le_countP_of_imp p q hpq L
      by_cases hp : p x
      · have hq : q x := hpq x hp
        simp [hp, hq, Nat.add_le_add_right hi]
      · by_cases hq : q x <;> simp [hp, hq] <;> omega

/-- A source-contained loop is counted by the native outer-box `insideCount`.
No planar or probability hypothesis is needed for this direction. -/
theorem annulusContainedCount_le_insideCount (inner outer : Finset (ℤ × ℤ))
    {h : ℤ × ℤ → ℤ} (L : List (EssentialLoopDatum h v)) :
    annulusContainedCount inner outer L ≤ insideCount outer (essentialDomains L) := by
  unfold annulusContainedCount insideCount essentialDomains insideTest
  induction L with
  | nil => simp
  | cons γ L ih =>
      simp only [List.map_cons, List.countP_cons, List.countP_map] at *
      by_cases hc : LoopContainedInAnnulus inner outer γ
      · have ho : γ.certificate.enclosed ⊆ outer := hc.2.1
        simp [hc, ho]
        omega
      · by_cases ho : γ.certificate.enclosed ⊆ outer
        · simp [hc, ho]
          omega
        · simpa [hc, ho] using ih

/-- A native stopped trace has every discovered domain inside its root. -/
theorem genuineEssentialTrace_enclosed_subset_root {h : ℤ × ℤ → ℤ}
    (fuel : ℕ) (root : EssentialLoopDatum h v)
    {γ : EssentialLoopDatum h v} (hγ : γ ∈ genuineEssentialTrace fuel root) :
    γ.certificate.enclosed ⊆ root.certificate.enclosed :=
  (genuineEssentialTrace_spec fuel root).2.1 γ hγ

/-- Consequently a root which omits the outer box is also omitted by every
discovered loop domain. -/
theorem not_outer_subset_of_mem_genuineEssentialTrace {h : ℤ × ℤ → ℤ}
    {fuel : ℕ} {root γ : EssentialLoopDatum h v}
    (hγ : γ ∈ genuineEssentialTrace fuel root)
    {outer : Finset (ℤ × ℤ)}
    (hroot : ¬ outer ⊆ root.certificate.enclosed) :
    ¬ outer ⊆ γ.certificate.enclosed :=
  fun hsub => hroot (hsub.trans (genuineEssentialTrace_enclosed_subset_root fuel root hγ))

/-- Both source statistics really are computed on the full stopped trace:
increasing fuel after genuine stopping changes neither count. -/
theorem sourceCounts_eq_of_isStoppedTrace_of_le {h : ℤ × ℤ → ℤ}
    {root : EssentialLoopDatum h v} {F n : ℕ} (hFn : F ≤ n)
    (hs : IsStoppedTrace F root) (inner outer : Finset (ℤ × ℤ)) :
    annulusContainedCount inner outer (genuineEssentialTrace n root) =
      annulusContainedCount inner outer (genuineEssentialTrace F root) ∧
    annulusIntersectionCount inner outer (genuineEssentialTrace n root) =
      annulusIntersectionCount inner outer (genuineEssentialTrace F root) := by
  rw [genuineEssentialTrace_eq_of_isStoppedTrace_of_le hFn hs]
  exact ⟨rfl, rfl⟩

/-- The ordinary finite count/probability dictionary for the normalized
unconditioned law. The numerator is the number of sample points in the
literal event, not a surviving-fibre probability. -/
theorem probability_uniformOfFintype_eq_natCard_div {α : Type*}
    [Fintype α] [Nonempty α] (S : Set α) :
    Coupling.probability (PMF.uniformOfFintype α) S =
      (Nat.card S : ℝ) / (Nat.card α : ℝ) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ => MeasurableSet.of_discrete⟩
  rw [SecondLargeDomain.probability_eq_toMeasure_real _ MeasurableSet.of_discrete,
    Measure.real_def, PMF.toMeasure_uniformOfFintype_apply S MeasurableSet.of_discrete,
    ENNReal.toReal_div, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp only [ENNReal.toReal_natCast]

/-- Exact source-shaped Proposition 4.1 input on one prescribed, complete
stopped native trace and one unconditioned finite law. -/
structure SourceProposition41OnStoppedLaw {α : Type*} [Fintype α]
    (μ : PMF α) (height : α → ℤ × ℤ → ℤ)
    (root : ∀ x, EssentialLoopDatum (height x) v) (stop : α → ℕ) : Type where
  stop_stopped : ∀ x, IsStoppedTrace (stop x) (root x)
  outsideC : ℝ
  outsidec : ℝ
  insideC : ℝ
  insidec : ℝ
  outsideC_pos : 0 < outsideC
  outsidec_pos : 0 < outsidec
  insideC_pos : 0 < insideC
  insidec_pos : 0 < insidec
  intersecting : ∀ (k a n : ℕ), 200 ≤ k → 1 ≤ a →
    outsideC * a ≤ (n : ℝ) →
    Coupling.probability μ {x |
      n ≤ annulusIntersectionCount (vertexBox v k) (vertexBox v (2 ^ a * k))
        (genuineEssentialTrace (stop x) (root x))} ≤
      Real.exp (-outsidec * n * Real.log (min a k : ℕ))
  contained : ∀ (k a kInner : ℕ), 1 ≤ a → 200 ≤ kInner →
    k = 2 ^ a * kInner → BoxDomainHypothesis v k root →
    Coupling.probability μ {x |
      (annulusContainedCount (vertexBox v kInner) (vertexBox v k)
        (genuineEssentialTrace (stop x) (root x)) : ℝ) ≤ insidec * a} ≤
      insideC * Real.exp (-insidec * a)

/-- The sole additional deterministic input needed to turn source (4.1) into
the pre-existing native `outsideCount` tail at every quantified scale. -/
def OutsideCountLeAnnulusIntersection {α : Type*}
    {height : α → ℤ × ℤ → ℤ} (root : ∀ x, EssentialLoopDatum (height x) v)
    (stop : α → ℕ) : Prop :=
  ∀ x (k a : ℕ), 200 ≤ k → 1 ≤ a →
    outsideCount (vertexBox v k) (genuineDomainTrace (stop x) (root x)) ≤
      annulusIntersectionCount (vertexBox v k) (vertexBox v (2 ^ a * k))
        (genuineEssentialTrace (stop x) (root x))

/-- Source (4.1), plus exactly the displayed upper-count comparison, gives the
old native upper-tail field by event inclusion. -/
theorem probability_outsideCount_tail_of_source {α : Type*} [Fintype α]
    (μ : PMF α) (height : α → ℤ × ℤ → ℤ)
    (root : ∀ x, EssentialLoopDatum (height x) v) (stop : α → ℕ)
    (P : SourceProposition41OnStoppedLaw μ height root stop)
    (H : OutsideCountLeAnnulusIntersection root stop)
    {k a n : ℕ} (hk : 200 ≤ k) (ha : 1 ≤ a) (hn : P.outsideC * a ≤ (n : ℝ)) :
    Coupling.probability μ {x |
      n ≤ outsideCount (vertexBox v k) (genuineDomainTrace (stop x) (root x))} ≤
      Real.exp (-P.outsidec * n * Real.log (min a k : ℕ)) := by
  apply (Coupling.probability_mono ?_).trans (P.intersecting k a n hk ha hn)
  intro x hx
  exact hx.trans (H x k a hk ha)

/-- Source (4.2) gives the old native lower-tail field with no additional
geometric or probabilistic hypothesis. -/
theorem probability_insideCount_tail_of_source {α : Type*} [Fintype α]
    (μ : PMF α) (height : α → ℤ × ℤ → ℤ)
    (root : ∀ x, EssentialLoopDatum (height x) v) (stop : α → ℕ)
    (P : SourceProposition41OnStoppedLaw μ height root stop)
    {k a kInner : ℕ} (ha : 1 ≤ a) (hkInner : 200 ≤ kInner)
    (hscale : k = 2 ^ a * kInner) (hbox : BoxDomainHypothesis v k root) :
    Coupling.probability μ {x |
      (insideCount (vertexBox v k) (genuineDomainTrace (stop x) (root x)) : ℝ) ≤
        P.insidec * a} ≤ P.insideC * Real.exp (-P.insidec * a) := by
  apply (Coupling.probability_mono ?_).trans
    (P.contained k a kInner ha hkInner hscale hbox)
  intro x hx
  have hle := annulusContainedCount_le_insideCount
    (vertexBox v kInner) (vertexBox v k) (genuineEssentialTrace (stop x) (root x))
  change (annulusContainedCount (vertexBox v kInner) (vertexBox v k)
    (genuineEssentialTrace (stop x) (root x)) : ℝ) ≤ P.insidec * a
  change (insideCount (vertexBox v k) (genuineDomainTrace (stop x) (root x)) : ℝ) ≤
    P.insidec * a at hx
  exact (by exact_mod_cast hle : (annulusContainedCount (vertexBox v kInner)
      (vertexBox v k) (genuineEssentialTrace (stop x) (root x)) : ℝ) ≤
    (insideCount (vertexBox v k) (genuineDomainTrace (stop x) (root x)) : ℝ)).trans hx

/-- Construct the pre-existing explicit input from its exact RS source form and
one isolated upper-count comparison. The desired global good event and its
`1/2` mass are not hypotheses anywhere in this constructor. -/
def proposition41OnStoppedLaw_of_source {α : Type*} [Fintype α]
    (μ : PMF α) (height : α → ℤ × ℤ → ℤ)
    (root : ∀ x, EssentialLoopDatum (height x) v) (stop : α → ℕ)
    (P : SourceProposition41OnStoppedLaw μ height root stop)
    (H : OutsideCountLeAnnulusIntersection root stop) :
    Proposition41OnStoppedLaw μ height root stop where
  stop_stopped := P.stop_stopped
  outsideC := P.outsideC
  outsidec := P.outsidec
  insideC := P.insideC
  insidec := P.insidec
  outsideC_pos := P.outsideC_pos
  outsidec_pos := P.outsidec_pos
  insideC_pos := P.insideC_pos
  insidec_pos := P.insidec_pos
  intersecting := fun _ _ _ hk ha hn =>
    probability_outsideCount_tail_of_source μ height root stop P H hk ha hn
  contained := fun _ _ _ ha hkInner hscale hbox =>
    probability_insideCount_tail_of_source μ height root stop P ha hkInner hscale hbox

/-- The single source-scale upper comparison needed for `DomainData`. Unlike
`OutsideCountLeAnnulusIntersection`, this does not assert comparisons at outer
scales which the actual current domain may contain. -/
def DomainDataOutsideCountLeAnnulusIntersection {K a s : ℕ}
    (G : DomainData v K a s) (a0 : (G.current.enclosed : Set (ℤ × ℤ)))
    (h0 : (0 : ℤ) % 2 = 0) (stop : InteriorExtension G.current a0 0 → ℕ) : Prop :=
  ∀ x, outsideCount (testBox G)
      (genuineDomainTrace (stop x) (interiorRoot G.current a0 0 h0 x)) ≤
    annulusIntersectionCount (testBox G) (annulusOuterBox G)
      (genuineEssentialTrace (stop x) (interiorRoot G.current a0 0 h0 x))

/-- Exact source-scale identity for the annulus used in Corollary 4.3. -/
theorem domainData_annulus_scales {K a s : ℕ} (G : DomainData v K a s) :
    vertexBox v (2 ^ (a + 1) * 2 ^ (s - a)) = annulusOuterBox G ∧
      testBox G = vertexBox v (2 ^ (s - a)) := by
  refine ⟨?_, rfl⟩
  change vertexBox v (2 ^ (a + 1) * 2 ^ (s - a)) = vertexBox v (2 ^ (s + 1))
  rw [delta_mul_testRadius G]

/-- The source lower tail on the actual unconditioned `DomainData` law. -/
theorem probability_sourceDomain_insideCount_tail
    {K a s aInner kInner : ℕ} (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    (stop : InteriorExtension G.current a0 0 → ℕ)
    (P : SourceProposition41OnStoppedLaw (interiorUniformLaw G.current a0 0)
      (fun h => extendedHeight G.current h)
      (fun h => interiorRoot G.current a0 0 h0 h) stop)
    (haInner : 1 ≤ aInner) (hkInner : 200 ≤ kInner)
    (hscale : 2 ^ (s - a) = 2 ^ aInner * kInner) :
    Coupling.probability (interiorUniformLaw G.current a0 0) {x |
      (insideCount (testBox G) (genuineDomainTrace (stop x)
        (interiorRoot G.current a0 0 h0 x)) : ℝ) ≤ P.insidec * aInner} ≤
      P.insideC * Real.exp (-P.insidec * aInner) := by
  exact probability_insideCount_tail_of_source
    (interiorUniformLaw G.current a0 0) (fun h => extendedHeight G.current h)
    (fun h => interiorRoot G.current a0 0 h0 h) stop P haInner hkInner hscale
    (sourceDomain_boxDomainHypothesis G a0 h0)

/-- The source upper tail on the actual unconditioned `DomainData` law, with
only its exact one-scale crossing comparison retained. -/
theorem probability_sourceDomain_outsideCount_tail
    {K a s : ℕ} (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    (stop : InteriorExtension G.current a0 0 → ℕ)
    (P : SourceProposition41OnStoppedLaw (interiorUniformLaw G.current a0 0)
      (fun h => extendedHeight G.current h)
      (fun h => interiorRoot G.current a0 0 h0 h) stop)
    (H : DomainDataOutsideCountLeAnnulusIntersection G a0 h0 stop)
    {n : ℕ} (hn : P.outsideC * (a + 1) ≤ (n : ℝ)) (hk : 200 ≤ K) :
    Coupling.probability (interiorUniformLaw G.current a0 0) {x |
      n ≤ outsideCount (testBox G) (genuineDomainTrace (stop x)
        (interiorRoot G.current a0 0 h0 x))} ≤
      Real.exp (-P.outsidec * n * Real.log (min (a + 1) (2 ^ (s - a)) : ℕ)) := by
  have hk' : 200 ≤ 2 ^ (s - a) := hk.trans G.largeTest
  have ha' : 1 ≤ a + 1 := by omega
  have hn' : P.outsideC * ((a + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hn
  have hsrc := P.intersecting (2 ^ (s - a)) (a + 1) n hk' ha' hn'
  rw [delta_mul_testRadius G] at hsrc
  apply (Coupling.probability_mono ?_).trans hsrc
  intro x hx
  exact hx.trans (H x)

/-- The cited proposition on Ray--Spinka's actual initial alternating-boundary
height carrier, mapped to a prescribed stopped interior recursion. -/
abbrev InitialSourceProposition41Input (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (hD : FiniteAlternating.FiniteSimplyConnected γ.enclosed)
    (stop : InteriorExtension γ a 0 → ℕ) :=
  @SourceProposition41OnStoppedLaw v (FiniteAlternating.Height01 γ.enclosed)
    (FiniteAlternating.height01Fintype γ.enclosed hD)
    (FiniteAlternating.uniformHeight01Law γ.enclosed hD)
    (fun h => extendedHeight γ (initialInteriorEquiv γ a ha hγ h))
    (fun h => initialParent γ a ha hγ h)
    (fun h => stop (initialInteriorEquiv γ a ha hγ h))

/-- Push the exact source proposition forward through the established native
initial-height/interior equivalence. Every event is transported by its actual
preimage; no surviving fibre or conditional normalization appears. -/
def sourceProposition41_initialInteriorEquiv (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (hD : FiniteAlternating.FiniteSimplyConnected γ.enclosed)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    (stop : InteriorExtension γ a 0 → ℕ)
    (P : InitialSourceProposition41Input γ a ha hγ hD stop) :
    SourceProposition41OnStoppedLaw (interiorUniformLaw γ a 0)
      (fun h => extendedHeight γ h) (fun h => interiorRoot γ a 0 zero_even h) stop := by
  letI := FiniteAlternating.height01Fintype γ.enclosed hD
  let e := initialInteriorEquiv γ a ha hγ
  have hlaw := uniformHeight01Law_map_initialInteriorEquiv γ a ha hγ hD
  have hstopped (x : InteriorExtension γ a 0) :
      IsStoppedTrace (stop x) (interiorRoot γ a 0 zero_even x) := by
    have hs := P.stop_stopped (e.symm x)
    change IsStoppedTrace (stop (e (e.symm x)))
      (interiorRoot γ a 0 zero_even (e (e.symm x))) at hs
    rw [e.apply_symm_apply] at hs
    exact hs
  have hintersecting := P.intersecting
  have hcontained := P.contained
  refine {
    stop_stopped := hstopped
    outsideC := P.outsideC
    outsidec := P.outsidec
    insideC := P.insideC
    insidec := P.insidec
    outsideC_pos := P.outsideC_pos
    outsidec_pos := P.outsidec_pos
    insideC_pos := P.insideC_pos
    insidec_pos := P.insidec_pos
    intersecting := ?_
    contained := ?_ }
  · intro k b n hk hb hn
    rw [← hlaw, SecondLargeDomain.probability_map_preimage]
    exact hintersecting k b n hk hb hn
  · intro k b kInner hb hkInner hscale hbox
    rw [← hlaw, SecondLargeDomain.probability_map_preimage]
    apply hcontained k b kInner hb hkInner hscale
    intro x
    exact hbox (e x)

/-- Exact applicability package on the unconditioned native interior law. The
only remaining non-source input is the explicitly printed all-scale upper
crossing comparison. -/
def proposition41_initialInterior_of_source (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (hD : FiniteAlternating.FiniteSimplyConnected γ.enclosed)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    (stop : InteriorExtension γ a 0 → ℕ)
    (P : InitialSourceProposition41Input γ a ha hγ hD stop)
    (H : OutsideCountLeAnnulusIntersection
      (fun h => interiorRoot γ a 0 zero_even h) stop) :
    Proposition41OnStoppedLaw (interiorUniformLaw γ a 0)
      (fun h => extendedHeight γ h) (fun h => interiorRoot γ a 0 zero_even h) stop :=
  proposition41OnStoppedLaw_of_source _ _ _ _
    (sourceProposition41_initialInteriorEquiv γ a ha hγ hD stop P) H

/-- Direct downstream constructor for the accepted `DomainData` interface. -/
def sourceDomain_proposition41Input {K a s : ℕ} (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    (stop : InteriorExtension G.current a0 0 → ℕ)
    (P : SourceProposition41OnStoppedLaw (interiorUniformLaw G.current a0 0)
      (fun h => extendedHeight G.current h)
      (fun h => interiorRoot G.current a0 0 h0 h) stop)
    (H : OutsideCountLeAnnulusIntersection
      (fun h => interiorRoot G.current a0 0 h0 h) stop) :
    InteriorProposition41Input G.current a0 h0 stop :=
  proposition41OnStoppedLaw_of_source _ _ _ _ P H

/-- A terminating native exploration has a canonical least genuinely stopped
fuel. Existence is retained explicitly; no unsupported finiteness theorem for
arbitrary non-simple representatives is asserted. -/
def Terminates (root : EssentialLoopDatum h v) : Prop :=
  ∃ fuel, IsStoppedTrace fuel root

noncomputable def firstStoppedFuel {h : ℤ × ℤ → ℤ}
    (root : EssentialLoopDatum h v) (ht : Terminates root) : ℕ :=
  Nat.find ht

theorem firstStoppedFuel_stopped {h : ℤ × ℤ → ℤ}
    (root : EssentialLoopDatum h v) (ht : Terminates root) :
    IsStoppedTrace (firstStoppedFuel root ht) root :=
  Nat.find_spec ht

theorem firstStoppedFuel_le {h : ℤ × ℤ → ℤ}
    (root : EssentialLoopDatum h v) (ht : Terminates root)
    {fuel : ℕ} (hf : IsStoppedTrace fuel root) :
    firstStoppedFuel root ht ≤ fuel :=
  Nat.find_min' ht hf

/-- Pointwise canonical stopped-fuel assignment on an arbitrary native carrier. -/
noncomputable def firstStoppedFuelAssignment {α : Type*} {height : α → ℤ × ℤ → ℤ}
    (root : ∀ x, EssentialLoopDatum (height x) v)
    (ht : ∀ x, Terminates (root x)) : α → ℕ :=
  fun x => firstStoppedFuel (root x) (ht x)

theorem firstStoppedFuelAssignment_stopped {α : Type*} {height : α → ℤ × ℤ → ℤ}
    (root : ∀ x, EssentialLoopDatum (height x) v)
    (ht : ∀ x, Terminates (root x)) (x : α) :
    IsStoppedTrace (firstStoppedFuelAssignment root ht x) (root x) :=
  firstStoppedFuel_stopped (root x) (ht x)

end
end SquareIce.RaySpinka.Proposition41StoppedApplicability
