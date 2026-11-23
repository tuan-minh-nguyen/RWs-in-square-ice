import SquareIce.Probability.RaySpinkaEssentialLoops

/-!
# Adaptive outermost essential loops and exact reflection covariance

This module turns the one-step finite maximum in `RaySpinkaAdaptiveLoop` into
an actual recursive Ray--Spinka essential-loop exploration. A finite geometry
catalogue contains certified circuits but no height information. At each
stage we select a largest enclosed domain among the exact `±2` children of the
current essential loop and stop when no child is discovered.

The main results are strong ordered nesting, the exact parent/child `±2`
statement, and invariance of the literally selected trace under reflection of
the height in the current enclosed domain. The final sign theorem shows that
the Boolean essential increment is reversed.

A catalogue is a finite discovered family, just as for `outermostLoop?`; no
exhaustiveness, positive loop probability, loop-count tail, or realization of
a reflection as a measure-preserving finite-colouring map is asserted here.
-/

open scoped BigOperators
namespace SquareIce.RaySpinka

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Geometry independent of a height, represented by its certificate for the
zero height. Recertification below changes only the level proof. -/
abbrev LoopGeometry (v : ℤ × ℤ) := CertifiedLevelLoop (fun _ => (0 : ℤ)) v 2

namespace LoopGeometry

variable {v : ℤ × ℤ}

/-- Install a new even-level proof without changing any geometric field. -/
def recertify (γ : LoopGeometry v) (h : ℤ × ℤ → ℤ)
    (hlevel : ∀ z ∈ γ.circuit, h z % 2 = 0) : CertifiedLevelLoop h v 2 where
  circuit := γ.circuit
  enclosed := γ.enclosed
  exterior := γ.exterior
  target_mem := γ.target_mem
  circuit_subset := γ.circuit_subset
  exterior_not_mem := γ.exterior_not_mem
  exterior_not_circuit := γ.exterior_not_circuit
  separates := γ.separates
  level := hlevel
  circuit_ne := γ.circuit_ne

@[simp] lemma recertify_enclosed (γ : LoopGeometry v) (h : ℤ × ℤ → ℤ)
    (hlevel : ∀ z ∈ γ.circuit, h z % 2 = 0) :
    (γ.recertify h hlevel).enclosed = γ.enclosed := rfl

@[simp] lemma recertify_circuit (γ : LoopGeometry v) (h : ℤ × ℤ → ℤ)
    (hlevel : ∀ z ∈ γ.circuit, h z % 2 = 0) :
    (γ.recertify h hlevel).circuit = γ.circuit := rfl

/-- The actual integer level on a nonempty certified circuit. -/
def circuitHeight (γ : LoopGeometry v) (h : ℤ × ℤ → ℤ) : ℤ :=
  h (γ.circuit.head γ.circuit_ne)

lemma circuitHeight_mem (γ : LoopGeometry v) (_h : ℤ × ℤ → ℤ) :
    γ.circuit.head γ.circuit_ne ∈ γ.circuit :=
  List.head_mem γ.circuit_ne

end LoopGeometry

open LoopGeometry

variable {v : ℤ × ℤ}

/-- Eligibility in the literal adaptive outermost construction: inward
inclusion, constancy of the height on the circuit, and an exact two-unit
increment from the parent. -/
def EssentialChildGeometry {h : ℤ × ℤ → ℤ} (γ : LoopGeometry v)
    (parent : EssentialLoopDatum h v) : Prop :=
  γ.enclosed ⊆ parent.certificate.enclosed ∧
    |circuitHeight γ h - parent.height| = 2 ∧
      ∀ z ∈ γ.circuit, h z = circuitHeight γ h

namespace EssentialLoopDatum

variable {h : ℤ × ℤ → ℤ}

lemma height_even (parent : EssentialLoopDatum h v) : parent.height % 2 = 0 := by
  have hl := parent.certificate.level (parent.certificate.circuit.head
    parent.certificate.circuit_ne) (List.head_mem parent.certificate.circuit_ne)
  rwa [parent.exact_level _ (List.head_mem parent.certificate.circuit_ne)] at hl

/-- Package an eligible geometry as the next existing `EssentialLoopDatum`.
Only the level proof changes; the selected geometry is definitionally intact. -/
def ofGeometry (γ : LoopGeometry v) (parent : EssentialLoopDatum h v)
    (hγ : EssentialChildGeometry γ parent) : EssentialLoopDatum h v where
  certificate := γ.recertify h (by
    intro z hz
    have hpe : parent.height % 2 = 0 := parent.height_even
    have hce : circuitHeight γ h = parent.height + 2 ∨
        circuitHeight γ h = parent.height - 2 := by
      rcases (abs_eq (by omega : (0 : ℤ) ≤ 2)).mp hγ.2.1 with heq | heq
      · left; omega
      · right; omega
    rw [hγ.2.2 z hz]
    rcases hce with hce | hce <;> omega)
  height := circuitHeight γ h
  exact_level := hγ.2.2

@[simp] lemma ofGeometry_enclosed (γ : LoopGeometry v)
    (parent : EssentialLoopDatum h v) (hγ : EssentialChildGeometry γ parent) :
    (ofGeometry γ parent hγ).certificate.enclosed = γ.enclosed := rfl

@[simp] lemma ofGeometry_circuit (γ : LoopGeometry v)
    (parent : EssentialLoopDatum h v) (hγ : EssentialChildGeometry γ parent) :
    (ofGeometry γ parent hγ).certificate.circuit = γ.circuit := rfl

@[simp] lemma ofGeometry_height (γ : LoopGeometry v)
    (parent : EssentialLoopDatum h v) (hγ : EssentialChildGeometry γ parent) :
    (ofGeometry γ parent hγ).height = circuitHeight γ h := rfl

lemma ofGeometry_step (γ : LoopGeometry v) (parent : EssentialLoopDatum h v)
    (hγ : EssentialChildGeometry γ parent) :
    EssentialLoopStep parent (ofGeometry γ parent hγ) := by
  exact ⟨hγ.2.1, hγ.1⟩

end EssentialLoopDatum

/-- The finite family currently eligible under a parent. -/
def essentialChildren {h : ℤ × ℤ → ℤ} (G : Finset (LoopGeometry v))
    (parent : EssentialLoopDatum h v) : Finset (LoopGeometry v) :=
  G.filter fun γ => EssentialChildGeometry γ parent

@[simp] lemma mem_essentialChildren {h : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry v)} {parent : EssentialLoopDatum h v}
    {γ : LoopGeometry v} :
    γ ∈ essentialChildren G parent ↔ γ ∈ G ∧ EssentialChildGeometry γ parent := by
  simp [essentialChildren]

/-- Actual outermost/failure choice for one adaptive essential-loop step. -/
noncomputable def outermostEssentialGeometry? {h : ℤ × ℤ → ℤ}
    (G : Finset (LoopGeometry v)) (parent : EssentialLoopDatum h v) :
    Option (LoopGeometry v) :=
  if hC : (essentialChildren G parent).Nonempty then
    some (Classical.choose ((essentialChildren G parent).exists_max_image
      (fun γ => γ.enclosed.card) hC))
  else none

lemma outermostEssentialGeometry?_eq_none {h : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry v)} {parent : EssentialLoopDatum h v}
    (hC : ¬ (essentialChildren G parent).Nonempty) :
    outermostEssentialGeometry? G parent = none := dif_neg hC

lemma outermostEssentialGeometry?_mem {h : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry v)} {parent : EssentialLoopDatum h v}
    {γ : LoopGeometry v}
    (hγ : outermostEssentialGeometry? G parent = some γ) :
    γ ∈ G ∧ EssentialChildGeometry γ parent := by
  unfold outermostEssentialGeometry? at hγ
  split at hγ
  · rename_i hC
    have hsome := Classical.choose_spec ((essentialChildren G parent).exists_max_image
      (fun δ => δ.enclosed.card) hC)
    simp only [Option.some.injEq] at hγ
    subst γ
    exact mem_essentialChildren.mp hsome.1
  · contradiction

lemma outermostEssentialGeometry?_eligible {h : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry v)} {parent : EssentialLoopDatum h v}
    {γ : LoopGeometry v}
    (hγ : outermostEssentialGeometry? G parent = some γ) :
    EssentialChildGeometry γ parent := (outermostEssentialGeometry?_mem hγ).2

lemma outermostEssentialGeometry?_none_iff {h : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry v)} {parent : EssentialLoopDatum h v} :
    outermostEssentialGeometry? G parent = none ↔
      ∀ γ ∈ G, ¬ EssentialChildGeometry γ parent := by
  constructor
  · intro hnone γ hγG hγ
    have hne : (essentialChildren G parent).Nonempty :=
      ⟨γ, mem_essentialChildren.mpr ⟨hγG, hγ⟩⟩
    rw [outermostEssentialGeometry?] at hnone
    simp [hne] at hnone
  · intro hno
    apply outermostEssentialGeometry?_eq_none
    rintro ⟨γ, hγ⟩
    exact hno γ (mem_essentialChildren.mp hγ).1 (mem_essentialChildren.mp hγ).2

/-- Largest-domain property, including equality-cardinality ties, for the
actually selected adaptive child. -/
lemma outermostEssentialGeometry?_subset {h : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry v)} {parent : EssentialLoopDatum h v}
    (hnested : ∀ γ ∈ G, ∀ δ ∈ G,
      γ.enclosed ⊆ δ.enclosed ∨ δ.enclosed ⊆ γ.enclosed)
    {γ δ : LoopGeometry v}
    (hγ : outermostEssentialGeometry? G parent = some γ)
    (hδ : δ ∈ essentialChildren G parent) :
    δ.enclosed ⊆ γ.enclosed := by
  unfold outermostEssentialGeometry? at hγ
  split at hγ
  · rename_i hC
    have hspec := Classical.choose_spec ((essentialChildren G parent).exists_max_image
      (fun ε => ε.enclosed.card) hC)
    simp only [Option.some.injEq] at hγ
    subst γ
    rcases hnested _ (mem_essentialChildren.mp hspec.1).1 _
      (mem_essentialChildren.mp hδ).1 with hle | hge
    · have hc := hspec.2 δ hδ
      have heq : (Classical.choose ((essentialChildren G parent).exists_max_image
          (fun ε => ε.enclosed.card) hC)).enclosed = δ.enclosed :=
        Finset.eq_of_subset_of_card_le hle hc
      exact heq.ge
    · exact hge
  · contradiction

/-- Fuel-bounded recursive adaptive trace. `fuel = 0` is the empty trace;
`none` at any positive stage is the genuine no-child stopping case. -/
noncomputable def adaptiveEssentialTrace {h : ℤ × ℤ → ℤ}
    (G : Finset (LoopGeometry v)) :
    ℕ → EssentialLoopDatum h v → List (EssentialLoopDatum h v)
  | 0, _ => []
  | fuel + 1, parent =>
      match hnext : outermostEssentialGeometry? G parent with
      | none => []
      | some γ =>
          let hγ := outermostEssentialGeometry?_eligible hnext
          let child := EssentialLoopDatum.ofGeometry γ parent hγ
          child :: adaptiveEssentialTrace G fuel child

@[simp] lemma adaptiveEssentialTrace_zero {h : ℤ × ℤ → ℤ}
    (G : Finset (LoopGeometry v)) (parent : EssentialLoopDatum h v) :
    adaptiveEssentialTrace G 0 parent = [] := rfl

lemma adaptiveEssentialTrace_eq_nil_of_none {h : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry v)} {parent : EssentialLoopDatum h v} {fuel : ℕ}
    (hnone : outermostEssentialGeometry? G parent = none) :
    adaptiveEssentialTrace G (fuel + 1) parent = [] := by
  unfold adaptiveEssentialTrace
  split <;> simp_all

lemma adaptiveEssentialTrace_eq_cons {h : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry v)} {parent : EssentialLoopDatum h v} {fuel : ℕ}
    {γ : LoopGeometry v}
    (hnext : outermostEssentialGeometry? G parent = some γ) :
    adaptiveEssentialTrace G (fuel + 1) parent =
      EssentialLoopDatum.ofGeometry γ parent
          (outermostEssentialGeometry?_eligible hnext) ::
        adaptiveEssentialTrace G fuel
          (EssentialLoopDatum.ofGeometry γ parent
            (outermostEssentialGeometry?_eligible hnext)) := by
  nth_rewrite 1 [adaptiveEssentialTrace]
  split
  · rename_i hnone
    rw [hnext] at hnone
    contradiction
  · rename_i δ hδ
    have heq : δ = γ := by
      rw [hδ] at hnext
      exact Option.some.inj hnext
    subst δ
    rfl

/-- The visible finite geometry passed to the essential-history interface. -/
def adaptiveDomainTrace {h : ℤ × ℤ → ℤ} (G : Finset (LoopGeometry v))
    (fuel : ℕ) (parent : EssentialLoopDatum h v) : List (Finset (ℤ × ℤ)) :=
  essentialDomains (adaptiveEssentialTrace G fuel parent)

/-- Strong deterministic specification: ordered nesting, every discovered
loop inside the initial parent, and the exact first `±2` transition. -/
def AdaptiveTraceSpec {h : ℤ × ℤ → ℤ} (parent : EssentialLoopDatum h v)
    (L : List (EssentialLoopDatum h v)) : Prop :=
  NestedDomainChain (essentialDomains L) ∧
    (∀ child ∈ L, child.certificate.enclosed ⊆ parent.certificate.enclosed) ∧
      match L with
      | [] => True
      | child :: _ => EssentialLoopStep parent child

lemma adaptiveEssentialTrace_spec {h : ℤ × ℤ → ℤ}
    (G : Finset (LoopGeometry v)) (fuel : ℕ) (parent : EssentialLoopDatum h v) :
    AdaptiveTraceSpec parent (adaptiveEssentialTrace G fuel parent) := by
  induction fuel generalizing parent with
  | zero => exact ⟨trivial, by simp [adaptiveEssentialTrace], trivial⟩
  | succ fuel ih =>
      cases hnext : outermostEssentialGeometry? G parent with
      | none =>
          rw [adaptiveEssentialTrace_eq_nil_of_none hnext]
          exact ⟨trivial, by simp, trivial⟩
      | some γ =>
          let hγ := outermostEssentialGeometry?_eligible hnext
          let child := EssentialLoopDatum.ofGeometry γ parent hγ
          have hstep : EssentialLoopStep parent child :=
            EssentialLoopDatum.ofGeometry_step γ parent hγ
          have htail : adaptiveEssentialTrace G (fuel + 1) parent =
              child :: adaptiveEssentialTrace G fuel child := by
            simpa [child, hγ] using adaptiveEssentialTrace_eq_cons (fuel := fuel) hnext
          rw [htail]
          have hi := ih child
          refine ⟨?_, ?_, hstep⟩
          · refine ⟨?_, hi.1⟩
            intro E hE
            change E ∈ essentialDomains (adaptiveEssentialTrace G fuel child) at hE
            obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hE
            exact hi.2.1 δ hδ
          · intro δ hδ
            simp only [List.mem_cons] at hδ
            rcases hδ with rfl | hδ
            · exact hγ.1
            · exact (hi.2.1 δ hδ).trans hγ.1

lemma adaptiveDomainTrace_nested {h : ℤ × ℤ → ℤ}
    (G : Finset (LoopGeometry v)) (fuel : ℕ) (parent : EssentialLoopDatum h v) :
    NestedDomainChain (adaptiveDomainTrace G fuel parent) :=
  (adaptiveEssentialTrace_spec G fuel parent).1

lemma adaptiveEssentialTrace_head_step {h : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry v)} {parent child : EssentialLoopDatum h v}
    {fuel : ℕ} {tail : List (EssentialLoopDatum h v)}
    (htrace : adaptiveEssentialTrace G fuel parent = child :: tail) :
    EssentialLoopStep parent child := by
  have hs := adaptiveEssentialTrace_spec G fuel parent
  rw [htrace] at hs
  exact hs.2.2

end
end SquareIce.RaySpinka

namespace SquareIce.RaySpinka

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

open LoopGeometry

variable {v : ℤ × ℤ}

lemma circuitHeight_reflected {γ : LoopGeometry v} {h h' : ℤ × ℤ → ℤ}
    {R : Finset (ℤ × ℤ)} {a : ℤ} (hγR : γ.enclosed ⊆ R)
    (hR : ∀ z ∈ R, h' z = 2 * a - h z) :
    circuitHeight γ h' = 2 * a - circuitHeight γ h := by
  unfold circuitHeight
  apply hR
  exact hγR (γ.circuit_subset _ (List.head_mem γ.circuit_ne))

/-- Reflection on the current parent domain transports eligible geometries,
without changing the geometry catalogue or the chosen circuit. -/
lemma essentialChildGeometry_reflected {h h' : ℤ × ℤ → ℤ}
    {γ : LoopGeometry v} {parent : EssentialLoopDatum h v}
    {parent' : EssentialLoopDatum h' v} {R : Finset (ℤ × ℤ)} {a : ℤ}
    (hγ : EssentialChildGeometry γ parent)
    (hR : ∀ z ∈ R, h' z = 2 * a - h z)
    (hPR : parent.certificate.enclosed ⊆ R)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = 2 * a - parent.height) :
    EssentialChildGeometry γ parent' := by
  have hγR : γ.enclosed ⊆ R := hγ.1.trans hPR
  have hcircuit : circuitHeight γ h' = 2 * a - circuitHeight γ h :=
    circuitHeight_reflected hγR hR
  refine ⟨?_, ?_, ?_⟩
  · simpa [hdomains] using hγ.1
  · rw [hcircuit, hheight]
    have heq : (2 * a - circuitHeight γ h) - (2 * a - parent.height) =
        -(circuitHeight γ h - parent.height) := by ring
    rw [heq, abs_neg]
    exact hγ.2.1
  · intro z hz
    have hzR : z ∈ R := hγR (γ.circuit_subset z hz)
    rw [hR z hzR, hγ.2.2 z hz, hcircuit]

lemma essentialChildGeometry_reflected_iff {h h' : ℤ × ℤ → ℤ}
    {γ : LoopGeometry v} {parent : EssentialLoopDatum h v}
    {parent' : EssentialLoopDatum h' v} {R : Finset (ℤ × ℤ)} {a : ℤ}
    (hR : ∀ z ∈ R, h' z = 2 * a - h z)
    (hPR : parent.certificate.enclosed ⊆ R)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = 2 * a - parent.height) :
    EssentialChildGeometry γ parent' ↔ EssentialChildGeometry γ parent := by
  constructor
  · intro hγ'
    have hPR' : parent'.certificate.enclosed ⊆ R := by rwa [hdomains]
    have hR' : ∀ z ∈ R, h z = 2 * a - h' z := by
      intro z hz
      have := hR z hz
      omega
    have hheight' : parent.height = 2 * a - parent'.height := by omega
    exact essentialChildGeometry_reflected hγ' hR' hPR' hdomains.symm hheight'
  · intro hγ
    exact essentialChildGeometry_reflected hγ hR hPR hdomains hheight

/-- Reflection leaves the actual outermost/failure choice unchanged. -/
lemma outermostEssentialGeometry?_reflected {h h' : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry v)} {parent : EssentialLoopDatum h v}
    {parent' : EssentialLoopDatum h' v} {R : Finset (ℤ × ℤ)} {a : ℤ}
    (hR : ∀ z ∈ R, h' z = 2 * a - h z)
    (hPR : parent.certificate.enclosed ⊆ R)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = 2 * a - parent.height) :
    outermostEssentialGeometry? G parent' = outermostEssentialGeometry? G parent := by
  have hc : essentialChildren G parent' = essentialChildren G parent := by
    ext γ
    simp only [mem_essentialChildren]
    exact and_congr_right (fun _ => essentialChildGeometry_reflected_iff
      hR hPR hdomains hheight)
  simp only [outermostEssentialGeometry?, hc]

/-- Full adaptive covariance: all literal selected enclosed domains agree,
and all exact levels are reflected. This is stronger than equality of an
abstract success flag or of a terminal sign. -/
lemma adaptiveEssentialTrace_reflect_covariance {h h' : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry v)} {parent : EssentialLoopDatum h v}
    {parent' : EssentialLoopDatum h' v} {R : Finset (ℤ × ℤ)} {a : ℤ}
    (hR : ∀ z ∈ R, h' z = 2 * a - h z)
    (hPR : parent.certificate.enclosed ⊆ R)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = 2 * a - parent.height) (fuel : ℕ) :
    (adaptiveEssentialTrace G fuel parent').map
        (fun δ => (δ.certificate.enclosed, δ.height)) =
      (adaptiveEssentialTrace G fuel parent).map
        (fun δ => (δ.certificate.enclosed, 2 * a - δ.height)) := by
  induction fuel generalizing h h' parent parent' with
  | zero => rfl
  | succ fuel ih =>
      have hreflect := outermostEssentialGeometry?_reflected (G := G)
        hR hPR hdomains hheight
      cases hnext : outermostEssentialGeometry? G parent with
      | none =>
          have hnext' : outermostEssentialGeometry? G parent' = none := by
            rw [hreflect, hnext]
          rw [adaptiveEssentialTrace_eq_nil_of_none hnext,
            adaptiveEssentialTrace_eq_nil_of_none hnext']
          rfl
      | some γ =>
          have hnext' : outermostEssentialGeometry? G parent' = some γ := by
            rw [hreflect, hnext]
          rw [adaptiveEssentialTrace_eq_cons hnext,
            adaptiveEssentialTrace_eq_cons hnext']
          simp only [List.map_cons, List.cons.injEq]
          let hγ := outermostEssentialGeometry?_eligible hnext
          let hγ' := outermostEssentialGeometry?_eligible hnext'
          let child := EssentialLoopDatum.ofGeometry γ parent hγ
          let child' := EssentialLoopDatum.ofGeometry γ parent' hγ'
          have hγR : γ.enclosed ⊆ R := hγ.1.trans hPR
          have hcircuit : circuitHeight γ h' = 2 * a - circuitHeight γ h :=
            circuitHeight_reflected hγR hR
          have hchild_domains : child'.certificate.enclosed =
              child.certificate.enclosed := rfl
          have hchild_height : child'.height = 2 * a - child.height := by
            exact hcircuit
          refine ⟨Prod.ext rfl hcircuit, ?_⟩
          exact ih hR hγR hchild_domains hchild_height

/-- The actual domain trace required by `EssentialExplorationSign.trace` is
reflection invariant. -/
lemma adaptiveDomainTrace_reflected {h h' : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry v)} {parent : EssentialLoopDatum h v}
    {parent' : EssentialLoopDatum h' v} {R : Finset (ℤ × ℤ)} {a : ℤ}
    (hR : ∀ z ∈ R, h' z = 2 * a - h z)
    (hPR : parent.certificate.enclosed ⊆ R)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = 2 * a - parent.height) (fuel : ℕ) :
    adaptiveDomainTrace G fuel parent' = adaptiveDomainTrace G fuel parent := by
  have hc := congrArg
    (fun L : List (Finset (ℤ × ℤ) × ℤ) => L.map Prod.fst)
    (adaptiveEssentialTrace_reflect_covariance (G := G)
      hR hPR hdomains hheight fuel)
  simpa [adaptiveDomainTrace, essentialDomains, List.map_map,
    Function.comp_def] using hc

/-- The literal height sequence after reflection is the pointwise reflected
height sequence before reflection. -/
lemma adaptiveEssentialTrace_reflect_heights {h h' : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry v)} {parent : EssentialLoopDatum h v}
    {parent' : EssentialLoopDatum h' v} {R : Finset (ℤ × ℤ)} {a : ℤ}
    (hR : ∀ z ∈ R, h' z = 2 * a - h z)
    (hPR : parent.certificate.enclosed ⊆ R)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = 2 * a - parent.height) (fuel : ℕ) :
    (adaptiveEssentialTrace G fuel parent').map (fun δ => δ.height) =
      (adaptiveEssentialTrace G fuel parent).map (fun δ => 2 * a - δ.height) := by
  have hc := congrArg
    (fun L : List (Finset (ℤ × ℤ) × ℤ) => L.map Prod.snd)
    (adaptiveEssentialTrace_reflect_covariance (G := G)
      hR hPR hdomains hheight fuel)
  simpa [List.map_map, Function.comp_def] using hc

/-- Reflection reverses the actual Boolean carried by an exact essential
increment, not just an externally attached random bit. -/
lemma essentialIncrementSign_reflected {h h' : ℤ × ℤ → ℤ}
    {parent child : EssentialLoopDatum h v}
    {parent' child' : EssentialLoopDatum h' v} {a : ℤ}
    (hstep : EssentialLoopStep parent child)
    (hp : parent'.height = 2 * a - parent.height)
    (hc : child'.height = 2 * a - child.height) :
    essentialIncrementSign parent' child' = !essentialIncrementSign parent child := by
  have hd : child'.height - parent'.height = -(child.height - parent.height) := by
    rw [hp, hc]
    ring
  have habs := hstep.1
  have hne : child.height - parent.height ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at habs
    norm_num at habs
  by_cases hpos : 0 < child.height - parent.height
  · have hn : ¬ 0 < child'.height - parent'.height := by omega
    have hp : parent.height < child.height := by omega
    have hp' : ¬ parent'.height < child'.height := by omega
    simp [essentialIncrementSign, hp, hp']
  · have hn : 0 < child'.height - parent'.height := by omega
    have hp : ¬ parent.height < child.height := by omega
    have hp' : parent'.height < child'.height := by omega
    simp [essentialIncrementSign, hp, hp']

end
end SquareIce.RaySpinka

namespace SquareIce.RaySpinka

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Every consecutive pair in the adaptive trace, including the initial
parent, is an exact inward two-unit essential step. -/
lemma adaptiveEssentialTrace_isChain {h : ℤ × ℤ → ℤ}
    (G : Finset (LoopGeometry v)) (fuel : ℕ) (parent : EssentialLoopDatum h v) :
    List.IsChain EssentialLoopStep (parent :: adaptiveEssentialTrace G fuel parent) := by
  induction fuel generalizing parent with
  | zero => simp [adaptiveEssentialTrace]
  | succ fuel ih =>
      cases hnext : outermostEssentialGeometry? G parent with
      | none => simp [adaptiveEssentialTrace_eq_nil_of_none hnext]
      | some γ =>
          rw [adaptiveEssentialTrace_eq_cons hnext]
          apply List.isChain_cons_cons.mpr
          exact ⟨EssentialLoopDatum.ofGeometry_step γ parent
            (outermostEssentialGeometry?_eligible hnext),
            ih (EssentialLoopDatum.ofGeometry γ parent
              (outermostEssentialGeometry?_eligible hnext))⟩

end
end SquareIce.RaySpinka

namespace SquareIce.RaySpinka

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- An explicitly nonempty two-step adaptive prefix supplies the exact input
for scale analysis: both essential transitions and the (generally non-strict)
actual enclosed-dyadic-exponent inequality. -/
lemma adaptiveEssentialTrace_two_step_exponent {h : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry v)} {fuel : ℕ}
    {parent child grandchild : EssentialLoopDatum h v}
    {tail : List (EssentialLoopDatum h v)}
    (htrace : adaptiveEssentialTrace G (fuel + 2) parent = child :: grandchild :: tail) :
    EssentialLoopStep parent child ∧ EssentialLoopStep child grandchild ∧
      enclosedDyadicExponent grandchild.certificate.enclosed v ≤
        enclosedDyadicExponent child.certificate.enclosed v := by
  have hc := adaptiveEssentialTrace_isChain G (fuel + 2) parent
  rw [htrace] at hc
  have hfirst := (List.isChain_cons_cons.mp hc).1
  have hrest := (List.isChain_cons_cons.mp hc).2
  have hsecond := (List.isChain_cons_cons.mp hrest).1
  exact ⟨hfirst, hsecond, enclosedDyadicExponent_mono hsecond.2 v⟩

end
end SquareIce.RaySpinka
