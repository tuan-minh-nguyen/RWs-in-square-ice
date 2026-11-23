import SquareIce.Probability.RaySpinkaAdaptiveEssential

/-!
# Genuine outermost essential domains and the strict-scale gate

This module strengthens `RaySpinkaAdaptiveEssential` in two independent ways.
First, a finite catalogue is domain-exhaustive when every eligible certified
circuit has its enclosed domain represented by an eligible catalogue member.
This is exactly the input needed for the discovered maximum to be the maximum
among *all* eligible certified circuits. Since the domains inside a finite
parent form a finite powerset, choosing one representative per eligible domain
constructs such a finite catalogue noncomputably. It is not an enumeration of
all circuits and carries no additional simplicity or Jordan-curve assertion.

Second, we record the exact equality case for scale loss and give an explicit
pair of strictly nested lattice finsets having the same enclosed dyadic
exponent. Consequently even strict finset inclusion cannot be the missing
reason for a strict scale decrement. Ray--Spinka's required decrement bound
is probabilistic (Corollary 4.8 and equation (4.7)), not a deterministic
consequence of nesting.
-/

open scoped BigOperators
namespace SquareIce.RaySpinka

noncomputable section

local instance outermostScalePropDecidable1 (p : Prop) : Decidable p := Classical.propDecidable p

open LoopGeometry

variable {v : ℤ × ℤ}

/-- A finite discovered family represents every eligible enclosed domain, by
an eligible member with that exact domain. Duplicate circuits with the same
domain are immaterial to the source's outermost-domain selection. -/
def EssentialDomainExhaustive {h : ℤ × ℤ → ℤ}
    (G : Finset (LoopGeometry v)) (parent : EssentialLoopDatum h v) : Prop :=
  ∀ δ : LoopGeometry v, EssentialChildGeometry δ parent →
    ∃ γ, γ ∈ essentialChildren G parent ∧ δ.enclosed = γ.enclosed

/-- Under domain-exhaustivity, the discovered maximum is enclosed around every
eligible certified circuit, not merely around members of the supplied list. -/
lemma outermostEssentialGeometry?_subset_of_domainExhaustive
    {h : ℤ × ℤ → ℤ} {G : Finset (LoopGeometry v)}
    {parent : EssentialLoopDatum h v}
    (hnested : ∀ γ ∈ G, ∀ δ ∈ G,
      γ.enclosed ⊆ δ.enclosed ∨ δ.enclosed ⊆ γ.enclosed)
    (hexhaust : EssentialDomainExhaustive G parent)
    {γ δ : LoopGeometry v}
    (hγ : outermostEssentialGeometry? G parent = some γ)
    (hδ : EssentialChildGeometry δ parent) :
    δ.enclosed ⊆ γ.enclosed := by
  obtain ⟨ε, hε, hdom⟩ := hexhaust δ hδ
  rw [hdom]
  exact outermostEssentialGeometry?_subset hnested hγ hε

/-- Domain-exhaustivity also turns the local no-discovery sentinel into the
literal absence of every eligible certified child. -/
lemma outermostEssentialGeometry?_none_iff_of_domainExhaustive
    {h : ℤ × ℤ → ℤ} {G : Finset (LoopGeometry v)}
    {parent : EssentialLoopDatum h v}
    (hexhaust : EssentialDomainExhaustive G parent) :
    outermostEssentialGeometry? G parent = none ↔
      ∀ δ : LoopGeometry v, ¬ EssentialChildGeometry δ parent := by
  constructor
  · intro hnone δ hδ
    obtain ⟨γ, hγ, _⟩ := hexhaust δ hδ
    have hγ' := mem_essentialChildren.mp hγ
    exact (outermostEssentialGeometry?_none_iff.mp hnone) γ hγ'.1 hγ'.2
  · intro hno
    apply outermostEssentialGeometry?_eq_none
    rintro ⟨γ, hγ⟩
    exact hno γ (mem_essentialChildren.mp hγ).2

/-- Existence of an actual eligible certified circuit with prescribed enclosed
domain. This is the only existential used by the domain catalogue. -/
def EligibleGeometryAtDomain {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (D : Finset (ℤ × ℤ)) : Prop :=
  ∃ γ : LoopGeometry v, EssentialChildGeometry γ parent ∧ γ.enclosed = D

/-- Choose one certified eligible circuit for each eligible domain. No choice
is made when there is no such circuit. -/
noncomputable def essentialGeometryRepresentative? {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (D : Finset (ℤ × ℤ)) :
    Option (LoopGeometry v) :=
  if hD : EligibleGeometryAtDomain parent D then
    some (Classical.choose hD)
  else none

lemma essentialGeometryRepresentative?_mem {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {D : Finset (ℤ × ℤ)}
    {γ : LoopGeometry v}
    (hγ : essentialGeometryRepresentative? parent D = some γ) :
    EssentialChildGeometry γ parent ∧ γ.enclosed = D := by
  unfold essentialGeometryRepresentative? at hγ
  split at hγ
  · rename_i hD
    simp only [Option.some.injEq] at hγ
    subst γ
    exact Classical.choose_spec hD
  · contradiction

@[simp] lemma essentialGeometryRepresentative?_eq_none {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (D : Finset (ℤ × ℤ)) :
    essentialGeometryRepresentative? parent D = none ↔
      ¬ EligibleGeometryAtDomain parent D := by
  by_cases hD : EligibleGeometryAtDomain parent D <;>
    simp [essentialGeometryRepresentative?, hD]

/-- A finite, domain-complete catalogue of actual certified eligible circuits.
Only domains in the parent's powerset need representatives. The catalogue is
complete up to the exact object maximized by outermost selection: its domain. -/
noncomputable def completeEssentialChildren {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) : Finset (LoopGeometry v) :=
  parent.certificate.enclosed.powerset.biUnion fun D =>
    (essentialGeometryRepresentative? parent D).toFinset

lemma mem_completeEssentialChildren {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ : LoopGeometry v} :
    γ ∈ completeEssentialChildren parent ↔
      ∃ D ⊆ parent.certificate.enclosed,
        essentialGeometryRepresentative? parent D = some γ := by
  simp [completeEssentialChildren]

lemma essentialChildGeometry_of_mem_completeEssentialChildren
    {h : ℤ × ℤ → ℤ} {parent : EssentialLoopDatum h v}
    {γ : LoopGeometry v} (hγ : γ ∈ completeEssentialChildren parent) :
    EssentialChildGeometry γ parent := by
  obtain ⟨D, _hD, hrep⟩ := mem_completeEssentialChildren.mp hγ
  exact (essentialGeometryRepresentative?_mem hrep).1

/-- The canonical finite catalogue is genuinely domain-exhaustive for all
certified children. This uses eligibility, not an assertion that every list
of lattice points is a circuit. -/
theorem completeEssentialChildren_domainExhaustive {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) :
    EssentialDomainExhaustive (completeEssentialChildren parent) parent := by
  intro δ hδ
  have hexist : EligibleGeometryAtDomain parent δ.enclosed := ⟨δ, hδ, rfl⟩
  cases hrep : essentialGeometryRepresentative? parent δ.enclosed with
  | none =>
      have hnone := (essentialGeometryRepresentative?_eq_none parent
        δ.enclosed).mp hrep
      exact (hnone hexist).elim
  | some γ =>
      have hspec := essentialGeometryRepresentative?_mem hrep
      refine ⟨γ, mem_essentialChildren.mpr ⟨?_, hspec.1⟩, hspec.2.symm⟩
      exact mem_completeEssentialChildren.mpr ⟨δ.enclosed, hδ.1, hrep⟩

/-- The actual outermost/failure choice among all certified eligible domains. -/
noncomputable def genuineOutermostEssentialGeometry? {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) : Option (LoopGeometry v) :=
  outermostEssentialGeometry? (completeEssentialChildren parent) parent

lemma genuineOutermostEssentialGeometry?_eligible {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ : LoopGeometry v}
    (hγ : genuineOutermostEssentialGeometry? parent = some γ) :
    EssentialChildGeometry γ parent :=
  (outermostEssentialGeometry?_mem hγ).2

/-- Source-strength outermost property: every eligible certified circuit in
the parent is enclosed in the selected domain. -/
theorem genuineOutermostEssentialGeometry?_subset {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v}
    (hnested : ∀ γ ∈ completeEssentialChildren parent,
      ∀ δ ∈ completeEssentialChildren parent,
        γ.enclosed ⊆ δ.enclosed ∨ δ.enclosed ⊆ γ.enclosed)
    {γ δ : LoopGeometry v}
    (hγ : genuineOutermostEssentialGeometry? parent = some γ)
    (hδ : EssentialChildGeometry δ parent) :
    δ.enclosed ⊆ γ.enclosed :=
  outermostEssentialGeometry?_subset_of_domainExhaustive hnested
    (completeEssentialChildren_domainExhaustive parent) hγ hδ

/-- Source-strength stopping rule: failure is exactly absence of an eligible
certified child, rather than merely absence in an arbitrary discovered list. -/
theorem genuineOutermostEssentialGeometry?_none_iff {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) :
    genuineOutermostEssentialGeometry? parent = none ↔
      ∀ δ : LoopGeometry v, ¬ EssentialChildGeometry δ parent :=
  outermostEssentialGeometry?_none_iff_of_domainExhaustive
    (completeEssentialChildren_domainExhaustive parent)

/-- The same geometry cannot be an exact `±2` child of its own recertified
self. Thus any equal-domain consecutive pair would have to use distinct
circuit geometries, not a trivial repetition of the selected representative. -/
lemma not_essentialChildGeometry_ofGeometry_self {h : ℤ × ℤ → ℤ}
    {γ : LoopGeometry v} {parent : EssentialLoopDatum h v}
    (hγ : EssentialChildGeometry γ parent) :
    ¬ EssentialChildGeometry γ (EssentialLoopDatum.ofGeometry γ parent hγ) := by
  intro hself
  have htwo := hself.2.1
  change |circuitHeight γ h - circuitHeight γ h| = 2 at htwo
  norm_num at htwo

/-- Equal enclosed domains are exactly a zero-loss case. -/
lemma dyadicRadiusDecrement_of_eq {D E : Finset (ℤ × ℤ)} (hDE : D = E)
    (w : ℤ × ℤ) : dyadicRadiusDecrement D E w = 0 := by
  cases hDE
  simp [dyadicRadiusDecrement]

/-- Under inward nesting, zero decrement is equivalent to equality of the two
actual exponents. -/
lemma dyadicRadiusDecrement_eq_zero_iff {D E : Finset (ℤ × ℤ)}
    (hDE : D ⊆ E) (w : ℤ × ℤ) :
    dyadicRadiusDecrement E D w = 0 ↔
      enclosedDyadicExponent D w = enclosedDyadicExponent E w := by
  have hmono := enclosedDyadicExponent_mono hDE w
  unfold dyadicRadiusDecrement
  omega

/-- In an actual adaptive two-step prefix, identical parent/child and
child/grandchild domains force zero total scale loss. -/
lemma adaptiveEssentialTrace_two_step_zero_loss_of_equal_domains
    {h : ℤ × ℤ → ℤ} {G : Finset (LoopGeometry v)} {fuel : ℕ}
    {parent child grandchild : EssentialLoopDatum h v}
    {tail : List (EssentialLoopDatum h v)}
    (htrace : adaptiveEssentialTrace G (fuel + 2) parent =
      child :: grandchild :: tail)
    (hpc : child.certificate.enclosed = parent.certificate.enclosed)
    (hcg : grandchild.certificate.enclosed = child.certificate.enclosed) :
    EssentialLoopStep parent child ∧ EssentialLoopStep child grandchild ∧
    enclosedDyadicExponent grandchild.certificate.enclosed v =
      enclosedDyadicExponent parent.certificate.enclosed v ∧
    dyadicRadiusDecrement parent.certificate.enclosed
      grandchild.certificate.enclosed v = 0 := by
  obtain ⟨hfirst, hsecond, _⟩ := adaptiveEssentialTrace_two_step_exponent htrace
  have hexp : enclosedDyadicExponent grandchild.certificate.enclosed v =
      enclosedDyadicExponent parent.certificate.enclosed v := by
    rw [hcg, hpc]
  exact ⟨hfirst, hsecond, hexp, by unfold dyadicRadiusDecrement; omega⟩

/-- The radius-one box used in the strict-nesting counterexample. -/
def strictScaleBase : Finset (ℤ × ℤ) := vertexBox 0 (2 ^ 0)

/-- Add one remote point, leaving every larger centered dyadic box outside. -/
def strictScaleExtension : Finset (ℤ × ℤ) :=
  insert ((100, 100) : ℤ × ℤ) strictScaleBase

lemma strictScaleBase_exponent :
    enclosedDyadicExponent strictScaleBase 0 = 0 := by
  simpa [strictScaleBase] using
    (enclosedDyadicExponent_vertexBox_pow (0 : ℤ × ℤ) 0)

/-- The extension is strictly larger as a finset. -/
lemma strictScaleBase_ssubset_extension :
    strictScaleBase ⊂ strictScaleExtension := by
  apply Finset.ssubset_insert
  norm_num [strictScaleBase, vertexBox, Finset.mem_product, Finset.mem_Icc]

/-- The remote point does not change the enclosed dyadic exponent: the point
`(-2,0)` obstructs every dyadic box of positive exponent. -/
lemma strictScaleExtension_exponent :
    enclosedDyadicExponent strictScaleExtension 0 = 0 := by
  unfold enclosedDyadicExponent
  apply Nat.findGreatest_eq_zero_iff.mpr
  intro n hn _hncard hsub
  have hp : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hpZ : (2 : ℤ) ≤ (2 : ℤ) ^ n := by exact_mod_cast hp
  have hz : ((-2, 0) : ℤ × ℤ) ∈ vertexBox 0 (2 ^ n) := by
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
    norm_num [Nat.cast_pow]
    omega
  have hz' := hsub hz
  simp only [strictScaleExtension, Finset.mem_insert] at hz'
  rcases hz' with hremote | hbase
  · norm_num at hremote
  · norm_num [strictScaleBase, vertexBox, Finset.mem_product,
      Finset.mem_Icc] at hbase

/-- Explicit obstruction: strict nesting alone gives no strict scale loss. -/
theorem strict_nesting_with_zero_dyadic_loss :
    strictScaleBase ⊂ strictScaleExtension ∧
    enclosedDyadicExponent strictScaleBase 0 =
      enclosedDyadicExponent strictScaleExtension 0 ∧
    dyadicRadiusDecrement strictScaleExtension strictScaleBase 0 = 0 := by
  refine ⟨strictScaleBase_ssubset_extension, ?_, ?_⟩
  · rw [strictScaleBase_exponent, strictScaleExtension_exponent]
  · apply (dyadicRadiusDecrement_eq_zero_iff
      strictScaleBase_ssubset_extension.subset 0).mpr
    rw [strictScaleBase_exponent, strictScaleExtension_exponent]

end
end SquareIce.RaySpinka
