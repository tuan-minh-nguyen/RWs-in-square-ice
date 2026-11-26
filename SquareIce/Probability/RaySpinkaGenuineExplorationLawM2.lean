import SquareIce.Probability.RaySpinkaGenuineTrace
import SquareIce.Probability.RaySpinkaActualReflection
import SquareIce.Probability.RaySpinkaEnvelopeMax
import SquareIce.Probability.RaySpinkaFinitePlanarBridge
import SquareIce.Probability.RaySpinkaFiniteHeight

/-!
# Uniform interior laws for genuine essential-loop exploration

This module treats the conditional experiment inside an already discovered
essential loop.  Its sample points are height functions on precisely the
loop's enclosed finite domain, with the actual integer loop height fixed on
the whole circuit.  The finite planar bridge supplies finiteness through the
anchored height/colouring dictionary.  Reflection about that level is an
involution of the complete extension space and preserves its normalized
uniform PMF.

The later sections transport the fresh domain-complete outermost selector.
The simple-diagonal-loop envelope and same-domain height uniqueness facts are
kept as explicit deterministic inputs: the repository's more general
`CertifiedLevelLoop` does not prove them.  No RSW estimate or full infinite
volume statement is made here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.GenuineExplorationLawM2

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open LoopGeometry

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Height extensions of a loop interior, anchored at `a`, with the literal
integer level `H` fixed at every vertex of the loop circuit. -/
def InteriorExtension (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) :=
  {h : AnchoredHeight (γ.enclosed : Set (ℤ × ℤ)) a H //
    ∀ z : (γ.enclosed : Set (ℤ × ℤ)), z.1 ∈ γ.circuit → h.1 z = H}

/-- Finiteness is inherited from the anchored planar height/colouring
correspondence; no bounded range or finite configuration is substituted for
the actual height carrier. -/
@[instance_reducible] noncomputable def interiorExtensionFintype (γ : LoopGeometry v)
    (hγ : IsFiniteSimplyConnected (γ.enclosed : Set (ℤ × ℤ)))
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) :
    Fintype (InteriorExtension γ a H) := by
  letI : Fintype (γ.enclosed : Set (ℤ × ℤ)) := hγ.1.fintype
  letI : Fintype (AnchoredColoringAtCast (γ.enclosed : Set (ℤ × ℤ)) a H) :=
    Subtype.fintype _
  letI : Fintype (AnchoredHeight (γ.enclosed : Set (ℤ × ℤ)) a H) :=
    Fintype.ofEquiv _ (anchoredHeightColoringEquiv hγ.2.1.preconnected a H
      (fun c hc _ha => colorCurlFreeOn_of_isFiniteSimplyConnected hγ c hc)).symm
  exact Subtype.fintype _

/-- An alternating unit-step witness.  On a source even-sublattice circuit it
has the same even height `H` at every circuit vertex. -/
def alternatingInteriorExtension (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ)
    (ha : EvenVertex a.1)
    (hcircuit : ∀ z ∈ γ.circuit, EvenVertex z) : InteriorExtension γ a H := by
  let h : (↥(γ.enclosed : Set (ℤ × ℤ)) → ℤ) :=
    fun z => H + FiniteHeight.height01 z.1
  have hh : IsHeightOn (γ.enclosed : Set (ℤ × ℤ)) h := by
    intro z w hzw
    have hbase := (isHeight_iff_adjacent FiniteHeight.height01).mp
      FiniteHeight.height01_isHeight z.1 w.1 hzw
    change |(H + FiniteHeight.height01 z.1) -
      (H + FiniteHeight.height01 w.1)| = 1
    rw [show (H + FiniteHeight.height01 z.1) -
      (H + FiniteHeight.height01 w.1) =
        FiniteHeight.height01 z.1 - FiniteHeight.height01 w.1 by ring]
    exact hbase
  have hval : ∀ z : (γ.enclosed : Set (ℤ × ℤ)), EvenVertex z.1 → h z = H := by
    intro z hz
    simp [h, FiniteHeight.height01, hz]
  exact ⟨⟨h, hh, hval a ha⟩, fun z hz => hval z (hcircuit z.1 hz)⟩

/-- Normalized uniform law on all admissible interior height extensions. -/
noncomputable def interiorUniformLaw (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ)
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)] :
    PMF (InteriorExtension γ a H) := PMF.uniformOfFintype _

/-- Reflection about the actual loop height on the complete interior. -/
def reflectInteriorHeight (H : ℤ) {D : Set (ℤ × ℤ)} (h : D → ℤ) : D → ℤ :=
  fun z => 2 * H - h z

lemma isHeightOn_reflectInteriorHeight {D : Set (ℤ × ℤ)} (H : ℤ)
    {h : D → ℤ} (hh : IsHeightOn D h) :
    IsHeightOn D (reflectInteriorHeight H h) := by
  intro z w hzw
  change |(2 * H - h z) - (2 * H - h w)| = 1
  rw [show (2 * H - h z) - (2 * H - h w) = -(h z - h w) by ring,
    abs_neg]
  exact hh hzw

/-- The reflection as a function on the exact interior extension carrier. -/
def interiorReflection (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ)
    (h : InteriorExtension γ a H) : InteriorExtension γ a H := by
  refine ⟨⟨reflectInteriorHeight H h.1.1,
    isHeightOn_reflectInteriorHeight H h.1.2.1, ?_⟩, ?_⟩
  · change 2 * H - h.1.1 a = H
    rw [h.1.2.2]
    ring
  · intro z hz
    change 2 * H - h.1.1 z = H
    rw [h.2 z hz]
    ring

lemma interiorReflection_involution (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ)
    (h : InteriorExtension γ a H) :
    interiorReflection γ a H (interiorReflection γ a H h) = h := by
  apply Subtype.ext
  apply Subtype.ext
  funext z
  change 2 * H - (2 * H - h.1.1 z) = h.1.1 z
  ring

/-- The full-space reflection, packaged as an equivalence. -/
def interiorReflectionEquiv (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) :
    InteriorExtension γ a H ≃ InteriorExtension γ a H where
  toFun := interiorReflection γ a H
  invFun := interiorReflection γ a H
  left_inv := interiorReflection_involution γ a H
  right_inv := interiorReflection_involution γ a H

/-- The normalized uniform interior height law is exactly reflection
invariant, not merely symmetric in one observable. -/
theorem interiorUniformLaw_map_reflection (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (_ha : a.1 ∈ γ.circuit) (H : ℤ)
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)] :
    (interiorUniformLaw γ a H).map (interiorReflectionEquiv γ a H) =
      interiorUniformLaw γ a H := by
  classical
  apply PMF.ext
  intro b
  rw [PMF.map_apply, tsum_eq_single ((interiorReflectionEquiv γ a H).symm b)]
  · simp [interiorUniformLaw]
  · intro h hh
    have hne : b ≠ interiorReflectionEquiv γ a H h := by
      intro heq
      apply hh
      apply (interiorReflectionEquiv γ a H).injective
      simpa using heq.symm
    simp [hne]

/-- Extend an interior function by a common ambient zero.  Eligibility below
only evaluates circuits contained in the loop interior, so this invisible
ambient value does not alter the finite experiment. -/
def extendInterior (γ : LoopGeometry v)
    (h : (↥(γ.enclosed : Set (ℤ × ℤ)) → ℤ)) (z : ℤ × ℤ) : ℤ :=
  if hz : z ∈ γ.enclosed then h ⟨z, hz⟩ else 0

/-- Ambient height associated to an interior extension. -/
def extendedHeight (γ : LoopGeometry v) {a : (γ.enclosed : Set (ℤ × ℤ))}
    {H : ℤ} (h : InteriorExtension γ a H) : ℤ × ℤ → ℤ :=
  extendInterior γ h.1.1

@[simp] lemma extendInterior_of_mem (γ : LoopGeometry v)
    (h : (↥(γ.enclosed : Set (ℤ × ℤ)) → ℤ)) {z : ℤ × ℤ}
    (hz : z ∈ γ.enclosed) : extendInterior γ h z = h ⟨z, hz⟩ := by
  simp [extendInterior, hz]

@[simp] lemma extendInterior_of_not_mem (γ : LoopGeometry v)
    (h : (↥(γ.enclosed : Set (ℤ × ℤ)) → ℤ)) {z : ℤ × ℤ}
    (hz : z ∉ γ.enclosed) : extendInterior γ h z = 0 := by
  simp [extendInterior, hz]

lemma extendInterior_reflection (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ)
    (h : InteriorExtension γ a H) :
    extendedHeight γ (interiorReflection γ a H h) =
      reflectHeightWithin γ.enclosed H (extendedHeight γ h) := by
  funext z
  by_cases hz : z ∈ γ.enclosed
  · simp [extendedHeight, extendInterior, reflectHeightWithin, hz,
      interiorReflection, reflectInteriorHeight]
  · simp [extendedHeight, extendInterior, reflectHeightWithin, hz]

/-- The current loop recertified at the actual extension height. -/
def interiorRoot (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (h : InteriorExtension γ a H) : EssentialLoopDatum (extendedHeight γ h) v where
  certificate := γ.recertify _ (by
    intro z hz
    have hzD : z ∈ γ.enclosed := γ.circuit_subset z hz
    have hlevel := h.2 ⟨z, hzD⟩ hz
    change (extendedHeight γ h z) % 2 = 0
    simpa [extendedHeight, extendInterior, hzD, hlevel] using hH)
  height := H
  exact_level := by
    intro z hz
    have hzD : z ∈ γ.enclosed := γ.circuit_subset z hz
    change extendedHeight γ h z = H
    simpa [extendedHeight, extendInterior, hzD] using h.2 ⟨z, hzD⟩ hz

@[simp] lemma interiorRoot_height (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (h : InteriorExtension γ a H) : (interiorRoot γ a H hH h).height = H := rfl

@[simp] lemma interiorRoot_enclosed (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (h : InteriorExtension γ a H) :
    (interiorRoot γ a H hH h).certificate.enclosed = γ.enclosed := rfl

/-- The unseen first essential increment, `none` exactly when the genuine
exploration stops. -/
def firstEssentialSign? (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (h : InteriorExtension γ a H) : Option Bool :=
  match genuineEssentialTrace 1 (interiorRoot γ a H hH h) with
  | [] => none
  | child :: _ => some (essentialIncrementSign (interiorRoot γ a H hH h) child)

/-- The complete first-step geometry actually revealed by exploration. -/
def firstEssentialDomainTrace (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (h : InteriorExtension γ a H) : List (Finset (ℤ × ℤ)) :=
  genuineDomainTrace 1 (interiorRoot γ a H hH h)

end
end SquareIce.RaySpinka.GenuineExplorationLawM2

namespace SquareIce.RaySpinka.GenuineExplorationLawM2

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {v : ℤ × ℤ}

/-- Ray--Spinka's simple diagonal loops have a common eligible envelope.
The broader repository certificate is intentionally not claimed to imply it. -/
def EssentialChildEnvelope {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) : Prop :=
  ∀ γ δ : LoopGeometry v,
    EssentialChildGeometry γ parent → EssentialChildGeometry δ parent →
      ∃ ε : LoopGeometry v, EssentialChildGeometry ε parent ∧
        γ.enclosed ∪ δ.enclosed ⊆ ε.enclosed

/-- Two eligible representatives of one enclosed domain have the same actual
height.  For source simple diagonal loops this is deterministic geometry. -/
def EssentialChildHeightUnique {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) : Prop :=
  ∀ γ δ : LoopGeometry v,
    EssentialChildGeometry γ parent → EssentialChildGeometry δ parent →
      γ.enclosed = δ.enclosed →
        circuitHeight γ h = circuitHeight δ h

/-- The deterministic one-child geometry demanded at every sample of the
actual uniform interior experiment. -/
def InteriorTraceGeometry (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) : Prop :=
  ∀ h : InteriorExtension γ a H,
    EssentialChildEnvelope (interiorRoot γ a H hH h) ∧
      EssentialChildHeightUnique (interiorRoot γ a H hH h)

/-- Reflection preserves absence of every eligible child in the fresh
domain-complete catalogue. -/
lemma genuineOutermost_reflected_none_iff {h h' : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    {R : Finset (ℤ × ℤ)} {a : ℤ}
    (hR : ∀ z ∈ R, h' z = 2 * a - h z)
    (hPR : parent.certificate.enclosed ⊆ R)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = 2 * a - parent.height) :
    genuineOutermostEssentialGeometry? parent' = none ↔
      genuineOutermostEssentialGeometry? parent = none := by
  have hreflect (η : LoopGeometry v) :
      EssentialChildGeometry η parent' ↔ EssentialChildGeometry η parent :=
    essentialChildGeometry_reflected_iff hR hPR hdomains hheight
  rw [genuineOutermostEssentialGeometry?_none_iff,
    genuineOutermostEssentialGeometry?_none_iff]
  constructor
  · intro hnone γ hγ
    exact hnone γ ((hreflect γ).mpr hγ)
  · intro hnone γ hγ'
    exact hnone γ ((hreflect γ).mp hγ')

/-- Reflection identifies the literally selected outermost domains, despite
independent representative choices in the two fresh catalogues. -/
lemma genuineOutermost_reflected_enclosed {h h' : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    {R : Finset (ℤ × ℤ)} {a : ℤ} {γ δ : LoopGeometry v}
    (hR : ∀ z ∈ R, h' z = 2 * a - h z)
    (hPR : parent.certificate.enclosed ⊆ R)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = 2 * a - parent.height)
    (henvelope : EssentialChildEnvelope parent)
    (hγ : genuineOutermostEssentialGeometry? parent = some γ)
    (hδ : genuineOutermostEssentialGeometry? parent' = some δ) :
    δ.enclosed = γ.enclosed := by
  have hreflect (η : LoopGeometry v) :
      EssentialChildGeometry η parent' ↔ EssentialChildGeometry η parent :=
    essentialChildGeometry_reflected_iff hR hPR hdomains hheight
  have hγeligible := genuineOutermostEssentialGeometry?_eligible hγ
  have hδeligible' := genuineOutermostEssentialGeometry?_eligible hδ
  have hδeligible : EssentialChildGeometry δ parent := (hreflect δ).mp hδeligible'
  have henvelope' : EssentialChildEnvelope parent' := by
    intro ε ζ hε' hζ'
    obtain ⟨η, hη, hcontain⟩ := henvelope ε ζ
      ((hreflect ε).mp hε') ((hreflect ζ).mp hζ')
    exact ⟨η, (hreflect η).mpr hη, hcontain⟩
  have hδγ : δ.enclosed ⊆ γ.enclosed :=
    genuineOutermostEssentialGeometry?_subset_of_envelopes
      (parent := parent) henvelope hγ hδeligible
  have hγδ : γ.enclosed ⊆ δ.enclosed :=
    genuineOutermostEssentialGeometry?_subset_of_envelopes
      (parent := parent') henvelope' hδ ((hreflect γ).mpr hγeligible)
  exact Finset.Subset.antisymm hδγ hγδ

/-- Exact one-step covariance of the genuine selector, including its stopping
position and selected integer height. -/
lemma genuineEssentialTrace_one_reflect_covariance {h h' : ℤ × ℤ → ℤ}
    {R : Finset (ℤ × ℤ)} {a : ℤ}
    (hR : ∀ z ∈ R, h' z = 2 * a - h z)
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    (hPR : parent.certificate.enclosed ⊆ R)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = 2 * a - parent.height)
    (henvelope : EssentialChildEnvelope parent)
    (hunique : EssentialChildHeightUnique parent) :
    (genuineEssentialTrace 1 parent').map
        (fun δ => (δ.certificate.enclosed, δ.height)) =
      (genuineEssentialTrace 1 parent).map
        (fun δ => (δ.certificate.enclosed, 2 * a - δ.height)) := by
  have hreflect (η : LoopGeometry v) :
      EssentialChildGeometry η parent' ↔ EssentialChildGeometry η parent :=
    essentialChildGeometry_reflected_iff hR hPR hdomains hheight
  cases hnext : genuineOutermostEssentialGeometry? parent with
  | none =>
      have hnext' : genuineOutermostEssentialGeometry? parent' = none :=
        (genuineOutermost_reflected_none_iff hR hPR hdomains hheight).mpr hnext
      rw [genuineEssentialTrace_eq_nil_of_none hnext,
        genuineEssentialTrace_eq_nil_of_none hnext']
      rfl
  | some γ =>
      cases hnext' : genuineOutermostEssentialGeometry? parent' with
      | none =>
          have hnone : genuineOutermostEssentialGeometry? parent = none :=
            (genuineOutermost_reflected_none_iff hR hPR hdomains hheight).mp hnext'
          rw [hnext] at hnone
          contradiction
      | some δ =>
          have hγeligible := genuineOutermostEssentialGeometry?_eligible hnext
          have hδeligible' := genuineOutermostEssentialGeometry?_eligible hnext'
          have hδeligible : EssentialChildGeometry δ parent :=
            (hreflect δ).mp hδeligible'
          have hgd : δ.enclosed = γ.enclosed :=
            genuineOutermost_reflected_enclosed hR hPR hdomains hheight
              henvelope hnext hnext'
          have hδR : δ.enclosed ⊆ R := hδeligible.1.trans hPR
          have hcδ : circuitHeight δ h' = 2 * a - circuitHeight δ h :=
            circuitHeight_reflected hδR hR
          have hcδγ : circuitHeight δ h = circuitHeight γ h :=
            hunique δ γ hδeligible hγeligible hgd
          rw [genuineEssentialTrace_eq_cons (fuel := 0) hnext,
            genuineEssentialTrace_eq_cons (fuel := 0) hnext']
          simp only [genuineEssentialTrace_zero, List.map_cons, List.map_nil,
            List.cons.injEq]
          refine ⟨Prod.ext hgd ?_, trivial⟩
          change circuitHeight δ h' = 2 * a - circuitHeight γ h
          rw [hcδ, hcδγ]

/-- The actual uniform-interior reflection fixes the first-step domain history. -/
lemma firstEssentialDomainTrace_reflected (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (hgeom : InteriorTraceGeometry γ a H hH)
    (h : InteriorExtension γ a H) :
    firstEssentialDomainTrace γ a H hH (interiorReflection γ a H h) =
      firstEssentialDomainTrace γ a H hH h := by
  have hR : ∀ z ∈ γ.enclosed,
      extendedHeight γ (interiorReflection γ a H h) z =
        2 * H - extendedHeight γ h z := by
    intro z hz
    rw [congrFun (extendInterior_reflection γ a H h) z,
      reflectHeightWithin_of_mem hz]
  have hheight : (interiorRoot γ a H hH (interiorReflection γ a H h)).height =
      2 * H - (interiorRoot γ a H hH h).height := by
    simp only [interiorRoot_height]
    ring
  have hc := congrArg
    (fun L : List (Finset (ℤ × ℤ) × ℤ) => L.map Prod.fst)
    (genuineEssentialTrace_one_reflect_covariance hR
      (parent := interiorRoot γ a H hH h)
      (parent' := interiorRoot γ a H hH (interiorReflection γ a H h))
      (R := γ.enclosed) (a := H) subset_rfl rfl hheight
      (hgeom h).1 (hgeom h).2)
  simpa [firstEssentialDomainTrace, genuineDomainTrace, essentialDomains,
    List.map_map, Function.comp_def] using hc

/-- The actual increment sign is reversed, while `none` (global stopping) is
preserved. -/
theorem firstEssentialSign?_reflected (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (hgeom : InteriorTraceGeometry γ a H hH)
    (h : InteriorExtension γ a H) :
    firstEssentialSign? γ a H hH (interiorReflection γ a H h) =
      (firstEssentialSign? γ a H hH h).map not := by
  let parent := interiorRoot γ a H hH h
  let parent' := interiorRoot γ a H hH (interiorReflection γ a H h)
  have hR : ∀ z ∈ γ.enclosed, extendedHeight γ (interiorReflection γ a H h) z =
      2 * H - extendedHeight γ h z := by
    intro z hz
    rw [congrFun (extendInterior_reflection γ a H h) z,
      reflectHeightWithin_of_mem hz]
  have hheight : parent'.height = 2 * H - parent.height := by
    simp only [parent, parent', interiorRoot_height]
    ring
  have hcov := genuineEssentialTrace_one_reflect_covariance hR
    (parent := parent) (parent' := parent') (R := γ.enclosed) (a := H)
    subset_rfl rfl hheight (hgeom h).1 (hgeom h).2
  cases ht : genuineEssentialTrace 1 parent with
  | nil =>
      have ht' : genuineEssentialTrace 1 parent' = [] := by
        rw [ht] at hcov
        simpa using hcov.symm
      simp [firstEssentialSign?, parent, parent', ht, ht']
  | cons child tail =>
      cases ht' : genuineEssentialTrace 1 parent' with
      | nil =>
          rw [ht, ht'] at hcov
          simp at hcov
      | cons child' tail' =>
          rw [ht, ht'] at hcov
          simp only [List.map_cons, List.cons.injEq] at hcov
          have hstep : EssentialLoopStep parent child := by
            have hs := genuineEssentialTrace_spec 1 parent
            rw [ht] at hs
            exact hs.2.2
          have hchildheight : child'.height = 2 * H - child.height :=
            congrArg Prod.snd hcov.1
          have hsign : essentialIncrementSign parent' child' =
              !essentialIncrementSign parent child :=
            essentialIncrementSign_reflected hstep hheight hchildheight
          simp [firstEssentialSign?, parent, parent', ht, ht', hsign]

/-- The literal nonterminal fibre: an actual first essential child exists. -/
def NonterminalExtension (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) :=
  {h : InteriorExtension γ a H //
    (firstEssentialSign? γ a H hH h).isSome = true}

@[instance_reducible] noncomputable def nonterminalExtensionFintype (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    [Fintype (InteriorExtension γ a H)] : Fintype (NonterminalExtension γ a H hH) :=
  Subtype.fintype _

/-- Uniform law conditional on the genuine exploration not stopping. -/
noncomputable def nonterminalUniformLaw (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    [Fintype (NonterminalExtension γ a H hH)]
    [Nonempty (NonterminalExtension γ a H hH)] : PMF (NonterminalExtension γ a H hH) :=
  PMF.uniformOfFintype _

/-- Reflection preserves the nonterminal fibre. -/
def nonterminalReflection (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (hgeom : InteriorTraceGeometry γ a H hH)
    (h : NonterminalExtension γ a H hH) : NonterminalExtension γ a H hH := by
  refine ⟨interiorReflection γ a H h.1, ?_⟩
  rw [firstEssentialSign?_reflected γ a H hH hgeom]
  simpa using h.2

lemma nonterminalReflection_involution (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (hgeom : InteriorTraceGeometry γ a H hH)
    (h : NonterminalExtension γ a H hH) :
    nonterminalReflection γ a H hH hgeom
      (nonterminalReflection γ a H hH hgeom h) = h := by
  apply Subtype.ext
  exact interiorReflection_involution γ a H h.1

/-- The involution on precisely the fibre whose law is conditioned below. -/
def nonterminalReflectionEquiv (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (hgeom : InteriorTraceGeometry γ a H hH) :
    NonterminalExtension γ a H hH ≃ NonterminalExtension γ a H hH where
  toFun := nonterminalReflection γ a H hH hgeom
  invFun := nonterminalReflection γ a H hH hgeom
  left_inv := nonterminalReflection_involution γ a H hH hgeom
  right_inv := nonterminalReflection_involution γ a H hH hgeom

/-- The Boolean increment on the nonterminal fibre. -/
def nonterminalSign (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (h : NonterminalExtension γ a H hH) : Bool :=
  (firstEssentialSign? γ a H hH h.1).get h.2

lemma nonterminalSign_reflected (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (hgeom : InteriorTraceGeometry γ a H hH)
    (h : NonterminalExtension γ a H hH) :
    nonterminalSign γ a H hH (nonterminalReflection γ a H hH hgeom h) =
      !nonterminalSign γ a H hH h := by
  change (firstEssentialSign? γ a H hH (interiorReflection γ a H h.1)).get _ =
    !(firstEssentialSign? γ a H hH h.1).get h.2
  simp only [firstEssentialSign?_reflected γ a H hH hgeom, Option.get_map]

/-- Conditional on a genuine child existing, its actual `+2` sign has exact
uniform-fibre expectation `1/2`. -/
theorem nonterminal_positive_sign_probability (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (_ha : a.1 ∈ γ.circuit) (H : ℤ) (hH : H % 2 = 0)
    (hgeom : InteriorTraceGeometry γ a H hH)
    [Fintype (NonterminalExtension γ a H hH)]
    [Nonempty (NonterminalExtension γ a H hH)] :
    (𝔼 h : NonterminalExtension γ a H hH,
      if nonterminalSign γ a H hH h then (1 : ℝ) else 0) = 1 / 2 := by
  exact fair_sign_average_true (nonterminalSign γ a H hH)
    (nonterminalReflectionEquiv γ a H hH hgeom)
    (nonterminalSign_reflected γ a H hH hgeom)

/-- More generally every real functional of the actual sign has the fair
conditional average. -/
theorem nonterminal_sign_average (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (_ha : a.1 ∈ γ.circuit) (H : ℤ) (hH : H % 2 = 0)
    (hgeom : InteriorTraceGeometry γ a H hH)
    [Fintype (NonterminalExtension γ a H hH)]
    [Nonempty (NonterminalExtension γ a H hH)] (F : Bool → ℝ) :
    (𝔼 h : NonterminalExtension γ a H hH,
      F (nonterminalSign γ a H hH h)) = (F false + F true) / 2 := by
  exact fair_sign_average (nonterminalSign γ a H hH)
    (nonterminalReflectionEquiv γ a H hH hgeom)
    (nonterminalSign_reflected γ a H hH hgeom) F

end
end SquareIce.RaySpinka.GenuineExplorationLawM2

namespace SquareIce.RaySpinka.GenuineExplorationLawM2

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {v : ℤ × ℤ}

/-- Injectivity of the anchored residue map needs graph connectedness only;
no planar or exterior hypothesis is used. -/
lemma heightModThree_injective_of_preconnected {D : Set (ℤ × ℤ)}
    (hconn : (latticeGraph.induce D).Preconnected) (a : D) (H : ℤ) :
    Function.Injective (heightModThree D a H) := by
  intro h₁ h₂ heq
  apply Subtype.ext
  apply heightOn_ext_of_mod_three hconn
    (heightOn_isProperColoringOn h₁.2.1) h₁.2.1 h₂.2.1
    (fun _ => rfl) _ a (h₁.2.2.trans h₂.2.2.symm)
  have heq' := congrArg Subtype.val heq
  exact fun z => (congrFun heq' z).symm

/-- A finite connected interior already suffices for finiteness of its height
extension space. -/
@[instance_reducible] noncomputable def interiorExtensionFintypeOfPreconnected (γ : LoopGeometry v)
    (hfin : (γ.enclosed : Set (ℤ × ℤ)).Finite)
    (hconn : (latticeGraph.induce (γ.enclosed : Set (ℤ × ℤ))).Preconnected)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) : Fintype (InteriorExtension γ a H) := by
  letI : Fintype (γ.enclosed : Set (ℤ × ℤ)) := hfin.fintype
  letI : Fintype (AnchoredColoringAtCast (γ.enclosed : Set (ℤ × ℤ)) a H) :=
    Subtype.fintype _
  letI : Finite (AnchoredHeight (γ.enclosed : Set (ℤ × ℤ)) a H) :=
    Finite.of_injective (heightModThree (γ.enclosed : Set (ℤ × ℤ)) a H)
      (heightModThree_injective_of_preconnected hconn a H)
  letI : Fintype (AnchoredHeight (γ.enclosed : Set (ℤ × ℤ)) a H) :=
    Fintype.ofFinite _
  exact Subtype.fintype _

/-- The nonterminal reflection preserves the actual normalized conditional law. -/
theorem nonterminalUniformLaw_map_reflection (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (_ha : a.1 ∈ γ.circuit) (H : ℤ) (hH : H % 2 = 0)
    (hgeom : InteriorTraceGeometry γ a H hH)
    [Fintype (NonterminalExtension γ a H hH)]
    [Nonempty (NonterminalExtension γ a H hH)] :
    (nonterminalUniformLaw γ a H hH).map
      (nonterminalReflectionEquiv γ a H hH hgeom) = nonterminalUniformLaw γ a H hH := by
  classical
  apply PMF.ext
  intro b
  rw [PMF.map_apply,
    tsum_eq_single ((nonterminalReflectionEquiv γ a H hH hgeom).symm b)]
  · simp [nonterminalUniformLaw]
  · intro h hh
    have hne : b ≠ nonterminalReflectionEquiv γ a H hH hgeom h := by
      intro heq
      apply hh
      apply (nonterminalReflectionEquiv γ a H hH hgeom).injective
      simpa using heq.symm
    simp [hne]

/-- The fair average as an expectation of the actual normalized PMF. -/
theorem nonterminalUniformLaw_sign_average (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (_ha : a.1 ∈ γ.circuit) (H : ℤ) (hH : H % 2 = 0)
    (hgeom : InteriorTraceGeometry γ a H hH)
    [Fintype (NonterminalExtension γ a H hH)]
    [Nonempty (NonterminalExtension γ a H hH)] (F : Bool → ℝ) :
    Coupling.expect (nonterminalUniformLaw γ a H hH)
      (fun h => F (nonterminalSign γ a H hH h)) = (F false + F true) / 2 := by
  rw [nonterminalUniformLaw, expect_uniformOfFintype]
  exact nonterminal_sign_average γ a _ha H hH hgeom F

/-- The actual nested history revealed in the first genuine exploration step. -/
def nonterminalHistory (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (h : NonterminalExtension γ a H hH) : EssentialHistory B where
  domains := firstEssentialDomainTrace γ a H hH h.1
  nested := genuineDomainTrace_nested 1 (interiorRoot γ a H hH h.1)

lemma nonterminalHistory_reflected (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (hgeom : InteriorTraceGeometry γ a H hH)
    (h : NonterminalExtension γ a H hH) :
    nonterminalHistory B γ a H hH (nonterminalReflection γ a H hH hgeom h) =
      nonterminalHistory B γ a H hH h := by
  apply EssentialHistory.ext
  exact firstEssentialDomainTrace_reflected γ a H hH hgeom h.1

/-- Unnormalized reflection-pairing identity for the complete history and
actual essential sign. -/
theorem nonterminal_sum_history_mul_sign (B : Finset (ℤ × ℤ))
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ))) (_ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (hgeom : InteriorTraceGeometry γ a H hH)
    [Fintype (NonterminalExtension γ a H hH)]
    [Nonempty (NonterminalExtension γ a H hH)]
    (G : EssentialHistory B → ℝ) (F : Bool → ℝ) :
    (∑ h : NonterminalExtension γ a H hH,
      G (nonterminalHistory B γ a H hH h) * F (nonterminalSign γ a H hH h)) =
      ((F false + F true) / 2) *
        ∑ h : NonterminalExtension γ a H hH,
          G (nonterminalHistory B γ a H hH h) := by
  let A := ∑ h : NonterminalExtension γ a H hH,
    G (nonterminalHistory B γ a H hH h) * F (nonterminalSign γ a H hH h)
  let A' := ∑ h : NonterminalExtension γ a H hH,
    G (nonterminalHistory B γ a H hH h) * F (!nonterminalSign γ a H hH h)
  have hAA' : A = A' := by
    have hsum := Fintype.sum_equiv (nonterminalReflectionEquiv γ a H hH hgeom)
      (fun h : NonterminalExtension γ a H hH =>
        G (nonterminalHistory B γ a H hH
          (nonterminalReflection γ a H hH hgeom h)) *
          F (nonterminalSign γ a H hH
            (nonterminalReflection γ a H hH hgeom h)))
      (fun h : NonterminalExtension γ a H hH =>
        G (nonterminalHistory B γ a H hH h) * F (nonterminalSign γ a H hH h))
      (fun _ => rfl)
    simp only [nonterminalHistory_reflected, nonterminalSign_reflected] at hsum
    exact hsum.symm
  have hpoint (b : Bool) : F b + F (!b) = F false + F true := by
    cases b <;> simp [add_comm]
  have hadd : A + A' = (F false + F true) *
      ∑ h : NonterminalExtension γ a H hH,
        G (nonterminalHistory B γ a H hH h) := by
    dsimp [A, A']
    rw [← Finset.sum_add_distrib]
    calc
      (∑ h : NonterminalExtension γ a H hH,
          (G (nonterminalHistory B γ a H hH h) * F (nonterminalSign γ a H hH h) +
            G (nonterminalHistory B γ a H hH h) * F (!nonterminalSign γ a H hH h))) =
          ∑ h : NonterminalExtension γ a H hH,
            G (nonterminalHistory B γ a H hH h) * (F false + F true) := by
              apply Finset.sum_congr rfl
              intro h _hh
              rw [← mul_add, hpoint]
      _ = _ := by
        simpa [mul_comm] using (Finset.sum_mul Finset.univ
          (fun h : NonterminalExtension γ a H hH =>
            G (nonterminalHistory B γ a H hH h)) (F false + F true)).symm
  dsimp [A] at hAA' ⊢
  nlinarith

/-- Exact conditional history/sign factorization under the actual nonterminal
uniform fibre. -/
theorem nonterminal_expect_history_mul_sign (B : Finset (ℤ × ℤ))
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ))) (_ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (hgeom : InteriorTraceGeometry γ a H hH)
    [Fintype (NonterminalExtension γ a H hH)]
    [Nonempty (NonterminalExtension γ a H hH)]
    (G : EssentialHistory B → ℝ) (F : Bool → ℝ) :
    (𝔼 h : NonterminalExtension γ a H hH,
      G (nonterminalHistory B γ a H hH h) * F (nonterminalSign γ a H hH h)) =
      (𝔼 h : NonterminalExtension γ a H hH,
        G (nonterminalHistory B γ a H hH h)) * ((F false + F true) / 2) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    nonterminal_sum_history_mul_sign B γ a _ha H hH hgeom]
  have hcard : (Fintype.card (NonterminalExtension γ a H hH) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance).ne'
  field_simp

/-- The same factorization for the normalized PMF expectation. -/
theorem nonterminalUniformLaw_expect_history_mul_sign (B : Finset (ℤ × ℤ))
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ))) (_ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (hgeom : InteriorTraceGeometry γ a H hH)
    [Fintype (NonterminalExtension γ a H hH)]
    [Nonempty (NonterminalExtension γ a H hH)]
    (G : EssentialHistory B → ℝ) (F : Bool → ℝ) :
    Coupling.expect (nonterminalUniformLaw γ a H hH)
      (fun h => G (nonterminalHistory B γ a H hH h) *
        F (nonterminalSign γ a H hH h)) =
      Coupling.expect (nonterminalUniformLaw γ a H hH)
        (fun h => G (nonterminalHistory B γ a H hH h)) *
          ((F false + F true) / 2) := by
  rw [nonterminalUniformLaw, expect_uniformOfFintype, expect_uniformOfFintype]
  exact nonterminal_expect_history_mul_sign B γ a _ha H hH hgeom G F

end
end SquareIce.RaySpinka.GenuineExplorationLawM2

namespace SquareIce.RaySpinka.GenuineExplorationLawM2

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {v : ℤ × ℤ}

/-- The integer level of a specified eligible child in a reference extension. -/
def childLevel (γ δ : LoopGeometry v) {a : (γ.enclosed : Set (ℤ × ℤ))}
    {H : ℤ} (hH : H % 2 = 0) (h₀ : InteriorExtension γ a H)
    (_hδ : EssentialChildGeometry δ (interiorRoot γ a H hH h₀)) : ℤ :=
  circuitHeight δ (extendedHeight γ h₀)

/-- Complete observation fibre at a child: the parent shell is fixed and the
child circuit carries its required new level. -/
def ShellFiber (γ δ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (H : ℤ) (hH : H % 2 = 0) (h₀ : InteriorExtension γ a H)
    (hδ : EssentialChildGeometry δ (interiorRoot γ a H hH h₀)) :=
  {h : InteriorExtension γ a H //
    (∀ z : (γ.enclosed : Set (ℤ × ℤ)), z.1 ∉ δ.enclosed →
      h.1.1 z = h₀.1.1 z) ∧
    ∀ z : (γ.enclosed : Set (ℤ × ℤ)), z.1 ∈ δ.circuit →
      h.1.1 z = childLevel γ δ hH h₀ hδ}

/-- The reference extension belongs to its own observed fibre. -/
def shellFiberSelf (γ δ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (H : ℤ) (hH : H % 2 = 0) (h₀ : InteriorExtension γ a H)
    (hδ : EssentialChildGeometry δ (interiorRoot γ a H hH h₀)) :
    ShellFiber γ δ a H hH h₀ hδ := by
  refine ⟨h₀, fun _ _ => rfl, ?_⟩
  intro z hz
  have hlevel := hδ.2.2 z.1 hz
  change extendedHeight γ h₀ z.1 = childLevel γ δ hH h₀ hδ at hlevel
  rw [show childLevel γ δ hH h₀ hδ = circuitHeight δ (extendedHeight γ h₀) from rfl]
  change h₀.1.1 z = circuitHeight δ (extendedHeight γ h₀)
  have hzD : z.1 ∈ γ.enclosed := z.2
  change h₀.1.1 z = circuitHeight δ (extendedHeight γ h₀)
  have hext : extendedHeight γ h₀ z.1 = h₀.1.1 z := by
    change extendInterior γ h₀.1.1 z.1 = h₀.1.1 z
    rw [extendInterior_of_mem γ h₀.1.1 hzD]
  rw [← hext]
  exact hlevel

/-- The child interior obtained by restricting an observed parent extension. -/
def childOfShell (γ δ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (H : ℤ) (hH : H % 2 = 0) (h₀ : InteriorExtension γ a H)
    (hδ : EssentialChildGeometry δ (interiorRoot γ a H hH h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ))) (hb : b.1 ∈ δ.circuit)
    (h : ShellFiber γ δ a H hH h₀ hδ) : InteriorExtension δ b (childLevel γ δ hH h₀ hδ) := by
  refine ⟨⟨fun z => h.1.1.1 ⟨z.1, hδ.1 z.2⟩, ?_, ?_⟩, ?_⟩
  · intro z w hzw
    exact h.1.1.2.1 hzw
  · exact h.2.2 ⟨b.1, hδ.1 b.2⟩ hb
  · intro z hz
    exact h.2.2 ⟨z.1, hδ.1 z.2⟩ hz

/-- Splice a child interior into the fixed parent shell. -/
def spliceChildFun (γ δ : LoopGeometry v) {a : (γ.enclosed : Set (ℤ × ℤ))}
    {H : ℤ} (hH : H % 2 = 0) (h₀ : InteriorExtension γ a H)
    (hδ : EssentialChildGeometry δ (interiorRoot γ a H hH h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ)))
    (c : InteriorExtension δ b (childLevel γ δ hH h₀ hδ))
    (z : (γ.enclosed : Set (ℤ × ℤ))) : ℤ :=
  if hz : z.1 ∈ δ.enclosed then c.1.1 ⟨z.1, hz⟩ else h₀.1.1 z

/-- The specified child recertified at the reference parent extension. -/
def childRoot (γ δ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (H : ℤ) (hH : H % 2 = 0) (h₀ : InteriorExtension γ a H)
    (hδ : EssentialChildGeometry δ (interiorRoot γ a H hH h₀)) :
    EssentialLoopDatum (extendedHeight γ h₀) v :=
  EssentialLoopDatum.ofGeometry δ (interiorRoot γ a H hH h₀) hδ

lemma isHeightOn_spliceChildFun (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (h₀ : InteriorExtension γ a H)
    (hδ : EssentialChildGeometry δ (interiorRoot γ a H hH h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ)))
    (c : InteriorExtension δ b (childLevel γ δ hH h₀ hδ)) :
    IsHeightOn (γ.enclosed : Set (ℤ × ℤ)) (spliceChildFun γ δ hH h₀ hδ b c) := by
  intro z w hzw
  by_cases hz : z.1 ∈ δ.enclosed <;> by_cases hw : w.1 ∈ δ.enclosed
  · simp only [spliceChildFun, dif_pos hz, dif_pos hw]
    exact c.1.2.1 hzw
  · have hzc : z.1 ∈ δ.circuit := by
      exact mem_circuit_of_adjacent_not_mem
        (γ := (childRoot γ δ a H hH h₀ hδ).certificate) hz hw hzw
    have hzold : h₀.1.1 z = childLevel γ δ hH h₀ hδ := by
      have hl := hδ.2.2 z.1 hzc
      change extendedHeight γ h₀ z.1 = childLevel γ δ hH h₀ hδ at hl
      change extendInterior γ h₀.1.1 z.1 = childLevel γ δ hH h₀ hδ at hl
      rw [extendInterior_of_mem γ h₀.1.1 z.2] at hl
      exact hl
    have hbase := h₀.1.2.1 (v := z) (w := w) hzw
    change |spliceChildFun γ δ hH h₀ hδ b c z -
      spliceChildFun γ δ hH h₀ hδ b c w| = 1
    simp only [spliceChildFun, dif_pos hz, dif_neg hw]
    rw [c.2 ⟨z.1, hz⟩ hzc, ← hzold]
    exact hbase
  · have hwc : w.1 ∈ δ.circuit := by
      exact mem_circuit_of_adjacent_not_mem
        (γ := (childRoot γ δ a H hH h₀ hδ).certificate) hw hz
        (coloringAdjacent_symm hzw)
    have hwold : h₀.1.1 w = childLevel γ δ hH h₀ hδ := by
      have hl := hδ.2.2 w.1 hwc
      change extendedHeight γ h₀ w.1 = childLevel γ δ hH h₀ hδ at hl
      change extendInterior γ h₀.1.1 w.1 = childLevel γ δ hH h₀ hδ at hl
      rw [extendInterior_of_mem γ h₀.1.1 w.2] at hl
      exact hl
    have hbase := h₀.1.2.1 (v := z) (w := w) hzw
    change |spliceChildFun γ δ hH h₀ hδ b c z -
      spliceChildFun γ δ hH h₀ hδ b c w| = 1
    simp only [spliceChildFun, dif_pos hw, dif_neg hz]
    rw [c.2 ⟨w.1, hw⟩ hwc, ← hwold]
    exact hbase
  · simp only [spliceChildFun, dif_neg hz, dif_neg hw]
    exact h₀.1.2.1 hzw

/-- The inverse splice, preserving the parent's anchor and outer circuit when
 the child is strictly inward and avoids the parent anchor. -/
def shellOfChild (γ δ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (H : ℤ) (hH : H % 2 = 0) (h₀ : InteriorExtension γ a H)
    (hδ : EssentialChildGeometry δ (interiorRoot γ a H hH h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ)))
    (ha : a.1 ∉ δ.enclosed) (hstrict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (c : InteriorExtension δ b (childLevel γ δ hH h₀ hδ)) :
    ShellFiber γ δ a H hH h₀ hδ := by
  refine ⟨⟨⟨spliceChildFun γ δ hH h₀ hδ b c,
    isHeightOn_spliceChildFun γ δ a H hH h₀ hδ b c, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp [spliceChildFun, ha, h₀.1.2.2]
  · intro z hz
    change spliceChildFun γ δ hH h₀ hδ b c z = H
    simp [spliceChildFun, hstrict z.1 hz, h₀.2 z hz]
  · intro z hz
    simp [spliceChildFun, hz]
  · intro z hz
    have hzD : z.1 ∈ δ.enclosed := δ.circuit_subset z.1 hz
    simp [spliceChildFun, hzD, c.2 ⟨z.1, hzD⟩ hz]

/-- Exact equivalence between the observed parent fibre and all admissible
unexplored child interiors. -/
def shellChildEquiv (γ δ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (H : ℤ) (hH : H % 2 = 0) (h₀ : InteriorExtension γ a H)
    (hδ : EssentialChildGeometry δ (interiorRoot γ a H hH h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ))) (hb : b.1 ∈ δ.circuit)
    (ha : a.1 ∉ δ.enclosed) (hstrict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed) :
    ShellFiber γ δ a H hH h₀ hδ ≃
      InteriorExtension δ b (childLevel γ δ hH h₀ hδ) where
  toFun := childOfShell γ δ a H hH h₀ hδ b hb
  invFun := shellOfChild γ δ a H hH h₀ hδ b ha hstrict
  left_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext z
    by_cases hz : z.1 ∈ δ.enclosed
    · simp [shellOfChild, spliceChildFun, childOfShell, hz]
    · simp [shellOfChild, spliceChildFun, childOfShell, hz, h.2.1 z hz]
  right_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    simp [shellOfChild, spliceChildFun, childOfShell]

/-- Uniform normalized law on the complete observed parent fibre. -/
noncomputable def shellUniformLaw (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (h₀ : InteriorExtension γ a H)
    (hδ : EssentialChildGeometry δ (interiorRoot γ a H hH h₀))
    [Fintype (ShellFiber γ δ a H hH h₀ hδ)]
    [Nonempty (ShellFiber γ δ a H hH h₀ hδ)] : PMF (ShellFiber γ δ a H hH h₀ hδ) :=
  PMF.uniformOfFintype _

/-- Exact domain--Markov posterior: restricting the uniform observed parent
fibre to the unexplored child interior gives the normalized uniform interior
law with the actual new level on the child circuit. -/
theorem domainMarkovPosterior_eq_interiorUniformLaw
    (γ δ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ))) (_haγ : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (h₀ : InteriorExtension γ a H)
    (hδ : EssentialChildGeometry δ (interiorRoot γ a H hH h₀))
    (b : (δ.enclosed : Set (ℤ × ℤ))) (hb : b.1 ∈ δ.circuit)
    (ha : a.1 ∉ δ.enclosed) (hstrict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    [Fintype (ShellFiber γ δ a H hH h₀ hδ)]
    [Nonempty (ShellFiber γ δ a H hH h₀ hδ)]
    [Fintype (InteriorExtension δ b (childLevel γ δ hH h₀ hδ))]
    [Nonempty (InteriorExtension δ b (childLevel γ δ hH h₀ hδ))] :
    (shellUniformLaw γ δ a H hH h₀ hδ).map
      (shellChildEquiv γ δ a H hH h₀ hδ b hb ha hstrict) =
        interiorUniformLaw δ b (childLevel γ δ hH h₀ hδ) := by
  classical
  let e := shellChildEquiv γ δ a H hH h₀ hδ b hb ha hstrict
  change PMF.map e (shellUniformLaw γ δ a H hH h₀ hδ) =
    interiorUniformLaw δ b (childLevel γ δ hH h₀ hδ)
  apply PMF.ext
  intro c
  rw [PMF.map_apply, tsum_eq_single (e.symm c)]
  · simp [shellUniformLaw, interiorUniformLaw, Fintype.card_congr e]
  · intro h hh
    have hne : c ≠ e h := by
      intro heq
      apply hh
      apply e.injective
      simpa using heq.symm
    simp [hne]

end
end SquareIce.RaySpinka.GenuineExplorationLawM2
