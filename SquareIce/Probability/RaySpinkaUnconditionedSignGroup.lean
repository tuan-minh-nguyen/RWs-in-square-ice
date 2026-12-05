import SquareIce.Probability.RaySpinkaProposition41StoppedApplicability

set_option warningAsError true

/-!
# Unconditioned finite-depth sign outcomes on the actual interior law

Root reflection fixes the complete genuine domain trace and complements the
complete realized list of essential-increment signs.  We use this involution
on the full `interiorUniformLaw`, not on a normalized successful or surviving
fibre.  Consequently, with a fixed full domain history, every sign outcome
`w` has exactly the same mass as `w.map not`.  If `w` is nonempty, these are
distinct outcomes and each has exactly half the mass of their two-outcome
orbit.  The empty list is retained as the terminal outcome.

This is the `Z₂` group comparison behind the source sign-walk argument.  It
does not assert independence of different coordinates, a `2^(-n)` bound, an
annulus-loop tail, or Proposition 4.1.  The existing descendant geometry is
an explicit deterministic input to covariance of the fresh catalogues.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.UnconditionedSignGroup

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open LoopGeometry

noncomputable section

variable {v : ℤ × ℤ}

/-- Reflection about the actual root level has the expected affine form on
all sites in the current source domain. -/
lemma extendedHeight_interiorReflection (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ)
    (h : InteriorExtension γ a H) {z : ℤ × ℤ} (hz : z ∈ γ.enclosed) :
    extendedHeight γ (interiorReflection γ a H h) z =
      2 * H - extendedHeight γ h z := by
  rw [congrFun (extendInterior_reflection γ a H h) z,
    reflectHeightWithin_of_mem hz]

/-- The recertified root level is unchanged by reflection about itself. -/
lemma interiorRoot_interiorReflection_height (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (h : InteriorExtension γ a H) :
    (interiorRoot γ a H hH (interiorReflection γ a H h)).height =
      2 * H - (interiorRoot γ a H hH h).height := by
  simp only [interiorRoot_height]
  ring

/-- Root reflection fixes the actual complete domain history at every finite
fuel, including early termination. -/
theorem stageHistory_interiorReflection (B : Finset (ℤ × ℤ))
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hgeom : ∀ h : InteriorExtension γ a H,
      EssentialDescendantGeometry n (interiorRoot γ a H hH h))
    (h : InteriorExtension γ a H) :
    stageHistory B γ a H hH n (interiorReflection γ a H h) =
      stageHistory B γ a H hH n h := by
  apply EssentialHistory.ext
  exact genuineDomainTrace_reflected
    (fun _ hz => extendedHeight_interiorReflection γ a H h hz)
    subset_rfl rfl (interiorRoot_interiorReflection_height γ a H hH h) n (hgeom h)

/-- Root reflection complements every actual sign in the finite-depth
outcome.  No default signs are added after the trace stops. -/
theorem stageSigns_interiorReflection (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hgeom : ∀ h : InteriorExtension γ a H,
      EssentialDescendantGeometry n (interiorRoot γ a H hH h))
    (h : InteriorExtension γ a H) :
    stageSigns γ a H hH n (interiorReflection γ a H h) =
      (stageSigns γ a H hH n h).map not := by
  let parent := interiorRoot γ a H hH h
  let parent' := interiorRoot γ a H hH (interiorReflection γ a H h)
  have hcov := genuineEssentialTrace_reflect_covariance
    (parent := parent) (parent' := parent') (R := γ.enclosed) (a := H)
    (fun _ hz => extendedHeight_interiorReflection γ a H h hz)
    subset_rfl rfl (interiorRoot_interiorReflection_height γ a H hH h) n (hgeom h)
  have hheights :
      (genuineEssentialTrace n parent').map (fun δ => δ.height) =
        (genuineEssentialTrace n parent).map (fun δ => 2 * H - δ.height) := by
    have hh := congrArg
      (fun L : List (Finset (ℤ × ℤ) × ℤ) => L.map Prod.snd) hcov
    simpa [List.map_map, Function.comp_def] using hh
  simpa only [stageSigns, parent, parent'] using
    essentialSignSequence_reflect_of_heights
      (parent := parent) (parent' := parent')
      (interiorRoot_interiorReflection_height γ a H hH h) hheights
      (genuineEssentialTrace_isChain n parent)

/-- One complete source outcome: the full nested domain history and the full
realized sign list, with no projection onto a successful fibre. -/
def stageOutcomeEvent (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (D : EssentialHistory B) (w : List Bool) : Set (InteriorExtension γ a H) :=
  {h | stageHistory B γ a H hH n h = D ∧ stageSigns γ a H hH n h = w}

/-- The two complementary sign outcomes having the same complete domain
history. -/
def stageOutcomeOrbit (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (D : EssentialHistory B) (w : List Bool) : Set (InteriorExtension γ a H) :=
  stageOutcomeEvent B γ a H hH n D w ∪
    stageOutcomeEvent B γ a H hH n D (w.map not)

@[simp] lemma stageOutcomeOrbit_nil (B : Finset (ℤ × ℤ))
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ) (D : EssentialHistory B) :
    stageOutcomeOrbit B γ a H hH n D [] = stageOutcomeEvent B γ a H hH n D [] := by
  simp [stageOutcomeOrbit]

/-- Exact transport of a full outcome event by root reflection. -/
lemma interiorReflection_preimage_stageOutcomeEvent (B : Finset (ℤ × ℤ))
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (_ha : a.1 ∈ γ.circuit) (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hgeom : ∀ h : InteriorExtension γ a H,
      EssentialDescendantGeometry n (interiorRoot γ a H hH h))
    (D : EssentialHistory B) (w : List Bool) :
    (interiorReflectionEquiv γ a H) ⁻¹'
        stageOutcomeEvent B γ a H hH n D w =
      stageOutcomeEvent B γ a H hH n D (w.map not) := by
  ext h
  change (stageHistory B γ a H hH n (interiorReflection γ a H h) = D ∧
      stageSigns γ a H hH n (interiorReflection γ a H h) = w) ↔
    (stageHistory B γ a H hH n h = D ∧ stageSigns γ a H hH n h = w.map not)
  rw [stageHistory_interiorReflection B γ a H hH n hgeom,
    stageSigns_interiorReflection γ a H hH n hgeom]
  have hs : (stageSigns γ a H hH n h).map not = w ↔
      stageSigns γ a H hH n h = w.map not := by
    constructor
    · intro hsw
      rw [← hsw]
      simp [List.map_map, Function.comp_def]
    · intro hsw
      rw [hsw]
      simp [List.map_map, Function.comp_def]
  rw [hs]

/-- **Unconditioned source sign-group comparison.** On the actual complete
interior law, complementary finite-depth outcomes have identical mass.  The
statement also holds for the terminal empty outcome and assumes no positive
nonterminal mass. -/
theorem probability_stageOutcomeEvent_map_not (B : Finset (ℤ × ℤ))
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (ha : a.1 ∈ γ.circuit) (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hgeom : ∀ h : InteriorExtension γ a H,
      EssentialDescendantGeometry n (interiorRoot γ a H hH h))
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)]
    (D : EssentialHistory B) (w : List Bool) :
    Coupling.probability (interiorUniformLaw γ a H)
        (stageOutcomeEvent B γ a H hH n D (w.map not)) =
      Coupling.probability (interiorUniformLaw γ a H)
        (stageOutcomeEvent B γ a H hH n D w) := by
  have hmap := interiorUniformLaw_map_reflection γ a ha H
  have hp := congrArg
    (fun μ : PMF (InteriorExtension γ a H) =>
      Coupling.probability μ (stageOutcomeEvent B γ a H hH n D w)) hmap
  rw [SecondLargeDomain.probability_map_preimage,
    interiorReflection_preimage_stageOutcomeEvent B γ a ha H hH n hgeom] at hp
  exact hp

/-- Finite probability is additive over a disjoint union. -/
lemma probability_union_of_disjoint {α : Type*} [Fintype α]
    (μ : PMF α) (S T : Set α) (hST : Disjoint S T) :
    Coupling.probability μ (S ∪ T) =
      Coupling.probability μ S + Coupling.probability μ T := by
  classical
  unfold Coupling.probability
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _hx
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T
  · exact False.elim (Set.disjoint_left.mp hST hxS hxT)
  all_goals simp [hxS, hxT]

/-- A nonempty list differs from its pointwise Boolean complement. -/
lemma ne_map_not_of_nonempty {w : List Bool} (hw : w ≠ []) : w ≠ w.map not := by
  intro heq
  cases w with
  | nil => exact hw rfl
  | cons b t =>
      have heq' : b :: t = (!b) :: t.map not := by
        simpa only [List.map_cons] using heq
      have hb : b = !b := (List.cons.inj heq').1
      cases b <;> simp at hb

/-- Each nonempty sign outcome has exactly half the mass of its two-outcome
orbit with the same full domain history.  This is an exact unconditioned
`1/2` group comparison, not a conditional-law alias. -/
theorem probability_stageOutcomeEvent_eq_half_orbit (B : Finset (ℤ × ℤ))
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (ha : a.1 ∈ γ.circuit) (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hgeom : ∀ h : InteriorExtension γ a H,
      EssentialDescendantGeometry n (interiorRoot γ a H hH h))
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)]
    (D : EssentialHistory B) {w : List Bool} (hw : w ≠ []) :
    Coupling.probability (interiorUniformLaw γ a H)
        (stageOutcomeEvent B γ a H hH n D w) =
      (1 / 2 : ℝ) * Coupling.probability (interiorUniformLaw γ a H)
        (stageOutcomeOrbit B γ a H hH n D w) := by
  have hdisj : Disjoint (stageOutcomeEvent B γ a H hH n D w)
      (stageOutcomeEvent B γ a H hH n D (w.map not)) := by
    rw [Set.disjoint_left]
    intro h hh₁ hh₂
    exact ne_map_not_of_nonempty hw (hh₁.2.symm.trans hh₂.2)
  have htotal : Coupling.probability (interiorUniformLaw γ a H)
        (stageOutcomeOrbit B γ a H hH n D w) =
      2 * Coupling.probability (interiorUniformLaw γ a H)
        (stageOutcomeEvent B γ a H hH n D w) := by
    rw [stageOutcomeOrbit,
      probability_union_of_disjoint _ _ _ hdisj,
      probability_stageOutcomeEvent_map_not B γ a ha H hH n hgeom]
    ring
  rw [htotal]
  ring

end
end SquareIce.RaySpinka.UnconditionedSignGroup
