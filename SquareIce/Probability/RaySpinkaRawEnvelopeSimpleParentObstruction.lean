import SquareIce.Probability.RaySpinkaRawEnvelopeObstruction
import SquareIce.Probability.RaySpinkaActualInitialDomains

set_option warningAsError true

/-!
# Raw-envelope failure with a genuinely source-simple parent

The published `RawEnvelopeObstruction` uses the unordered `repeatedCircuit 16`
as its parent representative. This module replaces only that representative
by the ordered source simple diagonal boundary. The height, enclosed domain
and integer level are unchanged, so raw eligibility and the envelope statement
are transported exactly rather than reproved on a different model.

The sharper countermodel also has positive and negative source-simple eligible
children. Their source-simple envelope and same-domain height uniqueness hold
by the general simple-diagonal theorems, while the unqualified raw envelope
still fails. Thus simplicity of the parent, nonvacuity, source-simple envelope
geometry and raw height uniqueness do not repair the raw recursive envelope:
the children themselves must be restricted. No claim about the source-simple
recursive process is made.
-/

namespace SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.RawSimpleCoverObstruction
open SquareIce.RaySpinka.RawEnvelopeObstruction
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open LoopGeometry

noncomputable section
local instance rawEnvelopeSimpleParentPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Eligibility depends only on the parent's enclosed domain and integer level,
not on the enumeration of its boundary circuit. -/
theorem essentialChildGeometry_congr {h : ℤ × ℤ → ℤ}
    {p q : EssentialLoopDatum h v}
    (hdomains : p.certificate.enclosed = q.certificate.enclosed)
    (hheight : p.height = q.height) (γ : LoopGeometry v) :
    EssentialChildGeometry γ p ↔ EssentialChildGeometry γ q := by
  constructor <;> intro hγ
  · refine ⟨?_, ?_, hγ.2.2⟩
    · rw [← hdomains]
      exact hγ.1
    · rw [← hheight]
      exact hγ.2.1
  · refine ⟨?_, ?_, hγ.2.2⟩
    · rw [hdomains]
      exact hγ.1
    · rw [hheight]
      exact hγ.2.1

/-- The unqualified raw envelope is likewise independent of the parent's
boundary representative. -/
theorem essentialChildEnvelope_congr {h : ℤ × ℤ → ℤ}
    {p q : EssentialLoopDatum h v}
    (hdomains : p.certificate.enclosed = q.certificate.enclosed)
    (hheight : p.height = q.height) :
    EssentialChildEnvelope p ↔ EssentialChildEnvelope q := by
  have he (γ : LoopGeometry v) :
      EssentialChildGeometry γ p ↔ EssentialChildGeometry γ q :=
    essentialChildGeometry_congr hdomains hheight γ
  constructor
  · intro hp γ δ hγ hδ
    obtain ⟨ε, hε, hsub⟩ := hp γ δ ((he γ).mpr hγ) ((he δ).mpr hδ)
    exact ⟨ε, (he ε).mp hε, hsub⟩
  · intro hq γ δ hγ hδ
    obtain ⟨ε, hε, hsub⟩ := hq γ δ ((he γ).mp hγ) ((he δ).mp hδ)
    exact ⟨ε, (he ε).mpr hε, hsub⟩

/-- The ordered source-simple radius-sixteen boundary, recertified at the
published obstruction height. -/
def simpleEnvelopeParent : EssentialLoopDatum envelopeHeight 0 where
  certificate := (sourceDiamondGeometry 16).recertify envelopeHeight (by
    intro z hz
    rw [envelopeHeight_eq_zero_of_radius_sixteen
      (mem_sourceDiamondCircuit_iff.mp hz)]
    norm_num)
  height := 0
  exact_level := by
    intro z hz
    exact envelopeHeight_eq_zero_of_radius_sixteen
      (mem_sourceDiamondCircuit_iff.mp hz)

@[simp] theorem simpleEnvelopeParent_circuit :
    simpleEnvelopeParent.certificate.circuit = sourceDiamondCircuit 16 := rfl

@[simp] theorem simpleEnvelopeParent_enclosed :
    simpleEnvelopeParent.certificate.enclosed = diamond 16 := rfl

@[simp] theorem simpleEnvelopeParent_height :
    simpleEnvelopeParent.height = 0 := rfl

/-- The parent representative before recertification is genuinely source
simple: it is the ordered, closed, nonrepeating even diagonal cycle. -/
theorem sourceSimpleEnvelopeParentGeometry :
    SimpleDiagonalLoop (sourceDiamondGeometry 16) :=
  sourceDiamond_simpleDiagonalLoop (by norm_num) ⟨8, by norm_num⟩

/-- Raw eligibility is literally unchanged from the published countermodel. -/
theorem essentialChildGeometry_simpleEnvelopeParent_iff (γ : LoopGeometry 0) :
    EssentialChildGeometry γ simpleEnvelopeParent ↔
      EssentialChildGeometry γ envelopeParent :=
  essentialChildGeometry_congr (by rfl) (by rfl) γ

/-- The published positive disconnected raw child remains eligible. -/
theorem envelopePositiveGeometry_simpleEnvelopeParentEligible :
    EssentialChildGeometry envelopePositiveGeometry simpleEnvelopeParent :=
  (essentialChildGeometry_simpleEnvelopeParent_iff _).mpr
    envelopePositiveGeometry_eligible

/-- The published negative disconnected raw child remains eligible. -/
theorem envelopeNegativeGeometry_simpleEnvelopeParentEligible :
    EssentialChildGeometry envelopeNegativeGeometry simpleEnvelopeParent :=
  (essentialChildGeometry_simpleEnvelopeParent_iff _).mpr
    envelopeNegativeGeometry_eligible

/-- The raw common envelope still fails when the parent itself is source
simple. -/
theorem not_essentialChildEnvelope_simpleEnvelopeParent :
    ¬ EssentialChildEnvelope simpleEnvelopeParent := by
  intro henv
  exact not_essentialChildEnvelope_envelopeParent
    ((essentialChildEnvelope_congr
      (p := simpleEnvelopeParent) (q := envelopeParent)
      (by rfl) (by rfl)).mp henv)

/-- Consequently the unqualified raw recursive requirement fails at every
positive depth, not only at the published depth-one specialization. -/
theorem not_essentialDescendantGeometry_succ_simpleEnvelopeParent (n : ℕ) :
    ¬ EssentialDescendantGeometry (n + 1) simpleEnvelopeParent := by
  intro hg
  exact not_essentialChildEnvelope_simpleEnvelopeParent
    (essentialDescendantGeometry_succ hg).1

/-- Raw same-domain height uniqueness remains valid; it is not the source of
the envelope obstruction. -/
theorem simpleEnvelopeParent_rawHeightUnique :
    EssentialChildHeightUnique simpleEnvelopeParent :=
  RawChildUniqueness.essentialChildHeightUnique_raw simpleEnvelopeParent

/-- The closed radius-two source loop is a positive source-simple child. -/
theorem near_simpleEnvelopeParentChild :
    SimpleDiagonalChildGeometry nearGeometry simpleEnvelopeParent := by
  have hc : circuitHeight nearGeometry envelopeHeight = 2 := by
    apply envelopeHeight_eq_two_of_radius_two
    exact mem_diamondCircuit_iff_latticeRadius.mp
      (mem_nearCircuit.mp (List.head_mem nearGeometry.circuit_ne))
  refine ⟨⟨?_, ?_, ?_⟩, near_simpleDiagonalLoop⟩
  · change diamond 2 ⊆ diamond 16
    exact diamond_mono (by norm_num)
  · change |circuitHeight nearGeometry envelopeHeight - 0| = 2
    rw [hc]
    norm_num
  · intro z hz
    rw [hc]
    exact envelopeHeight_eq_two_of_radius_two
      (mem_diamondCircuit_iff_latticeRadius.mp (mem_nearCircuit.mp hz))

/-- The ordered radius-six source loop is a negative source-simple child. -/
theorem sourceDiamondSix_simpleEnvelopeParentChild :
    SimpleDiagonalChildGeometry (sourceDiamondGeometry 6) simpleEnvelopeParent := by
  have hc : circuitHeight (sourceDiamondGeometry 6) envelopeHeight = -2 := by
    apply envelopeHeight_eq_neg_two_of_radius_six
    exact mem_sourceDiamondCircuit_iff.mp
      (List.head_mem (sourceDiamondGeometry 6).circuit_ne)
  refine ⟨⟨?_, ?_, ?_⟩,
    sourceDiamond_simpleDiagonalLoop (by norm_num) ⟨3, by norm_num⟩⟩
  · change diamond 6 ⊆ diamond 16
    exact diamond_mono (by norm_num)
  · change |circuitHeight (sourceDiamondGeometry 6) envelopeHeight - 0| = 2
    rw [hc]
    norm_num
  · intro z hz
    rw [hc]
    exact envelopeHeight_eq_neg_two_of_radius_six
      (mem_sourceDiamondCircuit_iff.mp hz)

/-- The intended source-simple envelope theorem continues to hold on the
countermodel parent. -/
theorem simpleEnvelopeParent_sourceSimpleEnvelope :
    SimpleDiagonalChildEnvelope simpleEnvelopeParent :=
  simpleDiagonalChildEnvelope simpleEnvelopeParent

/-- Source-simple same-domain height uniqueness also continues to hold. -/
theorem simpleEnvelopeParent_sourceSimpleHeightUnique :
    SimpleDiagonalChildHeightUnique simpleEnvelopeParent :=
  simpleDiagonalChildHeightUnique simpleEnvelopeParent

end
end SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction
