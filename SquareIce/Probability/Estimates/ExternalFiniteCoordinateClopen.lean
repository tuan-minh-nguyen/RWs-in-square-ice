/-
Adapted from formal-papers, upstream commit
91adefe6461210c45db016e24d90cbff62062886,
PaperLib/Probability/StatisticalMechanics/GibbsExistence.lean, lines 73-81.
Upstream license: Apache License 2.0; see LICENSE-APACHE-2.0 and
THIRD_PARTY_NOTICES.md in this adaptation package.

Local changes: only this standalone topology lemma is retained; imports are
reduced to its current-Mathlib dependency and the surrounding section is made
explicit.  The declaration name, statement, and proof are source-faithful.
-/
import Mathlib.Topology.Instances.Discrete

open Set TopologicalSpace

namespace ProbabilityTheory

set_option warningAsError true

section ProductCylinders

variable {I : Type*} {Ξ : I → Type*}

/-- Any finite-coordinate box `(s : Set I).pi t` is clopen in a product of discrete topological
spaces. -/
theorem isClopen_finset_pi_of_discrete [∀ i, TopologicalSpace (Ξ i)]
    [∀ i, DiscreteTopology (Ξ i)] (s : Finset I) (t : ∀ i, Set (Ξ i)) :
    IsClopen ((s : Set I).pi t) := by
  rw [Set.pi_def]
  exact ⟨isClosed_biInter fun i _ ↦ (isClosed_discrete (t i)).preimage (continuous_apply i),
    s.finite_toSet.isOpen_biInter fun i _ ↦
      (isOpen_discrete (t i)).preimage (continuous_apply i)⟩

end ProductCylinders

end ProbabilityTheory
