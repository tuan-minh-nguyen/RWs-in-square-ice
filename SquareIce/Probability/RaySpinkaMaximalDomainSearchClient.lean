import SquareIce.Probability.RaySpinkaMaximalDomainSearch
import SquareIce.Probability.RaySpinkaInitialLoopPosteriorClient

set_option warningAsError true
set_option maxHeartbeats 1200000

/-! A non-square client of the outside-in maximal-domain search.  The cap is
the thirteen-vertex Manhattan diamond of radius two, and the protected set is
its five-vertex radius-one subdiamond.  The observed predicate is exact zero
of the canonical parity height.  The full cap is an admissible terminal domain;
in particular this is not an empty, square, or failure-only instance. -/

namespace SquareIce.RaySpinka.MaximalEvenDomain.Client
open SquareIce SquareIce.RaySpinka FiniteAlternating
open SquareIce.RaySpinka.InitialLoopPosterior.Client
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The actual non-square finite simply connected cap. -/
def cap : Finset V := diamond 2

/-- The connected set whose strict-interior status and non-revelation are protected. -/
def protectedCore : Finset V := diamond 1

/-- An exterior anchor for the filled-union construction. -/
def exteriorAnchor : V := (3, 3)

/-- The target common to all candidate domains. -/
def target : V := (0, 0)

/-- Boundary vertices are forbidden in the protected core. -/
def permitted (v : V) : Prop := v ∉ protectedCore

/-- Exact-zero observation on the canonical parity height, not an independent sign. -/
noncomputable def good (v : V) : Prop := parityHeight v = 0

/-- The actual boundary condition after observations are complete. -/
def actualPredicate (v : V) : Prop := permitted v ∧ good v

/-- The radius-two cap satisfies both nearest-neighbour connectedness requirements. -/
theorem cap_simplyConnected : FiniteSimplyConnected cap :=
  ⟨diamond_vertexConnected 2, diamond_complement_vertexConnected 2⟩

theorem exteriorAnchor_not_mem : exteriorAnchor ∉ cap := by
  norm_num [exteriorAnchor, cap, mem_diamond]

theorem target_mem_cap : target ∈ cap := by
  norm_num [target, cap, mem_diamond]

theorem target_mem_protectedCore : target ∈ protectedCore := by
  norm_num [target, protectedCore, mem_diamond]

theorem protectedCore_connected : VertexConnected (protectedCore : Set V) :=
  diamond_vertexConnected 1

theorem permitted_excludes_core (v : V) (hv : permitted v) : v ∉ protectedCore := hv

/-- The cap and protected core really have the displayed non-square sizes. -/
theorem cap_and_core_card : cap.card = 13 ∧ protectedCore.card = 5 := by
  constructor <;> decide

/-- The exact-zero predicate is nontrivial on the actual lattice. -/
theorem good_nontrivial : good target ∧ ¬ good (1, 0) := by
  constructor <;>
    norm_num [good, target, parityHeight, EvenVertex, parity_simps]

/-- Every internal-boundary vertex of the cap is even, outside the protected
core, and exact zero for the canonical parity height. -/
theorem cap_boundary_properties {v : V} (hv : v ∈ bd cap) :
    EvenVertex v ∧ permitted v ∧ good v := by
  obtain ⟨hvF, w, hwF, hvw⟩ := mem_bd_iff.mp hv
  have hc : v ∈ repeatedCircuit 2 :=
    mem_repeatedCircuit_of_inside_outside hvF hwF hvw
  have hr : latticeRadius v = 2 := mem_repeatedCircuit_iff.mp hc
  have hsum : Even (v.1.natAbs + v.2.natAbs) := by
    change Even (latticeRadius v)
    rw [hr]
    exact even_two
  have he : EvenVertex v := by
    simpa only [EvenVertex, Nat.even_add, Int.natAbs_even, Int.even_add] using hsum
  have hp : permitted v := by
    intro hvI
    have hr1 : latticeRadius v ≤ 1 :=
      mem_diamond_iff_latticeRadius.mp (by simpa [protectedCore] using hvI)
    omega
  have hg : good v := by simp [good, parityHeight, he]
  exact ⟨he, hp, hg⟩

/-- The full cap remains possible under every retained observation set. -/
theorem cap_admissible_compatible (S : Finset V) :
    Admissible cap target (Compatible permitted good S) cap := by
  refine ⟨fun _ hv => hv, target_mem_cap, cap_simplyConnected, ?_⟩
  intro v hv
  obtain ⟨he, hp, hg⟩ := cap_boundary_properties hv
  exact ⟨he, hp, fun _ => hg⟩

/-- The full cap is genuinely admissible for the completed exact-zero predicate. -/
theorem cap_admissible_actual :
    Admissible cap target actualPredicate cap := by
  refine ⟨fun _ hv => hv, target_mem_cap, cap_simplyConnected, ?_⟩
  intro v hv
  obtain ⟨he, hp, hg⟩ := cap_boundary_properties hv
  exact ⟨he, hp, hg⟩

/-- Before any observations, the possible-domain selector is exactly the full
non-square cap, not an arbitrary maximal-cardinality choice. -/
theorem cap_initial_largestPossible :
    largestPossible cap_simplyConnected exteriorAnchor_not_mem target permitted good ∅ =
      some cap := by
  cases h : largestPossible cap_simplyConnected exteriorAnchor_not_mem target permitted good ∅ with
  | none =>
    have hn := (largestPossible_none_iff cap_simplyConnected exteriorAnchor_not_mem
      target permitted good ∅).mp h
    exact (hn ⟨cap, cap_admissible_compatible ∅⟩).elim
  | some E =>
    obtain ⟨hE, hm⟩ := largestPossible_some cap_simplyConnected exteriorAnchor_not_mem h
    have heq : E = cap :=
      Finset.Subset.antisymm hE.1 (hm cap (cap_admissible_compatible ∅))
    exact congrArg some heq

/-- There is a genuine first disagreement query on the cap boundary. -/
theorem cap_initial_disagreement_query : (bd cap \ ∅).Nonempty := by
  refine ⟨(2, 0), Finset.mem_sdiff.mpr ⟨?_, by simp⟩⟩
  apply mem_bd_iff.mpr
  refine ⟨?_, (3, 0), ?_, Or.inl rfl⟩
  · norm_num [cap, mem_diamond]
  · norm_num [cap, mem_diamond]

/-- Every actual domain contains the whole protected core in its strict interior. -/
theorem actual_domain_protects_core {E : Finset V}
    (hE : Admissible cap target actualPredicate E) :
    protectedCore ⊆ E ∧ Disjoint protectedCore (bd E) := by
  exact protected_subset_of_admissible protectedCore_connected target_mem_protectedCore
    (fun v hv => permitted_excludes_core v hv.1) hE

/-- The finite run with one more unit of fuel than the number of unobserved cap vertices. -/
noncomputable def run : Finset V × Option (Finset V) :=
  search cap_simplyConnected exteriorAnchor_not_mem target permitted good (cap.card + 1) ∅

/-- The sufficiently fuelled run succeeds with exactly the full cap, observes
its whole boundary, never observes the protected core, and returns the inclusion
maximum among all genuine exact-zero admissible domains. -/
theorem run_spec :
    Disjoint protectedCore run.1 ∧
    run.2 = some cap ∧
    bd cap ⊆ run.1 ∧
    Admissible cap target actualPredicate cap ∧
      ∀ G, Admissible cap target actualPredicate G → G ⊆ cap := by
  have hfuel : (cap \ (∅ : Finset V)).card < cap.card + 1 := by simp
  have hs := search_spec cap_simplyConnected exteriorAnchor_not_mem target permitted good
    (cap.card + 1) ∅ hfuel
  have hp := search_observations_disjoint cap_simplyConnected exteriorAnchor_not_mem
    target permitted good (cap.card + 1) ∅ protectedCore hfuel permitted_excludes_core
      (by simp)
  change Disjoint protectedCore run.1 at hp
  have ht : match run.2 with
    | none => ¬ ∃ E, Admissible cap target actualPredicate E
    | some E => bd E ⊆ run.1 ∧ Admissible cap target actualPredicate E ∧
        ∀ G, Admissible cap target actualPredicate G → G ⊆ E := hs.2.2
  have hout : run.2 = some cap := by
    cases ho : run.2 with
    | none =>
      rw [ho] at ht
      exact (ht ⟨cap, cap_admissible_actual⟩).elim
    | some E =>
      rw [ho] at ht
      have heq : E = cap :=
        Finset.Subset.antisymm ht.2.1.1 (ht.2.2 cap cap_admissible_actual)
      exact congrArg some heq
  rw [hout] at ht
  exact ⟨hp, hout, ht⟩

end
end SquareIce.RaySpinka.MaximalEvenDomain.Client
