import SquareIce.Probability.RaySpinkaMaximalDomainSearch
import SquareIce.Probability.RaySpinkaActualReflection

set_option warningAsError true
set_option maxHeartbeats 800000

/-! Conversion of a certified level loop to a finite simply connected even
subdomain. We take the connected component of its enclosed set containing the
specified target, then fill the finite complementary components. No simple
polygon representation of the resulting domain is required. -/

namespace SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce SquareIce.RaySpinka FiniteAlternating
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The component containing the target in a finite set. -/
def rootComponent (D : Finset V) (root : V) : Finset V :=
  D.filter fun v => Reach (D : Set V) root v

lemma mem_rootComponent {D : Finset V} {root v : V} :
    v ∈ rootComponent D root ↔ v ∈ D ∧ Reach (D : Set V) root v :=
  Finset.mem_filter

private lemma reverseReach {S : Set V} {v w : V} (p : Reach S v w) : Reach S w v := by
  induction p with
  | refl => exact .refl
  | tail _ he ih =>
      exact (Relation.ReflTransGen.single
        ⟨coloringAdjacent_symm he.1, he.2.2, he.2.1⟩).trans ih

private lemma restrictReach {D : Finset V} {root v w : V}
    (hv : v ∈ rootComponent D root) (p : Reach (D : Set V) v w) :
    w ∈ rootComponent D root ∧ Reach (rootComponent D root : Set V) v w := by
  induction p with
  | refl => exact ⟨hv, .refl⟩
  | tail _ he ih =>
      have hm := (mem_rootComponent.mp ih.1).2.tail he
      have hx := mem_rootComponent.mpr ⟨he.2.2, hm⟩
      exact ⟨hx, ih.2.tail ⟨he.1, ih.1, hx⟩⟩

lemma rootComponent_connected {D : Finset V} {root : V} (hr : root ∈ D) :
    VertexConnected (rootComponent D root : Set V) := by
  have hr' : root ∈ rootComponent D root := mem_rootComponent.mpr ⟨hr, .refl⟩
  refine ⟨⟨root, hr'⟩, ?_⟩
  intro v hv w hw
  have p := (restrictReach hr' (mem_rootComponent.mp hv).2).2
  have q := (restrictReach hr' (mem_rootComponent.mp hw).2).2
  exact (reverseReach p).trans q

lemma bd_rootComponent_subset {D : Finset V} {root : V} :
    bd (rootComponent D root) ⊆ bd D := by
  intro v hv
  obtain ⟨hm, w, hw, he⟩ := mem_bd_iff.mp hv
  have hmem := mem_rootComponent.mp hm
  refine mem_bd_iff.mpr ⟨hmem.1, w, ?_, he⟩
  intro hwD
  exact hw (mem_rootComponent.mpr ⟨hwD, hmem.2.tail ⟨he, hmem.1, hwD⟩⟩)

lemma bd_enclosed_subset_circuit {h : V → ℤ} {root : V} {q : ℤ}
    (γ : CertifiedLevelLoop h root q) {v : V} (hv : v ∈ bd γ.enclosed) :
    v ∈ γ.circuit := by
  obtain ⟨hm, w, hw, he⟩ := mem_bd_iff.mp hv
  exact mem_circuit_of_adjacent_not_mem (γ := γ) hm hw he

/-- A certified enclosing loop provides an admissible domain for the maximal
search, preserving any connected inner set which avoids its circuit. -/
theorem exists_admissible_of_certifiedLoop {F I : Finset V} {root a : V}
    {h : V → ℤ} {q : ℤ} (γ : CertifiedLevelLoop h root q)
    (hF : FiniteSimplyConnected F) (ha : a ∉ F) (hcap : γ.enclosed ⊆ F)
    (hI : VertexConnected (I : Set V)) (hr : root ∈ I) (hin : I ⊆ γ.enclosed)
    (havoid : ∀ v ∈ I, v ∉ γ.circuit) {P : V → Prop}
    (hboundary : ∀ v ∈ γ.circuit, EvenVertex v ∧ P v) :
    ∃ E, Admissible F root P E ∧ I ⊆ E ∧ Disjoint I (bd E) := by
  let U := rootComponent γ.enclosed root
  have hu : U ⊆ F := fun _ hv => hcap (mem_rootComponent.mp hv).1
  have hconn : VertexConnected (U : Set V) := rootComponent_connected γ.target_mem
  have hrU : root ∈ U := mem_rootComponent.mpr ⟨γ.target_mem, .refl⟩
  have hIU : I ⊆ U := by
    intro v hv
    have p := hI.2 root hr v hv
    refine mem_rootComponent.mpr ⟨hin hv, ?_⟩
    induction p with
    | refl => exact .refl
    | tail _ he ih => exact (ih he.2.1).tail ⟨he.1, hin he.2.1, hin he.2.2⟩
  let E := fill F U a
  have hUE := subset_fill hu a
  have hbd : ∀ v ∈ bd E, v ∈ γ.circuit := by
    intro v hv
    exact bd_enclosed_subset_circuit γ
      (bd_rootComponent_subset (bd_fill_subset hu hF.complement ha hv))
  refine ⟨E, ⟨fill_subset F U a, hUE hrU,
    simplyConnected_fill hu hF hconn ha, fun v hv => hboundary v (hbd v hv)⟩,
    hIU.trans hUE, ?_⟩
  rw [Finset.disjoint_left]
  exact fun v hv hb => havoid v hv (hbd v hb)

end
end SquareIce.RaySpinka.MaximalEvenDomain
