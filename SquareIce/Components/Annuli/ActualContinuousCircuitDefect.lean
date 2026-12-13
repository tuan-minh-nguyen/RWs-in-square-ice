import SquareIce.Components.Annuli.ActualContinuousArmStatistics
import SquareIce.Components.Annuli.ContinuousSquareAnnulusPolygon

set_option warningAsError true
open MeasureTheory Classical
namespace SquareIce
open Components ComponentBandBridge InfiniteVolume
noncomputable section

/-- The polygon formed by the vertices of a closed agreement circuit. -/
def continuousCircuitPolygon (γ : List Lattice) (hγ : 5 ≤ γ.length) :
    Pick.LatticePolygon :=
  closedListPolygon γ.dropLast (by rw [List.length_dropLast]; omega)

def continuousNestedCircuit (h : ℤ × ℤ → ℤ) (x : ℝ × ℝ)
    (r R : ℝ) (outerSign innerSign : ℤ) : Prop :=
  ∃ (γ δ : List Lattice) (hγ : 5 ≤ γ.length) (hδ : 5 ≤ δ.length),
    SignedAgreementCircuit h outerSign γ ∧
    SignedAgreementCircuit h innerSign δ ∧
    (continuousCircuitPolygon γ hγ).boundary ⊆ realSquareAnnulus x r R ∧
    (continuousCircuitPolygon δ hδ).boundary ⊆ realSquareAnnulus x r R ∧
    Disjoint (continuousCircuitPolygon γ hγ).boundary
      (continuousCircuitPolygon δ hδ).boundary ∧
    x ∈ boundedComplementInterior (continuousCircuitPolygon δ hδ) ∧
    boundedComplementInterior (continuousCircuitPolygon δ hδ) ⊆
      boundedComplementInterior (continuousCircuitPolygon γ hγ)

def actualContinuousNestedCircuit (ω : Environment) (x : ℝ × ℝ)
    (r R : ℝ) (outerSign innerSign : ℤ) : Prop :=
  continuousNestedCircuit (normalizedHeight ω) x r R outerSign innerSign

theorem measurableSet_actualContinuousNestedCircuit (x : ℝ × ℝ)
    (r R : ℝ) (outerSign innerSign : ℤ) :
    MeasurableSet {ω : Environment |
      actualContinuousNestedCircuit ω x r R outerSign innerSign} := by
  classical
  apply measurableSet_of_heightLocallyPersistent
  intro ω hω
  obtain ⟨γ, δ, hγ, hδ, ho, hi, houter, hinner, hd, hx, hn⟩ := hω
  refine ⟨γ.toFinset ∪ δ.toFinset, fun η hη => ?_⟩
  obtain ⟨ho', hi'⟩ := ho.pair_of_height_eq (g := normalizedHeight η) hi hη
  exact ⟨γ, δ, hγ, hδ, ho', hi', houter, hinner, hd, hx, hn⟩

namespace TorusLimit

/-- The two possible sign orders of the pair in the real annulus. -/
def protectiveEvent (center : Lattice) (r R : ℝ) : Set Environment :=
  {ω | actualContinuousNestedCircuit ω (Pick.toReal center) r R 1 (-1) ∨
    actualContinuousNestedCircuit ω (Pick.toReal center) r R (-1) 1}

theorem measurableSet_protectiveEvent (center : Lattice) (r R : ℝ) :
    MeasurableSet (protectiveEvent center r R) :=
  (measurableSet_actualContinuousNestedCircuit (Pick.toReal center) r R 1 (-1)).union
    (measurableSet_actualContinuousNestedCircuit (Pick.toReal center) r R (-1) 1)

/-- The inner agreement circuit of the protective event has its entire
boundary in the real annulus. -/
theorem exists_innerAgreementCircuit_of_protectiveEvent
    {ω : Environment} {a : Lattice} {r R : ℝ} (hω : ω ∈ protectiveEvent a r R) :
    ∃ (κ : ℤ) (γ : List Lattice)
      (C : SignedAgreementCircuit (normalizedHeight ω) κ γ),
      (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus (Pick.toReal a) r R ∧
        Pick.toReal a ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
  rcases hω with A | A
  · obtain ⟨_, γ, _, _, _, C, _, hboundary, _, hin, _⟩ := A
    exact ⟨-1, γ, C, hboundary, hin⟩
  · obtain ⟨_, γ, _, _, _, C, _, hboundary, _, hin, _⟩ := A
    exact ⟨1, γ, C, hboundary, hin⟩

end TorusLimit

def actualContinuousK (ω : Environment) (x : ℝ × ℝ) (r R : ℝ)
    (hshift : r + 1 ≤ R - 1) : ℕ :=
  max (if actualContinuousNestedCircuit ω x r R 1 (-1) then 0 else 1)
    (actualContinuousArmCount ω x (r + 1) (R - 1) hshift)

def continuousSignedK (h : ℤ × ℤ → ℤ) (x : ℝ × ℝ) (r R : ℝ)
    (hshift : r + 1 ≤ R - 1) (s t : ℤ) : ℕ :=
  max (if continuousNestedCircuit h x r R s t then 0 else 1)
    (2 * continuousAgreementArmPairCount h x (r + 1) (R - 1) hshift)

theorem measurable_actualContinuousK (x : ℝ × ℝ) {r R : ℝ}
    (hshift : r + 1 ≤ R - 1) :
    Measurable (fun ω : Environment => actualContinuousK ω x r R hshift) := by
  classical
  have hdef : Measurable (fun ω : Environment =>
      if actualContinuousNestedCircuit ω x r R 1 (-1) then (0 : ℕ) else 1) := by
    exact Measurable.ite (measurableSet_actualContinuousNestedCircuit x r R 1 (-1))
      measurable_const measurable_const
  exact hdef.max (measurable_actualContinuousArmCount x hshift)

theorem two_le_threshold_actualContinuousK_iff (ω : Environment) (x : ℝ × ℝ)
    {r R : ℝ} (hshift : r + 1 ≤ R - 1) {m : ℕ} (hm : 2 ≤ m) :
    m ≤ actualContinuousK ω x r R hshift ↔
      m ≤ actualContinuousArmCount ω x (r + 1) (R - 1) hshift := by
  classical
  unfold actualContinuousK
  split_ifs <;> omega

theorem actualContinuousK_eq_zero_iff (ω : Environment) (x : ℝ × ℝ)
    {r R : ℝ} (hshift : r + 1 ≤ R - 1) :
    actualContinuousK ω x r R hshift = 0 ↔
      actualContinuousNestedCircuit ω x r R 1 (-1) ∧
      actualContinuousArmCount ω x (r + 1) (R - 1) hshift = 0 := by
  classical
  unfold actualContinuousK
  split_ifs with h <;> simp [h]

end
end SquareIce
