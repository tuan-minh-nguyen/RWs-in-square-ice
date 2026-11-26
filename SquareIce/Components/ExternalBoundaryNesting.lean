import SquareIce.Components.SaturatedActualDyadicBand
import SquareIce.Components.CircuitGeometry

/-!
# Actual external boundaries and interval-closed nesting strata

This module attaches genuine signed agreement circuits and exterior-circuit
interiors to the actual component potentials and dual fills.  It does not use
`FullPlaneActualGeometry.fullGeometry` as an E4 geometry: that earlier carrier
has a deliberately dummy constant boundary sign and uses the fill itself as
its interior.

The finite enumeration argument needs a subtle closure condition.  Restricting
to an arbitrary finite set of components can delete an intermediate component
and wrongly make its neighbours consecutive.  `IntervalClosedAt` rules this
out.  The literal same-scale active family is interval-closed at its face,
by radius monotonicity, so its innermost-to-outermost enumeration has
alternating external signs whenever the full DKKLM nesting interface holds.

`DKKLMFullPlaneInterface` is a named external-input clause, not a proved
DKKLM theorem.  The native results construct one common AE package from it
and the existing bounded-component AE event, and transport its conclusion to
all literal same-scale families.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped BigOperators ENNReal Topology
open Finset MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce
namespace Components
namespace Geometry

noncomputable section

variable {ι A V : Type*} [PseudoMetricSpace A]

/-- Every member of a finite index set is active at the distinguished face. -/
def FiniteActiveAt (G : Geometry ι A V) (s : Finset ι) (x : V) : Prop :=
  ∀ c : s, G.Active c.1 x

/-- No active component strictly between two retained components is omitted.
This is exactly what is needed to preserve consecutiveness under reindexing. -/
def IntervalClosedAt (G : Geometry ι A V) (s : Finset ι) (x : V) : Prop :=
  ∀ {c d e : ι}, c ∈ s → d ∈ s →
    G.Active c x → G.Active d x → G.Active e x →
    G.Prec c e → G.Prec e d → e ∈ s

/-- The exterior-interior order on a finite family of components active at
one face.  Only the order relation at that face is used. -/
@[instance_reducible] def intervalLinearOrder (G : Geometry ι A V) (N : DKKLMInput G)
    (x : V) (s : Finset ι) (hs : FiniteActiveAt G s x) : LinearOrder s := by
  classical
  exact
    { le := fun c d => G.interior c.1 ⊆ G.interior d.1
      le_refl := fun _ => Set.Subset.rfl
      le_trans := fun _ _ _ => Set.Subset.trans
      le_antisymm := by
        intro c d hcd hdc
        apply Subtype.ext
        rcases N.nested x (hs c) (hs d) with h | h | h
        · exact h
        · exact False.elim (h.2 hdc)
        · exact False.elim (h.2 hcd)
      le_total := by
        intro c d
        rcases N.nested x (hs c) (hs d) with h | h | h
        · left; rw [h]
        · exact Or.inl h.1
        · exact Or.inr h.1
      toDecidableLE := Classical.decRel _
      toDecidableEq := Classical.decEq _ }

/-- Innermost-to-outermost enumeration of an active finite family. -/
def intervalEnumeration (G : Geometry ι A V) (N : DKKLMInput G)
    (x : V) (s : Finset ι) (hs : FiniteActiveAt G s x) :
    letI := G.intervalLinearOrder N x s hs
    Fin (Fintype.card s) ≃o s := by
  letI := G.intervalLinearOrder N x s hs
  exact Fintype.orderIsoFinOfCardEq _ rfl

lemma intervalEnumeration_prec (G : Geometry ι A V) (N : DKKLMInput G)
    (x : V) (s : Finset ι) (hs : FiniteActiveAt G s x) :
    letI := G.intervalLinearOrder N x s hs
    ∀ {i j : Fin (Fintype.card s)}, i < j →
      G.Prec (G.intervalEnumeration N x s hs i).1
        (G.intervalEnumeration N x s hs j).1 := by
  letI := G.intervalLinearOrder N x s hs
  intro i j hij
  have h := (G.intervalEnumeration N x s hs).lt_iff_lt.mpr hij
  exact h

/-- Alternation of actual exterior signs in an interval-closed finite active
family.  The proof never asserts alternation for an arbitrary reindexing. -/
lemma intervalEnumeration_boundarySign_succ (G : Geometry ι A V)
    (N : DKKLMInput G) (x : V) (s : Finset ι)
    (hs : FiniteActiveAt G s x) (hinterval : IntervalClosedAt G s x) :
    letI := G.intervalLinearOrder N x s hs
    ∀ (i : ℕ) (hi : i + 1 < Fintype.card s),
      G.boundarySign (G.intervalEnumeration N x s hs ⟨i + 1, hi⟩).1 =
        -G.boundarySign (G.intervalEnumeration N x s hs ⟨i, by omega⟩).1 := by
  letI := G.intervalLinearOrder N x s hs
  intro i hi
  apply N.sign_alternation
  refine ⟨hs _, hs _, ?_, ?_⟩
  · exact G.intervalEnumeration_prec N x s hs
      (show (⟨i, by omega⟩ : Fin _) < ⟨i + 1, hi⟩ by
        change i < i + 1
        omega)
  · intro e he hbetween
    have hes : e ∈ s := hinterval
      (G.intervalEnumeration N x s hs ⟨i, by omega⟩).2
      (G.intervalEnumeration N x s hs ⟨i + 1, hi⟩).2
      (hs _) (hs _) he hbetween.1 hbetween.2
    let e' : s := ⟨e, hes⟩
    let k := (G.intervalEnumeration N x s hs).symm e'
    have hleft : G.intervalEnumeration N x s hs ⟨i, by omega⟩ <
        G.intervalEnumeration N x s hs k := by
      have hprec : G.Prec (G.intervalEnumeration N x s hs ⟨i, by omega⟩).1 e := by
        simpa [k, e'] using hbetween.1
      have hnot : ¬ G.interior e ⊆
          G.interior (G.intervalEnumeration N x s hs ⟨i, by omega⟩).1 := hprec.2
      have hle : G.interior (G.intervalEnumeration N x s hs ⟨i, by omega⟩).1 ⊆
          G.interior (G.intervalEnumeration N x s hs k).1 := by
        simpa [k, e'] using hprec.1
      exact ⟨hle, by simpa [k, e'] using hnot⟩
    have hright : G.intervalEnumeration N x s hs k <
        G.intervalEnumeration N x s hs ⟨i + 1, hi⟩ := by
      have hprec : G.Prec e (G.intervalEnumeration N x s hs ⟨i + 1, hi⟩).1 := by
        simpa [k, e'] using hbetween.2
      have hnot : ¬ G.interior (G.intervalEnumeration N x s hs ⟨i + 1, hi⟩).1 ⊆
          G.interior e := hprec.2
      have hle : G.interior (G.intervalEnumeration N x s hs k).1 ⊆
          G.interior (G.intervalEnumeration N x s hs ⟨i + 1, hi⟩).1 := by
        simpa [k, e'] using hprec.1
      exact ⟨hle, by simpa [k, e'] using hnot⟩
    have hik : (⟨i, by omega⟩ : Fin _) < k :=
      (G.intervalEnumeration N x s hs).lt_iff_lt.mp hleft
    have hki : k < (⟨i + 1, hi⟩ : Fin _) :=
      (G.intervalEnumeration N x s hs).lt_iff_lt.mp hright
    change i < (k : ℕ) at hik
    change (k : ℕ) < i + 1 at hki
    omega

end
end Geometry
end Components

namespace ComponentBandBridge
namespace AEActualBandData

open Components ComponentTranslation InfiniteVolume

noncomputable section

variable {D : StationaryModel} {ι : Type*} {B : AEActualBandData D ι}

/-- Every odd seed has a marked representative.  Together with seed
injectivity this makes the marked components exhaustive, rather than an
arbitrary subfamily in which intermediate physical components can disappear. -/
def SeedComplete (B : AEActualBandData D ι) : Prop :=
  ∀ (seed : Lattice) (_hseed : OddFace seed), ∃ i, B.seed i = seed

/-- A seed-saturated odd-face family is complete in the required sense. -/
theorem seedComplete_of_isSeedSaturated
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated) :
    SeedComplete B := by
  intro seed hseed
  exact ⟨⟨seed, hseed⟩, hs ⟨seed, hseed⟩⟩

/-- Actual exterior data on bounded components.  The circuit is in the literal
agreement graph of `normalizedHeight`; the interior is the set entering the
nesting order.  Potentials and fills are not fields and cannot be replaced. -/
structure ActualExternalBoundaries where
  seed_complete : SeedComplete B
  interior : Environment → ι → Set (ℝ × ℝ)
  boundarySign : Environment → ι → ℤ
  boundarySign_values : ∀ ω i, boundarySign ω i = 1 ∨ boundarySign ω i = -1
  circuit : Environment → ι → List Lattice
  signedCircuit : ∀ (ω : Environment) (_hfinite : B.AllFiniteAt ω) (i : ι),
    SignedAgreementCircuit (normalizedHeight ω) (boundarySign ω i) (circuit ω i)
  active_mem_interior : ∀ (ω : Environment) (hfinite : B.AllFiniteAt ω)
    (i : ι) (x : Lattice),
    componentPotential (normalizedHeight ω) (B.seed i) (hfinite i) x ≠ 0 →
    Components.integerToPlane x ∈ interior ω i

namespace ActualExternalBoundaries

variable (E : ActualExternalBoundaries (B := B))

/-- The corrected actual geometry.  Only the exterior interior/sign fields are
new; every potential, fill and radius is the existing actual one. -/
noncomputable def geometry {ω : Environment} (hfinite : B.AllFiniteAt ω) :
    Components.Geometry ι (ℝ × ℝ) Lattice where
  toAmbient := Components.integerToPlane
  potential i := componentPotential (normalizedHeight ω) (B.seed i) (hfinite i)
  fill i := planeFill (normalizedHeight ω) (B.seed i) (hfinite i)
  interior i := E.interior ω i
  boundarySign i := E.boundarySign ω i
  boundarySign_values i := E.boundarySign_values ω i
  fill_bounded i := planeFill_bounded (normalizedHeight ω) (B.seed i) (hfinite i)

@[simp] lemma geometry_radius {ω : Environment} (hfinite : B.AllFiniteAt ω)
    (i : ι) :
    (E.geometry hfinite).radius i =
      dualRadius (normalizedHeight ω) (B.seed i) (hfinite i) := rfl

/-- Correcting the exterior fields does not change any signed component sum. -/
theorem geometry_signedField [Fintype ι] [DecidableEq ι] {ω : Environment}
    (hfinite : B.AllFiniteAt ω) (I : Set ℝ) (x : Lattice) (ε : ι → Bool) :
    (E.geometry hfinite).signedField I x ε =
      (B.fullGeometry hfinite).signedField I x ε := rfl

/-- The actual dual fill and supplied exterior interior discharge planar
support together. -/
theorem geometry_planarSupport {ω : Environment} (hfinite : B.AllFiniteAt ω) :
    Components.PlanarSupportInput (E.geometry hfinite) where
  mem_fill {i x} hx := by
    exact ⟨x, mem_dualFill_of_componentPotential_ne_zero (hfinite i) hx, rfl⟩
  mem_interior {i x} hx := E.active_mem_interior ω hfinite i x hx

/-- Every member of the literal same-scale family is active at its face. -/
lemma finiteActiveAt_components {ω : Environment} (hfinite : B.AllFiniteAt ω)
    (x : Lattice) :
    Components.Geometry.FiniteActiveAt (E.geometry hfinite)
      (B.components x ω) x := by
  intro c
  obtain ⟨hC, hactive, _hlow, _hupper⟩ := B.mem_components.mp c.2
  exact hactive

/-- Radius monotonicity makes the literal same-scale family interval-closed.
This is the geometric fact needed for the same-scale sign-alternation formula. -/
lemma intervalClosedAt_components {ω : Environment} (hfinite : B.AllFiniteAt ω)
    (N : Components.DKKLMInput (E.geometry hfinite)) (x : Lattice) :
    Components.Geometry.IntervalClosedAt (E.geometry hfinite)
      (B.components x ω) x := by
  intro c d e hc hd hac had hae hce hed
  obtain ⟨hcC, _hca, hclow, _hcupper⟩ := B.mem_components.mp hc
  obtain ⟨hdC, _hda, _hdlow, hdupper⟩ := B.mem_components.mp hd
  apply B.mem_components.mpr
  refine ⟨hfinite e, hae, ?_, ?_⟩
  · have hle := (E.geometry hfinite).radius_le_of_prec N hac hae hce
    simp only [geometry_radius] at hle
    exact lt_of_lt_of_le hclow hle
  · have hle := (E.geometry hfinite).radius_le_of_prec N hae had hed
    simp only [geometry_radius] at hle
    exact hle.trans hdupper

/-- Proposition of innermost-to-outermost sign alternation on the actual
finite family in one radius band `(scale, 2*scale]`. -/
def SameScaleAlternationAt {ω : Environment} (hfinite : B.AllFiniteAt ω)
    (N : Components.DKKLMInput (E.geometry hfinite)) (x : Lattice) : Prop :=
  let G := E.geometry hfinite
  let s := B.components x ω
  let hs := E.finiteActiveAt_components hfinite x
  letI := G.intervalLinearOrder N x s hs
  ∀ (i : ℕ) (hi : i + 1 < Fintype.card s),
    E.boundarySign ω (G.intervalEnumeration N x s hs ⟨i + 1, hi⟩).1 =
      -E.boundarySign ω (G.intervalEnumeration N x s hs ⟨i, by omega⟩).1

/-- The same-scale alternating-sign formula is a native consequence of the
full nesting input and radius monotonicity. -/
theorem sameScale_boundarySign_succ {ω : Environment}
    (hfinite : B.AllFiniteAt ω) (N : Components.DKKLMInput (E.geometry hfinite))
    (x : Lattice) : E.SameScaleAlternationAt hfinite N x := by
  unfold SameScaleAlternationAt
  let G := E.geometry hfinite
  let s := B.components x ω
  let hs := E.finiteActiveAt_components hfinite x
  letI := G.intervalLinearOrder N x s hs
  exact G.intervalEnumeration_boundarySign_succ N x s hs
    (E.intervalClosedAt_components hfinite N x)

end ActualExternalBoundaries

/-- Exact external E4/full-plane interface clause for the supplied actual
geometry.  It includes the manuscript's bounded-level-line/tree conclusions at
all faces, after the finite-volume-to-full-plane transfer.  This is an input,
not a theorem obtained from finite circuits or from Definition 20.1 alone. -/
def DKKLMFullPlaneInterface (E : ActualExternalBoundaries (B := B)) : Prop :=
  ∀ᵐ ω ∂D.π, ∀ hfinite : B.AllFiniteAt ω,
    Components.DKKLMInput (E.geometry hfinite)

/-- On one probability-one event, every marked component is finite and the
actual corrected geometry simultaneously has planar support and the complete
E4 nesting/alternation interface. -/
theorem ae_allFiniteAt_and_dkklmInterface (E : ActualExternalBoundaries (B := B))
    (hE : DKKLMFullPlaneInterface (B := B) E) :
    ∀ᵐ ω ∂D.π, ∃ hfinite : B.AllFiniteAt ω,
      Components.PlanarSupportInput (E.geometry hfinite) ∧
      Components.DKKLMInput (E.geometry hfinite) := by
  filter_upwards [B.ae_allFiniteAt, hE] with ω hfinite hnesting
  exact ⟨hfinite, E.geometry_planarSupport hfinite, hnesting hfinite⟩

/-- One common probability-one event supports simultaneous bounded components,
full nesting and alternating signs on every literal same-scale active family. -/
theorem ae_sameScale_boundarySign_succ (E : ActualExternalBoundaries (B := B))
    (hE : DKKLMFullPlaneInterface (B := B) E) :
    ∀ᵐ ω ∂D.π, ∃ hfinite : B.AllFiniteAt ω,
      ∃ N : Components.DKKLMInput (E.geometry hfinite), ∀ x : Lattice,
        E.SameScaleAlternationAt hfinite N x := by
  filter_upwards [B.ae_allFiniteAt, hE] with ω hfinite hnesting
  exact ⟨hfinite, hnesting hfinite, fun x =>
    E.sameScale_boundarySign_succ hfinite (hnesting hfinite) x⟩

end
end AEActualBandData
end ComponentBandBridge
end SquareIce
