import SquareIce.RaySpinka.Exploration.SourceSimpleSaturation
import SquareIce.RaySpinka.Exploration.GenuineTrace
import SquareIce.RaySpinka.Estimates.Cor42Geometry

set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# Source-simple exploration on zero-normalized current heights

The catalogue in `RaySpinkaSourceSimpleCatalogue` selects the next source
simple essential child, or stops exactly when there is no such child.  This
module runs that selector recursively.  After every selected child it performs
the constant vertical shift which makes the new circuit height zero, as in
Section 4.2 of Ray--Spinka.  The selected unshifted level remains available
through `selectedChild`; it is not identified with the normalized level.

No raw-catalogue selector, fixed finite list of circuits, survival condition,
or product probability law is used here.
-/

namespace SquareIce.RaySpinka.SourceSimpleRecursion

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleSaturation
open SquareIce.RaySpinka.Cor42Geometry
open SquareIce.RaySpinka.AdaptiveShellSaturation
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- A current height whose revealed boundary circuit has exact height zero.
The height function is part of the state: a vertical shift changes it without
changing the underlying nested geometric certificate. -/
structure ShiftedCurrent (v : ℤ × ℤ) where
  currentHeight : ℤ × ℤ → ℤ
  root : EssentialLoopDatum currentHeight v
  root_height : root.height = 0

/-- Normalize an arbitrary essential parent at zero by the constant vertical
shift `-parent.height`.  The division is exact because every essential level
is even. -/
noncomputable def ShiftedCurrent.ofRoot {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) : ShiftedCurrent v where
  currentHeight := verticalHeightShift (-(parent.height / 2)) h
  root := shiftEssentialLoopDatum parent (-(parent.height / 2))
  root_height := by
    change parent.height + 2 * (-(parent.height / 2)) = 0
    have hp := parent.height_even
    omega

@[simp] lemma ShiftedCurrent.ofRoot_root_enclosed {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) :
    (ShiftedCurrent.ofRoot parent).root.certificate.enclosed =
      parent.certificate.enclosed := by
  simp [ShiftedCurrent.ofRoot]

@[simp] lemma ShiftedCurrent.ofRoot_root_circuit {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) :
    (ShiftedCurrent.ofRoot parent).root.certificate.circuit =
      parent.certificate.circuit := by
  simp [ShiftedCurrent.ofRoot]

/-- The actual current value on the revealed circuit is zero. -/
theorem ShiftedCurrent.currentHeight_on_circuit (s : ShiftedCurrent v)
    {z : ℤ × ℤ} (hz : z ∈ s.root.certificate.circuit) :
    s.currentHeight z = 0 := by
  rw [s.root.exact_level z hz, s.root_height]

/-- The selected source-simple child before the vertical normalization. -/
def selectedChild (s : ShiftedCurrent v)
    (γ : SourceSimpleEligibleChild s.root) :
    EssentialLoopDatum s.currentHeight v :=
  EssentialLoopDatum.ofGeometry γ.1 s.root γ.2.1

@[simp] lemma selectedChild_enclosed (s : ShiftedCurrent v)
    (γ : SourceSimpleEligibleChild s.root) :
    (selectedChild s γ).certificate.enclosed = γ.1.enclosed := rfl

@[simp] lemma selectedChild_circuit (s : ShiftedCurrent v)
    (γ : SourceSimpleEligibleChild s.root) :
    (selectedChild s γ).certificate.circuit = γ.1.circuit := rfl

@[simp] lemma selectedChild_height (s : ShiftedCurrent v)
    (γ : SourceSimpleEligibleChild s.root) :
    (selectedChild s γ).height = circuitHeight γ.1 s.currentHeight := rfl

/-- The selected child is an actual `±2` inward transition. -/
theorem selectedChild_step (s : ShiftedCurrent v)
    (γ : SourceSimpleEligibleChild s.root) :
    EssentialLoopStep s.root (selectedChild s γ) :=
  EssentialLoopDatum.ofGeometry_step γ.1 s.root γ.2.1

/-- Its unshifted integer level is exactly two units from the zero current
level. -/
theorem selectedChild_abs_height (s : ShiftedCurrent v)
    (γ : SourceSimpleEligibleChild s.root) :
    |(selectedChild s γ).height| = 2 := by
  have h := (selectedChild_step s γ).1
  rwa [s.root_height, sub_zero] at h

/-- Run one source-simple selection and normalize its exact level to zero. -/
noncomputable def shiftedCurrentOfSelection (s : ShiftedCurrent v)
    (γ : SourceSimpleEligibleChild s.root) : ShiftedCurrent v :=
  ShiftedCurrent.ofRoot (selectedChild s γ)

@[simp] lemma shiftedCurrentOfSelection_enclosed (s : ShiftedCurrent v)
    (γ : SourceSimpleEligibleChild s.root) :
    (shiftedCurrentOfSelection s γ).root.certificate.enclosed = γ.1.enclosed := by
  simp [shiftedCurrentOfSelection]

@[simp] lemma shiftedCurrentOfSelection_circuit (s : ShiftedCurrent v)
    (γ : SourceSimpleEligibleChild s.root) :
    (shiftedCurrentOfSelection s γ).root.certificate.circuit = γ.1.circuit := by
  simp [shiftedCurrentOfSelection]

/-- The normalized current height is the old height minus the exact selected
integer level at every ambient vertex. -/
theorem shiftedCurrentOfSelection_apply (s : ShiftedCurrent v)
    (γ : SourceSimpleEligibleChild s.root) (z : ℤ × ℤ) :
    (shiftedCurrentOfSelection s γ).currentHeight z =
      s.currentHeight z - (selectedChild s γ).height := by
  change s.currentHeight z + 2 * (-((selectedChild s γ).height / 2)) =
    s.currentHeight z - (selectedChild s γ).height
  have hq := (selectedChild s γ).height_even
  omega

/-- The source-simple next-state operation.  `none` is the genuine no-child
stop; no continuation sample is inserted. -/
noncomputable def sourceSimpleNext? (s : ShiftedCurrent v) : Option (ShiftedCurrent v) :=
  (sourceSimpleOutermostChild? s.root).map (shiftedCurrentOfSelection s)

@[simp] theorem sourceSimpleNext?_eq_none_iff (s : ShiftedCurrent v) :
    sourceSimpleNext? s = none ↔
      ∀ δ : LoopGeometry v, ¬ SimpleDiagonalChildGeometry δ s.root := by
  rw [sourceSimpleNext?, Option.map_eq_none_iff,
    sourceSimpleOutermostChild?_none_iff]

theorem sourceSimpleNext?_eq_some_iff (s : ShiftedCurrent v) (t : ShiftedCurrent v) :
    sourceSimpleNext? s = some t ↔
      ∃ γ : SourceSimpleEligibleChild s.root,
        sourceSimpleOutermostChild? s.root = some γ ∧
          shiftedCurrentOfSelection s γ = t := by
  simp [sourceSimpleNext?, eq_comm]

/-- The next revealed domain lies in the current domain. -/
theorem sourceSimpleNext?_enclosed_subset {s t : ShiftedCurrent v}
    (hnext : sourceSimpleNext? s = some t) :
    t.root.certificate.enclosed ⊆ s.root.certificate.enclosed := by
  obtain ⟨γ, hγ, rfl⟩ := (sourceSimpleNext?_eq_some_iff s t).mp hnext
  exact γ.2.1.1

/-- The genuinely stopped finite trace on successively shifted heights. -/
noncomputable def sourceSimpleShiftedTrace : ℕ → ShiftedCurrent v → List (ShiftedCurrent v)
  | 0, _ => []
  | fuel + 1, s =>
      match sourceSimpleNext? s with
      | none => []
      | some t => t :: sourceSimpleShiftedTrace fuel t

@[simp] lemma sourceSimpleShiftedTrace_zero (s : ShiftedCurrent v) :
    sourceSimpleShiftedTrace 0 s = [] := rfl

lemma sourceSimpleShiftedTrace_eq_nil_of_none {s : ShiftedCurrent v} {fuel : ℕ}
    (hnone : sourceSimpleNext? s = none) :
    sourceSimpleShiftedTrace (fuel + 1) s = [] := by
  rw [sourceSimpleShiftedTrace, hnone]

lemma sourceSimpleShiftedTrace_eq_cons {s t : ShiftedCurrent v} {fuel : ℕ}
    (hnext : sourceSimpleNext? s = some t) :
    sourceSimpleShiftedTrace (fuel + 1) s =
      t :: sourceSimpleShiftedTrace fuel t := by
  rw [sourceSimpleShiftedTrace, hnext]

/-- Stopping at the trace head means exactly that no source-simple eligible
child exists. -/
theorem sourceSimpleShiftedTrace_eq_nil_iff {s : ShiftedCurrent v} {fuel : ℕ} :
    sourceSimpleShiftedTrace (fuel + 1) s = [] ↔
      ∀ δ : LoopGeometry v, ¬ SimpleDiagonalChildGeometry δ s.root := by
  cases hnext : sourceSimpleNext? s with
  | none =>
      rw [sourceSimpleShiftedTrace_eq_nil_of_none hnext]
      exact iff_of_true rfl ((sourceSimpleNext?_eq_none_iff s).mp hnext)
  | some t =>
      rw [sourceSimpleShiftedTrace_eq_cons hnext]
      constructor
      · intro h; contradiction
      · intro hno
        have hn : sourceSimpleNext? s = none :=
          (sourceSimpleNext?_eq_none_iff s).mpr hno
        rw [hn] at hnext
        contradiction

@[simp] lemma sourceSimpleShiftedTrace_length_le (fuel : ℕ) (s : ShiftedCurrent v) :
    (sourceSimpleShiftedTrace fuel s).length ≤ fuel := by
  induction fuel generalizing s with
  | zero => simp
  | succ fuel ih =>
      cases hnext : sourceSimpleNext? s with
      | none => simp [sourceSimpleShiftedTrace_eq_nil_of_none hnext]
      | some t =>
          rw [sourceSimpleShiftedTrace_eq_cons hnext]
          simp only [List.length_cons, Nat.add_le_add_iff_right]
          exact ih t

/-- Every domain visible in the trace is contained in the current root. -/
theorem sourceSimpleShiftedTrace_all_subset (fuel : ℕ) (s : ShiftedCurrent v)
    {t : ShiftedCurrent v} (ht : t ∈ sourceSimpleShiftedTrace fuel s) :
    t.root.certificate.enclosed ⊆ s.root.certificate.enclosed := by
  induction fuel generalizing s with
  | zero => simp at ht
  | succ fuel ih =>
      cases hnext : sourceSimpleNext? s with
      | none => simp [sourceSimpleShiftedTrace_eq_nil_of_none hnext] at ht
      | some u =>
          rw [sourceSimpleShiftedTrace_eq_cons hnext] at ht
          simp only [List.mem_cons] at ht
          rcases ht with rfl | ht
          · exact sourceSimpleNext?_enclosed_subset hnext
          · exact (ih u ht).trans (sourceSimpleNext?_enclosed_subset hnext)

/-- Every visible trace domain is nested in its predecessors' domains. -/
theorem sourceSimpleShiftedTrace_nested (fuel : ℕ) (s : ShiftedCurrent v) :
    NestedDomainChain (sourceSimpleShiftedTrace fuel s |>.map
      fun t => t.root.certificate.enclosed) := by
  induction fuel generalizing s with
  | zero => exact trivial
  | succ fuel ih =>
      cases hnext : sourceSimpleNext? s with
      | none =>
          rw [sourceSimpleShiftedTrace_eq_nil_of_none hnext]
          exact trivial
      | some t =>
          rw [sourceSimpleShiftedTrace_eq_cons hnext]
          simp only [List.map_cons]
          refine ⟨?_, ih t⟩
          intro D hD
          simp only [List.mem_map] at hD
          obtain ⟨u, hu, rfl⟩ := hD
          exact sourceSimpleShiftedTrace_all_subset fuel t hu

/-- Consecutive trace domains are nested, with the current root included at
the head. -/
theorem sourceSimpleShiftedTrace_isChain (fuel : ℕ) (s : ShiftedCurrent v) :
    List.IsChain (fun a b : ShiftedCurrent v =>
      b.root.certificate.enclosed ⊆ a.root.certificate.enclosed)
      (s :: sourceSimpleShiftedTrace fuel s) := by
  induction fuel generalizing s with
  | zero => simp
  | succ fuel ih =>
      cases hnext : sourceSimpleNext? s with
      | none => simp [sourceSimpleShiftedTrace_eq_nil_of_none hnext]
      | some t =>
          rw [sourceSimpleShiftedTrace_eq_cons hnext]
          exact List.isChain_cons_cons.mpr
            ⟨sourceSimpleNext?_enclosed_subset hnext, ih t⟩

/-- Selection determined by a specified raw outermost source-simple child has
exactly its domain and exact unshifted circuit height. -/
theorem selected_domain_and_height_of_rawOutermost {s : ShiftedCurrent v}
    {δ : LoopGeometry v} {γ : SourceSimpleEligibleChild s.root}
    (houter : SourceOutermostChild δ s.root) (hδs : SimpleDiagonalLoop δ)
    (hγ : sourceSimpleOutermostChild? s.root = some γ) :
    γ.1.enclosed = δ.enclosed ∧
      circuitHeight γ.1 s.currentHeight = circuitHeight δ s.currentHeight := by
  have hδ : SimpleDiagonalChildGeometry δ s.root := ⟨houter.1, hδs⟩
  have hmax : ∀ η : LoopGeometry v, SimpleDiagonalChildGeometry η s.root →
      η.enclosed ⊆ δ.enclosed := fun η hη => houter.2 η hη.1
  exact ⟨sourceSimpleOutermostChild?_enclosed_eq_of_maximum hδ hmax hγ,
    sourceSimpleOutermostChild?_height_eq_of_maximum hδ hmax hγ⟩

/-- One-step stopped-history stability on the shifted current heights.  The
old circuit remains raw outermost under an allowed shell resampling; the
source-simple selector then chooses the same enclosed domain and the same
unshifted sign/level before normalization. -/
theorem exists_sourceSimpleNext_shellResampling {s t : ShiftedCurrent v}
    {δ : LoopGeometry v}
    (houter : SourceOutermostChild δ s.root) (hδs : SimpleDiagonalLoop δ)
    (hdomains : t.root.certificate.enclosed = s.root.certificate.enclosed)
    (hexteriors : t.root.certificate.exterior = s.root.certificate.exterior)
    (hR : ShellResampling δ s.currentHeight t.currentHeight) :
    ∃ ε : SourceSimpleEligibleChild t.root,
      sourceSimpleNext? t = some (shiftedCurrentOfSelection t ε) ∧
      (shiftedCurrentOfSelection t ε).root.certificate.enclosed = δ.enclosed ∧
      circuitHeight ε.1 t.currentHeight = circuitHeight δ s.currentHeight := by
  have houter' : SourceSimpleOutermostChild δ t.root :=
    sourceSimpleOutermostChild_shellResampling houter hδs hdomains hexteriors
      (by rw [t.root_height, s.root_height]) hR
  have hδ' : EssentialChildGeometry δ t.root := houter'.1.1
  have hδsimple : SimpleDiagonalChildGeometry δ t.root := ⟨hδ', hδs⟩
  have hmax : ∀ η : LoopGeometry v, SimpleDiagonalChildGeometry η t.root →
      η.enclosed ⊆ δ.enclosed := fun η hη => houter'.2 η hη
  cases hnext : sourceSimpleOutermostChild? t.root with
  | none =>
      exact ((sourceSimpleOutermostChild?_none_iff t.root).mp hnext δ hδsimple).elim
  | some ε =>
      refine ⟨ε, ?_, ?_, ?_⟩
      · simp [sourceSimpleNext?, hnext]
      · simpa only [shiftedCurrentOfSelection_enclosed] using
          sourceSimpleOutermostChild?_enclosed_eq_of_maximum hδsimple hmax hnext
      · calc
          circuitHeight ε.1 t.currentHeight = circuitHeight δ t.currentHeight :=
            sourceSimpleOutermostChild?_height_eq_of_maximum hδsimple hmax hnext
          _ = circuitHeight δ s.currentHeight := by
            exact hR.2 _ (List.head_mem δ.circuit_ne)

end
end SquareIce.RaySpinka.SourceSimpleRecursion
