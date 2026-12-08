import SquareIce.Probability.RaySpinkaSourceSimpleRecursion
import SquareIce.Probability.RaySpinkaActualReflection

set_option warningAsError true

/-!
# Recursive reflection for source-simple exploration

Reflection inside the current domain preserves the list of admissible
enclosed domains. Selecting the domain before its representative fixes
the choice under reflection. We obtain the same sequence of domains
and the opposite signs at every depth.
-/

namespace SquareIce.RaySpinka.SourceSimpleRecursiveReflection

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleRecursion
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- The exact pointwise formula for the zero normalization of a root. -/
theorem shiftedCurrentOfRoot_apply {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (z : ℤ × ℤ) :
    (ShiftedCurrent.ofRoot parent).currentHeight z = h z - parent.height := by
  change h z + 2 * (-(parent.height / 2)) = h z - parent.height
  have hp := parent.height_even
  omega

/-- Two zero-normalized currents have the same root domain and their heights
are negations inside that domain. Values outside the root are deliberately
not constrained: they are invisible to every later source-simple child. -/
def CurrentReflection (s s' : ShiftedCurrent v) : Prop :=
  s'.root.certificate.enclosed = s.root.certificate.enclosed ∧
    ∀ z ∈ s.root.certificate.enclosed,
      s'.currentHeight z = -s.currentHeight z

lemma CurrentReflection.symm {s s' : ShiftedCurrent v}
    (hR : CurrentReflection s s') : CurrentReflection s' s := by
  refine ⟨hR.1.symm, ?_⟩
  intro z hz
  rw [hR.1] at hz
  rw [hR.2 z hz, neg_neg]

lemma circuitHeight_reflected_of_currentReflection {s s' : ShiftedCurrent v}
    (hR : CurrentReflection s s') {γ : LoopGeometry v}
    (hγ : γ.enclosed ⊆ s.root.certificate.enclosed) :
    circuitHeight γ s'.currentHeight = -circuitHeight γ s.currentHeight := by
  unfold circuitHeight
  apply hR.2
  exact hγ (γ.circuit_subset _ (List.head_mem γ.circuit_ne))

/-- Source-simple eligibility is transported by reflection inside the current
root. Only the parent enclosure and its zero level enter the proof. -/
theorem simpleDiagonalChildGeometry_reflect {s s' : ShiftedCurrent v}
    (hR : CurrentReflection s s') {γ : LoopGeometry v}
    (hγ : SimpleDiagonalChildGeometry γ s.root) :
    SimpleDiagonalChildGeometry γ s'.root := by
  have hsub : γ.enclosed ⊆ s.root.certificate.enclosed := hγ.1.1
  have hc := circuitHeight_reflected_of_currentReflection hR hsub
  refine ⟨⟨?_, ?_, ?_⟩, hγ.2⟩
  · rw [hR.1]
    exact hsub
  · rw [s'.root_height, hc]
    have hold := hγ.1.2.1
    rw [s.root_height] at hold
    simpa using hold
  · intro z hz
    have hzγ : z ∈ γ.enclosed := γ.circuit_subset z hz
    have hzR := hR.2 z (hsub hzγ)
    rw [hzR, hγ.1.2.2 z hz, hc]

/-- Source-simple eligibility is exactly transported in both directions. -/
theorem simpleDiagonalChildGeometry_reflect_iff {s s' : ShiftedCurrent v}
    (hR : CurrentReflection s s') (γ : LoopGeometry v) :
    SimpleDiagonalChildGeometry γ s'.root ↔
      SimpleDiagonalChildGeometry γ s.root :=
  ⟨simpleDiagonalChildGeometry_reflect hR.symm,
    simpleDiagonalChildGeometry_reflect hR⟩

/-- A source-simple outermost loop remains source-simple outermost after
reflection. There is no comparison with raw non-simple competitors. -/
theorem sourceSimpleOutermostChild_reflect {s s' : ShiftedCurrent v}
    (hR : CurrentReflection s s') {δ : LoopGeometry v}
    (hδ : SourceSimpleOutermostChild δ s.root) :
    SourceSimpleOutermostChild δ s'.root := by
  refine ⟨(simpleDiagonalChildGeometry_reflect_iff hR δ).mpr hδ.1, ?_⟩
  intro η hη
  exact hδ.2 η ((simpleDiagonalChildGeometry_reflect_iff hR η).mp hη)

/-- Reflection preserves the selected domain and reverses the exact
unshifted level. -/
theorem sourceSimpleOutermostChild?_reflect_eq {s s' : ShiftedCurrent v}
    (hR : CurrentReflection s s') {γ : SourceSimpleEligibleChild s.root}
    {ε : SourceSimpleEligibleChild s'.root}
    (hγ : sourceSimpleOutermostChild? s.root = some γ)
    (hε : sourceSimpleOutermostChild? s'.root = some ε) :
    ε.1.enclosed = γ.1.enclosed ∧
      circuitHeight ε.1 s'.currentHeight = -circuitHeight γ.1 s.currentHeight := by
  have hγ' : SimpleDiagonalChildGeometry γ.1 s'.root :=
    (simpleDiagonalChildGeometry_reflect_iff hR γ.1).mpr γ.2
  have hdom := sourceSimpleOutermostChild?_enclosed_eq_of_eligible_iff
    (fun θ => (simpleDiagonalChildGeometry_reflect_iff hR θ).symm) hγ hε
  refine ⟨hdom, ?_⟩
  calc
    circuitHeight ε.1 s'.currentHeight = circuitHeight γ.1 s'.currentHeight :=
      simpleDiagonalChildHeightUnique s'.root ε.1 γ.1 ε.2 hγ' hdom
    _ = -circuitHeight γ.1 s.currentHeight :=
      circuitHeight_reflected_of_currentReflection hR γ.2.1.1

/-- Reflection cannot create a child where the old source-simple catalogue
stopped, nor remove one where it did not stop. -/
theorem sourceSimpleOutermostChild?_isNone_reflect_iff {s s' : ShiftedCurrent v}
    (hR : CurrentReflection s s') :
    sourceSimpleOutermostChild? s'.root = none ↔
      sourceSimpleOutermostChild? s.root = none := by
  rw [sourceSimpleOutermostChild?_none_iff, sourceSimpleOutermostChild?_none_iff]
  constructor
  · intro hnone γ hγ
    exact hnone γ ((simpleDiagonalChildGeometry_reflect_iff hR γ).mpr hγ)
  · intro hnone γ hγ
    exact hnone γ ((simpleDiagonalChildGeometry_reflect_iff hR γ).mp hγ)

end
end SquareIce.RaySpinka.SourceSimpleRecursiveReflection

namespace SquareIce.RaySpinka.SourceSimpleRecursiveReflection

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleRecursion
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- The intended outermost-source-loop fact, required only on the actual
selected path. A stopping path needs no further geometric premise. This is
recursive existential nesting on simple `×`-loops, not a raw descendant
 envelope and not a universally quantified raw-child condition. -/
def SelectedPathGeometry : ℕ → ShiftedCurrent v → Prop
  | 0, _ => True
  | _n + 1, s =>
      ∀ γ : SourceSimpleEligibleChild s.root,
        sourceSimpleOutermostChild? s.root = some γ →
          SourceSimpleOutermostChild γ.1 s.root ∧
            SelectedPathGeometry _n (shiftedCurrentOfSelection s γ)

lemma selectedPathGeometry_zero (s : ShiftedCurrent v) :
    SelectedPathGeometry 0 s := trivial

lemma selectedPathGeometry_succ {n : ℕ} {s : ShiftedCurrent v}
    (hg : SelectedPathGeometry (n + 1) s)
    {γ : SourceSimpleEligibleChild s.root}
    (hγ : sourceSimpleOutermostChild? s.root = some γ) :
    SourceSimpleOutermostChild γ.1 s.root ∧
      SelectedPathGeometry n (shiftedCurrentOfSelection s γ) :=
  hg γ hγ

/-- The unshifted level of each transition in a list of normalized currents.
Reading the next root circuit in the preceding height retains the exact sign
which the next state's zero normalization forgets. -/
def sourceSimpleLevelSequence (s : ShiftedCurrent v) :
    List (ShiftedCurrent v) → List ℤ
  | [] => []
  | t :: L =>
      circuitHeight (essentialGeometry t.root) s.currentHeight ::
        sourceSimpleLevelSequence t L

/-- Reflection fixes the new root domain and reverses the new unshifted level
at one source-simple step. -/
theorem currentReflection_shiftedCurrentOfSelection {s s' : ShiftedCurrent v}
    (hR : CurrentReflection s s') {γ : SourceSimpleEligibleChild s.root}
    {ε : SourceSimpleEligibleChild s'.root}
    (hγ : sourceSimpleOutermostChild? s.root = some γ)
    (hε : sourceSimpleOutermostChild? s'.root = some ε) :
    CurrentReflection (shiftedCurrentOfSelection s γ)
        (shiftedCurrentOfSelection s' ε) ∧
      circuitHeight ε.1 s'.currentHeight = -circuitHeight γ.1 s.currentHeight := by
  obtain ⟨hdom, hlevel⟩ := sourceSimpleOutermostChild?_reflect_eq hR hγ hε
  refine ⟨⟨?_, ?_⟩, hlevel⟩
  · simpa only [shiftedCurrentOfSelection_enclosed] using hdom
  · intro z hz
    have hzγ : z ∈ γ.1.enclosed := by
      simpa only [shiftedCurrentOfSelection_enclosed] using hz
    rw [shiftedCurrentOfSelection_apply, shiftedCurrentOfSelection_apply]
    change s'.currentHeight z - circuitHeight ε.1 s'.currentHeight =
      -(s.currentHeight z - circuitHeight γ.1 s.currentHeight)
    rw [hR.2 z (γ.2.1.1 hzγ), hlevel]
    ring

/-- Reflection inside the current domain preserves every later enclosed
domain and negates every later unshifted transition level. -/
theorem sourceSimpleShiftedTrace_reflect_covariance (fuel : ℕ)
    {s s' : ShiftedCurrent v} (hR : CurrentReflection s s') :
    (sourceSimpleShiftedTrace fuel s').map
        (fun t => t.root.certificate.enclosed) =
      (sourceSimpleShiftedTrace fuel s).map
        (fun t => t.root.certificate.enclosed) ∧
    sourceSimpleLevelSequence s' (sourceSimpleShiftedTrace fuel s') =
      (sourceSimpleLevelSequence s (sourceSimpleShiftedTrace fuel s)).map
        (fun q => -q) := by
  induction fuel generalizing s s' with
  | zero => exact ⟨rfl, rfl⟩
  | succ fuel ih =>
      cases hγ : sourceSimpleOutermostChild? s.root with
      | none =>
          have hε : sourceSimpleOutermostChild? s'.root = none :=
            (sourceSimpleOutermostChild?_isNone_reflect_iff hR).mpr hγ
          have hnil : sourceSimpleShiftedTrace (fuel + 1) s = [] :=
            sourceSimpleShiftedTrace_eq_nil_of_none (by simp [sourceSimpleNext?, hγ])
          have hnil' : sourceSimpleShiftedTrace (fuel + 1) s' = [] :=
            sourceSimpleShiftedTrace_eq_nil_of_none (by simp [sourceSimpleNext?, hε])
          rw [hnil, hnil']
          exact ⟨rfl, rfl⟩
      | some γ =>
          cases hε : sourceSimpleOutermostChild? s'.root with
          | none =>
              have hn := (sourceSimpleOutermostChild?_isNone_reflect_iff hR).mp hε
              rw [hγ] at hn
              contradiction
          | some ε =>
              obtain ⟨hnextR, hlevel⟩ :=
                currentReflection_shiftedCurrentOfSelection hR hγ hε
              have hnext : sourceSimpleNext? s =
                  some (shiftedCurrentOfSelection s γ) := by
                simp [sourceSimpleNext?, hγ]
              have hnext' : sourceSimpleNext? s' =
                  some (shiftedCurrentOfSelection s' ε) := by
                simp [sourceSimpleNext?, hε]
              rw [sourceSimpleShiftedTrace_eq_cons hnext,
                sourceSimpleShiftedTrace_eq_cons hnext']
              obtain ⟨hdomains, hlevels⟩ := ih hnextR
              simp only [List.map_cons, sourceSimpleLevelSequence,
                List.cons.injEq]
              refine ⟨⟨?_, hdomains⟩, ⟨?_, hlevels⟩⟩
              · exact hnextR.1
              · change circuitHeight ε.1 s'.currentHeight =
                  -circuitHeight γ.1 s.currentHeight
                exact hlevel

end
end SquareIce.RaySpinka.SourceSimpleRecursiveReflection

namespace SquareIce.RaySpinka.SourceSimpleRecursiveReflection

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleRecursion
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Boolean signs of the exact unshifted source levels. -/
def sourceSimpleSignSequence (s : ShiftedCurrent v)
    (L : List (ShiftedCurrent v)) : List Bool :=
  (sourceSimpleLevelSequence s L).map fun q => decide (0 < q)

/-- Every level occurring on an actual source-simple shifted trace is one of
the source's two exact transitions `±2`. -/
theorem sourceSimpleLevelSequence_abs (fuel : ℕ) (s : ShiftedCurrent v) :
    ∀ q ∈ sourceSimpleLevelSequence s (sourceSimpleShiftedTrace fuel s), |q| = 2 := by
  induction fuel generalizing s with
  | zero => simp [sourceSimpleLevelSequence]
  | succ fuel ih =>
      cases hγ : sourceSimpleOutermostChild? s.root with
      | none =>
          have hnil : sourceSimpleShiftedTrace (fuel + 1) s = [] :=
            sourceSimpleShiftedTrace_eq_nil_of_none (by simp [sourceSimpleNext?, hγ])
          simp [hnil, sourceSimpleLevelSequence]
      | some γ =>
          have hnext : sourceSimpleNext? s =
              some (shiftedCurrentOfSelection s γ) := by
            simp [sourceSimpleNext?, hγ]
          rw [sourceSimpleShiftedTrace_eq_cons hnext]
          intro q hq
          simp only [sourceSimpleLevelSequence, List.mem_cons] at hq
          rcases hq with rfl | hq
          · change |circuitHeight γ.1 s.currentHeight| = 2
            exact selectedChild_abs_height s γ
          · exact ih (shiftedCurrentOfSelection s γ) q hq

lemma sign_neg_of_abs_two {q : ℤ} (hq : |q| = 2) :
    decide (0 < -q) = !decide (0 < q) := by
  have hq' : q = 2 ∨ q = -2 := by
    rcases (abs_eq (by omega : (0 : ℤ) ≤ 2)).mp hq with h | h <;> omega
  rcases hq' with rfl | rfl <;> decide

lemma map_sign_neg_of_abs_two {L : List ℤ}
    (hL : ∀ q ∈ L, |q| = 2) :
    L.map (fun q => decide (0 < -q)) = L.map (fun q => !decide (0 < q)) := by
  induction L with
  | nil => rfl
  | cons q L ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨sign_neg_of_abs_two (hL q (by simp)),
        ih (fun r hr => hL r (by simp [hr]))⟩

/-- The fair-sign observable on the whole source-simple suffix is exactly
reversed by reflection, while its length and all transition positions are
preserved by the preceding level/domain covariance theorem. -/
theorem sourceSimpleSignSequence_reflect_covariance (fuel : ℕ)
    {s s' : ShiftedCurrent v} (hR : CurrentReflection s s') :
    sourceSimpleSignSequence s' (sourceSimpleShiftedTrace fuel s') =
      (sourceSimpleSignSequence s (sourceSimpleShiftedTrace fuel s)).map not := by
  unfold sourceSimpleSignSequence
  rw [(sourceSimpleShiftedTrace_reflect_covariance fuel hR).2,
    List.map_map, List.map_map]
  simp only [Function.comp_def]
  exact map_sign_neg_of_abs_two (sourceSimpleLevelSequence_abs fuel s)

/-- Recertify an essential parent after the literal source reflection
`h' = 2H-h` inside its enclosure. The parent circuit and its level `H` stay
fixed, as required when reflection begins below an already explored prefix. -/
def reflectedRoot {h : ℤ × ℤ → ℤ} (parent : EssentialLoopDatum h v)
    (h' : ℤ × ℤ → ℤ)
    (hR : ∀ z ∈ parent.certificate.enclosed, h' z = 2 * parent.height - h z) :
    EssentialLoopDatum h' v where
  certificate := (essentialGeometry parent).recertify h' (by
    intro z hz
    have hz' : z ∈ parent.certificate.circuit := hz
    have hzD := parent.certificate.circuit_subset z hz'
    rw [hR z hzD, parent.exact_level z hz']
    have hp := parent.height_even
    omega)
  height := parent.height
  exact_level := by
    intro z hz
    have hz' : z ∈ parent.certificate.circuit := hz
    have hzD := parent.certificate.circuit_subset z hz'
    rw [hR z hzD, parent.exact_level z hz']
    ring

@[simp] lemma reflectedRoot_enclosed {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (h' : ℤ × ℤ → ℤ)
    (hR : ∀ z ∈ parent.certificate.enclosed, h' z = 2 * parent.height - h z) :
    (reflectedRoot parent h' hR).certificate.enclosed =
      parent.certificate.enclosed := rfl

/-- Zero normalization turns the literal reflection about `H` into negation
inside the current root. This is the concrete bridge used for a suffix after
any already fixed prefix, independently of how that prefix was obtained. -/
theorem currentReflection_ofRoot_reflectedRoot {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (h' : ℤ × ℤ → ℤ)
    (hR : ∀ z ∈ parent.certificate.enclosed, h' z = 2 * parent.height - h z) :
    CurrentReflection (ShiftedCurrent.ofRoot parent)
      (ShiftedCurrent.ofRoot (reflectedRoot parent h' hR)) := by
  refine ⟨rfl, ?_⟩
  intro z hz
  change z ∈ parent.certificate.enclosed at hz
  rw [shiftedCurrentOfRoot_apply, shiftedCurrentOfRoot_apply]
  change h' z - parent.height = -(h z - parent.height)
  rw [hR z hz]
  ring

end
end SquareIce.RaySpinka.SourceSimpleRecursiveReflection

namespace SquareIce.RaySpinka.SourceSimpleRecursiveReflection

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.AdaptiveShellSaturation
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleSaturation
open SquareIce.RaySpinka.SourceSimpleRecursion
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Reflection inside a revealed greatest simple loop fixes its domain and
level, and reflects its normalized successor. -/
theorem exists_sourceSimpleNext_shellReflection {s u : ShiftedCurrent v}
    {δ : LoopGeometry v} (houter : SourceSimpleOutermostChild δ s.root)
    (hdomains : u.root.certificate.enclosed = s.root.certificate.enclosed)
    (hR : ShellResampling δ s.currentHeight u.currentHeight)
    (hreflect : ∀ z ∈ δ.enclosed,
      u.currentHeight z = 2 * circuitHeight δ s.currentHeight - s.currentHeight z) :
    ∃ (γ : SourceSimpleEligibleChild s.root)
      (ε : SourceSimpleEligibleChild u.root),
      sourceSimpleOutermostChild? s.root = some γ ∧
      sourceSimpleOutermostChild? u.root = some ε ∧
      circuitHeight ε.1 u.currentHeight = circuitHeight γ.1 s.currentHeight ∧
      CurrentReflection (shiftedCurrentOfSelection s γ)
        (shiftedCurrentOfSelection u ε) := by
  have hu : SourceSimpleOutermostChild δ u.root :=
    sourceSimpleOutermostChild_reflectInside houter hdomains
      (by rw [u.root_height, s.root_height]) hR hreflect
  obtain ⟨γ, hγ, hγdom, hγlevel⟩ := exists_sourceSimpleSelection_of_outermost houter
  obtain ⟨ε, hε, hεdom, hεlevel⟩ := exists_sourceSimpleSelection_of_outermost hu
  have hεlevel' := hεlevel.trans (circuitHeight_eq_of_shellResampling hR)
  refine ⟨γ, ε, hγ, hε, hεlevel'.trans hγlevel.symm, ?_⟩
  refine ⟨?_, ?_⟩
  · simp only [shiftedCurrentOfSelection_enclosed]
    exact hεdom.trans hγdom.symm
  · intro z hz
    have hzγ : z ∈ γ.1.enclosed := by
      simpa only [shiftedCurrentOfSelection_enclosed] using hz
    have hzδ : z ∈ δ.enclosed := by
      rw [← hγdom]
      exact hzγ
    rw [shiftedCurrentOfSelection_apply, shiftedCurrentOfSelection_apply]
    change u.currentHeight z - circuitHeight ε.1 u.currentHeight =
      -(s.currentHeight z - circuitHeight γ.1 s.currentHeight)
    rw [hreflect z hzδ, hεlevel', hγlevel]
    ring

/-- Reflecting inside a revealed first child fixes that domain and level.
It fixes every later domain and reverses the later unshifted levels. -/
theorem sourceSimpleStageOne_shellReflection (fuel : ℕ)
    {s u : ShiftedCurrent v} {δ : LoopGeometry v}
    (houter : SourceSimpleOutermostChild δ s.root)
    (hdomains : u.root.certificate.enclosed = s.root.certificate.enclosed)
    (hR : ShellResampling δ s.currentHeight u.currentHeight)
    (hreflect : ∀ z ∈ δ.enclosed,
      u.currentHeight z = 2 * circuitHeight δ s.currentHeight - s.currentHeight z) :
    (sourceSimpleShiftedTrace (fuel + 1) u).map
        (fun t => t.root.certificate.enclosed) =
      (sourceSimpleShiftedTrace (fuel + 1) s).map
        (fun t => t.root.certificate.enclosed) ∧
    sourceSimpleLevelSequence u (sourceSimpleShiftedTrace (fuel + 1) u) =
      (sourceSimpleLevelSequence s (sourceSimpleShiftedTrace (fuel + 1) s)).take 1 ++
        ((sourceSimpleLevelSequence s
          (sourceSimpleShiftedTrace (fuel + 1) s)).drop 1).map (fun q => -q) ∧
    sourceSimpleSignSequence u (sourceSimpleShiftedTrace (fuel + 1) u) =
      (sourceSimpleSignSequence s (sourceSimpleShiftedTrace (fuel + 1) s)).take 1 ++
        ((sourceSimpleSignSequence s
          (sourceSimpleShiftedTrace (fuel + 1) s)).drop 1).map not := by
  obtain ⟨γ, ε, hγ, hε, hlevel, hnextR⟩ :=
    exists_sourceSimpleNext_shellReflection houter hdomains hR hreflect
  have hnext : sourceSimpleNext? s = some (shiftedCurrentOfSelection s γ) := by
    simp [sourceSimpleNext?, hγ]
  have hnext' : sourceSimpleNext? u = some (shiftedCurrentOfSelection u ε) := by
    simp [sourceSimpleNext?, hε]
  rw [sourceSimpleShiftedTrace_eq_cons hnext,
    sourceSimpleShiftedTrace_eq_cons hnext']
  obtain ⟨hdoms, hlevels⟩ :=
    sourceSimpleShiftedTrace_reflect_covariance fuel hnextR
  have hsigns := sourceSimpleSignSequence_reflect_covariance fuel hnextR
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.map_cons, List.cons.injEq]
    exact ⟨hnextR.1, hdoms⟩
  · simp only [sourceSimpleLevelSequence, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.singleton_append, List.cons.injEq]
    refine ⟨?_, hlevels⟩
    change circuitHeight ε.1 u.currentHeight = circuitHeight γ.1 s.currentHeight
    exact hlevel
  · simp only [sourceSimpleSignSequence, sourceSimpleLevelSequence, List.map_cons,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.singleton_append, List.cons.injEq]
    refine ⟨?_, ?_⟩
    · change decide (0 < circuitHeight ε.1 u.currentHeight) =
        decide (0 < circuitHeight γ.1 s.currentHeight)
      rw [hlevel]
    · unfold sourceSimpleSignSequence at hsigns
      exact hsigns

end
end SquareIce.RaySpinka.SourceSimpleRecursiveReflection
