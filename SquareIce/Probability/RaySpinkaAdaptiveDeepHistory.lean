import SquareIce.Probability.RaySpinkaAdaptiveConditionalLaw
import SquareIce.Probability.RaySpinkaSourceSimpleRecursiveReflection

set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# Arbitrary-depth stable-fibre histories for source-simple exploration

A complete finite revelation history is represented by a tower of reference
observations. Each observation contains the raw-outermost certificate at its
reference current, a source-simple representative, and the strict anchor data
needed for the child/shell equivalence. No raw-outermost statement is inferred
from a later source-simple selection.

On every history fibre, successive shell restriction and zero normalization
identify the still-unexplored terminal interior. The retained exterior is
fixed by the reference history. The source recursion is identified through its
actual current height and enclosed domain; equality of arbitrary internal
catalogue representatives is neither asserted nor needed.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.AdaptiveDeepHistory

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleSaturation
open SquareIce.RaySpinka.AdaptiveShellSaturation
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw
open SquareIce.RaySpinka.SourceSimpleRecursiveReflection
open SquareIce.RaySpinka.PairedAdaptiveRecursion
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- A zero-normalized finite current, represented by a fixed exterior and a
uniform-interior carrier. The finite/nonempty data are part of the current,
so every successor constructed below receives them by an explicit equivalence. -/
structure InteriorCurrent (v : ℤ × ℤ) where
  γ : LoopGeometry v
  a : (γ.enclosed : Set (ℤ × ℤ))
  exterior : ℤ × ℤ → ℤ
  interior : InteriorExtension γ a 0
  fintype : Fintype (InteriorExtension γ a 0)
  nonempty : Nonempty (InteriorExtension γ a 0)

namespace InteriorCurrent

/-- The actual zero-normalized current associated to the reference interior. -/
def current (c : InteriorCurrent v) : ShiftedCurrent v :=
  currentOfInterior c.γ c.a c.exterior c.interior

/-- The same canonical parent after an admissible change of its interior. -/
def withInterior (c : InteriorCurrent v)
    (h : InteriorExtension c.γ c.a 0) : ShiftedCurrent v :=
  currentOfInterior c.γ c.a c.exterior h

@[simp] lemma current_root_enclosed (c : InteriorCurrent v) :
    c.current.root.certificate.enclosed = c.γ.enclosed := rfl

@[simp] lemma current_root_circuit (c : InteriorCurrent v) :
    c.current.root.certificate.circuit = c.γ.circuit := rfl

@[simp] lemma withInterior_root_enclosed (c : InteriorCurrent v)
    (h : InteriorExtension c.γ c.a 0) :
    (c.withInterior h).root.certificate.enclosed = c.γ.enclosed := rfl

@[simp] lemma current_apply_of_mem (c : InteriorCurrent v) {z : ℤ × ℤ}
    (hz : z ∈ c.γ.enclosed) :
    c.current.currentHeight z = c.interior.1.1 ⟨z, hz⟩ := by
  simp [current, hz]

@[simp] lemma withInterior_apply_of_mem (c : InteriorCurrent v)
    (h : InteriorExtension c.γ c.a 0) {z : ℤ × ℤ} (hz : z ∈ c.γ.enclosed) :
    (c.withInterior h).currentHeight z = h.1.1 ⟨z, hz⟩ := by
  simp [withInterior, hz]

@[simp] lemma current_apply_of_not_mem (c : InteriorCurrent v) {z : ℤ × ℤ}
    (hz : z ∉ c.γ.enclosed) : c.current.currentHeight z = c.exterior z := by
  simp [current, hz]

@[simp] lemma withInterior_apply_of_not_mem (c : InteriorCurrent v)
    (h : InteriorExtension c.γ c.a 0) {z : ℤ × ℤ} (hz : z ∉ c.γ.enclosed) :
    (c.withInterior h).currentHeight z = c.exterior z := by
  simp [withInterior, hz]

/-- The canonical current and the zero ambient extension agree on every point
of the finite parent, in particular on every child circuit. -/
lemma current_eq_extendedHeight_of_mem (c : InteriorCurrent v) {z : ℤ × ℤ}
    (hz : z ∈ c.γ.enclosed) :
    c.current.currentHeight z = extendedHeight c.γ c.interior z := by
  rw [current_apply_of_mem c hz]
  exact (extendInterior_of_mem c.γ c.interior.1.1 hz).symm

end InteriorCurrent

/-- The observable part of a stopped current needed by the source process.
It deliberately forgets the non-probabilistic catalogue representative. -/
@[ext] structure CurrentView (v : ℤ × ℤ) where
  height : ℤ × ℤ → ℤ
  enclosed : Finset (ℤ × ℤ)

/-- Current height and parent enclosed domain of an actual stopped state. -/
def currentView (s : ShiftedCurrent v) : CurrentView v where
  height := s.currentHeight
  enclosed := s.root.certificate.enclosed

/-- Eligibility is invariant under equality of the source-current view. -/
lemma essentialChildGeometry_iff_of_currentView_eq {s t : ShiftedCurrent v}
    (hst : currentView s = currentView t) (δ : LoopGeometry v) :
    EssentialChildGeometry δ s.root ↔ EssentialChildGeometry δ t.root := by
  have hh : s.currentHeight = t.currentHeight :=
    congrArg CurrentView.height hst
  have hd : s.root.certificate.enclosed = t.root.certificate.enclosed :=
    congrArg CurrentView.enclosed hst
  have hc : circuitHeight δ s.currentHeight = circuitHeight δ t.currentHeight := by
    unfold circuitHeight
    rw [hh]
  constructor <;> intro hδ
  · refine ⟨?_, ?_, ?_⟩
    · rw [← hd]
      exact hδ.1
    · rw [t.root_height, ← hc]
      simpa [s.root_height] using hδ.2.1
    · intro z hz
      rw [← hh]
      exact hδ.2.2 z hz
  · refine ⟨?_, ?_, ?_⟩
    · rw [hd]
      exact hδ.1
    · rw [s.root_height, hc]
      simpa [t.root_height] using hδ.2.1
    · intro z hz
      rw [hh]
      exact hδ.2.2 z hz

/-- Source-simple outermostness depends only on the actual height/domain view. -/
lemma sourceSimpleOutermostChild_of_currentView_eq {s t : ShiftedCurrent v}
    (hst : currentView s = currentView t) {δ : LoopGeometry v}
    (hout : SourceSimpleOutermostChild δ t.root) :
    SourceSimpleOutermostChild δ s.root := by
  refine ⟨⟨(essentialChildGeometry_iff_of_currentView_eq hst δ).mpr hout.1.1,
    hout.1.2⟩, ?_⟩
  intro η hη
  exact hout.2 η
    ⟨(essentialChildGeometry_iff_of_currentView_eq hst η).mp hη.1, hη.2⟩

/-- One reference observation and all data required to identify its shell
fibre with the next finite zero-boundary interior. -/
structure Observation (c : InteriorCurrent v) where
  δ : LoopGeometry v
  rawOutermost : SourceOutermostChild δ c.current.root
  simple : SimpleDiagonalLoop δ
  b : (δ.enclosed : Set (ℤ × ℤ))
  hb : b.1 ∈ δ.circuit
  anchor_not_mem : c.a.1 ∉ δ.enclosed
  strict : ∀ z ∈ c.γ.circuit, z ∉ δ.enclosed

namespace Observation

variable {c : InteriorCurrent v} (o : Observation c)

lemma child_subset : o.δ.enclosed ⊆ c.γ.enclosed := by
  simpa using o.rawOutermost.1.1

/-- The same child geometry on the zero ambient extension used by the
integrated `ShellFiber` decomposition. -/
theorem zeroChildGeometry : EssentialChildGeometry o.δ
    (interiorRoot c.γ c.a 0 zero_even c.interior) := by
  have hδ := o.rawOutermost.1
  have hc : circuitHeight o.δ c.current.currentHeight =
      circuitHeight o.δ (extendedHeight c.γ c.interior) := by
    unfold circuitHeight
    exact c.current_eq_extendedHeight_of_mem
      (o.child_subset (o.δ.circuit_subset _ (List.head_mem o.δ.circuit_ne)))
  refine ⟨?_, ?_, ?_⟩
  · simpa using hδ.1
  · rw [← hc]
    have hh := hδ.2.1
    rw [c.current.root_height] at hh
    simpa using hh
  · intro z hz
    have hzγ : z ∈ c.γ.enclosed := o.child_subset (o.δ.circuit_subset z hz)
    rw [← c.current_eq_extendedHeight_of_mem hzγ, ← hc]
    exact hδ.2.2 z hz

/-- The reference child level is the actual circuit level at the canonical
parent, although `ShellFiber` uses the zero ambient carrier. -/
lemma childLevel_eq_circuitHeight :
    childLevel c.γ o.δ zero_even c.interior o.zeroChildGeometry =
      circuitHeight o.δ c.current.currentHeight := by
  change circuitHeight o.δ (extendedHeight c.γ c.interior) = _
  symm
  unfold circuitHeight
  exact c.current_eq_extendedHeight_of_mem
    (o.child_subset (o.δ.circuit_subset _ (List.head_mem o.δ.circuit_ne)))

/-- The complete stable shell fibre of this reference observation. -/
abbrev fibre := ShellFiber c.γ o.δ c.a 0 zero_even c.interior o.zeroChildGeometry

/-- The reference sample is in its own observation fibre. -/
def self : o.fibre :=
  shellFiberSelf c.γ o.δ c.a 0 zero_even c.interior o.zeroChildGeometry

/-- Allowed interior resampling leaves every non-child value fixed. -/
lemma shellResampling (h : o.fibre) :
    ShellResampling o.δ c.current.currentHeight (c.withInterior h.1).currentHeight := by
  constructor
  · intro z hzδ
    by_cases hzγ : z ∈ c.γ.enclosed
    · rw [c.withInterior_apply_of_mem h.1 hzγ, c.current_apply_of_mem hzγ]
      exact h.2.1 ⟨z, hzγ⟩ hzδ
    · simp [hzγ]
  · intro z hz
    have hzγ : z ∈ c.γ.enclosed := o.child_subset (o.δ.circuit_subset z hz)
    rw [c.withInterior_apply_of_mem h.1 hzγ,
      h.2.2 ⟨z, hzγ⟩ hz, o.childLevel_eq_circuitHeight]

/-- Raw outermostness at the reference and allowed-interior stability give
source-simple outermostness on every actual resampled current. -/
theorem sourceSimpleOutermost_withInterior (h : o.fibre) :
    SourceSimpleOutermostChild o.δ (c.withInterior h.1).root := by
  exact SourceSimpleSaturation.sourceSimpleOutermostChild_shellResampling
    o.rawOutermost o.simple rfl rfl rfl (o.shellResampling h)


/-- The deterministic retained exterior after this observation and its
normalizing vertical shift. -/
def nextExterior : ℤ × ℤ → ℤ :=
  fun z => c.current.currentHeight z - circuitHeight o.δ c.current.currentHeight

/-- The successor reference current. Finiteness and nonemptiness are obtained
from the literal shell/child equivalence and its zero normalization. -/
noncomputable def advance : InteriorCurrent v := by
  letI := c.fintype
  letI : Fintype o.fibre := Subtype.fintype _
  letI : Nonempty o.fibre := ⟨o.self⟩
  let e := shellChildEquiv c.γ o.δ c.a 0 zero_even c.interior
    o.zeroChildGeometry o.b o.hb o.anchor_not_mem o.strict
  letI : Fintype (InteriorExtension o.δ o.b
    (childLevel c.γ o.δ zero_even c.interior o.zeroChildGeometry)) :=
    Fintype.ofEquiv o.fibre e
  letI : Nonempty (InteriorExtension o.δ o.b
    (childLevel c.γ o.δ zero_even c.interior o.zeroChildGeometry)) :=
    Nonempty.map e inferInstance
  let n := interiorNormalizeEquiv o.δ o.b
    (childLevel c.γ o.δ zero_even c.interior o.zeroChildGeometry)
  letI : Fintype (InteriorExtension o.δ o.b 0) := Fintype.ofEquiv _ n
  letI : Nonempty (InteriorExtension o.δ o.b 0) := Nonempty.map n inferInstance
  exact
    { γ := o.δ
      a := o.b
      exterior := o.nextExterior
      interior := interiorNormalizeEquiv o.δ o.b
        (childLevel c.γ o.δ zero_even c.interior o.zeroChildGeometry)
        (childOfShell c.γ o.δ c.a 0 zero_even c.interior
          o.zeroChildGeometry o.b o.hb o.self)
      fintype := inferInstance
      nonempty := inferInstance }

/-- The fresh normalized interior of any member of the observation fibre. -/
noncomputable def normalizedChild (h : o.fibre) :
    InteriorExtension o.δ o.b 0 :=
  interiorNormalizeEquiv o.δ o.b
    (childLevel c.γ o.δ zero_even c.interior o.zeroChildGeometry)
    (childOfShell c.γ o.δ c.a 0 zero_even c.interior
      o.zeroChildGeometry o.b o.hb h)

/-- In particular, the reference normalized child is the interior stored in
`advance`; no second reference configuration is chosen. -/
lemma normalizedChild_self : o.normalizedChild o.self = o.advance.interior := rfl

/-- The complete one-step stable fibre/normalized-child equivalence. -/
noncomputable def normalizedChildEquiv : o.fibre ≃ InteriorExtension o.δ o.b 0 :=
  (shellChildEquiv c.γ o.δ c.a 0 zero_even c.interior
    o.zeroChildGeometry o.b o.hb o.anchor_not_mem o.strict).trans
      (interiorNormalizeEquiv o.δ o.b
        (childLevel c.γ o.δ zero_even c.interior o.zeroChildGeometry))

lemma normalizedChildEquiv_apply (h : o.fibre) :
    o.normalizedChildEquiv h = o.normalizedChild h := rfl

@[simp] lemma advance_γ : o.advance.γ = o.δ := rfl
@[simp] lemma advance_a : o.advance.a = o.b := rfl

/-- Canonical successor at any admissible interior of the history fibre. -/
def nextCurrent (h : o.fibre) : ShiftedCurrent v :=
  o.advance.withInterior (o.normalizedChild h)

@[simp] lemma nextCurrent_root_enclosed (h : o.fibre) :
    (o.nextCurrent h).root.certificate.enclosed = o.δ.enclosed := rfl

lemma normalizedChild_apply (h : o.fibre) (z : (o.δ.enclosed : Set (ℤ × ℤ))) :
    (o.normalizedChild h).1.1 z =
      h.1.1.1 ⟨z.1, o.child_subset z.2⟩ -
        childLevel c.γ o.δ zero_even c.interior o.zeroChildGeometry := by
  rw [normalizedChild, interiorNormalizeEquiv_apply]
  rfl

lemma nextCurrent_apply_of_mem (h : o.fibre) {z : ℤ × ℤ}
    (hz : z ∈ o.δ.enclosed) :
    (o.nextCurrent h).currentHeight z =
      h.1.1.1 ⟨z, o.child_subset hz⟩ -
        childLevel c.γ o.δ zero_even c.interior o.zeroChildGeometry := by
  change (currentOfInterior o.δ o.b o.nextExterior
    (o.normalizedChild h)).currentHeight z = _
  rw [currentOfInterior_apply_of_mem _ _ _ _ hz]
  exact o.normalizedChild_apply h ⟨z, hz⟩

lemma nextCurrent_apply_of_not_mem (h : o.fibre) {z : ℤ × ℤ}
    (hz : z ∉ o.δ.enclosed) :
    (o.nextCurrent h).currentHeight z =
      c.current.currentHeight z - circuitHeight o.δ c.current.currentHeight := by
  change (currentOfInterior o.δ o.b o.nextExterior
    (o.normalizedChild h)).currentHeight z = _
  exact currentOfInterior_apply_of_not_mem _ _ _ _ hz

lemma circuitHeight_withInterior (h : o.fibre) :
    circuitHeight o.δ (c.withInterior h.1).currentHeight =
      circuitHeight o.δ c.current.currentHeight := by
  unfold circuitHeight
  exact (o.shellResampling h).2 _ (List.head_mem o.δ.circuit_ne)

end Observation

/-- A known source-simple outermost child determines the actual source
selector's domain and level, including in the presence of other maxima. -/
theorem exists_sourceSimpleNext_of_sourceSimpleOutermost {s : ShiftedCurrent v}
    {δ : LoopGeometry v} (hout : SourceSimpleOutermostChild δ s.root) :
    ∃ ε : SourceSimpleEligibleChild s.root,
      sourceSimpleNext? s = some (shiftedCurrentOfSelection s ε) ∧
      (shiftedCurrentOfSelection s ε).root.certificate.enclosed = δ.enclosed ∧
      circuitHeight ε.1 s.currentHeight = circuitHeight δ s.currentHeight := by
  obtain ⟨ε, hnext, hdom, hlev⟩ := exists_sourceSimpleSelection_of_outermost hout
  exact ⟨ε, by simp [sourceSimpleNext?, hnext], hdom, hlev⟩

namespace Observation

variable {c : InteriorCurrent v} (o : Observation c)

/-- **Actual stopped-source one-step view.** On an allowed observation-fibre
sample, the literal `sourceSimpleNext?` succeeds and its full current height
and enclosed domain are exactly those of the normalized successor. -/
theorem exists_sourceSimpleNext_view (h : o.fibre) {s : ShiftedCurrent v}
    (hs : currentView s = currentView (c.withInterior h.1)) :
    ∃ t : ShiftedCurrent v, sourceSimpleNext? s = some t ∧
      currentView t = currentView (o.nextCurrent h) := by
  have hsheight : s.currentHeight = (c.withInterior h.1).currentHeight :=
    congrArg CurrentView.height hs
  have hout : SourceSimpleOutermostChild o.δ s.root :=
    sourceSimpleOutermostChild_of_currentView_eq hs
      (o.sourceSimpleOutermost_withInterior h)
  obtain ⟨ε, hnext, hdom, hlevel⟩ :=
    exists_sourceSimpleNext_of_sourceSimpleOutermost hout
  refine ⟨_, hnext, ?_⟩
  apply CurrentView.ext
  · change (shiftedCurrentOfSelection s ε).currentHeight =
      (o.nextCurrent h).currentHeight
    funext z
    rw [shiftedCurrentOfSelection_apply]
    have hlev : (selectedChild s ε).height =
        circuitHeight o.δ (c.withInterior h.1).currentHeight := by
      calc
        (selectedChild s ε).height = circuitHeight o.δ s.currentHeight := hlevel
        _ = circuitHeight o.δ (c.withInterior h.1).currentHeight := by
          unfold circuitHeight
          rw [hsheight]
    rw [hlev, congrFun hsheight z]
    by_cases hzδ : z ∈ o.δ.enclosed
    · have hzγ : z ∈ c.γ.enclosed := o.child_subset hzδ
      rw [o.nextCurrent_apply_of_mem h hzδ,
        c.withInterior_apply_of_mem h.1 hzγ,
        o.circuitHeight_withInterior h]
      congr 1
      exact o.childLevel_eq_circuitHeight.symm
    · rw [o.nextCurrent_apply_of_not_mem h hzδ,
        (o.shellResampling h).1 z hzδ, o.circuitHeight_withInterior h]
  · change (shiftedCurrentOfSelection s ε).root.certificate.enclosed =
      (o.nextCurrent h).root.certificate.enclosed
    rw [hdom]
    rfl

end Observation

/-- Uniform laws are transported by any equivalence of finite nonempty types. -/
theorem uniformOfFintype_map_equiv {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  apply PMF.ext
  intro b
  rw [PMF.map_apply]
  conv_lhs => rw [← e.apply_symm_apply b]
  simp only [Equiv.apply_eq_iff_eq, PMF.uniformOfFintype_apply]
  rw [tsum_ite_eq' (e.symm b), Fintype.card_congr e]

/-- A complete finite reference history. The first observation is at the
current reference sample, and every subsequent observation is at the actual
normalized reference successor. -/
inductive History : InteriorCurrent v → Type where
  | nil (c : InteriorCurrent v) : History c
  | cons {c : InteriorCurrent v} (o : Observation c)
      (tail : History o.advance) : History c

namespace History

/-- Number of actual source observations in the history. -/
def length {c : InteriorCurrent v} : History c → ℕ
  | .nil _ => 0
  | .cons _ tail => tail.length + 1

/- The complete history condition is a predicate on the initial interior.
At a cons node it fixes the first shell and requires the normalized first
child to satisfy the remaining history condition. -/
def condition {c : InteriorCurrent v} : (H : History c) →
    InteriorExtension c.γ c.a 0 → Prop
  | .nil _, _ => True
  | .cons o tail, h =>
      ∃ hs : ShellFiber c.γ o.δ c.a 0 zero_even c.interior o.zeroChildGeometry,
        hs.1 = h ∧ condition tail (o.normalizedChild hs)

/-- The complete finite fibre of a revelation history. -/
def fibre {c : InteriorCurrent v} (H : History c) :=
  {h : InteriorExtension c.γ c.a 0 // condition H h}

/-- Projection to the initial current's unexplored interior. -/
def startInterior {c : InteriorCurrent v} {H : History c} (h : H.fibre) :
    InteriorExtension c.γ c.a 0 := h.1

/-- Every history fibre is finite. -/
@[instance_reducible] noncomputable def fibreFintype {c : InteriorCurrent v}
    (H : History c) : Fintype H.fibre := by
  letI := c.fintype
  exact Subtype.fintype _

/-- The first observation-fibre representative of a deep sample. -/
def firstShell {c : InteriorCurrent v} {o : Observation c} {tail : History o.advance}
    (h : fibre (.cons o tail)) : o.fibre := h.2.choose

lemma firstShell_val {c : InteriorCurrent v} {o : Observation c}
    {tail : History o.advance} (h : fibre (.cons o tail)) :
    (firstShell h).1 = h.1 := h.2.choose_spec.1

lemma firstShell_tail {c : InteriorCurrent v} {o : Observation c}
    {tail : History o.advance} (h : fibre (.cons o tail)) :
    condition tail (o.normalizedChild (firstShell h)) := h.2.choose_spec.2

/-- Projection to the complete fibre after the first observation. -/
def down {c : InteriorCurrent v} {o : Observation c} {tail : History o.advance}
    (h : fibre (.cons o tail)) : fibre tail :=
  ⟨o.normalizedChild (firstShell h), firstShell_tail h⟩

lemma down_val {c : InteriorCurrent v} {o : Observation c}
    {tail : History o.advance} (h : fibre (.cons o tail)) :
    (down h).1 = o.normalizedChild (firstShell h) := rfl

/-- The inverse of the deep projection, using the normalized-child
equivalence and the terminal history condition. -/
noncomputable def up {c : InteriorCurrent v} {o : Observation c}
    {tail : History o.advance} (k : fibre tail) : fibre (.cons o tail) :=
  let u := o.normalizedChildEquiv.symm k.1
  ⟨u.1, ⟨u, rfl, by
    have he := o.normalizedChildEquiv.apply_symm_apply k.1
    rw [Observation.normalizedChildEquiv_apply] at he
    rw [he]
    exact k.2⟩⟩

lemma firstShell_up {c : InteriorCurrent v} {o : Observation c}
    {tail : History o.advance} (k : fibre tail) :
    firstShell (up k) = o.normalizedChildEquiv.symm k.1 := by
  apply Subtype.ext
  exact firstShell_val (up k)

/-- Repeated shell restriction and zero normalization identify one complete
history fibre with the complete fibre of its tail. -/
noncomputable def downEquiv {c : InteriorCurrent v} {o : Observation c}
    {tail : History o.advance} : fibre (.cons o tail) ≃ fibre tail where
  toFun := down
  invFun := up
  left_inv x := by
    apply Subtype.ext
    change (o.normalizedChildEquiv.symm ((down x).1)).1 = x.1
    rw [down_val]
    rw [← Observation.normalizedChildEquiv_apply]
    have he : (firstShell x) = o.normalizedChildEquiv.symm
        (o.normalizedChildEquiv (firstShell x)) :=
      (o.normalizedChildEquiv.symm_apply_apply (firstShell x)).symm
    exact ((firstShell_val x).symm.trans (congrArg Subtype.val he)).symm
  right_inv k := by
    apply Subtype.ext
    dsimp [down]
    rw [firstShell_up]
    change o.normalizedChild (o.normalizedChildEquiv.symm k.1) = k.1
    rw [← Observation.normalizedChildEquiv_apply]
    exact o.normalizedChildEquiv.apply_symm_apply k.1

/-- Nonemptiness follows by induction from the parent interior and the inverse
of every one-step normalized-child equivalence. -/
theorem fibreNonempty {c : InteriorCurrent v}
    (H : History c) : Nonempty H.fibre := by
  induction H with
  | nil c => exact ⟨⟨c.interior, trivial⟩⟩
  | cons o tail ih => exact Nonempty.map (downEquiv (o := o) (tail := tail)).symm ih

/-- The normalized uniform law on the complete history fibre. -/
noncomputable def law {c : InteriorCurrent v} (H : History c) : PMF H.fibre :=
  @PMF.uniformOfFintype H.fibre (fibreFintype H) (fibreNonempty H)

/-- Uniform law on the still-unexplored interior of terminal reference data. -/
noncomputable def uniformInterior (c : InteriorCurrent v) :
    PMF (InteriorExtension c.γ c.a 0) :=
  @PMF.uniformOfFintype _ c.fintype c.nonempty

/-- The normalized history-fibre law is literally the ambient uniform interior
law conditioned on the complete revelation event, not merely a law given the
name "conditional". -/
theorem law_toMeasure_eq_condition {c : InteriorCurrent v} (H : History c)
    [MeasurableSpace (InteriorExtension c.γ c.a 0)]
    [MeasurableSingletonClass (InteriorExtension c.γ c.a 0)] :
    @Measure.map _ _
      (inferInstanceAs (MeasurableSpace
        {h : InteriorExtension c.γ c.a 0 // condition H h}))
      (inferInstance : MeasurableSpace (InteriorExtension c.γ c.a 0))
      (fun h : H.fibre => h.1)
      (@PMF.toMeasure H.fibre
        (inferInstanceAs (MeasurableSpace
          {h : InteriorExtension c.γ c.a 0 // condition H h})) (law H)) =
      (uniformInterior c).toMeasure[|{h | condition H h}] := by
  let _ := c.fintype
  let _ := c.nonempty
  let _ : Fintype {h : InteriorExtension c.γ c.a 0 // condition H h} := fibreFintype H
  let _ : Nonempty {h : InteriorExtension c.γ c.a 0 // condition H h} := fibreNonempty H
  have hval : Measurable (Subtype.val :
      {h : InteriorExtension c.γ c.a 0 // condition H h} →
        InteriorExtension c.γ c.a 0) := Measurable.of_discrete
  have hp : MeasurableSet {h : InteriorExtension c.γ c.a 0 | condition H h} :=
    MeasurableSet.of_discrete
  exact uniformPmfMeasure_map_subtype_condition (fun h => condition H h) hval hp

/-- The initial canonical source current carried by a deep history sample. -/
def startCurrent {c : InteriorCurrent v} {H : History c} (h : H.fibre) :
    ShiftedCurrent v :=
  c.withInterior (H.startInterior h)

/-- The deterministic terminal reference data. -/
def terminalCurrent {c : InteriorCurrent v} : History c → InteriorCurrent v
  | .nil c => c
  | .cons _ tail => terminalCurrent tail

/-- Restriction of a deep history sample to its terminal unexplored interior. -/
def terminalInterior {c : InteriorCurrent v} {H : History c} (h : H.fibre) :
    InteriorExtension H.terminalCurrent.γ H.terminalCurrent.a 0 := by
  induction H with
  | nil c => exact h.1
  | cons o tail ih => exact ih (down h)

/-- Canonical terminal current, with the retained exterior supplied by the
reference history and the fresh interior supplied by the fibre sample. -/
def terminalSource {c : InteriorCurrent v} {H : History c} (h : H.fibre) :
    ShiftedCurrent v :=
  H.terminalCurrent.withInterior (terminalInterior h)

/-- The zero-observation fibre is the entire initial interior. -/
def nilEquiv (c : InteriorCurrent v) : fibre (.nil c) ≃ InteriorExtension c.γ c.a 0 where
  toFun h := h.1
  invFun h := ⟨h, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pushing a deep fibre through `down` preserves its normalized uniform law. -/
theorem law_cons_map_down {c : InteriorCurrent v} {o : Observation c}
    {tail : History o.advance} :
    (law (.cons o tail)).map down = law tail := by
  let _ := fibreFintype (.cons o tail)
  let _ := fibreNonempty (.cons o tail)
  let _ := fibreFintype tail
  let _ := fibreNonempty tail
  exact uniformOfFintype_map_equiv (downEquiv (o := o) (tail := tail))

/-- **Arbitrary-depth conditional domain--Markov law.** Conditioning on the
complete revelation history leaves exactly the normalized uniform terminal
interior. -/
theorem law_map_terminalInterior {c : InteriorCurrent v} (H : History c) :
    (law H).map (terminalInterior (H := H)) = uniformInterior H.terminalCurrent := by
  induction H with
  | nil c =>
      let _ := fibreFintype (.nil c)
      let _ := fibreNonempty (.nil c)
      let _ := c.fintype
      let _ := c.nonempty
      exact uniformOfFintype_map_equiv (nilEquiv c)
  | cons o tail ih =>
      change (law (.cons o tail)).map
        ((terminalInterior (H := tail)) ∘ down) = uniformInterior tail.terminalCurrent
      rw [← PMF.map_comp, law_cons_map_down]
      exact ih

/-- The two formulations of stopped iteration, consuming the newest source
step after the previous iterate or before the remaining iterate. -/
theorem sourceSimpleStoppedIterate_succ_eq_bind_next (n : ℕ) (s : ShiftedCurrent v) :
    sourceSimpleStoppedIterate (n + 1) s =
      (sourceSimpleNext? s).bind (sourceSimpleStoppedIterate n) := by
  induction n generalizing s with
  | zero => cases hnext : sourceSimpleNext? s <;> simp [sourceSimpleStoppedIterate, hnext]
  | succ n ih =>
      change (sourceSimpleStoppedIterate (n + 1) s).bind sourceSimpleNext? =
        (sourceSimpleNext? s).bind (sourceSimpleStoppedIterate (n + 1))
      rw [ih, Option.bind_assoc]
      rfl

/-- The complete exterior retained by the revelation history, restricted to
the complement of the terminal unexplored domain. -/
def retainedExterior {c : InteriorCurrent v} (H : History c) :
    {z : ℤ × ℤ // z ∉ H.terminalCurrent.γ.enclosed} → ℤ :=
  fun z => H.terminalCurrent.exterior z.1

/-- Full-height splice of the canonical stopped source state. -/
theorem terminalSource_currentHeight_eq_splice {c : InteriorCurrent v}
    {H : History c} (h : H.fibre) (z : ℤ × ℤ) :
    (terminalSource h).currentHeight z =
      if hz : z ∈ H.terminalCurrent.γ.enclosed then
        (terminalInterior h).1.1 ⟨z, hz⟩
      else H.retainedExterior ⟨z, hz⟩ := by
  by_cases hz : z ∈ H.terminalCurrent.γ.enclosed
  · rw [dif_pos hz]
    exact H.terminalCurrent.withInterior_apply_of_mem (terminalInterior h) hz
  · rw [dif_neg hz]
    exact H.terminalCurrent.withInterior_apply_of_not_mem (terminalInterior h) hz

/-- Joint retained-history/unexplored-interior law of the deep history fibre. -/
noncomputable def conditionalObservationLaw {c : InteriorCurrent v} (H : History c) :
    PMF (({z : ℤ × ℤ // z ∉ H.terminalCurrent.γ.enclosed} → ℤ) ×
      InteriorExtension H.terminalCurrent.γ H.terminalCurrent.a 0) :=
  (law H).map (fun h => (H.retainedExterior, terminalInterior h))

/-- **Arbitrary-depth history/exterior product.** The retained exterior is a
point mass and the still-unexplored terminal interior is uniform. This does
not assert independence of a full current height from its own interior. -/
theorem conditionalObservationLaw_eq_product {c : InteriorCurrent v} (H : History c) :
    conditionalObservationLaw H =
      pmfProduct (PMF.pure H.retainedExterior) (uniformInterior H.terminalCurrent) := by
  calc
    conditionalObservationLaw H =
        pmfProduct (PMF.pure H.retainedExterior)
          ((law H).map (terminalInterior (H := H))) :=
      SquareIce.RaySpinka.AdaptiveConditionalLaw.map_pair_left_eq_product
        (law H) H.retainedExterior (terminalInterior (H := H))
    _ = _ := by rw [law_map_terminalInterior]

@[simp] theorem conditionalObservationLaw_map_exterior {c : InteriorCurrent v}
    (H : History c) :
    (conditionalObservationLaw H).map Prod.fst = PMF.pure H.retainedExterior := by
  rw [conditionalObservationLaw_eq_product, pmfProduct_map_fst]

@[simp] theorem conditionalObservationLaw_map_interior {c : InteriorCurrent v}
    (H : History c) :
    (conditionalObservationLaw H).map Prod.snd = uniformInterior H.terminalCurrent := by
  rw [conditionalObservationLaw_eq_product, pmfProduct_map_snd]

/-- **Arbitrary-depth actual stopped-source identification.** For any actual
initial stopped current with the deep sample's height/domain view, the literal
stopped iterate survives to exactly the required number of steps and its
height/domain view is the canonical terminal state. -/
theorem exists_sourceSimpleStoppedIterate_view {c : InteriorCurrent v}
    (H : History c) (h : H.fibre) {s : ShiftedCurrent v}
    (hs : currentView s = currentView (startCurrent h)) :
    ∃ t : ShiftedCurrent v, sourceSimpleStoppedIterate H.length s = some t ∧
      currentView t = currentView (terminalSource h) := by
  induction H generalizing s with
  | nil c =>
      exact ⟨s, rfl, hs⟩
  | @cons root o tail ih =>
      have hs' : currentView s = currentView (root.withInterior (firstShell h).1) := by
        rw [firstShell_val]
        exact hs
      obtain ⟨t, hnext, ht⟩ := o.exists_sourceSimpleNext_view (firstShell h) hs'
      have ht' : currentView t = currentView (tail.startCurrent (down h)) := ht
      obtain ⟨u, hiter, hu⟩ := ih (down h) ht'
      refine ⟨u, ?_, hu⟩
      change sourceSimpleStoppedIterate (tail.length + 1) s = some u
      rw [sourceSimpleStoppedIterate_succ_eq_bind_next, hnext, Option.bind_some]
      exact hiter

private def readSuffix (n : ℕ) (s : ShiftedCurrent v) :
    List (Finset (ℤ × ℤ)) × List Bool :=
  let L := sourceSimpleShiftedTrace n s
  (L.map (fun t => t.root.certificate.enclosed), sourceSimpleSignSequence s L)

private lemma readSuffix_eq_of_view_eq (n : ℕ) {s t : ShiftedCurrent v}
    (hst : currentView s = currentView t) : readSuffix n s = readSuffix n t := by
  let g (z : ℤ × ℤ) : ℤ := 2 * s.root.height - s.currentHeight z
  have hg : ∀ z ∈ s.root.certificate.enclosed, g z = 2 * s.root.height - s.currentHeight z :=
    fun _ _ => rfl
  let r := ShiftedCurrent.ofRoot (reflectedRoot s.root g hg)
  have h₁ : CurrentReflection s r := by
    have h := currentReflection_ofRoot_reflectedRoot s.root g hg
    refine ⟨h.1, fun z hz => ?_⟩
    have hr : r.currentHeight z = -(ShiftedCurrent.ofRoot s.root).currentHeight z := h.2 z hz
    rwa [show (ShiftedCurrent.ofRoot s.root).currentHeight z = s.currentHeight z by
      rw [shiftedCurrentOfRoot_apply, s.root_height, sub_zero]] at hr
  have h₂ : CurrentReflection r t := by
    refine ⟨(congrArg CurrentView.enclosed hst).symm.trans h₁.1.symm, fun z hz => ?_⟩
    have ht : t.currentHeight = s.currentHeight := (congrArg CurrentView.height hst).symm
    rw [ht]
    exact h₁.symm.2 z hz
  apply Prod.ext
  · exact (sourceSimpleShiftedTrace_reflect_covariance n h₁).1.symm.trans
      (sourceSimpleShiftedTrace_reflect_covariance n h₂).1.symm
  · change sourceSimpleSignSequence s (sourceSimpleShiftedTrace n s) =
      sourceSimpleSignSequence t (sourceSimpleShiftedTrace n t)
    rw [sourceSimpleSignSequence_reflect_covariance n h₂,
      sourceSimpleSignSequence_reflect_covariance n h₁, List.map_map]
    simp [Function.comp_def]

/-- The domains and signs after the retained history, sampled under its exact
conditional law. -/
noncomputable def suffixLaw {c : InteriorCurrent v} (H : History c) (n : ℕ) :
    PMF (List (Finset (ℤ × ℤ)) × List Bool) :=
  (law H).map (fun h => readSuffix n (terminalSource h))

/-- The suffix law is that of the literal stopped continuation of the source
trace on the retained history fibre. -/
theorem suffixLaw_eq_map_sourceSimpleStoppedIterate {c : InteriorCurrent v}
    (H : History c) (n : ℕ) :
    suffixLaw H n = (law H).map (fun h =>
      match sourceSimpleStoppedIterate H.length (startCurrent h) with
      | none => ([], [])
      | some s =>
        let L := sourceSimpleShiftedTrace n s
        (L.map (fun t => t.root.certificate.enclosed), sourceSimpleSignSequence s L)) := by
  unfold suffixLaw
  congr 1
  funext h
  obtain ⟨t, ht, hview⟩ := exists_sourceSimpleStoppedIterate_view H h rfl
  rw [ht]
  exact (readSuffix_eq_of_view_eq n hview).symm

/-- Conditional on a retained history, reflecting the terminal interior
preserves the law of the subsequent domains and reverses every subsequent
sign. The depth of the suffix is arbitrary. -/
theorem suffixLaw_map_flip {c : InteriorCurrent v} (H : History c) (n : ℕ) :
    (suffixLaw H n).map (fun z => (z.1, z.2.map not)) = suffixLaw H n := by
  let d := H.terminalCurrent
  let r := interiorReflectionEquiv d.γ d.a 0
  let observe (h : InteriorExtension d.γ d.a 0) := readSuffix n (d.withInterior h)
  let _ := d.fintype
  let _ := d.nonempty
  have hmap : (uniformInterior d).map r = uniformInterior d :=
    uniformOfFintype_map_equiv r
  have hr (h : InteriorExtension d.γ d.a 0) :
      CurrentReflection (d.withInterior h) (d.withInterior (r h)) := by
    refine ⟨rfl, ?_⟩
    intro z hz
    have hz' : z ∈ d.γ.enclosed := hz
    rw [d.withInterior_apply_of_mem (r h) hz', d.withInterior_apply_of_mem h hz']
    change 2 * (0 : ℤ) - h.1.1 ⟨z, hz'⟩ = -h.1.1 ⟨z, hz'⟩
    ring
  have hread (h : InteriorExtension d.γ d.a 0) :
      observe (r h) = ((observe h).1, (observe h).2.map not) :=
    Prod.ext (sourceSimpleShiftedTrace_reflect_covariance n (hr h)).1
      (sourceSimpleSignSequence_reflect_covariance n (hr h))
  have hlaw : suffixLaw H n = (uniformInterior d).map observe := by
    change (law H).map (observe ∘ terminalInterior) = _
    rw [← PMF.map_comp, law_map_terminalInterior]
  rw [hlaw, PMF.map_comp]
  calc
    _ = (uniformInterior d).map (observe ∘ r) := by
      congr 1
      funext h
      exact (hread h).symm
    _ = _ := by rw [← PMF.map_comp, hmap]

/-- On every event determined by the subsequent enclosed domains, the two
possible signs of the next transition have equal probabilities. -/
theorem suffixLaw_nextSign_eq {c : InteriorCurrent v} (H : History c) (n : ℕ)
    (A : Set (List (Finset (ℤ × ℤ)))) :
    (suffixLaw H n).toOuterMeasure {z | z.1 ∈ A ∧ z.2.head? = some true} =
      (suffixLaw H n).toOuterMeasure {z | z.1 ∈ A ∧ z.2.head? = some false} := by
  conv_lhs => rw [← suffixLaw_map_flip H n, PMF.toOuterMeasure_map_apply]
  congr 1
  ext z
  change (z.1 ∈ A ∧ (z.2.map not).head? = some true) ↔
    (z.1 ∈ A ∧ z.2.head? = some false)
  cases hz : z.2 with
  | nil => simp
  | cons b bs => cases b <;> simp

end History

end
end SquareIce.RaySpinka.AdaptiveDeepHistory
