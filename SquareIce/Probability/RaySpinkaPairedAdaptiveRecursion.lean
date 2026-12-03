import SquareIce.Probability.RaySpinkaSourceSimpleNextLaw
import SquareIce.Probability.RaySpinkaAdaptiveAbsoluteOrderedKernelClient

set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# Support-aware stopped recursion of paired source-simple currents

A zero-boundary `InteriorExtension` is identified with the literal planar
`SignedHom` carrier.  Ordered pairs are then advanced by the actual
`sourceSimpleNext?` selector.  A paired step continues only when both source
steps exist, have the same enclosed domain, and apply the same normalization
shift.  This stopped condition is what preserves signed absolute domination;
independent traces with unrelated shifts are not asserted to remain ordered.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.PairedAdaptiveRecursion

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.AdaptiveAbsoluteOrdered
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw
open SquareIce.RaySpinka.HistoryTwoStepSuccess
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Exact zero boundary on the circuit of a source loop.  Away from the
circuit the interval data is irrelevant because it is outside `boundary`. -/
def zeroCircuitBoundaryData (γ : LoopGeometry v) :
    PlanarBoundaryData (γ.enclosed : Set InfiniteVolume.Lattice) where
  Bpos := ∅
  Bsym := {z | z.1 ∈ γ.circuit}
  lower := fun _ => 0
  upper := fun _ => 0
  ordered := fun _ => le_rfl
  disjoint := by simp
  positive := by simp
  symmetric := by
    intro z hz
    ext k
    change ((0 : EInt) ≤ (k : EInt) ∧ (k : EInt) ≤ 0) ↔
      ((0 : EInt) ≤ ((-k : ℤ) : EInt) ∧ ((-k : ℤ) : EInt) ≤ 0)
    constructor
    · intro hk
      have hk0 : k = 0 := le_antisymm (WithBotTop.coe_le_coe.mp hk.2)
        (WithBotTop.coe_le_coe.mp hk.1)
      subst k
      exact ⟨le_rfl, le_rfl⟩
    · intro hk
      have hk0 : -k = 0 := le_antisymm (WithBotTop.coe_le_coe.mp hk.2)
        (WithBotTop.coe_le_coe.mp hk.1)
      have : k = 0 := by omega
      subst k
      exact ⟨le_rfl, le_rfl⟩

@[simp] lemma zeroCircuitBoundaryData_boundary (γ : LoopGeometry v) :
    (zeroCircuitBoundaryData γ).boundary = {z | z.1 ∈ γ.circuit} := by
  simp [PlanarBoundaryData.boundary, zeroCircuitBoundaryData]

lemma signedCondition_zeroCircuitBoundaryData {γ : LoopGeometry v}
    (h : PlanarHeight (γ.enclosed : Set InfiniteVolume.Lattice)) :
    SignedCondition (zeroCircuitBoundaryData γ) h ↔
      ∀ z : (γ.enclosed : Set (ℤ × ℤ)), z.1 ∈ γ.circuit → h.1 z = 0 := by
  constructor
  · intro hh z hz
    have hk := hh z (by simpa using hz)
    change (0 : EInt) ≤ (h.1 z : EInt) ∧ (h.1 z : EInt) ≤ 0 at hk
    exact le_antisymm (WithBotTop.coe_le_coe.mp hk.2)
      (WithBotTop.coe_le_coe.mp hk.1)
  · intro hh z hz
    have hz' : z.1 ∈ γ.circuit := by simpa using hz
    rw [hh z hz']
    exact ⟨le_rfl, le_rfl⟩

/-- Convert a genuine zero-boundary interior to the planar signed carrier.
Connectedness and the even circuit anchor give exactly the source parity. -/
def interiorToZeroSigned (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (_ha : a.1 ∈ γ.circuit)
    (haEven : EvenVertex a.1)
    (hconn : (latticeGraph.induce (γ.enclosed : Set (ℤ × ℤ))).Preconnected)
    (h : InteriorExtension γ a 0) : SignedHom (zeroCircuitBoundaryData γ) := by
  let hp : PlanarHeight (γ.enclosed : Set InfiniteVolume.Lattice) :=
    ⟨h.1.1, h.1.2.1, by
      intro z hz
      exact even_heightOn_of_even_anchor hconn h.1.2.1 a haEven
        (by rw [h.1.2.2]; exact ⟨0, rfl⟩) z hz⟩
  exact ⟨hp, (signedCondition_zeroCircuitBoundaryData hp).mpr h.2⟩

/-- Convert a planar signed height back to the genuine interior fibre. -/
def zeroSignedToInterior (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h : SignedHom (zeroCircuitBoundaryData γ)) : InteriorExtension γ a 0 := by
  have hc := (signedCondition_zeroCircuitBoundaryData h.1).mp h.2
  exact ⟨⟨h.1.1, h.1.2.1, by simpa using hc a ha⟩, hc⟩

/-- The two finite conditional-law carriers are exactly equivalent. -/
def interiorZeroSignedEquiv (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (haEven : EvenVertex a.1)
    (hconn : (latticeGraph.induce (γ.enclosed : Set (ℤ × ℤ))).Preconnected) :
    InteriorExtension γ a 0 ≃ SignedHom (zeroCircuitBoundaryData γ) where
  toFun := interiorToZeroSigned γ a ha haEven hconn
  invFun := zeroSignedToInterior γ a ha
  left_inv h := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv h := by apply Subtype.ext; apply Subtype.ext; rfl

@[simp] lemma interiorZeroSignedEquiv_apply_values (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (haEven : EvenVertex a.1)
    (hconn : (latticeGraph.induce (γ.enclosed : Set (ℤ × ℤ))).Preconnected)
    (h : InteriorExtension γ a 0) (z : (γ.enclosed : Set (ℤ × ℤ))) :
    (interiorZeroSignedEquiv γ a ha haEven hconn h).1.1 z = h.1.1 z := rfl

@[simp] lemma interiorZeroSignedEquiv_symm_apply_values (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h : SignedHom (zeroCircuitBoundaryData γ))
    (z : (γ.enclosed : Set (ℤ × ℤ))) :
    (zeroSignedToInterior γ a ha h).1.1 z = h.1.1 z := rfl

/-- Transport of the exact uniform interior law to the signed carrier. -/
theorem interiorUniformLaw_map_zeroSignedEquiv (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (haEven : EvenVertex a.1)
    (hconn : (latticeGraph.induce (γ.enclosed : Set (ℤ × ℤ))).Preconnected)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    [Fintype (SignedHom (zeroCircuitBoundaryData γ))]
    [Nonempty (SignedHom (zeroCircuitBoundaryData γ))] :
    (interiorUniformLaw γ a 0).map (interiorZeroSignedEquiv γ a ha haEven hconn) =
      PMF.uniformOfFintype (SignedHom (zeroCircuitBoundaryData γ)) := by
  let e := interiorZeroSignedEquiv γ a ha haEven hconn
  change (PMF.uniformOfFintype (InteriorExtension γ a 0)).map e =
    PMF.uniformOfFintype (SignedHom (zeroCircuitBoundaryData γ))
  apply PMF.ext
  intro h
  rw [PMF.map_apply]
  conv_lhs => rw [← e.apply_symm_apply h]
  simp only [Equiv.apply_eq_iff_eq, PMF.uniformOfFintype_apply]
  rw [tsum_ite_eq' (e.symm h), Fintype.card_congr e]

/-- Admissibility transported from a nonempty finite genuine interior fibre. -/
theorem zeroCircuitAdmissible (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (haEven : EvenVertex a.1)
    (hconn : (latticeGraph.induce (γ.enclosed : Set (ℤ × ℤ))).Preconnected)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)] :
    Admissible (zeroCircuitBoundaryData γ) where
  finite := (interiorZeroSignedEquiv γ a ha haEven hconn).finite_iff.mp inferInstance
  nonempty := Nonempty.map (interiorZeroSignedEquiv γ a ha haEven hconn) inferInstance

/-- Splice a fresh zero-boundary interior into a retained exterior.  This is
an ambient source-current carrier; no unsupported global-height assertion is
made for the artificial zero extension used by the exploration catalogue. -/
def currentOfInterior (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (exterior : ℤ × ℤ → ℤ)
    (h : InteriorExtension γ a 0) : ShiftedCurrent v := by
  let H : ℤ × ℤ → ℤ := fun z => if hz : z ∈ γ.enclosed then h.1.1 ⟨z, hz⟩ else exterior z
  exact
    { currentHeight := H
      root :=
        { certificate := γ.recertify H (by
            intro z hz
            have hzD : z ∈ γ.enclosed := γ.circuit_subset z hz
            simp only [H, dif_pos hzD, h.2 ⟨z, hzD⟩ hz]
            decide)
          height := 0
          exact_level := by
            intro z hz
            have hzD : z ∈ γ.enclosed := γ.circuit_subset z hz
            simp [H, hzD, h.2 ⟨z, hzD⟩ hz] }
      root_height := rfl }

@[simp] lemma currentOfInterior_apply_of_mem (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (exterior : ℤ × ℤ → ℤ)
    (h : InteriorExtension γ a 0) {z : ℤ × ℤ} (hz : z ∈ γ.enclosed) :
    (currentOfInterior γ a exterior h).currentHeight z = h.1.1 ⟨z, hz⟩ := by
  simp [currentOfInterior, hz]

@[simp] lemma currentOfInterior_apply_of_not_mem (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (exterior : ℤ × ℤ → ℤ)
    (h : InteriorExtension γ a 0) {z : ℤ × ℤ} (hz : z ∉ γ.enclosed) :
    (currentOfInterior γ a exterior h).currentHeight z = exterior z := by
  simp [currentOfInterior, hz]

@[simp] lemma currentOfInterior_root_enclosed (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (exterior : ℤ × ℤ → ℤ)
    (h : InteriorExtension γ a 0) :
    (currentOfInterior γ a exterior h).root.certificate.enclosed = γ.enclosed := rfl

@[simp] lemma currentOfInterior_root_circuit (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (exterior : ℤ × ℤ → ℤ)
    (h : InteriorExtension γ a 0) :
    (currentOfInterior γ a exterior h).root.certificate.circuit = γ.circuit := rfl


/-- Two zero-normalized currents on one domain, with the second signed height
absolutely dominated by the first throughout their common current domain. -/
structure OrderedCurrentPair (v : ℤ × ℤ) where
  high : ShiftedCurrent v
  low : ShiftedCurrent v
  same_domain : high.root.certificate.enclosed = low.root.certificate.enclosed
  abs_le : ∀ z ∈ high.root.certificate.enclosed,
    |low.currentHeight z| ≤ |high.currentHeight z|

@[ext] theorem OrderedCurrentPair.ext {p q : OrderedCurrentPair v}
    (hhigh : p.high = q.high) (hlow : p.low = q.low) : p = q := by
  cases p
  cases q
  cases hhigh
  cases hlow
  rfl

/-- The diagonal ordered pair of one zero-normalized current. -/
def diagonalOrderedCurrentPair (s : ShiftedCurrent v) : OrderedCurrentPair v where
  high := s
  low := s
  same_domain := rfl
  abs_le := by intro z hz; exact le_rfl

@[simp] lemma diagonalOrderedCurrentPair_high (s : ShiftedCurrent v) :
    (diagonalOrderedCurrentPair s).high = s := rfl

@[simp] lemma diagonalOrderedCurrentPair_low (s : ShiftedCurrent v) :
    (diagonalOrderedCurrentPair s).low = s := rfl

/-- The exact extra conditions needed for two actual source steps to form an
ordered paired step: common selected domain, common global normalization
shift, and the literal post-shift domination.  The last condition is essential:
a common shift alone does not preserve absolute-value order. -/
def CommonShiftStep (p : OrderedCurrentPair v) (high low : ShiftedCurrent v) : Prop :=
  high.root.certificate.enclosed = low.root.certificate.enclosed ∧
    (∀ z, high.currentHeight z - p.high.currentHeight z =
      low.currentHeight z - p.low.currentHeight z) ∧
    ∀ z ∈ high.root.certificate.enclosed, |low.currentHeight z| ≤ |high.currentHeight z|

/-- Package two successful source successors with a common shift. -/
def orderedCurrentPairOfStep (p : OrderedCurrentPair v) {high low : ShiftedCurrent v}
    (hstep : CommonShiftStep p high low) : OrderedCurrentPair v where
  high := high
  low := low
  same_domain := hstep.1
  abs_le := hstep.2.2


/-- The genuine stopped paired source-simple step.  Any failed source step,
unequal selected domain, or unequal normalization shift produces `none`. -/
noncomputable def pairedSourceSimpleNext? (p : OrderedCurrentPair v) :
    Option (OrderedCurrentPair v) :=
  match sourceSimpleNext? p.high, sourceSimpleNext? p.low with
  | some high, some low =>
      if hstep : CommonShiftStep p high low then
        some (orderedCurrentPairOfStep p hstep)
      else none
  | _, _ => none

theorem pairedSourceSimpleNext?_spec {p q : OrderedCurrentPair v}
    (hnext : pairedSourceSimpleNext? p = some q) :
    sourceSimpleNext? p.high = some q.high ∧
      sourceSimpleNext? p.low = some q.low ∧ CommonShiftStep p q.high q.low := by
  cases hh : sourceSimpleNext? p.high with
  | none => simp [pairedSourceSimpleNext?, hh] at hnext
  | some high =>
      cases hl : sourceSimpleNext? p.low with
      | none => simp [pairedSourceSimpleNext?, hh, hl] at hnext
      | some low =>
          by_cases hs : CommonShiftStep p high low
          · simp only [pairedSourceSimpleNext?, hh, hl, hs, dif_pos, Option.some.injEq]
              at hnext
            cases hnext
            exact ⟨rfl, rfl, hs⟩
          · simp [pairedSourceSimpleNext?, hh, hl, hs] at hnext

/-- Diagonal pairs never fail the additional paired checks: their paired next
step is exactly the source next step mapped through the diagonal constructor. -/
theorem pairedSourceSimpleNext?_diagonal (s : ShiftedCurrent v) :
    pairedSourceSimpleNext? (diagonalOrderedCurrentPair s) =
      (sourceSimpleNext? s).map diagonalOrderedCurrentPair := by
  cases hn : sourceSimpleNext? s with
  | none => simp [pairedSourceSimpleNext?, diagonalOrderedCurrentPair_high,
        diagonalOrderedCurrentPair_low, hn]
  | some t =>
      have hs : CommonShiftStep (diagonalOrderedCurrentPair s) t t := by
        refine ⟨rfl, ?_, ?_⟩
        · intro z
          rfl
        · intro z hz
          exact le_rfl
      simp only [pairedSourceSimpleNext?, diagonalOrderedCurrentPair_high,
        diagonalOrderedCurrentPair_low, hn, hs, dif_pos, Option.map_some]
      apply congrArg some
      apply OrderedCurrentPair.ext <;> rfl

/-- Fuel-bounded single-source iteration with an exact permanent stop. -/
noncomputable def sourceSimpleStoppedIterate : ℕ → ShiftedCurrent v → Option (ShiftedCurrent v)
  | 0, s => some s
  | n + 1, s => (sourceSimpleStoppedIterate n s).bind sourceSimpleNext?

/-- Fuel-bounded paired iteration.  This is a real recursion: stage `n+1`
consumes the paired survivors of stage `n`, not a fresh one-step product. -/
noncomputable def pairedSourceSimpleStoppedIterate :
    ℕ → OrderedCurrentPair v → Option (OrderedCurrentPair v)
  | 0, p => some p
  | n + 1, p => (pairedSourceSimpleStoppedIterate n p).bind pairedSourceSimpleNext?

@[simp] lemma pairedSourceSimpleStoppedIterate_zero (p : OrderedCurrentPair v) :
    pairedSourceSimpleStoppedIterate 0 p = some p := rfl

/-- Every surviving paired iterate is the corresponding iterate of the actual
single-source recursion in its first coordinate. -/
theorem pairedSourceSimpleStoppedIterate_high {n : ℕ} {p q : OrderedCurrentPair v}
    (hq : pairedSourceSimpleStoppedIterate n p = some q) :
    sourceSimpleStoppedIterate n p.high = some q.high := by
  induction n generalizing p q with
  | zero =>
      simp only [pairedSourceSimpleStoppedIterate, Option.some.injEq] at hq
      cases hq
      rfl
  | succ n ih =>
      cases hn : pairedSourceSimpleStoppedIterate n p with
      | none => simp [pairedSourceSimpleStoppedIterate, hn] at hq
      | some r =>
          have hnext : pairedSourceSimpleNext? r = some q := by
            simpa [pairedSourceSimpleStoppedIterate, hn] using hq
          have hp : sourceSimpleStoppedIterate n p.high = some r.high := ih hn
          have hs := (pairedSourceSimpleNext?_spec hnext).1
          simp [sourceSimpleStoppedIterate, hp, hs]

/-- Every surviving paired iterate is likewise the actual second single-source
iterate. -/
theorem pairedSourceSimpleStoppedIterate_low {n : ℕ} {p q : OrderedCurrentPair v}
    (hq : pairedSourceSimpleStoppedIterate n p = some q) :
    sourceSimpleStoppedIterate n p.low = some q.low := by
  induction n generalizing p q with
  | zero =>
      simp only [pairedSourceSimpleStoppedIterate, Option.some.injEq] at hq
      cases hq
      rfl
  | succ n ih =>
      cases hn : pairedSourceSimpleStoppedIterate n p with
      | none => simp [pairedSourceSimpleStoppedIterate, hn] at hq
      | some r =>
          have hnext : pairedSourceSimpleNext? r = some q := by
            simpa [pairedSourceSimpleStoppedIterate, hn] using hq
          have hp : sourceSimpleStoppedIterate n p.low = some r.low := ih hn
          have hs := (pairedSourceSimpleNext?_spec hnext).2.1
          simp [sourceSimpleStoppedIterate, hp, hs]

/-- On the diagonal the full stopped iteration agrees with the single-source
iteration at every fuel, giving a non-vacuous arbitrary-depth continuation. -/
theorem pairedSourceSimpleStoppedIterate_diagonal (n : ℕ) (s : ShiftedCurrent v) :
    pairedSourceSimpleStoppedIterate n (diagonalOrderedCurrentPair s) =
      (sourceSimpleStoppedIterate n s).map diagonalOrderedCurrentPair := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      simp only [pairedSourceSimpleStoppedIterate, sourceSimpleStoppedIterate, ih]
      cases hn : sourceSimpleStoppedIterate n s with
      | none => rfl
      | some t =>
          simp only [Option.map_some, Option.bind_some]
          exact pairedSourceSimpleNext?_diagonal t

/-- The full retained paired history, stopped at the first failed paired step. -/
noncomputable def pairedSourceSimpleStoppedTrace :
    ℕ → OrderedCurrentPair v → List (OrderedCurrentPair v)
  | 0, _ => []
  | n + 1, p =>
      match pairedSourceSimpleNext? p with
      | none => []
      | some q => q :: pairedSourceSimpleStoppedTrace n q

/-- Every state retained by the paired history is genuinely in the first
source-simple shifted trace at the same fuel. -/
theorem mem_sourceSimpleShiftedTrace_high_of_mem_paired {n : ℕ} {p q : OrderedCurrentPair v}
    (hq : q ∈ pairedSourceSimpleStoppedTrace n p) :
    q.high ∈ sourceSimpleShiftedTrace n p.high := by
  induction n generalizing p q with
  | zero => simp [pairedSourceSimpleStoppedTrace] at hq
  | succ n ih =>
      cases hn : pairedSourceSimpleNext? p with
      | none => simp [pairedSourceSimpleStoppedTrace, hn] at hq
      | some r =>
          have hs := (pairedSourceSimpleNext?_spec hn).1
          rw [pairedSourceSimpleStoppedTrace, hn] at hq
          rw [sourceSimpleShiftedTrace_eq_cons hs]
          simp only [List.mem_cons] at hq ⊢
          rcases hq with rfl | hq
          · exact Or.inl rfl
          · exact Or.inr (ih hq)

/-- Every retained paired state is likewise in the second actual shifted trace. -/
theorem mem_sourceSimpleShiftedTrace_low_of_mem_paired {n : ℕ} {p q : OrderedCurrentPair v}
    (hq : q ∈ pairedSourceSimpleStoppedTrace n p) :
    q.low ∈ sourceSimpleShiftedTrace n p.low := by
  induction n generalizing p q with
  | zero => simp [pairedSourceSimpleStoppedTrace] at hq
  | succ n ih =>
      cases hn : pairedSourceSimpleNext? p with
      | none => simp [pairedSourceSimpleStoppedTrace, hn] at hq
      | some r =>
          have hs := (pairedSourceSimpleNext?_spec hn).2.1
          rw [pairedSourceSimpleStoppedTrace, hn] at hq
          rw [sourceSimpleShiftedTrace_eq_cons hs]
          simp only [List.mem_cons] at hq ⊢
          rcases hq with rfl | hq
          · exact Or.inl rfl
          · exact Or.inr (ih hq)

/-- The retained diagonal paired history is the full single-source shifted
trace, not merely its final state or a one-step factorization. -/
theorem pairedSourceSimpleStoppedTrace_diagonal (n : ℕ) (s : ShiftedCurrent v) :
    pairedSourceSimpleStoppedTrace n (diagonalOrderedCurrentPair s) =
      (sourceSimpleShiftedTrace n s).map diagonalOrderedCurrentPair := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      cases hn : sourceSimpleNext? s with
      | none =>
          rw [pairedSourceSimpleStoppedTrace, pairedSourceSimpleNext?_diagonal, hn,
            sourceSimpleShiftedTrace_eq_nil_of_none hn]
          rfl
      | some t =>
          rw [pairedSourceSimpleStoppedTrace, sourceSimpleShiftedTrace_eq_cons hn]
          have hp : pairedSourceSimpleNext? (diagonalOrderedCurrentPair s) =
              some (diagonalOrderedCurrentPair t) := by
            rw [pairedSourceSimpleNext?_diagonal, hn]
            rfl
          rw [hp]
          simp only [List.map_cons, List.cons.injEq, true_and]
          exact ih t

/-- Convert a zero-normalized current root to the modulo-six certificate used
by the existing common-zero splice API. -/
def currentZeroSixLoop (s : ShiftedCurrent v) : CertifiedLevelLoop s.currentHeight v 6 where
  circuit := s.root.certificate.circuit
  enclosed := s.root.certificate.enclosed
  exterior := s.root.certificate.exterior
  target_mem := s.root.certificate.target_mem
  circuit_subset := s.root.certificate.circuit_subset
  exterior_not_mem := s.root.certificate.exterior_not_mem
  exterior_not_circuit := s.root.certificate.exterior_not_circuit
  separates := s.root.certificate.separates
  level := by
    intro z hz
    rw [s.currentHeight_on_circuit hz]
    decide
  circuit_ne := s.root.certificate.circuit_ne

lemma outermostEnclosedLoop_singleton {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (γ : CertifiedLevelLoop h v 6) (hγ : ({γ} : Finset _).Nonempty) :
    outermostEnclosedLoop {γ} hγ = γ := by
  have hm := outermostEnclosedLoop_mem {γ} hγ
  simpa using hm

/-- The successful adaptive observation at the current common root. -/
def orderedPairLoopState (p : OrderedCurrentPair v) : AdaptiveLoopState v where
  unprimed := p.high.root.certificate.enclosed
  prime := some p.high.root.certificate.enclosed
  prime_subset := by
    intro D hD
    cases Option.some.inj hD
    exact Finset.Subset.refl _
  succeeded := true

/-- Ordered support turns the first current root into a common-zero stable
observation for both currents. -/
theorem orderedPair_commonZeroHeightLoop (p : OrderedCurrentPair v) :
    CommonZeroHeightLoop (orderedPairLoopState p)
      p.high.currentHeight p.low.currentHeight := by
  let γ := currentZeroSixLoop p.high
  let hγ : ({γ} : Finset _).Nonempty := by simp
  have hout : outermostEnclosedLoop {γ} hγ = γ := outermostEnclosedLoop_singleton γ hγ
  apply commonZeroHeightLoop_of_abs_le {γ} hγ
  · simp only [hout]
    exact ⟨by simp [orderedPairLoopState, γ, currentZeroSixLoop],
      by simp [orderedPairLoopState, γ, currentZeroSixLoop], rfl⟩
  · rw [hout]
    intro z hz
    exact p.high.currentHeight_on_circuit hz
  · rw [hout]
    intro z hz
    exact p.abs_le z (p.high.root.certificate.circuit_subset z hz)

/-- Height agreement on the whole current enclosed observation region after
the literal successful common-zero splice. -/
theorem orderedPair_commonZeroPair_agree (p : OrderedCurrentPair v)
    {z : ℤ × ℤ} (hz : z ∈ p.high.root.certificate.enclosed) :
    (commonZeroHeightPair (orderedPairLoopState p)
      p.high.currentHeight p.low.currentHeight).1 z =
    (commonZeroHeightPair (orderedPairLoopState p)
      p.high.currentHeight p.low.currentHeight).2 z := by
  apply commonZeroHeightPair_agree_of_mem (orderedPair_commonZeroHeightLoop p)
  simpa [orderedPairLoopState] using hz

/-- The same successful splice gives color agreement on the whole region. -/
theorem orderedPair_commonZeroPair_color_agree (p : OrderedCurrentPair v)
    {z : ℤ × ℤ} (hz : z ∈ p.high.root.certificate.enclosed) :
    (((commonZeroHeightPair (orderedPairLoopState p)
      p.high.currentHeight p.low.currentHeight).1 z : ℤ) : ZMod 3) =
    (((commonZeroHeightPair (orderedPairLoopState p)
      p.high.currentHeight p.low.currentHeight).2 z : ℤ) : ZMod 3) :=
  congrArg (fun k : ℤ => (k : ZMod 3)) (orderedPair_commonZeroPair_agree p hz)


/-- Mapping a PMF depends only on its values on the charged support. -/
theorem PMF.map_congr_support {α β : Type*} (μ : PMF α) (f g : α → β)
    (h : ∀ a ∈ μ.support, f a = g a) : μ.map f = μ.map g := by
  apply PMF.ext
  intro b
  simp only [PMF.map_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · have hzero : μ a = 0 := (PMF.apply_eq_zero_iff μ a).mpr ha
    simp [hzero]

/-- Turn any signed pair into an ordered current pair.  Off the ordered event
we use the harmless diagonal fallback.  All uses below prove equality with the
genuine ordered construction on the support of the ordered kernel. -/
noncomputable def orderedCurrentPairOfSignedPair (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior lowExterior : ℤ × ℤ → ℤ)
    (p : SignedHom (zeroCircuitBoundaryData γ) × SignedHom (zeroCircuitBoundaryData γ)) :
    OrderedCurrentPair v := by
  classical
  exact if hord : ∀ z : (γ.enclosed : Set (ℤ × ℤ)),
      |p.2.1.1 z| ≤ |p.1.1.1 z| then
    { high := currentOfInterior γ a highExterior (zeroSignedToInterior γ a ha p.1)
      low := currentOfInterior γ a lowExterior (zeroSignedToInterior γ a ha p.2)
      same_domain := rfl
      abs_le := by
        intro z hz
        rw [currentOfInterior_apply_of_mem γ a lowExterior _ hz,
          currentOfInterior_apply_of_mem γ a highExterior _ hz]
        exact hord ⟨z, hz⟩ }
  else
    { high := currentOfInterior γ a highExterior (zeroSignedToInterior γ a ha p.1)
      low := currentOfInterior γ a lowExterior (zeroSignedToInterior γ a ha p.1)
      same_domain := rfl
      abs_le := by
        intro z hz
        rw [currentOfInterior_apply_of_mem γ a lowExterior _ hz,
          currentOfInterior_apply_of_mem γ a highExterior _ hz] }

/-- The actual ordered kernel on one genuine zero-boundary interior. -/
noncomputable def zeroOrderedSignedPMF (γ : LoopGeometry v)
    [Admissible (zeroCircuitBoundaryData γ)] :
    PMF (SignedHom (zeroCircuitBoundaryData γ) × SignedHom (zeroCircuitBoundaryData γ)) :=
  planarSignedAbsoluteOrderedPMF (zeroCircuitBoundaryData γ) (zeroCircuitBoundaryData γ)
    (BoundaryOrder.refl _)

lemma orderedCurrentPairOfSignedPair_high_of_mem (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior lowExterior : ℤ × ℤ → ℤ)
    [Admissible (zeroCircuitBoundaryData γ)]
    {p : SignedHom (zeroCircuitBoundaryData γ) × SignedHom (zeroCircuitBoundaryData γ)}
    (hp : p ∈ (zeroOrderedSignedPMF γ).support) :
    (orderedCurrentPairOfSignedPair γ a ha highExterior lowExterior p).high =
      currentOfInterior γ a highExterior (zeroSignedToInterior γ a ha p.1) := by
  have hord := planarSignedAbsoluteOrderedPMF_abs_le
    (zeroCircuitBoundaryData γ) (zeroCircuitBoundaryData γ) (BoundaryOrder.refl _) hp
  rw [orderedCurrentPairOfSignedPair, dif_pos hord]

lemma orderedCurrentPairOfSignedPair_low_of_mem (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior lowExterior : ℤ × ℤ → ℤ)
    [Admissible (zeroCircuitBoundaryData γ)]
    {p : SignedHom (zeroCircuitBoundaryData γ) × SignedHom (zeroCircuitBoundaryData γ)}
    (hp : p ∈ (zeroOrderedSignedPMF γ).support) :
    (orderedCurrentPairOfSignedPair γ a ha highExterior lowExterior p).low =
      currentOfInterior γ a lowExterior (zeroSignedToInterior γ a ha p.2) := by
  have hord := planarSignedAbsoluteOrderedPMF_abs_le
    (zeroCircuitBoundaryData γ) (zeroCircuitBoundaryData γ) (BoundaryOrder.refl _) hp
  rw [orderedCurrentPairOfSignedPair, dif_pos hord]

/-- Exact first signed marginal at the source current produced by the ordered
kernel. -/
theorem zeroOrderedSignedPMF_map_high (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior lowExterior : ℤ × ℤ → ℤ)
    [Admissible (zeroCircuitBoundaryData γ)] :
    (zeroOrderedSignedPMF γ).map
        (fun p => (orderedCurrentPairOfSignedPair γ a ha highExterior lowExterior p).high) =
      (PMF.uniformOfFintype (SignedHom (zeroCircuitBoundaryData γ))).map
        (fun h => currentOfInterior γ a highExterior (zeroSignedToInterior γ a ha h)) := by
  let f : SignedHom (zeroCircuitBoundaryData γ) → ShiftedCurrent v :=
    fun h => currentOfInterior γ a highExterior (zeroSignedToInterior γ a ha h)
  calc
    _ = (zeroOrderedSignedPMF γ).map (f ∘ Prod.fst) := by
      apply PMF.map_congr_support
      intro p hp
      exact orderedCurrentPairOfSignedPair_high_of_mem γ a ha highExterior lowExterior hp
    _ = ((zeroOrderedSignedPMF γ).map Prod.fst).map f := by rw [PMF.map_comp]
    _ = _ := by
      rw [zeroOrderedSignedPMF, planarSignedAbsoluteOrderedPMF_map_fst]

/-- Exact second signed marginal; the two coordinates retain their correlated
ordered-kernel history rather than being replaced by a product. -/
theorem zeroOrderedSignedPMF_map_low (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior lowExterior : ℤ × ℤ → ℤ)
    [Admissible (zeroCircuitBoundaryData γ)] :
    (zeroOrderedSignedPMF γ).map
        (fun p => (orderedCurrentPairOfSignedPair γ a ha highExterior lowExterior p).low) =
      (PMF.uniformOfFintype (SignedHom (zeroCircuitBoundaryData γ))).map
        (fun h => currentOfInterior γ a lowExterior (zeroSignedToInterior γ a ha h)) := by
  let f : SignedHom (zeroCircuitBoundaryData γ) → ShiftedCurrent v :=
    fun h => currentOfInterior γ a lowExterior (zeroSignedToInterior γ a ha h)
  calc
    _ = (zeroOrderedSignedPMF γ).map (f ∘ Prod.snd) := by
      apply PMF.map_congr_support
      intro p hp
      exact orderedCurrentPairOfSignedPair_low_of_mem γ a ha highExterior lowExterior hp
    _ = ((zeroOrderedSignedPMF γ).map Prod.snd).map f := by rw [PMF.map_comp]
    _ = _ := by
      rw [zeroOrderedSignedPMF, planarSignedAbsoluteOrderedPMF_map_snd]

/-- The exact depth-`n` stopped paired law. -/
noncomputable def pairedOrderedDepthLaw (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior lowExterior : ℤ × ℤ → ℤ) (n : ℕ)
    [Admissible (zeroCircuitBoundaryData γ)] : PMF (Option (OrderedCurrentPair v)) :=
  (zeroOrderedSignedPMF γ).map fun p =>
    pairedSourceSimpleStoppedIterate n
      (orderedCurrentPairOfSignedPair γ a ha highExterior lowExterior p)

/-- Exact first-current marginal formula at arbitrary depth. -/
theorem pairedOrderedDepthLaw_map_high (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior lowExterior : ℤ × ℤ → ℤ) (n : ℕ)
    [Admissible (zeroCircuitBoundaryData γ)] :
    (pairedOrderedDepthLaw γ a ha highExterior lowExterior n).map
        (Option.map OrderedCurrentPair.high) =
      (zeroOrderedSignedPMF γ).map fun p =>
        (pairedSourceSimpleStoppedIterate n
          (orderedCurrentPairOfSignedPair γ a ha highExterior lowExterior p)).map
            OrderedCurrentPair.high := by
  rw [pairedOrderedDepthLaw, PMF.map_comp]
  rfl

/-- Exact second-current marginal formula at arbitrary depth. -/
theorem pairedOrderedDepthLaw_map_low (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior lowExterior : ℤ × ℤ → ℤ) (n : ℕ)
    [Admissible (zeroCircuitBoundaryData γ)] :
    (pairedOrderedDepthLaw γ a ha highExterior lowExterior n).map
        (Option.map OrderedCurrentPair.low) =
      (zeroOrderedSignedPMF γ).map fun p =>
        (pairedSourceSimpleStoppedIterate n
          (orderedCurrentPairOfSignedPair γ a ha highExterior lowExterior p)).map
            OrderedCurrentPair.low := by
  rw [pairedOrderedDepthLaw, PMF.map_comp]
  rfl

/-- At depth zero the stopped first marginal reduces to the exact uniform
signed current law transported from the genuine interior fibre. -/
theorem pairedOrderedDepthLaw_zero_map_high (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior lowExterior : ℤ × ℤ → ℤ)
    [Admissible (zeroCircuitBoundaryData γ)] :
    (pairedOrderedDepthLaw γ a ha highExterior lowExterior 0).map
        (Option.map OrderedCurrentPair.high) =
      (PMF.uniformOfFintype (SignedHom (zeroCircuitBoundaryData γ))).map
        (fun h => some (currentOfInterior γ a highExterior
          (zeroSignedToInterior γ a ha h))) := by
  rw [pairedOrderedDepthLaw_map_high]
  simp only [pairedSourceSimpleStoppedIterate_zero, Option.map_some]
  have hs := congrArg (PMF.map (fun x => some x))
    (zeroOrderedSignedPMF_map_high γ a ha highExterior lowExterior)
  simpa only [PMF.map_comp, Function.comp_def] using hs

/-- Depth-zero second marginal, with the same exact signed law. -/
theorem pairedOrderedDepthLaw_zero_map_low (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior lowExterior : ℤ × ℤ → ℤ)
    [Admissible (zeroCircuitBoundaryData γ)] :
    (pairedOrderedDepthLaw γ a ha highExterior lowExterior 0).map
        (Option.map OrderedCurrentPair.low) =
      (PMF.uniformOfFintype (SignedHom (zeroCircuitBoundaryData γ))).map
        (fun h => some (currentOfInterior γ a lowExterior
          (zeroSignedToInterior γ a ha h))) := by
  rw [pairedOrderedDepthLaw_map_low]
  simp only [pairedSourceSimpleStoppedIterate_zero, Option.map_some]
  have hs := congrArg (PMF.map (fun x => some x))
    (zeroOrderedSignedPMF_map_low γ a ha highExterior lowExterior)
  simpa only [PMF.map_comp, Function.comp_def] using hs

/-- On every charged surviving depth-`n` sample, the high observation is the
actual next stable observation of the single-source recursion. -/
theorem sourceSimpleStoppedIterate_high_of_paired_depth (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior lowExterior : ℤ × ℤ → ℤ) {n : ℕ}
    [Admissible (zeroCircuitBoundaryData γ)]
    {p : SignedHom (zeroCircuitBoundaryData γ) × SignedHom (zeroCircuitBoundaryData γ)}
    (hp : p ∈ (zeroOrderedSignedPMF γ).support) {q : OrderedCurrentPair v}
    (hq : pairedSourceSimpleStoppedIterate n
      (orderedCurrentPairOfSignedPair γ a ha highExterior lowExterior p) = some q) :
    sourceSimpleStoppedIterate n (currentOfInterior γ a highExterior
      (zeroSignedToInterior γ a ha p.1)) = some q.high := by
  have hs := pairedSourceSimpleStoppedIterate_high hq
  rwa [orderedCurrentPairOfSignedPair_high_of_mem γ a ha highExterior lowExterior hp] at hs

/-- The corresponding second next-stable-observation identity. -/
theorem sourceSimpleStoppedIterate_low_of_paired_depth (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior lowExterior : ℤ × ℤ → ℤ) {n : ℕ}
    [Admissible (zeroCircuitBoundaryData γ)]
    {p : SignedHom (zeroCircuitBoundaryData γ) × SignedHom (zeroCircuitBoundaryData γ)}
    (hp : p ∈ (zeroOrderedSignedPMF γ).support) {q : OrderedCurrentPair v}
    (hq : pairedSourceSimpleStoppedIterate n
      (orderedCurrentPairOfSignedPair γ a ha highExterior lowExterior p) = some q) :
    sourceSimpleStoppedIterate n (currentOfInterior γ a lowExterior
      (zeroSignedToInterior γ a ha p.2)) = some q.low := by
  have hs := pairedSourceSimpleStoppedIterate_low hq
  rwa [orderedCurrentPairOfSignedPair_low_of_mem γ a ha highExterior lowExterior hp] at hs

/-- PMF product in bind/map form; unlike a finite-expectation interface this
needs no finiteness assumption on the ambient current types. -/
noncomputable def pmfProduct {X Y : Type*} (μ : PMF X) (ν : PMF Y) : PMF (X × Y) :=
  μ.bind fun x => ν.map fun y => (x, y)

@[simp] theorem pmfProduct_map_fst {X Y : Type*} (μ : PMF X) (ν : PMF Y) :
    (pmfProduct μ ν).map Prod.fst = μ := by
  simp only [pmfProduct, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst (x : X) : (ν.map fun _ => x) = PMF.pure x := by
    convert PMF.map_const ν x
    rfl
  simp_rw [hconst]
  exact PMF.bind_pure μ

@[simp] theorem pmfProduct_map_snd {X Y : Type*} (μ : PMF X) (ν : PMF Y) :
    (pmfProduct μ ν).map Prod.snd = ν := by
  simp only [pmfProduct, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hid : (ν.map fun y : Y => y) = ν := by
    convert PMF.map_id ν
    rfl
  simp_rw [hid]
  exact PMF.bind_const μ ν

/-- The retained high exterior of a next-state history, restricted to the
actual complement of the current source domain. -/
def retainedExterior (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (s : ShiftedCurrentWithInterior γ a) :
    {z : ℤ × ℤ // z ∉ γ.enclosed} → ℤ :=
  fun z => s.current.currentHeight z.1

/-- Whole low output: its own retained base history together with the stopped
low current at the requested depth. -/
noncomputable def pairedDepthSecondLaw (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior : ℤ × ℤ → ℤ) (νlow : PMF (ShiftedCurrentWithInterior γ a)) (n : ℕ)
    [Admissible (zeroCircuitBoundaryData γ)] :
    PMF (ShiftedCurrentWithInterior γ a × Option (ShiftedCurrent v)) :=
  νlow.bind fun lowBase =>
    (zeroOrderedSignedPMF γ).map fun p =>
      (lowBase, (pairedSourceSimpleStoppedIterate n
        (orderedCurrentPairOfSignedPair γ a ha highExterior
          lowBase.current.currentHeight p)).map OrderedCurrentPair.low)

/-- Joint retained-exterior/whole-second law at arbitrary recursion depth.
The high exterior history is sampled separately and is never read by the
paired recursion. -/
noncomputable def pairedDepthExteriorSecondLaw (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior : ℤ × ℤ → ℤ)
    (νhigh νlow : PMF (ShiftedCurrentWithInterior γ a)) (n : ℕ)
    [Admissible (zeroCircuitBoundaryData γ)] :
    PMF (({z : ℤ × ℤ // z ∉ γ.enclosed} → ℤ) ×
      (ShiftedCurrentWithInterior γ a × Option (ShiftedCurrent v))) :=
  pmfProduct ((νhigh.map (retainedExterior γ a))) (pairedDepthSecondLaw γ a ha highExterior νlow n)

/-- Direct sequential-sampling form of the exterior/second law: first sample
the actual high history, retain its exterior, and independently continue the
whole low/paired process. -/
theorem pairedDepthExteriorSecondLaw_eq_bind (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior : ℤ × ℤ → ℤ)
    (νhigh νlow : PMF (ShiftedCurrentWithInterior γ a)) (n : ℕ)
    [Admissible (zeroCircuitBoundaryData γ)] :
    pairedDepthExteriorSecondLaw γ a ha highExterior νhigh νlow n =
      νhigh.bind fun highBase =>
        (pairedDepthSecondLaw γ a ha highExterior νlow n).map fun second =>
          (retainedExterior γ a highBase, second) := by
  rw [pairedDepthExteriorSecondLaw, pmfProduct, PMF.bind_map]
  rfl

/-- Literal retained-exterior/whole-second independence at every depth. -/
theorem pairedDepthExteriorSecondLaw_eq_product (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior : ℤ × ℤ → ℤ)
    (νhigh νlow : PMF (ShiftedCurrentWithInterior γ a)) (n : ℕ)
    [Admissible (zeroCircuitBoundaryData γ)] :
    pairedDepthExteriorSecondLaw γ a ha highExterior νhigh νlow n =
      pmfProduct (νhigh.map (retainedExterior γ a)) (pairedDepthSecondLaw γ a ha highExterior νlow n) := rfl

@[simp] theorem pairedDepthExteriorSecondLaw_map_exterior (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior : ℤ × ℤ → ℤ)
    (νhigh νlow : PMF (ShiftedCurrentWithInterior γ a)) (n : ℕ)
    [Admissible (zeroCircuitBoundaryData γ)] :
    (pairedDepthExteriorSecondLaw γ a ha highExterior νhigh νlow n).map Prod.fst =
      νhigh.map (retainedExterior γ a) := by
  rw [pairedDepthExteriorSecondLaw, pmfProduct_map_fst]

@[simp] theorem pairedDepthExteriorSecondLaw_map_second (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (highExterior : ℤ × ℤ → ℤ)
    (νhigh νlow : PMF (ShiftedCurrentWithInterior γ a)) (n : ℕ)
    [Admissible (zeroCircuitBoundaryData γ)] :
    (pairedDepthExteriorSecondLaw γ a ha highExterior νhigh νlow n).map Prod.snd =
      pairedDepthSecondLaw γ a ha highExterior νlow n := by
  rw [pairedDepthExteriorSecondLaw, pmfProduct_map_snd]

end
end SquareIce.RaySpinka.PairedAdaptiveRecursion
