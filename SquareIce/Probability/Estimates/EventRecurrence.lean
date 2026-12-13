import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Union
import Mathlib.MeasureTheory.Measure.Real

set_option warningAsError true
set_option autoImplicit false

namespace SquareIce.EventRecurrence

open Filter MeasureTheory Set
open scoped Topology

variable {Ω : Type*}

/-- None of the events in the indicated finite interval occurs. -/
def noOccurrence (A : ℕ → Set Ω) (start length : ℕ) : Set Ω :=
  {ω | ∀ j < length, ω ∉ A (start + j)}

theorem noOccurrence_zero (A : ℕ → Set Ω) (start : ℕ) :
    noOccurrence A start 0 = univ := by
  ext ω
  simp [noOccurrence]

theorem noOccurrence_succ (A : ℕ → Set Ω) (start length : ℕ) :
    noOccurrence A start (length + 1) =
      noOccurrence A start length \ A (start + length) := by
  ext ω
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h length (by omega)⟩
  · rintro ⟨h, hlast⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · exact h j hj'
    · exact hlast

variable [MeasurableSpace Ω]

theorem measurableSet_noOccurrence {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (start length : ℕ) : MeasurableSet (noOccurrence A start length) := by
  induction length with
  | zero => rw [noOccurrence_zero]; exact MeasurableSet.univ
  | succ length ih => rw [noOccurrence_succ]; exact ih.diff (hA _)

/-- A uniform lower bound for success on the finite failure history makes the
events occur at arbitrarily large indices almost surely. -/
theorem ae_forall_exists_ge_mem_of_measureReal_inter_lower
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlower : ∀ start length,
      δ * μ.real (noOccurrence A start length) ≤
        μ.real (noOccurrence A start length ∩ A (start + length))) :
    ∀ᵐ ω ∂μ, ∀ start, ∃ n ≥ start, ω ∈ A n := by
  rw [ae_all_iff]
  intro start
  have htail (length : ℕ) : μ.real (noOccurrence A start length) ≤ (1 - δ) ^ length := by
    induction length with
    | zero => simp [noOccurrence_zero]
    | succ length ih =>
        let B := noOccurrence A start length
        let C := A (start + length)
        have hs : B ∩ C ⊆ B := inter_subset_left
        have hm : MeasurableSet (B ∩ C) := (measurableSet_noOccurrence hA start length).inter (hA _)
        have heq : B \ C = B \ (B ∩ C) := by
          ext x
          simp only [Set.mem_sdiff, mem_inter_iff]
          tauto
        rw [noOccurrence_succ, show noOccurrence A start length \ A (start + length) =
          B \ C from rfl, heq, measureReal_sdiff hs hm]
        calc
          μ.real B - μ.real (B ∩ C) ≤ (1 - δ) * μ.real B := by
            have h := hlower start length
            change δ * μ.real B ≤ μ.real (B ∩ C) at h
            linarith only [h]
          _ ≤ (1 - δ) ^ length * (1 - δ) := by
            rw [mul_comm (1 - δ)]
            exact mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hδ₁)
          _ = (1 - δ) ^ (length + 1) := (pow_succ _ _).symm
  rw [ae_iff]
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  refine le_antisymm ?_ measureReal_nonneg
  apply ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ₁) (by linarith))
  intro length
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (htail length)
  intro ω hω j _ hmem
  exact hω ⟨start + j, by omega, hmem⟩

/-- A prescribed pattern on each of a sequence of disjoint supports recurs
almost surely when its conditional probability has a uniform lower bound
against arbitrary observations on earlier supports. -/
theorem ae_forall_exists_ge_spinPattern_of_disjoint_support
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V X : Type*} [DecidableEq V]
    (spin : Ω → V → X) (S : ℕ → Finset V) (pattern : ℕ → V → X)
    (hS : Pairwise fun i j => Disjoint (S i) (S j))
    (hA : ∀ n, MeasurableSet {ω | ∀ v ∈ S n, spin ω v = pattern n v})
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlower : ∀ (n : ℕ) (J : Finset V), (∀ v ∈ J, ∃ i < n, v ∈ S i) →
      Disjoint J (S n) → ∀ F : Set (J → X),
      δ * μ.real {ω | (fun v : J => spin ω v.1) ∈ F} ≤
        μ.real ({ω | (fun v : J => spin ω v.1) ∈ F} ∩
          {ω | ∀ v ∈ S n, spin ω v = pattern n v})) :
    ∀ᵐ ω ∂μ, ∀ start, ∃ n ≥ start, ∀ v ∈ S n, spin ω v = pattern n v := by
  let A (n : ℕ) : Set Ω := {ω | ∀ v ∈ S n, spin ω v = pattern n v}
  apply ae_forall_exists_ge_mem_of_measureReal_inter_lower (A := A) hA hδ hδ₁
  intro start length
  let J := (Finset.range length).biUnion (fun j => S (start + j))
  have hJ (j : ℕ) (hj : j < length) : S (start + j) ⊆ J := by
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hv⟩
  have hp : ∀ v ∈ J, ∃ i < start + length, v ∈ S i := by
    intro v hv
    obtain ⟨j, hj, hmem⟩ := Finset.mem_biUnion.mp hv
    have hj' := Finset.mem_range.mp hj
    exact ⟨start + j, by omega, hmem⟩
  have hdis : Disjoint J (S (start + length)) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hnext
    obtain ⟨i, hi, hmem⟩ := hp v hv
    exact Finset.disjoint_left.mp (hS hi.ne) hmem hnext
  let F : Set (J → X) :=
    {f | ∀ j (hj : j < length),
      ¬ ∀ v (hv : v ∈ S (start + j)), f ⟨v, hJ j hj hv⟩ = pattern (start + j) v}
  have hhist : noOccurrence A start length = {ω | (fun v : J => spin ω v.1) ∈ F} := rfl
  rw [hhist]
  exact hlower (start + length) J hp hdis F

end SquareIce.EventRecurrence
