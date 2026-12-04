import SquareIce.Components.ActualOrderedCrossingStatistics
import SquareIce.Analysis.O2NativeCelwideFixedRatioProbability

set_option warningAsError true

/-! Unelaborated candidate: transfer the published crossing bound
from both orientations of the unpinned source to the actual normalized
arrow field. Keep the prefactor two with a larger q < 1. -/

open scoped ENNReal
open MeasureTheory Set Classical
namespace SquareIce.OrderedRectangleCrossings

open SquareIce Components InfiniteVolume TorusLimit
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability

noncomputable section

lemma signedAgreementPath_unanchor {h : Lattice → ℤ} {a κ : ℤ}
    (he : Even a) {γ : List Lattice}
    (C : SignedAgreementPath (fun z => h z - a) κ γ) :
    SignedAgreementPath h (signPow (a/2)*κ) γ := by
  refine ⟨?_, ?_⟩
  · apply List.forall_iff_forall_mem.mpr
    intro z hz
    have hspin := (List.forall_iff_forall_mem.mp C.1 z hz).2
    rw [evenSpin_sub_even h a he] at hspin
    refine ⟨(List.forall_iff_forall_mem.mp C.1 z hz).1, ?_⟩
    rcases signPow_eq_or (a/2) with hs | hs
    · simpa [hs] using hspin
    · simp only [hs, neg_one_mul] at hspin ⊢
      omega
  · apply C.2.imp_of_mem_imp
    intro u v _ _ huv
    exact (agreementDiagonal_sub_even_iff he u v).mp huv

/-- Retain the entire ordered crossing family under reanchoring; only
its initial sign may change. -/
theorem hasOrderedCrossings_unanchor {h : Lattice → ℤ} {a : ℤ} (he : Even a)
    {x : Lattice} {n m : ℕ} {d : Fin 4}
    (H : HasOrderedCrossings (fun z => h z - a) x n d 1 m) :
    HasOrderedCrossings h x n d (signPow (a/2)) m := by
  obtain ⟨z, hz, hpaths⟩ := H
  refine ⟨z, hz, fun i => ?_⟩
  obtain ⟨path, w, hhead, hlast, hstart, hend, hsupp, hp⟩ := hpaths i
  have hp' := signedAgreementPath_unanchor he hp
  have hsign : signPow (a/2)*(if (i : ℕ)%2 = 0 then (1 : ℤ) else -1) =
      (if (i : ℕ)%2 = 0 then signPow (a/2) else -signPow (a/2)) := by
    split <;> ring
  rw [hsign] at hp'
  exact ⟨path, w, hhead, hlast, hstart, hend, hsupp, hp'⟩

theorem actualOrderedCrossingZ_threshold_of_unpinned
    {ω : Environment} {h : Lattice → ℤ}
    (hh : HeightRep ω h) (he : Even (h 0))
    {x : Lattice} {t : ℝ} {d : Fin 4} {m : ℕ}
    (hm : 2*m ≤ actualOrderedCrossingZ ω x t d) :
    HasOrderedCrossings h x (crossingN t) d 1 (2*m) ∨
      HasOrderedCrossings h x (crossingN t) d (-1) (2*m) := by
  have H := (le_actualOrderedCrossingZ_iff ω x t d m).mp hm
  rw [normalizedHeight_eq_sub_origin hh] at H
  have H' := hasOrderedCrossings_unanchor he H
  rcases signPow_eq_or (h 0/2) with hs | hs
  · exact Or.inl (by simpa [hs] using H')
  · exact Or.inr (by simpa [hs] using H')

/-- The union of the two possible source orientations costs no
additional fixed prefactor: min(1,4*q^m) <= 2*(sqrt q)^m.
The source's sign-exchange symmetry may supply the second orientation. -/
theorem measure_actualOrderedCrossingZ_le_of_unpinned
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : Measure Environment} {arrows : Ω → Environment}
    (harrows : AEMeasurable arrows μ) (hπ : Measure.map arrows μ = π)
    (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    {q : ℝ} (hq : 0 < q) (x : Lattice) (t : ℝ) (d : Fin 4) (m : ℕ)
    (hplus : μ {s | HasOrderedCrossings (height s) x (crossingN t) d 1 (2*m)} ≤
      ENNReal.ofReal (2*q^m))
    (hminus : μ {s | HasOrderedCrossings (height s) x (crossingN t) d (-1) (2*m)} ≤
      ENNReal.ofReal (2*q^m))
    :
    π {ω | 2*m ≤ actualOrderedCrossingZ ω x t d} ≤
      ENNReal.ofReal (2*(Real.sqrt q)^m) := by
  let A : Set Ω := arrows ⁻¹' {ω | 2*m ≤ actualOrderedCrossingZ ω x t d}
  let P : Set Ω := {s | HasOrderedCrossings (height s) x (crossingN t) d 1 (2*m)}
  let N : Set Ω := {s | HasOrderedCrossings (height s) x (crossingN t) d (-1) (2*m)}
  have hsub : ∀ᵐ s ∂μ, s ∈ A → s ∈ P ∪ N := by
    filter_upwards [hheight] with s hs hA
    exact actualOrderedCrossingZ_threshold_of_unpinned hs.1 hs.2 hA
  have hZ : MeasurableSet {ω | 2*m ≤ actualOrderedCrossingZ ω x t d} :=
    measurableSet_le measurable_const (measurable_actualOrderedCrossingZ_native x t d)
  rw [← hπ, Measure.map_apply_of_aemeasurable harrows hZ]
  change μ A ≤ _
  have hu : μ A ≤ ENNReal.ofReal (4*q^m) := by
    calc
      μ A ≤ μ (P ∪ N) := measure_mono_ae hsub
      _ ≤ μ P + μ N := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2*q^m) + ENNReal.ofReal (2*q^m) :=
        add_le_add hplus hminus
      _ = ENNReal.ofReal (4*q^m) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hs : (Real.sqrt q)^m * (Real.sqrt q)^m = q^m := by
    rw [← mul_pow, Real.mul_self_sqrt hq.le]
  have hnon : 0 ≤ (Real.sqrt q)^m := by positivity
  by_cases hlarge : 1 ≤ 2*(Real.sqrt q)^m
  · calc
      μ A ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal (2*(Real.sqrt q)^m) := by
        simpa using ENNReal.ofReal_le_ofReal hlarge
  · apply hu.trans
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg hnon (show 0 ≤ 1-2*(Real.sqrt q)^m by linarith)]

end
end SquareIce.OrderedRectangleCrossings
