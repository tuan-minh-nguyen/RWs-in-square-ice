import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic.Tauto

set_option warningAsError true
set_option autoImplicit false

/-!
# Order-three symmetries of events invariant under an index-two subgroup

For a measurable event invariant under the subgroup, adjoining its translate
by the other coset gives a fully invariant event. Thus each nontrivial subgroup
event is exchanged with its complement by the other coset, modulo null sets.
A commuting measure-preserving map of order three fixes every such event
modulo null sets.
-/

open MeasureTheory Set

namespace SquareIce

/-- Every subgroup-invariant event is fixed almost surely by a commuting
order-three symmetry of an ergodic action. We specify a representative of
the other coset and use the zero-one law for exactly invariant sets. -/
theorem ae_mem_iff_of_indexTwo_invariant
    {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (f : G → X → X) (hadd : ∀ g h x, f (g + h) x = f g (f h x))
    (H : AddSubgroup G) (t : G) (ht : t + t ∈ H)
    (hcoset : ∀ g : G, g ∈ H ∨ ∃ h ∈ H, g = t + h)
    (hmt : Measurable (f t))
    (herg : ∀ B : Set X, MeasurableSet B →
      (∀ g : G, f g ⁻¹' B = B) → μ B = 0 ∨ μ B = 1)
    {r : X → X} (hr : MeasurePreserving r μ μ)
    (hcomm : ∀ g x, f g (r x) = r (f g x))
    (hr3 : ∀ x, r (r (r x)) = x)
    {A : Set X} (hA : MeasurableSet A)
    (hinv : ∀ g ∈ H, f g ⁻¹' A = A) :
    ∀ᵐ x ∂μ, x ∈ A ↔ r x ∈ A := by
  have hpre (g h : G) (B : Set X) : f (g + h) ⁻¹' B = f h ⁻¹' (f g ⁻¹' B) := by
    ext x
    simp only [mem_preimage, hadd]
  have hsat (B : Set X) (hB : ∀ g ∈ H, f g ⁻¹' B = B) (g : G) :
      f g ⁻¹' (B ∪ f t ⁻¹' B) = B ∪ f t ⁻¹' B := by
    have hH (s : G) (hs : s ∈ H) :
        f s ⁻¹' (B ∪ f t ⁻¹' B) = B ∪ f t ⁻¹' B := by
      rw [preimage_union, ← hpre, add_comm t s, hpre, hB s hs]
    have ht' : f t ⁻¹' (B ∪ f t ⁻¹' B) = B ∪ f t ⁻¹' B := by
      rw [preimage_union, ← hpre, hB (t + t) ht, union_comm]
    rcases hcoset g with hg | ⟨s, hs, rfl⟩
    · exact hH g hg
    · rw [hpre, ht', hH s hs]
  by_cases hzero : μ A = 0
  · have hz : ∀ᵐ x ∂μ, x ∉ A := compl_mem_ae_iff.mpr hzero
    filter_upwards [hz, hr.quasiMeasurePreserving.ae hz] with x hx hrx
    exact iff_of_false hx hrx
  by_cases hone : μ A = 1
  · have h1 : ∀ᵐ x ∂μ, x ∈ A := (mem_ae_iff_prob_eq_one hA).mpr hone
    filter_upwards [h1, hr.quasiMeasurePreserving.ae h1] with x hx hrx
    exact iff_of_true hx hrx
  have hsat_ae (B : Set X) (hB : MeasurableSet B)
      (hBpos : μ B ≠ 0) (hBinv : ∀ g ∈ H, f g ⁻¹' B = B) :
      ∀ᵐ x ∂μ, x ∈ B ∪ f t ⁻¹' B := by
    have hm := hB.union (hmt hB)
    refine (mem_ae_iff_prob_eq_one hm).mpr ((herg _ hm (hsat B hBinv)).resolve_left ?_)
    exact fun hz => hBpos (measure_mono_null subset_union_left hz)
  have hAcinv (g : G) (hg : g ∈ H) : f g ⁻¹' Aᶜ = Aᶜ := by
    rw [preimage_compl, hinv g hg]
  have hflip : ∀ᵐ x ∂μ, x ∈ A ↔ f t x ∉ A := by
    filter_upwards [hsat_ae A hA hzero hinv,
      hsat_ae Aᶜ hA.compl (mt (prob_compl_eq_zero_iff hA).mp hone) hAcinv] with x hx hy
    simp only [mem_union, mem_preimage, mem_compl_iff] at hx hy
    tauto
  let B := A ∩ r ⁻¹' A
  have hBinv (g : G) (hg : g ∈ H) : f g ⁻¹' B = B := by
    have hcommpre : f g ⁻¹' (r ⁻¹' A) = r ⁻¹' (f g ⁻¹' A) := by
      ext x
      simp only [mem_preimage, hcomm]
    change f g ⁻¹' (A ∩ r ⁻¹' A) = A ∩ r ⁻¹' A
    rw [preimage_inter, hcommpre, hinv g hg]
  have hBm : MeasurableSet B := hA.inter (hr.measurable hA)
  rcases herg (B ∪ f t ⁻¹' B) (hBm.union (hmt hBm)) (hsat B hBinv) with h0 | h1
  · have hneq : ∀ᵐ x ∂μ, x ∈ A ↔ r x ∉ A := by
      filter_upwards [compl_mem_ae_iff.mpr h0, hflip, hr.quasiMeasurePreserving.ae hflip]
        with x hx hxt hrxt
      simp only [B, mem_compl_iff, mem_union, mem_inter_iff, mem_preimage] at hx
      simp only [hcomm] at hrxt
      tauto
    have hneqR := hr.quasiMeasurePreserving.ae hneq
    have hfalse : ∀ᵐ x ∂μ, False := by
      filter_upwards [hneq, hneqR, hr.quasiMeasurePreserving.ae hneqR] with x ha hb hc
      change r (r x) ∈ A ↔ r (r (r x)) ∉ A at hc
      rw [hr3] at hc
      tauto
    exfalso
    have hμ : μ = 0 := by simpa using hfalse
    apply hzero
    simp only [hμ, Measure.coe_zero, Pi.zero_apply]
  · filter_upwards [(mem_ae_iff_prob_eq_one (hBm.union (hmt hBm))).mpr h1,
      hflip, hr.quasiMeasurePreserving.ae hflip] with x hx hxt hrxt
    simp only [B, mem_union, mem_inter_iff, mem_preimage] at hx
    simp only [hcomm] at hrxt
    tauto

end SquareIce
