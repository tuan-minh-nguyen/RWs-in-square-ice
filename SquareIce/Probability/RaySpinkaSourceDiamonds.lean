import SquareIce.Probability.RaySpinkaActualFiniteHistoryLaw
import SquareIce.Probability.RaySpinkaLatticeDiamonds
import SquareIce.Probability.RaySpinkaSourceScaleChoice

/-! The two finite domains used to apply the Ray–Spinka exploration in
Proposition 3.12. -/

set_option autoImplicit false
set_option warningAsError true

open Filter

namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open SquareIce InfiniteVolume

noncomputable def smallSourceDomain (t : ℕ) : Finset Lattice := diamond (2 * (t / 8))

noncomputable def largeSourceDomain (t n : ℕ) : Finset Lattice := diamond (2 * (t + n + 2))

theorem smallSourceDomain_subset_box (t : ℕ) : smallSourceDomain t ⊆ vertexBox 0 t := by
  intro z hz
  have hrad := mem_diamond_iff_latticeRadius.mp hz
  simp only [latticeRadius] at hrad
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero, Prod.snd_zero,
    zero_sub, zero_add]
  have ht : 2 * (t / 8) ≤ t := by omega
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem smallSourceDomain_strictly_inside (t n : ℕ) :
    StrictColoringDomainInclusion (smallSourceDomain t) (largeSourceDomain t n) := by
  constructor
  · intro z hz
    exact mem_diamond_iff_latticeRadius.mpr ((mem_diamond_iff_latticeRadius.mp hz).trans (by omega))
  · intro z hz w hzw
    have h := mem_diamond_iff_latticeRadius.mp hz
    apply mem_diamond_iff_latticeRadius.mpr
    rcases latticeRadius_adjacent hzw with h' | h' <;> omega

theorem largeSourceDomain_exhausts (t : ℕ) (z : Lattice) :
    ∀ᶠ n in atTop, z ∈ largeSourceDomain t n := by
  apply eventually_atTop.mpr
  refine ⟨latticeRadius z, fun n hn => ?_⟩
  rw [largeSourceDomain, mem_diamond_iff_latticeRadius]
  omega

theorem exists_smallSourceDomain_initial_scale (C₀ r t : ℕ)
    (hC₀ : 1 ≤ C₀) (hr : 1 ≤ r) (ht : 128 * (C₀ * r) ≤ t) :
    ∃ k L : ℕ, C₀ * (r + 1) ≤ 2 ^ k ∧
      vertexBox 0 (2 ^ (k + L)) ⊆ smallSourceDomain t ∧
      t ≤ 128 * (C₀ * r) * 2 ^ L := by
  obtain ⟨k, L, hk, hbox, htL⟩ := exists_sourceScaleParameters C₀ r t hC₀ hr ht
  exact ⟨k, L, hk, (vertexBox_subset_diamond_iff _ _).mpr (by omega), htL⟩

end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
