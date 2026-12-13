import SquareIce.Analysis.InvariancePrinciple.InfinitePath
import SquareIce.Analysis.InvariancePrinciple.TimeChange

/-! # The Skorokhod topology on the half-line

We take the sequential definition of the $J_1$ topology with increasing
homeomorphisms of the half-line. See Billingsley, *Convergence of Probability
Measures*, second edition, Section 16, and the formulation for metric spaces
in Devroye, Holmgren and Sulzbach, Electron. J. Probab. 24 (2019), no. 2,
doi:10.1214/19-EJP263.

For a closed set of paths and a path outside it, we prove separation by
the restrictions to all sufficiently large integer horizons. The restriction
map can be discontinuous at paths with a jump at the right endpoint.
-/

set_option autoImplicit false

open Filter Set
open scoped NNReal ENNReal Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

/-- The changes of time converge uniformly to the identity. After the
changes of time we require uniform convergence of paths on each compact interval. -/
def InfinitePath.IsJ1Limit (x : InfinitePath) (y : ℕ → InfinitePath) : Prop :=
  ∃ e : ℕ → (ℝ≥0 ≃o ℝ≥0), ∀ H : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε →
    ∀ᶠ n in atTop, (∀ t, edist (e n t) t < ε) ∧
      ∀ t ≤ H, edist (x.val t) ((y n).val (e n t)) < ε

instance : TopologicalSpace InfinitePath where
  IsOpen U := ∀ x ∈ U, ∀ y, x.IsJ1Limit y → ∀ᶠ n in atTop, y n ∈ U
  isOpen_univ := fun _ _ _ _ => Eventually.of_forall fun _ => mem_univ _
  isOpen_inter := by
    intro A B ha hb x hx y h
    exact (ha x hx.1 y h).and (hb x hx.2 y h)
  isOpen_sUnion := by
    intro S h x hx y hy
    obtain ⟨A, ha, hx⟩ := mem_sUnion.mp hx
    exact (h A ha x hx y hy).mono fun _ hn => mem_sUnion.mpr ⟨A, ha, hn⟩

instance : MeasurableSpace InfinitePath := borel _
instance : BorelSpace InfinitePath := ⟨rfl⟩

private theorem distortion_bounds {U : ℝ≥0} (x y : InfinitePath)
    (e : TimeChange U) {ε : ℝ≥0∞}
    (h : distortion (InfinitePath.restrict U x) (InfinitePath.restrict U y) e < min 1 ε) :
    (∀ t, edist (extendTimeChange e t) t < ε) ∧
      ∀ t ≤ U, edist (x.val t) (y.val (extendTimeChange e t)) < ε := by
  have hε : 0 < ε := lt_of_le_of_lt bot_le (lt_min_iff.mp h).2
  have he (t : Horizon U) : edist (e t) t < ε ∧
      edist (x.val (Real.toNNReal t.1)) (y.val (Real.toNNReal (e t).1)) < ε := by
    have small {a : ℝ≥0∞} (ha : min 1 a < min 1 ε) : a < ε := by
      by_contra! he
      exact ha.not_ge (min_le_min le_rfl he)
    constructor
    · apply small
      exact lt_of_le_of_lt (le_iSup (fun s => boundedEDist (e s) s) t) (max_lt_iff.mp h).1
    · apply small
      exact lt_of_le_of_lt (le_iSup (fun s =>
        boundedEDist (InfinitePath.restrict U x s) (InfinitePath.restrict U y (e s))) t)
        (max_lt_iff.mp h).2
  constructor
  · intro t
    rcases le_or_gt t U with ht | ht
    · let s : Horizon U := ⟨t, t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
      have hs : Real.toNNReal s.1 = t := Real.toNNReal_coe
      rw [← hs, extendTimeChange_apply, edist_toNNReal_horizon]
      exact (he s).1
    · rw [extendTimeChange_of_lt e ht, edist_self]
      exact hε
  · intro t ht
    let s : Horizon U := ⟨t, t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    have hs : Real.toNNReal s.1 = t := Real.toNNReal_coe
    rw [← hs, extendTimeChange_apply]
    exact (he s).2

/-- We extend each change of time by the identity beyond the endpoint.
If separation fails at arbitrarily large endpoints, we can approximate
the given path by a sequence of paths in the closed set. -/
theorem InfinitePath.eventually_notMem_closure_restrict (A : Set InfinitePath)
    (hA : IsClosed A) (x : InfinitePath) (hx : x ∉ A) :
    ∀ᶠ n : ℕ in atTop, InfinitePath.restrict n x ∉ closure (InfinitePath.restrict n '' A) := by
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  let δ (m : ℕ) := ENNReal.ofReal (1/((m:ℝ)+1))
  have hs (m : ℕ) : ∃ n : ℕ, m ≤ n ∧ ∃ y ∈ A, ∃ e : TimeChange n,
      distortion (InfinitePath.restrict n x) (InfinitePath.restrict n y) e < min 1 (δ m) := by
    obtain ⟨n, hn, hc⟩ := h m
    obtain ⟨_, ⟨y, hy, rfl⟩, hd⟩ := EMetric.mem_closure_iff.mp hc
      (min 1 (δ m)) (by unfold δ; positivity)
    change j1EDist (InfinitePath.restrict n x) (InfinitePath.restrict n y) < _ at hd
    unfold j1EDist at hd
    exact ⟨n, hn, y, hy, iInf_lt_iff.mp hd⟩
  choose k hk y hy e he using hs
  have hlim : x.IsJ1Limit y := by
    refine ⟨fun n => extendTimeChange (e n), ?_⟩
    intro H ε hε
    have h₀ := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at h₀
    obtain ⟨N, hN⟩ := exists_nat_gt H
    filter_upwards [eventually_ge_atTop N, h₀.eventually (gt_mem_nhds hε)] with n hn hd
    have hH : H ≤ k n := hN.le.trans (Nat.cast_le.mpr (hn.trans (hk n)))
    obtain ⟨ht, hp⟩ := distortion_bounds x (y n) (e n) (he n)
    exact ⟨fun t => (ht t).trans hd, fun t h => (hp t (h.trans hH)).trans hd⟩
  have ho : ∀ z ∈ Aᶜ, ∀ w, z.IsJ1Limit w → ∀ᶠ n in atTop, w n ∈ Aᶜ := hA.isOpen_compl
  have ha : ∀ᶠ n in atTop, y n ∈ Aᶜ := ho x hx y hlim
  obtain ⟨n,hn⟩ := ha.exists
  exact hn (hy n)

end
end SquareIce.FullPlaneWalk.QuenchedJ1
