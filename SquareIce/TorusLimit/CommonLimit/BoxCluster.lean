import SquareIce.TorusLimit.CommonLimit.BoxCover

/-!
# Fixed-box entropy of weak clusters

The only probabilistic inputs are convergence to the cluster and the actual
finite local-fibre/count lower bound.  Euclidean division and the checked
box-cover inequality identify its fixed-box entropy density.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaFiniteRectangles

noncomputable section

/-- Logarithmic form of the local-fibre/chain-rule lower estimate. -/
lemma log_count_sub_two_mul_le_probabilityEntropy_boxLaw_of_mass_le
    (μ : ProbabilityMeasure ProperColoring) (n : ℕ) {Z : ℝ} (hZ : 0 < Z)
    (hmass : ∀ c : BoxColoring n, measureMass (boxLaw μ n) c ≤
      (2 : ℝ) ^ (2 * (n + 1)) / Z) :
    Real.log Z - 2 * (n + 1) * Real.log 2 ≤ probabilityEntropy (boxLaw μ n) := by
  have h := neg_log_le_probabilityEntropy_of_le (boxLaw μ n) hmass
  have h2 : (2 : ℝ) ^ (2 * (n + 1)) ≠ 0 := by positivity
  have hlog : -Real.log ((2 : ℝ) ^ (2 * (n + 1)) / Z) =
      Real.log Z - 2 * (n + 1) * Real.log 2 := by
    rw [Real.log_div h2 hZ.ne', Real.log_pow]
    push_cast
    ring
  rwa [hlog] at h

/-- The shifted native law inherits native stationarity from the native arrow
law, so the box-cover estimate applies without any new stationary measure. -/
theorem probabilityEntropy_shiftedColoringLaw_le_grid_add_two_mul
    (π : ProbabilityMeasure Environment) (m n q r : ℕ)
    (hqr : q * (m + 1) + r = n + 1) (hr : r < m + 1)
    (hstat : ∀ z : Lattice, MeasurePreserving (translate z)
      (π : Measure Environment) (π : Measure Environment)) :
    probabilityEntropy (boxLaw (shiftedColoringLaw π) n) ≤
      (q ^ 2 : ℕ) * probabilityEntropy (boxLaw (shiftedColoringLaw π) m) +
        2 * ((m + 1) * (n + 1) : ℕ) * Real.log 3 := by
  exact probabilityEntropy_boxLaw_le_grid_add_two_mul m n q r hqr hr
    (fun z => measurePreserving_nativeColorTranslate_shiftedColoringLaw π z (hstat z))

/-- Normalized Euclidean-division grid coefficients converge to the reciprocal
of the squared grid side. -/
lemma tendsto_grid_ratio_sq {m : ℕ} {n q r : ℕ → ℕ}
    (hn : Tendsto n atTop atTop)
    (hqr : ∀ k, q k * (m + 1) + r k = n k + 1)
    (hr : ∀ k, r k < m + 1) :
    Tendsto (fun k => ((q k : ℝ) / ((n k + 1 : ℕ) : ℝ)) ^ 2) atTop
      (𝓝 ((1 / ((m + 1 : ℕ) : ℝ)) ^ 2)) := by
  let N : ℕ → ℝ := fun k => ((n k + 1 : ℕ) : ℝ)
  have hnreal : Tendsto (fun k => ((n k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hNtop : Tendsto N atTop atTop := by
    have h := Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) hnreal
    simpa only [N, Nat.cast_add, Nat.cast_one] using h
  have hratio : Tendsto (fun k => (r k : ℝ) / N k) atTop (𝓝 0) := by
    exact squeeze_zero (g := fun k => ((m + 1 : ℕ) : ℝ) / N k)
      (fun k => by positivity)
      (fun k => div_le_div_of_nonneg_right (by exact_mod_cast (hr k).le)
        (by positivity))
      (hNtop.const_div_atTop (((m + 1 : ℕ) : ℝ)))
  have hqeq (k : ℕ) : (q k : ℝ) / N k =
      (1 - (r k : ℝ) / N k) / ((m + 1 : ℕ) : ℝ) := by
    have hN : N k ≠ 0 := by dsimp [N]; positivity
    have hs : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have heq := congrArg (fun x : ℕ => (x : ℝ)) (hqr k)
    push_cast at heq
    dsimp only [N] at hN ⊢
    push_cast at hN hs ⊢
    field_simp [hN, hs]
    nlinarith
  have hq : Tendsto (fun k => (q k : ℝ) / N k) atTop
      (𝓝 (1 / ((m + 1 : ℕ) : ℝ))) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := (hone.sub hratio).div_const (((m + 1 : ℕ) : ℝ))
    have h' : Tendsto (fun k => (1 - (r k : ℝ) / N k) / ((m + 1 : ℕ) : ℝ)) atTop
        (𝓝 (1 / ((m + 1 : ℕ) : ℝ))) := by simpa using h
    exact h'.congr' (Filter.Eventually.of_forall fun k => (hqeq k).symm)
  exact hq.pow 2

/-- Analytical comparison used for every weak cluster of the three sequences.
`L` is the actual normalized lower count (after the local-fibre correction),
and `H` is the small-box entropy at each finite stage. -/
theorem entropyTop_le_limit_of_euclidean_comparison
    {m : ℕ} {n q r : ℕ → ℕ} {L H : ℕ → ℝ} {htop Hlim : ℝ}
    (hn : Tendsto n atTop atTop)
    (hqr : ∀ k, q k * (m + 1) + r k = n k + 1)
    (hr : ∀ k, r k < m + 1)
    (hcomp : ∀ k, L k ≤ (q k : ℝ) ^ 2 * H k +
      2 * ((m + 1 : ℕ) : ℝ) * ((n k + 1 : ℕ) : ℝ) * Real.log 3)
    (hLlim : Tendsto (fun k => L k / (((n k + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 htop))
    (hHlim : Tendsto H atTop (𝓝 Hlim)) :
    htop ≤ Hlim / (((m + 1 : ℕ) : ℝ)) ^ 2 := by
  let N : ℕ → ℝ := fun k => ((n k + 1 : ℕ) : ℝ)
  have hnreal : Tendsto (fun k => ((n k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hNtop : Tendsto N atTop atTop := by
    have h := Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) hnreal
    simpa only [N, Nat.cast_add, Nat.cast_one] using h
  have hq := tendsto_grid_ratio_sq hn hqr hr
  have hgrid : Tendsto (fun k => (q k : ℝ) ^ 2 / (N k) ^ 2 * H k) atTop
      (𝓝 (((1 / ((m + 1 : ℕ) : ℝ)) ^ 2) * Hlim)) := by
    have hq' : Tendsto (fun k => (q k : ℝ) ^ 2 / (N k) ^ 2) atTop
        (𝓝 ((1 / ((m + 1 : ℕ) : ℝ)) ^ 2)) := by
      simpa only [div_pow] using hq
    exact hq'.mul hHlim
  have herr : Tendsto (fun k =>
      2 * ((m + 1 : ℕ) : ℝ) * N k * Real.log 3 / (N k) ^ 2) atTop (𝓝 0) := by
    have h := hNtop.const_div_atTop
      (2 * ((m + 1 : ℕ) : ℝ) * Real.log 3)
    apply h.congr'
    filter_upwards [] with k
    have hN : N k ≠ 0 := by dsimp [N]; positivity
    field_simp [hN]
  have hg : Tendsto (fun k =>
      (q k : ℝ) ^ 2 / (N k) ^ 2 * H k +
        2 * ((m + 1 : ℕ) : ℝ) * N k * Real.log 3 / (N k) ^ 2) atTop
      (𝓝 (((1 / ((m + 1 : ℕ) : ℝ)) ^ 2) * Hlim)) := by
    simpa using hgrid.add herr
  have hle (k : ℕ) : L k / (N k) ^ 2 ≤
      (q k : ℝ) ^ 2 / (N k) ^ 2 * H k +
        2 * ((m + 1 : ℕ) : ℝ) * N k * Real.log 3 / (N k) ^ 2 := by
    have hp : 0 < (N k) ^ 2 := by dsimp [N]; positivity
    calc
      L k / (N k) ^ 2 ≤
          ((q k : ℝ) ^ 2 * H k +
            2 * ((m + 1 : ℕ) : ℝ) * N k * Real.log 3) / (N k) ^ 2 :=
        (div_le_div_iff_of_pos_right hp).mpr (hcomp k)
      _ = (q k : ℝ) ^ 2 / (N k) ^ 2 * H k +
          2 * ((m + 1 : ℕ) : ℝ) * N k * Real.log 3 / (N k) ^ 2 := by ring
  have hres := le_of_tendsto_of_tendsto hLlim hg (Filter.Eventually.of_forall hle)
  calc
    htop ≤ ((1 / ((m + 1 : ℕ) : ℝ)) ^ 2) * Hlim := hres
    _ = Hlim / (((m + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [div_pow, one_pow]
      ring

/-- Every weak cluster satisfying the actual finite count lower bounds has the
required fixed-box entropy density.  No cluster uniqueness or preassigned
law is assumed. -/
theorem entropyTop_le_probabilityEntropy_boxLaw_div_of_cluster
    {m : ℕ} {ν : ℕ → ProbabilityMeasure ProperColoring}
    (νlim : ProbabilityMeasure ProperColoring) {n q r : ℕ → ℕ}
    {L : ℕ → ℝ} {htop : ℝ}
    (hn : Tendsto n atTop atTop)
    (hqr : ∀ k, q k * (m + 1) + r k = n k + 1)
    (hr : ∀ k, r k < m + 1)
    (hstat : ∀ k z, MeasurePreserving (nativeColorTranslate z)
      (ν k : Measure ProperColoring) (ν k : Measure ProperColoring))
    (hlim : Tendsto ν atTop (𝓝 νlim))
    (hL : ∀ k, L k ≤ probabilityEntropy (boxLaw (ν k) (n k)))
    (hLlim : Tendsto (fun k => L k / (((n k + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 htop)) :
    htop ≤ probabilityEntropy (boxLaw νlim m) / (((m + 1 : ℕ) : ℝ)) ^ 2 := by
  have hHlim := tendsto_probabilityEntropy_boxLaw hlim m
  apply entropyTop_le_limit_of_euclidean_comparison hn hqr hr
    (L := L) (H := fun k => probabilityEntropy (boxLaw (ν k) m))
    (htop := htop) (Hlim := probabilityEntropy (boxLaw νlim m))
  · intro k
    have hupper := probabilityEntropy_boxLaw_le_grid_add_two_mul (μ := ν k) m
      (n k) (q k) (r k) (hqr k) (hr k) (hstat k)
    push_cast at hupper ⊢
    simpa only [mul_assoc] using (hL k).trans hupper
  · exact hLlim
  · exact hHlim

end
end SquareIce.TorusLimit.M7
