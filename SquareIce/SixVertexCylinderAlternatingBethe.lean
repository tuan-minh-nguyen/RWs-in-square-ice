import SquareIce.SixVertexCylinderClusterSeparation
import SquareIce.SixVertexCylinderBetheFreeEnergy

set_option autoImplicit false
set_option warningAsError true

/-!
# Alternating crossings from the square-ice free energy

Using the fixed-root two-level estimate and the alternating-crossing count,
we obtain a positive lower bound for the actual balanced cylinder probability
with prescribed bottom starts. This is the square-ice estimate of
Duminil-Copin, Karrila, Manolescu and Oulamara, DOI 10.4171/JEMS/1436,
Proposition 4.1, in a form with an explicit finite-width error. Using
the proved cluster exploration and the component factorization, we
transfer the same lower bound to the product of the high-crossing
probabilities after the exploration.
-/

open Real Filter
open SquareIce.SixVertexBethe
open scoped Topology Classical

namespace SquareIce.Environment.Torus.SixVertexRowTrace
open CylinderHalfEdge
noncomputable section

/-- For fixed width and level spacing, some prescribed alternating family
has the two-level exponential rate as the cylinder height tends to infinity. -/
theorem eventually_cylinder_alternating_bethe_lower {N K r : ℕ}
    (hwidth : 4 ∣ N + 1) (hK : 2 ≤ K) (hKeven : Even K)
    (hLwidth : 2 * ((r + 1) * K) ≤ N + 1) {ε : ℝ} (hε : 0 < ε) :
    let L := (r + 1) * K
    ∀ᶠ m : ℕ in atTop, ∃ S : Fin (2 * (r + 1)) → Fin (N + 1),
      Real.exp (-(iceBetheQuadraticConstant * ((L : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ 2 +
        2 * iceBetheLogIntegralError (N + 1) + 2 * Real.log 2 / (L : ℝ) + ε) *
        ((N + 1 : ℕ) : ℝ) * ((m : ℝ) + 2)) ≤
      (Nat.card {ω : CylinderSectorConfig (N + 1) (m + 1) ((N + 1) / 2) //
        ω.IceRule ∧ HasCylinderAlternatingCrossingsAt ω.heightFunction (K : ℤ) (r + 1) S} : ℝ) /
        cylinderSectorPartition 1 (N + 1) (m + 1) ((N + 1) / 2) := by
  let W := ((N + 1 : ℕ) : ℝ)
  let L := (r + 1) * K
  let D := (2 ^ (N + 1)) ^ r * (N + 1) ^ (2 * (r + 1))
  let a := iceBetheQuadraticConstant * ((L : ℝ) / W) ^ 2 +
    2 * iceBetheLogIntegralError (N + 1) + 2 * Real.log 2 / (L : ℝ)
  have hhalf : 2 * ((N + 1) / 2) = N + 1 := by obtain ⟨j, hj⟩ := hwidth; omega
  have hL : 0 < L := Nat.mul_pos (by omega) (by omega)
  have hLeven : Even L := hKeven.mul_left _
  have hW : 0 < W := by dsimp [W]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < W * (D : ℝ) := mul_pos hW (by exact_mod_cast hD)
  have hscale : 0 < (ε / 2) * W := mul_pos (by positivity) hW
  obtain ⟨M, hM⟩ := exists_nat_ge (Real.log (W * (D : ℝ)) / ((ε / 2) * W))
  have hlog : ∀ᶠ m : ℕ in atTop, Real.log (W * (D : ℝ)) ≤ (ε / 2) * W * ((m : ℝ) + 2) := by
    refine eventually_atTop.mpr ⟨M, fun m hm => ?_⟩
    have hcast : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    calc
      _ ≤ (M : ℝ) * ((ε / 2) * W) := (div_le_iff₀ hscale).mp hM
      _ ≤ ((m : ℝ) + 2) * ((ε / 2) * W) :=
        mul_le_mul_of_nonneg_right (by linarith only [hcast]) hscale.le
      _ = (ε / 2) * W * ((m : ℝ) + 2) := mul_comm _ _
  filter_upwards [eventually_rooted_cylinder_level_bethe_lower hwidth hL hLeven hLwidth
    (show 0 < ε / 2 by positivity), hlog] with m hm hlogm
  obtain ⟨S, hS⟩ := exists_card_cylinderAlternatingCrossingsAt_lower_config (m := m) hhalf K r hK
  refine ⟨S, ?_⟩
  let X := Nat.card {ω : CylinderSectorConfig (N + 1) (m + 1) ((N + 1) / 2) //
    ω.IceRule ∧ HasRootedSeparatedVerticalLevels ω.heightFunction L}
  let Y := Nat.card {ω : CylinderSectorConfig (N + 1) (m + 1) ((N + 1) / 2) //
    ω.IceRule ∧ HasCylinderAlternatingCrossingsAt ω.heightFunction (K : ℤ) (r + 1) S}
  let Z := cylinderSectorPartition 1 (N + 1) (m + 1) ((N + 1) / 2)
  have hZ : 0 ≤ Z := by dsimp [Z]; rw [cylinderSectorPartition_one]; positivity
  change Real.exp (-(a + ε / 2) * W * ((m : ℝ) + 2)) / W ≤ (X : ℝ) / Z at hm
  have hS' : (X : ℝ) ≤ (D : ℝ) * (Y : ℝ) := by exact_mod_cast hS
  have hcount := hm.trans (div_le_div_of_nonneg_right hS' hZ)
  have hlarge := (div_le_iff₀ hW).mp hcount
  have hlarge' : Real.exp (-(a + ε / 2) * W * ((m : ℝ) + 2)) / (W * (D : ℝ)) ≤
      (Y : ℝ) / Z := by
    apply (div_le_iff₀ hC).mpr
    convert hlarge using 1
    ring
  have hfactor : W * (D : ℝ) ≤ Real.exp ((ε / 2) * W * ((m : ℝ) + 2)) :=
    (Real.exp_log hC).symm.le.trans (Real.exp_le_exp.mpr hlogm)
  change Real.exp (-(a + ε) * W * ((m : ℝ) + 2)) ≤ (Y : ℝ) / Z
  apply le_trans _ hlarge'
  apply (le_div_iff₀ hC).mpr
  calc
    _ ≤ Real.exp (-(a + ε) * W * ((m : ℝ) + 2)) *
        Real.exp ((ε / 2) * W * ((m : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left hfactor (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The exponential lower bound after revealing the zero-crossing clusters,
with the high crossings in distinct unrevealed components. -/
theorem eventually_cylinder_alternating_exploration_bethe_lower {N K r : ℕ}
    (hwidth : 4 ∣ N + 1) (hK : 4 ≤ K) (hKeven : Even K)
    (hLwidth : 2 * ((r + 1) * K) ≤ N + 1) {ε : ℝ} (hε : 0 < ε) :
    let L := (r + 1) * K
    ∀ᶠ m : ℕ in atTop, ∃ (S : Fin (2 * (r + 1)) → Fin (N + 1))
        (f : Fin (N + 1) → Fin (m + 2) → ℤ)
        (hf : f ∈ cylinderHeightFinset N (m + 1) ((N + 1) / 2) 0)
        (hA : HasCylinderAlternatingCrossingsAt f (K : ℤ) (r + 1) S),
      let hhalf : 2 * ((N + 1) / 2) = N + 1 := by obtain ⟨j, hj⟩ := hwidth; omega
      let hK' : 2 < (K : ℤ) := by omega
      let R := cylinderAlternatingZeroStarts (m := m) S
      let D := (cylinderClosedLowerCluster f 1 R)ᶜ
      Real.exp (-(iceBetheQuadraticConstant * ((L : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ 2 +
        2 * iceBetheLogIntegralError (N + 1) + 2 * Real.log 2 / (L : ℝ) + ε) *
        ((N + 1 : ℕ) : ℝ) * ((m : ℝ) + 2)) ≤
        ∏ i : {i : Fin (2 * (r + 1)) // i.val % 2 ≠ 0},
          let c := cylinderAlternatingHighComponent hhalf hK' hf hA i
          let A := cylinderComponentHeights N (m + 1) ((N + 1) / 2) 0 D f c
          ((A.filter (fun g => HasComponentVerticalLevelCrossing c g (S i.1) (K : ℤ))).card : ℝ) / A.card := by
  have hhalf : 2 * ((N + 1) / 2) = N + 1 := by obtain ⟨j, hj⟩ := hwidth; omega
  have hK' : 3 < (K : ℤ) := by omega
  filter_upwards [eventually_cylinder_alternating_bethe_lower hwidth (by omega : 2 ≤ K)
    hKeven hLwidth hε] with m hm
  obtain ⟨S, hS⟩ := hm
  obtain ⟨ξ, hξ, hA, hprod⟩ := exists_alternatingComponentProduct_of_config_probability_lower
    hhalf S hK' (Real.exp_pos _) hS
  have hOld := alternatingClusterRevelation_probability_eq_prod hhalf hK' hξ hA
  have hNew := alternatingClusterRevelation_probability_eq_prod_highCrossings hhalf hK' hξ hA
  refine ⟨S, ξ, hξ, hA, ?_⟩
  exact hprod.trans (hOld.symm.trans hNew).le


end
end SquareIce.Environment.Torus.SixVertexRowTrace
