import SquareIce.SixVertex.Cylinder.ClusterSeparation
import SquareIce.SixVertex.Cylinder.BetheFreeEnergy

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

/-- A realized exploration whose alternating-crossing probability
raised to the given power is at least the specified lower bound. -/
def HasCylinderAlternatingExplorationPowerLower (N m n K : ℕ) (lower exponent : ℝ) : Prop :=
  ∃ (S : Fin (2 * n) → Fin (N + 1)) (f : Fin (N + 1) → Fin (m + 2) → ℤ),
    f ∈ cylinderHeightFinset N (m + 1) ((N + 1) / 2) 0 ∧
    HasCylinderAlternatingCrossingsAt f (K : ℤ) n S ∧
    let C := cylinderClusterRevelation N (m + 1) ((N + 1) / 2) f 1
      (cylinderAlternatingZeroStarts (m := m) S)
    lower ≤ (((C.filter (fun g => HasCylinderAlternatingCrossingsAt g (K : ℤ) n S)).card : ℝ) /
      C.card) ^ exponent

/-- At the width and height ratios used for triples of slices, the
conditional alternating-crossing probability has a positive lower bound
after raising it to the power in DCKMO (4.8). The bound depends only on
the level spacing. The width per high crossing also leaves room for
an even translation into the bottom interval of the middle strip. -/
theorem eventually_cylinder_alternating_exploration_power_lower {R K : ℕ}
    (hK : 4 ≤ K) (hKeven : Even K) (hR : 39168 * K ≤ R) :
    let B := 4 * (R / 39168)
    12 * B + 1 ≤ 2 * (R / 408) ∧
      ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℕ in atTop,
        HasCylinderAlternatingExplorationPowerLower ((n + 1) * B - 1) (3 * R * t - 1) (n + 1) K
          (Real.exp (-(156672 : ℝ) * (iceBetheQuadraticConstant * (K : ℝ) ^ 2 + 1)))
          ((2 : ℝ) / ((n + 1 : ℕ) * t : ℕ)) := by
  let B := 4 * (R / 39168)
  have hq : K ≤ R / 39168 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hB : 0 < B := by dsimp only [B]; omega
  have hRB : R ≤ 19584 * B := by dsimp only [B]; omega
  have hRpos : 0 < R := by omega
  have hKB : 2 * K ≤ B := by dsimp only [B]; omega
  refine ⟨by omega, ?_⟩
  let ε : ℝ := 1 / (3 * (B : ℝ) ^ 2)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have herror : ∀ᶠ W : ℕ in atTop, iceBetheLogIntegralError W < ε / 2 :=
    (tendsto_order.mp tendsto_iceBetheLogIntegralError).2 _ (by positivity)
  obtain ⟨W₀, hW₀⟩ := eventually_atTop.mp herror
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (2 * Real.log 2 / ε)
  filter_upwards [eventually_ge_atTop (max W₀ L₀)] with n hn
  let W := (n + 1) * B
  let L := (n + 1) * K
  let N := W - 1
  have hW : 0 < W := Nat.mul_pos (by omega) hB
  have hL : 0 < L := Nat.mul_pos (by omega) (by omega)
  have hNW : N + 1 = W := by dsimp only [N]; omega
  have hnW : n ≤ W := by
    calc
      n ≤ (n + 1) * 1 := by simp
      _ ≤ W := Nat.mul_le_mul_left _ hB
  have hnL : n ≤ L := by
    calc
      n ≤ (n + 1) * 1 := by simp
      _ ≤ L := Nat.mul_le_mul_left _ (by omega)
  have hwidth : 4 ∣ N + 1 := by
    refine ⟨(n + 1) * (R / 39168), ?_⟩
    rw [hNW]
    dsimp only [W, B]
    ring
  have hhalf : 2 * ((N + 1) / 2) = N + 1 := by obtain ⟨j, hj⟩ := hwidth; omega
  have hLwidth : 2 * L ≤ N + 1 := by
    rw [hNW]
    simpa only [L, W, Nat.mul_left_comm] using Nat.mul_le_mul_left (n + 1) hKB
  have hlog : 2 * Real.log 2 / (L : ℝ) ≤ ε := by
    have hl : (L₀ : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (le_max_right W₀ L₀ |>.trans hn |>.trans hnL)
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      2 * Real.log 2 ≤ (L₀ : ℝ) * ε := (div_le_iff₀ hε).mp hL₀
      _ ≤ ε * (L : ℝ) := by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_right hl hε.le
  have herr := hW₀ W (le_max_left W₀ L₀ |>.trans hn |>.trans hnW)
  have hratio : (L : ℝ) / (W : ℝ) = (K : ℝ) / (B : ℝ) := by
    dsimp only [L, W]
    push_cast
    field_simp
  let rate := iceBetheQuadraticConstant * ((L : ℝ) / (W : ℝ)) ^ 2 +
    2 * iceBetheLogIntegralError W + 2 * Real.log 2 / (L : ℝ) + ε
  let A := iceBetheQuadraticConstant * (K : ℝ) ^ 2 + 1
  have hApos : 0 < A :=
    add_pos_of_nonneg_of_pos (mul_nonneg iceBetheQuadraticConstant_pos.le (sq_nonneg _)) zero_lt_one
  have hrate : rate ≤ A / (B : ℝ) ^ 2 := by
    have hquad : iceBetheQuadraticConstant * ((L : ℝ) / (W : ℝ)) ^ 2 =
        (iceBetheQuadraticConstant * (K : ℝ) ^ 2) / (B : ℝ) ^ 2 := by
      rw [hratio, div_pow, mul_div_assoc]
    have hε₃ : 3 * ε = 1 / (B : ℝ) ^ 2 := by
      dsimp only [ε]
      ring
    dsimp only [rate, A]
    rw [hquad, add_div]
    linarith only [herr, hlog, hε₃]
  let m (t : ℕ) := 3 * R * t - 1
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun d => ⟨d + 1, fun t ht => ?_⟩
    have h := Nat.mul_le_mul_right t (show 1 ≤ 3 * R by omega)
    dsimp only [m]
    omega
  have hBethe := eventually_cylinder_alternating_exploration_bethe_lower
    (N := N) (K := K) (r := n) hwidth hK hKeven hLwidth hε
  filter_upwards [hm.eventually hBethe, eventually_ge_atTop 1] with t ht htpos
  obtain ⟨S, f, hf, hA, hprod⟩ := ht
  unfold HasCylinderAlternatingExplorationPowerLower
  refine ⟨S, f, hf, hA, ?_⟩
  let C := cylinderClusterRevelation N (m t + 1) ((N + 1) / 2) f 1
    (cylinderAlternatingZeroStarts (m := m t) S)
  let P := ((C.filter (fun g => HasCylinderAlternatingCrossingsAt g (K : ℤ) (n + 1) S)).card : ℝ) /
    C.card
  have hcond := alternatingClusterRevelation_probability_eq_prod_highCrossings hhalf
    (show (3 : ℤ) < (K : ℤ) by exact_mod_cast (show 3 < K by omega)) hf hA
  have hP : Real.exp (-rate * (W : ℝ) * ((m t : ℝ) + 2)) ≤ P := by
    calc
      _ = Real.exp (-(iceBetheQuadraticConstant * ((L : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ 2 +
          2 * iceBetheLogIntegralError (N + 1) + 2 * Real.log 2 / (L : ℝ) + ε) *
          ((N + 1 : ℕ) : ℝ) * ((m t : ℝ) + 2)) := by rw [hNW]
      _ ≤ _ := hprod.trans hcond.symm.le
  have hRt : 1 ≤ R * t := Nat.mul_pos hRpos htpos
  have hheight : (m t : ℝ) + 2 ≤ 4 * (R : ℝ) * (t : ℝ) := by
    have h : m t + 2 ≤ 4 * (R * t) := by simp only [m, Nat.mul_assoc]; omega
    exact_mod_cast (by simpa only [Nat.mul_assoc] using h)
  let a : ℝ := 2 / ((n + 1 : ℕ) * t : ℕ)
  have ha : 0 < a := by dsimp only [a]; push_cast; positivity
  have hWH : (W : ℝ) * ((m t : ℝ) + 2) * a ≤ 8 * (B : ℝ) * (R : ℝ) := by
    calc
      _ ≤ (W : ℝ) * (4 * (R : ℝ) * (t : ℝ)) * a := by gcongr
      _ = _ := by
        dsimp only [W, a]
        push_cast
        have ht' : 0 < (t : ℝ) := by exact_mod_cast htpos
        field_simp
        ring
  have hscale : 8 * (R : ℝ) / (B : ℝ) ≤ 156672 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h : (R : ℝ) ≤ 19584 * (B : ℝ) := by exact_mod_cast hRB
    linarith only [h]
  have hcost : rate * (W : ℝ) * ((m t : ℝ) + 2) * a ≤ 156672 * A := by
    calc
      _ = rate * ((W : ℝ) * ((m t : ℝ) + 2) * a) := by ring
      _ ≤ (A / (B : ℝ) ^ 2) * ((W : ℝ) * ((m t : ℝ) + 2) * a) :=
        mul_le_mul_of_nonneg_right hrate (by positivity)
      _ ≤ (A / (B : ℝ) ^ 2) * (8 * (B : ℝ) * (R : ℝ)) :=
        mul_le_mul_of_nonneg_left hWH (by positivity)
      _ = (8 * (R : ℝ) / (B : ℝ)) * A := by field_simp
      _ ≤ 156672 * A := mul_le_mul_of_nonneg_right hscale hApos.le
  change Real.exp (-(156672 : ℝ) * A) ≤ P ^ a
  calc
    _ ≤ Real.exp ((-rate * (W : ℝ) * ((m t : ℝ) + 2)) * a) :=
      Real.exp_le_exp.mpr (by linarith only [hcost])
    _ = Real.exp (-rate * (W : ℝ) * ((m t : ℝ) + 2)) ^ a := Real.exp_mul _ _
    _ ≤ P ^ a := Real.rpow_le_rpow (Real.exp_pos _).le hP ha.le


end
end SquareIce.Environment.Torus.SixVertexRowTrace
