import SquareIce.TorusLimit.BalancedConditioning
import SquareIce.TorusLimit.BoxColoringPartition
import SquareIce.TorusLimit.CommonBoundaryBoxHeights

/-!
# Entropy density of the three even square torus ensembles

The proper box colouring count determines the common entropy density of the
unrestricted, balanced and both-zero-winding torus ensembles.
-/

open Filter Set Topology
open SquareIce.Environment.Torus

namespace SquareIce.TorusLimit

noncomputable section

theorem card_properBoxColoring_pos (n : ℕ) [NeZero n] :
    0 < Fintype.card (ProperBoxColoring n) :=
  Fintype.card_pos_iff.mpr ⟨torusBoxColoring ⟨allForward n, ice_allForward n⟩ 0⟩

theorem log_card_properBoxColoring_nonneg (n : ℕ) [NeZero n] :
    0 ≤ Real.log (Fintype.card (ProperBoxColoring n) : ℝ) :=
  Real.log_nonneg (by exact_mod_cast card_properBoxColoring_pos n)

/-- Normalized logarithmic count of proper colourings on the box of side
`k+1`. -/
def boxLogCountDensity (k : ℕ) : ℝ :=
  Real.log (Fintype.card (ProperBoxColoring (k + 1)) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2

/-- The topological entropy written as the infimum of the normalized box
counts. The partition bound proves this is their limit. -/
def boxTopologicalEntropy : ℝ := sInf (range boxLogCountDensity)

private theorem zero_le_boxLogCountDensity (k : ℕ) : 0 ≤ boxLogCountDensity k :=
  div_nonneg (log_card_properBoxColoring_nonneg (k + 1)) (sq_nonneg _)

theorem boxTopologicalEntropy_le (k : ℕ) :
    boxTopologicalEntropy ≤ boxLogCountDensity k :=
  csInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact zero_le_boxLogCountDensity j⟩ ⟨k, rfl⟩

theorem zero_le_boxTopologicalEntropy : 0 ≤ boxTopologicalEntropy :=
  le_csInf (range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact zero_le_boxLogCountDensity j)

private theorem boxLogCountDensity_le_partition (k j : ℕ) :
    boxLogCountDensity k ≤ boxLogCountDensity j +
      (2 * ((j + 1 : ℕ) : ℝ) * Real.log 3) / ((k + 1 : ℕ) : ℝ) := by
  let n := k + 1
  let m := j + 1
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  let C := (Fintype.card (ProperBoxColoring m) : ℝ)
  have hC : 0 < C := Nat.cast_pos.mpr (card_properBoxColoring_pos m)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (card_properBoxColoring_pos n))
    (show (Fintype.card (ProperBoxColoring n) : ℝ) ≤
      C ^ ((n / m) ^ 2) * 3 ^ (2 * m * n) by
      dsimp [C]
      exact_mod_cast card_properBoxColoring_le_partition n m)
  rw [Real.log_mul (pow_ne_zero _ hC.ne') (pow_ne_zero _ (by norm_num)),
    Real.log_pow, Real.log_pow] at hlog
  have hq : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / m :=
    (le_div_iff₀ hm).2 (by exact_mod_cast Nat.div_mul_le_self n m)
  have hs : ((n / m : ℕ) : ℝ) ^ 2 ≤ ((n : ℝ) / m) ^ 2 := by
    gcongr
  have hmain := mul_le_mul_of_nonneg_right hs (log_card_properBoxColoring_nonneg m)
  change Real.log (Fintype.card (ProperBoxColoring n) : ℝ) / (n : ℝ) ^ 2 ≤
    Real.log C / (m : ℝ) ^ 2 + (2 * (m : ℝ) * Real.log 3) / n
  apply (div_le_iff₀ (pow_pos hn 2)).2
  push_cast at hlog
  calc
    _ ≤ ((n / m : ℕ) : ℝ) ^ 2 * Real.log C + (2 * (m : ℝ) * n) * Real.log 3 := hlog
    _ ≤ ((n : ℝ) / m) ^ 2 * Real.log C + (2 * (m : ℝ) * n) * Real.log 3 :=
      add_le_add_left hmain _
    _ = _ := by field_simp

theorem tendsto_boxLogCountDensity :
    Tendsto boxLogCountDensity atTop (𝓝 boxTopologicalEntropy) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall (fun k => ha.trans_le (boxTopologicalEntropy_le k))
  · intro a ha
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := exists_lt_of_csInf_lt (range_nonempty boxLogCountDensity) ha
    have h := (tendsto_const_div_atTop_nhds_zero_nat
      (2 * ((j + 1 : ℕ) : ℝ) * Real.log 3)).comp (tendsto_add_atTop_nat 1)
    have hbound : Tendsto (fun k => boxLogCountDensity j +
          (2 * ((j + 1 : ℕ) : ℝ) * Real.log 3) / ((k + 1 : ℕ) : ℝ))
        atTop (𝓝 (boxLogCountDensity j)) := by
      simpa only [Function.comp_def, add_zero] using
        (tendsto_const_nhds (x := boxLogCountDensity j)).add h
    exact (hbound.eventually_lt_const hj).mono
      (fun k hk => (boxLogCountDensity_le_partition k j).trans_lt hk)

/-- The normalized logarithmic count in the unconditioned even torus. -/
def rawEvenLogCountDensity (k : ℕ) : ℝ :=
  Real.log (Fintype.card (IceEnvironment (2 * (k + 1))) : ℝ) / (2 * (k + 1 : ℝ)) ^ 2

/-- The normalized logarithmic count in the balanced even torus. -/
def balancedLogCountDensity (k : ℕ) : ℝ :=
  Real.log (Fintype.card (BalancedEnvironment (2 * (k + 1))) : ℝ) / (2 * (k + 1 : ℝ)) ^ 2

/-- The normalized logarithmic count in the even torus with both windings zero. -/
def zeroWindingLogCountDensity (k : ℕ) : ℝ :=
  Real.log (Fintype.card (ZeroWindingEnvironment (2 * (k + 1))) : ℝ) /
    (2 * (k + 1 : ℝ)) ^ 2

theorem zeroWindingLogCountDensity_le_balanced (k : ℕ) :
    zeroWindingLogCountDensity k ≤ balancedLogCountDensity k := by
  let n := 2 * (k + 1)
  have hpos : 0 < (Fintype.card (ZeroWindingEnvironment n) : ℝ) := by positivity
  let f : ZeroWindingEnvironment n → BalancedEnvironment n := fun w => ⟨w.1, w.2.1⟩
  have hc := Fintype.card_le_of_injective f
    (fun _ _ h => Subtype.ext (congrArg (fun w : BalancedEnvironment n => w.1) h))
  exact div_le_div_of_nonneg_right (Real.log_le_log hpos (by exact_mod_cast hc))
    (sq_nonneg _)

theorem balancedLogCountDensity_le_raw (k : ℕ) :
    balancedLogCountDensity k ≤ rawEvenLogCountDensity k := by
  let n := 2 * (k + 1)
  have hpos : 0 < (Fintype.card (BalancedEnvironment n) : ℝ) := by positivity
  have hc := Fintype.card_le_of_injective
    (fun w : BalancedEnvironment n => (w.1 : IceEnvironment n)) Subtype.val_injective
  exact div_le_div_of_nonneg_right (Real.log_le_log hpos (by exact_mod_cast hc))
    (sq_nonneg _)

private theorem rawEvenLogCountDensity_le (k : ℕ) :
    rawEvenLogCountDensity k ≤ boxLogCountDensity (2 * k + 1) +
      (2 * Real.log 2) / (2 * (k + 1 : ℝ)) := by
  let n := 2 * (k + 1)
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  have hc := (Nat.le_mul_of_pos_right (Fintype.card (IceEnvironment n)) (by decide : 0 < 3)).trans
    (card_iceEnvironment_mul_three_le n)
  have hlog := Real.log_le_log
    (show (0 : ℝ) < Fintype.card (IceEnvironment n) by positivity)
    (show (Fintype.card (IceEnvironment n) : ℝ) ≤
      (Fintype.card (ProperBoxColoring n) : ℝ) * 2 ^ (2 * n) by exact_mod_cast hc)
  rw [Real.log_mul (Nat.cast_ne_zero.mpr (card_properBoxColoring_pos n).ne')
    (by positivity), Real.log_pow] at hlog
  have hbox : boxLogCountDensity (2 * k + 1) =
      Real.log (Fintype.card (ProperBoxColoring n) : ℝ) / (n : ℝ) ^ 2 := by rfl
  rw [hbox]
  unfold rawEvenLogCountDensity
  have hcEq : (n : ℝ) = 2 * (k + 1 : ℝ) := by dsimp [n]; push_cast; rfl
  rw [← hcEq]
  apply (div_le_iff₀ (pow_pos hn 2)).2
  push_cast at hlog
  refine hlog.trans_eq ?_
  field_simp

private theorem tendsto_natDiv_div_succ (m : ℕ) (hm : 0 < m) :
    Tendsto (fun k : ℕ => (((k + 1) / m : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 / (m : ℝ))) := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have he := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hlower : Tendsto (fun k : ℕ => 1 / (m : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 / (m : ℝ))) := by
    simpa only [Function.comp_def, sub_zero] using
      (tendsto_const_nhds (x := 1 / (m : ℝ))).sub he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds ?_ ?_
  · intro k
    let n := k + 1
    have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hd : (n : ℝ) ≤ (((n / m : ℕ) : ℝ) + 1) * m := by
      have h := Nat.mod_lt n hm
      have h' : n ≤ (n / m + 1) * m := by
        rw [Nat.add_mul, Nat.one_mul]
        have he := Nat.mod_add_div n m
        rw [Nat.mul_comm m (n / m)] at he
        omega
      exact_mod_cast h'
    change 1 / (m : ℝ) - 1 / (n : ℝ) ≤ ((n / m : ℕ) : ℝ) / (n : ℝ)
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hm' hn]
    simpa only [one_mul, add_comm] using hd
  · intro k
    have hn : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    rw [div_le_div_iff₀ hn hm', one_mul]
    exact_mod_cast Nat.div_mul_le_self (k + 1) m

private theorem eventually_lt_zeroWindingLogCountDensity {a : ℝ}
    (ha : a < boxTopologicalEntropy) : ∀ᶠ k in atTop, a < zeroWindingLogCountDensity k := by
  let c : ℝ := Real.log 3 + 4 * Real.log 2
  have hc := (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)
  obtain ⟨j, hj⟩ := (hc.eventually_lt_const (sub_pos.mpr ha)).exists
  let m := j + 1
  have hm : 0 < m := Nat.succ_pos j
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨B, hB, hcard, hcount⟩ := exists_common_boundary_count m hm
  have hB' : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (card_properBoxColoring_pos (m + 1)))
    (show (Fintype.card (ProperBoxColoring (m + 1)) : ℝ) ≤
      (3 * 2 ^ (4 * m)) * B by exact_mod_cast hcard)
  rw [Real.log_mul (by positivity) hB'.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow] at hlog
  push_cast at hlog
  have htop := boxTopologicalEntropy_le m
  unfold boxLogCountDensity at htop
  have htop' := (le_div_iff₀ (by positivity : 0 < ((m + 1 : ℕ) : ℝ) ^ 2)).1 htop
  have hdelta : Real.log 3 + 4 * (m : ℝ) * Real.log 2 ≤ c * m := by
    dsimp [c]
    nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (Real.log_nonneg (by norm_num : 1 ≤ (3 : ℝ)))]
  have htopm : boxTopologicalEntropy * (m : ℝ) ^ 2 ≤
      Real.log (Fintype.card (ProperBoxColoring (m + 1)) : ℝ) := by
    refine le_trans ?_ htop'
    apply mul_le_mul_of_nonneg_left _ zero_le_boxTopologicalEntropy
    push_cast
    nlinarith
  change c / (m : ℝ) < boxTopologicalEntropy - a at hj
  have hbig : a < Real.log (B : ℝ) / (m : ℝ) ^ 2 := by
    apply (lt_div_iff₀ (pow_pos hm' 2)).2
    have herr := (div_lt_iff₀ hm').1 hj
    nlinarith [mul_lt_mul_of_pos_right herr hm']
  have hl : Tendsto (fun k : ℕ =>
      ((((k + 1) / m : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ 2 * Real.log (B : ℝ))
      atTop (𝓝 (Real.log (B : ℝ) / (m : ℝ) ^ 2)) := by
    convert ((tendsto_natDiv_div_succ m hm).pow 2).mul tendsto_const_nhds using 1
    congr 1
    ring
  filter_upwards [hl.eventually_const_lt hbig, eventually_ge_atTop m] with k hk hkm
  let q := (k + 1) / m
  let r := (k + 1) % m
  have hq : 0 < q := Nat.div_pos (by omega) hm
  have hn : 2 * q * m + 2 * r = 2 * (k + 1) := by
    rw [mul_assoc, ← mul_add]
    congr 1
    simpa only [q, r, mul_comm, add_comm] using Nat.mod_add_div (k + 1) m
  have : NeZero (2 * q * m + 2 * r) := ⟨by rw [hn]; omega⟩
  have hcount' := hcount q r hq
  have hcount'' : B ^ ((2 * q) ^ 2) ≤
      Fintype.card (ZeroWindingEnvironment (2 * (k + 1))) := by
    simpa only [hn] using hcount'
  have htorus := Real.log_le_log (pow_pos hB' ((2 * q) ^ 2))
    (show (B : ℝ) ^ ((2 * q) ^ 2) ≤
      (Fintype.card (ZeroWindingEnvironment (2 * (k + 1))) : ℝ) by exact_mod_cast hcount'')
  rw [Real.log_pow] at htorus
  push_cast at htorus
  refine hk.trans_le ?_
  unfold zeroWindingLogCountDensity
  change ((q : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ 2 * Real.log (B : ℝ) ≤ _
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ = (2 * (q : ℝ)) ^ 2 * Real.log (B : ℝ) := by push_cast; field_simp
    _ ≤ _ := htorus

private theorem tendsto_rawEvenCountUpper :
    Tendsto (fun k : ℕ => boxLogCountDensity (2 * k + 1) +
      2 * Real.log 2 / (2 * (k + 1 : ℝ))) atTop (𝓝 boxTopologicalEntropy) := by
  have heven : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id
  have herr : Tendsto (fun k : ℕ => 2 * Real.log 2 / (2 * (k + 1 : ℝ)))
      atTop (𝓝 0) := by
    have ht := (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.log 2)).comp
      (tendsto_atTop_mono (fun k : ℕ => show k ≤ 2 * (k + 1) by omega) tendsto_id)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using ht
  simpa only [Function.comp_def, add_zero] using (tendsto_boxLogCountDensity.comp heven).add herr

/-- The both-zero-winding ensemble has the same logarithmic count per site
as the proper box colourings. -/
theorem tendsto_zeroWindingLogCountDensity :
    Tendsto zeroWindingLogCountDensity atTop (𝓝 boxTopologicalEntropy) := by
  rw [tendsto_order]
  refine ⟨fun _ => eventually_lt_zeroWindingLogCountDensity, ?_⟩
  intro a ha
  exact (tendsto_rawEvenCountUpper.eventually_lt_const ha).mono (fun k hk =>
    ((zeroWindingLogCountDensity_le_balanced k).trans (balancedLogCountDensity_le_raw k)).trans_lt
      ((rawEvenLogCountDensity_le k).trans_lt hk))

/-- The unconditioned even square tori have the same entropy density. -/
theorem tendsto_rawEvenLogCountDensity :
    Tendsto rawEvenLogCountDensity atTop (𝓝 boxTopologicalEntropy) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_zeroWindingLogCountDensity
    tendsto_rawEvenCountUpper (fun k => (zeroWindingLogCountDensity_le_balanced k).trans
      (balancedLogCountDensity_le_raw k)) rawEvenLogCountDensity_le

/-- The balanced even square tori have the same entropy density. -/
theorem tendsto_balancedLogCountDensity :
    Tendsto balancedLogCountDensity atTop (𝓝 boxTopologicalEntropy) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_zeroWindingLogCountDensity
    tendsto_rawEvenLogCountDensity zeroWindingLogCountDensity_le_balanced balancedLogCountDensity_le_raw

end
end SquareIce.TorusLimit
