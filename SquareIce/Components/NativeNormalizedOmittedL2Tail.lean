/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.ActualCrossingArmIncrementTail

/-!
# Absolute `L²` tails of native normalized dyadic increments

The existing crossing-arm estimate controls second moments. Here the literal
one-copy normalized shell increment is installed as an element of the real
Hilbert space `L²`, and that estimate is converted to absolute summability of
its norm. The shifted-series and vector-tail bounds retain the complete
candidate-box/radius prefactor and geometric rate. No finite-range,
conditional-sign, or orthogonality premise is used.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open SquareIce Environment

namespace SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2

open Components InfiniteVolume ComponentBandBridge ComponentNormalized
open SquareIce.TorusLimit
open ActualCrossingArm

noncomputable section

/-- Membership at exponent two, obtained from the existing bounded fourth
moment interface. -/
theorem memLp_normalizedIncrement_two {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) :
    MemLp (normalizedIncrement B x) 2 D.π := by
  exact (memLp_normalizedIncrement_four B x).mono_exponent (by norm_num)

/-- An actual one-copy normalized increment as an element of the native real
`L²` space. Its bounded geometric majorant supplies membership without any
finite-range assertion. -/
noncomputable def normalizedIncrementLp {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) : Lp ℝ 2 D.π :=
  (memLp_normalizedIncrement_two B x).toLp (normalizedIncrement B x)

lemma coeFn_normalizedIncrementLp {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) :
    normalizedIncrementLp B x =ᵐ[D.π] normalizedIncrement B x := by
  exact MemLp.coeFn_toLp _

/-- The squared Hilbert norm is exactly the physical second moment. -/
theorem norm_normalizedIncrementLp_sq {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (x : Lattice) :
    ‖normalizedIncrementLp B x‖ ^ 2 =
      ∫ ω, normalizedIncrement B x ω ^ 2 ∂D.π := by
  let f := normalizedIncrement B x
  let hf := memLp_normalizedIncrement_two B x
  change ‖hf.toLp f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂D.π
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm
    two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  let I : ℝ := ∫ ω, ‖f ω‖ ^ 2 ∂D.π
  have hI : 0 ≤ I := integral_nonneg fun ω => sq_nonneg _
  have hr : 0 ≤ I ^ (2 : ℝ)⁻¹ := Real.rpow_nonneg hI _
  change (ENNReal.ofReal (I ^ (2 : ℝ)⁻¹)).toReal ^ 2 = ∫ ω, f ω ^ 2 ∂D.π
  rw [ENNReal.toReal_ofReal hr, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt hI]
  apply integral_congr_ae
  filter_upwards [] with ω
  exact sq_abs (f ω)

/-- The literal changing normalized dyadic increment in the real Hilbert
space. -/
noncomputable def dyadicIncrementLp (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x : Lattice) : Lp ℝ 2 D.π :=
  normalizedIncrementLp (AEActualBandData.dyadicBand D hfinite j) x

lemma coeFn_dyadicIncrementLp (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x : Lattice) :
    dyadicIncrementLp D hfinite j x =ᵐ[D.π]
      dyadicIncrement D hfinite j x := by
  exact coeFn_normalizedIncrementLp _ _

/-- Exact native second-moment identity for the changing-band family. -/
theorem norm_dyadicIncrementLp_sq (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x : Lattice) :
    ‖dyadicIncrementLp D hfinite j x‖ ^ 2 =
      ∫ ω, dyadicIncrement D hfinite j x ω ^ 2 ∂D.π := by
  exact norm_normalizedIncrementLp_sq _ _

private lemma sqrt_nat_pow {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    Real.sqrt (r ^ j) = (Real.sqrt r) ^ j := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]
  congr 1
  ring

lemma dyadicIncrementSecondFactor_nonneg (β : ℝ) :
    0 ≤ dyadicIncrementSecondFactor β := by
  unfold dyadicIncrementSecondFactor
  positivity

lemma dyadicIncrementSecondRate_nonneg (β : ℝ) :
    0 ≤ dyadicIncrementSecondRate β := by
  unfold dyadicIncrementSecondRate
  positivity

/-- The square root of the exported second-moment rate is still subunit in
exactly the source regime `10 < β`. -/
theorem sqrt_dyadicIncrementSecondRate_lt_one {β : ℝ} (hβ : 10 < β) :
    Real.sqrt (dyadicIncrementSecondRate β) < 1 := by
  have hr : (2 : ℝ) ^ (-β) < (1 / 1024 : ℝ) := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show -β < (-10 : ℝ) by linarith)
    norm_num at h ⊢
    exact h
  have hs : Real.sqrt ((2 : ℝ) ^ (-β)) < (1 / 32 : ℝ) := by
    rw [Real.sqrt_lt (Real.rpow_nonneg (by norm_num) _) (by norm_num)]
    convert hr using 1
    norm_num
  have hsecond : dyadicIncrementSecondRate β < 1 := by
    unfold dyadicIncrementSecondRate
    linarith
  have h := Real.sqrt_lt_sqrt (dyadicIncrementSecondRate_nonneg β) hsecond
  simpa using h

/-- Pointwise native `L²` norm bound, with all radius/candidate-box factors
retained. -/
theorem norm_dyadicIncrementLp_le_of_crossingArmTails (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 4 < E.beta)
    (x : Lattice) (j : ℕ) :
    ‖dyadicIncrementLp D (actualOddFiniteField D E hradius) j x‖ ≤
      Real.sqrt (dyadicIncrementSecondFactor E.beta) *
        (Real.sqrt (dyadicIncrementSecondRate E.beta)) ^ j := by
  let v := dyadicIncrementLp D (actualOddFiniteField D E hradius) j x
  have hsecond := integral_dyadicIncrement_sq_le_of_crossingArmTails
    D E hradius hβ x j
  have hv_sq : ‖v‖ ^ 2 ≤ dyadicIncrementSecondFactor E.beta *
      (dyadicIncrementSecondRate E.beta) ^ j := by
    rw [norm_dyadicIncrementLp_sq]
    exact hsecond
  have hv : ‖v‖ ≤ Real.sqrt (dyadicIncrementSecondFactor E.beta *
      (dyadicIncrementSecondRate E.beta) ^ j) := by
    rw [← Real.sqrt_sq (norm_nonneg v)]
    exact Real.sqrt_le_sqrt hv_sq
  calc
    ‖v‖ ≤ Real.sqrt (dyadicIncrementSecondFactor E.beta *
        (dyadicIncrementSecondRate E.beta) ^ j) := hv
    _ = Real.sqrt (dyadicIncrementSecondFactor E.beta) *
        (Real.sqrt (dyadicIncrementSecondRate E.beta)) ^ j := by
      rw [Real.sqrt_mul (dyadicIncrementSecondFactor_nonneg E.beta),
        sqrt_nat_pow (dyadicIncrementSecondRate_nonneg E.beta)]

/-- Absolute `L²` summability of the literal normalized dyadic increments.
This is stronger than square-summability of their second moments and uses no
conditional sign or orthogonality law. -/
theorem summable_norm_dyadicIncrementLp_of_crossingArmTails (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (x : Lattice) :
    Summable (fun j => ‖dyadicIncrementLp D
      (actualOddFiniteField D E hradius) j x‖) := by
  have hβ4 : 4 < E.beta := by linarith
  have hmajor : Summable (fun j : ℕ =>
      Real.sqrt (dyadicIncrementSecondFactor E.beta) *
        (Real.sqrt (dyadicIncrementSecondRate E.beta)) ^ j) :=
    (summable_geometric_of_lt_one (Real.sqrt_nonneg _)
      (sqrt_dyadicIncrementSecondRate_lt_one hβ)).mul_left _
  apply hmajor.of_nonneg_of_le
  · intro j
    exact norm_nonneg _
  · intro j
    exact norm_dyadicIncrementLp_le_of_crossingArmTails D E hradius hβ4 x j

/-- The increments themselves converge absolutely in the real Hilbert space. -/
theorem summable_dyadicIncrementLp_of_crossingArmTails (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (x : Lattice) :
    Summable (fun j => dyadicIncrementLp D
      (actualOddFiniteField D E hradius) j x) := by
  exact (summable_norm_dyadicIncrementLp_of_crossingArmTails
    D E hradius hβ x).of_norm

/-- Quantitative shifted-series estimate for the native omitted-band `L²`
budget. At `N = 0` this bounds the entire absolute series. -/
theorem summable_and_tsum_norm_dyadicIncrementLp_tail_le_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (x : Lattice) (N : ℕ) :
    Summable (fun j => ‖dyadicIncrementLp D
        (actualOddFiniteField D E hradius) (N + j) x‖) ∧
      (∑' j, ‖dyadicIncrementLp D
        (actualOddFiniteField D E hradius) (N + j) x‖) ≤
      (Real.sqrt (dyadicIncrementSecondFactor E.beta) *
        (Real.sqrt (dyadicIncrementSecondRate E.beta)) ^ N) /
        (1 - Real.sqrt (dyadicIncrementSecondRate E.beta)) := by
  have hβ4 : 4 < E.beta := by linarith
  let f := fun j => ‖dyadicIncrementLp D
    (actualOddFiniteField D E hradius) j x‖
  let A := Real.sqrt (dyadicIncrementSecondFactor E.beta)
  let q := Real.sqrt (dyadicIncrementSecondRate E.beta)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := sqrt_dyadicIncrementSecondRate_lt_one hβ
  have hnorm := summable_norm_dyadicIncrementLp_of_crossingArmTails
    D E hradius hβ x
  have hshift : Summable (fun j => f (N + j)) := by
    simpa only [f, Nat.add_comm] using
      (summable_nat_add_iff (f := f) N).2 hnorm
  have hmajor : Summable (fun j : ℕ => (A * q ^ N) * q ^ j) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hpoint : ∀ j, f (N + j) ≤ (A * q ^ N) * q ^ j := by
    intro j
    change ‖dyadicIncrementLp D (actualOddFiniteField D E hradius)
      (N + j) x‖ ≤ _
    calc
      _ ≤ A * q ^ (N + j) :=
        norm_dyadicIncrementLp_le_of_crossingArmTails D E hradius hβ4 x (N + j)
      _ = (A * q ^ N) * q ^ j := by rw [pow_add]; ring
  refine ⟨hshift, ?_⟩
  calc
    (∑' j, ‖dyadicIncrementLp D (actualOddFiniteField D E hradius)
        (N + j) x‖) = ∑' j, f (N + j) := rfl
    _ ≤ ∑' j, (A * q ^ N) * q ^ j :=
      hshift.tsum_le_tsum hpoint hmajor
    _ = (A * q ^ N) * (1 - q)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ = (Real.sqrt (dyadicIncrementSecondFactor E.beta) *
        (Real.sqrt (dyadicIncrementSecondRate E.beta)) ^ N) /
        (1 - Real.sqrt (dyadicIncrementSecondRate E.beta)) := by
      dsimp [A, q]
      ring

/-- The norm of the actual Hilbert-space tail, rather than only the sum of
its scalar norms, has the same explicit geometric majorant. -/
theorem norm_tsum_dyadicIncrementLp_tail_le_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (x : Lattice) (N : ℕ) :
    ‖∑' j, dyadicIncrementLp D (actualOddFiniteField D E hradius)
        (N + j) x‖ ≤
      (Real.sqrt (dyadicIncrementSecondFactor E.beta) *
        (Real.sqrt (dyadicIncrementSecondRate E.beta)) ^ N) /
        (1 - Real.sqrt (dyadicIncrementSecondRate E.beta)) := by
  obtain ⟨hshift, hbound⟩ :=
    summable_and_tsum_norm_dyadicIncrementLp_tail_le_of_crossingArmTails
      D E hradius hβ x N
  exact (norm_tsum_le_tsum_norm hshift).trans hbound

/-- The actual omitted Hilbert-space tail tends to zero, with the same source
regime and without identifying it with a finite-range residual. -/
theorem tendsto_norm_tsum_dyadicIncrementLp_tail_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (x : Lattice) :
    Tendsto (fun N => ‖∑' j, dyadicIncrementLp D
      (actualOddFiniteField D E hradius) (N + j) x‖) atTop (𝓝 0) := by
  let A := Real.sqrt (dyadicIncrementSecondFactor E.beta)
  let q := Real.sqrt (dyadicIncrementSecondRate E.beta)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := sqrt_dyadicIncrementSecondRate_lt_one hβ
  have hmajor : Tendsto (fun N : ℕ => (A * q ^ N) / (1 - q)) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul A
    have hd := hp.div_const (1 - q)
    simpa using hd
  apply squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hmajor
  exact norm_tsum_dyadicIncrementLp_tail_le_of_crossingArmTails
    D E hradius hβ x N

end
end SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2

#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.normalizedIncrementLp
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.memLp_normalizedIncrement_two
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.coeFn_normalizedIncrementLp
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.norm_normalizedIncrementLp_sq
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.dyadicIncrementLp
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.coeFn_dyadicIncrementLp
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.norm_dyadicIncrementLp_sq
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.dyadicIncrementSecondFactor_nonneg
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.dyadicIncrementSecondRate_nonneg
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.sqrt_dyadicIncrementSecondRate_lt_one
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.norm_dyadicIncrementLp_le_of_crossingArmTails
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.summable_norm_dyadicIncrementLp_of_crossingArmTails
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.summable_dyadicIncrementLp_of_crossingArmTails
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.summable_and_tsum_norm_dyadicIncrementLp_tail_le_of_crossingArmTails
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.norm_tsum_dyadicIncrementLp_tail_le_of_crossingArmTails
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.tendsto_norm_tsum_dyadicIncrementLp_tail_of_crossingArmTails

#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.normalizedIncrementLp
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.memLp_normalizedIncrement_two
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.coeFn_normalizedIncrementLp
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.norm_normalizedIncrementLp_sq
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.dyadicIncrementLp
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.coeFn_dyadicIncrementLp
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.norm_dyadicIncrementLp_sq
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.dyadicIncrementSecondFactor_nonneg
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.dyadicIncrementSecondRate_nonneg
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.sqrt_dyadicIncrementSecondRate_lt_one
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.norm_dyadicIncrementLp_le_of_crossingArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.summable_norm_dyadicIncrementLp_of_crossingArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.summable_dyadicIncrementLp_of_crossingArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.summable_and_tsum_norm_dyadicIncrementLp_tail_le_of_crossingArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.norm_tsum_dyadicIncrementLp_tail_le_of_crossingArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.tendsto_norm_tsum_dyadicIncrementLp_tail_of_crossingArmTails
