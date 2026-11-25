/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.FiniteGridCompensatedSquare

set_option maxHeartbeats 1000000

/-!
# Compensated products and real covariation on a finite grid

For two real square-integrable martingales on the same discrete filtration,
this module identifies the Doob compensator of their product with the explicit
sum of conditional products of their increments.  The construction is then
applied to two continuous real linear observations of the actual normalized
corrected square-ice path sampled on a deterministic real-time grid.

This is a finite-grid statement only.  It constructs no continuous-time
bracket, takes no mesh limit, and makes no covariance, tightness or FCLT claim.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableConvergence

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Cumulative conditional covariation of two real processes on a countable
grid.  Unlike the Hermitian angle covariation, this is the literal real
product, with both mixed terms retained. -/
noncomputable def gridPredictableCovariation
    (P : Measure Ω) (N : Filtration ℕ m0) (X Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun n z => ∑ k ∈ range n, P[fun w =>
    (X (k + 1) w - X k w) * (Y (k + 1) w - Y k w) | N k] z

private lemma stronglyAdapted_gridPredictableCovariation
    {P : Measure Ω} {N : Filtration ℕ m0} {X Y : ℕ → Ω → ℝ} :
    StronglyAdapted N (gridPredictableCovariation P N X Y) := by
  intro n
  have heq : gridPredictableCovariation P N X Y n =
      ∑ k ∈ Finset.range n, P[fun w =>
        (X (k + 1) w - X k w) * (Y (k + 1) w - Y k w) | N k] := by
    funext z
    simp [gridPredictableCovariation]
  rw [heq]
  apply Finset.stronglyMeasurable_sum
  intro k hk
  exact stronglyMeasurable_condExp.mono (N.mono (Finset.mem_range_le hk))

/-- Conditional products of increments equal conditional increments of
products for two square-integrable real martingales. -/
lemma condExp_increment_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Filtration ℕ m0} {X Y : ℕ → Ω → ℝ}
    (hX : Martingale X N P) (hY : Martingale Y N P)
    (hX2 : ∀ n, MemLp (X n) 2 P) (hY2 : ∀ n, MemLp (Y n) 2 P) (n : ℕ) :
    P[fun z => (X (n + 1) z - X n z) * (Y (n + 1) z - Y n z) | N n] =ᵐ[P]
      P[fun z => X (n + 1) z * Y (n + 1) z - X n z * Y n z | N n] := by
  let DX : Ω → ℝ := fun z => X (n + 1) z - X n z
  let DY : Ω → ℝ := fun z => Y (n + 1) z - Y n z
  have hDX2 : MemLp DX 2 P := (hX2 (n + 1)).sub (hX2 n)
  have hDY2 : MemLp DY 2 P := (hY2 (n + 1)).sub (hY2 n)
  have hDXint : Integrable DX P := hDX2.integrable one_le_two
  have hDYint : Integrable DY P := hDY2.integrable one_le_two
  have hcross1 : Integrable (fun z => X n z * DY z) P :=
    (hX2 n).integrable_mul hDY2
  have hcross2 : Integrable (fun z => DX z * Y n z) P :=
    hDX2.integrable_mul (hY2 n)
  have hinc : Integrable (fun z => DX z * DY z) P := hDX2.integrable_mul hDY2
  have hDX0 : P[DX | N n] =ᵐ[P] 0 := by
    have hsub := condExp_sub ((hX2 (n + 1)).integrable one_le_two)
      ((hX2 n).integrable one_le_two) (N n)
    have hm := hX.condExp_ae_eq (Nat.le_succ n)
    have hself : P[X n | N n] = X n :=
      condExp_of_stronglyMeasurable (N.le n) (hX.stronglyAdapted n)
        ((hX2 n).integrable one_le_two)
    filter_upwards [hsub, hm, Filter.EventuallyEq.of_eq hself] with z hz hmz hselfz
    change P[X (n + 1) - X n | N n] z = 0
    simp only [Pi.sub_apply] at hz
    rw [hz, hmz, hselfz, sub_self]
  have hDY0 : P[DY | N n] =ᵐ[P] 0 := by
    have hsub := condExp_sub ((hY2 (n + 1)).integrable one_le_two)
      ((hY2 n).integrable one_le_two) (N n)
    have hm := hY.condExp_ae_eq (Nat.le_succ n)
    have hself : P[Y n | N n] = Y n :=
      condExp_of_stronglyMeasurable (N.le n) (hY.stronglyAdapted n)
        ((hY2 n).integrable one_le_two)
    filter_upwards [hsub, hm, Filter.EventuallyEq.of_eq hself] with z hz hmz hselfz
    change P[Y (n + 1) - Y n | N n] z = 0
    simp only [Pi.sub_apply] at hz
    rw [hz, hmz, hselfz, sub_self]
  have hpull1 := condExp_bilin_of_stronglyMeasurable_left
    (μ := P) (m := N n) (ContinuousLinearMap.mul ℝ ℝ)
    (hX.stronglyAdapted n) hcross1 hDYint
  have hzero1 : P[fun z => X n z * DY z | N n] =ᵐ[P] 0 := by
    filter_upwards [hpull1, hDY0] with z hz hzero
    change P[fun z => X n z * DY z | N n] z =
      X n z * P[DY | N n] z at hz
    rw [hz]
    change X n z * P[DY | N n] z = 0
    rw [show P[DY | N n] z = 0 by simpa only [Pi.zero_apply] using hzero, mul_zero]
  have hpull2 := condExp_bilin_of_stronglyMeasurable_right
    (μ := P) (m := N n) (ContinuousLinearMap.mul ℝ ℝ)
    (hY.stronglyAdapted n) hcross2 hDXint
  have hzero2 : P[fun z => DX z * Y n z | N n] =ᵐ[P] 0 := by
    filter_upwards [hpull2, hDX0] with z hz hzero
    change P[fun z => DX z * Y n z | N n] z =
      P[DX | N n] z * Y n z at hz
    rw [hz]
    change P[DX | N n] z * Y n z = 0
    rw [show P[DX | N n] z = 0 by simpa only [Pi.zero_apply] using hzero, zero_mul]
  have hdecomp : (fun z => X (n + 1) z * Y (n + 1) z - X n z * Y n z) =
      (fun z => X n z * DY z + DX z * Y n z + DX z * DY z) := by
    funext z
    dsimp only [DX, DY]
    ring
  have hchange := Filter.EventuallyEq.of_eq (l := ae P)
    (congrArg (fun f : Ω → ℝ => P[f | N n]) hdecomp)
  have hsum := condExp_add (hcross1.add hcross2) hinc (N n)
  have hsumcross := condExp_add hcross1 hcross2 (N n)
  change P[fun z => DX z * DY z | N n] =ᵐ[P]
    P[fun z => X (n + 1) z * Y (n + 1) z - X n z * Y n z | N n]
  filter_upwards [hchange, hsum, hsumcross, hzero1, hzero2]
    with z hchangez hsumz hcrossz hzero1z hzero2z
  simp only [Pi.zero_apply] at hzero1z hzero2z
  change P[fun z => X n z * DY z + DX z * Y n z | N n] z =
    P[fun z => X n z * DY z | N n] z +
      P[fun z => DX z * Y n z | N n] z at hcrossz
  symm
  calc
    _ = P[fun z => X n z * DY z + DX z * Y n z + DX z * DY z | N n] z := hchangez
    _ = P[fun z => X n z * DY z + DX z * Y n z | N n] z +
        P[fun z => DX z * DY z | N n] z := hsumz
    _ = (P[fun z => X n z * DY z | N n] z +
        P[fun z => DX z * Y n z | N n] z) +
        P[fun z => DX z * DY z | N n] z := by rw [hcrossz]
    _ = _ := by rw [hzero1z, hzero2z]; simp

/-- The explicit conditional-increment covariation is the Doob predictable
part of the product of two real martingales. -/
lemma gridCovariation_eq_predictablePart {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Filtration ℕ m0} {X Y : ℕ → Ω → ℝ}
    (hX : Martingale X N P) (hY : Martingale Y N P)
    (hX2 : ∀ n, MemLp (X n) 2 P) (hY2 : ∀ n, MemLp (Y n) 2 P) (n : ℕ) :
    predictablePart (fun n z => X n z * Y n z) N P n =ᵐ[P]
      gridPredictableCovariation P N X Y n := by
  induction n with
  | zero =>
      filter_upwards [] with z
      simp [predictablePart, gridPredictableCovariation]
  | succ n ih =>
      rw [predictablePart_add_one]
      have hsucc : gridPredictableCovariation P N X Y (n + 1) =
          gridPredictableCovariation P N X Y n +
            P[fun z => (X (n + 1) z - X n z) * (Y (n + 1) z - Y n z) | N n] := by
        funext z
        simp [gridPredictableCovariation, Finset.sum_range_succ, Pi.add_apply]
      rw [hsucc]
      exact ih.add (condExp_increment_mul hX hY hX2 hY2 n).symm

/-- The product of two real martingales minus its explicit conditional
covariation is itself a discrete martingale. -/
lemma martingale_mul_sub_gridPredictableCovariation
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Filtration ℕ m0}
    {X Y : ℕ → Ω → ℝ}
    (hX : Martingale X N P) (hY : Martingale Y N P)
    (hX2 : ∀ n, MemLp (X n) 2 P) (hY2 : ∀ n, MemLp (Y n) 2 P) :
    Martingale (fun n z => X n z * Y n z - gridPredictableCovariation P N X Y n z) N P := by
  have hprodAdapted : StronglyAdapted N (fun n z => X n z * Y n z) := by
    intro n
    exact (hX.stronglyAdapted n).mul (hY.stronglyAdapted n)
  have hprodInt : ∀ n, Integrable (fun z => X n z * Y n z) P :=
    fun n => (hX2 n).integrable_mul (hY2 n)
  have hM : Martingale (martingalePart (fun n z => X n z * Y n z) N P) N P :=
    martingale_martingalePart hprodAdapted hprodInt
  have htarget : StronglyAdapted N (fun n z =>
      X n z * Y n z - gridPredictableCovariation P N X Y n z) :=
    hprodAdapted.sub stronglyAdapted_gridPredictableCovariation
  apply hM.congr htarget
  intro n
  filter_upwards [gridCovariation_eq_predictablePart hX hY hX2 hY2 n] with z hz
  simp only [martingalePart, Pi.sub_apply]
  rw [hz]

/-- Entry `(L,i;K,j)` of the real predictable covariation matrix of the
actual normalized corrected path on the deterministic grid `s + n δ`. -/
noncomputable def normalizedContinuousWindowGridRealCovariation
    (a : ℝ) (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) : ℕ → QuenchedSpace → ℝ :=
  gridPredictableCovariation (independentQuenchedLaw ω start)
    (correctedGridFiltration F ω start s δ)
    (normalizedContinuousWindowGridRealPath a L i F ω start s δ)
    (normalizedContinuousWindowGridRealPath a K j F ω start s δ)

/-- Exact one-grid-step formula for the real covariation entry.  Both factors
are the literal normalized continuous-path increments over the same interval. -/
lemma normalizedContinuousWindowGridRealCovariation_add_one
    (a : ℝ) (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) (n : ℕ) :
    normalizedContinuousWindowGridRealCovariation a L K i j F ω start s δ (n + 1) =ᵐ[
      independentQuenchedLaw ω start] fun z =>
      normalizedContinuousWindowGridRealCovariation a L K i j F ω start s δ n z +
        (independentQuenchedLaw ω start)[fun z =>
          L ((a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start
              (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z i) *
          K ((a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start
              (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z j) |
          correctedGridFiltration F ω start s δ n] z := by
  have hsucc : normalizedContinuousWindowGridRealCovariation a L K i j F ω start s δ (n + 1) =
      normalizedContinuousWindowGridRealCovariation a L K i j F ω start s δ n +
        (independentQuenchedLaw ω start)[fun z =>
          (normalizedContinuousWindowGridRealPath a L i F ω start s δ (n + 1) z -
            normalizedContinuousWindowGridRealPath a L i F ω start s δ n z) *
          (normalizedContinuousWindowGridRealPath a K j F ω start s δ (n + 1) z -
            normalizedContinuousWindowGridRealPath a K j F ω start s δ n z) |
          correctedGridFiltration F ω start s δ n] := by
    funext z
    simp [normalizedContinuousWindowGridRealCovariation,
      gridPredictableCovariation, Finset.sum_range_succ, Pi.add_apply]
  rw [hsucc]
  filter_upwards [] with z
  simp only [Pi.add_apply, normalizedContinuousWindowGridRealPath_sub]

/-- The mixed normalized real coordinate product, compensated by its explicit
finite-grid covariation, is a martingale for the actual sampled natural past. -/
lemma martingale_normalizedContinuousWindowGridRealCompensatedProduct
    (a : ℝ) (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    Martingale (fun n z =>
      normalizedContinuousWindowGridRealPath a L i F ω start s δ n z *
        normalizedContinuousWindowGridRealPath a K j F ω start s δ n z -
      normalizedContinuousWindowGridRealCovariation a L K i j F ω start s δ n z)
      (correctedGridFiltration F ω start s δ) (independentQuenchedLaw ω start) := by
  exact martingale_mul_sub_gridPredictableCovariation
    (martingale_normalizedContinuousWindowGridRealPath a L i F ω start s δ)
    (martingale_normalizedContinuousWindowGridRealPath a K j F ω start s δ)
    (memLp_normalizedContinuousWindowGridRealPath_two a L i F ω start s δ)
    (memLp_normalizedContinuousWindowGridRealPath_two a K j F ω start s δ)

end

end SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableConvergence
