import Mathlib.Algebra.Algebra.Field
import SquareIce.Probability.FiniteGrid.NormalizedMaximum
import SquareIce.Probability.Martingale.JointNormalizedMeshCovariation
import Mathlib.Probability.Martingale.Centering
import Mathlib.Probability.Process.Predictable

set_option maxHeartbeats 1000000

/-!
# Predictable Hermitian covariation on continuous natural-time grids

The completed-arrival predictable covariation is indexed by the jump clock.
This module instead samples the *actual continuous corrected path* on an
arbitrary deterministic real-time grid `s + n δ`, always using its joint
natural-path filtration. Doob's decomposition constructs a predictable
Hermitian angle covariation for the windowed increment `X_(s+nδ) - X_s`.

The one-step compensator is identified with the conditional Hermitian product
of the literal continuous-path increment over `[s+nδ,s+(n+1)δ]`. Thus every
unfinished/current correction in that increment remains present; no completed-
arrival time change or small-mesh limit is inserted. The inverse-square
normalization is also constructed below.

The result is a bounded real-time mesh package. It does not construct the
uncountably indexed predictable covariation, prove continuous-time local
bounded variation or strong predictability, identify the Lebesgue occupation
bracket, or take a mesh/Whitt/FCLT limit. Same-block off-diagonal terms are
retained entry by entry.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.JointNormalizedCovariation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment

/-- The centre of two discrete-time square-integrable martingale products has
exactly the conditional increment product as its next-step compensator. -/
private lemma condExp_mul_conj_difference_of_martingale
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Filtration ℕ m0}
    (X Y : ℕ → Ω → ℂ) (hX : Martingale X N P) (hY : Martingale Y N P)
    (hX2 : ∀ n, MemLp (X n) 2 P) (hY2 : ∀ n, MemLp (Y n) 2 P) (n : ℕ) :
    P[fun z => X (n + 1) z * conj (Y (n + 1) z) - X n z * conj (Y n z) | N n]
      =ᵐ[P] P[fun z => (X (n + 1) z - X n z) * conj (Y (n + 1) z - Y n z) | N n] := by
  let DX : Ω → ℂ := fun z => X (n + 1) z - X n z
  let DY : Ω → ℂ := fun z => Y (n + 1) z - Y n z
  have hDX2 : MemLp DX 2 P := (hX2 (n + 1)).sub (hX2 n)
  have hDY2 : MemLp DY 2 P := (hY2 (n + 1)).sub (hY2 n)
  have hDXint : Integrable DX P := hDX2.integrable one_le_two
  have hDYint : Integrable DY P := hDY2.integrable one_le_two
  have hDYstar : MemLp (fun z => conj (DY z)) 2 P := by
    change MemLp (star DY) 2 P
    exact hDY2.star
  have hDYconjInt : Integrable (fun z => conj (DY z)) P :=
    hDYstar.integrable one_le_two
  have hcross1 : Integrable (fun z => X n z * conj (DY z)) P :=
    (hX2 n).integrable_mul hDYstar
  have hcross2 : Integrable (fun z => DX z * conj (Y n z)) P := by
    have hYnstar : MemLp (fun z => conj (Y n z)) 2 P := by
      change MemLp (star (Y n)) 2 P
      exact (hY2 n).star
    exact hDX2.integrable_mul hYnstar
  have hinc : Integrable (fun z => DX z * conj (DY z)) P :=
    hDX2.integrable_mul hDYstar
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
  have hDYconj0 : P[fun z => conj (DY z) | N n] =ᵐ[P] 0 := by
    have hcomm := Complex.conjCLE.toContinuousLinearMap.comp_condExp_comm
      (μ := P) (m := N n) hDYint
    have hcomm' : P[fun z => conj (DY z) | N n] =ᵐ[P]
        fun z => conj (P[DY | N n] z) := by
      filter_upwards [hcomm] with z hz
      exact hz.symm
    filter_upwards [hcomm', hDY0] with z hz hzero
    rw [hz]
    change conj (P[DY | N n] z) = 0
    rw [show P[DY | N n] z = 0 by simpa only [Pi.zero_apply] using hzero, map_zero]
  have hpull1 := condExp_bilin_of_stronglyMeasurable_left
    (μ := P) (m := N n) (ContinuousLinearMap.mul ℝ ℂ)
    (hX.stronglyAdapted n) hcross1 hDYconjInt
  have hzero1 : P[fun z => X n z * conj (DY z) | N n] =ᵐ[P] 0 := by
    filter_upwards [hpull1, hDYconj0] with z hz hzero
    change P[fun z => X n z * conj (DY z) | N n] z =
      X n z * P[fun z => conj (DY z) | N n] z at hz
    rw [hz]
    change X n z * P[fun z => conj (DY z) | N n] z = 0
    rw [show P[fun z => conj (DY z) | N n] z = 0 by
      simpa only [Pi.zero_apply] using hzero, mul_zero]
  have hpull2 := condExp_bilin_of_stronglyMeasurable_right
    (μ := P) (m := N n) (ContinuousLinearMap.mul ℝ ℂ)
    (Complex.continuous_conj.comp_stronglyMeasurable (hY.stronglyAdapted n))
    hcross2 hDXint
  have hzero2 : P[fun z => DX z * conj (Y n z) | N n] =ᵐ[P] 0 := by
    filter_upwards [hpull2, hDX0] with z hz hzero
    change P[fun z => DX z * conj (Y n z) | N n] z =
      P[DX | N n] z * conj (Y n z) at hz
    rw [hz]
    change P[DX | N n] z * conj (Y n z) = 0
    rw [show P[DX | N n] z = 0 by simpa only [Pi.zero_apply] using hzero, zero_mul]
  have hdecomp : (fun z => X (n + 1) z * conj (Y (n + 1) z) - X n z * conj (Y n z)) =
      (fun z => X n z * conj (DY z) + DX z * conj (Y n z) + DX z * conj (DY z)) := by
    funext z
    dsimp only [DX, DY]
    have hx : X (n + 1) z = X n z + (X (n + 1) z - X n z) := by abel
    have hy : Y (n + 1) z = Y n z + (Y (n + 1) z - Y n z) := by abel
    rw [hx, hy, map_add]
    ring
  have hchange := Filter.EventuallyEq.of_eq (l := ae P)
    (congrArg (fun f : Ω → ℂ => P[f | N n]) hdecomp)
  have hsum := condExp_add (hcross1.add hcross2) hinc (N n)
  have hsumcross := condExp_add hcross1 hcross2 (N n)
  change P[fun z => X (n + 1) z * conj (Y (n + 1) z) - X n z * conj (Y n z) | N n]
    =ᵐ[P] P[fun z => DX z * conj (DY z) | N n]
  filter_upwards [hchange, hsum, hsumcross, hzero1, hzero2]
    with z hchangez hsumz hcrossz hzero1z hzero2z
  simp only [Pi.zero_apply] at hzero1z hzero2z
  change P[fun z => X n z * conj (DY z) + DX z * conj (Y n z) | N n] z =
    P[fun z => X n z * conj (DY z) | N n] z +
      P[fun z => DX z * conj (Y n z) | N n] z at hcrossz
  calc
    _ = P[fun z => X n z * conj (DY z) + DX z * conj (Y n z) + DX z * conj (DY z) | N n] z :=
      hchangez
    _ = P[fun z => X n z * conj (DY z) + DX z * conj (Y n z) | N n] z +
        P[fun z => DX z * conj (DY z) | N n] z := hsumz
    _ = (P[fun z => X n z * conj (DY z) | N n] z +
        P[fun z => DX z * conj (Y n z) | N n] z) +
        P[fun z => DX z * conj (DY z) | N n] z := by rw [hcrossz]
    _ = _ := by rw [hzero1z, hzero2z]; simp

private lemma martingale_windowGridCoordinate
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) :
    Martingale (fun n z => correctedVectorWindowGrid F ω start s δ n z i)
      (correctedGridFiltration F ω start s δ) (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let N := correctedGridFiltration F ω start s δ
  let V := realizedCorrectedVectorProcess F ω start
  have hV : Martingale (fun n z => V (correctedGridTime s δ n) z i) N P :=
    martingale_timeGrid (monotone_correctedGridTime s δ)
      (martingale_realizedContinuousCorrectedProcess_jointNatural i F ω start)
  have hstrong (n : ℕ) : StronglyMeasurable[N n] (fun z => V s z i) := by
    have hle : jointCorrectedNaturalFiltration F ω start s ≤ N n := by
      change jointCorrectedNaturalFiltration F ω start s ≤
        jointCorrectedNaturalFiltration F ω start (correctedGridTime s δ n)
      exact (jointCorrectedNaturalFiltration F ω start).mono (by simp [correctedGridTime])
    exact (stronglyAdapted_realizedContinuousCorrectedProcess_joint i F ω start s).mono hle
  have hbase : Martingale (fun _n z => V s z i) N P := by
    refine ⟨hstrong, fun n _m _hnm => ?_⟩
    exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (N.le n) (hstrong n)
      ((memLp_realizedContinuousCorrectedProcess_two i F ω start s).integrable one_le_two))
  change Martingale (fun n z => V (correctedGridTime s δ n) z i - V s z i) N P
  exact hV.sub hbase

private lemma memLp_windowGridCoordinate
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) :
    MemLp (fun z => correctedVectorWindowGrid F ω start s δ n z i) 2
      (independentQuenchedLaw ω start) := by
  simpa only [correctedVectorWindowGrid] using
    memLp_realizedCorrectedIncrement_two i F ω start s (correctedGridTime s δ n)

/-- Doob's predictable compensator of the Hermitian product of two actual
continuous corrected coordinates on the real-time window grid `s + n δ`. -/
noncomputable def continuousWindowGridCovariation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) : ℕ → QuenchedSpace → ℂ :=
  predictablePart (fun n z => correctedVectorWindowGrid F ω start s δ n z i *
    conj (correctedVectorWindowGrid F ω start s δ n z j))
    (correctedGridFiltration F ω start s δ) (independentQuenchedLaw ω start)

/-- The grid Hermitian product minus its real-time natural-past compensator. -/
noncomputable def continuousWindowGridCompensatedProduct
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) : ℕ → QuenchedSpace → ℂ :=
  fun n z => correctedVectorWindowGrid F ω start s δ n z i *
      conj (correctedVectorWindowGrid F ω start s δ n z j) -
    continuousWindowGridCovariation i j F ω start s δ n z

private lemma adapted_windowGridHermitianProduct
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) :
    StronglyAdapted (correctedGridFiltration F ω start s δ) (fun n z =>
      correctedVectorWindowGrid F ω start s δ n z i *
        conj (correctedVectorWindowGrid F ω start s δ n z j)) := by
  intro n
  exact ((martingale_windowGridCoordinate i F ω start s δ).stronglyAdapted n).mul
    (Complex.continuous_conj.comp_stronglyMeasurable
      ((martingale_windowGridCoordinate j F ω start s δ).stronglyAdapted n))

private lemma integrable_windowGridHermitianProduct
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) :
    Integrable (fun z => correctedVectorWindowGrid F ω start s δ n z i *
      conj (correctedVectorWindowGrid F ω start s δ n z j))
      (independentQuenchedLaw ω start) := by
  have hjstar : MemLp (fun z => conj (correctedVectorWindowGrid F ω start s δ n z j)) 2
      (independentQuenchedLaw ω start) := by
    change MemLp (star (fun z => correctedVectorWindowGrid F ω start s δ n z j)) 2 _
    exact (memLp_windowGridCoordinate j F ω start s δ n).star
  exact (memLp_windowGridCoordinate i F ω start s δ n).integrable_mul hjstar

@[simp] theorem continuousWindowGridCovariation_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (z : QuenchedSpace) :
    continuousWindowGridCovariation i j F ω start s δ 0 z = 0 := by
  simp [continuousWindowGridCovariation]

/-- The real-time grid covariation is predictable for the sampled joint natural
filtration, not for the completed-arrival clock filtration. -/
theorem isStronglyPredictable_continuousWindowGridCovariation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) :
    IsStronglyPredictable (correctedGridFiltration F ω start s δ)
      (continuousWindowGridCovariation i j F ω start s δ) := by
  exact isPredictable_predictablePart

theorem integrable_continuousWindowGridCovariation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) :
    Integrable (continuousWindowGridCovariation i j F ω start s δ n)
      (independentQuenchedLaw ω start) := by
  unfold continuousWindowGridCovariation predictablePart
  exact integrable_finsetSum' _ fun _ _ => integrable_condExp

/-- The compensated Hermitian product is a process-level martingale on the
real-time natural grid. -/
theorem martingale_continuousWindowGridCompensatedProduct
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) :
    Martingale (continuousWindowGridCompensatedProduct i j F ω start s δ)
      (correctedGridFiltration F ω start s δ) (independentQuenchedLaw ω start) := by
  unfold continuousWindowGridCompensatedProduct continuousWindowGridCovariation
  exact martingale_martingalePart (adapted_windowGridHermitianProduct i j F ω start s δ)
    (integrable_windowGridHermitianProduct i j F ω start s δ)

@[simp] theorem continuousWindowGridCompensatedProduct_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (z : QuenchedSpace) :
    continuousWindowGridCompensatedProduct i j F ω start s δ 0 z = 0 := by
  simp [continuousWindowGridCompensatedProduct, continuousWindowGridCovariation]

/-- **Exact continuous-natural-time grid compensator.** The next increment is
the conditional Hermitian product of the literal continuous-path increment. -/
theorem continuousWindowGridCovariation_add_one
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) :
    continuousWindowGridCovariation i j F ω start s δ (n + 1) =ᵐ[
      independentQuenchedLaw ω start] fun z =>
      continuousWindowGridCovariation i j F ω start s δ n z +
        (independentQuenchedLaw ω start)[fun z =>
          realizedCorrectedVectorIncrement F ω start
              (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z i *
            conj (realizedCorrectedVectorIncrement F ω start
              (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z j) |
          correctedGridFiltration F ω start s δ n] z := by
  let P := independentQuenchedLaw ω start
  let N := correctedGridFiltration F ω start s δ
  let X : ℕ → QuenchedSpace → ℂ := fun n z =>
    correctedVectorWindowGrid F ω start s δ n z i
  let Y : ℕ → QuenchedSpace → ℂ := fun n z =>
    correctedVectorWindowGrid F ω start s δ n z j
  have hdiff := condExp_mul_conj_difference_of_martingale X Y
    (martingale_windowGridCoordinate i F ω start s δ)
    (martingale_windowGridCoordinate j F ω start s δ)
    (memLp_windowGridCoordinate i F ω start s δ)
    (memLp_windowGridCoordinate j F ω start s δ) n
  change P[(fun z => X (n + 1) z * conj (Y (n + 1) z)) -
    (fun z => X n z * conj (Y n z)) | N n] =ᵐ[P]
      P[fun z => (X (n + 1) z - X n z) * conj (Y (n + 1) z - Y n z) | N n] at hdiff
  have hstep : (fun z => (X (n + 1) z - X n z) * conj (Y (n + 1) z - Y n z)) =
      (fun z => realizedCorrectedVectorIncrement F ω start
          (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z i *
        conj (realizedCorrectedVectorIncrement F ω start
          (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z j)) := by
    funext z
    let V := realizedCorrectedVectorProcess F ω start
    change ((V (correctedGridTime s δ (n + 1)) z i - V s z i) -
        (V (correctedGridTime s δ n) z i - V s z i)) *
      conj ((V (correctedGridTime s δ (n + 1)) z j - V s z j) -
        (V (correctedGridTime s δ n) z j - V s z j)) = _
    change _ = (V (correctedGridTime s δ (n + 1)) z i -
        V (correctedGridTime s δ n) z i) *
      conj (V (correctedGridTime s δ (n + 1)) z j - V (correctedGridTime s δ n) z j)
    congr 1 <;> abel
  have hchange : P[fun z => (X (n + 1) z - X n z) * conj (Y (n + 1) z - Y n z) | N n] =
      P[fun z => realizedCorrectedVectorIncrement F ω start
          (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z i *
        conj (realizedCorrectedVectorIncrement F ω start
          (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z j) | N n] := by
    rw [hstep]
  rw [continuousWindowGridCovariation, predictablePart_add_one]
  filter_upwards [hdiff, Filter.EventuallyEq.of_eq hchange] with z hz hchangez
  simp only [Pi.add_apply]
  rw [hz, hchangez]

end

end SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation

namespace SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.JointNormalizedCovariation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment

/-- A real-amplitude normalized coordinate of the literal real-time window
increment. -/
noncomputable def normalizedContinuousWindowGridPath
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) : ℕ → QuenchedSpace → ℂ :=
  fun n z => a⁻¹ • correctedVectorWindowGrid F ω start s δ n z i

/-- Inverse-square normalization of the constructed natural-time grid
covariation. -/
noncomputable def normalizedContinuousWindowGridCovariation
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) : ℕ → QuenchedSpace → ℂ :=
  fun n z => (a ^ 2)⁻¹ • continuousWindowGridCovariation i j F ω start s δ n z

/-- The normalized grid product minus the normalized natural-past compensator. -/
noncomputable def normalizedContinuousWindowGridCompensatedProduct
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) : ℕ → QuenchedSpace → ℂ :=
  fun n z => normalizedContinuousWindowGridPath a i F ω start s δ n z *
      conj (normalizedContinuousWindowGridPath a j F ω start s δ n z) -
    normalizedContinuousWindowGridCovariation a i j F ω start s δ n z

private lemma normalized_windowGridProduct_apply
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) (z : QuenchedSpace) :
    normalizedContinuousWindowGridPath a i F ω start s δ n z *
        conj (normalizedContinuousWindowGridPath a j F ω start s δ n z) =
      (a ^ 2)⁻¹ • (correctedVectorWindowGrid F ω start s δ n z i *
        conj (correctedVectorWindowGrid F ω start s δ n z j)) := by
  change (((a⁻¹ : ℝ) : ℂ) * correctedVectorWindowGrid F ω start s δ n z i) *
      conj (((a⁻¹ : ℝ) : ℂ) * correctedVectorWindowGrid F ω start s δ n z j) = _
  rw [map_mul, Complex.conj_ofReal]
  simp only [RCLike.real_smul_eq_coe_mul, Complex.ofReal_inv]
  rw [← inv_pow]
  push_cast
  ring_nf
  ac_rfl

/-- Normalization preserves finite-time square integrability on every actual
real-time grid point. -/
theorem memLp_normalizedContinuousWindowGridPath_two
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) :
    MemLp (normalizedContinuousWindowGridPath a i F ω start s δ n) 2
      (independentQuenchedLaw ω start) := by
  change MemLp (a⁻¹ • fun z => correctedVectorWindowGrid F ω start s δ n z i) 2
    (independentQuenchedLaw ω start)
  exact (memLp_realizedCorrectedIncrement_two i F ω start s
    (correctedGridTime s δ n)).const_smul a⁻¹

@[simp] theorem normalizedContinuousWindowGridCovariation_zero
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (z : QuenchedSpace) :
    normalizedContinuousWindowGridCovariation a i j F ω start s δ 0 z = 0 := by
  simp [normalizedContinuousWindowGridCovariation]

/-- Strong predictability survives inverse-square normalization on the joint
natural real-time grid. -/
theorem isStronglyPredictable_normalizedContinuousWindowGridCovariation
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) :
    IsStronglyPredictable (correctedGridFiltration F ω start s δ)
      (normalizedContinuousWindowGridCovariation a i j F ω start s δ) := by
  apply IsStronglyPredictable.of_measurable_add_one
  · change StronglyMeasurable[correctedGridFiltration F ω start s δ 0]
      (fun z => (a ^ 2)⁻¹ • continuousWindowGridCovariation i j F ω start s δ 0 z)
    simp only [continuousWindowGridCovariation_zero, smul_zero]
    exact stronglyMeasurable_const
  · intro n
    change StronglyMeasurable[correctedGridFiltration F ω start s δ n]
      (fun z => (a ^ 2)⁻¹ • continuousWindowGridCovariation i j F ω start s δ (n + 1) z)
    exact ((isStronglyPredictable_continuousWindowGridCovariation
      i j F ω start s δ).measurable_add_one n).const_smul (a ^ 2)⁻¹

theorem integrable_normalizedContinuousWindowGridCovariation
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) :
    Integrable (normalizedContinuousWindowGridCovariation a i j F ω start s δ n)
      (independentQuenchedLaw ω start) := by
  change Integrable ((a ^ 2)⁻¹ • continuousWindowGridCovariation i j F ω start s δ n)
    (independentQuenchedLaw ω start)
  exact (integrable_continuousWindowGridCovariation i j F ω start s δ n).smul (a ^ 2)⁻¹

/-- The normalized compensated Hermitian product remains a genuine martingale
on the sampled continuous natural filtration. -/
theorem martingale_normalizedContinuousWindowGridCompensatedProduct
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) :
    Martingale (normalizedContinuousWindowGridCompensatedProduct a i j F ω start s δ)
      (correctedGridFiltration F ω start s δ) (independentQuenchedLaw ω start) := by
  have heq : normalizedContinuousWindowGridCompensatedProduct a i j F ω start s δ =
      (a ^ 2)⁻¹ • continuousWindowGridCompensatedProduct i j F ω start s δ := by
    funext n z
    simp only [normalizedContinuousWindowGridCompensatedProduct,
      normalizedContinuousWindowGridCovariation,
      continuousWindowGridCompensatedProduct, Pi.smul_apply, smul_sub]
    rw [normalized_windowGridProduct_apply]
  rw [heq]
  exact (martingale_continuousWindowGridCompensatedProduct
    i j F ω start s δ).smul (a ^ 2)⁻¹

@[simp] theorem normalizedContinuousWindowGridCompensatedProduct_zero
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (z : QuenchedSpace) :
    normalizedContinuousWindowGridCompensatedProduct a i j F ω start s δ 0 z = 0 := by
  simp [normalizedContinuousWindowGridCompensatedProduct,
    normalizedContinuousWindowGridPath, normalizedContinuousWindowGridCovariation]

/-- Inverse-square normalization of the exact one-grid-step continuous
increment compensator. -/
theorem normalizedContinuousWindowGridCovariation_add_one
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) :
    normalizedContinuousWindowGridCovariation a i j F ω start s δ (n + 1) =ᵐ[
      independentQuenchedLaw ω start] fun z =>
      normalizedContinuousWindowGridCovariation a i j F ω start s δ n z +
        (independentQuenchedLaw ω start)[fun z =>
          ((a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start
              (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z i) *
            conj ((a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start
              (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z j) |
          correctedGridFiltration F ω start s δ n] z := by
  let P := independentQuenchedLaw ω start
  let N := correctedGridFiltration F ω start s δ
  let D : QuenchedSpace → ℂ := fun z => realizedCorrectedVectorIncrement F ω start
    (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z i
  let E : QuenchedSpace → ℂ := fun z => realizedCorrectedVectorIncrement F ω start
    (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z j
  have hprod : (fun z => ((a : ℂ)⁻¹ * D z) * conj ((a : ℂ)⁻¹ * E z)) =
      (a ^ 2)⁻¹ • (fun z => D z * conj (E z)) := by
    funext z
    change ((a : ℂ)⁻¹ * D z) * conj ((a : ℂ)⁻¹ * E z) =
      (((a ^ 2)⁻¹ : ℝ) : ℂ) * (D z * conj (E z))
    simp only [map_mul, map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv,
      Complex.ofReal_pow]
    rw [← inv_pow]
    ring
  have hcond : P[fun z => ((a : ℂ)⁻¹ * D z) * conj ((a : ℂ)⁻¹ * E z) | N n] =ᵐ[P]
      (a ^ 2)⁻¹ • P[fun z => D z * conj (E z) | N n] := by
    rw [hprod]
    exact condExp_smul (a ^ 2)⁻¹ (fun z => D z * conj (E z)) (N n)
  have hraw := continuousWindowGridCovariation_add_one i j F ω start s δ n
  change continuousWindowGridCovariation i j F ω start s δ (n + 1) =ᵐ[P]
    fun z => continuousWindowGridCovariation i j F ω start s δ n z +
      P[fun z => D z * conj (E z) | N n] z at hraw
  filter_upwards [hraw, hcond] with z hz hcondz
  change (a ^ 2)⁻¹ • continuousWindowGridCovariation i j F ω start s δ (n + 1) z =
    (a ^ 2)⁻¹ • continuousWindowGridCovariation i j F ω start s δ n z +
      P[fun z => ((a : ℂ)⁻¹ * D z) * conj ((a : ℂ)⁻¹ * E z) | N n] z
  change P[fun z => ((a : ℂ)⁻¹ * D z) * conj ((a : ℂ)⁻¹ * E z) | N n] z =
    ((a ^ 2)⁻¹ • P[fun z => D z * conj (E z) | N n]) z at hcondz
  rw [hz, hcondz, smul_add]
  rfl

/-- The expected compensator at a grid endpoint is exactly the Hermitian
covariance of the same continuous corrected increment. -/
theorem integral_continuousWindowGridCovariation_eq_incrementCovariance
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) :
    (∫ z, continuousWindowGridCovariation i j F ω start s δ n z
      ∂independentQuenchedLaw ω start) =
    realizedCorrectedIncrementCovariance i j F ω start s (correctedGridTime s δ n) := by
  let P := independentQuenchedLaw ω start
  let N := correctedGridFiltration F ω start s δ
  let B := continuousWindowGridCovariation i j F ω start s δ
  let C := continuousWindowGridCompensatedProduct i j F ω start s δ
  let Q : ℕ → QuenchedSpace → ℂ := fun n z =>
    correctedVectorWindowGrid F ω start s δ n z i *
      conj (correctedVectorWindowGrid F ω start s δ n z j)
  let _ : IsProbabilityMeasure P := inferInstance
  have hmart : Martingale C N P := martingale_continuousWindowGridCompensatedProduct
    i j F ω start s δ
  have hcond := hmart.condExp_ae_eq (f := C) (Nat.zero_le n)
  have hint := integral_condExp (μ := P) (m := N 0) (f := C n) (N.le 0)
  have hCint : Integrable (C n) P := hmart.integrable n
  have hmean : (∫ z, C n z ∂P) = 0 := by
    calc
      (∫ z, C n z ∂P) = ∫ z, P[C n | N 0] z ∂P := hint.symm
      _ = ∫ z, C 0 z ∂P := integral_congr_ae hcond
      _ = 0 := by simp [C, continuousWindowGridCompensatedProduct_zero, integral_zero]
  have hQint : Integrable (Q n) P := integrable_windowGridHermitianProduct
    i j F ω start s δ n
  have hBint : Integrable (B n) P := integrable_continuousWindowGridCovariation
    i j F ω start s δ n
  have hQB : Q n = C n + B n := by
    funext z
    change Q n z = (Q n z - B n z) + B n z
    exact (sub_add_cancel (Q n z) (B n z)).symm
  change (∫ z, B n z ∂P) = ∫ z, Q n z ∂P
  calc
    (∫ z, B n z ∂P) = 0 + ∫ z, B n z ∂P := by rw [zero_add]
    _ = (∫ z, C n z ∂P) + ∫ z, B n z ∂P := by rw [hmean]
    _ = ∫ z, (C n + B n) z ∂P := (integral_add hCint hBint).symm
    _ = ∫ z, Q n z ∂P := by rw [hQB]

/-- The normalized expected grid compensator is the existing normalized
Hermitian increment covariance, including every off-diagonal entry. -/
theorem integral_normalizedContinuousWindowGridCovariation_eq_normalizedIncrementCovariance
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) :
    (∫ z, normalizedContinuousWindowGridCovariation a i j F ω start s δ n z
      ∂independentQuenchedLaw ω start) =
    normalizedRealizedCorrectedIncrementCovariance a i j F ω start s
      (correctedGridTime s δ n) := by
  unfold normalizedContinuousWindowGridCovariation
  rw [integral_smul, integral_continuousWindowGridCovariation_eq_incrementCovariance]
  unfold normalizedRealizedCorrectedIncrementCovariance
  simp only [RCLike.real_smul_eq_coe_mul]
  push_cast
  rw [inv_pow]
  rfl

end

end SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation

namespace SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.JointNormalizedCovariation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment

/-- **Necessary law of every all-real-time angle bracket.**  If subtraction of
`C` compensates the actual Hermitian product as a process-level martingale,
then every future conditional increment of `C` is forced to be the same-block
Hermitian increment. Only finite-time integrability of `C` is needed here;
predictability, càdlàg paths and bounded variation can be supplied separately
by a Whitt candidate. -/
theorem condExp_continuousNaturalBracket_increment
    (C : ℝ≥0 → QuenchedSpace → ℂ)
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hCint : ∀ t, Integrable (C t) (independentQuenchedLaw ω start))
    (hcomp : Martingale (fun (t : ℝ≥0) z =>
      realizedCorrectedVectorProcess F ω start t z i *
        conj (realizedCorrectedVectorProcess F ω start t z j) - C t z)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start))
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[C t | jointCorrectedNaturalFiltration F ω start s] =ᵐ[P]
      fun z => C s z + P[fun z =>
        realizedCorrectedVectorIncrement F ω start s t z i *
          conj (realizedCorrectedVectorIncrement F ω start s t z j) |
        jointCorrectedNaturalFiltration F ω start s] z := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let V := realizedCorrectedVectorProcess F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  have hQt : Integrable (fun z => V t z i * conj (V t z j)) P :=
    integrable_realizedCorrectedCoordinate_mul_conj i j F ω start t t
  have hcompCE := hcomp.condExp_ae_eq hst
  have hsub := condExp_sub hQt (hCint t) (N s)
  have hsecond := condExp_realizedCorrectedHermitianSecondMoment_jointNatural
    i j F ω start hst
  change P[C t | N s] =ᵐ[P] fun z => C s z +
    P[fun z => D s t z i * conj (D s t z j) | N s] z
  change P[fun z => V t z i * conj (V t z j) - C t z | N s] =ᵐ[P]
    (fun z => V s z i * conj (V s z j)) - C s at hcompCE
  change P[fun z => V t z i * conj (V t z j) | N s] =ᵐ[P]
    fun z => V s z i * conj (V s z j) +
      P[fun z => D s t z i * conj (D s t z j) | N s] z at hsecond
  filter_upwards [hcompCE, hsub, hsecond] with z hcompz hsubz hsecondz
  simp only [Pi.sub_apply] at hcompz hsubz
  change P[fun z => V t z i * conj (V t z j) - C t z | N s] z =
    P[fun z => V t z i * conj (V t z j) | N s] z - P[C t | N s] z at hsubz
  calc
    P[C t | N s] z = P[fun z => V t z i * conj (V t z j) | N s] z -
        (P[fun z => V t z i * conj (V t z j) | N s] z - P[C t | N s] z) := by abel
    _ = P[fun z => V t z i * conj (V t z j) | N s] z -
        P[fun z => V t z i * conj (V t z j) - C t z | N s] z := by rw [hsubz]
    _ = P[fun z => V t z i * conj (V t z j) | N s] z -
        (V s z i * conj (V s z j) - C s z) := by rw [hcompz]
    _ = (V s z i * conj (V s z j) +
        P[fun z => D s t z i * conj (D s t z j) | N s] z) -
        (V s z i * conj (V s z j) - C s z) := by rw [hsecondz]
    _ = _ := by abel

/-- **Grid identification of a full real-time compensator.**  Suppose a
candidate `C` starts at zero at the window's initial time, compensates the
actual continuous-path window product at every real time, and its restriction
to this grid is predictable. Then it is exactly the constructed Doob grid
covariation almost everywhere. This does not prove that an arbitrary càdlàg
candidate enjoys the last sampled-predictability premise. -/
theorem continuousWindowGridCovariation_eq_of_predictable_compensator
    (C : ℝ≥0 → QuenchedSpace → ℂ)
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (hC0 : ∀ z, C s z = 0)
    (hCint : ∀ t, Integrable (C t) (independentQuenchedLaw ω start))
    (hCpred : IsStronglyPredictable (correctedGridFiltration F ω start s δ)
      (fun n z => C (correctedGridTime s δ n) z))
    (hcomp : Martingale (fun (t : ℝ≥0) z =>
      realizedCorrectedVectorIncrement F ω start s t z i *
        conj (realizedCorrectedVectorIncrement F ω start s t z j) - C t z)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start))
    (n : ℕ) :
    continuousWindowGridCovariation i j F ω start s δ n =ᵐ[
      independentQuenchedLaw ω start] fun z => C (correctedGridTime s δ n) z := by
  let P := independentQuenchedLaw ω start
  let N := correctedGridFiltration F ω start s δ
  let D : ℕ → QuenchedSpace → ℂ := fun n z =>
    correctedVectorWindowGrid F ω start s δ n z i
  let E : ℕ → QuenchedSpace → ℂ := fun n z =>
    correctedVectorWindowGrid F ω start s δ n z j
  let Q : ℕ → QuenchedSpace → ℂ := fun n z => D n z * conj (E n z)
  let f : ℕ → QuenchedSpace → ℂ := fun n z => Q n z - C (correctedGridTime s δ n) z
  let g : ℕ → QuenchedSpace → ℂ := fun n z => C (correctedGridTime s δ n) z
  have hf : Martingale f N P := by
    have h := martingale_timeGrid (monotone_correctedGridTime s δ) hcomp
    exact h
  have hg : StronglyAdapted N (fun n => g (n + 1)) := hCpred.measurable_add_one
  have hg0 : g 0 = 0 := by
    funext z
    simpa only [g, correctedGridTime, Nat.cast_zero, zero_mul, add_zero, Pi.zero_apply]
      using hC0 z
  have hgint : ∀ n, Integrable (g n) P := fun n => hCint (correctedGridTime s δ n)
  have hdecomp : Q = f + g := by
    funext n z
    exact (sub_add_cancel _ _).symm
  change predictablePart Q N P n =ᵐ[P] g n
  rw [hdecomp]
  exact predictablePart_add_ae_eq hf hg hg0 hgint n

end

end SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
