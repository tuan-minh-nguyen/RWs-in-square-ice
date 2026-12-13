import SquareIce.Probability.Martingale.JointHermitianCovariationBridge

set_option maxHeartbeats 1000000

/-!
# Normalized joint covariation on a finite time mesh

This module extends the actual two-axis corrected natural martingale beyond the
one-telescoping-step identity.  It isolates the Hermitian increment covariance,
proves the exact inverse-square normalization, and sums the covariance over an
arbitrary finite ordered mesh.  Off-diagonal terms are retained entry by entry.

No same-block mixed term is set to zero.  Nothing in this finite telescoping
argument identifies a physical bracket, supplies a covariance limit or proves
`qip` or `thm:main`.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.JointNormalizedCovariation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.DeterministicTimePredictableOccupation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.JointHermitianCovariation

/-- The increment starting at zero is the corrected value itself.  This is an
algebraic path identity, not a zero-time physical occupation theorem. -/
lemma realizedCorrectedIncrement_zero_left_apply
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) (z : QuenchedSpace) (i : Axis) :
    realizedCorrectedVectorIncrement F ω start 0 t z i =
      realizedCorrectedVectorProcess F ω start t z i := by
  simp [realizedCorrectedVectorIncrement, realizedCorrectedVectorProcess,
    continuousCorrectedProcess_zero]

/-- The complex Hermitian covariance entry of one increment, on the literal
quenched corrected path.  No centring or coordinate independence is added. -/
noncomputable def realizedCorrectedIncrementCovariance
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s t : ℝ≥0) : ℂ :=
  ∫ z, realizedCorrectedVectorIncrement F ω start s t z i *
    conj (realizedCorrectedVectorIncrement F ω start s t z j)
    ∂independentQuenchedLaw ω start

/-- Every increment is genuinely centered.  Thus the uncentred Hermitian
product above is the second cumulant/covariance entry, without adding a
mean-zero hypothesis.  The statement also holds for reversed endpoints. -/
theorem integral_realizedCorrectedVectorIncrement_eq_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s t : ℝ≥0) :
    (∫ z, realizedCorrectedVectorIncrement F ω start s t z i
      ∂independentQuenchedLaw ω start) = 0 := by
  let P := independentQuenchedLaw ω start
  have ht := integrable_realized_continuousCorrectedProcess i F ω start t
  have hs := integrable_realized_continuousCorrectedProcess i F ω start s
  change (∫ z, continuousCorrectedProcess (realizedJumpClock z.1)
    i F ω start z.2 (t : ℝ) - continuousCorrectedProcess (realizedJumpClock z.1)
    i F ω start z.2 (s : ℝ) ∂P) = 0
  rw [integral_sub ht hs, integral_realized_continuousCorrectedProcess,
    integral_realized_continuousCorrectedProcess, sub_zero]

/-- Entry of the inverse-square-normalized Hermitian increment covariance.
The algebraic definition also handles scale zero with Lean's `0⁻¹ = 0`. -/
noncomputable def normalizedRealizedCorrectedIncrementCovariance
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s t : ℝ≥0) : ℂ :=
  (a : ℂ)⁻¹ ^ 2 * realizedCorrectedIncrementCovariance i j F ω start s t

/-- The normalized entry is the integral of the two genuinely normalized
increment coordinates, including the off-diagonal case. -/
theorem integral_inv_mul_increment_mul_conj_increment_eq_normalizedCovariance
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s t : ℝ≥0) :
    (∫ z, ((a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start s t z i) *
      conj ((a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start s t z j)
      ∂independentQuenchedLaw ω start) =
      normalizedRealizedCorrectedIncrementCovariance a i j F ω start s t := by
  let P := independentQuenchedLaw ω start
  let D := realizedCorrectedVectorIncrement F ω start
  change (∫ z, ((a : ℂ)⁻¹ * D s t z i) * conj ((a : ℂ)⁻¹ * D s t z j) ∂P) = _
  calc
    _ = ∫ z, (a : ℂ)⁻¹ ^ 2 * (D s t z i * conj (D s t z j)) ∂P := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [map_mul, map_inv₀, Complex.conj_ofReal]
      ring
    _ = (a : ℂ)⁻¹ ^ 2 * ∫ z, D s t z i * conj (D s t z j) ∂P :=
      integral_const_mul _ _
    _ = _ := rfl

/-- One exact covariance-telescoping step for the newly named matrix entries.
The two right-hand entries include arbitrary `i ≠ j`; they are not discarded. -/
theorem realizedCorrectedIncrementCovariance_twoBlock
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    realizedCorrectedIncrementCovariance i j F ω start r t =
      realizedCorrectedIncrementCovariance i j F ω start r s +
        realizedCorrectedIncrementCovariance i j F ω start s t := by
  exact integral_realizedCorrectedIncrement_twoBlockHermitian_eq_add
    i j F ω start hrs hst

/-- Inverse-square normalization commutes exactly with one telescoping step. -/
theorem normalizedRealizedCorrectedIncrementCovariance_twoBlock
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    normalizedRealizedCorrectedIncrementCovariance a i j F ω start r t =
      normalizedRealizedCorrectedIncrementCovariance a i j F ω start r s +
        normalizedRealizedCorrectedIncrementCovariance a i j F ω start s t := by
  unfold normalizedRealizedCorrectedIncrementCovariance
  rw [realizedCorrectedIncrementCovariance_twoBlock i j F ω start hrs hst]
  ring

/-- **Finite-mesh Hermitian covariance identity on the actual corrected path.**
Adjacent order is the only geometric hypothesis.  Induction retains every
same-block mixed term, so this is not a statement of coordinate independence. -/
theorem realizedCorrectedIncrementCovariance_mesh
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (q : ℕ → ℝ≥0) (hq : ∀ k, q k ≤ q (k + 1)) (n : ℕ) :
    realizedCorrectedIncrementCovariance i j F ω start (q 0) (q n) =
      ∑ k : Fin n, realizedCorrectedIncrementCovariance
        i j F ω start (q k) (q (k + 1)) := by
  have hmono : Monotone q := monotone_nat_of_le_succ hq
  induction n with
  | zero =>
      simp [realizedCorrectedIncrementCovariance, realizedCorrectedVectorIncrement]
  | succ n ih =>
      calc
        realizedCorrectedIncrementCovariance i j F ω start (q 0) (q (n + 1)) =
            realizedCorrectedIncrementCovariance i j F ω start (q 0) (q n) +
              realizedCorrectedIncrementCovariance i j F ω start (q n) (q (n + 1)) :=
          realizedCorrectedIncrementCovariance_twoBlock i j F ω start
            (hmono (Nat.zero_le n)) (hq n)
        _ = (∑ k : Fin n, realizedCorrectedIncrementCovariance
              i j F ω start (q k) (q (k + 1))) +
              realizedCorrectedIncrementCovariance i j F ω start (q n) (q (n + 1)) := by
          rw [ih]
        _ = ∑ k : Fin (n + 1), realizedCorrectedIncrementCovariance
              i j F ω start (q k) (q (k + 1)) := by
          rw [Fin.sum_univ_castSucc]
          rfl

/-- The complete finite-mesh identity under the literal inverse-square spatial
normalization, for every Hermitian matrix entry. -/
theorem normalizedRealizedCorrectedIncrementCovariance_mesh
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (q : ℕ → ℝ≥0) (hq : ∀ k, q k ≤ q (k + 1)) (n : ℕ) :
    normalizedRealizedCorrectedIncrementCovariance a i j F ω start (q 0) (q n) =
      ∑ k : Fin n, normalizedRealizedCorrectedIncrementCovariance
        a i j F ω start (q k) (q (k + 1)) := by
  unfold normalizedRealizedCorrectedIncrementCovariance
  rw [realizedCorrectedIncrementCovariance_mesh i j F ω start q hq n]
  exact Finset.mul_sum _ _ _

/-- Cross-block orthogonality remains valid on any earlier joint natural past,
not only on the middle past.  The proof is the tower rule through `N_s`. -/
theorem condExp_futureIncrement_mul_conj_previousIncrement_jointNatural_of_le
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[fun z => realizedCorrectedVectorIncrement F ω start s t z i *
      conj (realizedCorrectedVectorIncrement F ω start r s z j) |
      jointCorrectedNaturalFiltration F ω start r] =ᵐ[P] 0 := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  let _ : IsProbabilityMeasure P := inferInstance
  have hmNs : N s ≤ (inferInstance : MeasurableSpace QuenchedSpace) := N.le s
  let _ : IsFiniteMeasure (P.trim hmNs) := isFiniteMeasure_trim hmNs
  let _ : SigmaFinite (P.trim hmNs) := inferInstance
  have hmid := condExp_futureIncrement_mul_conj_previousIncrement_jointNatural_zero
    i j F ω start hrs hst
  change P[fun z => D s t z i * conj (D r s z j) | N s] =ᵐ[P] 0 at hmid
  have htower := condExp_condExp_of_le (μ := P) (m₀ := inferInstance)
    (m₁ := N r) (m₂ := N s)
    (f := fun z => D s t z i * conj (D r s z j)) (N.mono hrs) hmNs
  have hnested : P[P[fun z => D s t z i * conj (D r s z j) | N s] |
      N r] =ᵐ[P] 0 := by
    simpa only [condExp_zero] using condExp_congr_ae (m := N r) hmid
  change P[fun z => D s t z i * conj (D r s z j) | N r] =ᵐ[P] 0
  exact htower.symm.trans hnested

/-- A delayed Hermitian product depends on the future only through a centered
increment.  The right side is the actual middle-time product, with no
assertion that its off-diagonal entries vanish. -/
theorem condExp_realizedCorrectedVectorProcess_mul_conj_left_jointNatural
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[fun z => realizedCorrectedVectorProcess F ω start t z i *
      conj (realizedCorrectedVectorProcess F ω start s z j) |
      jointCorrectedNaturalFiltration F ω start s] =ᵐ[P]
      fun z => realizedCorrectedVectorProcess F ω start s z i *
        conj (realizedCorrectedVectorProcess F ω start s z j) := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let V := realizedCorrectedVectorProcess F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  let _ : IsProbabilityMeasure P := inferInstance
  have hzero := condExp_futureIncrement_mul_conj_previousIncrement_jointNatural_zero
    i j F ω start (r := 0) (s := s) (t := t) zero_le hst
  change P[fun z => D s t z i * conj (D 0 s z j) | N s] =ᵐ[P] 0 at hzero
  dsimp only [D] at hzero
  simp_rw [realizedCorrectedIncrement_zero_left_apply] at hzero
  have hDi2 : MemLp (fun z => D s t z i) 2 P :=
    memLp_realizedCorrectedIncrement_two i F ω start s t
  have hVsjstar : MemLp (fun z => conj (V s z j)) 2 P := by
    change MemLp (star (fun z => V s z j)) 2 P
    exact (memLp_realizedContinuousCorrectedProcess_two j F ω start s).star
  have hcross : Integrable (fun z => D s t z i * conj (V s z j)) P :=
    hDi2.integrable_mul hVsjstar
  have hA : Integrable (fun z => V s z i * conj (V s z j)) P :=
    integrable_realizedCorrectedCoordinate_mul_conj i j F ω start s s
  have hVi : StronglyMeasurable[N s] (fun z => V s z i) :=
    stronglyAdapted_realizedContinuousCorrectedProcess_joint i F ω start s
  have hVj : StronglyMeasurable[N s] (fun z => V s z j) :=
    stronglyAdapted_realizedContinuousCorrectedProcess_joint j F ω start s
  have hVjconj : StronglyMeasurable[N s] (fun z => conj (V s z j)) :=
    Complex.continuous_conj.comp_stronglyMeasurable hVj
  have hself : P[fun z => V s z i * conj (V s z j) | N s] =
      (fun z => V s z i * conj (V s z j)) :=
    condExp_of_stronglyMeasurable (N.le s) (hVi.mul hVjconj) hA
  have hselfAe := Filter.EventuallyEq.of_eq (l := ae P) hself
  have hdecomp : (fun z => V t z i * conj (V s z j)) =ᵐ[P]
      (fun z => D s t z i * conj (V s z j) + V s z i * conj (V s z j)) := by
    filter_upwards with z
    have hvi : V t z i = V s z i + D s t z i := by
      change V t z i = V s z i + (V t z i - V s z i)
      abel
    rw [hvi]
    ring
  have hchange := condExp_congr_ae (m := N s) hdecomp
  have hsum := condExp_add hcross hA (N s)
  change P[fun z => V t z i * conj (V s z j) | N s] =ᵐ[P]
    fun z => V s z i * conj (V s z j)
  filter_upwards [hchange, hsum, hzero, hselfAe] with z hchangez hsumz hzeroz hselfz
  simp only [Pi.zero_apply] at hzeroz
  change P[fun z => D s t z i * conj (V s z j) + V s z i * conj (V s z j) |
    N s] z = P[fun z => D s t z i * conj (V s z j) | N s] z +
      P[fun z => V s z i * conj (V s z j) | N s] z at hsumz
  calc
    _ = P[fun z => D s t z i * conj (V s z j) + V s z i * conj (V s z j) |
        N s] z := hchangez
    _ = P[fun z => D s t z i * conj (V s z j) | N s] z +
        P[fun z => V s z i * conj (V s z j) | N s] z := hsumz
    _ = _ := by rw [hzeroz, hselfz, zero_add]

/-- Earlier-past form of delayed Hermitian conditioning.  Both sides are
conditional expectations; the middle path is not claimed measurable at `N_r`. -/
theorem condExp_realizedCorrectedVectorProcess_mul_conj_left_jointNatural_of_le
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[fun z => realizedCorrectedVectorProcess F ω start t z i *
      conj (realizedCorrectedVectorProcess F ω start s z j) |
      jointCorrectedNaturalFiltration F ω start r] =ᵐ[P]
      P[fun z => realizedCorrectedVectorProcess F ω start s z i *
        conj (realizedCorrectedVectorProcess F ω start s z j) |
        jointCorrectedNaturalFiltration F ω start r] := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let V := realizedCorrectedVectorProcess F ω start
  let _ : IsProbabilityMeasure P := inferInstance
  have hmNs : N s ≤ (inferInstance : MeasurableSpace QuenchedSpace) := N.le s
  let _ : IsFiniteMeasure (P.trim hmNs) := isFiniteMeasure_trim hmNs
  let _ : SigmaFinite (P.trim hmNs) := inferInstance
  have htower := condExp_condExp_of_le (μ := P) (m₀ := inferInstance)
    (m₁ := N r) (m₂ := N s)
    (f := fun z => V t z i * conj (V s z j)) (N.mono hrs) hmNs
  have hmid := condExp_realizedCorrectedVectorProcess_mul_conj_left_jointNatural
    i j F ω start hst
  change P[fun z => V t z i * conj (V s z j) | N s] =ᵐ[P]
    fun z => V s z i * conj (V s z j) at hmid
  have hcongr := condExp_congr_ae (m := N r) hmid
  change P[fun z => V t z i * conj (V s z j) | N r] =ᵐ[P]
    P[fun z => V s z i * conj (V s z j) | N r]
  exact htower.symm.trans hcongr

/-- **Three-time conditional Hermitian covariance on the literal path.**  For
`r ≤ s ≤ t`, the future block `[s,t]` contributes zero, while the same-block
mixed increment `[r,s]` is retained in full. -/
theorem condExp_realizedCorrectedVectorProcess_mul_conj_left_eq_sameBlock_jointNatural
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[fun z => realizedCorrectedVectorProcess F ω start t z i *
      conj (realizedCorrectedVectorProcess F ω start s z j) |
      jointCorrectedNaturalFiltration F ω start r] =ᵐ[P]
      fun z => realizedCorrectedVectorProcess F ω start r z i *
        conj (realizedCorrectedVectorProcess F ω start r z j) +
        P[fun z => realizedCorrectedVectorIncrement F ω start r s z i *
          conj (realizedCorrectedVectorIncrement F ω start r s z j) |
          jointCorrectedNaturalFiltration F ω start r] z := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let V := realizedCorrectedVectorProcess F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  have hdelayed := condExp_realizedCorrectedVectorProcess_mul_conj_left_jointNatural_of_le
    i j F ω start hrs hst
  have hblock := condExp_realizedCorrectedHermitianSecondMoment_jointNatural
    i j F ω start hrs
  change P[fun z => V t z i * conj (V s z j) | N r] =ᵐ[P]
    P[fun z => V s z i * conj (V s z j) | N r] at hdelayed
  change P[fun z => V s z i * conj (V s z j) | N r] =ᵐ[P]
    fun z => V r z i * conj (V r z j) +
      P[fun z => D r s z i * conj (D r s z j) | N r] z at hblock
  change P[fun z => V t z i * conj (V s z j) | N r] =ᵐ[P]
    fun z => V r z i * conj (V r z j) +
      P[fun z => D r s z i * conj (D r s z j) | N r] z
  filter_upwards [hdelayed, hblock] with z hdelayedz hblockz
  exact hdelayedz.trans hblockz

private lemma condExp_inv_mul_pair
    {μ : Measure QuenchedSpace} (m : MeasurableSpace QuenchedSpace)
    (a : ℝ) (X Y : QuenchedSpace → ℂ) :
    μ[fun z => ((a : ℂ)⁻¹ * X z) * conj ((a : ℂ)⁻¹ * Y z) | m] =ᵐ[μ]
      fun z => (a : ℂ)⁻¹ ^ 2 * μ[fun z => X z * conj (Y z) | m] z := by
  have hfun : (fun z => ((a : ℂ)⁻¹ * X z) * conj ((a : ℂ)⁻¹ * Y z)) =
      (a : ℂ)⁻¹ ^ 2 • (fun z => X z * conj (Y z)) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, Complex.conj_ofReal]
    ring
  rw [hfun]
  filter_upwards [condExp_smul ((a : ℂ)⁻¹ ^ 2) (fun z => X z * conj (Y z)) m]
    with z hz
  simpa only [Pi.smul_apply, smul_eq_mul] using hz

/-- Inverse-square normalization of the full three-time conditional identity.
The same-block off-diagonal conditional bracket is normalized, not discarded. -/
theorem condExp_inv_mul_realizedCorrectedVectorProcess_mul_conj_left_eq_sameBlock_jointNatural
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[fun z => ((a : ℂ)⁻¹ * realizedCorrectedVectorProcess F ω start t z i) *
      conj ((a : ℂ)⁻¹ * realizedCorrectedVectorProcess F ω start s z j) |
      jointCorrectedNaturalFiltration F ω start r] =ᵐ[P]
      fun z => ((a : ℂ)⁻¹ * realizedCorrectedVectorProcess F ω start r z i) *
        conj ((a : ℂ)⁻¹ * realizedCorrectedVectorProcess F ω start r z j) +
        P[fun z => ((a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start r s z i) *
          conj ((a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start r s z j) |
          jointCorrectedNaturalFiltration F ω start r] z := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let V := realizedCorrectedVectorProcess F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  have hmain := condExp_realizedCorrectedVectorProcess_mul_conj_left_eq_sameBlock_jointNatural
    i j F ω start hrs hst
  have hleft := condExp_inv_mul_pair (μ := P) (N r) a
    (fun z => V t z i) (fun z => V s z j)
  have hD := condExp_inv_mul_pair (μ := P) (N r) a
    (fun z => D r s z i) (fun z => D r s z j)
  change P[fun z => V t z i * conj (V s z j) | N r] =ᵐ[P]
    fun z => V r z i * conj (V r z j) +
      P[fun z => D r s z i * conj (D r s z j) | N r] z at hmain
  change P[fun z => ((a : ℂ)⁻¹ * V t z i) * conj ((a : ℂ)⁻¹ * V s z j) |
    N r] =ᵐ[P] fun z => ((a : ℂ)⁻¹ * V r z i) * conj ((a : ℂ)⁻¹ * V r z j) +
      P[fun z => ((a : ℂ)⁻¹ * D r s z i) * conj ((a : ℂ)⁻¹ * D r s z j) | N r] z
  filter_upwards [hmain, hleft, hD] with z hmainz hleftz hDz
  calc
    _ = (a : ℂ)⁻¹ ^ 2 * P[fun z => V t z i * conj (V s z j) | N r] z := hleftz
    _ = (a : ℂ)⁻¹ ^ 2 * (V r z i * conj (V r z j) +
        P[fun z => D r s z i * conj (D r s z j) | N r] z) := by rw [hmainz]
    _ = _ := by
      rw [hDz]
      simp only [map_mul, map_inv₀, Complex.conj_ofReal]
      ring

/-- Integrated delayed covariance at the middle time.  This is the global
second-moment statement underlying `qcov`, expressed on the corrected path;
it does not assert that either matrix entry has a normalized limit. -/
theorem integral_realizedCorrectedVectorProcess_mul_conj_left_eq_middle
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ z, realizedCorrectedVectorProcess F ω start t z i *
      conj (realizedCorrectedVectorProcess F ω start s z j)
      ∂independentQuenchedLaw ω start) =
    ∫ z, realizedCorrectedVectorProcess F ω start s z i *
      conj (realizedCorrectedVectorProcess F ω start s z j)
      ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let V := realizedCorrectedVectorProcess F ω start
  let _ : IsProbabilityMeasure P := inferInstance
  have hmNs : N s ≤ (inferInstance : MeasurableSpace QuenchedSpace) := N.le s
  let _ : IsFiniteMeasure (P.trim hmNs) := isFiniteMeasure_trim hmNs
  let _ : SigmaFinite (P.trim hmNs) := inferInstance
  have hcond := condExp_realizedCorrectedVectorProcess_mul_conj_left_jointNatural
    i j F ω start hst
  have hint := integral_condExp (μ := P) (m := N s)
    (f := fun z => V t z i * conj (V s z j)) hmNs
  change (∫ z, V t z i * conj (V s z j) ∂P) = ∫ z, V s z i * conj (V s z j) ∂P
  calc
    _ = ∫ z, P[fun z => V t z i * conj (V s z j) | N s] z ∂P := hint.symm
    _ = _ := integral_congr_ae hcond

/-- Integrated three-time covariance coalescing.  Only the already elapsed
same-block increment contributes to the mixed two-time entry; its arbitrary
off-diagonal value is explicitly the right-hand covariance entry. -/
theorem integral_realizedCorrectedVectorProcess_mul_conj_left_eq_sameBlock
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    (∫ z, realizedCorrectedVectorProcess F ω start t z i *
      conj (realizedCorrectedVectorProcess F ω start s z j)
      ∂independentQuenchedLaw ω start) =
    (∫ z, realizedCorrectedVectorProcess F ω start r z i *
      conj (realizedCorrectedVectorProcess F ω start r z j)
      ∂independentQuenchedLaw ω start) +
      realizedCorrectedIncrementCovariance i j F ω start r s := by
  let P := independentQuenchedLaw ω start
  let V := realizedCorrectedVectorProcess F ω start
  have hmiddle := integral_realizedCorrectedVectorProcess_mul_conj_left_eq_middle
    i j F ω start hst
  have hblock := integral_realizedCorrectedHermitianSecondMoment_eq_add_increment
    i j F ω start hrs
  change (∫ z, V t z i * conj (V s z j) ∂P) =
    (∫ z, V r z i * conj (V r z j) ∂P) +
      realizedCorrectedIncrementCovariance i j F ω start r s
  change (∫ z, V t z i * conj (V s z j) ∂P) =
    ∫ z, V s z i * conj (V s z j) ∂P at hmiddle
  change (∫ z, V s z i * conj (V s z j) ∂P) =
    (∫ z, V r z i * conj (V r z j) ∂P) +
      ∫ z, realizedCorrectedVectorIncrement F ω start r s z i *
        conj (realizedCorrectedVectorIncrement F ω start r s z j) ∂P at hblock
  rw [hmiddle, hblock]
  rfl

/-- **Predictable occupation on an earlier joint natural past.**  At positive
`t` and every `r ≤ t`, current physical occupation has conditional mean one
half the conditional outgoing density.  Neither density nor occupation is
asserted to be natural-past measurable at `r`; both conditional expectations
remain visible. -/
theorem condExp_currentJumpPhysicalBracketOccupation_jointNatural_of_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r t : ℝ≥0} (hrt : r ≤ t) (ht : 0 < t) :
    let P := independentQuenchedLaw ω start
    P[currentJumpPhysicalBracketOccupation i F ω start t |
      jointCorrectedNaturalFiltration F ω start r] =ᵐ[P]
      fun z => (1 / 2 : ℝ) *
        P[realizedPhysicalJumpBracketDensity i F ω start t |
          jointCorrectedNaturalFiltration F ω start r] z := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let U := currentJumpPhysicalBracketOccupation i F ω start t
  let B := realizedPhysicalJumpBracketDensity i F ω start t
  let _ : IsProbabilityMeasure P := inferInstance
  have hmNt : N t ≤ (inferInstance : MeasurableSpace QuenchedSpace) := N.le t
  let _ : IsFiniteMeasure (P.trim hmNt) := isFiniteMeasure_trim hmNt
  let _ : SigmaFinite (P.trim hmNt) := inferInstance
  have htowerU := condExp_condExp_of_le (μ := P) (m₀ := inferInstance)
    (m₁ := N r) (m₂ := N t) (f := U) (N.mono hrt) hmNt
  have htowerB := condExp_condExp_of_le (μ := P) (m₀ := inferInstance)
    (m₁ := N r) (m₂ := N t) (f := B) (N.mono hrt) hmNt
  have hsame := condExp_currentJumpPhysicalBracketOccupation_jointNatural
    i F ω start ht
  change P[U | N t] =ᵐ[P] fun z => (1 / 2 : ℝ) * P[B | N t] z at hsame
  have hcongr := condExp_congr_ae (m := N r) hsame
  have hscale := condExp_smul (1 / 2 : ℝ) (P[B | N t]) (N r) (μ := P)
  change P[fun z => (1 / 2 : ℝ) * P[B | N t] z | N r] =ᵐ[P]
    fun z => (1 / 2 : ℝ) * P[P[B | N t] | N r] z at hscale
  change P[U | N r] =ᵐ[P] fun z => (1 / 2 : ℝ) * P[B | N r] z
  filter_upwards [htowerU, htowerB, hcongr, hscale] with z hUz hBz hcongz hscalez
  calc
    P[U | N r] z = P[P[U | N t] | N r] z := hUz.symm
    _ = P[fun z => (1 / 2 : ℝ) * P[B | N t] z | N r] z := hcongz
    _ = (1 / 2 : ℝ) * P[P[B | N t] | N r] z := hscalez
    _ = (1 / 2 : ℝ) * P[B | N r] z := by rw [hBz]

end

end SquareIce.FullPlaneWalk.JointNormalizedCovariation
