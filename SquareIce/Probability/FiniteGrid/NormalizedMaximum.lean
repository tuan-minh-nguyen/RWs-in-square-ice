import SquareIce.Probability.Martingale.JointCorrectedNaturalMartingale
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Finite-grid maximal control for the corrected vector path

Doob's weak maximal inequality, applied to the squared norm of an `L²` vector
martingale, gives a terminal-second-moment bound for the probability of a
large finite-prefix maximum.  We then restrict the actual two-axis corrected
natural-filtration martingale to an equally spaced real-time grid.

This is only a finite-grid maximal estimate.  It does not take the supremum
over all times in an interval, identify a physical quadratic variation, prove
corrector removal, or establish J1 tightness.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.FiniteGridMaximal

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

/-- Conditional Jensen makes the squared norm of an `L²` vector martingale a
nonnegative real submartingale.  No real order or coordinate independence is
needed on the vector space. -/
theorem submartingale_norm_sq_of_martingale
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝒢 : Filtration ℕ m0} {f : ℕ → Ω → E}
    (hf : Martingale f 𝒢 μ)
    (hsq : ∀ n, Integrable (fun ω => ‖f n ω‖ ^ 2) μ) :
    Submartingale (fun n ω => ‖f n ω‖ ^ 2) 𝒢 μ := by
  refine ⟨fun n => ?_, ?_, hsq⟩
  · exact ((hf.stronglyMeasurable n).norm.measurable.pow_const 2).stronglyMeasurable
  · intro i j hij
    have hjensen : (fun ω => ‖(μ[f j | 𝒢 i]) ω‖ ^ (2 : ℝ)) ≤ᵐ[μ]
        μ[fun ω => ‖f j ω‖ ^ (2 : ℝ) | 𝒢 i] :=
      Integrable.norm_condExp_rpow_le (p := (2 : ℝ)) (by norm_num)
        (by simpa only [Real.rpow_ofNat] using hsq j)
    filter_upwards [hf.condExp_ae_eq hij, hjensen] with ω hmart hj
    simp only [Real.rpow_ofNat] at hj
    rw [← hmart]
    exact hj

/-- Real-valued Doob maximal bound for the squared norm on the finite prefix
`0, ..., n`.  The denominator is the literal threshold, and the numerator is
the terminal second moment rather than a sum of coordinate moments. -/
theorem measureReal_max_norm_sq_le
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝒢 : Filtration ℕ m0} {f : ℕ → Ω → E}
    (hf : Martingale f 𝒢 μ)
    (hsq : ∀ n, Integrable (fun z => ‖f n z‖ ^ 2) μ)
    (n : ℕ) (ε : ℝ≥0) (hε : 0 < ε) :
    μ.real {z | (ε : ℝ) ≤ (Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one (fun k => ‖f k z‖ ^ 2)} ≤
      (∫ z, ‖f n z‖ ^ 2 ∂μ) / (ε : ℝ) := by
  let A : Set Ω := {z | (ε : ℝ) ≤ (Finset.range (n + 1)).sup'
    Finset.nonempty_range_add_one (fun k => ‖f k z‖ ^ 2)}
  have hsub := submartingale_norm_sq_of_martingale hf hsq
  have hmax := maximal_ineq hsub (fun n z => sq_nonneg ‖f n z‖) (ε := ε) n
  have hset : (∫ z in A, ‖f n z‖ ^ 2 ∂μ) ≤ ∫ z, ‖f n z‖ ^ 2 ∂μ :=
    setIntegral_le_integral (hsq n) (ae_of_all _ (fun z => sq_nonneg ‖f n z‖))
  have hbound : (ε : ℝ≥0∞) * μ A ≤ ENNReal.ofReal (∫ z, ‖f n z‖ ^ 2 ∂μ) :=
    hmax.trans (ENNReal.ofReal_le_ofReal hset)
  have htop : (ε : ℝ≥0∞) * μ A ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ A)
  have hreal := (ENNReal.toReal_le_toReal htop ENNReal.ofReal_ne_top).2 hbound
  have hI0 : 0 ≤ ∫ z, ‖f n z‖ ^ 2 ∂μ :=
    integral_nonneg (fun z => sq_nonneg ‖f n z‖)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hI0,
    ← measureReal_def] at hreal
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  apply (le_div_iff₀ hεR).2
  simpa only [mul_comm] using hreal

/-- The filtration obtained by sampling a nonnegatively indexed filtration
along a monotone deterministic time sequence. -/
def timeGridFiltration
    {Ω : Type*} {m0 : MeasurableSpace Ω} (τ : ℕ → ℝ≥0) (hτ : Monotone τ)
    (𝒢 : Filtration ℝ≥0 m0) : Filtration ℕ m0 where
  seq k := 𝒢 (τ k)
  mono' _ _ hij := 𝒢.mono (hτ hij)
  le' k := 𝒢.le (τ k)

/-- A martingale remains a martingale after deterministic time discretization. -/
theorem martingale_timeGrid
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {𝒢 : Filtration ℝ≥0 m0} {f : ℝ≥0 → Ω → E}
    (hf : Martingale f 𝒢 μ) :
    Martingale (fun k z => f (τ k) z) (timeGridFiltration τ hτ 𝒢) μ := by
  refine ⟨fun k => hf.stronglyAdapted (τ k), fun i j hij => ?_⟩
  exact hf.condExp_ae_eq (hτ hij)

/-- The equally spaced grid starting at `s`; its `N`-th point is `s + N*δ`. -/
def correctedGridTime (s δ : ℝ≥0) (k : ℕ) : ℝ≥0 := s + (k : ℝ≥0) * δ

lemma monotone_correctedGridTime (s δ : ℝ≥0) : Monotone (correctedGridTime s δ) := by
  intro i j hij
  unfold correctedGridTime
  gcongr

/-- The joint natural filtration sampled at an equally spaced grid. -/
def correctedGridFiltration
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    Filtration ℕ (inferInstance : MeasurableSpace QuenchedSpace) :=
  timeGridFiltration (correctedGridTime s δ) (monotone_correctedGridTime s δ)
    (jointCorrectedNaturalFiltration F ω start)

/-- The literal vector corrected-path increment on a finite equally spaced
window.  At grid point zero it is identically zero. -/
noncomputable def correctedVectorWindowGrid
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s δ : ℝ≥0)
    (k : ℕ) (z : QuenchedSpace) : EuclideanSpace ℂ Axis :=
  realizedCorrectedVectorIncrement F ω start s (correctedGridTime s δ k) z

@[simp] lemma correctedVectorWindowGrid_zero
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s δ : ℝ≥0)
    (z : QuenchedSpace) :
    correctedVectorWindowGrid F ω start s δ 0 z = 0 := by
  simp [correctedVectorWindowGrid, realizedCorrectedVectorIncrement,
    correctedGridTime]

/-- The full vector increment inherits `L²` integrability coordinatewise. -/
theorem memLp_realizedCorrectedVectorIncrement_two
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s t : ℝ≥0) :
    MemLp (realizedCorrectedVectorIncrement F ω start s t) 2
      (independentQuenchedLaw ω start) := by
  apply MemLp.of_eval_piLp
  intro i
  exact memLp_realizedCorrectedIncrement_two i F ω start s t

lemma integrable_norm_sq_realizedCorrectedVectorIncrement
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s t : ℝ≥0) :
    Integrable (fun z => ‖realizedCorrectedVectorIncrement F ω start s t z‖ ^ 2)
      (independentQuenchedLaw ω start) := by
  exact (memLp_realizedCorrectedVectorIncrement_two F ω start s t).integrable_norm_pow
    (by norm_num)

/-- The actual windowed vector increment is a martingale on its sampled joint
natural filtration.  The random initial value is proved strongly measurable
for every later sampled past, so its conditional expectation is itself. -/
theorem martingale_correctedVectorWindowGrid
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    Martingale (correctedVectorWindowGrid F ω start s δ)
      (correctedGridFiltration F ω start s δ) (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let N := correctedGridFiltration F ω start s δ
  let V := realizedCorrectedVectorProcess F ω start
  have hV : Martingale (fun k z => V (correctedGridTime s δ k) z) N P :=
    martingale_timeGrid (monotone_correctedGridTime s δ)
      (martingale_realizedCorrectedVectorProcess_jointNatural F ω start)
  have hstrong (k : ℕ) : StronglyMeasurable[N k] (V s) := by
    have hle : jointCorrectedNaturalFiltration F ω start s ≤ N k := by
      change jointCorrectedNaturalFiltration F ω start s ≤
        jointCorrectedNaturalFiltration F ω start (correctedGridTime s δ k)
      apply (jointCorrectedNaturalFiltration F ω start).mono
      simp [correctedGridTime]
    exact (stronglyAdapted_realizedCorrectedVectorProcess_joint F ω start s).mono hle
  have hInt : Integrable (V s) P :=
    (memLp_realizedCorrectedVectorProcess_two F ω start s).integrable one_le_two
  have hbase : Martingale (fun _k z => V s z) N P := by
    refine ⟨hstrong, fun i j _hij => ?_⟩
    exact Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (N.le i) (hstrong i) hInt)
  change Martingale (fun k z => V (correctedGridTime s δ k) z - V s z) N P
  exact hV.sub hbase

/-- Largest squared Euclidean window increment on the grid `0, ..., N`. -/
noncomputable def correctedVectorWindowMaxSq
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s δ : ℝ≥0)
    (N : ℕ) (z : QuenchedSpace) : ℝ :=
  (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    (fun k => ‖correctedVectorWindowGrid F ω start s δ k z‖ ^ 2)

lemma measurable_realizedCorrectedVectorIncrement
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s t : ℝ≥0) :
    Measurable (realizedCorrectedVectorIncrement F ω start s t) := by
  exact (measurable_realizedCorrectedVectorProcess F ω start t).sub
    (measurable_realizedCorrectedVectorProcess F ω start s)

lemma measurable_correctedVectorWindowMaxSq
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s δ : ℝ≥0) (N : ℕ) :
    Measurable (correctedVectorWindowMaxSq F ω start s δ N) := by
  unfold correctedVectorWindowMaxSq
  apply measurable_range_sup''
  intro k _hk
  exact (measurable_realizedCorrectedVectorIncrement F ω start s
    (correctedGridTime s δ k)).norm.pow_const 2

lemma correctedVectorWindowMaxSq_nonneg
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s δ : ℝ≥0)
    (N : ℕ) (z : QuenchedSpace) :
    0 ≤ correctedVectorWindowMaxSq F ω start s δ N z := by
  unfold correctedVectorWindowMaxSq
  exact (sq_nonneg ‖correctedVectorWindowGrid F ω start s δ 0 z‖).trans
    (Finset.le_sup' (fun k => ‖correctedVectorWindowGrid F ω start s δ k z‖ ^ 2)
      (Finset.mem_range.mpr (Nat.succ_pos N)))

/-- **Actual finite-window maximal-increment estimate.**  The probability that
the squared corrected vector increment reaches `ε` on any of the `N+1` grid
points is bounded by its terminal second moment divided by `ε`. -/
theorem measureReal_correctedVectorWindowMaxSq_le
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s δ : ℝ≥0)
    (N : ℕ) (ε : ℝ≥0) (hε : 0 < ε) :
    (independentQuenchedLaw ω start).real {z | (ε : ℝ) ≤
      correctedVectorWindowMaxSq F ω start s δ N z} ≤
      (∫ z, ‖realizedCorrectedVectorIncrement F ω start s
        (correctedGridTime s δ N) z‖ ^ 2 ∂independentQuenchedLaw ω start) / (ε : ℝ) := by
  exact measureReal_max_norm_sq_le (martingale_correctedVectorWindowGrid F ω start s δ)
    (fun k => integrable_norm_sq_realizedCorrectedVectorIncrement F ω start s
      (correctedGridTime s δ k)) N ε hε

/-- Faithful amplitude normalization: dividing the squared vector increment by
`a²` corresponds to dividing the path amplitude by `a`.  The estimate is
uniform in the grid and uses no independence between the two axes. -/
theorem measureReal_normalizedCorrectedVectorWindowMaxSq_le
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s δ : ℝ≥0)
    (N : ℕ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    (independentQuenchedLaw ω start).real {z | ε ≤
      correctedVectorWindowMaxSq F ω start s δ N z / a ^ 2} ≤
      (∫ z, ‖realizedCorrectedVectorIncrement F ω start s
        (correctedGridTime s δ N) z‖ ^ 2 ∂independentQuenchedLaw ω start) / (ε * a ^ 2) := by
  let ε' : ℝ≥0 := ⟨ε * a ^ 2, mul_nonneg hε.le (sq_nonneg a)⟩
  have hε' : 0 < ε' := by
    exact mul_pos hε (sq_pos_of_pos ha)
  have hmain := measureReal_correctedVectorWindowMaxSq_le F ω start s δ N ε' hε'
  have hset : {z | (ε' : ℝ) ≤ correctedVectorWindowMaxSq F ω start s δ N z} =
      {z | ε ≤ correctedVectorWindowMaxSq F ω start s δ N z / a ^ 2} := by
    ext z
    exact (le_div_iff₀ (sq_pos_of_pos ha)).symm
  rw [← hset]
  exact hmain

/-- A terminal normalized second-moment bound `K` gives the standard
mesh-independent `K / ε` maximal-increment tail bound on every finite grid. -/
theorem measureReal_normalizedCorrectedVectorWindowMaxSq_le_of_secondMoment_le
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s δ : ℝ≥0)
    (N : ℕ) {a ε K : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hK : (∫ z, ‖realizedCorrectedVectorIncrement F ω start s
      (correctedGridTime s δ N) z‖ ^ 2 ∂independentQuenchedLaw ω start) / a ^ 2 ≤ K) :
    (independentQuenchedLaw ω start).real {z | ε ≤
      correctedVectorWindowMaxSq F ω start s δ N z / a ^ 2} ≤ K / ε := by
  let I := ∫ z, ‖realizedCorrectedVectorIncrement F ω start s
    (correctedGridTime s δ N) z‖ ^ 2 ∂independentQuenchedLaw ω start
  calc
    (independentQuenchedLaw ω start).real {z | ε ≤
      correctedVectorWindowMaxSq F ω start s δ N z / a ^ 2} ≤ I / (ε * a ^ 2) :=
        measureReal_normalizedCorrectedVectorWindowMaxSq_le F ω start s δ N ha hε
    _ = (I / a ^ 2) / ε := by
      field_simp [ne_of_gt ha, ne_of_gt hε]
    _ ≤ K / ε := div_le_div_of_nonneg_right hK hε.le

end

end SquareIce.FullPlaneWalk.FiniteGridMaximal
