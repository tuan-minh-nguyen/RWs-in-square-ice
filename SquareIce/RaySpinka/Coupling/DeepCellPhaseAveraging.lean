import SquareIce.RaySpinka.Coupling.TranslatedLocalMixing

set_option warningAsError true
set_option autoImplicit false

/-!
# General deep-cell phases and their uniform finite averages

The centred deep-cell condition is characterized coordinatewise by an open
residual interval. Explicit phases in that interval give a uniform positive
phase density with a nonzero local-mixing separation. No averaged law is
identified with a large-diamond limit or with one of the two M7 marginals.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.RaySpinka.QuadReflectedAlternating
open SquareIce.RaySpinka.QuadMaxEntropy
open SquareIce.RaySpinka.TranslatedLocalMixing

noncomputable section

/-- One signed coordinate of the centred deep-cell condition. -/
def AxisDeepGood (M n : ℕ) (i a : ℤ) (s : Bool) : Prop :=
  ∀ x : ℤ, -(n : ℤ) ≤ x → x ≤ (n : ℤ) →
    ((if s then -x else x) + a) / (M : ℤ) = i ∧
    0 < reflectedIndex (M : ℤ) ((if s then -x else x) + a) ∧
    reflectedIndex (M : ℤ) ((if s then -x else x) + a) < (M : ℤ)

/-- Strict reflection at a point is equivalent to strictness of its ordinary
Euclidean remainder. -/
lemma emod_strict_of_reflectedIndex_strict {M : ℕ} (hM : 0 < M) {x : ℤ}
    (hlo : 0 < reflectedIndex (M : ℤ) x)
    (hhi : reflectedIndex (M : ℤ) x < (M : ℤ)) :
    0 < x % (M : ℤ) ∧ x % (M : ℤ) < (M : ℤ) := by
  have hMZ : 0 < (M : ℤ) := by exact_mod_cast hM
  have hr0 := Int.emod_nonneg x (ne_of_gt hMZ)
  have hrM := Int.emod_lt_of_pos x hMZ
  unfold reflectedIndex at hlo hhi
  by_cases h : (x / (M : ℤ)) % 2 = 0
  · simp only [h, if_pos] at hlo hhi
    omega
  · simp only [h] at hlo hhi
    omega

/-- The residual interval is sufficient, with the same quotient and remainder
calculation for either orientation sign. -/
lemma axisDeepGood_of_residual {M n : ℕ} (hM : 2 * n + 2 ≤ M)
    (i a : ℤ) (s : Bool)
    (hlo : (n : ℤ) + 1 ≤ a - i * (M : ℤ))
    (hhi : a - i * (M : ℤ) ≤ (M : ℤ) - (n : ℤ) - 1) :
    AxisDeepGood M n i a s := by
  have hMZ : 0 < (M : ℤ) := by exact_mod_cast (by omega : 0 < M)
  intro x hx0 hxn
  let z := (if s then -x else x) + a
  let r := z - i * (M : ℤ)
  have hz : z = r + (M : ℤ) * i := by
    dsimp [r]
    ring
  have hr0 : 0 ≤ r := by
    dsimp [r, z]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hrM : r < (M : ℤ) := by
    dsimp [r, z]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hrpos : 0 < r := by
    dsimp [r, z]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hdiv := (Int.ediv_emod_unique hMZ).2 ⟨hz.symm, hr0, hrM⟩
  refine ⟨hdiv.1, ?_, ?_⟩
  · unfold reflectedIndex
    rw [hdiv.1, hdiv.2]
    split <;> omega
  · unfold reflectedIndex
    rw [hdiv.1, hdiv.2]
    split <;> omega

/-- Conversely, the two endpoints of the signed interval force exactly the
same residual bounds. -/
lemma residual_of_axisDeepGood {M n : ℕ} (hM : 0 < M)
    (i a : ℤ) (s : Bool) (hg : AxisDeepGood M n i a s) :
    (n : ℤ) + 1 ≤ a - i * (M : ℤ) ∧
      a - i * (M : ℤ) ≤ (M : ℤ) - (n : ℤ) - 1 := by
  have hpos := hg (n : ℤ) (by omega) (by omega)
  have hneg := hg (-(n : ℤ)) (by omega) (by omega)
  have hpdiv := hpos.1
  have hndiv := hneg.1
  have hprem := emod_strict_of_reflectedIndex_strict (by omega) hpos.2.1 hpos.2.2
  have hnrem := emod_strict_of_reflectedIndex_strict (by omega) hneg.2.1 hneg.2.2
  have hpid : ((if s then -(n : ℤ) else (n : ℤ)) + a) % (M : ℤ) =
      (if s then -(n : ℤ) else (n : ℤ)) + a - i * (M : ℤ) := by
    have h := Int.emod_add_mul_ediv
      ((if s then -(n : ℤ) else (n : ℤ)) + a) (M : ℤ)
    rw [hpdiv] at h
    linarith
  have hnid : ((if s then -(-(n : ℤ)) else (-(n : ℤ))) + a) % (M : ℤ) =
      (if s then -(-(n : ℤ)) else (-(n : ℤ))) + a - i * (M : ℤ) := by
    have h := Int.emod_add_mul_ediv
      ((if s then -(-(n : ℤ)) else (-(n : ℤ))) + a) (M : ℤ)
    rw [hndiv] at h
    linarith
  rw [hpid] at hprem
  rw [hnid] at hnrem
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_neg] at hprem hnrem <;> omega

/-- Exact quotient/remainder characterization of one deep axis. -/
lemma axisDeepGood_iff_residual {M n : ℕ} (hM : 2 * n + 2 ≤ M)
    (i a : ℤ) (s : Bool) :
    AxisDeepGood M n i a s ↔
      (n : ℤ) + 1 ≤ a - i * (M : ℤ) ∧
        a - i * (M : ℤ) ≤ (M : ℤ) - (n : ℤ) - 1 :=
  ⟨residual_of_axisDeepGood (by omega) i a s,
    fun h => axisDeepGood_of_residual hM i a s h.1 h.2⟩

/-- `DeepCellGood` is exactly the product of its two axis conditions. -/
lemma deepCellGood_iff_axis (M n : ℕ) (i j : ℤ) (p : Vertex (2 * M)) :
    DeepCellGood M n i j p ↔
      AxisDeepGood M n i (phasePoint p).1 (cellSign i) ∧
      AxisDeepGood M n j (phasePoint p).2 (cellSign j) := by
  constructor
  · intro hg
    constructor <;> intro x hx0 hxn
    · have h := hg ⟨(x, x), by
            simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
              Prod.snd_zero, zero_sub, zero_add]
            exact ⟨⟨hx0, hxn⟩, ⟨hx0, hxn⟩⟩⟩
      simp [axisSignPoint] at h
      exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
    · have h := hg ⟨(x, x), by
            simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
              Prod.snd_zero, zero_sub, zero_add]
            exact ⟨⟨hx0, hxn⟩, ⟨hx0, hxn⟩⟩⟩
      simp [axisSignPoint] at h
      exact ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · rintro ⟨hxi, hyj⟩ v
    have hv := v.2
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
      Prod.snd_zero, zero_sub, zero_add] at hv
    have hx := hxi v.1.1 hv.1.1 hv.1.2
    have hy := hyj v.1.2 hv.2.1 hv.2.2
    exact ⟨hx.1, hy.1, hx.2.1, hx.2.2, hy.2.1, hy.2.2⟩

/-- Exact residual characterization of `DeepCellGood`. -/
lemma deepCellGood_iff_residual {M n : ℕ} (hM : 2 * n + 2 ≤ M)
    (i j : ℤ) (p : Vertex (2 * M)) :
    DeepCellGood M n i j p ↔
      ((n : ℤ) + 1 ≤ (phasePoint p).1 - i * (M : ℤ) ∧
        (phasePoint p).1 - i * (M : ℤ) ≤ (M : ℤ) - (n : ℤ) - 1) ∧
      ((n : ℤ) + 1 ≤ (phasePoint p).2 - j * (M : ℤ) ∧
        (phasePoint p).2 - j * (M : ℤ) ≤ (M : ℤ) - (n : ℤ) - 1) := by
  rw [deepCellGood_iff_axis, axisDeepGood_iff_residual hM,
    axisDeepGood_iff_residual hM]

/-- A deep phase is impossible below the strict two-sided residual scale. -/
theorem two_mul_add_two_le_of_deepCellGood {M n : ℕ} (hM : 0 < M)
    (i j : ℤ) (p : Vertex (2 * M)) (hg : DeepCellGood M n i j p) :
    2 * n + 2 ≤ M := by
  have h := (deepCellGood_iff_axis M n i j p).1 hg
  have hx := residual_of_axisDeepGood hM i (phasePoint p).1 (cellSign i) h.1
  exact_mod_cast (show 2 * (n : ℤ) + 2 ≤ (M : ℤ) by omega)

/-- In particular, `M=2n+1` has no deep phase at any cell: the residual
interval is empty, rather than coverage being rescued by a parity convention. -/
theorem not_deepCellGood_of_eq_two_mul_add_one {M n : ℕ}
    (hM : M = 2 * n + 1) (i j : ℤ) (p : Vertex (2 * M)) :
    ¬ DeepCellGood M n i j p := by
  intro hg
  have hscale := two_mul_add_two_le_of_deepCellGood (by omega) i j p hg
  omega

/-- Natural representative of a deep phase offset. -/
def deepOffset (M n : ℕ) (i : Fin 2) (a : Fin (M - 2 * n - 1)) : ℕ :=
  i.val * M + (n + 1) + a.val

lemma deepOffset_lt_two_mul {M n : ℕ} (hM : 2 * n + 2 ≤ M)
    (i : Fin 2) (a : Fin (M - 2 * n - 1)) :
    deepOffset M n i a < 2 * M := by
  have ha := a.isLt
  have hi := i.isLt
  have hiM : i.val * M ≤ M := by
    simpa using Nat.mul_le_mul_right M (by omega : i.val ≤ 1)
  dsimp [deepOffset]
  omega

/-- A phase coordinate with prescribed cell and deep residual. -/
def deepAxisPhase (M n : ℕ) (i : Fin 2) (a : Fin (M - 2 * n - 1)) :
    ZMod (2 * M) := deepOffset M n i a

lemma deepAxisPhase_val {M n : ℕ} (hM : 2 * n + 2 ≤ M)
    (i : Fin 2) (a : Fin (M - 2 * n - 1)) :
    (deepAxisPhase M n i a).val = deepOffset M n i a := by
  exact ZMod.val_natCast_of_lt (deepOffset_lt_two_mul hM i a)

/-- The explicit four-cell family of deep phases. -/
def deepPhaseCandidate (M n : ℕ) :
    ((Fin 2 × Fin 2) × (Fin (M - 2 * n - 1) × Fin (M - 2 * n - 1))) →
      Vertex (2 * M) :=
  fun q => (deepAxisPhase M n q.1.1 q.2.1, deepAxisPhase M n q.1.2 q.2.2)

lemma deepPhaseCandidate_phasePoint_x {M n : ℕ} (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2) (a b : Fin (M - 2 * n - 1)) :
    (phasePoint (deepPhaseCandidate M n ((i, j), (a, b)))).1 =
      (deepOffset M n i a : ℤ) := by
  simp [phasePoint, deepPhaseCandidate, deepAxisPhase_val hM]

lemma deepPhaseCandidate_phasePoint_y {M n : ℕ} (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2) (a b : Fin (M - 2 * n - 1)) :
    (phasePoint (deepPhaseCandidate M n ((i, j), (a, b)))).2 =
      (deepOffset M n j b : ℤ) := by
  simp [phasePoint, deepPhaseCandidate, deepAxisPhase_val hM]

/-- Every explicitly indexed phase is deep at its indexed genuine cell. -/
theorem deepPhaseCandidate_deepCellGood {M n : ℕ} (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2) (a b : Fin (M - 2 * n - 1)) :
    DeepCellGood M n (i.val : ℤ) (j.val : ℤ)
      (deepPhaseCandidate M n ((i, j), (a, b))) := by
  apply (deepCellGood_iff_residual hM _ _ _).2
  rw [deepPhaseCandidate_phasePoint_x hM, deepPhaseCandidate_phasePoint_y hM]
  have ha := a.isLt
  have hb := b.isLt
  dsimp [deepOffset]
  constructor <;> constructor <;> ring_nf <;> omega

/-- The residual quotient recovers the cell coordinate. -/
lemma deepOffset_div {M n : ℕ} (hM : 2 * n + 2 ≤ M)
    (i : Fin 2) (a : Fin (M - 2 * n - 1)) :
    deepOffset M n i a / M = i.val := by
  have ha := a.isLt
  have hlt : n + 1 + a.val < M := by omega
  dsimp [deepOffset]
  rw [show i.val * M + (n + 1) + a.val = (n + 1 + a.val) + M * i.val by ac_rfl,
    Nat.add_mul_div_left _ _ (by omega : 0 < M), Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- Different cell/residual indices give different phases. -/
theorem deepPhaseCandidate_injective {M n : ℕ} (hM : 2 * n + 2 ≤ M) :
    Function.Injective (deepPhaseCandidate M n) := by
  intro q r hqr
  have hx := congrArg (fun p : Vertex (2 * M) => p.1.val) hqr
  have hy := congrArg (fun p : Vertex (2 * M) => p.2.val) hqr
  simp only [deepPhaseCandidate, deepAxisPhase_val hM] at hx hy
  have hix : q.1.1.val = r.1.1.val := by
    rw [← deepOffset_div hM q.1.1 q.2.1,
      ← deepOffset_div hM r.1.1 r.2.1, hx]
  have hjy : q.1.2.val = r.1.2.val := by
    rw [← deepOffset_div hM q.1.2 q.2.2,
      ← deepOffset_div hM r.1.2 r.2.2, hy]
  apply Prod.ext
  · apply Prod.ext
    · exact Fin.ext hix
    · exact Fin.ext hjy
  · apply Prod.ext
    · apply Fin.ext
      dsimp [deepOffset] at hx
      rw [hix] at hx
      omega
    · apply Fin.ext
      dsimp [deepOffset] at hy
      rw [hjy] at hy
      omega

/-- The explicit image of all four cells' deep residual indices. -/
def deepPhaseFamily (M n : ℕ) : Finset (Vertex (2 * M)) :=
  Finset.univ.image (deepPhaseCandidate M n)

/-- Its cardinality is exact, not merely a positive-rectangle lower bound. -/
theorem card_deepPhaseFamily {M n : ℕ} (hM : 2 * n + 2 ≤ M) :
    (deepPhaseFamily M n).card = 4 * (M - 2 * n - 1) ^ 2 := by
  classical
  rw [deepPhaseFamily, Finset.card_image_of_injective _ (deepPhaseCandidate_injective hM)]
  simp [Fintype.card_prod, pow_two, Nat.mul_assoc, Nat.mul_comm]

/-- Every member of the explicit family is deep at a genuine cell. -/
theorem deepPhaseFamily_mem_good {M n : ℕ} (hM : 2 * n + 2 ≤ M)
    {p : Vertex (2 * M)} (hp : p ∈ deepPhaseFamily M n) :
    ∃ i j : ℤ, DeepCellGood M n i j p := by
  classical
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
  exact ⟨(q.1.1.val : ℤ), (q.1.2.val : ℤ),
    deepPhaseCandidate_deepCellGood hM q.1.1 q.1.2 q.2.1 q.2.2⟩

/-- The total number of phases on the period-`2M` torus. -/
lemma card_vertex_two_mul (M : ℕ) [NeZero (2 * M)] :
    Fintype.card (Vertex (2 * M)) = (2 * M) ^ 2 := by
  simp only [Fintype.card_prod, ZMod.card, pow_two]

/-- Density of the explicit deep family among all translation phases. -/
def deepPhaseDensity (M n : ℕ) : ℝ :=
  ((deepPhaseFamily M n).card : ℝ) / (((2 * M) ^ 2 : ℕ) : ℝ)

/-- Exact deep-phase density `((M-2n-1)/M)^2`. -/
theorem deepPhaseDensity_eq {M n : ℕ} (hM : 2 * n + 2 ≤ M) :
    deepPhaseDensity M n = (((M - 2 * n - 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 := by
  have hMZ : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  rw [deepPhaseDensity, card_deepPhaseFamily hM]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

/-- The density is at least `1/4` on the scale `M ≥ 4n+2`. -/
theorem one_div_four_le_deepPhaseDensity {M n : ℕ} (hM : 4 * n + 2 ≤ M) :
    (1 / 4 : ℝ) ≤ deepPhaseDensity M n := by
  have hdeep : 2 * n + 2 ≤ M := by omega
  rw [deepPhaseDensity_eq hdeep]
  have hsub : ((M - 2 * n - 1 : ℕ) : ℝ) = (M : ℝ) - 2 * (n : ℝ) - 1 := by
    rw [show M - 2 * n - 1 = M - (2 * n + 1) by omega, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hsub]
  have hMZ : (0 : ℝ) < (M : ℤ) := by exact_mod_cast (by omega : 0 < M)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hbase : (1 / 2 : ℝ) ≤ ((M : ℝ) - 2 * (n : ℝ) - 1) / (M : ℝ) := by
    apply (le_div_iff₀ hMR).2
    have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hMR' : (4 * (n : ℝ) + 2) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith
  have hnonneg : (0 : ℝ) ≤ ((M : ℝ) - 2 * (n : ℝ) - 1) / (M : ℝ) := by
    positivity
  nlinarith [sq_nonneg (((M : ℝ) - 2 * (n : ℝ) - 1) / (M : ℝ) - 1 / 2)]

/-- Density of the residual phases feeding one fixed-cell pair average. -/
def fixedCellDeepPhaseDensity (M n : ℕ) : ℝ :=
  (((M - 2 * n - 1) ^ 2 : ℕ) : ℝ) / (((2 * M) ^ 2 : ℕ) : ℝ)

/-- The four-cell family has four times the density of each fixed-cell
subfamily used in the ordered-pair average. -/
lemma deepPhaseDensity_eq_four_mul_fixedCell {M n : ℕ} (hM : 2 * n + 2 ≤ M) :
    deepPhaseDensity M n = 4 * fixedCellDeepPhaseDensity M n := by
  rw [deepPhaseDensity, fixedCellDeepPhaseDensity, card_deepPhaseFamily hM]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- Each fixed-cell average consumes at least `1/16` of all phases on the
scale `M ≥ 4n+2`. -/
theorem one_div_sixteen_le_fixedCellDeepPhaseDensity {M n : ℕ}
    (hM : 4 * n + 2 ≤ M) :
    (1 / 16 : ℝ) ≤ fixedCellDeepPhaseDensity M n := by
  have h := one_div_four_le_deepPhaseDensity hM
  rw [deepPhaseDensity_eq_four_mul_fixedCell (by omega)] at h
  linarith

/-- A finite uniform average is bounded by any common pointwise bound. -/
lemma fintypeExpect_le_of_forall {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (C : ℝ) (hf : ∀ x, f x ≤ C) :
    (𝔼 x, f x) ≤ C := by
  rw [Fintype.expect_eq_sum_div_card]
  have hc : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hc).2
  calc
    (∑ x, f x) ≤ ∑ _x : ι, C := Finset.sum_le_sum (fun x _ => hf x)
    _ = C * (Fintype.card ι : ℝ) := by simp [mul_comm]

/-- Expected real event-mass distance for two independent draws from the
explicit deep phases of one genuine cell. -/
def deepPhasePairErrorMean (M N n : ℕ) (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)) : ℝ :=
  𝔼 a : Fin (M - 2 * n - 1) × Fin (M - 2 * n - 1),
    𝔼 b : Fin (M - 2 * n - 1) × Fin (M - 2 * n - 1),
      dist
        ((sourceSignedProbability M N (i.val : ℤ) (j.val : ℤ)
          (deepPhaseCandidate M n ((i, j), a)) : Measure
            (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E)
        ((sourceSignedProbability M N (i.val : ℤ) (j.val : ℤ)
          (deepPhaseCandidate M n ((i, j), b)) : Measure
            (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E)

/-- The exact M7 error survives averaging over all ordered pairs of deep
phases, with no coefficient depending on the number of phases. -/
theorem deepPhasePairErrorMean_le {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) {M N n k : ℕ}
    (hn : 1 ≤ n) (hNk : N ≤ k) (hkn : k ≤ n) (hM : 2 * n + 2 ≤ M)
    (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    deepPhasePairErrorMean M N n i j E ≤ ((N + 1) ^ 2 : ℕ) * ρ (n - k) := by
  let _ : Nonempty (Fin (M - 2 * n - 1)) := ⟨⟨0, by omega⟩⟩
  apply fintypeExpect_le_of_forall
  intro a
  apply fintypeExpect_le_of_forall
  intro b
  exact sourceSignedProbability_dist_real S hn hNk hkn
    (i.val : ℤ) (j.val : ℤ)
    (deepPhaseCandidate M n ((i, j), a)) (deepPhaseCandidate M n ((i, j), b))
    (deepPhaseCandidate_deepCellGood hM i j a.1 a.2)
    (deepPhaseCandidate_deepCellGood hM i j b.1 b.2) E hE

/-- A scalable regime: `n=2k` gives positive density at least `1/4`, while the
averaged four-source/local-mixing error is exactly `(N+1)^2 ρ(k)`. -/
theorem deepPhasePairErrorMean_two_mul {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) {M N k : ℕ}
    (hk : 1 ≤ k) (hNk : N ≤ k) (hM : 8 * k + 2 ≤ M)
    (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    (1 / 4 : ℝ) ≤ deepPhaseDensity M (2 * k) ∧
      deepPhasePairErrorMean M N (2 * k) i j E ≤ ((N + 1) ^ 2 : ℕ) * ρ k := by
  constructor
  · exact one_div_four_le_deepPhaseDensity (by omega : 4 * (2 * k) + 2 ≤ M)
  · have h := deepPhasePairErrorMean_le S (M := M) (N := N) (n := 2 * k) (k := k)
      (by omega) hNk (by omega) (by omega) i j E hE
    simpa only [show 2 * k - k = k by omega] using h

end

end SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase
