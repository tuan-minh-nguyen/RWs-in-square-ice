import SquareIce.Probability.ActualCutArmNonvacuous

/-!
# Dyadic bookkeeping for the literal cut-and-arm counter

This file separates the two genuinely different operands of `cutArmCounter`.
The circuit-cut operand transports unconditionally to any nested annulus.  The
arm operand is treated through the `Nat.findGreatest` witness, so a restriction
of alternating families gives a comparison of the literal maxima, not merely of
threshold events.  No arm restriction and no probability bound is asserted.

The final dyadic corollaries are stated for `actualCutArmK` at integer real
scales.  Thus neither the real floor/ceiling wrapper nor the inward shift by
one in the arm annulus is changed.
-/

open scoped BigOperators ENNReal

namespace SquareIce.ActualCutArmDyadic

open Components ComponentBandBridge InfiniteVolume TorusLimit
open ActualCutArmNonvacuous

/-- Zero of the literal counter means exactly that the cut-certified pair is
present and the alternating arm number vanishes. -/
theorem cutArmCounter_eq_zero_iff {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ} {r R : ℕ} :
    cutArmCounter h seed r R = 0 ↔
      AlternatingCutCircuits h seed r R ∧
        alternatingArmNumber h seed (r + 1) (R - 1) = 0 := by
  classical
  unfold cutArmCounter
  split_ifs with hc
  · simp [hc]
  · simp [hc]

/-- The arm number vanishes on every zero-counter profile. -/
theorem alternatingArmNumber_eq_zero_of_cutArmCounter_eq_zero
    {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ} {r R : ℕ}
    (hzero : cutArmCounter h seed r R = 0) :
    alternatingArmNumber h seed (r + 1) (R - 1) = 0 :=
  (cutArmCounter_eq_zero_iff.mp hzero).2

/-- The separation certificate at radius `R` also separates at every larger
radius.  This is immediate from the existing graph-theoretic definition and
uses no Jordan-interior identification. -/
theorem circuitSeparates_mono_outer {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    {γ : List (ℤ × ℤ)} {R S : ℕ} (hRS : R ≤ S)
    (hsep : CircuitSeparates h seed γ R) : CircuitSeparates h seed γ S := by
  intro z hz
  apply hsep z
  intro hmem
  have hle : z.1 - seed.1 ≤ (R : ℤ) ∧ -(R : ℤ) ≤ z.1 - seed.1 ∧
      z.2 - seed.2 ≤ (R : ℤ) ∧ -(R : ℤ) ≤ z.2 - seed.2 := by
    have hz' := (mem_centeredFaceBox.mp hmem)
    exact ⟨hz'.1.2, hz'.1.1, hz'.2.2, hz'.2.1⟩
  have hR : (R : ℤ) ≤ (S : ℤ) := by exact_mod_cast hRS
  apply hz
  apply mem_centeredFaceBox.mpr
  constructor <;> constructor <;> omega

/-- Containment of the centred face boxes, in the elementary coordinate
characterization already used by the counter. -/
private lemma centeredFaceBox_mono {seed : ℤ × ℤ} {R S : ℕ} (hRS : R ≤ S) :
    centeredFaceBox seed R ⊆ centeredFaceBox seed S := by
  intro z hz
  have hR : (R : ℤ) ≤ (S : ℤ) := by exact_mod_cast hRS
  have hz' := mem_centeredFaceBox.mp hz
  apply mem_centeredFaceBox.mpr
  constructor <;> constructor <;> omega

/-- Circuit annulus containment is monotone when the new annulus contains the
old one. -/
private lemma circuitInAnnulus_mono {seed : ℤ × ℤ} {a b r R : ℕ}
    {γ : List (ℤ × ℤ)} (hra : r ≤ a) (hbR : b ≤ R)
    (hγ : CircuitInAnnulus seed a b γ) : CircuitInAnnulus seed r R γ := by
  apply List.forall_iff_forall_mem.mpr
  intro z hz
  have hz' := List.forall_iff_forall_mem.mp hγ z hz
  exact ⟨centeredFaceBox_mono hbR hz'.1, hra.trans hz'.2⟩

/-- A cut-certified pair in an annulus remains a cut-certified pair in every
containing annulus.  Both the positive and the separating negative circuit are
retained; no replacement by a single outer circuit is made. -/
theorem alternatingCutCircuits_mono {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    {a b r R : ℕ} (hra : r ≤ a) (hbR : b ≤ R)
    (hcut : AlternatingCutCircuits h seed a b) :
    AlternatingCutCircuits h seed r R := by
  obtain ⟨γ, δ, hγann, hδann, hγ, hδ, hdisj, hγsep, hδsep⟩ := hcut
  exact ⟨γ, δ, circuitInAnnulus_mono hra hbR hγann,
    circuitInAnnulus_mono hra hbR hδann, hγ, hδ, hdisj,
    circuitSeparates_mono_outer hbR hγsep,
    circuitSeparates_mono_outer hbR hδsep⟩

/-- The maximum even arm count respects its certified finite-box bound. -/
theorem alternatingArmNumber_le_two_mul_innerBox (h : ℤ × ℤ → ℤ)
    (seed : ℤ × ℤ) (r R : ℕ) :
    alternatingArmNumber h seed r R ≤ 2 * (centeredFaceBox seed r).card := by
  classical
  unfold alternatingArmNumber
  exact Nat.mul_le_mul_left 2 (Nat.findGreatest_le _)

/-- Exact explicit form of the finite-box ceiling. -/
theorem alternatingArmNumber_le_explicit (h : ℤ × ℤ → ℤ)
    (seed : ℤ × ℤ) (r R : ℕ) :
    alternatingArmNumber h seed r R ≤ 2 * (2 * r + 1) ^ 2 := by
  rw [← card_centeredFaceBox]
  exact alternatingArmNumber_le_two_mul_innerBox h seed r R

/-- A volume-only, configuration-independent ceiling for the literal raw
counter.  The cut defect contributes at most one; the other summand is the
arm count in the inward-shifted annulus. -/
theorem cutArmCounter_le_explicit (h : ℤ × ℤ → ℤ)
    (seed : ℤ × ℤ) (r R : ℕ) :
    cutArmCounter h seed r R ≤ max 1 (2 * (2 * (r + 1) + 1) ^ 2) := by
  classical
  unfold cutArmCounter
  apply max_le
  · split_ifs <;> simp
  · exact (alternatingArmNumber_le_explicit h seed (r + 1) (R - 1)).trans
      (Nat.le_max_right _ _)

/-- Comparison of the arm maxima from restriction of alternating families.
The proof realizes the nonzero `Nat.findGreatest`; it does not infer the
maximum comparison from a one-way threshold inclusion. -/
theorem alternatingArmNumber_le_of_restrict {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    {a b r R : ℕ}
    (hrestrict : ∀ k,
      AlternatingArms h seed (r + 1) (R - 1) k →
        AlternatingArms h seed (a + 1) (b - 1) k) :
    alternatingArmNumber h seed (r + 1) (R - 1) ≤
      alternatingArmNumber h seed (a + 1) (b - 1) := by
  classical
  let P := fun k => AlternatingArms h seed (r + 1) (R - 1) k
  let g := Nat.findGreatest P (centeredFaceBox seed (r + 1)).card
  by_cases hg : g = 0
  · have hz : alternatingArmNumber h seed (r + 1) (R - 1) = 0 := by
      simp only [alternatingArmNumber, show
        Nat.findGreatest (fun k => AlternatingArms h seed (r + 1) (R - 1) k)
          (centeredFaceBox seed (r + 1)).card = g from rfl, hg, mul_zero]
    omega
  · have hreal : P g := Nat.findGreatest_of_ne_zero rfl hg
    have hsmall := alternatingArmNumber_ge_of_alternatingArms (hrestrict g hreal)
    have hbig : alternatingArmNumber h seed (r + 1) (R - 1) = 2 * g := rfl
    omega

/-- The complete nested-annulus comparison after exactly one remaining
arm-family restriction input.  The cut operand is discharged by
`alternatingCutCircuits_mono`; only the arm operand is assumed here. -/
theorem cutArmCounter_le_of_alternatingArms_restrict
    {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ} {a b r R : ℕ}
    (hra : r ≤ a) (hbR : b ≤ R)
    (hrestrict : ∀ k,
      AlternatingArms h seed (r + 1) (R - 1) k →
        AlternatingArms h seed (a + 1) (b - 1) k) :
    cutArmCounter h seed r R ≤ cutArmCounter h seed a b := by
  classical
  unfold cutArmCounter
  apply max_le
  · by_cases hbig : AlternatingCutCircuits h seed r R
    · rw [if_pos hbig]
      exact Nat.zero_le _
    · rw [if_neg hbig]
      have hsmall : ¬ AlternatingCutCircuits h seed a b :=
        fun hc => hbig (alternatingCutCircuits_mono hra hbR hc)
      rw [if_neg hsmall]
      exact Nat.le_max_left _ _
  · exact (alternatingArmNumber_le_of_restrict hrestrict).trans
      (Nat.le_max_right _ _)

/-- Pointwise form of DKKLM equation (341) for one dyadic annulus.  The
hypothesis is arm-only: every full-scale alternating family must restrict to
the selected dyadic annulus with the same number, signs, disjointness and
strict angular order.  Establishing that planar restriction remains outside
this file. -/
theorem cutArmCounter_le_dyadic_of_restrict {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    {r : ℕ} {m i : ℕ} (hi : i < m)
    (hrestrict : ∀ k,
      AlternatingArms h seed (r + 1) (2 ^ m * r - 1) k →
        AlternatingArms h seed (2 ^ i * r + 1) (2 ^ (i + 1) * r - 1) k) :
    cutArmCounter h seed r (2 ^ m * r) ≤
      cutArmCounter h seed (2 ^ i * r) (2 ^ (i + 1) * r) := by
  apply cutArmCounter_le_of_alternatingArms_restrict
  · have hp : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · have hp : 2 ^ (i + 1) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : i + 1 ≤ m)
    nlinarith
  · exact hrestrict

/-- The same dyadic comparison on the actual normalized square-ice height and
its real-scale floor/ceiling wrapper.  All radii here are the exact casts of
natural numbers, so rounding is eliminated by computation rather than by a
monotonicity convention. -/
theorem actualCutArmK_le_dyadic_of_restrict (ω : Environment) (seed : Lattice)
    (r m i : ℕ) (hi : i < m)
    (hrestrict : ∀ k,
      AlternatingArms (normalizedHeight ω) seed (r + 1) (2 ^ m * r - 1) k →
        AlternatingArms (normalizedHeight ω) seed
          (2 ^ i * r + 1) (2 ^ (i + 1) * r - 1) k) :
    actualCutArmK ω seed ((2 ^ m * r : ℕ) : ℝ) (r : ℝ) ≤
      actualCutArmK ω seed ((2 ^ (i + 1) * r : ℕ) : ℝ) ((2 ^ i * r : ℕ) : ℝ) := by
  simpa only [actualCutArmK, scaledCutArmCounter, Nat.ceil_natCast,
    Nat.floor_natCast] using
    cutArmCounter_le_dyadic_of_restrict (h := normalizedHeight ω)
      (seed := seed) hi hrestrict

/-- If every full-scale alternating family has a restriction to every dyadic
subannulus, then the full counter is bounded by every dyadic counter.  This is
precisely the `min_{i=0,...,m-1}` content of equation (341), expressed without
requiring `m` to be positive for a `Finset.inf'`. -/
theorem actualCutArmK_le_all_dyadic_of_restrict (ω : Environment)
    (seed : Lattice) (r m : ℕ)
    (hrestrict : ∀ (i : Fin m) (k : ℕ),
      AlternatingArms (normalizedHeight ω) seed (r + 1) (2 ^ m * r - 1) k →
        AlternatingArms (normalizedHeight ω) seed
          (2 ^ (i : ℕ) * r + 1) (2 ^ ((i : ℕ) + 1) * r - 1) k) :
    ∀ i : Fin m,
      actualCutArmK ω seed ((2 ^ m * r : ℕ) : ℝ) (r : ℝ) ≤
        actualCutArmK ω seed
          ((2 ^ ((i : ℕ) + 1) * r : ℕ) : ℝ) ((2 ^ (i : ℕ) * r : ℕ) : ℝ) := by
  intro i
  exact actualCutArmK_le_dyadic_of_restrict ω seed r m i i.isLt
    (hrestrict i)

/-- Zero normalization on the actual environment and its real-scale wrapper.
The rounded integer radii remain explicit on the right-hand side. -/
theorem actualCutArmK_eq_zero_iff (ω : Environment) (seed : Lattice) (R r : ℝ) :
    actualCutArmK ω seed R r = 0 ↔
      AlternatingCutCircuits (normalizedHeight ω) seed ⌈r⌉₊ ⌊R⌋₊ ∧
        alternatingArmNumber (normalizedHeight ω) seed
          (⌈r⌉₊ + 1) (⌊R⌋₊ - 1) = 0 := by
  exact cutArmCounter_eq_zero_iff

/-- The actual real-scale counter has the explicit ceiling determined by the
cardinality of its rounded inner arm box. -/
theorem actualCutArmK_le_explicit (ω : Environment) (seed : Lattice) (R r : ℝ) :
    actualCutArmK ω seed R r ≤
      max 1 (2 * (2 * (⌈r⌉₊ + 1) + 1) ^ 2) := by
  exact cutArmCounter_le_explicit (normalizedHeight ω) seed ⌈r⌉₊ ⌊R⌋₊

/-- Threshold form of the all-dyadic comparison on environments.  The only
input is pointwise arm-family restriction; the resulting event inclusion still
uses exactly `actualCutArmK`, including both max operands. -/
theorem actualCutArmK_dyadic_threshold_subset (seed : Lattice) (r m n : ℕ)
    (hrestrict : ∀ (ω : Environment) (i : Fin m) (k : ℕ),
      AlternatingArms (normalizedHeight ω) seed (r + 1) (2 ^ m * r - 1) k →
        AlternatingArms (normalizedHeight ω) seed
          (2 ^ (i : ℕ) * r + 1) (2 ^ ((i : ℕ) + 1) * r - 1) k) :
    {ω : Environment |
      n ≤ actualCutArmK ω seed ((2 ^ m * r : ℕ) : ℝ) (r : ℝ)} ⊆
    ⋂ i : Fin m, {ω : Environment |
      n ≤ actualCutArmK ω seed
        ((2 ^ ((i : ℕ) + 1) * r : ℕ) : ℝ) ((2 ^ (i : ℕ) * r : ℕ) : ℝ)} := by
  intro ω hω
  apply Set.mem_iInter.mpr
  intro i
  exact le_trans hω
    (actualCutArmK_le_dyadic_of_restrict ω seed r m i i.isLt (hrestrict ω i))

end SquareIce.ActualCutArmDyadic
