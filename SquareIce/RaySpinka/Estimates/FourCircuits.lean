import SquareIce.RaySpinka.Geometry.CoveringLoops
import SquareIce.RaySpinka.Finite.FlatConditional

set_option autoImplicit false
set_option warningAsError true

/-!
# A probability bound for one surrounding loop

Using positive association of the absolute heights (Ray–Spinka,
Proposition 3.4), we bound the probability of the four enclosing events
from below by the fourth power of a common lower bound. We then select
a simple loop surrounding the entire inner box.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero

open FiniteHeight EvenDomainPadding Coupling

private theorem four_enclosures {D : Finset Lattice} [Fintype (Height01 D)]
    [Nonempty (Height01 D)] (he : EvenBoundary D) {a : ℕ} {p : ℝ} (hp : 0 < p)
    (h : ∀ i, p ≤ probability (PMF.uniformOfFintype (Height01 D))
      (enclosedHigh (quadrant a i) a)) :
    p ^ 4 ≤ probability (PMF.uniformOfFintype (Height01 D))
      {x | ∀ i, x ∈ enclosedHigh (quadrant a i) a} := by
  let μ := PMF.uniformOfFintype (Height01 D)
  let A (i : Bool × Bool) : Set (Height01 D) := enclosedHigh (quadrant a i) a
  let B (b : Bool) := A (b, false) ∩ A (b, true)
  have inc (i) (x y : Height01 D) (hxy : ∀ v ∈ D, |extendHeight D x v| ≤ |extendHeight D y v|) :
      x ∈ A i → y ∈ A i := by
    rintro ⟨E, hi, ho, hb⟩
    refine ⟨E, hi, ho, fun v hv => ⟨(hb v hv).1, (hb v hv).2.1, (hb v hv).2.2.trans ?_⟩⟩
    by_cases h : v ∈ D
    · exact hxy v h
    · rw [extendHeight, dif_neg h, extendHeight, dif_neg h]
  have pair (b : Bool) : p ^ 2 ≤ probability μ (B b) := by
    rw [sq]
    exact (mul_le_mul (h (b, false)) (h (b, true)) hp.le (probability_nonneg _ _)).trans
      (probability_abs_inter he _ _ (inc _) (inc _))
  have both (b : Bool) (x y : Height01 D)
      (hxy : ∀ v ∈ D, |extendHeight D x v| ≤ |extendHeight D y v|) (hx : x ∈ B b) :
      y ∈ B b :=
    ⟨inc _ _ _ hxy hx.1, inc _ _ _ hxy hx.2⟩
  rw [show p ^ 4 = p ^ 2 * p ^ 2 by ring]
  refine (mul_le_mul (pair false) (pair true) (sq_nonneg _) (probability_nonneg _ _)).trans
    ((probability_abs_inter he _ _ (both false) (both true)).trans (probability_mono ?_))
  rintro x ⟨⟨h₁, h₂⟩, h₃, h₄⟩ ⟨(_ | _), (_ | _)⟩
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

/-- We take four squares of radius $a$ covering the square of radius
$2a$. The exponent $-\log(1-p^4)$ is independent of the dyadic scale. -/
theorem oneAnnulusEstimate_of_quadrants {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (h : ∀ a : ℕ, 4 ≤ a →
      ∀ [Fintype (Height01 (evenBox (4 * a)))] [Nonempty (Height01 (evenBox (4 * a)))],
      ∀ i : Bool × Bool, p ≤ probability (PMF.uniformOfFintype (Height01 (evenBox (4 * a))))
        (enclosedHigh (quadrant a i) a)) : OneAnnulusEstimate := by
  have h₀ : 0 < 1 - p ^ 4 := sub_pos.mpr (pow_lt_one₀ hp.le hp' (by decide))
  have h₁ : 1 - p ^ 4 < 1 := sub_lt_self _ (by positivity)
  refine ⟨-Real.log (1 - p ^ 4), neg_pos.mpr (Real.log_neg h₀ h₁), ?_⟩
  intro q hq
  obtain ⟨a, ha, he⟩ : ∃ a : ℕ, 4 ≤ a ∧ 2 ^ q = 2 * a := by
    cases q with
    | zero => norm_num at hq
    | succ n =>
      rw [pow_succ] at hq ⊢
      exact ⟨2 ^ n, by omega, by omega⟩
  have hm := @h a ha
  rw [show 4 * a = 2 ^ (q + 1) by rw [pow_succ, he]; omega] at hm
  intro _ _
  let μ := PMF.uniformOfFintype (Height01 (evenBox (2 ^ (q + 1))))
  let A := {x : Height01 (evenBox (2 ^ (q + 1))) | SurroundsAbs q x}
  have hlo : p ^ 4 ≤ probability μ A :=
    (four_enclosures (evenBox_boundary _) hp hm).trans
      (probability_mono (fun _ hx => surroundsAbs_of_quadrants ha he hx))
  change probability μ Aᶜ ≤ Real.exp (- -Real.log (1 - p ^ 4))
  rw [neg_neg, Real.exp_log h₀]
  linarith only [hlo, probability_add_compl μ A]

open MeasureTheory TorusLimit TorusLimit.Entropy TorusLimit.M7 TorusLimit.CommonLimitConstruction
open TorusLimit.DKKLMAuxiliary.PlaneExterior TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

/-- A negative spin at an even vertex differs in height by at least two
from a positive boundary spin. -/
private theorem high_of_negative {k : ℕ} {s : PlaneSpinState} {v w : Lattice}
    (hs : s ∈ flatBoundary k) (hw : w ∈ MaximalEvenDomain.bd (evenBox k))
    (he : EvenVertex v) (hv : evenSpin (planeHeight s) v = -1)
    {x : Height01 (evenBox k)} (h : planeHeight s v - planeHeight s w = extendHeight _ x v)
    (hi : v ∈ evenBox k) : 2 ≤ |extendHeight _ x v| := by
  have hn : extendHeight _ x v ≠ 0 := by
    intro hz
    have ha := flatBoundary_spin hs hw
    rw [evenSpin, sub_eq_zero.mp (h.trans hz)] at hv
    exact (by decide : (1 : ℤ) ≠ -1) (ha.symm.trans hv)
  have hp : Even (extendHeight _ x v) := by
    rw [extendHeight, dif_pos hi]
    exact CommonDomainObservation.planarOfHeight01 x |>.2.2 ⟨v, hi⟩ he
  rw [Int.even_iff] at hp
  by_contra! hlt
  rw [abs_lt] at hlt
  omega

/-- We apply DKKLM, Theorem 19.7, (342), at the first threshold,
conditioning only on the even boundary spins. For each of the four
centres we compare a negative spin circuit with an event increasing in
the absolute values of the centred heights. -/
theorem oneAnnulusEstimate_of_arm_bound (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) {β : ℝ}
    (hβ : 0 < β)
    (harm : ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R →
      ∀ (hshift : r + 1 ≤ R - 1) (m : ℕ) (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E →
        (planeSpinLaw H.law : Measure PlaneSpinState)
          (E ∩ {s | m ≤ continuousSignedK (planeHeight s) x r R hshift 1 (-1)}) ≤
        ENNReal.ofReal ((r / R) ^ (β * (m : ℝ) ^ 2)) *
          (planeSpinLaw H.law : Measure PlaneSpinState) E) :
    OneAnnulusEstimate := by
  obtain ⟨hp, hc⟩ := signed_circuit_of_arm_bound H.law hβ harm
  refine oneAnnulusEstimate_of_quadrants hp (sub_lt_self _ (by positivity)) ?_
  intro a ha _ _ i
  let z := quadrant a i
  let r := (a : ℝ) + 1
  let μ := (planeSpinLaw H.law : Measure PlaneSpinState)
  let A := planeAnnularCircuitEvent (Pick.toReal z) r (2 * r) (-1)
  have hk : 2 ≤ 4 * a := by omega
  have hi := quadrant_subset ha i
  have hE := flatBoundary_exterior (k := 4 * a) (R := 2 * r) hk
    (by simp [r] : 2 * r ≤ ((2 * (a + 1) : ℕ) : ℝ)) hi
  have hr : 4 ≤ r := by
    have h : (4 : ℝ) ≤ a := by exact_mod_cast ha
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  have hl := ENNReal.toReal_mono (measure_ne_top μ _) (hc _ r hr (-1) (Or.inr rfl) _ hE)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le] at hl
  apply le_of_mul_le_mul_right _ (flatBoundary_pos H U (4 * a))
  refine hl.trans (flat_inter_le H U hk (corner_mem_bd_evenBox _) A
    (isClopen_planeAnnularCircuitEvent _ _ _ _) (enclosedHigh z a) ?_)
  rintro s ⟨hs, hA⟩ y hy
  obtain ⟨B, hB, hb, hv⟩ := exists_spin_enclosure (z := z) (a := a) (κ := -1) hA
  refine ⟨B, hB, hb, fun v h => ?_⟩
  obtain ⟨ho, he, hneg⟩ := hv v h
  have hx : v ∈ evenBox (4 * a) := by
    have hv' := hi (hb (MaximalEvenDomain.bd_subset _ h))
    have hu := inner_evenBox (4 * a - 1)
    rw [show 4 * a - 1 + 1 = 4 * a by omega] at hu
    exact hu (vertexBox_subset_vertexBox 0 (by omega : 4 * a - 2 ≤ 4 * a - 1) hv')
  exact ⟨ho, he, high_of_negative hs (corner_mem_bd_evenBox _) he hneg (hy v hx) hx⟩

end SquareIce.RaySpinka.SelectedZero
