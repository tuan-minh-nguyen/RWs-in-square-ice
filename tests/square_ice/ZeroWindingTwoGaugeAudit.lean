import SquareIce.TorusLimit.OrderedRectangleCrossings
import SquareIce.TorusLimit.TorusHeightFKG
import SquareIce.TorusLimit.HeightCylinderIdentification

/-!
# The two spin gauges on the both-zero-winding torus

The sample carrier is the actual both-zero-winding torus state space with one
additional Boolean gauge.  The two representatives of a state are its pinned
periodic height and that height shifted by `2`.  They have the same arrows and
opposite even and odd spins.  Conversely, the two spin fields determine the
pinned periodic height uniquely.

The uniform law on this doubled carrier is the conditional equal-weight spin
law: its arrow marginal is exactly the existing uniform both-zero-winding
law, and every expectation is the average of the two pinned-gauge
expectations.  In particular, the literal ordered-crossing probabilities
satisfy an exact two-gauge average and the pinned-to-unpinned comparison.

The final section records the separate warning that period gains in `4Z` do
not imply DKKLM's stronger `E8` condition, whose gains lie in `8Z`.  No FKG,
crossing-tail, finite-energy or exterior-Markov assertion is made here.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings

noncomputable section

local instance twoGaugePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The additive representative of the unpinned Boolean gauge. -/
def twoGaugeOffset (g : Bool) : ℤ := if g then 2 else 0

@[simp] lemma twoGaugeOffset_false : twoGaugeOffset false = 0 := rfl

@[simp] lemma twoGaugeOffset_true : twoGaugeOffset true = 2 := rfl

/-- A representative of an unpinned state on the actual both-zero-winding
state space.  `false` is the origin-pinned gauge and `true` adds two. -/
def twoGaugeHeight {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) (x : Lattice) : ℤ :=
  (zeroWindingHeight a.1).1.1 x + twoGaugeOffset a.2

@[simp] lemma twoGaugeHeight_false {n : ℕ} [NeZero n]
    (ω : ZeroWindingEnvironment n) :
    twoGaugeHeight (ω, false) = (zeroWindingHeight ω).1.1 := by
  funext x
  simp [twoGaugeHeight]

@[simp] lemma twoGaugeHeight_true {n : ℕ} [NeZero n]
    (ω : ZeroWindingEnvironment n) :
    twoGaugeHeight (ω, true) = fun x => (zeroWindingHeight ω).1.1 x + 2 := by
  funext x
  simp [twoGaugeHeight]

lemma twoGaugeHeight_apply_false {n : ℕ} [NeZero n]
    (ω : ZeroWindingEnvironment n) (x : Lattice) :
    twoGaugeHeight (ω, false) x = (zeroWindingHeight ω).1.1 x := by
  simp

lemma twoGaugeHeight_apply_true {n : ℕ} [NeZero n]
    (ω : ZeroWindingEnvironment n) (x : Lattice) :
    twoGaugeHeight (ω, true) x = (zeroWindingHeight ω).1.1 x + 2 := by
  simp

lemma twoGaugeHeight_zero {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) :
    twoGaugeHeight a 0 = twoGaugeOffset a.2 := by
  simp [twoGaugeHeight]

lemma oneLipschitz_twoGaugeHeight {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) :
    OneLipschitz (twoGaugeHeight a) := by
  intro x y hxy
  simpa only [twoGaugeHeight, add_sub_add_right_eq_sub] using
    (zeroWindingHeight a.1).1.2.2 x y hxy

lemma twoGaugeHeight_horizontal_period {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) (x : Lattice) :
    twoGaugeHeight a (x + ((n : ℤ), 0)) = twoGaugeHeight a x := by
  simp only [twoGaugeHeight]
  rw [(zeroWindingHeight a.1).2 x |>.1]

lemma twoGaugeHeight_vertical_period {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) (x : Lattice) :
    twoGaugeHeight a (x + (0, (n : ℤ))) = twoGaugeHeight a x := by
  simp only [twoGaugeHeight]
  rw [(zeroWindingHeight a.1).2 x |>.2]

lemma evenSpin_add_two (h : Lattice → ℤ) (x : Lattice) :
    evenSpin (fun z => h z + 2) x = -evenSpin h x := by
  unfold evenSpin
  rw [show (h x + 2) / 2 = h x / 2 + 1 by omega, signPow_succ]

lemma oddSpin_add_two (h : Lattice → ℤ) (x : Lattice) :
    oddSpin (fun z => h z + 2) x = -oddSpin h x := by
  unfold oddSpin
  rw [show (h x + 2 - 1) / 2 = (h x - 1) / 2 + 1 by omega, signPow_succ]

lemma evenSpin_twoGaugeHeight {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) (x : Lattice) :
    evenSpin (twoGaugeHeight a) x =
      if a.2 then -evenSpin (zeroWindingHeight a.1).1.1 x
        else evenSpin (zeroWindingHeight a.1).1.1 x := by
  rcases a with ⟨ω, g⟩
  cases g
  · simp
  · change evenSpin (fun z => (zeroWindingHeight ω).1.1 z + 2) x = _
    rw [evenSpin_add_two]
    rfl

lemma oddSpin_twoGaugeHeight {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) (x : Lattice) :
    oddSpin (twoGaugeHeight a) x =
      if a.2 then -oddSpin (zeroWindingHeight a.1).1.1 x
        else oddSpin (zeroWindingHeight a.1).1.1 x := by
  rcases a with ⟨ω, g⟩
  cases g
  · simp
  · change oddSpin (fun z => (zeroWindingHeight ω).1.1 z + 2) x = _
    rw [oddSpin_add_two]
    rfl

/-- The full selected/opposite spin signature of an integer height field. -/
def spinSignature (h : Lattice → ℤ) : Lattice → ℤ × ℤ :=
  fun x => (evenSpin h x, oddSpin h x)

lemma spinSignature_twoGaugeHeight {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) :
    spinSignature (twoGaugeHeight a) = fun x =>
      (if a.2 then -evenSpin (zeroWindingHeight a.1).1.1 x
          else evenSpin (zeroWindingHeight a.1).1.1 x,
       if a.2 then -oddSpin (zeroWindingHeight a.1).1.1 x
          else oddSpin (zeroWindingHeight a.1).1.1 x) := by
  funext x
  simp [spinSignature, evenSpin_twoGaugeHeight, oddSpin_twoGaugeHeight]

/-- A nearest-neighbour increment is recovered from the spin signature. -/
lemma height_sub_eq_of_spinSignature_eq {h g : NormalizedHeight}
    (hs : spinSignature h.1 = spinSignature g.1) {x y : Lattice}
    (hxy : Adjacent x y) : h.1 y - h.1 x = g.1 y - g.1 x := by
  have he (z : Lattice) : evenSpin h.1 z = evenSpin g.1 z :=
    congrArg (fun q => (q z).1) hs
  have ho (z : Lattice) : oddSpin h.1 z = oddSpin g.1 z :=
    congrArg (fun q => (q z).2) hs
  have hadj_swap {u v : Lattice} (huv : Adjacent u v) : Adjacent v u := by
    rcases huv with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  rcases evenFace_or_oddFace x with hx | hx
  · have hy : OddFace y := oddFace_of_even_adjacent hxy hx
    have hh := spin_height h.2.1 h.2.2 hxy hx
    have hg := spin_height g.2.1 g.2.2 hxy hx
    rw [he x, ho y] at hh
    exact hh.trans hg.symm
  · have hy : EvenFace y := evenFace_of_odd_adjacent (hadj_swap hxy) hx
    have hh := spin_height h.2.1 h.2.2 (hadj_swap hxy) hy
    have hg := spin_height g.2.1 g.2.2 (hadj_swap hxy) hy
    rw [he y, ho x] at hh
    omega

/-- The selected and opposite spin fields jointly determine a pinned height.
No winding or probability hypothesis is needed for this deterministic fact. -/
theorem spinSignature_injective_normalizedHeight :
    Function.Injective (fun h : NormalizedHeight => spinSignature h.1) := by
  intro h g hs
  apply Subtype.ext
  let Ω := arrowOfHeight h.1 h.2.2
  have hh : h.1 0 = 0 ∧ HeightRep Ω h.1 :=
    ⟨h.2.1, arrowOfHeight_rep h.1 h.2.2⟩
  have hgrep : HeightRep Ω g.1 := by
    intro x
    constructor
    · exact height_sub_eq_of_spinSignature_eq hs
        (show Adjacent (x - (0, 1)) x from Or.inr (Or.inr (Or.inl (by abel))))
    · exact height_sub_eq_of_spinSignature_eq hs
        (show Adjacent x (x - (1, 0)) from Or.inr (Or.inl (by abel)))
  exact (exists_unique_height Ω).unique hh ⟨g.2.1, hgrep⟩

/-- On periodic heights, the complete spin signature has only the pinned
representative; the second gauge is seen by allowing the value two at zero. -/
theorem spinSignature_injective_torusHeight (n : ℕ) :
    Function.Injective (fun h : TorusHeight n => spinSignature h.1.1) := by
  intro h g hs
  apply Subtype.ext
  exact spinSignature_injective_normalizedHeight hs

lemma evenSpin_twoGaugeHeight_zero {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) :
    evenSpin (twoGaugeHeight a) 0 = if a.2 then -1 else 1 := by
  cases hg : a.2 <;>
    norm_num [evenSpin, twoGaugeHeight_zero, twoGaugeOffset, hg, signPow]

/-- The complete unpinned spin signature determines both the actual
both-zero-winding environment and its Boolean gauge. -/
theorem spinSignature_injective_twoGauge (n : ℕ) [NeZero n] :
    Function.Injective (fun a : ZeroWindingEnvironment n × Bool =>
      spinSignature (twoGaugeHeight a)) := by
  rintro ⟨ω, g⟩ ⟨η, k⟩ hs
  have hgk : g = k := by
    have h0 := congrArg (fun q => (q 0).1) hs
    simp only [spinSignature, evenSpin_twoGaugeHeight_zero] at h0
    cases g <;> cases k <;> simp at h0 ⊢
  subst k
  change spinSignature (twoGaugeHeight (ω, g)) =
    spinSignature (twoGaugeHeight (η, g)) at hs
  rw [spinSignature_twoGaugeHeight, spinSignature_twoGaugeHeight] at hs
  have hpinned : spinSignature (zeroWindingHeight ω).1.1 =
      spinSignature (zeroWindingHeight η).1.1 := by
    cases g
    · change (fun x => (evenSpin (zeroWindingHeight ω).1.1 x,
          oddSpin (zeroWindingHeight ω).1.1 x)) =
        (fun x => (evenSpin (zeroWindingHeight η).1.1 x,
          oddSpin (zeroWindingHeight η).1.1 x))
      simpa using hs
    · funext x
      have hx := congrFun hs x
      simp only [ite_true] at hx
      exact Prod.ext (neg_inj.mp (congrArg Prod.fst hx))
        (neg_inj.mp (congrArg Prod.snd hx))
  have hh : zeroWindingHeight ω = zeroWindingHeight η :=
    spinSignature_injective_torusHeight n hpinned
  have he : ω = η := (zeroWindingHeightEquiv n).injective hh
  subst η
  rfl

/-- Changing the gauge preserves every auxiliary agreement edge. -/
theorem agreementDiagonal_twoGaugeHeight {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) :
    AgreementDiagonal (twoGaugeHeight a) =
      AgreementDiagonal (zeroWindingHeight a.1).1.1 := by
  funext u v
  simp only [AgreementDiagonal, evenSpin_twoGaugeHeight]
  cases a.2 <;> simp

/-- The gauge acts on an ordered crossing only by reversing its requested
starting sign, with the same witnesses. -/
theorem hasOrderedCrossings_twoGaugeHeight {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) (x : Lattice) (w : ℕ)
    (d : Fin 4) (sign : ℤ) (m : ℕ) :
    HasOrderedCrossings (twoGaugeHeight a) x w d sign m ↔
      HasOrderedCrossings (zeroWindingHeight a.1).1.1 x w d
        (if a.2 then -sign else sign) m := by
  rcases a with ⟨ω, g⟩
  cases g
  · simp
  · exact hasOrderedCrossings_height_add_two_iff _ _ _ _ _ _

/-- Each representative has the arrows of the underlying actual
both-zero-winding configuration. -/
theorem heightRep_twoGaugeHeight {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) :
    HeightRep (periodicLift a.1.1) (twoGaugeHeight a) := by
  intro x
  have hh := normalizedHeight_rep (periodicLift a.1.1) x
  simpa [twoGaugeHeight] using hh

/-- Every height representing the actual arrows is the pinned torus height
up to its single additive origin constant. -/
theorem heightRep_sub_origin_eq_zeroWindingHeight {n : ℕ} [NeZero n]
    (ω : ZeroWindingEnvironment n) (h : Lattice → ℤ)
    (hh : HeightRep (periodicLift ω.1) h) (x : Lattice) :
    h x - h 0 = (zeroWindingHeight ω).1.1 x := by
  let g : Lattice → ℤ := fun y => h y - h 0
  have hg : g 0 = 0 ∧ HeightRep (periodicLift ω.1) g := by
    constructor
    · simp [g]
    · intro y
      have hy := hh y
      simp only [g]
      constructor <;> omega
  have hn : normalizedHeight (periodicLift ω.1) 0 = 0 ∧
      HeightRep (periodicLift ω.1) (normalizedHeight (periodicLift ω.1)) :=
    ⟨normalizedHeight_zero _, normalizedHeight_rep _⟩
  exact congrFun ((exists_unique_height (periodicLift ω.1)).unique hg hn) x

/-- The origin values zero and two give precisely the two spin gauges. -/
theorem twoGaugeHeight_origin_mem {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) :
    twoGaugeHeight a 0 = 0 ∨ twoGaugeHeight a 0 = 2 := by
  cases hg : a.2 <;> simp [twoGaugeHeight_zero, twoGaugeOffset, hg]

/-- **Converse two-gauge theorem.**  A height representing the same actual
arrows with canonical origin value zero or two is one of the two declared
representatives; there is no third local gauge. -/
theorem heightRep_eq_twoGaugeHeight_or {n : ℕ} [NeZero n]
    (ω : ZeroWindingEnvironment n) (h : Lattice → ℤ)
    (hh : HeightRep (periodicLift ω.1) h)
    (h0 : h 0 = 0 ∨ h 0 = 2) :
    h = twoGaugeHeight (ω, false) ∨ h = twoGaugeHeight (ω, true) := by
  have hx (x : Lattice) : h x = (zeroWindingHeight ω).1.1 x + h 0 := by
    have he := heightRep_sub_origin_eq_zeroWindingHeight ω h hh x
    omega
  rcases h0 with h0 | h0
  · left
    funext x
    rw [twoGaugeHeight_apply_false, hx x, h0, add_zero]
  · right
    funext x
    rw [twoGaugeHeight_apply_true, hx x, h0]

/-- The raw full-plane arrow observable of an unpinned state. -/
def twoGaugeArrowField {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) : Axis × Lattice → ℤ :=
  arrowFieldOfHeightField (twoGaugeHeight a)

/-- Both gauges have exactly the original arrow field, with no change in
normalization or sign convention. -/
theorem twoGaugeArrowField_eq {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) :
    twoGaugeArrowField a = arrowField (periodicLift a.1.1) := by
  unfold twoGaugeArrowField
  calc
    arrowFieldOfHeightField (twoGaugeHeight a) =
        arrowFieldOfHeightField (normalizedHeightField (periodicLift a.1.1)) := by
      funext q
      rcases q with ⟨i, x⟩
      fin_cases i <;>
        simp [arrowFieldOfHeightField, normalizedHeightField, twoGaugeHeight]
    _ = arrowField (periodicLift a.1.1) :=
      arrowFieldOfHeightField_normalizedHeightField _

/-- The two period-gain conditions used to separate spin representability in
`4Z` from the stronger DKKLM `E8` condition in `8Z`. -/
def HasFourPeriodGains (n : ℕ) (h : Lattice → ℤ) : Prop :=
  (4 : ℤ) ∣ h ((n : ℤ), 0) - h 0 ∧ (4 : ℤ) ∣ h (0, (n : ℤ)) - h 0

def HasEightPeriodGains (n : ℕ) (h : Lattice → ℤ) : Prop :=
  (8 : ℤ) ∣ h ((n : ℤ), 0) - h 0 ∧ (8 : ℤ) ∣ h (0, (n : ℤ)) - h 0

/-- Actual both zero winding gives zero period gains, hence in particular
satisfies the `8Z` restriction on the two fundamental period cycles. -/
theorem zeroWinding_hasEightPeriodGains {n : ℕ} [NeZero n]
    (ω : ZeroWindingEnvironment n) :
    HasEightPeriodGains n (normalizedHeight (periodicLift ω.1)) := by
  have hp := zeroWinding_periodicHeight ω.1 ω.2
  have h0 := normalizedHeight_zero (periodicLift ω.1)
  simp [HasEightPeriodGains, hp.1, hp.2, h0]

theorem zeroWinding_hasFourPeriodGains {n : ℕ} [NeZero n]
    (ω : ZeroWindingEnvironment n) :
    HasFourPeriodGains n (normalizedHeight (periodicLift ω.1)) := by
  have hp := zeroWinding_periodicHeight ω.1 ω.2
  have h0 := normalizedHeight_zero (periodicLift ω.1)
  simp [HasFourPeriodGains, hp.1, hp.2, h0]

/-- Both representatives retain zero period gains and hence satisfy the
fundamental-cycle `8Z` condition. -/
theorem twoGauge_hasEightPeriodGains {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) :
    HasEightPeriodGains n (twoGaugeHeight a) := by
  have hh : twoGaugeHeight a ((n : ℤ), 0) = twoGaugeHeight a 0 := by
    simpa using twoGaugeHeight_horizontal_period a 0
  have hv : twoGaugeHeight a (0, (n : ℤ)) = twoGaugeHeight a 0 := by
    simpa using twoGaugeHeight_vertical_period a 0
  simp [HasEightPeriodGains, hh, hv]

/-- A genuine normalized one-Lipschitz height with period gains four. -/
def diagonalHeight (x : Lattice) : ℤ := x.1 + x.2

lemma diagonalHeight_zero : diagonalHeight 0 = 0 := by
  norm_num [diagonalHeight]

lemma oneLipschitz_diagonalHeight : OneLipschitz diagonalHeight := by
  intro x y hxy
  rcases hxy with h | h | h | h <;> rw [h] <;> norm_num [diagonalHeight]

lemma hasFourPeriodGains_diagonalHeight_four :
    HasFourPeriodGains 4 diagonalHeight := by
  norm_num [HasFourPeriodGains, diagonalHeight]

/-- The sharp `4Z` versus `8Z` obstruction.  The same height supplies a
legitimate square-ice environment via `arrowOfHeight`. -/
lemma not_hasEightPeriodGains_diagonalHeight_four :
    ¬ HasEightPeriodGains 4 diagonalHeight := by
  norm_num [HasEightPeriodGains, diagonalHeight]

/-- The uniform equal-weight law on actual states times the two gauges. -/
noncomputable def twoGaugeMeasure (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    Measure (ZeroWindingEnvironment n × Bool) :=
  (PMF.uniformOfFintype (ZeroWindingEnvironment n × Bool)).toMeasure

instance twoGaugeMeasure_isProbability (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    IsProbabilityMeasure (twoGaugeMeasure n) := by
  unfold twoGaugeMeasure
  infer_instance

/-- The environment law obtained by forgetting the unpinned spin gauge. -/
noncomputable def twoGaugeFiniteVolumeMeasure (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] : Measure Environment :=
  Measure.map (fun a : ZeroWindingEnvironment n × Bool => periodicLift a.1.1)
    (twoGaugeMeasure n)

/-- Forgetting the Boolean coordinate of the uniform doubled law returns the
actual uniform both-zero-winding law, with exact normalization. -/
theorem twoGaugeMeasure_map_fst (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    Measure.map Prod.fst (twoGaugeMeasure n) = zeroWindingMeasure n := by
  classical
  ext s hs
  unfold twoGaugeMeasure zeroWindingMeasure
  let _ := Fintype.ofFinite s
  let _ := Fintype.ofFinite (Prod.fst ⁻¹' s : Set (ZeroWindingEnvironment n × Bool))
  rw [Measure.map_apply Measurable.of_discrete hs]
  rw [PMF.toMeasure_uniformOfFintype_apply _
    (hs.preimage Measurable.of_discrete),
    PMF.toMeasure_uniformOfFintype_apply _ hs]
  let e : (Prod.fst ⁻¹' s : Set (ZeroWindingEnvironment n × Bool)) ≃
      (s × Bool) :=
    { toFun := fun a => ⟨⟨a.1.1, a.2⟩, a.1.2⟩
      invFun := fun a => ⟨(a.1.1, a.2), a.1.2⟩
      left_inv := fun a => by apply Subtype.ext; rfl
      right_inv := fun a => by apply Prod.ext <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool]
  push_cast
  exact ENNReal.mul_div_mul_right _ _ (by norm_num) (ENNReal.natCast_ne_top 2)

/-- **Exact arrow-marginal law identity.**  The unpinned equal-weight spin
law has precisely the existing finite-volume square-ice arrow law. -/
theorem twoGaugeFiniteVolumeMeasure_eq (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    twoGaugeFiniteVolumeMeasure n = zeroWindingFiniteVolumeMeasure n := by
  unfold twoGaugeFiniteVolumeMeasure zeroWindingFiniteVolumeMeasure
  rw [← twoGaugeMeasure_map_fst n]
  rw [Measure.map_map (measurable_zeroWindingLift n) Measurable.of_discrete]
  rfl

/-- Exact normalization of every unpinned expectation as a sum of its two
pinned-gauge values. -/
theorem integral_twoGaugeMeasure (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)]
    (f : ZeroWindingEnvironment n × Bool → ℝ) :
    ∫ a, f a ∂twoGaugeMeasure n =
      (∑ ω : ZeroWindingEnvironment n, (f (ω, true) + f (ω, false))) /
        (2 * Fintype.card (ZeroWindingEnvironment n) : ℝ) := by
  unfold twoGaugeMeasure
  rw [integral_uniformPmfMeasure, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool]
  push_cast
  ring

/-- Conditional equal-weight averaging for an arbitrary functional of the
unpinned height representative. -/
theorem integral_twoGaugeHeight (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (F : (Lattice → ℤ) → ℝ) :
    ∫ a, F (twoGaugeHeight a) ∂twoGaugeMeasure n =
      ((∑ ω : ZeroWindingEnvironment n, F (zeroWindingHeight ω).1.1) +
        ∑ ω : ZeroWindingEnvironment n,
          F (fun x => (zeroWindingHeight ω).1.1 x + 2)) /
        (2 * Fintype.card (ZeroWindingEnvironment n) : ℝ) := by
  rw [integral_twoGaugeMeasure]
  simp only [twoGaugeHeight_true, twoGaugeHeight_false,
    Finset.sum_add_distrib]
  ring

/-- The unpinned expectation is exactly the average of the two期望 values
under the actual normalized zero-winding measure. -/
theorem integral_twoGaugeHeight_average (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (F : (Lattice → ℤ) → ℝ) :
    ∫ a, F (twoGaugeHeight a) ∂twoGaugeMeasure n =
      ((∫ ω, F (zeroWindingHeight ω).1.1 ∂zeroWindingMeasure n) +
        ∫ ω, F (fun x => (zeroWindingHeight ω).1.1 x + 2)
          ∂zeroWindingMeasure n) / 2 := by
  rw [integral_twoGaugeHeight]
  unfold zeroWindingMeasure
  rw [integral_uniformPmfMeasure, integral_uniformPmfMeasure]
  have hN : (Fintype.card (ZeroWindingEnvironment n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance).ne'
  field_simp

/-- If an observable is gauge invariant, doubling the state space does not
change its expectation under the actual normalized zero-winding law. -/
theorem integral_twoGaugeMeasure_of_gauge_invariant (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)]
    (f : ZeroWindingEnvironment n × Bool → ℝ)
    (hf : ∀ ω, f (ω, true) = f (ω, false)) :
    ∫ a, f a ∂twoGaugeMeasure n =
      ∫ ω, f (ω, false) ∂zeroWindingMeasure n := by
  rw [integral_twoGaugeMeasure]
  simp_rw [hf]
  unfold zeroWindingMeasure
  rw [integral_uniformPmfMeasure]
  have hN : (Fintype.card (ZeroWindingEnvironment n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance).ne'
  field_simp
  rw [show (1 : ℝ) + 1 = 2 by norm_num, ← Finset.sum_mul]
  ring

/-- The exact finite sum formula for the literal ordered-crossing event in
the unpinned law. -/
theorem integral_twoGauge_orderedCrossing (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (x : Lattice) (w : ℕ)
    (d : Fin 4) (sign : ℤ) (m : ℕ) :
    ∫ a, (if HasOrderedCrossings (twoGaugeHeight a) x w d sign m
      then (1 : ℝ) else 0) ∂twoGaugeMeasure n =
      ((∑ ω : ZeroWindingEnvironment n,
          if HasOrderedCrossings (zeroWindingHeight ω).1.1 x w d (-sign) m
            then (1 : ℝ) else 0) +
        ∑ ω : ZeroWindingEnvironment n,
          if HasOrderedCrossings (zeroWindingHeight ω).1.1 x w d sign m
            then (1 : ℝ) else 0) /
        (2 * Fintype.card (ZeroWindingEnvironment n) : ℝ) := by
  let F : (Lattice → ℤ) → ℝ := fun h =>
    if HasOrderedCrossings h x w d sign m then 1 else 0
  change (∫ a, F (twoGaugeHeight a) ∂twoGaugeMeasure n) = _
  rw [integral_twoGaugeHeight n F]
  simp only [F, hasOrderedCrossings_height_add_two_iff]
  ring

/-- The pinned ordered-crossing mass is at most twice its unpinned
counterpart.  This is a normalized inequality, not a cardinality estimate. -/
theorem pinned_orderedCrossing_le_two_mul_twoGauge (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (x : Lattice) (w : ℕ)
    (d : Fin 4) (sign : ℤ) (m : ℕ) :
    (∫ ω, (if HasOrderedCrossings (zeroWindingHeight ω).1.1 x w d sign m
      then (1 : ℝ) else 0) ∂zeroWindingMeasure n) ≤
      2 * ∫ a, (if HasOrderedCrossings (twoGaugeHeight a) x w d sign m
        then (1 : ℝ) else 0) ∂twoGaugeMeasure n := by
  rw [integral_twoGauge_orderedCrossing]
  unfold zeroWindingMeasure
  rw [integral_uniformPmfMeasure]
  have hN : (0 : ℝ) < (Fintype.card (ZeroWindingEnvironment n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hnonneg : 0 ≤ (∑ ω : ZeroWindingEnvironment n,
      if HasOrderedCrossings (zeroWindingHeight ω).1.1 x w d (-sign) m
        then (1 : ℝ) else 0) := by
    apply Finset.sum_nonneg
    intro ω hω
    split <;> norm_num
  have hN' : (Fintype.card (ZeroWindingEnvironment n) : ℝ) ≠ 0 := ne_of_gt hN
  field_simp
  nlinarith

/-- Indicator integration against any measure is its real probability. -/
theorem integral_ite_mem_real {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Set α) (hs : MeasurableSet s) :
    ∫ x, (if x ∈ s then (1 : ℝ) else 0) ∂μ = μ.real s := by
  rw [← integral_indicator_one hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

/-- The pinned literal ordered-crossing event on the actual state space. -/
def pinnedOrderedCrossingEvent {n : ℕ} [NeZero n] (x : Lattice) (w : ℕ)
    (d : Fin 4) (sign : ℤ) (m : ℕ) : Set (ZeroWindingEnvironment n) :=
  {ω | HasOrderedCrossings (zeroWindingHeight ω).1.1 x w d sign m}

/-- The corresponding event on the actual state space with its spin gauge. -/
def twoGaugeOrderedCrossingEvent {n : ℕ} [NeZero n] (x : Lattice) (w : ℕ)
    (d : Fin 4) (sign : ℤ) (m : ℕ) :
    Set (ZeroWindingEnvironment n × Bool) :=
  {a | HasOrderedCrossings (twoGaugeHeight a) x w d sign m}

/-- Exact real-probability form of the two-gauge conditional average. -/
theorem twoGaugeOrderedCrossingEvent_real (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (x : Lattice) (w : ℕ)
    (d : Fin 4) (sign : ℤ) (m : ℕ) :
    (twoGaugeMeasure n).real (twoGaugeOrderedCrossingEvent x w d sign m) =
      ((zeroWindingMeasure n).real (pinnedOrderedCrossingEvent x w d sign m) +
        (zeroWindingMeasure n).real (pinnedOrderedCrossingEvent x w d (-sign) m)) /
          2 := by
  have h := integral_twoGaugeHeight_average n (fun h =>
    if HasOrderedCrossings h x w d sign m then (1 : ℝ) else 0)
  simp_rw [hasOrderedCrossings_height_add_two_iff] at h
  have hpinned (s : ℤ) :
      (∫ ω, (if HasOrderedCrossings (zeroWindingHeight ω).1.1 x w d s m
        then (1 : ℝ) else 0) ∂zeroWindingMeasure n) =
        (zeroWindingMeasure n).real (pinnedOrderedCrossingEvent x w d s m) := by
    exact integral_ite_mem_real _ _ MeasurableSet.of_discrete
  have hunpinned :
      (∫ a, (if HasOrderedCrossings (twoGaugeHeight a) x w d sign m
        then (1 : ℝ) else 0) ∂twoGaugeMeasure n) =
        (twoGaugeMeasure n).real (twoGaugeOrderedCrossingEvent x w d sign m) := by
    exact integral_ite_mem_real _ _ MeasurableSet.of_discrete
  rw [hpinned, hpinned, hunpinned] at h
  exact h

/-- The handoff's normalized pinned-to-unpinned comparison on actual
both-zero-winding volumes. -/
theorem pinnedOrderedCrossingEvent_real_le_two_mul (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (x : Lattice) (w : ℕ)
    (d : Fin 4) (sign : ℤ) (m : ℕ) :
    (zeroWindingMeasure n).real (pinnedOrderedCrossingEvent x w d sign m) ≤
      2 * (twoGaugeMeasure n).real
        (twoGaugeOrderedCrossingEvent x w d sign m) := by
  have h := pinned_orderedCrossing_le_two_mul_twoGauge n x w d sign m
  have hpinned :
      (∫ ω, (if HasOrderedCrossings (zeroWindingHeight ω).1.1 x w d sign m
        then (1 : ℝ) else 0) ∂zeroWindingMeasure n) =
        (zeroWindingMeasure n).real (pinnedOrderedCrossingEvent x w d sign m) := by
    exact integral_ite_mem_real _ _ MeasurableSet.of_discrete
  have hunpinned :
      (∫ a, (if HasOrderedCrossings (twoGaugeHeight a) x w d sign m
        then (1 : ℝ) else 0) ∂twoGaugeMeasure n) =
        (twoGaugeMeasure n).real (twoGaugeOrderedCrossingEvent x w d sign m) := by
    exact integral_ite_mem_real _ _ MeasurableSet.of_discrete
  rw [hpinned, hunpinned] at h
  exact h

end
end SquareIce.TorusLimit


/-! Fresh full declaration audit. -/
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
#check @SquareIce.TorusLimit.twoGaugePropDecidable
#print axioms SquareIce.TorusLimit.twoGaugePropDecidable

#check @SquareIce.TorusLimit.twoGaugeOffset
#print axioms SquareIce.TorusLimit.twoGaugeOffset

#check @SquareIce.TorusLimit.twoGaugeOffset_false
#print axioms SquareIce.TorusLimit.twoGaugeOffset_false

#check @SquareIce.TorusLimit.twoGaugeOffset_true
#print axioms SquareIce.TorusLimit.twoGaugeOffset_true

#check @SquareIce.TorusLimit.twoGaugeHeight
#print axioms SquareIce.TorusLimit.twoGaugeHeight

#check @SquareIce.TorusLimit.twoGaugeHeight_false
#print axioms SquareIce.TorusLimit.twoGaugeHeight_false

#check @SquareIce.TorusLimit.twoGaugeHeight_true
#print axioms SquareIce.TorusLimit.twoGaugeHeight_true

#check @SquareIce.TorusLimit.twoGaugeHeight_apply_false
#print axioms SquareIce.TorusLimit.twoGaugeHeight_apply_false

#check @SquareIce.TorusLimit.twoGaugeHeight_apply_true
#print axioms SquareIce.TorusLimit.twoGaugeHeight_apply_true

#check @SquareIce.TorusLimit.twoGaugeHeight_zero
#print axioms SquareIce.TorusLimit.twoGaugeHeight_zero

#check @SquareIce.TorusLimit.oneLipschitz_twoGaugeHeight
#print axioms SquareIce.TorusLimit.oneLipschitz_twoGaugeHeight

#check @SquareIce.TorusLimit.twoGaugeHeight_horizontal_period
#print axioms SquareIce.TorusLimit.twoGaugeHeight_horizontal_period

#check @SquareIce.TorusLimit.twoGaugeHeight_vertical_period
#print axioms SquareIce.TorusLimit.twoGaugeHeight_vertical_period

#check @SquareIce.TorusLimit.evenSpin_add_two
#print axioms SquareIce.TorusLimit.evenSpin_add_two

#check @SquareIce.TorusLimit.oddSpin_add_two
#print axioms SquareIce.TorusLimit.oddSpin_add_two

#check @SquareIce.TorusLimit.evenSpin_twoGaugeHeight
#print axioms SquareIce.TorusLimit.evenSpin_twoGaugeHeight

#check @SquareIce.TorusLimit.oddSpin_twoGaugeHeight
#print axioms SquareIce.TorusLimit.oddSpin_twoGaugeHeight

#check @SquareIce.TorusLimit.spinSignature
#print axioms SquareIce.TorusLimit.spinSignature

#check @SquareIce.TorusLimit.spinSignature_twoGaugeHeight
#print axioms SquareIce.TorusLimit.spinSignature_twoGaugeHeight

#check @SquareIce.TorusLimit.height_sub_eq_of_spinSignature_eq
#print axioms SquareIce.TorusLimit.height_sub_eq_of_spinSignature_eq

#check @SquareIce.TorusLimit.spinSignature_injective_normalizedHeight
#print axioms SquareIce.TorusLimit.spinSignature_injective_normalizedHeight

#check @SquareIce.TorusLimit.spinSignature_injective_torusHeight
#print axioms SquareIce.TorusLimit.spinSignature_injective_torusHeight

#check @SquareIce.TorusLimit.evenSpin_twoGaugeHeight_zero
#print axioms SquareIce.TorusLimit.evenSpin_twoGaugeHeight_zero

#check @SquareIce.TorusLimit.spinSignature_injective_twoGauge
#print axioms SquareIce.TorusLimit.spinSignature_injective_twoGauge

#check @SquareIce.TorusLimit.agreementDiagonal_twoGaugeHeight
#print axioms SquareIce.TorusLimit.agreementDiagonal_twoGaugeHeight

#check @SquareIce.TorusLimit.hasOrderedCrossings_twoGaugeHeight
#print axioms SquareIce.TorusLimit.hasOrderedCrossings_twoGaugeHeight

#check @SquareIce.TorusLimit.heightRep_twoGaugeHeight
#print axioms SquareIce.TorusLimit.heightRep_twoGaugeHeight

#check @SquareIce.TorusLimit.heightRep_sub_origin_eq_zeroWindingHeight
#print axioms SquareIce.TorusLimit.heightRep_sub_origin_eq_zeroWindingHeight

#check @SquareIce.TorusLimit.twoGaugeHeight_origin_mem
#print axioms SquareIce.TorusLimit.twoGaugeHeight_origin_mem

#check @SquareIce.TorusLimit.heightRep_eq_twoGaugeHeight_or
#print axioms SquareIce.TorusLimit.heightRep_eq_twoGaugeHeight_or

#check @SquareIce.TorusLimit.twoGaugeArrowField
#print axioms SquareIce.TorusLimit.twoGaugeArrowField

#check @SquareIce.TorusLimit.twoGaugeArrowField_eq
#print axioms SquareIce.TorusLimit.twoGaugeArrowField_eq

#check @SquareIce.TorusLimit.HasFourPeriodGains
#print axioms SquareIce.TorusLimit.HasFourPeriodGains

#check @SquareIce.TorusLimit.HasEightPeriodGains
#print axioms SquareIce.TorusLimit.HasEightPeriodGains

#check @SquareIce.TorusLimit.zeroWinding_hasEightPeriodGains
#print axioms SquareIce.TorusLimit.zeroWinding_hasEightPeriodGains

#check @SquareIce.TorusLimit.zeroWinding_hasFourPeriodGains
#print axioms SquareIce.TorusLimit.zeroWinding_hasFourPeriodGains

#check @SquareIce.TorusLimit.twoGauge_hasEightPeriodGains
#print axioms SquareIce.TorusLimit.twoGauge_hasEightPeriodGains

#check @SquareIce.TorusLimit.diagonalHeight
#print axioms SquareIce.TorusLimit.diagonalHeight

#check @SquareIce.TorusLimit.diagonalHeight_zero
#print axioms SquareIce.TorusLimit.diagonalHeight_zero

#check @SquareIce.TorusLimit.oneLipschitz_diagonalHeight
#print axioms SquareIce.TorusLimit.oneLipschitz_diagonalHeight

#check @SquareIce.TorusLimit.hasFourPeriodGains_diagonalHeight_four
#print axioms SquareIce.TorusLimit.hasFourPeriodGains_diagonalHeight_four

#check @SquareIce.TorusLimit.not_hasEightPeriodGains_diagonalHeight_four
#print axioms SquareIce.TorusLimit.not_hasEightPeriodGains_diagonalHeight_four

#check @SquareIce.TorusLimit.twoGaugeMeasure
#print axioms SquareIce.TorusLimit.twoGaugeMeasure

#check @SquareIce.TorusLimit.twoGaugeMeasure_isProbability
#print axioms SquareIce.TorusLimit.twoGaugeMeasure_isProbability

#check @SquareIce.TorusLimit.twoGaugeFiniteVolumeMeasure
#print axioms SquareIce.TorusLimit.twoGaugeFiniteVolumeMeasure

#check @SquareIce.TorusLimit.twoGaugeMeasure_map_fst
#print axioms SquareIce.TorusLimit.twoGaugeMeasure_map_fst

#check @SquareIce.TorusLimit.twoGaugeFiniteVolumeMeasure_eq
#print axioms SquareIce.TorusLimit.twoGaugeFiniteVolumeMeasure_eq

#check @SquareIce.TorusLimit.integral_twoGaugeMeasure
#print axioms SquareIce.TorusLimit.integral_twoGaugeMeasure

#check @SquareIce.TorusLimit.integral_twoGaugeHeight
#print axioms SquareIce.TorusLimit.integral_twoGaugeHeight

#check @SquareIce.TorusLimit.integral_twoGaugeHeight_average
#print axioms SquareIce.TorusLimit.integral_twoGaugeHeight_average

#check @SquareIce.TorusLimit.integral_twoGaugeMeasure_of_gauge_invariant
#print axioms SquareIce.TorusLimit.integral_twoGaugeMeasure_of_gauge_invariant

#check @SquareIce.TorusLimit.integral_twoGauge_orderedCrossing
#print axioms SquareIce.TorusLimit.integral_twoGauge_orderedCrossing

#check @SquareIce.TorusLimit.pinned_orderedCrossing_le_two_mul_twoGauge
#print axioms SquareIce.TorusLimit.pinned_orderedCrossing_le_two_mul_twoGauge

#check @SquareIce.TorusLimit.integral_ite_mem_real
#print axioms SquareIce.TorusLimit.integral_ite_mem_real

#check @SquareIce.TorusLimit.pinnedOrderedCrossingEvent
#print axioms SquareIce.TorusLimit.pinnedOrderedCrossingEvent

#check @SquareIce.TorusLimit.twoGaugeOrderedCrossingEvent
#print axioms SquareIce.TorusLimit.twoGaugeOrderedCrossingEvent

#check @SquareIce.TorusLimit.twoGaugeOrderedCrossingEvent_real
#print axioms SquareIce.TorusLimit.twoGaugeOrderedCrossingEvent_real

#check @SquareIce.TorusLimit.pinnedOrderedCrossingEvent_real_le_two_mul
#print axioms SquareIce.TorusLimit.pinnedOrderedCrossingEvent_real_le_two_mul
