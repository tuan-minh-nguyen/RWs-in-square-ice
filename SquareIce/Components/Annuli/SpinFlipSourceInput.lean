import SquareIce.DKKLM.Crossings.CrossingArmInput
import SquareIce.Components.Annuli.ContinuousArmSignTransfer

set_option warningAsError true

/-!
# The DKKLM global spin flip reduces the two source orientations to one

Adding two to a height leaves its gradient (and hence its arrows) unchanged,
reverses every even spin, and reverses the orientation of the source events.
Under a measure-preserving involution implementing this gauge change, the two
orientation laws are therefore exactly equal.  This is the source spin-flip
symmetry, not reversal of the native arrows.  The involution is on the spins:
literal integer heights need only have the required reversed even spins.

The final constructor is only a reduction for an already supplied source law.
It does not construct the full-plane DKKLM law, its arrow marginal, a
log-linear rectangle estimate, or a quadratic arm estimate.
-/

open scoped ENNReal
open MeasureTheory Set Classical

namespace SquareIce
namespace UnpinnedDKKLM

open Components InfiniteVolume OrderedRectangleCrossings

noncomputable section

/-- Constant addition preserves the native arrow/height representation. -/
theorem heightRep_add_const {ω : Environment} {h : Lattice → ℤ}
    (hh : HeightRep ω h) (c : ℤ) : HeightRep ω (fun z => h z + c) := by
  intro x
  obtain ⟨h₁, h₂⟩ := hh x
  constructor <;> dsimp only <;> omega

/-- Adding two reverses every even spin. -/
private lemma evenSpin_add_two (h : Lattice → ℤ) (z : Lattice) :
    evenSpin (fun v => h v + 2) z = -evenSpin h z := by
  unfold evenSpin
  rw [show (h z + 2) / 2 = h z / 2 + 1 by omega, signPow_succ]

/-- Global reversal of all even spins reverses the starting sign of every
ordered crossing while preserving its start order and path witnesses. -/
theorem hasOrderedCrossings_of_evenSpin_neg {h g : Lattice → ℤ}
    (hs : ∀ z, evenSpin g z = -evenSpin h z)
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (m : ℕ) :
    HasOrderedCrossings g x n d sign m ↔
      HasOrderedCrossings h x n d (-sign) m := by
  have hdiag : AgreementDiagonal g = AgreementDiagonal h := by
    funext u v
    simp only [AgreementDiagonal, hs, neg_inj]
  have hchange : SignedAgreementPath g =
      (fun s path => SignedAgreementPath h (-s) path) := by
    funext s path
    simp only [SignedAgreementPath, hdiag, hs, neg_eq_iff_eq_neg]
  simp only [HasOrderedCrossings, hchange, HasOrderedCrossingsOn, CrossesFrom,
    apply_ite Neg.neg]

/-- The real-radius source counter transforms contravariantly under global
reversal of all even spins.  Both the nested-circuit defect and every clipped
arm are retained; there are no integer-radius substitutions. -/
theorem continuousSignedK_of_evenSpin_neg {h g : Lattice → ℤ}
    (hs : ∀ z, evenSpin g z = -evenSpin h z)
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1) (s t : ℤ) :
    continuousSignedK g x r R hshift s t =
      continuousSignedK h x r R hshift (-s) (-t) := by
  have hsrev : ∀ z, evenSpin h z = -evenSpin g z := by
    intro z
    rw [hs z, neg_neg]
  have hc : continuousNestedCircuit g x r R s t ↔
      continuousNestedCircuit h x r R (-s) (-t) := by
    constructor
    · exact continuousNestedCircuit_of_spin_neg hsrev x r R s t
    · intro H
      simpa only [neg_neg] using
        continuousNestedCircuit_of_spin_neg hs x r R (-s) (-t) H
  have ha : continuousAgreementArmPairCount g x (r + 1) (R - 1) hshift =
      continuousAgreementArmPairCount h x (r + 1) (R - 1) hshift :=
    continuousAgreementArmPairCount_of_globalSign (Or.inr hs) x hshift
  simp only [continuousSignedK, ha, hc]

/- The literal two-gauge representative is a special case of the spin-level
statement. -/
theorem continuousSignedK_add_two (h : Lattice → ℤ) (x : ℝ × ℝ) {r R : ℝ}
    (hshift : r + 1 ≤ R - 1) (s t : ℤ) :
    continuousSignedK (fun z => h z + 2) x r R hshift s t =
      continuousSignedK h x r R hshift (-s) (-t) :=
  continuousSignedK_of_evenSpin_neg (evenSpin_add_two h) x hshift s t

/-- An involutive measurable self-map as a measurable equivalence. -/
private def spinFlipEquiv {Ω : Type*} [MeasurableSpace Ω] (f : Ω → Ω)
    (hinv : Function.Involutive f) (hf : Measurable f) : Ω ≃ᵐ Ω :=
  MeasurableEquiv.ofInvolutive f hinv hf

private lemma measure_preimage_spinFlip {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → Ω} (hinv : Function.Involutive f)
    (hf : MeasurePreserving f μ μ) (A : Set Ω) : μ (f ⁻¹' A) = μ A := by
  let e := spinFlipEquiv f hinv hf.measurable
  have he : MeasurePreserving e μ μ := hf
  exact he.measure_preimage_equiv A

/-- A measure-preserving global spin flip identifies the two ordered-rectangle
orientation laws, including on their (a priori nonmeasurable) event outer
measures. -/
theorem measure_hasOrderedCrossings_neg_one_eq_one_of_spinFlip
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Ω}
    (hinv : Function.Involutive f) (hf : MeasurePreserving f μ μ)
    (height : Ω → Lattice → ℤ)
    (hspin : ∀ s z, evenSpin (height (f s)) z = -evenSpin (height s) z)
    (x : Lattice) (n : ℕ) (d : Fin 4) (m : ℕ) :
    μ {s | HasOrderedCrossings (height s) x n d (-1) m} =
      μ {s | HasOrderedCrossings (height s) x n d 1 m} := by
  have hset : {s | HasOrderedCrossings (height s) x n d (-1) m} =
      f ⁻¹' {s | HasOrderedCrossings (height s) x n d 1 m} := by
    ext s
    change HasOrderedCrossings (height s) x n d (-1) m ↔
      HasOrderedCrossings (height (f s)) x n d 1 m
    exact (hasOrderedCrossings_of_evenSpin_neg (hspin s) x n d 1 m).symm
  rw [hset, measure_preimage_spinFlip hinv hf]

/-- The same involution identifies the two full real-radius continuous-arm
orientation laws. -/
theorem measure_continuousSignedK_swap_of_spinFlip
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Ω}
    (hinv : Function.Involutive f) (hf : MeasurePreserving f μ μ)
    (height : Ω → Lattice → ℤ)
    (hspin : ∀ s z, evenSpin (height (f s)) z = -evenSpin (height s) z)
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1) (m : ℕ) :
    μ {s | m ≤ continuousSignedK (height s) x r R hshift (-1) 1} =
      μ {s | m ≤ continuousSignedK (height s) x r R hshift 1 (-1)} := by
  have hset : {s | m ≤ continuousSignedK (height s) x r R hshift (-1) 1} =
      f ⁻¹' {s | m ≤ continuousSignedK (height s) x r R hshift 1 (-1)} := by
    ext s
    change m ≤ continuousSignedK (height s) x r R hshift (-1) 1 ↔
      m ≤ continuousSignedK (height (f s)) x r R hshift 1 (-1)
    rw [continuousSignedK_of_evenSpin_neg (hspin s), neg_neg]
  rw [hset, measure_preimage_spinFlip hinv hf]

/-- Construct the existing source package from one orientation and the genuine
spin-flip involution.  The minus fields are proved, not added as hypotheses.
All arrow/height, exponent and positive-orientation inputs remain explicit.  No source inhabitant is manufactured here. -/
noncomputable def SourceInput.ofSpinFlip
    {Ω : Type*} [MeasurableSpace Ω]
    (D : StationaryModel) (μ : Measure Ω) (arrows : Ω → Environment)
    (height : Ω → Lattice → ℤ)
    (harrows : AEMeasurable arrows μ) (hmap : Measure.map arrows μ = D.π)
    (hrep : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (beta : ℝ) (hbeta : 0 < beta) (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hrect : ∀ (x : Lattice) (t : ℝ) (d : Fin 4) (m : ℕ),
      32 ≤ t → μ {s | HasOrderedCrossings (height s) x (crossingN t) d 1 (2*m)} ≤
        ENNReal.ofReal (q^m))
    (harm : ∀ (x : ℝ × ℝ) (R r : ℝ) (m : ℕ),
      4 ≤ r → r ≤ R / 2 → ∀ hshift : r + 1 ≤ R - 1,
        μ {s | m ≤ continuousSignedK (height s) x r R hshift 1 (-1)} ≤
          ENNReal.ofReal (Real.rpow (r / R) (beta * (m : ℝ)^2)))
    (f : Ω → Ω) (hinv : Function.Involutive f) (hf : MeasurePreserving f μ μ)
    (hspin : ∀ s z, evenSpin (height (f s)) z = -evenSpin (height s) z) :
    SourceInput D μ arrows height where
  arrows_aemeasurable := harrows
  map_arrows := hmap
  heightRep_even := hrep
  beta := beta
  beta_pos := hbeta
  q := q
  q_pos := hq
  q_lt_one := hq1
  rectangle_plus := hrect
  rectangle_minus := by
    intro x t d m ht
    rw [measure_hasOrderedCrossings_neg_one_eq_one_of_spinFlip
      hinv hf height hspin x (crossingN t) d (2*m)]
    exact hrect x t d m ht
  arm_plus := harm
  arm_minus := by
    intro x R r m hr hrR hshift
    rw [measure_continuousSignedK_swap_of_spinFlip
      hinv hf height hspin x hshift m]
    exact harm x R r m hr hrR hshift

end

end UnpinnedDKKLM
end SquareIce
