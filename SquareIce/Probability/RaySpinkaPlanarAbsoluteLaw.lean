import SquareIce.Probability.RaySpinkaFinite
import SquareIce.Probability.RaySpinkaGeneralHeight
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Probability.Distributions.Uniform

/-!
# Signed fibres of absolute heights on arbitrary finite planar domains

This is the planar form of DCHLRR, arXiv:1911.00092v2, equation (2.1).
A height is a function on the actual subtype `D`, with unit nearest-neighbour
jumps and the source's even-on-even parity convention.  Boundary data consist
of an arbitrary `κ` and disjoint `Bpos`, `Bsym`; `κ` is nonnegative on `Bpos`
and negation-symmetric on `Bsym`.  No torus, anchoring, simply-connectedness,
or particular finite configuration is used.

The signed fibre over an absolute profile is identified with Boolean signs on
ordinary nearest-neighbour positive-support components avoiding `Bpos`.
The absolute-value law under the uniform measure on any admissible `Hom` space
is consequently `2^k / |Hom|`.  This file does not assert FKG, CBC, or RSW.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce SquareIce.RaySpinka

namespace SquareIce.RaySpinkaPlanarAbsolute

open SquareIce.RaySpinkaGeneralHeight

noncomputable section

local instance planarAbsolutePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1600000

/-- The source parity normalization on an arbitrary planar domain. -/
def StandardParityOn (D : Set (ℤ × ℤ)) (h : D → ℤ) : Prop :=
  ∀ v, EvenVertex v.1 → Even (h v)

/-- A homomorphism height on precisely the vertices of `D`. -/
@[ext] structure PlanarHeight (D : Set (ℤ × ℤ)) where
  value : D → ℤ
  unit : IsHeightOn D value
  parity : StandardParityOn D value

/-- A nonnegative homomorphism height, used as an absolute-height profile. -/
abbrev PlanarProfile (D : Set (ℤ × ℤ)) :=
  {ξ : PlanarHeight D // ∀ v, 0 ≤ ξ.value v}

private lemma even_abs_of_even {z : ℤ} (hz : Even z) : Even |z| := by
  rcases hz with ⟨a, ha⟩
  refine ⟨|a|, ?_⟩
  rw [ha]
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ a + a)]
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith : a + a ≤ 0)]
    simp

private lemma abs_abs_sub_of_abs_sub_eq_one {a b : ℤ}
    (hab : |a - b| = 1) : |(|a| - |b|)| = 1 := by
  rcases abs_cases a with ha | ha <;>
  rcases abs_cases b with hb | hb <;>
  rcases abs_cases (a - b) with hs | hs <;>
  rcases abs_cases (|a| - |b|) with ht | ht <;> omega

/-- Pointwise absolute value is again a nonnegative homomorphism height. -/
def absoluteHeight {D : Set (ℤ × ℤ)} (h : PlanarHeight D) : PlanarProfile D :=
  ⟨⟨fun v => |h.value v|, fun _ _ hvw =>
      abs_abs_sub_of_abs_sub_eq_one (h.unit hvw),
    fun v hv => even_abs_of_even (h.parity v hv)⟩, fun _ => abs_nonneg _⟩

@[simp] lemma absoluteHeight_apply {D : Set (ℤ × ℤ)}
    (h : PlanarHeight D) (v : D) :
    (absoluteHeight h).1.value v = |h.value v| := rfl

/-- The positive support use ordinary `ℤ²` nearest-neighbour connectivity. -/
abbrev positiveSupport {D : Set (ℤ × ℤ)} (ξ : PlanarProfile D) : Set D :=
  {v | 0 < ξ.1.value v}

/-- The induced positive-support graph. -/
abbrev positiveSupportGraph {D : Set (ℤ × ℤ)} (ξ : PlanarProfile D) :
    SimpleGraph (positiveSupport ξ) :=
  (latticeGraph.induce D).induce (positiveSupport ξ)

/-- Ordinary connected components of the positive support. -/
abbrev SignComponent {D : Set (ℤ × ℤ)} (ξ : PlanarProfile D) :=
  (positiveSupportGraph ξ).ConnectedComponent

/-- Convert a Boolean component sign to `±1`. -/
def componentSign {D : Set (ℤ × ℤ)} {ξ : PlanarProfile D}
    (σ : SignComponent ξ → Bool) (c : SignComponent ξ) : ℤ :=
  if σ c then 1 else -1

@[simp] lemma abs_componentSign {D : Set (ℤ × ℤ)} {ξ : PlanarProfile D}
    (σ : SignComponent ξ → Bool) (c : SignComponent ξ) :
    |componentSign σ c| = 1 := by
  simp [componentSign]
  split <;> norm_num

private lemma abs_signed_sub_of_abs_sub_eq_one {a b sa sb : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsa : |sa| = 1) (hsb : |sb| = 1)
    (hs : 0 < a → 0 < b → sa = sb) (hab : |a - b| = 1) :
    |(if 0 < a then sa * a else 0) - (if 0 < b then sb * b else 0)| = 1 := by
  by_cases ha0 : 0 < a
  · by_cases hb0 : 0 < b
    · rw [if_pos ha0, if_pos hb0, hs ha0 hb0, ← mul_sub, abs_mul, hsb, one_mul]
      exact hab
    · have hbz : b = 0 := le_antisymm (le_of_not_gt hb0) hb
      subst b
      simp only [if_pos ha0, if_neg (by omega : ¬0 < (0 : ℤ)), sub_zero,
        abs_mul, hsa, one_mul]
      simpa using hab
  · have haz : a = 0 := le_antisymm (le_of_not_gt ha0) ha
    subst a
    by_cases hb0 : 0 < b
    · simp only [if_neg (by omega : ¬0 < (0 : ℤ)), if_pos hb0, zero_sub,
        abs_neg, abs_mul, hsb, one_mul]
      simpa using hab
    · have hbz : b = 0 := le_antisymm (le_of_not_gt hb0) hb
      subst b
      simp at hab

/-- Reconstruction from one sign for every positive-support component. -/
def signedValue {D : Set (ℤ × ℤ)} (ξ : PlanarProfile D)
    (σ : SignComponent ξ → Bool) (v : D) : ℤ :=
  if hv : 0 < ξ.1.value v then
    componentSign σ ((positiveSupportGraph ξ).connectedComponentMk ⟨v, hv⟩) *
      ξ.1.value v
  else 0

/-- The reconstructed field has unit jumps and the source parity. -/
def signedHeight {D : Set (ℤ × ℤ)} (ξ : PlanarProfile D)
    (σ : SignComponent ξ → Bool) : PlanarHeight D where
  value := signedValue ξ σ
  unit := by
    intro u v huv
    have hnonnegU := ξ.2 u
    have hnonnegV := ξ.2 v
    have hstep : |ξ.1.value u - ξ.1.value v| = 1 := ξ.1.unit huv
    by_cases hu : 0 < ξ.1.value u
    · by_cases hv : 0 < ξ.1.value v
      · have hadj : (positiveSupportGraph ξ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
        have hc := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
        have hs : componentSign σ ((positiveSupportGraph ξ).connectedComponentMk
              ⟨u, hu⟩) = componentSign σ ((positiveSupportGraph ξ).connectedComponentMk
              ⟨v, hv⟩) := by rw [hc]
        have hrec := abs_signed_sub_of_abs_sub_eq_one
          (sa := componentSign σ ((positiveSupportGraph ξ).connectedComponentMk ⟨u, hu⟩))
          (sb := componentSign σ ((positiveSupportGraph ξ).connectedComponentMk ⟨v, hv⟩))
          hnonnegU hnonnegV (abs_componentSign σ _) (abs_componentSign σ _)
          (fun _ _ => hs) hstep
        rw [if_pos hu, if_pos hv] at hrec
        unfold signedValue
        rw [dif_pos hu, dif_pos hv]
        exact hrec
      · have hrec := abs_signed_sub_of_abs_sub_eq_one
          (sa := componentSign σ ((positiveSupportGraph ξ).connectedComponentMk ⟨u, hu⟩))
          (sb := componentSign σ ((positiveSupportGraph ξ).connectedComponentMk ⟨u, hu⟩))
          hnonnegU hnonnegV (abs_componentSign σ _) (abs_componentSign σ _)
          (fun _ hv' => (hv hv').elim) hstep
        rw [if_pos hu, if_neg hv] at hrec
        unfold signedValue
        rw [dif_pos hu, dif_neg hv]
        exact hrec
    · by_cases hv : 0 < ξ.1.value v
      · have hrec := abs_signed_sub_of_abs_sub_eq_one
          (sa := componentSign σ ((positiveSupportGraph ξ).connectedComponentMk ⟨v, hv⟩))
          (sb := componentSign σ ((positiveSupportGraph ξ).connectedComponentMk ⟨v, hv⟩))
          hnonnegU hnonnegV (abs_componentSign σ _) (abs_componentSign σ _)
          (fun hu' _ => (hu hu').elim) hstep
        rw [if_neg hu, if_pos hv] at hrec
        unfold signedValue
        rw [dif_neg hu, dif_pos hv]
        exact hrec
      · have hu0 : ξ.1.value u = 0 := le_antisymm (le_of_not_gt hu) hnonnegU
        have hv0 : ξ.1.value v = 0 := le_antisymm (le_of_not_gt hv) hnonnegV
        rw [hu0, hv0, sub_self, abs_zero] at hstep
        norm_num at hstep
  parity := by
    intro v hv
    unfold signedValue
    by_cases hp : 0 < ξ.1.value v
    · rw [dif_pos hp]
      exact (ξ.1.parity v hv).mul_left _
    · rw [dif_neg hp]
      simp

@[simp] lemma signedHeight_apply {D : Set (ℤ × ℤ)} (ξ : PlanarProfile D)
    (σ : SignComponent ξ → Bool) (v : D) :
    (signedHeight ξ σ).value v = signedValue ξ σ v := rfl

/-- Reconstruction has the prescribed absolute profile. -/
theorem absoluteHeight_signedHeight {D : Set (ℤ × ℤ)} (ξ : PlanarProfile D)
    (σ : SignComponent ξ → Bool) : absoluteHeight (signedHeight ξ σ) = ξ := by
  apply Subtype.ext
  apply PlanarHeight.ext
  funext v
  change |signedValue ξ σ v| = ξ.1.value v
  unfold signedValue
  by_cases hv : 0 < ξ.1.value v
  · rw [dif_pos hv, abs_mul, abs_componentSign, one_mul, abs_of_pos hv]
  · rw [dif_neg hv]
    have hz : ξ.1.value v = 0 := le_antisymm (le_of_not_gt hv) (ξ.2 v)
    simp [hz]

/-- Every signed height with a prescribed absolute profile. -/
abbrev AbsoluteFiber {D : Set (ℤ × ℤ)} (ξ : PlanarProfile D) :=
  {h : PlanarHeight D // absoluteHeight h = ξ}

/-- A reconstructed signed height, viewed in its absolute fibre. -/
abbrev fiberOfSign {D : Set (ℤ × ℤ)} (ξ : PlanarProfile D)
    (σ : SignComponent ξ → Bool) : AbsoluteFiber ξ :=
  ⟨signedHeight ξ σ, absoluteHeight_signedHeight ξ σ⟩

lemma fiber_abs_at {D : Set (ℤ × ℤ)} {ξ : PlanarProfile D}
    (h : AbsoluteFiber ξ) (v : D) :
    |h.1.value v| = ξ.1.value v := by
  exact congrArg (fun p : PlanarProfile D => p.1.value v) h.2

private lemma positive_iff_of_unit_abs {a b x y : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hax : |a| = x) (hby : |b| = y)
    (hab : |a - b| = 1) : 0 < a ↔ 0 < b := by
  constructor
  · intro ha
    by_contra hb
    have hb' : b ≤ 0 := le_of_not_gt hb
    rw [abs_of_pos ha] at hax
    rw [abs_of_nonpos hb'] at hby
    rw [abs_of_pos (show 0 < a - b by omega)] at hab
    omega
  · intro hb
    by_contra ha
    have ha' : a ≤ 0 := le_of_not_gt ha
    rw [abs_of_pos hb] at hby
    rw [abs_of_nonpos ha'] at hax
    rw [abs_of_neg (show a - b < 0 by omega)] at hab
    omega

/-- Signs cannot change along an edge of the positive-support graph. -/
lemma fiber_positive_iff_of_adj {D : Set (ℤ × ℤ)} {ξ : PlanarProfile D}
    (h : AbsoluteFiber ξ) {u v : positiveSupport ξ}
    (huv : (positiveSupportGraph ξ).Adj u v) :
    (0 < h.1.value u.1) ↔ (0 < h.1.value v.1) := by
  exact positive_iff_of_unit_abs u.2 v.2 (fiber_abs_at h u.1) (fiber_abs_at h v.1)
    (h.1.unit huv)

/-- Signs are constant on a positive-support component. -/
lemma fiber_positive_iff_of_reachable {D : Set (ℤ × ℤ)} {ξ : PlanarProfile D}
    (h : AbsoluteFiber ξ) {u v : positiveSupport ξ}
    (huv : (positiveSupportGraph ξ).Reachable u v) :
    (0 < h.1.value u.1) ↔ (0 < h.1.value v.1) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at huv
  induction huv with
  | refl => rfl
  | tail huv hstep ih => exact ih.trans (fiber_positive_iff_of_adj h hstep)

/-- Extract the Boolean sign of every positive-support component. -/
def fiberSign {D : Set (ℤ × ℤ)} {ξ : PlanarProfile D}
    (h : AbsoluteFiber ξ) : SignComponent ξ → Bool :=
  Quot.lift (fun u : positiveSupport ξ => decide (0 < h.1.value u.1)) (by
    intro u v huv
    rw [decide_eq_decide]
    exact fiber_positive_iff_of_reachable h huv)

@[simp] lemma fiberSign_mk {D : Set (ℤ × ℤ)} {ξ : PlanarProfile D}
    (h : AbsoluteFiber ξ) (u : positiveSupport ξ) :
    fiberSign h ((positiveSupportGraph ξ).connectedComponentMk u) =
      decide (0 < h.1.value u.1) := rfl

lemma signedHeight_at_positive {D : Set (ℤ × ℤ)} (ξ : PlanarProfile D)
    (σ : SignComponent ξ → Bool) (u : positiveSupport ξ) :
    (signedHeight ξ σ).value u.1 =
      componentSign σ ((positiveSupportGraph ξ).connectedComponentMk u) *
        ξ.1.value u.1 := by
  change signedValue ξ σ u.1 = _
  unfold signedValue
  have hu : 0 < ξ.1.value u.1 := u.2
  rw [dif_pos hu]

/-- Extraction after reconstruction is the identity on signs. -/
lemma fiberSign_fiberOfSign {D : Set (ℤ × ℤ)} (ξ : PlanarProfile D)
    (σ : SignComponent ξ → Bool) : fiberSign (fiberOfSign ξ σ) = σ := by
  funext c
  refine SimpleGraph.ConnectedComponent.ind (fun u => ?_) c
  rw [fiberSign_mk]
  change decide (0 < (signedHeight ξ σ).value u.1) =
    σ ((positiveSupportGraph ξ).connectedComponentMk u)
  rw [signedHeight_at_positive]
  generalize hcc : (positiveSupportGraph ξ).connectedComponentMk u = d
  cases hs : σ d
  · have hu : 0 < ξ.1.value u.1 := u.2
    have hn : ¬0 < (-1 : ℤ) * ξ.1.value u.1 := by nlinarith
    have hsign : componentSign σ d = -1 := by simp [componentSign, hs]
    rw [hsign, decide_eq_false hn]
  · have hu : 0 < ξ.1.value u.1 := u.2
    have hp : 0 < (1 : ℤ) * ξ.1.value u.1 := by simpa using hu
    have hsign : componentSign σ d = 1 := by simp [componentSign, hs]
    rw [hsign, decide_eq_true hp]

/-- Reconstructing from the signs of a lift returns that lift. -/
lemma signedHeight_fiberSign {D : Set (ℤ × ℤ)} {ξ : PlanarProfile D}
    (h : AbsoluteFiber ξ) : signedHeight ξ (fiberSign h) = h.1 := by
  apply PlanarHeight.ext
  funext v
  change signedValue ξ (fiberSign h) v = h.1.value v
  unfold signedValue
  by_cases hv : 0 < ξ.1.value v
  · rw [dif_pos hv]
    let u : positiveSupport ξ := ⟨v, hv⟩
    change componentSign (fiberSign h) ((positiveSupportGraph ξ).connectedComponentMk u) *
      ξ.1.value u.1 = h.1.value v
    have hc : componentSign (fiberSign h) ((positiveSupportGraph ξ).connectedComponentMk u) =
        (if decide (0 < h.1.value u.1) then (1 : ℤ) else -1) :=
      congrArg (fun b : Bool => if b then (1 : ℤ) else -1) (fiberSign_mk h u)
    rw [hc]
    have habs := fiber_abs_at h v
    by_cases hp : 0 < h.1.value v
    · have heq : ξ.1.value v = h.1.value v := by
        rw [← habs, abs_of_pos hp]
      have hdec : decide (0 < h.1.value u.1) = true := decide_eq_true hp
      simp only [hdec, if_true, one_mul]
      exact heq
    · have heq : -ξ.1.value v = h.1.value v := by
        rw [← habs, abs_of_nonpos (le_of_not_gt hp)]
        simp
      have hdec : decide (0 < h.1.value u.1) = false := decide_eq_false hp
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
      exact heq
  · rw [dif_neg hv]
    have hz : ξ.1.value v = 0 := le_antisymm (le_of_not_gt hv) (ξ.2 v)
    have hzero : h.1.value v = 0 := abs_eq_zero.mp ((fiber_abs_at h v).trans hz)
    exact hzero.symm

/-- The exact independent-component sign dictionary. -/
def absoluteFiberEquiv {D : Set (ℤ × ℤ)} [Fintype D] (ξ : PlanarProfile D) :
    AbsoluteFiber ξ ≃ (SignComponent ξ → Bool) where
  toFun := fiberSign
  invFun := fiberOfSign ξ
  left_inv h := Subtype.ext (signedHeight_fiberSign h)
  right_inv σ := fiberSign_fiberOfSign ξ σ

noncomputable instance absoluteFiberFintype {D : Set (ℤ × ℤ)} [Fintype D]
    (ξ : PlanarProfile D) : Fintype (AbsoluteFiber ξ) :=
  Fintype.ofEquiv _ (absoluteFiberEquiv ξ).symm

/-- Every absolute fibre has `2^k` elements. -/
theorem card_absoluteFiber {D : Set (ℤ × ℤ)} [Fintype D] (ξ : PlanarProfile D) :
    Fintype.card (AbsoluteFiber ξ) = 2 ^ Fintype.card (SignComponent ξ) := by
  rw [Fintype.card_congr (absoluteFiberEquiv ξ), Fintype.card_fun,
    Fintype.card_bool]

/-- A positive component is wired when it meets the positive boundary set. -/
def ComponentTouches {D : Set (ℤ × ℤ)} (ξ : PlanarProfile D)
    (Bpos : Set D) (c : SignComponent ξ) : Prop :=
  ∃ u : positiveSupport ξ, u.1 ∈ Bpos ∧
    (positiveSupportGraph ξ).connectedComponentMk u = c

/-- Components whose signs remain free after nonnegative boundary wiring. -/
abbrev FreeComponent {D : Set (ℤ × ℤ)} (ξ : PlanarProfile D)
    (Bpos : Set D) := {c : SignComponent ξ // ¬ComponentTouches ξ Bpos c}

/-- Extend free signs by forcing every wired component to be positive. -/
def extendBoundarySign {D : Set (ℤ × ℤ)} {ξ : PlanarProfile D}
    {Bpos : Set D} (τ : FreeComponent ξ Bpos → Bool) : SignComponent ξ → Bool :=
  fun c => if hc : ComponentTouches ξ Bpos c then true else τ ⟨c, hc⟩

@[simp] lemma extendBoundarySign_of_touches {D : Set (ℤ × ℤ)}
    {ξ : PlanarProfile D} {Bpos : Set D} (τ : FreeComponent ξ Bpos → Bool)
    {c : SignComponent ξ} (hc : ComponentTouches ξ Bpos c) :
    extendBoundarySign τ c = true := by
  simp [extendBoundarySign, hc]

@[simp] lemma extendBoundarySign_of_free {D : Set (ℤ × ℤ)}
    {ξ : PlanarProfile D} {Bpos : Set D} (τ : FreeComponent ξ Bpos → Bool)
    (c : FreeComponent ξ Bpos) : extendBoundarySign τ c.1 = τ c := by
  simp [extendBoundarySign, c.2]

/-- Signed lifts which are nonnegative on `Bpos`. -/
abbrev WiredFiber {D : Set (ℤ × ℤ)} (ξ : PlanarProfile D) (Bpos : Set D) :=
  {h : AbsoluteFiber ξ // ∀ v ∈ Bpos, 0 ≤ h.1.value v}

/-- The wired sign of a free component. -/
abbrev wiredSign {D : Set (ℤ × ℤ)} {ξ : PlanarProfile D} {Bpos : Set D}
    (h : WiredFiber ξ Bpos) : FreeComponent ξ Bpos → Bool :=
  fun c => fiberSign h.1 c.1

lemma fiberSign_eq_true_of_touches {D : Set (ℤ × ℤ)} {ξ : PlanarProfile D}
    {Bpos : Set D} (h : WiredFiber ξ Bpos) {c : SignComponent ξ}
    (hc : ComponentTouches ξ Bpos c) : fiberSign h.1 c = true := by
  obtain ⟨u, huB, rfl⟩ := hc
  rw [fiberSign_mk]
  apply decide_eq_true
  have hnonneg := h.2 u.1 huB
  have habs := fiber_abs_at h.1 u.1
  have hu : 0 < ξ.1.value u.1 := u.2
  rw [abs_of_nonneg hnonneg] at habs
  omega

/-- Reconstruct a wired lift from its free signs. -/
def wiredFiberOfSign {D : Set (ℤ × ℤ)} (ξ : PlanarProfile D)
    (Bpos : Set D) (τ : FreeComponent ξ Bpos → Bool) : WiredFiber ξ Bpos := by
  let σ : SignComponent ξ → Bool := extendBoundarySign τ
  refine ⟨fiberOfSign ξ σ, ?_⟩
  intro v hvB
  by_cases hv : 0 < ξ.1.value v
  · let u : positiveSupport ξ := ⟨v, hv⟩
    have ht : ComponentTouches ξ Bpos ((positiveSupportGraph ξ).connectedComponentMk u) :=
      ⟨u, hvB, rfl⟩
    have hs : σ ((positiveSupportGraph ξ).connectedComponentMk u) = true :=
      extendBoundarySign_of_touches τ ht
    change 0 ≤ (signedHeight ξ σ).value u.1
    rw [signedHeight_at_positive]
    generalize (positiveSupportGraph ξ).connectedComponentMk u = d at hs ⊢
    simpa [componentSign, hs] using hv.le
  · change 0 ≤ signedValue ξ σ v
    unfold signedValue
    rw [dif_neg hv]

/-- The `Bpos`-restricted fibre has signs only on components avoiding `Bpos`. -/
def wiredFiberEquiv {D : Set (ℤ × ℤ)} [Fintype D]
    (ξ : PlanarProfile D) (Bpos : Set D) :
    WiredFiber ξ Bpos ≃ (FreeComponent ξ Bpos → Bool) where
  toFun := wiredSign
  invFun := wiredFiberOfSign ξ Bpos
  left_inv h := by
    apply Subtype.ext
    change fiberOfSign ξ (extendBoundarySign (wiredSign h)) = h.1
    apply (absoluteFiberEquiv ξ).injective
    change fiberSign (fiberOfSign ξ (extendBoundarySign (wiredSign h))) = fiberSign h.1
    rw [fiberSign_fiberOfSign]
    funext c
    by_cases hc : ComponentTouches ξ Bpos c
    · rw [extendBoundarySign_of_touches _ hc]
      exact (fiberSign_eq_true_of_touches h hc).symm
    · exact extendBoundarySign_of_free (wiredSign h) ⟨c, hc⟩
  right_inv τ := by
    funext c
    change fiberSign (fiberOfSign ξ (extendBoundarySign τ)) c.1 = τ c
    rw [fiberSign_fiberOfSign]
    exact extendBoundarySign_of_free τ c

noncomputable instance wiredFiberFintype {D : Set (ℤ × ℤ)} [Fintype D]
    (ξ : PlanarProfile D) (Bpos : Set D) : Fintype (WiredFiber ξ Bpos) :=
  Fintype.ofEquiv _ (wiredFiberEquiv ξ Bpos).symm

/-- Exactly `2^k` signed lifts remain after nonnegative boundary wiring. -/
theorem card_wiredFiber {D : Set (ℤ × ℤ)} [Fintype D]
    (ξ : PlanarProfile D) (Bpos : Set D) :
    Fintype.card (WiredFiber ξ Bpos) = 2 ^ Fintype.card (FreeComponent ξ Bpos) := by
  rw [Fintype.card_congr (wiredFiberEquiv ξ Bpos), Fintype.card_fun,
    Fintype.card_bool]

/-- `|h|`-adapted boundary data. Outside `Bpos ∪ Bsym`, `κ` is ignored. -/
structure AdaptedBoundary (D : Set (ℤ × ℤ)) where
  κ : D → Set ℤ
  Bpos : Set D
  Bsym : Set D
  disjoint : Disjoint Bpos Bsym
  positive : ∀ v : D, v ∈ Bpos → κ v ⊆ Set.Ici 0
  symmetric : ∀ v : D, v ∈ Bsym → κ v = -κ v

namespace AdaptedBoundary

variable {D : Set (ℤ × ℤ)} (K : AdaptedBoundary D)

/-- The constrained part of the domain. -/
def boundary : Set D := K.Bpos ∪ K.Bsym

lemma neg_mem_κ {v : D} (hv : v ∈ K.Bsym) {z : ℤ}
    (hz : z ∈ K.κ v) : -z ∈ K.κ v := by
  rw [K.symmetric v hv]
  exact Set.neg_mem_neg.mpr hz

/-- On the symmetric part, `κ` sees only the absolute value. -/
lemma abs_mem_κ_iff {v : D} (hv : v ∈ K.Bsym) (z : ℤ) :
    |z| ∈ K.κ v ↔ z ∈ K.κ v := by
  constructor
  · intro hz
    rcases le_total 0 z with hzn | hzn
    · rwa [abs_of_nonneg hzn] at hz
    · rw [abs_of_nonpos hzn] at hz
      have hneg := K.neg_mem_κ hv hz
      simpa using hneg
  · intro hz
    rcases le_total 0 z with hzn | hzn
    · rwa [abs_of_nonneg hzn]
    · rw [abs_of_nonpos hzn]
      exact K.neg_mem_κ hv hz

end AdaptedBoundary

/-- Signed heights satisfying every adapted boundary constraint. -/
def SignedAdaptedCondition {D : Set (ℤ × ℤ)} (K : AdaptedBoundary D)
    (h : PlanarHeight D) : Prop :=
  ∀ v ∈ K.boundary, h.value v ∈ K.κ v

/-- Nonnegative profiles satisfying the same boundary constraints. -/
def AbsoluteAdaptedCondition {D : Set (ℤ × ℤ)} (K : AdaptedBoundary D)
    (ξ : PlanarProfile D) : Prop :=
  ∀ v ∈ K.boundary, ξ.1.value v ∈ K.κ v

/-- Signed compatibility is profile compatibility plus nonnegative `Bpos`. -/
theorem signedAdaptedCondition_iff {D : Set (ℤ × ℤ)} (K : AdaptedBoundary D)
    (h : PlanarHeight D) : SignedAdaptedCondition K h ↔
      AbsoluteAdaptedCondition K (absoluteHeight h) ∧
        ∀ v ∈ K.Bpos, 0 ≤ h.value v := by
  constructor
  · intro hh
    have hp : ∀ v ∈ K.Bpos, 0 ≤ h.value v := by
      intro v hv
      exact K.positive v hv (hh v (Or.inl hv))
    refine ⟨?_, hp⟩
    intro v hv
    rcases hv with hvpos | hvsym
    · change |h.value v| ∈ K.κ v
      rw [abs_of_nonneg (hp v hvpos)]
      exact hh v (Or.inl hvpos)
    · exact (K.abs_mem_κ_iff hvsym _).mpr (hh v (Or.inr hvsym))
  · rintro ⟨habs, hp⟩ v hv
    rcases hv with hvpos | hvsym
    · have ha := habs v (Or.inl hvpos)
      change |h.value v| ∈ K.κ v at ha
      rwa [abs_of_nonneg (hp v hvpos)] at ha
    · have ha := habs v (Or.inr hvsym)
      exact (K.abs_mem_κ_iff hvsym _).mp ha

/-- The actual finite-volume `Hom(D,B,κ)` sector, before admissibility. -/
abbrev AdaptedHom {D : Set (ℤ × ℤ)} (K : AdaptedBoundary D) :=
  {h : PlanarHeight D // SignedAdaptedCondition K h}

/-- The compatible nonnegative absolute profiles. -/
abbrev AdaptedProfile {D : Set (ℤ × ℤ)} (K : AdaptedBoundary D) :=
  {ξ : PlanarProfile D // AbsoluteAdaptedCondition K ξ}

/-- The absolute profile of an adapted signed height. -/
def profileOfHom {D : Set (ℤ × ℤ)} {K : AdaptedBoundary D}
    (h : AdaptedHom K) : AdaptedProfile K :=
  ⟨absoluteHeight h.1, ((signedAdaptedCondition_iff K h.1).mp h.2).1⟩

lemma adaptedHom_nonneg {D : Set (ℤ × ℤ)} {K : AdaptedBoundary D}
    (h : AdaptedHom K) : ∀ v ∈ K.Bpos, 0 ≤ h.1.value v :=
  ((signedAdaptedCondition_iff K h.1).mp h.2).2

/-- The adapted fibre identified with the wired absolute fibre. -/
def adaptedFiberWiredEquiv {D : Set (ℤ × ℤ)} [Fintype D]
    (K : AdaptedBoundary D) (ξ : AdaptedProfile K) :
    {h : AdaptedHom K // profileOfHom h = ξ} ≃ WiredFiber ξ.1 K.Bpos where
  toFun q :=
    ⟨⟨q.1.1, congrArg (fun p : AdaptedProfile K => p.1) q.2⟩,
      adaptedHom_nonneg q.1⟩
  invFun h := by
    have habs : AbsoluteAdaptedCondition K (absoluteHeight h.1.1) := by
      intro v hv
      change |h.1.1.value v| ∈ K.κ v
      rw [fiber_abs_at h.1 v]
      exact ξ.2 v hv
    have hsigned : SignedAdaptedCondition K h.1.1 :=
      (signedAdaptedCondition_iff K h.1.1).mpr ⟨habs, h.2⟩
    have hp : profileOfHom (⟨h.1.1, hsigned⟩ : AdaptedHom K) = ξ := by
      apply Subtype.ext
      exact h.1.2
    exact ⟨(⟨h.1.1, hsigned⟩ : AdaptedHom K), hp⟩
  left_inv q := Subtype.ext (Subtype.ext rfl)
  right_inv h := Subtype.ext (Subtype.ext rfl)

/-- All compatible signed heights are the disjoint union of profile fibres. -/
def adaptedHomEquiv {D : Set (ℤ × ℤ)} [Fintype D] (K : AdaptedBoundary D) :
    AdaptedHom K ≃
      (Σ ξ : AdaptedProfile K, WiredFiber ξ.1 K.Bpos) :=
  (Equiv.sigmaFiberEquiv (@profileOfHom _ K)).symm.trans
    (Equiv.sigmaCongrRight (adaptedFiberWiredEquiv K))

/-- Every compatible profile has at least one signed lift. -/
theorem existsHom_profile {D : Set (ℤ × ℤ)} [Fintype D]
    (K : AdaptedBoundary D) (ξ : AdaptedProfile K) :
    ∃ h : AdaptedHom K, profileOfHom h = ξ := by
  let τ : FreeComponent ξ.1 K.Bpos → Bool := fun _ => true
  let h := (adaptedFiberWiredEquiv K ξ).symm (wiredFiberOfSign ξ.1 K.Bpos τ)
  exact ⟨h.1, h.2⟩

noncomputable instance adaptedHomFintype {D : Set (ℤ × ℤ)} [Fintype D]
    (K : AdaptedBoundary D) [Finite (AdaptedHom K)] : Fintype (AdaptedHom K) :=
  Fintype.ofFinite _

/-- The exact power-of-two multiplicity of an adapted absolute profile. -/
def adaptedProfileWeight {D : Set (ℤ × ℤ)} [Fintype D]
    {K : AdaptedBoundary D} (ξ : AdaptedProfile K) : ℕ :=
  2 ^ Fintype.card (FreeComponent ξ.1 K.Bpos)

/-- Every `|h|=ξ` fibre has cardinality `2^k(ξ)`. -/
theorem card_adaptedFiber {D : Set (ℤ × ℤ)} [Fintype D]
    (K : AdaptedBoundary D) [Finite (AdaptedHom K)] (ξ : AdaptedProfile K) :
    Fintype.card {h : AdaptedHom K // profileOfHom h = ξ} =
      adaptedProfileWeight ξ := by
  rw [Fintype.card_congr (adaptedFiberWiredEquiv K ξ)]
  exact card_wiredFiber ξ.1 K.Bpos

/-- Admissibility transports to the compatible absolute-profile type. -/
noncomputable instance adaptedProfileFinite {D : Set (ℤ × ℤ)} [Fintype D]
    (K : AdaptedBoundary D) [Finite (AdaptedHom K)] : Finite (AdaptedProfile K) :=
  Finite.of_surjective (@profileOfHom _ K) (fun ξ => existsHom_profile K ξ)

noncomputable instance adaptedProfileFintype {D : Set (ℤ × ℤ)} [Fintype D]
    (K : AdaptedBoundary D) [Finite (AdaptedHom K)] : Fintype (AdaptedProfile K) :=
  Fintype.ofFinite _

/-- The signed partition function is the sum of all component weights. -/
theorem card_adaptedHom {D : Set (ℤ × ℤ)} [Fintype D]
    (K : AdaptedBoundary D) [Finite (AdaptedHom K)] :
    Fintype.card (AdaptedHom K) = ∑ ξ : AdaptedProfile K, adaptedProfileWeight ξ := by
  rw [Fintype.card_congr (adaptedHomEquiv K), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro ξ _
  exact card_wiredFiber ξ.1 K.Bpos

/-- Discrete measurable structures on admissible finite height/profile spaces. -/
instance adaptedHomMeasurableSpace {D : Set (ℤ × ℤ)} [Fintype D]
    (K : AdaptedBoundary D) : MeasurableSpace (AdaptedHom K) := ⊤

instance adaptedHomMeasurableSingletonClass {D : Set (ℤ × ℤ)} [Fintype D]
    (K : AdaptedBoundary D) : MeasurableSingletonClass (AdaptedHom K) := ⟨fun _ => trivial⟩

instance adaptedProfileMeasurableSpace {D : Set (ℤ × ℤ)} [Fintype D]
    (K : AdaptedBoundary D) : MeasurableSpace (AdaptedProfile K) := ⊤

instance adaptedProfileMeasurableSingletonClass {D : Set (ℤ × ℤ)} [Fintype D]
    (K : AdaptedBoundary D) : MeasurableSingletonClass (AdaptedProfile K) := ⟨fun _ => trivial⟩

/-- Uniform law on an admissible planar `Hom(D,B,κ)`. -/
noncomputable def uniformHomLaw {D : Set (ℤ × ℤ)} [Fintype D]
    (K : AdaptedBoundary D) [Finite (AdaptedHom K)] [Nonempty (AdaptedHom K)] :
    PMF (AdaptedHom K) :=
  PMF.uniformOfFintype _

/-- Pushforward of the uniform signed law under `h ↦ |h|`. -/
noncomputable def absoluteProfileLaw {D : Set (ℤ × ℤ)} [Fintype D]
    (K : AdaptedBoundary D) [Finite (AdaptedHom K)] [Nonempty (AdaptedHom K)] :
    PMF (AdaptedProfile K) :=
  (uniformHomLaw K).map profileOfHom

/-- DCHLRR equation (2.1), normalized by the actual signed `Hom` cardinality. -/
theorem absoluteProfileLaw_apply {D : Set (ℤ × ℤ)} [Fintype D]
    (K : AdaptedBoundary D) [Finite (AdaptedHom K)] [Nonempty (AdaptedHom K)]
    (ξ : AdaptedProfile K) :
    absoluteProfileLaw K ξ =
      (adaptedProfileWeight ξ : ℝ≥0∞) / (Fintype.card (AdaptedHom K) : ℝ≥0∞) := by
  rw [← PMF.toMeasure_apply_singleton _ ξ (MeasurableSet.singleton _)]
  rw [absoluteProfileLaw, PMF.toMeasure_map_apply _ _ _ (by fun_prop)
    (MeasurableSet.singleton _)]
  have hpre : profileOfHom ⁻¹' ({ξ} : Set (AdaptedProfile K)) =
      {h | profileOfHom h = ξ} := by ext h; rfl
  rw [hpre, uniformHomLaw, PMF.toMeasure_uniformOfFintype_apply _ (by trivial)]
  have hc := card_adaptedFiber K ξ
  exact congrArg (fun n : ℕ => (n : ℝ≥0∞) / (Fintype.card (AdaptedHom K) : ℝ≥0∞)) hc

/-- Real-valued form of the source probability formula. -/
theorem absoluteProfileLaw_apply_toReal {D : Set (ℤ × ℤ)} [Fintype D]
    (K : AdaptedBoundary D) [Finite (AdaptedHom K)] [Nonempty (AdaptedHom K)]
    (ξ : AdaptedProfile K) :
    (absoluteProfileLaw K ξ).toReal =
      (adaptedProfileWeight ξ : ℝ) / (Fintype.card (AdaptedHom K) : ℝ) := by
  rw [absoluteProfileLaw_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

end
end SquareIce.RaySpinkaPlanarAbsolute
