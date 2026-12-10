import SquareIce.Probability.DCKMOStripFKG
import SquareIce.Probability.DCKMOBoundaryTraceLaw

/-!
# Absolute-height association on the strip

We identify the finite rectangular law with the exact nonnegative
boundary law of the absolute-height model. Thus the absolute-height
association used in DCKMO Lemma 3.7 holds for the actual strip law.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology
open SquareIce Environment InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.AbsoluteCrossingSelection SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.RaySpinka.DCKMOBoundaryPushing

namespace SquareIce.DCKMOStripBoundary

theorem oddParityPropagating_stripRectangle {l r : ℤ} {n : ℕ} (hn : 0 < n) :
    OddParityPropagating (stripRectangle l r n) := by
  intro x hx
  have hpar : (x.1.1 + x.1.2) % 2 ≠ 0 := fun h => hx (Int.even_iff.mpr h)
  have hrow := x.2.2
  change 0 ≤ x.1.2 ∧ x.1.2 ≤ (n : ℤ) at hrow
  by_cases htop : x.1.2 < (n : ℤ)
  · let y : stripRectangle l r n := ⟨north x.1, ⟨x.2.1, by
      change 0 ≤ x.1.2 + 1 ∧ x.1.2 + 1 ≤ (n : ℤ)
      omega⟩⟩
    refine ⟨y, Int.even_iff.mpr ?_, Or.inr (Or.inr (Or.inl rfl))⟩
    change (x.1.1 + (x.1.2 + 1)) % 2 = 0
    omega
  · let y : stripRectangle l r n := ⟨(x.1.1, x.1.2 - 1), ⟨x.2.1, by
      change 0 ≤ x.1.2 - 1 ∧ x.1.2 - 1 ≤ (n : ℤ)
      omega⟩⟩
    refine ⟨y, Int.even_iff.mpr ?_, Or.inr (Or.inr (Or.inr ?_))⟩
    · change (x.1.1 + (x.1.2 - 1)) % 2 = 0
      omega
    · exact Prod.ext rfl (by change x.1.2 - 1 + 1 = x.1.2; omega)

/-- On a strip rectangle of positive height, the two representations
of the exact nonnegative boundary law have the same signed heights. -/
noncomputable def stripExactBoundaryEquivSigned {l r : ℤ} {n : ℕ} (hn : 0 < n)
    (X : NonnegativeExactBoundary (stripRectangle l r n)) :
    heightsWithTrace X.B X.ξ ≃ SignedHom X.data where
  toFun f := by
    let g : PlanarHeight (stripRectangle l r n) :=
      ⟨f.1, fun {_ _} h => f.2.1 h, fun x hx =>
        Int.even_iff.mpr ((show f.1 x % 2 = _ from f.2.2.1 x).trans (Int.even_iff.mp hx))⟩
    exact ⟨g, (X.signedCondition_data_iff g).mpr f.2.2.2⟩
  invFun g := by
    refine ⟨g.1.1, fun {_ _} h => g.1.2.1 h, ?_, (X.signedCondition_data_iff g.1).mp g.2⟩
    intro x
    by_cases hx : EvenVertex x.1
    · exact (Int.even_iff.mp (g.1.2.2 x hx)).trans (Int.even_iff.mp hx).symm
    · have h := odd_height_value_of_oddParityPropagating (oddParityPropagating_stripRectangle hn) g.1 x hx
      have hs : Odd (x.1.1 + x.1.2) := Int.not_even_iff_odd.mp hx
      exact (Int.odd_iff.mp h).trans (Int.odd_iff.mp hs).symm
  left_inv _ := rfl
  right_inv _ := rfl

private theorem referenceStripProbability_window_absolute_fkg {n M : ℕ}
    (hn : 0 < n) {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ)) (hpos : ∀ x, 0 ≤ ref x)
    {l r u v : ℤ} (hl : l ≤ u) (hr : v ≤ r)
    (P Q : (stripRectangle u v n → ℤ) → Prop) (hP : Monotone P) (hQ : Monotone Q) :
    let μ : Measure (StripHeights ref) := referenceStripProbability href hpar hbound l r
    μ.real {h | P (fun x => |restrictToStripRectangle h.1 x|)} *
      μ.real {h | Q (fun x => |restrictToStripRectangle h.1 x|)} ≤
      μ.real {h | P (fun x => |restrictToStripRectangle h.1 x|) ∧ Q (fun x => |restrictToStripRectangle h.1 x|)} := by
  classical
  intro μ
  let D := stripRectangle l r n
  let B := stripRectangleBoundary l r n
  let f := restrictToStripRectangle (l := l) (r := r) ref
  let H := heightsWithTrace B f
  let i := Set.inclusion (stripRectangle_subset n hl hr)
  let _ : Fintype D := Fintype.ofFinite D
  let _ : Finite H := finite_heightsWithTrace_strip (fun _ hx => Or.inl (Or.inl hx))
    (fun x hx => hbound (Set.inclusion (stripRectangle_subset_stripFaces l r n) x) hx)
  have hf : f ∈ H := ⟨fun {_ _} h => href h,
    fun x => hpar (Set.inclusion (stripRectangle_subset_stripFaces l r n) x), fun _ _ => rfl⟩
  let _ : Nonempty H := ⟨⟨f, hf⟩⟩
  let X : NonnegativeExactBoundary D := ⟨B, f,
    fun x _ => hpos (Set.inclusion (stripRectangle_subset_stripFaces l r n) x)⟩
  let e : H ≃ SignedHom X.data := stripExactBoundaryEquivSigned hn X
  let _ : Admissible X.data := ⟨Finite.of_equiv H e, Nonempty.map e inferInstance⟩
  let E (R : (stripRectangle u v n → ℤ) → Prop) : Set (AbsoluteHom X.data) :=
    {p | R (p.1.1 ∘ i)}
  have hmass (R : (stripRectangle u v n → ℤ) → Prop) :
      μ.real {h | R (fun x => |restrictToStripRectangle h.1 x|)} = absoluteProbability X.data (E R) := by
    rw [referenceStripProbability_window href hpar hbound hl hr
      (fun g => R (fun x => |g x|)), ← signedAbsoluteProbability_eq_absoluteProbability,
      show signedAbsoluteProbability X.data (E R) = (planarSignedUniformMeasure X.data).real
        (absoluteOfSignedHom X.data ⁻¹' E R) from
        (planarSignedUniformMeasure_real X.data (absoluteOfSignedHom X.data ⁻¹' E R)).symm,
      planarSignedUniformMeasure_real_eq_natCard_div]
    have ev : {p : H // R (fun x => |p.1 (i x)|)} ≃
        (absoluteOfSignedHom X.data ⁻¹' E R : Set (SignedHom X.data)) :=
      e.subtypeEquiv (fun _ => Iff.rfl)
    change (Nat.card {p : H // R (fun x => |p.1 (i x)|)} : ℝ) / Nat.card H =
      (Nat.card (absoluteOfSignedHom X.data ⁻¹' E R : Set (SignedHom X.data)) : ℝ) /
        Nat.card (SignedHom X.data)
    rw [Nat.card_congr ev, Nat.card_congr e]
  rw [hmass P, hmass Q, hmass (fun g => P g ∧ Q g)]
  exact absoluteProbability_fkg X.data (fun _ _ hab h => hP (fun x => hab (i x)) h)
    (fun _ _ hab h => hQ (fun x => hab (i x)) h)

/-- Increasing events of the absolute heights on a finite window
are positively associated under the weak strip limit. -/
theorem referenceStripProbability_limit_absolute_fkg {n M : ℕ}
    (hn : 0 < n) {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ)) (hpos : ∀ x, 0 ≤ ref x)
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    {u v : ℤ} (huv : u ≤ v) (P Q : (stripRectangle u v n → ℤ) → Prop)
    (hP : Monotone P) (hQ : Monotone Q) :
    let μ : Measure (StripHeights ref) := ν
    μ.real {h | P (fun x => |restrictToStripRectangle h.1 x|)} *
      μ.real {h | Q (fun x => |restrictToStripRectangle h.1 x|)} ≤
      μ.real {h | P (fun x => |restrictToStripRectangle h.1 x|) ∧ Q (fun x => |restrictToStripRectangle h.1 x|)} := by
  intro μ
  let l (j : ℕ) := -(j : ℤ)
  let r (j : ℕ) := (j : ℤ)
  have hl : Tendsto l atTop atBot := tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop
  have ht (R : (stripRectangle u v n → ℤ) → Prop) :=
    referenceStripProbability_tendsto_window_of_rows href hpar hbound hφ hν href hpar (fun _ _ => rfl)
      l r hl hr huv (fun g => R (fun x => |g x|))
  apply le_of_tendsto_of_tendsto ((ht P).mul (ht Q)) (ht (fun g => P g ∧ Q g))
  filter_upwards [eventually_ge_atTop (u.natAbs + v.natAbs)] with j hj
  have hu : l j ≤ u := by dsimp only [l]; omega
  have hv : v ≤ r j := by dsimp only [r]; omega
  exact referenceStripProbability_window_absolute_fkg hn href hpar hbound hpos hu hv P Q hP hQ

/-- Association for absolute-height events obtained by increasing
the widths of their observation rectangles. -/
theorem referenceStripProbability_limit_absolute_fkg_iUnion {n M : ℕ}
    (hn : 0 < n) {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ)) (hpos : ∀ x, 0 ≤ ref x)
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    (P Q : (j : ℕ) → (stripRectangle (-(j : ℤ)) j n → ℤ) → Prop)
    (hP : ∀ j, Monotone (P j)) (hQ : ∀ j, Monotone (Q j)) :
    let A (j : ℕ) : Set (StripHeights ref) := {h | P j (fun x => |restrictToStripRectangle h.1 x|)}
    let B (j : ℕ) : Set (StripHeights ref) := {h | Q j (fun x => |restrictToStripRectangle h.1 x|)}
    let μ : Measure (StripHeights ref) := ν
    Monotone A → Monotone B →
      μ.real (⋃ j, A j) * μ.real (⋃ j, B j) ≤ μ.real ((⋃ j, A j) ∩ ⋃ j, B j) := by
  intro A B μ hA hB
  exact measureReal_mul_iUnion_le_inter_of_monotone μ hA hB
    (fun j => referenceStripProbability_limit_absolute_fkg hn href hpar hbound hpos hφ hν
      (by omega) (P j) (Q j) (hP j) (hQ j))

end SquareIce.DCKMOStripBoundary
