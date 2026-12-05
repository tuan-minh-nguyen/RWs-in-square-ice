import SquareIce.Probability.RaySpinkaAlternatingSquareCount

set_option warningAsError true
set_option autoImplicit false

/-!
# The compatible-box injection into alternating square heights

The theorem in this file is finite and constructive.  It recovers each chosen
box at a retained interior position after parity-preserving boundary clamping.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.AlternatingBoundaryCount

open SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.TorusLimit
open SquareIce.TorusLimit.Entropy
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess

noncomputable section

private lemma modEq_height01_of_zero_oneLipschitz {h : ℤ × ℤ → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) (z : ℤ × ℤ) :
    h z % 2 = height01 z % 2 := by
  have hp := height_modEq_two h0 hh z
  change h z % 2 = (z.1 + z.2) % 2 at hp
  exact hp.trans (coordinateModEq_height01 z)

private lemma adjacent_sub_same {x y r : ℤ × ℤ} (hxy : Adjacent x y) :
    Adjacent (x - r) (y - r) := by
  rcases hxy with h | h | h | h
  · exact Or.inl (by rw [h]; abel)
  · exact Or.inr (Or.inl (by rw [h]; abel))
  · exact Or.inr (Or.inr (Or.inl (by rw [h]; abel)))
  · exact Or.inr (Or.inr (Or.inr (by rw [h]; abel)))

private lemma isHeight_sub_same {h : ℤ × ℤ → ℤ} (hh : IsHeight h) (r : ℤ × ℤ) :
    IsHeight (fun z => h (z - r)) := by
  rw [isHeight_iff_oneLipschitz] at hh ⊢
  intro x y hxy
  exact hh _ _ (adjacent_sub_same hxy)

private lemma modEq_height01_sub_same {h : ℤ × ℤ → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) (s : ℤ) (z : ℤ × ℤ) :
    h (z - (s, s)) % 2 = height01 z % 2 := by
  have hb := modEq_height01_of_zero_oneLipschitz h0 hh (z - (s, s))
  have hc := coordinateModEq_height01 (z - (s, s))
  have hz := coordinateModEq_height01 z
  have hs : (z - (s, s)).1 + (z - (s, s)).2 ≡ z.1 + z.2 [ZMOD 2] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨s, ?_⟩
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  exact hb.trans (hc.symm.trans (hs.trans hz))

private lemma height01_le_one' (z : ℤ × ℤ) : height01 z ≤ 1 := by
  simp [height01]
  split <;> norm_num

private lemma height01_nonneg' (z : ℤ × ℤ) : 0 ≤ height01 z := by
  simp [height01]
  split <;> norm_num

/-- **The independent-family finite count.**  A family of heights with common
boundary on boxes of side `m`, uniform absolute bound `R`, and determination
by the box interior injects into `FiniteAlternating.Height01` on the explicit
enlarged square `countSquareSide m q R`. -/
theorem card_pow_le_height01_countSquareSide
    {B : Type*} [Fintype B] (m q R : ℕ) (hm : 0 < m) (hq : 0 < q)
    (height : B → ℤ → ℤ → ℤ)
    (horizontal : ∀ v a b, 0 ≤ a → a < (m : ℤ) → 0 ≤ b → b ≤ (m : ℤ) →
      |height v (a + 1) b - height v a b| = 1)
    (vertical : ∀ v a b, 0 ≤ a → a ≤ (m : ℤ) → 0 ≤ b → b < (m : ℤ) →
      |height v a (b + 1) - height v a b| = 1)
    (boundary : ∀ v w a b, 0 ≤ a → a ≤ (m : ℤ) → 0 ≤ b → b ≤ (m : ℤ) →
      a = 0 ∨ a = (m : ℤ) ∨ b = 0 ∨ b = (m : ℤ) → height v a b = height w a b)
    (origin : ∀ v, height v 0 0 = 0)
    (bounded : ∀ v a b, 0 ≤ a → a ≤ (m : ℤ) → 0 ≤ b → b ≤ (m : ℤ) →
      |height v a b| ≤ (R : ℤ))
    (determined : ∀ v w, (∀ a b, 0 < a → a < (m : ℤ) → 0 < b → b < (m : ℤ) →
      height v a b = height w a b) → v = w) :
    Fintype.card B ^ ((2 * q) ^ 2) ≤
      @Fintype.card (FiniteAlternating.Height01 (positiveSquare (countSquareSide m q R)))
        (FiniteAlternating.height01Fintype _ (finiteSimplyConnected_positiveSquare _)) := by
  classical
  let _ : NeZero (2 * q) := ⟨by omega⟩
  let n := countSquareSide m q R
  have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
  let boxes (choose : Vertex (2 * q) → B) (i j a b : ℤ) :=
    height (choose ((i : ZMod (2 * q)), (j : ZMod (2 * q)))) a b
  let glued (choose : Vertex (2 * q) → B) := reflectedBoxHeight (m : ℤ) (boxes choose)
  let shifted (choose : Vertex (2 * q) → B) : ℤ × ℤ → ℤ :=
    fun z => glued choose (z - ((R + 1 : ℤ), (R + 1 : ℤ)))
  have hlip (choose : Vertex (2 * q) → B) : OneLipschitz (glued choose) := by
    apply reflectedBoxHeight_oneLipschitz hm'
    · intro i j a b
      exact horizontal _ a b
    · intro i j a b
      exact vertical _ a b
    · intro i j a b
      exact boundary _ _ _ _
  have hzero (choose : Vertex (2 * q) → B) : glued choose 0 = 0 := by
    simp [glued, reflectedBoxHeight, reflectedIndex, boxes, origin]
  have hmod (choose : Vertex (2 * q) → B) (z : ℤ × ℤ) :
      shifted choose z % 2 = height01 z % 2 := by
    exact modEq_height01_sub_same (hzero choose) (hlip choose) (R + 1 : ℤ) z
  have hshiftedHeight (choose : Vertex (2 * q) → B) : IsHeight (shifted choose) :=
    isHeight_sub_same ((isHeight_iff_oneLipschitz _).mpr (hlip choose)) _
  have hbound (choose : Vertex (2 * q) → B) (z : ℤ × ℤ) :
      |shifted choose z| ≤ (R : ℤ) := by
    apply bounded
    · exact (reflectedIndex_mem hm' _).1
    · exact (reflectedIndex_mem hm' _).2
    · exact (reflectedIndex_mem hm' _).1
    · exact (reflectedIndex_mem hm' _).2
  let sourceMap (choose : Vertex (2 * q) → B) : FiniteAlternating.Height01 (positiveSquare n) :=
    positiveSquareHeight01 n (shifted choose) (hshiftedHeight choose) (hmod choose)
  have position_bounds (u : ZMod (2 * q)) {a : ℤ}
      (ha₀ : 0 < a) (ha₁ : a < (m : ℤ)) :
      0 ≤ reflectedBoxPosition (m : ℤ) u.val a ∧
        reflectedBoxPosition (m : ℤ) u.val a ≤ 2 * (q : ℤ) * m := by
    have hp := reflectedBoxPosition_bounds (u.val : ℤ) ha₀ ha₁
    have hu0 : 0 ≤ (u.val : ℤ) * m := mul_nonneg (by positivity) hm'.le
    have hu : u.val + 1 ≤ 2 * q := by
      have hlt := ZMod.val_lt u
      omega
    have hu' : (u.val : ℤ) + 1 ≤ 2 * (q : ℤ) := by exact_mod_cast hu
    have hlast : ((u.val : ℤ) + 1) * m ≤ (2 * (q : ℤ)) * m :=
      mul_le_mul_of_nonneg_right hu' hm'.le
    constructor <;> omega
  have recover (choose other : Vertex (2 * q) → B) (u v : ZMod (2 * q))
      {a b : ℤ} (ha₀ : 0 < a) (ha₁ : a < (m : ℤ))
      (hb₀ : 0 < b) (hb₁ : b < (m : ℤ))
      (he : sourceMap choose = sourceMap other) :
      height (choose (u, v)) a b = height (other (u, v)) a b := by
    let x := reflectedBoxPosition (m : ℤ) u.val a
    let y := reflectedBoxPosition (m : ℤ) v.val b
    let d : ℤ := R + 1
    let z : ℤ × ℤ := (x + d, y + d)
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hx := position_bounds u ha₀ ha₁
    have hy := position_bounds v hb₀ hb₁
    have hxl : d ≤ z.1 := by dsimp [z, d, x]; omega
    have hxr : z.1 ≤ (n : ℤ) - d := by
      dsimp [z, d, x, n]
      rw [countSquareSide_cast]
      dsimp [d] at *
      omega
    have hyl : d ≤ z.2 := by dsimp [z, d, y]; omega
    have hyr : z.2 ≤ (n : ℤ) - d := by
      dsimp [z, d, y, n]
      rw [countSquareSide_cast]
      dsimp [d] at *
      omega
    have hzD : z ∈ positiveSquare n := by
      apply mem_positiveSquare.mpr
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hfar (e : ℤ × ℤ) (he : e ∈ positiveSquareBoundary n) :
        (R : ℤ) + 1 ≤ (latticeRadius (z - e) : ℤ) := by
      exact latticeRadius_to_boundary_ge hd hxl hxr hyl hyr he
    have hle : lowerEnvelope (positiveSquareBoundary n)
        (positiveSquareBoundary_nonempty n) z ≤ shifted choose z := by
      apply lowerEnvelope_le_of_forall
      intro e he
      have hd' := hfar e he
      have hb := abs_le.mp (hbound choose z)
      have hqe := height01_le_one' e
      unfold lowerCone
      omega
    have hue : shifted choose z ≤ upperEnvelope (positiveSquareBoundary n)
        (positiveSquareBoundary_nonempty n) z := by
      apply le_upperEnvelope_of_forall
      intro e he
      have hd' := hfar e he
      have hb := abs_le.mp (hbound choose z)
      have hqe := height01_nonneg' e
      unfold upperCone
      omega
    have hc : boundaryClamp (positiveSquareBoundary n)
        (positiveSquareBoundary_nonempty n) (shifted choose) z = shifted choose z :=
      boundaryClamp_eq_of_between _ _ hle hue
    have hc' : boundaryClamp (positiveSquareBoundary n)
        (positiveSquareBoundary_nonempty n) (shifted other) z = shifted other z := by
      apply boundaryClamp_eq_of_between
      · apply lowerEnvelope_le_of_forall
        intro e he
        have hd' := hfar e he
        have hb := abs_le.mp (hbound other z)
        have hqe := height01_le_one' e
        unfold lowerCone
        omega
      · apply le_upperEnvelope_of_forall
        intro e he
        have hd' := hfar e he
        have hb := abs_le.mp (hbound other z)
        have hqe := height01_nonneg' e
        unfold upperCone
        omega
    have hpoint := congrFun (congrArg Subtype.val he) ⟨z, hzD⟩
    change boundaryClamp (positiveSquareBoundary n) (positiveSquareBoundary_nonempty n)
      (shifted choose) z = boundaryClamp (positiveSquareBoundary n)
      (positiveSquareBoundary_nonempty n) (shifted other) z at hpoint
    rw [hc, hc'] at hpoint
    have hgl : glued choose (x, y) = glued other (x, y) := by
      simpa [shifted, z, d, Prod.ext_iff] using hpoint
    dsimp only [glued, x, y] at hgl
    rw [reflectedBoxHeight_at_interior hm' (boxes choose) u.val v.val ha₀ ha₁ hb₀ hb₁,
      reflectedBoxHeight_at_interior hm' (boxes other) u.val v.val ha₀ ha₁ hb₀ hb₁] at hgl
    simpa only [boxes, Int.cast_natCast, ZMod.natCast_zmod_val, x, y] using hgl
  let _ : Fintype (FiniteAlternating.Height01 (positiveSquare n)) :=
    FiniteAlternating.height01Fintype _ (finiteSimplyConnected_positiveSquare n)
  have hinjective : Function.Injective sourceMap := by
    intro choose other he
    funext uv
    rcases uv with ⟨u, v⟩
    apply determined
    intro a b ha₀ ha₁ hb₀ hb₁
    exact recover choose other u v ha₀ ha₁ hb₀ hb₁ he
  have hcard := Fintype.card_le_of_injective sourceMap hinjective
  rw [Fintype.card_fun, Fintype.card_prod, ZMod.card] at hcard
  simpa only [pow_two, n] using hcard

end
end SquareIce.RaySpinka.AlternatingBoundaryCount
