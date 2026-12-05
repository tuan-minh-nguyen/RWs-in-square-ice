import SquareIce.Probability.RaySpinkaProposition41NativeAnnulus

set_option warningAsError true

/-!
# Contemporary radii and close pairs in the Proposition 4.1 upper bound

This module supplies the deterministic radius bookkeeping in the upper-bound
part of Ray--Spinka's proof of Proposition 4.1 (arXiv:2004.00028v1, p. 13).
A rightmost east-axis crossing is an actual vertex of an `EssentialLoopDatum`
circuit. Certified Jordan separation, rather than an asserted monotonicity
field, proves that inward nesting reverses the radius order. Band crossings
are also literal annulus-intersecting loops in the existing source statistic.

The separate close-pair logarithmic telescoping estimate is stated without any
stopped-fibre or sign-probability assumption. It is not the tentacles lemma,
a conditional probability bound, or Proposition 4.1 itself.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Proposition41ContemporaryRadii

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open SquareIce.RaySpinka.Proposition41AnnulusGeometry
open SquareIce.RaySpinka.Proposition41NativeAnnulus
open LoopGeometry

noncomputable section

local instance contemporaryRadiiPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- `ℓ` is the rightmost nonnegative east-axis intersection of the literal
circuit list. The second condition quantifies over actual circuit vertices,
not over arbitrary tentative radii. -/
def RightmostEastCrossing (C : List (ℤ × ℤ)) (ℓ : ℕ) : Prop :=
  (((ℓ : ℤ), 0) ∈ C) ∧
    ∀ r : ℕ, (((r : ℤ), 0) ∈ C) → r ≤ ℓ

lemma rightmostEastCrossing_unique {C : List (ℤ × ℤ)} {ℓ ℓ' : ℕ}
    (hℓ : RightmostEastCrossing C ℓ) (hℓ' : RightmostEastCrossing C ℓ') :
    ℓ = ℓ' :=
  Nat.le_antisymm (hℓ'.2 ℓ hℓ.1) (hℓ.2 ℓ' hℓ'.1)

/-- The region to the right of a natural east-axis radius. -/
def EastOf (ℓ : ℕ) : Set (ℤ × ℤ) :=
  {z | z.2 = 0 ∧ (ℓ : ℤ) ≤ z.1}

/-- An explicit cardinal path along the east axis, with every visited vertex
kept to the right of its starting radius. -/
lemma cardinalPathWithin_east_add (ℓ d : ℕ) :
    CardinalPathWithin (EastOf ℓ) ((ℓ : ℤ), 0) (((ℓ + d : ℕ) : ℤ), 0) := by
  induction d with
  | zero => exact .refl
  | succ d ih =>
      apply ih.tail
      refine ⟨?_, ?_, ?_⟩
      · apply Or.inl
        apply Prod.ext
        · simp [east]
          omega
        · simp [east]
      · exact ⟨rfl, by simp only [Nat.cast_add]; omega⟩
      · exact ⟨rfl, by simp only [Nat.cast_add, Nat.cast_one]; omega⟩

lemma cardinalPathWithin_east {ℓ B : ℕ} (hℓB : ℓ ≤ B) :
    CardinalPathWithin (EastOf ℓ) ((ℓ : ℤ), 0) ((B : ℤ), 0) := by
  have h := cardinalPathWithin_east_add ℓ (B - ℓ)
  have heq : ℓ + (B - ℓ) = B := by omega
  rw [heq] at h
  exact h

/-- Every finite certified loop has an exterior point on the east axis to the
right of any prescribed natural radius. -/
lemma exists_east_not_mem_enclosed {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ} {q : ℤ}
    (γ : CertifiedLevelLoop h v q) (ℓ : ℕ) :
    ∃ B : ℕ, ℓ ≤ B ∧ ((B : ℤ), 0) ∉ γ.enclosed := by
  let B := γ.enclosed.sup (fun z => z.1.natAbs) + ℓ + 1
  refine ⟨B, by dsimp [B]; omega, ?_⟩
  intro hmem
  have hle : (B : ℕ) ≤ γ.enclosed.sup (fun z => z.1.natAbs) := by
    have hs := Finset.le_sup (f := fun z : ℤ × ℤ => z.1.natAbs) hmem
    change ((B : ℤ), 0).1.natAbs ≤ _ at hs
    simp only [Int.natAbs_natCast] at hs
    exact hs
  dsimp [B] at hle
  omega

/-- Inward nesting reverses the rightmost east-radius order. Following the
axis to an exterior point forces a parent circuit vertex at least as far east
as the child's crossing. -/
theorem rightmostEastCrossing_anti_of_enclosed_subset
    {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {parent child : EssentialLoopDatum h v} {ℓp ℓc : ℕ}
    (hsub : child.certificate.enclosed ⊆ parent.certificate.enclosed)
    (hp : RightmostEastCrossing parent.certificate.circuit ℓp)
    (hc : RightmostEastCrossing child.certificate.circuit ℓc) :
    ℓc ≤ ℓp := by
  have haD : (((ℓc : ℤ), 0) : ℤ × ℤ) ∈ parent.certificate.enclosed :=
    hsub (child.certificate.circuit_subset _ hc.1)
  obtain ⟨B, hℓB, hBD⟩ := exists_east_not_mem_enclosed parent.certificate ℓc
  obtain ⟨c, hcC, hcS⟩ := exists_circuit_mem_of_cardinalPathWithin
    parent.certificate haD hBD (by exact ⟨rfl, le_rfl⟩)
    (cardinalPathWithin_east hℓB)
  have hcnonneg : (0 : ℤ) ≤ c.1 := by
    exact le_trans (by positivity : (0 : ℤ) ≤ (ℓc : ℤ)) hcS.2
  have hcvertex : (((c.1.toNat : ℤ), 0) : ℤ × ℤ) ∈
      parent.certificate.circuit := by
    have hfst : ((c.1.toNat : ℤ)) = c.1 := Int.toNat_of_nonneg hcnonneg
    have hsnd : (0 : ℤ) = c.2 := hcS.1.symm
    simpa only [hfst, hsnd] using hcC
  have hcℓ : ℓc ≤ c.1.toNat := by
    have hz : (ℓc : ℤ) ≤ c.1 := hcS.2
    have hz' : (ℓc : ℤ) ≤ ((c.1.toNat : ℕ) : ℤ) := by
      simpa only [Int.toNat_of_nonneg hcnonneg] using hz
    exact_mod_cast hz'
  exact hcℓ.trans (hp.2 c.1.toNat hcvertex)

/-- A rightmost crossing in the source annulus band is, in particular, a
literal annulus intersection in the existing Proposition-4.1 statistic. -/
theorem loopIntersectsAnnulus_of_rightmostEastCrossing_of_band
    {h : ℤ × ℤ → ℤ} (γ : EssentialLoopDatum h 0) {k a ℓ : ℕ}
    (hkℓ : k < ℓ) (hℓa : ℓ ≤ 2 ^ a * k)
    (hℓ : RightmostEastCrossing γ.certificate.circuit ℓ) :
    LoopIntersectsAnnulus (vertexBox 0 k) (vertexBox 0 (2 ^ a * k)) γ := by
  exact ⟨((ℓ : ℤ), 0), hℓ.1, east_mem_vertexBox_zero hℓa,
    east_not_mem_vertexBox_zero hkℓ⟩

/-- The complete diamond boundary gives a canonical rightmost east crossing.
This applies to an actual selected circuit whose vertex set has been identified
with `repeatedCircuit`; no simplicity or catalogue enumeration is assumed. -/
theorem rightmostEastCrossing_of_mem_iff_repeatedCircuit
    {C : List (ℤ × ℤ)} {n : ℕ}
    (hC : ∀ z, z ∈ C ↔ z ∈ repeatedCircuit n) :
    RightmostEastCrossing C n := by
  constructor
  · rw [hC]
    exact east_mem_repeatedCircuit n
  · intro r hr
    have hz := (hC _).mp hr
    rw [mem_repeatedCircuit_iff] at hz
    simp only [latticeRadius, Int.natAbs_natCast, Int.natAbs_zero, add_zero] at hz
    omega

/-- The slack `2^(-r)` in the paper's definition of a close pair. -/
def closenessSlack (r : ℕ) : ℝ := ((2 : ℝ) ^ r)⁻¹

/-- Consecutive radii fail the paper's close-pair event precisely when the
second radius is strictly below `(1 - 2^(-r))` times the first. -/
def IsNotClosePair (r : ℕ) (x y : ℝ) : Prop :=
  y < (1 - closenessSlack r) * x

lemma closenessSlack_pos (r : ℕ) : 0 < closenessSlack r := by
  unfold closenessSlack
  positivity

/-- Number of consecutive non-close pairs. -/
def nonCloseCount (r : ℕ) : List ℝ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: xs =>
      (if IsNotClosePair r x y then 1 else 0) + nonCloseCount r (y :: xs)

/-- Sum of logarithmic drops between consecutive radii. -/
def logDrop : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => Real.log x - Real.log y + logDrop (y :: xs)

/-- A non-close pair consumes at least `2^(-r)` of logarithmic scale. -/
lemma closenessSlack_le_log_sub_of_notClose {r : ℕ} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hbad : IsNotClosePair r x y) :
    closenessSlack r ≤ Real.log x - Real.log y := by
  change y < (1 - closenessSlack r) * x at hbad
  have hxy : 0 < x / y := div_pos hx hy
  have H := Real.one_sub_inv_le_log_of_pos hxy
  rw [Real.log_div hx.ne' hy.ne'] at H
  have hinv : (x / y)⁻¹ = y / x := by field_simp
  rw [hinv] at H
  have hyx : y / x < 1 - closenessSlack r := by
    apply (div_lt_iff₀ hx).2
    nlinarith
  linarith

/-- Logarithmic drops telescope, including the degenerate one-point list. -/
lemma logDrop_eq_head_sub_getLast : ∀ (L : List ℝ) (hL : L ≠ []),
    logDrop L = Real.log (L.head hL) - Real.log (L.getLast hL)
  | [], hL => (hL rfl).elim
  | [_], _ => by simp [logDrop]
  | x :: y :: xs, hL => by
      rw [logDrop]
      have htail : y :: xs ≠ [] := by simp
      rw [logDrop_eq_head_sub_getLast (y :: xs) htail]
      simp only [List.head_cons, List.getLast_cons_cons]
      ring

/-- The total non-close deficit is bounded by the exact telescoping sum. -/
theorem nonCloseCount_mul_slack_le_logDrop : ∀ (L : List ℝ),
    (∀ z ∈ L, 0 < z) → L.IsChain (fun x y => y ≤ x) →
      (nonCloseCount r L : ℝ) * closenessSlack r ≤ logDrop L
  | [], _, _ => by simp [nonCloseCount, logDrop]
  | [_], _, _ => by simp [nonCloseCount, logDrop]
  | x :: y :: xs, hpos, hmono => by
      have hx : 0 < x := hpos x (by simp)
      have hy : 0 < y := hpos y (by simp)
      have hc := List.isChain_cons_cons.mp hmono
      have hxy : y ≤ x := hc.1
      have hi := nonCloseCount_mul_slack_le_logDrop (r := r) (y :: xs)
        (fun z hz => hpos z (by simp [hz])) hc.2
      rw [nonCloseCount, logDrop]
      by_cases hbad : IsNotClosePair r x y
      · have hp := closenessSlack_le_log_sub_of_notClose hx hy hbad
        simp only [hbad, if_true, Nat.cast_add, Nat.cast_one]
        nlinarith
      · have hd : 0 ≤ Real.log x - Real.log y :=
          sub_nonneg.mpr (Real.log_le_log hy hxy)
        simp only [hbad, if_false, zero_add]
        nlinarith

/-- Sharp source-scale close-pair budget.  If the first and last radii lie in
`(k, 2^a*k]`, then at most `2^r * a * log 2` of the consecutive pairs can be
non-close.  Intermediate radii need not be mentioned separately. -/
theorem nonCloseCount_le_two_pow_mul_log_of_band {r a k : ℕ}
    {L : List ℝ} (hL : L ≠ []) (hpos : ∀ z ∈ L, 0 < z)
    (hmono : L.IsChain (fun x y => y ≤ x)) (hk : 0 < k)
    (hlast : (k : ℝ) ≤ L.getLast hL)
    (hhead : L.head hL ≤ (((2 ^ a * k : ℕ) : ℝ))) :
    (nonCloseCount r L : ℝ) ≤ (2 : ℝ) ^ r * ((a : ℝ) * Real.log 2) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hheadpos : 0 < L.head hL := hpos _ (List.head_mem hL)
  have hloghead : Real.log (L.head hL) ≤
      (a : ℝ) * Real.log 2 + Real.log k := by
    have hh := Real.log_le_log hheadpos hhead
    have hscale : Real.log (((2 ^ a * k : ℕ) : ℝ)) =
        (a : ℝ) * Real.log 2 + Real.log k := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [Real.log_mul (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) hkR.ne',
        Real.log_pow]
    exact hh.trans_eq hscale
  have hloglast : Real.log k ≤ Real.log (L.getLast hL) :=
    Real.log_le_log hkR hlast
  have hdrop : logDrop L ≤ (a : ℝ) * Real.log 2 := by
    rw [logDrop_eq_head_sub_getLast L hL]
    linarith
  have H := (nonCloseCount_mul_slack_le_logDrop (r := r) L hpos hmono).trans hdrop
  have hp : (0 : ℝ) < 2 ^ r := by positivity
  have hmul := mul_le_mul_of_nonneg_left H hp.le
  have hid : (2 : ℝ) ^ r * closenessSlack r = 1 := by
    unfold closenessSlack
    exact mul_inv_cancel₀ hp.ne'
  have hid' : (2 : ℝ) ^ r * ((nonCloseCount r L : ℝ) * closenessSlack r) =
      (nonCloseCount r L : ℝ) := by
    calc
      (2 : ℝ) ^ r * ((nonCloseCount r L : ℝ) * closenessSlack r) =
          ((2 : ℝ) ^ r * closenessSlack r) * (nonCloseCount r L : ℝ) := by ring
      _ = (nonCloseCount r L : ℝ) := by rw [hid, one_mul]
  calc
    (nonCloseCount r L : ℝ) =
        (2 : ℝ) ^ r * ((nonCloseCount r L : ℝ) * closenessSlack r) := hid'.symm
    _ ≤ (2 : ℝ) ^ r * ((a : ℝ) * Real.log 2) := hmul

/-- Rightmost radii on a genuine trace form a decreasing chain.  Membership
in the actual root-augmented trace is available in each rightmost premise. -/
theorem genuineEssentialTrace_isChain_rightmostEastCrossing
    {h : ℤ × ℤ → ℤ} (fuel : ℕ) (parent : EssentialLoopDatum h 0)
    (ρ : EssentialLoopDatum h 0 → ℕ)
    (hρ : ∀ γ ∈ parent :: genuineEssentialTrace fuel parent,
      RightmostEastCrossing γ.certificate.circuit (ρ γ)) :
    (parent :: genuineEssentialTrace fuel parent).IsChain
      (fun γ δ => ρ δ ≤ ρ γ) := by
  apply (genuineEssentialTrace_isChain fuel parent).imp_of_mem_imp
  intro γ δ hγ hδ hstep
  exact rightmostEastCrossing_anti_of_enclosed_subset hstep.2 (hρ γ hγ) (hρ δ hδ)

/-- The source close-pair budget directly on a genuine root-augmented
essential trace and its actual rightmost-radius assignment. -/
theorem genuineEssentialTrace_nonCloseCount_le_two_pow_mul_log_of_band
    {h : ℤ × ℤ → ℤ} {fuel r a k : ℕ} (parent : EssentialLoopDatum h 0)
    (ρ : EssentialLoopDatum h 0 → ℕ)
    (hρ : ∀ γ ∈ parent :: genuineEssentialTrace fuel parent,
      RightmostEastCrossing γ.certificate.circuit (ρ γ))
    (hpos : ∀ γ ∈ parent :: genuineEssentialTrace fuel parent, 0 < ρ γ)
    (hk : 0 < k) (hhead : ρ parent ≤ 2 ^ a * k)
    (hlast : k ≤ ρ ((parent :: genuineEssentialTrace fuel parent).getLast
      (by simp))) :
    (nonCloseCount r ((parent :: genuineEssentialTrace fuel parent).map
      (fun γ => (ρ γ : ℝ))) : ℝ) ≤ (2 : ℝ) ^ r * ((a : ℝ) * Real.log 2) := by
  let L := (parent :: genuineEssentialTrace fuel parent).map (fun γ => (ρ γ : ℝ))
  have hL : L ≠ [] := by simp [L]
  have hposR : ∀ z ∈ L, 0 < z := by
    intro z hz
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hz
    exact_mod_cast hpos γ hγ
  have hchain := genuineEssentialTrace_isChain_rightmostEastCrossing fuel parent ρ hρ
  have hmonoR : L.IsChain (fun x y => y ≤ x) := by
    apply List.isChain_map_of_isChain (fun γ => (ρ γ : ℝ)) _ hchain
    intro γ δ hγδ
    exact_mod_cast hγδ
  have hheadR : L.head hL ≤ (((2 ^ a * k : ℕ) : ℝ)) := by
    simpa only [L, List.head_map, List.head_cons] using
      (show (ρ parent : ℝ) ≤ (((2 ^ a * k : ℕ) : ℝ)) by exact_mod_cast hhead)
  have hlastR : (k : ℝ) ≤ L.getLast hL := by
    simp only [L, List.getLast_map]
    exact_mod_cast hlast
  exact nonCloseCount_le_two_pow_mul_log_of_band (r := r) (a := a) (k := k)
    hL hposR hmonoR hk hlastR hheadR

end
end SquareIce.RaySpinka.Proposition41ContemporaryRadii
