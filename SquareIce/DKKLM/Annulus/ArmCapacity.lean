import SquareIce.Components.Annuli.ContinuousArmSignTransfer
import SquareIce.TorusLimit.AgreementDiagonalGeometry

set_option autoImplicit false
set_option warningAsError true

/-!
# A linear bound on the number of annular arms

An arm's inner endpoint lies on a side of the inner square and on a
unit lattice diagonal. With the side and the diagonal slope fixed,
the diagonal's integer intercept ranges over an interval of length
twice the radius. This bounds the number of distinct starts uniformly
in the real centre of the square.
-/

namespace SquareIce

open InfiniteVolume

private def sideProjection (b : Bool) (z : ℝ × ℝ) : ℝ := if b then z.1 else z.2

private def diagonalSlope (b : Bool) : ℝ := if b then 1 else -1

private theorem exists_side_of_squareBoundary {x z : ℝ × ℝ} {r : ℝ}
    (hz : squareDistance x z = r) :
    ∃ b c : Bool, sideProjection b z = sideProjection b x + diagonalSlope c * r := by
  have h : ∃ b : Bool, |sideProjection b z - sideProjection b x| = r := by
    rcases max_choice |z.1 - x.1| |z.2 - x.2| with he | he
    · exact ⟨true, he.symm.trans hz⟩
    · exact ⟨false, he.symm.trans hz⟩
  obtain ⟨b, hb⟩ := h
  rcases abs_choice (sideProjection b z - sideProjection b x) with he | he
  · refine ⟨b, true, ?_⟩
    norm_num [diagonalSlope]
    linarith
  · refine ⟨b, false, ?_⟩
    norm_num [diagonalSlope]
    linarith

private theorem exists_integer_intercept {u v : Lattice} (huv : DiagonalAdjacent u v)
    {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ ((u.1 : ℝ), (u.2 : ℝ)) ((v.1 : ℝ), (v.2 : ℝ))) (b : Bool) :
    ∃ c : Bool, ∃ j : ℤ,
      sideProjection (!b) z = diagonalSlope c * sideProjection b z + (j : ℝ) := by
  let u' : ℝ × ℝ := ((u.1 : ℝ), (u.2 : ℝ))
  let v' : ℝ × ℝ := ((v.1 : ℝ), (v.2 : ℝ))
  have hline :
      ∃ c : Bool, ∃ j : ℤ,
        sideProjection (!b) u' = diagonalSlope c * sideProjection b u' + (j : ℝ) ∧
        sideProjection (!b) v' = diagonalSlope c * sideProjection b v' + (j : ℝ) := by
    have hsign : v.1 - v.2 = u.1 - u.2 ∨ v.1 + v.2 = u.1 + u.2 := by
      rcases diagonalAdjacent_iff_coords.mp huv with hh | hh | hh | hh <;> omega
    rcases hsign with he | he
    · have he' : (v.1 : ℝ) - (v.2 : ℝ) = (u.1 : ℝ) - (u.2 : ℝ) := by
        exact_mod_cast he
      cases b
      · refine ⟨true, u.1 - u.2, ?_, ?_⟩
        · norm_num [u', sideProjection, diagonalSlope]
        · norm_num [v', sideProjection, diagonalSlope]
          linarith
      · refine ⟨true, u.2 - u.1, ?_, ?_⟩
        · norm_num [u', sideProjection, diagonalSlope]
        · norm_num [v', sideProjection, diagonalSlope]
          linarith
    · have he' : (v.1 : ℝ) + (v.2 : ℝ) = (u.1 : ℝ) + (u.2 : ℝ) := by
        exact_mod_cast he
      refine ⟨false, u.1 + u.2, ?_, ?_⟩ <;>
        cases b <;> norm_num [u', v', sideProjection, diagonalSlope] <;> linarith
  obtain ⟨c, j, hu, hv⟩ := hline
  change z ∈ segment ℝ u' v' at hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, _, rfl⟩ := hz
  have hπ (a : Bool) :
      sideProjection a (AffineMap.lineMap u' v' t) =
        t * (sideProjection a v' - sideProjection a u') + sideProjection a u' := by
    rw [AffineMap.lineMap_apply_module']
    cases a <;> rfl
  refine ⟨c, j, ?_⟩
  rw [hπ, hπ, hu, hv]
  ring

private theorem intOffset_le_floor {a l : ℝ} {j : ℤ} (hl : 0 ≤ l)
    (hlo : a ≤ (j : ℝ)) (hhi : (j : ℝ) ≤ a + l) :
    (j - ⌈a⌉).toNat ≤ ⌊l⌋₊ := by
  have hnonneg : 0 ≤ j - ⌈a⌉ := sub_nonneg.mpr (Int.ceil_le.mpr hlo)
  apply (Nat.le_floor_iff hl).mpr
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg, Int.cast_sub]
  linarith [Int.le_ceil a]

/-- Any family of alternating agreement arms has at most \(16r+8\) paths. -/
theorem armCount_le_of_continuousAgreementArmEvent {h : Lattice → ℤ}
    {x : ℝ × ℝ} {r R : ℝ} {m : ℕ} (hr : 0 ≤ r)
    (H : continuousAgreementArmEvent h x r R m) : (2 : ℝ) * m ≤ 16 * r + 8 := by
  classical
  obtain ⟨s, e, γ, first, horder, _, hγ⟩ := H
  have hd (i : Fin (2 * m)) :
      ∃ d c b : Bool, ∃ j : ℤ,
        sideProjection d (s i) = sideProjection d x + diagonalSlope c * r ∧
        sideProjection (!d) (s i) = diagonalSlope b * sideProjection d (s i) + (j : ℝ) := by
    obtain ⟨hs, _, _, ht⟩ := hγ i
    obtain ⟨d, c, hc⟩ := exists_side_of_squareBoundary hs
    have hi := ht (show s i ∈ Set.range (γ i) from ⟨0, (γ i).source⟩)
    have hs' : ∃ u v : Lattice, DiagonalAdjacent u v ∧
        s i ∈ segment ℝ ((u.1 : ℝ), (u.2 : ℝ)) ((v.1 : ℝ), (v.2 : ℝ)) := by
      split_ifs at hi <;> obtain ⟨a, ha, hia⟩ := hi <;>
        exact ⟨a.1, a.2, ha.1.1, hia⟩
    obtain ⟨u, v, huv, huv'⟩ := hs'
    obtain ⟨b, j, hj⟩ := exists_integer_intercept huv huv' d
    exact ⟨d, c, b, j, hc, hj⟩
  choose d c b j hs hj using hd
  let lower (d c b : Bool) : ℝ :=
    sideProjection (!d) x - r - diagonalSlope b * (sideProjection d x + diagonalSlope c * r)
  have hinterval (i : Fin (2 * m)) :
      lower (d i) (c i) (b i) ≤ (j i : ℝ) ∧ (j i : ℝ) ≤ lower (d i) (c i) (b i) + 2 * r := by
    have hrad := (hγ i).1
    have h := abs_le.mp (show |sideProjection (!(d i)) (s i) - sideProjection (!(d i)) x| ≤ r
      from by
        cases hd' : d i
        · exact (le_max_left _ _).trans hrad.le
        · exact (le_max_right _ _).trans hrad.le)
    have he := hj i
    rw [hs i] at he
    dsimp [lower]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  let offset (i : Fin (2 * m)) : Fin (⌊2 * r⌋₊ + 1) :=
    ⟨(j i - ⌈lower (d i) (c i) (b i)⌉).toNat,
      Nat.lt_succ_of_le (intOffset_le_floor (by positivity) (hinterval i).1 (hinterval i).2)⟩
  let encode (i : Fin (2 * m)) : Bool × Bool × Bool × Fin (⌊2 * r⌋₊ + 1) :=
    (d i, c i, b i, offset i)
  have hencode : Function.Injective encode := by
    intro i k heq
    have hde : d i = d k := congrArg Prod.fst heq
    have hce : c i = c k := congrArg (fun a => a.2.1) heq
    have hbe : b i = b k := congrArg (fun a => a.2.2.1) heq
    have hoff : (offset i).val = (offset k).val := congrArg (fun a => a.2.2.2.val) heq
    have hji : 0 ≤ j i - ⌈lower (d i) (c i) (b i)⌉ :=
      sub_nonneg.mpr (Int.ceil_le.mpr (hinterval i).1)
    have hjk : 0 ≤ j k - ⌈lower (d k) (c k) (b k)⌉ :=
      sub_nonneg.mpr (Int.ceil_le.mpr (hinterval k).1)
    have hje : j i = j k := by
      have z := congrArg (fun a : ℕ => (a : ℤ)) hoff
      dsimp [offset] at z
      rw [Int.toNat_of_nonneg hji, Int.toNat_of_nonneg hjk, hde, hce, hbe] at z
      omega
    have h₁ : sideProjection (d k) (s i) = sideProjection (d k) (s k) := by
      simpa only [hde, hce, hs k] using hs i
    have h₂ : sideProjection (!(d k)) (s i) = sideProjection (!(d k)) (s k) := by
      simpa only [hde, hbe, hje, h₁, hj k] using hj i
    have hsi : s i = s k := by
      cases hdk : d k
      · apply Prod.ext
        · simpa [sideProjection, hdk] using h₂
        · simpa [sideProjection, hdk] using h₁
      · apply Prod.ext
        · simpa [sideProjection, hdk] using h₁
        · simpa [sideProjection, hdk] using h₂
    exact horder.injective (congrArg (squareBoundaryArclength x r) hsi)
  have hcard : 2 * m ≤ 8 * (⌊2 * r⌋₊ + 1) := by
    have hcount := Fintype.card_le_of_injective encode hencode
    simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, ← Nat.mul_assoc,
      Nat.reduceMul] using hcount
  have hreal : (2 : ℝ) * m ≤ 8 * ((⌊2 * r⌋₊ : ℕ) + 1 : ℝ) := by exact_mod_cast hcard
  linarith [Nat.floor_le (show 0 ≤ 2 * r by positivity)]

/-- The maximum number of continuous alternating arms satisfies the same
linear bound in the inner radius. -/
theorem continuousAgreementArmCount_le (h : Lattice → ℤ) (x : ℝ × ℝ)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    2 * (continuousAgreementArmPairCount h x r R hrR : ℝ) ≤ 16 * r + 8 :=
  armCount_le_of_continuousAgreementArmEvent hr
    ((continuousAgreementArmEvent_iff_le h x hrR _).mpr le_rfl)

/-- The signed annulus counter is bounded linearly in the unshaved inner
radius, including the possible circuit failure at threshold one. -/
theorem continuousSignedK_le (h : Lattice → ℤ) (x : ℝ × ℝ) {r R : ℝ} (hr : 0 ≤ r)
    (hshift : r + 1 ≤ R - 1) (s t : ℤ) :
    (continuousSignedK h x r R hshift s t : ℝ) ≤ 16 * r + 24 := by
  classical
  have h := continuousAgreementArmCount_le h x (by positivity : 0 ≤ r + 1) hshift
  unfold continuousSignedK
  rw [Nat.cast_max, max_le_iff, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨?_, by linarith⟩
  split_ifs <;> norm_num <;> linarith

/-- At a threshold of \(280m\), a nonempty event forces the grid with radius
\(r/(4m)\) to have radius at least four. -/
theorem four_le_annulusGridRadius_of_continuousSignedK
    {h : Lattice → ℤ} {x : ℝ × ℝ} {r R : ℝ} (hr : 0 ≤ r)
    (hshift : r + 1 ≤ R - 1) (s t : ℤ) {m : ℕ} (hm : 0 < m)
    (hK : 280 * m ≤ continuousSignedK h x r R hshift s t) :
    4 ≤ r / (4 * (m : ℝ)) := by
  have hK' : 280 * (m : ℝ) ≤ (continuousSignedK h x r R hshift s t : ℝ) := by
    exact_mod_cast hK
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
  apply (le_div_iff₀ (by positivity)).mpr
  linarith [continuousSignedK_le h x hr hshift s t]

end SquareIce
