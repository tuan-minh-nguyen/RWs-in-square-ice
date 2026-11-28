import SquareIce.HeightColoring
import SquareIce.TorusLimit.ReflectedHeightCounting
import SquareIce.TorusLimit.TorusBoxColoring

/-!
# Box colourings with common boundary heights

Every proper colouring of a box extends by reflection. Its normalized height
on the box boundary is determined by the signs of the boundary increments.
We count a largest class and apply the reflected-height torus construction to it.
-/

open scoped BigOperators
open Finset SquareIce.Environment.Torus

namespace SquareIce.TorusLimit

noncomputable section

private theorem reflectedIndex_eq_of_mem {m x : ℤ} (hm : 0 < m) (hx₀ : 0 ≤ x)
    (hx₁ : x ≤ m) : reflectedIndex m x = x := by
  rcases lt_or_eq_of_le hx₁ with hx | rfl
  · simp [reflectedIndex, Int.ediv_eq_zero_of_lt hx₀ hx, Int.emod_eq_of_lt hx₀ hx]
  · simp [reflectedIndex, Int.ediv_self hm.ne']

private theorem reflectedIndex_abs_difference {m : ℤ} (hm : 0 < m) (x : ℤ) :
    |reflectedIndex m (x + 1) - reflectedIndex m x| = 1 := by
  have h := reflectedBoxHeight_oneLipschitz hm (fun _ _ a b => a + b)
    (by intros; simp) (by intros; simp) (by intros; rfl)
  have hab : Adjacent ((x + 1), 0) (x, 0) := by
    exact Or.inr (Or.inl (by simp))
  simpa only [reflectedBoxHeight, add_sub_add_right_eq_sub] using h _ _ hab

private theorem cast_ne_zero_of_pos_le {m : ℕ} {a : ℤ} (ha₀ : 0 < a)
    (ha₁ : a ≤ (m : ℤ)) : (a : ZMod (m + 1)) ≠ 0 := by
  have hval : (((a : ZMod (m + 1)).val : ℤ)) = a := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt ha₀.le (by push_cast; omega)]
  intro he
  simp only [he, ZMod.val_zero, Nat.cast_zero] at hval
  omega

private theorem reflectedColours_ne {m : ℕ} (hm : 0 < m) (x : ℤ)
    (f : ZMod (m + 1) → ZMod 3)
    (hf : ∀ a ≠ 0, f a ≠ f (a - 1)) :
    f (reflectedIndex (m : ℤ) (x + 1) : ZMod (m + 1)) ≠
      f (reflectedIndex (m : ℤ) x : ZMod (m + 1)) := by
  have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
  let a := reflectedIndex (m : ℤ) (x + 1)
  let b := reflectedIndex (m : ℤ) x
  have ha := reflectedIndex_mem hm' (x + 1)
  have hb := reflectedIndex_mem hm' x
  have hs : |a - b| = 1 := reflectedIndex_abs_difference hm' x
  change f (a : ZMod (m + 1)) ≠ f (b : ZMod (m + 1))
  rcases (abs_eq (by decide : 0 ≤ (1 : ℤ))).mp hs with h | h
  · have ha₀ : 0 < a := by
      change 0 ≤ b ∧ b ≤ (m : ℤ) at hb
      omega
    have he : (a - 1 : ℤ) = b := by omega
    have hsub : (a : ZMod (m + 1)) - 1 = (b : ZMod (m + 1)) := by
      simpa only [Int.cast_sub, Int.cast_one] using
        congrArg (fun v : ℤ => (v : ZMod (m + 1))) he
    simpa only [hsub] using hf (a : ZMod (m + 1))
      (cast_ne_zero_of_pos_le ha₀ ha.2)
  · have hb₀ : 0 < b := by
      change 0 ≤ a ∧ a ≤ (m : ℤ) at ha
      omega
    have he : (b - 1 : ℤ) = a := by omega
    have hsub : (b : ZMod (m + 1)) - 1 = (a : ZMod (m + 1)) := by
      simpa only [Int.cast_sub, Int.cast_one] using
        congrArg (fun v : ℤ => (v : ZMod (m + 1))) he
    simpa only [hsub] using (hf (b : ZMod (m + 1))
      (cast_ne_zero_of_pos_le hb₀ hb.2)).symm

/-- The proper colouring on the plane obtained by reflecting the box in
both axes and repeating the reflected copies. -/
def reflectedColouring {m : ℕ} (c : ProperBoxColoring (m + 1)) (z : ℤ × ℤ) : ZMod 3 :=
  c.1 (reflectedIndex (m : ℤ) z.1, reflectedIndex (m : ℤ) z.2)

theorem reflectedColouring_isProper {m : ℕ} (hm : 0 < m)
    (c : ProperBoxColoring (m + 1)) : IsProperColoring (reflectedColouring c) := by
  rintro ⟨x, y⟩
  exact ⟨reflectedColours_ne hm x (fun a => c.1 (a, reflectedIndex (m : ℤ) y))
    (fun a ha => c.2.1 a _ ha),
    reflectedColours_ne hm y (fun b => c.1 (reflectedIndex (m : ℤ) x, b))
      (fun b hb => c.2.2 _ b hb)⟩

private def centredReflectedColouring {m : ℕ} (c : ProperBoxColoring (m + 1))
    (z : ℤ × ℤ) : ZMod 3 :=
  reflectedColouring c z - c.1 (0, 0)

private theorem centredReflectedColouring_isProper {m : ℕ} (hm : 0 < m)
    (c : ProperBoxColoring (m + 1)) : IsProperColoring (centredReflectedColouring c) := by
  intro z
  exact ⟨fun he => (reflectedColouring_isProper hm c z).1 (sub_left_inj.mp he),
    fun he => (reflectedColouring_isProper hm c z).2 (sub_left_inj.mp he)⟩

/-- The normalized integer height obtained from a proper box colouring. -/
def boxLift {m : ℕ} (c : ProperBoxColoring (m + 1)) : ℤ × ℤ → ℤ :=
  lift (centredReflectedColouring c) 0

@[simp] theorem boxLift_origin {m : ℕ} (c : ProperBoxColoring (m + 1)) :
    boxLift c (0, 0) = 0 := lift_origin _ _

theorem boxLift_isHeight {m : ℕ} (hm : 0 < m) (c : ProperBoxColoring (m + 1)) :
    IsHeight (boxLift c) := lift_isHeight _ (centredReflectedColouring_isProper hm c) 0

theorem boxLift_colour {m : ℕ} (hm : 0 < m) (c : ProperBoxColoring (m + 1))
    {x y : ℤ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ (m : ℤ)) (hy₀ : 0 ≤ y) (hy₁ : y ≤ (m : ℤ)) :
    (boxLift c (x, y) : ZMod 3) + c.1 (0, 0) = c.1 (x, y) := by
  have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
  have horigin : ((0 : ℤ) : ZMod 3) = centredReflectedColouring c (0, 0) := by
    simp [centredReflectedColouring, reflectedColouring,
      reflectedIndex_eq_of_mem hm' le_rfl hm'.le]
  have he := lift_color _ (centredReflectedColouring_isProper hm c) 0 horigin (x, y)
  change (boxLift c (x, y) : ZMod 3) = centredReflectedColouring c (x, y) at he
  rw [he, centredReflectedColouring, sub_add_cancel, reflectedColouring,
    reflectedIndex_eq_of_mem hm' hx₀ hx₁, reflectedIndex_eq_of_mem hm' hy₀ hy₁]

private def sideIncrement {m : ℕ} (h : ℤ × ℤ → ℤ) (v w : Bool) (i : Fin m) : ℤ :=
  let a : ℤ := i.val
  let b : ℤ := if w then m else 0
  if v then h (b, a + 1) - h (b, a) else h (a + 1, b) - h (a, b)

private theorem sideIncrement_abs {m : ℕ} {h : ℤ × ℤ → ℤ} (hh : IsHeight h)
    (v w : Bool) (i : Fin m) : |sideIncrement h v w i| = 1 := by
  cases v
  · exact (hh (i.val, if w then m else 0)).1
  · exact (hh (if w then m else 0, i.val)).2

private abbrev BoundaryData (m : ℕ) := ZMod 3 × ((Bool × Bool × Fin m) → Bool)

private def boundaryData {m : ℕ} (c : ProperBoxColoring (m + 1)) : BoundaryData m :=
  (c.1 (0, 0), fun (v, w, i) => decide (sideIncrement (boxLift c) v w i = 1))

private theorem card_boundaryData (m : ℕ) :
    Fintype.card (BoundaryData m) = 3 * 2 ^ (4 * m) := by
  simp only [BoundaryData, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_bool,
    Fintype.card_fin]
  congr 2
  omega

private theorem eq_on_interval_of_eq_diff {m : ℕ} {f g : ℤ → ℤ}
    (h₀ : f 0 = g 0) (hd : ∀ i : Fin m, f ((i.val : ℤ) + 1) - f i.val =
      g ((i.val : ℤ) + 1) - g i.val) {x : ℤ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ (m : ℤ)) :
    f x = g x := by
  have he (j : ℕ) (hj : j ≤ m) : f j = g j := by
    induction j with
    | zero => exact h₀
    | succ j ih =>
      have h := hd ⟨j, by omega⟩
      rw [Fin.val_mk, ih (by omega)] at h
      simpa only [Nat.cast_succ] using sub_left_inj.mp h
  have hx : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx₀
  have hj : x.toNat ≤ m := by
    exact_mod_cast (hx.trans_le hx₁)
  simpa only [hx] using he x.toNat hj

private theorem boxLift_eq_on_boundary {m : ℕ} (hm : 0 < m)
    {c d : ProperBoxColoring (m + 1)} (h : boundaryData c = boundaryData d) {x y : ℤ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ (m : ℤ)) (hy₀ : 0 ≤ y) (hy₁ : y ≤ (m : ℤ))
    (hb : x = 0 ∨ x = (m : ℤ) ∨ y = 0 ∨ y = (m : ℤ)) : boxLift c (x, y) = boxLift d (x, y) := by
  have hi (v w : Bool) (i : Fin m) :
      sideIncrement (boxLift c) v w i = sideIncrement (boxLift d) v w i := by
    have hf := congrArg (fun a : BoundaryData m => a.2 (v, w, i)) h
    have hc := sideIncrement_abs (boxLift_isHeight hm c) v w i
    have hd := sideIncrement_abs (boxLift_isHeight hm d) v w i
    rcases (abs_eq (by decide : 0 ≤ (1 : ℤ))).mp hc with hc | hc <;>
      rcases (abs_eq (by decide : 0 ≤ (1 : ℤ))).mp hd with hd | hd
    · exact hc.trans hd.symm
    · simp [boundaryData, hc, hd] at hf
    · simp [boundaryData, hc, hd] at hf
    · exact hc.trans hd.symm
  have ho : boxLift c (0, 0) = boxLift d (0, 0) := by simp
  have hd0 (z : ℤ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ (m : ℤ)) :
      boxLift c (z, 0) = boxLift d (z, 0) :=
    eq_on_interval_of_eq_diff (f := fun t => boxLift c (t, 0))
      (g := fun t => boxLift d (t, 0)) ho (hi false false) hz₀ hz₁
  have hl0 (z : ℤ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ (m : ℤ)) :
      boxLift c (0, z) = boxLift d (0, z) :=
    eq_on_interval_of_eq_diff (f := fun t => boxLift c (0, t))
      (g := fun t => boxLift d (0, t)) ho (hi true false) hz₀ hz₁
  have hm' : 0 ≤ (m : ℤ) := by positivity
  rcases hb with rfl | rfl | rfl | rfl
  · exact hl0 y hy₀ hy₁
  · exact eq_on_interval_of_eq_diff (f := fun t => boxLift c (m, t))
      (g := fun t => boxLift d (m, t)) (hd0 m hm' le_rfl) (hi true true) hy₀ hy₁
  · exact hd0 x hx₀ hx₁
  · exact eq_on_interval_of_eq_diff (f := fun t => boxLift c (t, m))
      (g := fun t => boxLift d (t, m)) (hl0 m hm' le_rfl) (hi false true) hx₀ hx₁

private theorem eq_of_eq_on_boundary_and_interior {m : ℕ} (hm : 0 < m)
    {c d : ProperBoxColoring (m + 1)} (h : boundaryData c = boundaryData d)
    (hi : ∀ x y : ℤ, 0 < x → x < (m : ℤ) → 0 < y → y < (m : ℤ) →
      boxLift c (x, y) = boxLift d (x, y)) : c = d := by
  have ho : c.1 (0, 0) = d.1 (0, 0) := congrArg Prod.fst h
  apply Subtype.ext
  funext v
  rcases v with ⟨a, b⟩
  let x : ℤ := a.val
  let y : ℤ := b.val
  have hax : a.val ≤ m := Nat.lt_succ_iff.mp (ZMod.val_lt a)
  have hby : b.val ≤ m := Nat.lt_succ_iff.mp (ZMod.val_lt b)
  have hx₀ : 0 ≤ x := by positivity
  have hy₀ : 0 ≤ y := by positivity
  have hx₁ : x ≤ (m : ℤ) := Nat.cast_le.mpr hax
  have hy₁ : y ≤ (m : ℤ) := Nat.cast_le.mpr hby
  have he : boxLift c (x, y) = boxLift d (x, y) := by
    by_cases hb : x = 0 ∨ x = (m : ℤ) ∨ y = 0 ∨ y = (m : ℤ)
    · exact boxLift_eq_on_boundary hm h hx₀ hx₁ hy₀ hy₁ hb
    · exact hi x y (by omega) (by omega) (by omega) (by omega)
  have hc := boxLift_colour hm c hx₀ hx₁ hy₀ hy₁
  have hd := boxLift_colour hm d hx₀ hx₁ hy₀ hy₁
  rw [he, ho] at hc
  have hh := hc.symm.trans hd
  simpa only [x, y, Int.cast_natCast, ZMod.natCast_zmod_val] using hh

/-- A single class for a box of side `m+1` suffices for the lower count at
every torus side `2*q*m + 2*k`. The first bound compares that class with
all proper colourings of the box. -/
theorem exists_common_boundary_count (m : ℕ) (hm : 0 < m) :
    ∃ B : ℕ, 0 < B ∧
      Fintype.card (ProperBoxColoring (m + 1)) ≤ (3 * 2 ^ (4 * m)) * B ∧
      ∀ q k : ℕ, 0 < q → ∀ [NeZero (2 * q * m + 2 * k)],
        B ^ ((2 * q) ^ 2) ≤ Fintype.card (ZeroWindingEnvironment (2 * q * m + 2 * k)) := by
  classical
  let size (d : BoundaryData m) :=
    (univ.filter (fun c : ProperBoxColoring (m + 1) => boundaryData c = d)).card
  obtain ⟨d, _, hd⟩ := Finset.exists_max_image univ size univ_nonempty
  have hs : Fintype.card (ProperBoxColoring (m + 1)) ≤ (3 * 2 ^ (4 * m)) * size d := by
    change (univ : Finset (ProperBoxColoring (m + 1))).card ≤ _
    rw [card_eq_sum_card_fiberwise (f := @boundaryData m) (t := (univ : Finset (BoundaryData m)))
      (fun _ _ => mem_univ _)]
    calc
      _ ≤ ∑ e : BoundaryData m, size d := sum_le_sum hd
      _ = _ := by rw [sum_const_nat (fun _ _ => rfl), card_univ, card_boundaryData]
  have hpos : 0 < size d := by
    let c₀ := torusBoxColoring ⟨allForward (m + 1), ice_allForward (m + 1)⟩ 0
    have hpos' : 0 < Fintype.card (ProperBoxColoring (m + 1)) :=
      Fintype.card_pos_iff.mpr ⟨c₀⟩
    exact Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hs; omega)
  refine ⟨size d, hpos, hs, ?_⟩
  intro q k hq _
  let S := univ.filter (fun c : ProperBoxColoring (m + 1) => boundaryData c = d)
  let H (c : S) (x y : ℤ) := boxLift c.1 (x, y)
  have hdata (c : S) : boundaryData c.1 = d := (mem_filter.mp c.2).2
  have hcount := card_pow_le_zeroWindingEnvironment_of_common_boundary
    m q k hm hq H
    (fun c a b _ _ _ _ => (boxLift_isHeight hm c.1 (a, b)).1)
    (fun c a b _ _ _ _ => (boxLift_isHeight hm c.1 (a, b)).2)
    (fun c c' _ _ ha₀ ha₁ hb₀ hb₁ hb => boxLift_eq_on_boundary hm
      ((hdata c).trans (hdata c').symm) ha₀ ha₁ hb₀ hb₁ hb)
    (fun c => boxLift_origin c.1)
    (fun c c' he => Subtype.ext (eq_of_eq_on_boundary_and_interior hm
      ((hdata c).trans (hdata c').symm) he))
  simpa only [Fintype.card_coe, S, size] using hcount

end
end SquareIce.TorusLimit
