import SquareIce.TorusLimit.Entropy.FiniteBox

open scoped BigOperators
open SquareIce Environment Environment.Torus
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaFiniteRectangles

namespace SquareIce.TorusLimit.Entropy

/-- The four positively oriented sides: bottom, right, top, left. -/
def boundaryPoint (m : ℕ) (side : Fin 4) (i : ℤ) : ℤ × ℤ :=
  ![ (i, 0), ((m : ℤ), i), (i, (m : ℤ)), (0, i) ] side

/-- Signs of the `4*m` unit increments around the four sides. -/
def BoundarySignature (m : ℕ) := (Fin m × Fin 4) → Arrow

noncomputable instance boundarySignatureFintype (m : ℕ) : Fintype (BoundarySignature m) := by
  classical
  unfold BoundarySignature
  infer_instance

/-- Encode one side increment by its sign. -/
noncomputable def boundarySignature (m : ℕ) (h : BoxHeight m) : BoundarySignature m :=
  fun p => arrowOfInteger
    (boxHeightExtension m h (boundaryPoint m p.2 (p.1 + 1)).1
        (boundaryPoint m p.2 (p.1 + 1)).2 -
      boxHeightExtension m h (boundaryPoint m p.2 p.1).1
        (boundaryPoint m p.2 p.1).2)

@[simp] theorem card_boundarySignature (m : ℕ) :
    Fintype.card (BoundarySignature m) = 2 ^ (4 * m) := by
  classical
  have hArrow : Fintype.card Arrow = 2 := by decide
  simp only [BoundarySignature, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, hArrow]
  congr 1
  omega

/-- Every encoded side increment really is a unit increment. -/
theorem boundarySignature_abs (m : ℕ) (h : BoxHeight m) (p : Fin m × Fin 4) :
    |boxHeightExtension m h (boundaryPoint m p.2 (p.1 + 1)).1
        (boundaryPoint m p.2 (p.1 + 1)).2 -
      boxHeightExtension m h (boundaryPoint m p.2 p.1).1
        (boundaryPoint m p.2 p.1).2| = 1 := by
  rcases p with ⟨i, side⟩
  have hi₀ : 0 ≤ (i : ℤ) := by positivity
  have him : (i : ℤ) < (m : ℤ) := by exact_mod_cast i.isLt
  fin_cases side
  · simpa [boundaryPoint] using
      boxHeightExtension_horizontal m h (i : ℤ) 0 hi₀ him (by rfl) (by positivity)
  · simpa [boundaryPoint] using
      boxHeightExtension_vertical m h (m : ℤ) (i : ℤ) (by positivity) (by rfl) hi₀ him
  · simpa [boundaryPoint, add_comm] using
      boxHeightExtension_horizontal m h (i : ℤ) (m : ℤ) hi₀ him (by positivity) (by rfl)
  · simpa [boundaryPoint] using
      boxHeightExtension_vertical m h 0 (i : ℤ) (by rfl) (by positivity) hi₀ him

/-- Equal signatures propagate equality from one side vertex to the next. -/
theorem boundarySignature_step (m : ℕ) {h g : BoxHeight m}
    (hs : boundarySignature m h = boundarySignature m g)
    (side : Fin 4) (i : Fin m)
    (hstart : boxHeightExtension m h (boundaryPoint m side i).1
        (boundaryPoint m side i).2 =
      boxHeightExtension m g (boundaryPoint m side i).1
        (boundaryPoint m side i).2) :
    boxHeightExtension m h (boundaryPoint m side (i + 1)).1
        (boundaryPoint m side (i + 1)).2 =
      boxHeightExtension m g (boundaryPoint m side (i + 1)).1
        (boundaryPoint m side (i + 1)).2 := by
  have he := congrFun hs (i, side)
  change arrowOfInteger _ = arrowOfInteger _ at he
  have hv := congrArg arrowIntValue he
  rw [arrowIntValue_arrowOfInteger (abs_one_cases (boundarySignature_abs m h (i, side))),
    arrowIntValue_arrowOfInteger (abs_one_cases (boundarySignature_abs m g (i, side)))] at hv
  linarith

/-- Induction along any one of the four oriented sides. -/
theorem boundaryPath_eq_ofNat (m : ℕ) {h g : BoxHeight m}
    (hs : boundarySignature m h = boundarySignature m g) (side : Fin 4)
    (n : ℕ) (hn : n ≤ m)
    (hzero : boxHeightExtension m h (boundaryPoint m side 0).1
        (boundaryPoint m side 0).2 =
      boxHeightExtension m g (boundaryPoint m side 0).1
        (boundaryPoint m side 0).2) :
    boxHeightExtension m h (boundaryPoint m side n).1
        (boundaryPoint m side n).2 =
      boxHeightExtension m g (boundaryPoint m side n).1
        (boundaryPoint m side n).2 := by
  induction n with
  | zero => exact hzero
  | succ n ih =>
      have hnm : n < m := by omega
      have hprev := ih (show n ≤ m by omega)
      exact boundarySignature_step m hs side ⟨n, hnm⟩ hprev

/-- Equality of signatures determines equality on the entire boundary. -/
theorem boxHeightExtension_eq_of_boundarySignature (m : ℕ) {h g : BoxHeight m}
    (hs : boundarySignature m h = boundarySignature m g)
    {a b : ℤ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ (m : ℤ))
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ (m : ℤ))
    (hb : a = 0 ∨ a = (m : ℤ) ∨ b = 0 ∨ b = (m : ℤ)) :
    boxHeightExtension m h a b = boxHeightExtension m g a b := by
  have horigin : boxHeightExtension m h (boundaryPoint m 0 0).1
      (boundaryPoint m 0 0).2 = boxHeightExtension m g (boundaryPoint m 0 0).1
      (boundaryPoint m 0 0).2 := by
    simp only [boundaryPoint, Matrix.cons_val_zero, boxHeightExtension_origin]
  have hleftOrigin : boxHeightExtension m h (boundaryPoint m 3 0).1
      (boundaryPoint m 3 0).2 = boxHeightExtension m g (boundaryPoint m 3 0).1
      (boundaryPoint m 3 0).2 := by
    simpa [boundaryPoint] using horigin
  have hrightOrigin : boxHeightExtension m h (boundaryPoint m 1 0).1
      (boundaryPoint m 1 0).2 = boxHeightExtension m g (boundaryPoint m 1 0).1
      (boundaryPoint m 1 0).2 := by
    have hbase := boundaryPath_eq_ofNat m hs 0 m (by rfl) horigin
    simpa [boundaryPoint] using hbase
  have htopOrigin : boxHeightExtension m h (boundaryPoint m 2 0).1
      (boundaryPoint m 2 0).2 = boxHeightExtension m g (boundaryPoint m 2 0).1
      (boundaryPoint m 2 0).2 := by
    have hbase := boundaryPath_eq_ofNat m hs 3 m (by rfl) hleftOrigin
    simpa [boundaryPoint] using hbase
  rcases hb with rfl | rfl | rfl | rfl
  · have hnat : b.toNat ≤ m := by
      have hz : ((b.toNat : ℕ) : ℤ) ≤ (m : ℤ) := by
        rwa [Int.toNat_of_nonneg hb₀]
      exact_mod_cast hz
    have he := boundaryPath_eq_ofNat m hs 3 b.toNat hnat hleftOrigin
    simpa [boundaryPoint, Int.toNat_of_nonneg hb₀] using he
  · have hnat : b.toNat ≤ m := by
      have hz : ((b.toNat : ℕ) : ℤ) ≤ (m : ℤ) := by
        rwa [Int.toNat_of_nonneg hb₀]
      exact_mod_cast hz
    have he := boundaryPath_eq_ofNat m hs 1 b.toNat hnat hrightOrigin
    simpa [boundaryPoint, Int.toNat_of_nonneg hb₀] using he
  · have hnat : a.toNat ≤ m := by
      have hz : ((a.toNat : ℕ) : ℤ) ≤ (m : ℤ) := by
        rwa [Int.toNat_of_nonneg ha₀]
      exact_mod_cast hz
    have he := boundaryPath_eq_ofNat m hs 0 a.toNat hnat horigin
    simpa [boundaryPoint, Int.toNat_of_nonneg ha₀] using he
  · have hnat : a.toNat ≤ m := by
      have hz : ((a.toNat : ℕ) : ℤ) ≤ (m : ℤ) := by
        rwa [Int.toNat_of_nonneg ha₀]
      exact_mod_cast hz
    have he := boundaryPath_eq_ofNat m hs 2 a.toNat hnat htopOrigin
    simpa [boundaryPoint, Int.toNat_of_nonneg ha₀] using he

/-- Values in the rectangle determine an anchored box height. -/
theorem boxHeight_eq_of_extension_eq (m : ℕ) {h g : BoxHeight m}
    (he : ∀ a b : ℤ, 0 ≤ a → a ≤ (m : ℤ) → 0 ≤ b → b ≤ (m : ℤ) →
      boxHeightExtension m h a b = boxHeightExtension m g a b) : h = g := by
  apply Subtype.ext
  funext v
  rcases v with ⟨⟨a, b⟩, hv⟩
  simp only [Rectangle, Set.mem_Icc, Prod.le_def] at hv
  have he' := he a b hv.1.1 hv.2.1 hv.1.2 hv.2.2
  rwa [boxHeightExtension_apply m h hv.1.1 hv.2.1 hv.1.2 hv.2.2,
    boxHeightExtension_apply m g hv.1.1 hv.2.1 hv.1.2 hv.2.2] at he'

/-- One largest common-boundary fibre of the box-height map. -/
def BoundaryClass (m : ℕ) (s : BoundarySignature m) :=
  {h : BoxHeight m // boundarySignature m h = s}

noncomputable instance boundaryClassFintype (m : ℕ) (s : BoundarySignature m) :
    Fintype (BoundaryClass m s) := by
  classical
  exact Subtype.fintype _

/-- The height family in a fixed fibre has exactly the common-boundary input
of the reflected-box counting theorem. -/
theorem boundaryClass_common_boundary (m : ℕ) (s : BoundarySignature m)
    (v w : BoundaryClass m s) {a b : ℤ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ (m : ℤ)) (hb₀ : 0 ≤ b) (hb₁ : b ≤ (m : ℤ))
    (hb : a = 0 ∨ a = (m : ℤ) ∨ b = 0 ∨ b = (m : ℤ)) :
    boxHeightExtension m v.1 a b = boxHeightExtension m w.1 a b :=
  boxHeightExtension_eq_of_boundarySignature m (v.2.trans w.2.symm)
    ha₀ ha₁ hb₀ hb₁ hb

/-- Interior values recover an element of a fixed common-boundary fibre. -/
theorem boundaryClass_determined (m : ℕ) (s : BoundarySignature m)
    (v w : BoundaryClass m s)
    (hd : ∀ a b : ℤ, 0 < a → a < (m : ℤ) → 0 < b → b < (m : ℤ) →
      boxHeightExtension m v.1 a b = boxHeightExtension m w.1 a b) : v = w := by
  apply Subtype.ext
  apply boxHeight_eq_of_extension_eq
  intro a b ha₀ ha₁ hb₀ hb₁
  by_cases hb : a = 0 ∨ a = (m : ℤ) ∨ b = 0 ∨ b = (m : ℤ)
  · exact boundaryClass_common_boundary m s v w ha₀ ha₁ hb₀ hb₁ hb
  · simp only [not_or] at hb
    exact hd a b (by omega) (by omega) (by omega) (by omega)

/-- A largest fibre has at least the average number of anchored heights. -/
theorem exists_boundaryClass_card_boxHeight_le (m : ℕ) :
    ∃ s : BoundarySignature m, Fintype.card (BoxHeight m) ≤
      2 ^ (4 * m) * Fintype.card (BoundaryClass m s) := by
  classical
  have hne : (Finset.univ : Finset (BoundarySignature m)).Nonempty :=
    ⟨fun _ => Arrow.forward, Finset.mem_univ _⟩
  obtain ⟨s, -, hs⟩ := Finset.exists_max_image Finset.univ
    (fun t : BoundarySignature m => Fintype.card (BoundaryClass m t)) hne
  refine ⟨s, ?_⟩
  have hpartition : Fintype.card (BoxHeight m) =
      ∑ t : BoundarySignature m, Fintype.card (BoundaryClass m t) := by
    change (Finset.univ : Finset (BoxHeight m)).card = _
    rw [Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (BoxHeight m)))
      (t := (Finset.univ : Finset (BoundarySignature m)))
      (f := boundarySignature m) (by simp)]
    apply Finset.sum_congr rfl
    intro t ht
    exact (Fintype.card_subtype (fun h : BoxHeight m => boundarySignature m h = t)).symm
  calc
    Fintype.card (BoxHeight m) =
        ∑ t : BoundarySignature m, Fintype.card (BoundaryClass m t) := hpartition
    _ ≤ ∑ _t : BoundarySignature m, Fintype.card (BoundaryClass m s) := by
      exact Finset.sum_le_sum (fun t _ => hs t (Finset.mem_univ t))
    _ = 2 ^ (4 * m) * Fintype.card (BoundaryClass m s) := by
      simp [card_boundarySignature, Nat.mul_comm]

/-- In colouring normalization, a largest common-boundary class has the
handoff's `C_{m+1}/(3*2^(4*m))` lower bound in integer product form. -/
theorem exists_boundaryClass_card_boxColoring_le (m : ℕ) :
    ∃ s : BoundarySignature m, Fintype.card (BoxColoring m) ≤
      3 * (2 ^ (4 * m) * Fintype.card (BoundaryClass m s)) := by
  obtain ⟨s, hs⟩ := exists_boundaryClass_card_boxHeight_le m
  exact ⟨s, by simpa only [card_boxColoring] using Nat.mul_le_mul_left 3 hs⟩

/-- The required compiled reflected-box theorem applied to a largest native
common-boundary class.  The side length is `2*q*m+2*k`, with both `m` and `q`
strictly positive, exactly as required by the construction. -/
theorem card_pow_le_zeroWinding_of_largestBoundaryClass (m q k : ℕ)
    [NeZero (2 * q * m + 2 * k)] (hm : 0 < m) (hq : 0 < q) :
    ((Fintype.card (BoxColoring m) : ℝ) / (3 * 2 ^ (4 * m))) ^ ((2 * q) ^ 2) ≤
      (Fintype.card (ZeroWindingEnvironment (2 * q * m + 2 * k)) : ℝ) := by
  classical
  obtain ⟨s, hs⟩ := exists_boundaryClass_card_boxColoring_le m
  have hpow := card_pow_le_zeroWindingEnvironment_of_common_boundary
    (B := BoundaryClass m s) m q k hm hq
    (height := fun v a b => boxHeightExtension m v.1 a b)
    (horizontal := by
      intro v a b ha₀ ha₁ hb₀ hb₁
      exact boxHeightExtension_horizontal m v.1 a b ha₀ ha₁ hb₀ hb₁)
    (vertical := by
      intro v a b ha₀ ha₁ hb₀ hb₁
      exact boxHeightExtension_vertical m v.1 a b ha₀ ha₁ hb₀ hb₁)
    (boundary := by
      intro v w a b ha₀ ha₁ hb₀ hb₁ hb
      exact boundaryClass_common_boundary m s v w ha₀ ha₁ hb₀ hb₁ hb)
    (origin := by
      intro v
      exact boxHeightExtension_origin m v.1)
    (determined := by
      intro v w hd
      exact boundaryClass_determined m s v w hd)
  have hden : (0 : ℝ) < 3 * 2 ^ (4 * m) := by positivity
  have hsReal : (Fintype.card (BoxColoring m) : ℝ) ≤
      3 * (2 ^ (4 * m) * (Fintype.card (BoundaryClass m s) : ℝ)) := by
    exact_mod_cast hs
  have hclass : (Fintype.card (BoxColoring m) : ℝ) / (3 * 2 ^ (4 * m)) ≤
      (Fintype.card (BoundaryClass m s) : ℝ) := by
    rw [div_le_iff₀ hden]
    calc
      (Fintype.card (BoxColoring m) : ℝ) ≤
          3 * (2 ^ (4 * m) * (Fintype.card (BoundaryClass m s) : ℝ)) := hsReal
      _ = (Fintype.card (BoundaryClass m s) : ℝ) * (3 * 2 ^ (4 * m)) := by ring
  have hpowReal : (Fintype.card (BoundaryClass m s) : ℝ) ^ ((2 * q) ^ 2) ≤
      (Fintype.card (ZeroWindingEnvironment (2 * q * m + 2 * k)) : ℝ) := by
    exact_mod_cast hpow
  exact (pow_le_pow_left₀ (by positivity) hclass ((2 * q) ^ 2)).trans hpowReal

end SquareIce.TorusLimit.Entropy
