import SquareIce.Probability.RaySpinkaIndependentSquareCount

set_option warningAsError true
set_option autoImplicit false

/-!
# Largest common-boundary classes for reflected entropy boxes

Two side selectors together with a position on a side give a finite
modulo-three boundary signature.  Equal signatures and equal interior heights
give equal `BoxHeight`s.  A largest signature class therefore supplies the
ordinary compatible-box hypotheses of the alternating square count.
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

/-- Modulo-three colours on the four sides.  The first selector chooses a
vertical side; the second chooses the far rather than near side. -/
def boxBoundaryCode (m : ℕ) (h : BoxHeight m) :
    Bool × Bool × Fin (m + 1) → ZMod 3 :=
  fun p =>
    if p.1 then
      (boxHeightExtension m h (if p.2.1 then (m : ℤ) else 0) p.2.2.1 : ZMod 3)
    else
      (boxHeightExtension m h p.2.2.1 (if p.2.1 then (m : ℤ) else 0) : ZMod 3)

lemma card_boxBoundaryCode (m : ℕ) :
    Fintype.card (Bool × Bool × Fin (m + 1) → ZMod 3) = 3 ^ (4 * (m + 1)) := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, ZMod.card,
    Fintype.card_fin]
  congr 1
  omega

/-- There is a positive-size largest modulo-three boundary class. -/
theorem exists_boxBoundaryClass (m : ℕ) :
    ∃ S : Finset (BoxHeight m), 0 < S.card ∧
      Fintype.card (BoxHeight m) ≤ 3 ^ (4 * (m + 1)) * S.card ∧
      ∀ h ∈ S, ∀ g ∈ S, boxBoundaryCode m h = boxBoundaryCode m g := by
  classical
  let size (d : Bool × Bool × Fin (m + 1) → ZMod 3) :=
    (Finset.univ.filter fun h : BoxHeight m => boxBoundaryCode m h = d).card
  obtain ⟨d, -, hd⟩ := Finset.exists_max_image Finset.univ size Finset.univ_nonempty
  let S := Finset.univ.filter fun h : BoxHeight m => boxBoundaryCode m h = d
  have hcard : Fintype.card (BoxHeight m) ≤ 3 ^ (4 * (m + 1)) * S.card := by
    change Finset.univ.card ≤ _
    rw [Finset.card_eq_sum_card_fiberwise (f := boxBoundaryCode m)
      (t := (Finset.univ : Finset (Bool × Bool × Fin (m + 1) → ZMod 3)))
      (fun _ _ => Finset.mem_univ _)]
    calc
      _ ≤ ∑ _e : Bool × Bool × Fin (m + 1) → ZMod 3, size d :=
        Finset.sum_le_sum hd
      _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ,
        card_boxBoundaryCode]
  have hpos : 0 < S.card := by
    have hp : 0 < Fintype.card (BoxHeight m) := Fintype.card_pos
    exact Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.mul_zero] at hcard; omega)
  refine ⟨S, hpos, hcard, ?_⟩
  intro h hh g hg
  exact (Finset.mem_filter.mp hh).2.trans (Finset.mem_filter.mp hg).2.symm

private lemma boxHeightExtension_origin' (m : ℕ) (h : BoxHeight m) :
    boxHeightExtension m h 0 0 = 0 := boxHeightExtension_origin m h

private lemma horizontal_eq_of_code {m : ℕ} {h g : BoxHeight m}
    (hc : boxBoundaryCode m h = boxBoundaryCode m g) (w : Bool)
    (hstart : boxHeightExtension m h 0 (if w then (m : ℤ) else 0) =
      boxHeightExtension m g 0 (if w then (m : ℤ) else 0))
    {x : ℤ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ (m : ℤ)) :
    boxHeightExtension m h x (if w then (m : ℤ) else 0) =
      boxHeightExtension m g x (if w then (m : ℤ) else 0) := by
  have hcolor (i : ℕ) (hi : i ≤ m) :
      ((boxHeightExtension m h i (if w then (m : ℤ) else 0) : ℤ) : ZMod 3) =
        ((boxHeightExtension m g i (if w then (m : ℤ) else 0) : ℤ) : ZMod 3) := by
    have he := congrFun hc (false, (w, ⟨i, by omega⟩))
    simpa only [boxBoundaryCode, Bool.false_eq_true, ↓reduceIte] using he
  have he (j : ℕ) (hj : j ≤ m) :
      boxHeightExtension m h j (if w then (m : ℤ) else 0) =
        boxHeightExtension m g j (if w then (m : ℤ) else 0) := by
    induction j with
    | zero => simpa using hstart
    | succ j ih =>
        have hj' : j < m := by omega
        have hj0 : 0 ≤ (j : ℤ) := by positivity
        have hjM : (j : ℤ) ≤ (m : ℤ) := by exact_mod_cast hj'.le
        have hjm : (j : ℤ) < (m : ℤ) := by exact_mod_cast hj'
        have hy0 : 0 ≤ (if w then (m : ℤ) else 0) := by split <;> omega
        have hyM : (if w then (m : ℤ) else 0) ≤ (m : ℤ) := by split <;> omega
        have hs := eq_of_abs_one_of_cast_eq
          (boxHeightExtension_horizontal m h j (if w then (m : ℤ) else 0)
            hj0 hjm hy0 hyM)
          (boxHeightExtension_horizontal m g j (if w then (m : ℤ) else 0)
            hj0 hjm hy0 hyM)
          (by
            have hcj := hcolor j hj'.le
            have hcs := hcolor (j + 1) hj
            push_cast at hcs ⊢
            rw [hcj, hcs])
        have hp := ih hj'.le
        push_cast at hs ⊢
        linarith
  have hx : x.toNat ≤ m := by
    have hxc : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx₀
    exact_mod_cast hxc.trans_le hx₁
  simpa only [Int.toNat_of_nonneg hx₀] using he x.toNat hx

private lemma vertical_eq_of_code {m : ℕ} {h g : BoxHeight m}
    (hc : boxBoundaryCode m h = boxBoundaryCode m g) (w : Bool)
    (hstart : boxHeightExtension m h (if w then (m : ℤ) else 0) 0 =
      boxHeightExtension m g (if w then (m : ℤ) else 0) 0)
    {y : ℤ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ (m : ℤ)) :
    boxHeightExtension m h (if w then (m : ℤ) else 0) y =
      boxHeightExtension m g (if w then (m : ℤ) else 0) y := by
  have hcolor (i : ℕ) (hi : i ≤ m) :
      ((boxHeightExtension m h (if w then (m : ℤ) else 0) i : ℤ) : ZMod 3) =
        ((boxHeightExtension m g (if w then (m : ℤ) else 0) i : ℤ) : ZMod 3) := by
    have he := congrFun hc (true, (w, ⟨i, by omega⟩))
    simpa only [boxBoundaryCode, ↓reduceIte] using he
  have he (j : ℕ) (hj : j ≤ m) :
      boxHeightExtension m h (if w then (m : ℤ) else 0) j =
        boxHeightExtension m g (if w then (m : ℤ) else 0) j := by
    induction j with
    | zero => simpa using hstart
    | succ j ih =>
        have hj' : j < m := by omega
        have hj0 : 0 ≤ (j : ℤ) := by positivity
        have hjM : (j : ℤ) ≤ (m : ℤ) := by exact_mod_cast hj'.le
        have hjm : (j : ℤ) < (m : ℤ) := by exact_mod_cast hj'
        have hx0 : 0 ≤ (if w then (m : ℤ) else 0) := by split <;> omega
        have hxM : (if w then (m : ℤ) else 0) ≤ (m : ℤ) := by split <;> omega
        have hs := eq_of_abs_one_of_cast_eq
          (boxHeightExtension_vertical m h (if w then (m : ℤ) else 0) j
            hx0 hxM hj0 hjm)
          (boxHeightExtension_vertical m g (if w then (m : ℤ) else 0) j
            hx0 hxM hj0 hjm)
          (by
            have hcj := hcolor j hj'.le
            have hcs := hcolor (j + 1) hj
            push_cast at hcs ⊢
            rw [hcj, hcs])
        have hp := ih hj'.le
        push_cast at hs ⊢
        linarith
  have hy : y.toNat ≤ m := by
    have hyc : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy₀
    exact_mod_cast hyc.trans_le hy₁
  simpa only [Int.toNat_of_nonneg hy₀] using he y.toNat hy

lemma boxHeightExtension_eq_on_boundary_of_code {m : ℕ} {h g : BoxHeight m}
    (hc : boxBoundaryCode m h = boxBoundaryCode m g)
    {x y : ℤ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ (m : ℤ)) (hy₀ : 0 ≤ y) (hy₁ : y ≤ (m : ℤ))
    (hb : x = 0 ∨ x = (m : ℤ) ∨ y = 0 ∨ y = (m : ℤ)) :
    boxHeightExtension m h x y = boxHeightExtension m g x y := by
  have hm0 : 0 ≤ (m : ℤ) := by positivity
  have horigin : boxHeightExtension m h 0 0 = boxHeightExtension m g 0 0 := by
    rw [boxHeightExtension_origin', boxHeightExtension_origin']
  have hleft (y : ℤ) (hy₀ : 0 ≤ y) (hy₁ : y ≤ (m : ℤ)) :
      boxHeightExtension m h 0 y = boxHeightExtension m g 0 y := by
    simpa using vertical_eq_of_code hc false horigin hy₀ hy₁
  have hbottom (x : ℤ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ (m : ℤ)) :
      boxHeightExtension m h x 0 = boxHeightExtension m g x 0 := by
    simpa using horizontal_eq_of_code hc false horigin hx₀ hx₁
  have hrightStart : boxHeightExtension m h (m : ℤ) 0 =
      boxHeightExtension m g (m : ℤ) 0 := hbottom m hm0 le_rfl
  have hright (y : ℤ) (hy₀ : 0 ≤ y) (hy₁ : y ≤ (m : ℤ)) :
      boxHeightExtension m h (m : ℤ) y = boxHeightExtension m g (m : ℤ) y := by
    simpa using vertical_eq_of_code hc true hrightStart hy₀ hy₁
  have htopStart : boxHeightExtension m h 0 (m : ℤ) =
      boxHeightExtension m g 0 (m : ℤ) := hleft m hm0 le_rfl
  have htop (x : ℤ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ (m : ℤ)) :
      boxHeightExtension m h x (m : ℤ) = boxHeightExtension m g x (m : ℤ) := by
    simpa using horizontal_eq_of_code hc true htopStart hx₀ hx₁
  rcases hb with rfl | rfl | rfl | rfl
  · exact hleft y hy₀ hy₁
  · exact hright y hy₀ hy₁
  · exact hbottom x hx₀ hx₁
  · exact htop x hx₀ hx₁

lemma boxHeight_eq_of_code_and_interior {m : ℕ} {h g : BoxHeight m}
    (hc : boxBoundaryCode m h = boxBoundaryCode m g)
    (hint : ∀ a b, 0 < a → a < (m : ℤ) → 0 < b → b < (m : ℤ) →
      boxHeightExtension m h a b = boxHeightExtension m g a b) : h = g := by
  apply Subtype.ext
  funext v
  rcases v with ⟨⟨x, y⟩, hv⟩
  have hv' : (0 ≤ x ∧ x ≤ (m : ℤ)) ∧ (0 ≤ y ∧ y ≤ (m : ℤ)) := by
    simp only [RaySpinkaFiniteRectangles.Rectangle, Set.mem_Icc, Prod.le_def] at hv
    tauto
  rcases hv' with ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩
  change h.1 ⟨(x, y), hv⟩ = g.1 ⟨(x, y), hv⟩
  rw [← boxHeightExtension_apply m h hx₀ hx₁ hy₀ hy₁,
    ← boxHeightExtension_apply m g hx₀ hx₁ hy₀ hy₁]
  by_cases hb : x = 0 ∨ x = (m : ℤ) ∨ y = 0 ∨ y = (m : ℤ)
  · exact boxHeightExtension_eq_on_boundary_of_code hc hx₀ hx₁ hy₀ hy₁ hb
  · push Not at hb
    exact hint x y (by omega) (by omega) (by omega) (by omega)

@[instance_reducible] private noncomputable def rectangleCountFintype (m : ℕ) :
    Fintype (RaySpinkaFiniteRectangles.Rectangle (m : ℤ) (m : ℤ)) :=
  (RaySpinkaFiniteRectangles.rectangle_isFiniteSimplyConnected
    (by positivity) (by positivity)).1.fintype

/-- Crude finite uniform bound on every anchored box height. -/
def boxHeightUniformBound (m : ℕ) : ℕ := by
  let _ := rectangleCountFintype m
  exact ∑ h : BoxHeight m, ∑ v : RaySpinkaFiniteRectangles.Rectangle (m : ℤ) (m : ℤ),
    (h.1 v).natAbs

lemma abs_boxHeightExtension_le_uniform (m : ℕ) (h : BoxHeight m)
    {a b : ℤ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ (m : ℤ)) (hb₀ : 0 ≤ b) (hb₁ : b ≤ (m : ℤ)) :
    |boxHeightExtension m h a b| ≤ (boxHeightUniformBound m : ℤ) := by
  let _ := rectangleCountFintype m
  let v : RaySpinkaFiniteRectangles.Rectangle (m : ℤ) (m : ℤ) :=
    ⟨(a, b), by
      simp only [RaySpinkaFiniteRectangles.Rectangle, Set.mem_Icc, Prod.le_def]
      exact ⟨⟨ha₀, hb₀⟩, ha₁, hb₁⟩⟩
  have hv : (h.1 v).natAbs ≤
      ∑ w : RaySpinkaFiniteRectangles.Rectangle (m : ℤ) (m : ℤ), (h.1 w).natAbs := by
    exact Finset.single_le_sum
      (f := fun w : RaySpinkaFiniteRectangles.Rectangle (m : ℤ) (m : ℤ) => (h.1 w).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have hh : (∑ w : RaySpinkaFiniteRectangles.Rectangle (m : ℤ) (m : ℤ),
      (h.1 w).natAbs) ≤ boxHeightUniformBound m := by
    exact Finset.single_le_sum
      (f := fun h : BoxHeight m =>
        ∑ w : RaySpinkaFiniteRectangles.Rectangle (m : ℤ) (m : ℤ), (h.1 w).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ h)
  rw [boxHeightExtension_apply m h ha₀ ha₁ hb₀ hb₁]
  change |(h.1 v : ℤ)| ≤ (boxHeightUniformBound m : ℤ)
  have hnat : (h.1 v).natAbs ≤ boxHeightUniformBound m := hv.trans hh
  rw [← Int.natCast_natAbs]
  exact_mod_cast hnat

/-- The compatible largest/specified boundary class, injected into an exact
alternating square. -/
theorem card_boundaryClass_pow_le_height01 {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (S : Finset (BoxHeight m))
    (hS : ∀ h ∈ S, ∀ g ∈ S, boxBoundaryCode m h = boxBoundaryCode m g) :
    S.card ^ ((2 * q) ^ 2) ≤
      @Fintype.card (FiniteAlternating.Height01
        (positiveSquare (countSquareSide m q (boxHeightUniformBound m))))
        (FiniteAlternating.height01Fintype _ (finiteSimplyConnected_positiveSquare _)) := by
  classical
  let height : S → ℤ → ℤ → ℤ := fun h => boxHeightExtension m h.1
  have hcount := card_pow_le_height01_countSquareSide
    (B := S) m q (boxHeightUniformBound m) hm hq height
    (fun h a b ha₀ ha₁ hb₀ hb₁ => boxHeightExtension_horizontal m h.1 a b ha₀ ha₁ hb₀ hb₁)
    (fun h a b ha₀ ha₁ hb₀ hb₁ => boxHeightExtension_vertical m h a b ha₀ ha₁ hb₀ hb₁)
    (fun h g a b ha₀ ha₁ hb₀ hb₁ hb =>
      boxHeightExtension_eq_on_boundary_of_code (hS h.1 h.2 g.1 g.2)
        ha₀ ha₁ hb₀ hb₁ hb)
    (fun h => boxHeightExtension_origin m h.1)
    (fun h a b ha₀ ha₁ hb₀ hb₁ =>
      abs_boxHeightExtension_le_uniform m h.1 ha₀ ha₁ hb₀ hb₁)
    (fun h g hi => Subtype.ext (boxHeight_eq_of_code_and_interior
      (hS h.1 h.2 g.1 g.2) hi))
  simpa only [Fintype.card_coe] using hcount

end
end SquareIce.RaySpinka.AlternatingBoundaryCount
