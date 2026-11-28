import SquareIce.TorusLimit.Entropy.Boundary
import SquareIce.TorusLimit.BalancedConditioning

open SquareIce Environment Environment.Torus
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaFiniteRectangles

namespace SquareIce.TorusLimit.Entropy

open SquareIce.TorusLimit

noncomputable section

/-- Inclusion of both-zero configurations in the balanced sector. -/
def zeroWindingToBalanced (n : ℕ) [NeZero n] (ω : ZeroWindingEnvironment n) :
    BalancedEnvironment n := ⟨ω.1, ω.2.1⟩

@[simp] theorem card_zeroWinding_le_balanced (n : ℕ) [NeZero n] :
    Fintype.card (ZeroWindingEnvironment n) ≤ Fintype.card (BalancedEnvironment n) := by
  apply Fintype.card_le_of_injective (zeroWindingToBalanced n)
  intro v w hvw
  apply Subtype.ext
  exact congrArg (fun z : BalancedEnvironment n => z.1) hvw

@[simp] theorem card_balanced_le_ice (n : ℕ) [NeZero n] :
    Fintype.card (BalancedEnvironment n) ≤ Fintype.card (IceEnvironment n) := by
  apply Fintype.card_le_of_injective (fun ω : BalancedEnvironment n => ω.1)
  intro v w hvw
  exact Subtype.ext hvw

@[simp] theorem card_zeroWinding_le_ice (n : ℕ) [NeZero n] :
    Fintype.card (ZeroWindingEnvironment n) ≤ Fintype.card (IceEnvironment n) :=
  (card_zeroWinding_le_balanced n).trans (card_balanced_le_ice n)

/-- The normalized periodic height restricted to the `N × N` square for
`N = n+1`. -/
def iceBoxHeight (n : ℕ) [NeZero (n + 1)] (ω : IceEnvironment (n + 1)) :
    BoxHeight n :=
  ⟨fun v => normalizedHeight (periodicLift ω) (v : ℤ × ℤ), by
    constructor
    · intro v w hvw
      exact (isHeight_iff_adjacent _).mp
        ((isHeight_iff_oneLipschitz _).mpr (normalizedHeight_oneLipschitz _))
        (v : ℤ × ℤ) (w : ℤ × ℤ) hvw
    · exact normalizedHeight_zero _⟩

/-- The at most two unit-length rows of arrows not obtained as differences of
heights with both endpoints in the box. -/
def IceBoxData (n : ℕ) [NeZero (n + 1)] :=
  BoxHeight n × ((ZMod (n + 1) → Arrow) × (ZMod (n + 1) → Arrow))

noncomputable instance iceBoxDataFintype (n : ℕ) [NeZero (n + 1)] :
    Fintype (IceBoxData n) := by
  classical
  unfold IceBoxData
  infer_instance

/-- Restricted height plus the bottom horizontal and left vertical rows. -/
def iceBoxData (n : ℕ) [NeZero (n + 1)] (ω : IceEnvironment (n + 1)) :
    IceBoxData n :=
  (iceBoxHeight n ω, (fun a => ω.1.arrow (a, 0) 0,
    fun b => ω.1.arrow (0, b) 1))

/-- Every torus representative lies in the closed `[0,n]^2` rectangle. -/
theorem planeRepresentative_mem_box (n : ℕ) [NeZero (n + 1)] (v : Vertex (n + 1)) :
    planeRepresentative v ∈ Rectangle (n : ℤ) (n : ℤ) := by
  rcases v with ⟨a, b⟩
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  simp only [planeRepresentative, Rectangle, Set.mem_Icc, Prod.le_def]
  exact ⟨⟨by positivity, by positivity⟩, by omega, by omega⟩

/-- The predecessor of a nonbottom row remains in the box. -/
theorem planeRepresentative_sub_vertical_mem_box (n : ℕ) [NeZero (n + 1)]
    (a b : ZMod (n + 1)) (hb : b ≠ 0) :
    planeRepresentative (a, b) - (0, 1) ∈ Rectangle (n : ℤ) (n : ℤ) := by
  have ha := ZMod.val_lt a
  have hb' := ZMod.val_lt b
  have hbpos := ZMod.val_pos.mpr hb
  simp only [planeRepresentative, Rectangle, Set.mem_Icc, Prod.le_def,
    Prod.fst_sub, Prod.snd_sub]
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

/-- The predecessor of a nonleft column remains in the box. -/
theorem planeRepresentative_sub_horizontal_mem_box (n : ℕ) [NeZero (n + 1)]
    (a b : ZMod (n + 1)) (ha : a ≠ 0) :
    planeRepresentative (a, b) - (1, 0) ∈ Rectangle (n : ℤ) (n : ℤ) := by
  have ha' := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hapos := ZMod.val_pos.mpr ha
  simp only [planeRepresentative, Rectangle, Set.mem_Icc, Prod.le_def,
    Prod.fst_sub, Prod.snd_sub]
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

/-- The first height difference formula at a torus arrow. -/
theorem ice_arrow_zero_eq_height (n : ℕ) [NeZero (n + 1)]
    (ω : IceEnvironment (n + 1)) (v : Vertex (n + 1)) :
    arrowIntValue (ω.1.arrow v 0) =
      normalizedHeight (periodicLift ω) (planeRepresentative v) -
      normalizedHeight (periodicLift ω) (planeRepresentative v - (0, 1)) := by
  have hp := periodicLift_arrow (n + 1) ω 0 (planeRepresentative v)
  rw [vertexMod_planeRepresentative] at hp
  exact hp.symm.trans (normalizedHeight_rep (periodicLift ω) (planeRepresentative v)).1

/-- The second height difference formula at a torus arrow. -/
theorem ice_arrow_one_eq_height (n : ℕ) [NeZero (n + 1)]
    (ω : IceEnvironment (n + 1)) (v : Vertex (n + 1)) :
    arrowIntValue (ω.1.arrow v 1) =
      normalizedHeight (periodicLift ω) (planeRepresentative v - (1, 0)) -
      normalizedHeight (periodicLift ω) (planeRepresentative v) := by
  have hp := periodicLift_arrow (n + 1) ω 1 (planeRepresentative v)
  rw [vertexMod_planeRepresentative] at hp
  exact hp.symm.trans (normalizedHeight_rep (periodicLift ω) (planeRepresentative v)).2

/-- Height on the square plus the two boundary rows recovers every arrow. -/
theorem iceBoxData_injective (n : ℕ) [NeZero (n + 1)] :
    Function.Injective (iceBoxData n) := by
  intro ω η he
  apply Subtype.ext
  apply Configuration.ext
  funext v i
  have hheight : iceBoxHeight n ω = iceBoxHeight n η := congrArg Prod.fst he
  have hvalue (x : ℤ × ℤ) (hx : x ∈ Rectangle (n : ℤ) (n : ℤ)) :
      normalizedHeight (periodicLift ω) x = normalizedHeight (periodicLift η) x := by
    exact congrArg (fun H : BoxHeight n => H.1 ⟨x, hx⟩) hheight
  have hint : arrowIntValue (ω.1.arrow v i) = arrowIntValue (η.1.arrow v i) := by
    rcases v with ⟨a, b⟩
    fin_cases i
    · change arrowIntValue (ω.1.arrow (a, b) 0) = arrowIntValue (η.1.arrow (a, b) 0)
      by_cases hb : b = 0
      · subst b
        have h := congrArg (fun d : IceBoxData n => d.2.1 a) he
        exact congrArg arrowIntValue h
      · rw [ice_arrow_zero_eq_height, ice_arrow_zero_eq_height,
          hvalue _ (planeRepresentative_mem_box n (a, b)),
          hvalue _ (planeRepresentative_sub_vertical_mem_box n a b hb)]
    · change arrowIntValue (ω.1.arrow (a, b) 1) = arrowIntValue (η.1.arrow (a, b) 1)
      by_cases ha : a = 0
      · subst a
        have h := congrArg (fun d : IceBoxData n => d.2.2 b) he
        exact congrArg arrowIntValue h
      · rw [ice_arrow_one_eq_height, ice_arrow_one_eq_height,
          hvalue _ (planeRepresentative_mem_box n (a, b)),
          hvalue _ (planeRepresentative_sub_horizontal_mem_box n a b ha)]
  exact arrowIntValue_injective hint

@[simp] theorem card_iceBoxData (n : ℕ) [NeZero (n + 1)] :
    Fintype.card (IceBoxData n) =
      2 ^ (2 * (n + 1)) * Fintype.card (BoxHeight n) := by
  classical
  have hArrow : Fintype.card Arrow = 2 := by decide
  simp only [IceBoxData, Fintype.card_prod, Fintype.card_fun, ZMod.card, hArrow]
  rw [show 2 * (n + 1) = (n + 1) + (n + 1) by omega, pow_add]
  ring

/-- Raw torus configurations have the handoff's upper bound in anchored-height
normalization. -/
theorem card_ice_le_two_pow_mul_boxHeight (n : ℕ) [NeZero (n + 1)] :
    Fintype.card (IceEnvironment (n + 1)) ≤
      2 ^ (2 * (n + 1)) * Fintype.card (BoxHeight n) := by
  rw [← card_iceBoxData n]
  exact Fintype.card_le_of_injective (iceBoxData n) (iceBoxData_injective n)

/-- Division-free integer form of `Z_N ≤ 2^(2*N) * C_N / 3`, where `N=n+1`
and `BoxColoring n` is exactly the proper-colouring space of `B_N`. -/
theorem three_mul_card_ice_le_two_pow_mul_boxColoring (n : ℕ) [NeZero (n + 1)] :
    3 * Fintype.card (IceEnvironment (n + 1)) ≤
      2 ^ (2 * (n + 1)) * Fintype.card (BoxColoring n) := by
  have h := Nat.mul_le_mul_left 3 (card_ice_le_two_pow_mul_boxHeight n)
  rw [card_boxColoring]
  calc
    3 * Fintype.card (IceEnvironment (n + 1)) ≤
        3 * (2 ^ (2 * (n + 1)) * Fintype.card (BoxHeight n)) := h
    _ = 2 ^ (2 * (n + 1)) * (3 * Fintype.card (BoxHeight n)) := by ring

/-- The same raw-cardinality upper bound with real division by three. -/
theorem card_ice_le_two_pow_mul_boxColoring_div_three (n : ℕ) [NeZero (n + 1)] :
    (Fintype.card (IceEnvironment (n + 1)) : ℝ) ≤
      (2 ^ (2 * (n + 1)) * (Fintype.card (BoxColoring n) : ℝ)) / 3 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  have h := three_mul_card_ice_le_two_pow_mul_boxColoring n
  exact_mod_cast (show Fintype.card (IceEnvironment (n + 1)) * 3 ≤
    2 ^ (2 * (n + 1)) * Fintype.card (BoxColoring n) by
      simpa only [Nat.mul_comm] using h)

/-- The raw upper bound at an arbitrary nonzero side, indexed directly by the
colouring space on `B_N`. -/
theorem three_mul_card_ice_le_two_pow_mul_boxColoring_of_neZero (N : ℕ) [NeZero N] :
    3 * Fintype.card (IceEnvironment N) ≤
      2 ^ (2 * N) * Fintype.card (BoxColoring (N - 1)) := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => simpa using three_mul_card_ice_le_two_pow_mul_boxColoring n

/-- Complete finite sandwich at an actual side `N=2*q*m+2*k`.  No probability
limit, balancedness probability, or winding probability is required. -/
theorem torus_card_sandwich (m q k : ℕ) [NeZero (2 * q * m + 2 * k)]
    (hm : 0 < m) (hq : 0 < q) :
    ((Fintype.card (BoxColoring m) : ℝ) / (3 * 2 ^ (4 * m))) ^ ((2 * q) ^ 2) ≤
        (Fintype.card (ZeroWindingEnvironment (2 * q * m + 2 * k)) : ℝ) ∧
      Fintype.card (ZeroWindingEnvironment (2 * q * m + 2 * k)) ≤
        Fintype.card (BalancedEnvironment (2 * q * m + 2 * k)) ∧
      Fintype.card (BalancedEnvironment (2 * q * m + 2 * k)) ≤
        Fintype.card (IceEnvironment (2 * q * m + 2 * k)) ∧
      3 * Fintype.card (IceEnvironment (2 * q * m + 2 * k)) ≤
        2 ^ (2 * (2 * q * m + 2 * k)) * Fintype.card (BoxColoring (2 * q * m + 2 * k - 1)) := by
  exact ⟨card_pow_le_zeroWinding_of_largestBoundaryClass m q k hm hq,
    card_zeroWinding_le_balanced _, card_balanced_le_ice _,
    three_mul_card_ice_le_two_pow_mul_boxColoring_of_neZero _⟩

end

end SquareIce.TorusLimit.Entropy
