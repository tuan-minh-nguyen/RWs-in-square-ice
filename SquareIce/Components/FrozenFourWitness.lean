import SquareIce.Components.FrozenResidual

/-!
# A certified frozen-minus configuration on the actual four-torus

The periodic triangle wave below gives an explicit normalized `TorusHeight 4`.
At the even face `(2,0)` its four neighbour heights are `-1,-1,-3,-3`.
Consequently no common-neighbour insertion is available there and the
configuration belongs to the frozen-minus part of the empty plus-cylinder.
This is a witness that the residual in `FrozenResidual` is nonempty; it is
not a counterexample to `HasPlusBranching`, which is not asserted here.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open scoped BigOperators

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy

noncomputable section

/-- The four-periodic triangle wave with values `0,1,2,1`. -/
def triangleFour (z : ℤ) : ℤ := |(z + 1) % 4 - 1|

lemma triangleFour_zero : triangleFour 0 = 0 := by norm_num [triangleFour]
lemma triangleFour_one : triangleFour 1 = 1 := by norm_num [triangleFour]
lemma triangleFour_two : triangleFour 2 = 2 := by norm_num [triangleFour]
lemma triangleFour_three : triangleFour 3 = 1 := by norm_num [triangleFour]

lemma triangleFour_period (z : ℤ) : triangleFour (z + 4) = triangleFour z := by
  unfold triangleFour
  rw [show z + 4 + 1 = (z + 1) + 4 by ring, Int.add_emod]
  simp

lemma abs_triangleFour_succ_sub (z : ℤ) :
    |triangleFour (z + 1) - triangleFour z| = 1 := by
  have hl : 0 ≤ z % 4 := Int.emod_nonneg z (by norm_num)
  have hu : z % 4 < 4 := Int.emod_lt_of_pos z (by norm_num)
  have hr : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  rcases hr with hr | hr | hr | hr <;>
    norm_num [triangleFour, Int.add_emod, hr, Int.emod_eq_of_lt]

lemma abs_triangleFour_prev_sub (z : ℤ) :
    |triangleFour (z - 1) - triangleFour z| = 1 := by
  have h := abs_triangleFour_succ_sub (z - 1)
  rw [show z - 1 + 1 = z by ring] at h
  rwa [abs_sub_comm]

/-- The corresponding periodic normalized height on the four-torus. -/
def frozenFourFunction (x : Lattice) : ℤ :=
  -triangleFour x.1 - triangleFour x.2

lemma frozenFourFunction_zero : frozenFourFunction 0 = 0 := by
  norm_num [frozenFourFunction, triangleFour]

lemma frozenFourFunction_oneLipschitz : OneLipschitz frozenFourFunction := by
  intro x y hxy
  have hsx : |frozenFourFunction (x + (1, 0)) - frozenFourFunction x| = 1 := by
    rw [show frozenFourFunction (x + (1, 0)) - frozenFourFunction x =
      -(triangleFour (x.1 + 1) - triangleFour x.1) by
        simp [frozenFourFunction]; ring, abs_neg]
    exact abs_triangleFour_succ_sub x.1
  have hpx : |frozenFourFunction (x - (1, 0)) - frozenFourFunction x| = 1 := by
    rw [show frozenFourFunction (x - (1, 0)) - frozenFourFunction x =
      -(triangleFour (x.1 - 1) - triangleFour x.1) by
        simp [frozenFourFunction]; ring, abs_neg]
    exact abs_triangleFour_prev_sub x.1
  have hsy : |frozenFourFunction (x + (0, 1)) - frozenFourFunction x| = 1 := by
    rw [show frozenFourFunction (x + (0, 1)) - frozenFourFunction x =
      -(triangleFour (x.2 + 1) - triangleFour x.2) by
        simp [frozenFourFunction], abs_neg]
    exact abs_triangleFour_succ_sub x.2
  have hpy : |frozenFourFunction (x - (0, 1)) - frozenFourFunction x| = 1 := by
    rw [show frozenFourFunction (x - (0, 1)) - frozenFourFunction x =
      -(triangleFour (x.2 - 1) - triangleFour x.2) by
        simp [frozenFourFunction], abs_neg]
    exact abs_triangleFour_prev_sub x.2
  rcases hxy with hxy | hxy | hxy | hxy
  · subst y
    rwa [abs_sub_comm]
  · have hy : y = x - (1, 0) := by rw [hxy]; abel
    subst y
    rwa [abs_sub_comm]
  · subst y
    rwa [abs_sub_comm]
  · have hy : y = x - (0, 1) := by rw [hxy]; abel
    subst y
    rwa [abs_sub_comm]

lemma frozenFourFunction_periodic : PeriodicHeight 4
    ⟨frozenFourFunction, frozenFourFunction_zero, frozenFourFunction_oneLipschitz⟩ := by
  intro x
  constructor
  · change frozenFourFunction (x + (((4 : ℕ) : ℤ), 0)) = frozenFourFunction x
    simp [frozenFourFunction, triangleFour_period]
  · change frozenFourFunction (x + (0, ((4 : ℕ) : ℤ))) = frozenFourFunction x
    simp [frozenFourFunction, triangleFour_period]

/-- An explicit element of the exact zero-winding periodic-height carrier. -/
def frozenFourHeight : TorusHeight 4 where
  val := ⟨frozenFourFunction, frozenFourFunction_zero, frozenFourFunction_oneLipschitz⟩
  property := frozenFourFunction_periodic

lemma frozenFourHeight_apply (x : Lattice) :
    frozenFourHeight.1.1 x = frozenFourFunction x := rfl

lemma frozenFour_not_legalCenter : ¬ LegalCenter 4 frozenFourHeight ((2, 0) : Lattice) := by
  intro hf
  have hne := hf.2 ((2, 0) : Lattice) ((2, 1) : Lattice)
    (show Adjacent ((2, 0) : Lattice) ((2, 1) : Lattice) from Or.inr (Or.inr (Or.inl rfl))) rfl
  norm_num [centreAnchor, frozenFourHeight_apply, frozenFourFunction,
    triangleFour, Int.add_emod, Int.emod_eq_of_lt] at hne

lemma evenSpin_frozenFour :
    evenSpin frozenFourHeight.1.1 ((2, 0) : Lattice) = -1 := by
  norm_num [evenSpin, signPow, frozenFourHeight_apply, frozenFourFunction,
    triangleFour, Int.add_emod, Int.emod_eq_of_lt]

/-- The frozen residual is inhabited already in the empty plus-cylinder on
the four-torus. -/
theorem frozenFour_mem_frozenMinus :
    frozenFourHeight ∈ frozenMinus (n := 4) (fun _ : Unit => ((2, 0) : Lattice)) ∅ () := by
  apply mem_frozenMinus.mpr
  constructor
  · apply mem_frozenCylinder.mpr
    exact ⟨by simp, frozenFour_not_legalCenter⟩
  · exact evenSpin_frozenFour

theorem frozenMinus_nonempty_four :
    (frozenMinus (n := 4) (fun _ : Unit => ((2, 0) : Lattice)) ∅ ()).Nonempty :=
  ⟨frozenFourHeight, frozenFour_mem_frozenMinus⟩

lemma frozenFour_neighbour_values :
    (frozenFourHeight.1.1 ((3, 0) : Lattice),
      frozenFourHeight.1.1 ((1, 0) : Lattice),
      frozenFourHeight.1.1 ((2, 1) : Lattice),
      frozenFourHeight.1.1 ((2, -1) : Lattice)) = (-1, -1, -3, -3) := by
  norm_num [frozenFourHeight_apply, frozenFourFunction, triangleFour,
    Int.add_emod, Int.emod_eq_of_lt]

/-- The same plane height has every positive multiple of four as a period. -/
lemma frozenFourFunction_periodic_four_mul (m : ℕ) : PeriodicHeight (4 * (m + 1))
    ⟨frozenFourFunction, frozenFourFunction_zero, frozenFourFunction_oneLipschitz⟩ := by
  induction m with
  | zero => simpa using frozenFourFunction_periodic
  | succ m ih =>
    intro x
    constructor
    · change frozenFourFunction (x + (((4 * (m + 1 + 1) : ℕ) : ℤ), 0)) =
        frozenFourFunction x
      calc
        _ = frozenFourFunction
            ((x + (((4 * (m + 1) : ℕ) : ℤ), 0)) + ((4 : ℤ), 0)) := by
          congr 1
          apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add,
            Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] <;> ring
        _ = frozenFourFunction (x + (((4 * (m + 1) : ℕ) : ℤ), 0)) :=
          (frozenFourFunction_periodic _).1
        _ = frozenFourFunction x := (ih x).1
    · change frozenFourFunction (x + (0, ((4 * (m + 1 + 1) : ℕ) : ℤ))) =
        frozenFourFunction x
      calc
        _ = frozenFourFunction
            ((x + (0, (((4 * (m + 1) : ℕ) : ℤ)))) + (0, (4 : ℤ))) := by
          congr 1
          apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add,
            Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] <;> ring
        _ = frozenFourFunction (x + (0, (((4 * (m + 1) : ℕ) : ℤ)))) :=
          (frozenFourFunction_periodic _).2
        _ = frozenFourFunction x := (ih x).2

/-- The frozen configuration realized on every `4*(m+1)` torus. -/
def frozenFourHeightMultiple (m : ℕ) : TorusHeight (4 * (m + 1)) where
  val := ⟨frozenFourFunction, frozenFourFunction_zero, frozenFourFunction_oneLipschitz⟩
  property := frozenFourFunction_periodic_four_mul m

lemma frozenFourHeightMultiple_apply (m : ℕ) (x : Lattice) :
    (frozenFourHeightMultiple m).1.1 x = frozenFourFunction x := rfl

lemma frozenFourMultiple_not_legalCenter (m : ℕ) :
    ¬ LegalCenter (4 * (m + 1)) (frozenFourHeightMultiple m) ((2, 0) : Lattice) := by
  intro hf
  have hne := hf.2 ((2, 0) : Lattice) ((2, 1) : Lattice)
    (show Adjacent ((2, 0) : Lattice) ((2, 1) : Lattice) from
      Or.inr (Or.inr (Or.inl rfl))) rfl
  norm_num [centreAnchor, frozenFourHeightMultiple_apply, frozenFourFunction,
    triangleFour, Int.add_emod, Int.emod_eq_of_lt] at hne

lemma evenSpin_frozenFourMultiple (m : ℕ) :
    evenSpin (frozenFourHeightMultiple m).1.1 ((2, 0) : Lattice) = -1 := by
  norm_num [evenSpin, signPow, frozenFourHeightMultiple_apply, frozenFourFunction,
    triangleFour, Int.add_emod, Int.emod_eq_of_lt]

/-- Frozen-minus residuals survive on arbitrarily large four-periodic tori.
This obstructs a universal all-centres-local-flip argument, not branch ratio
`two` itself. -/
theorem frozenMinus_nonempty_four_mul (m : ℕ) :
    (frozenMinus (n := 4 * (m + 1)) (fun _ : Unit => ((2, 0) : Lattice)) ∅ ()).Nonempty := by
  refine ⟨frozenFourHeightMultiple m, mem_frozenMinus.mpr ⟨?_, ?_⟩⟩
  · apply mem_frozenCylinder.mpr
    exact ⟨by simp, frozenFourMultiple_not_legalCenter m⟩
  · exact evenSpin_frozenFourMultiple m

end
end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
