import SquareIce.InfiniteVolume.Basic

/-! # Local determination of height increments from arrows -/

namespace SquareIce.ComponentBandBridge.O3LocalDependence

open InfiniteVolume

/-- A finite box of actual arrow observations. -/
def BoxArrowAgreement (R : ℕ) (ω η : Environment) : Prop :=
  ∀ x : Lattice, |x.1| ≤ (R : ℤ) → |x.2| ≤ (R : ℤ) →
    ω.omega1 x = η.omega1 x ∧ ω.omega2 x = η.omega2 x

private lemma intSum_eq_of_interval {R : ℕ} {f g : ℤ → ℤ} {n : ℤ}
    (hn : |n| ≤ (R : ℤ))
    (h : ∀ k : ℤ, -(R : ℤ) ≤ k → k < (R : ℤ) → f k = g k) :
    intSum f n = intSum g n := by
  rw [abs_le] at hn
  cases n with
  | ofNat n =>
    have hnR : n ≤ R := by
      have hi : Int.ofNat n ≤ (R : ℤ) := hn.2
      change (n : ℤ) ≤ (R : ℤ) at hi
      exact_mod_cast hi
    simp only [intSum_ofNat]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    apply h
    · omega
    · exact_mod_cast hk'.trans_le hnR
  | negSucc n =>
    simp only [intSum_negSucc]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    apply h <;> omega

/-- The actual path used to define the height stays within the arrow box. -/
theorem normalizedHeight_eq_of_boxArrowAgreement {R : ℕ}
    {ω η : Environment} (h : BoxArrowAgreement R ω η)
    (x : Lattice) (hx : |x.1| ≤ (R : ℤ)) (hy : |x.2| ≤ (R : ℤ)) :
    normalizedHeight ω x = normalizedHeight η x := by
  unfold normalizedHeight potential
  congr 1
  · apply intSum_eq_of_interval hy
    intro k hlo hhi
    have hk : |k+1| ≤ (R : ℤ) := by rw [abs_le]; omega
    have h0 : |(0:ℤ)| ≤ (R:ℤ) := by simp
    simpa [verticalForm] using (h (0,k+1) h0 hk).1
  · apply intSum_eq_of_interval hx
    intro k hlo hhi
    have hk : |k+1| ≤ (R : ℤ) := by rw [abs_le]; omega
    simpa [horizontalForm] using congrArg Neg.neg (h (k+1,x.2) hk hy).2

/-- Arrows in a box determine the height relative to its centre throughout
the same box. -/
theorem normalizedHeight_sub_eq_of_centeredArrowAgreement {R : ℕ}
    {ω η : Environment} (a : Lattice)
    (h : ∀ x : Lattice, |x.1 - a.1| ≤ (R : ℤ) → |x.2 - a.2| ≤ (R : ℤ) →
      ω.omega1 x = η.omega1 x ∧ ω.omega2 x = η.omega2 x)
    (z : Lattice) (hz₁ : |z.1 - a.1| ≤ (R : ℤ)) (hz₂ : |z.2 - a.2| ≤ (R : ℤ)) :
    normalizedHeight ω z - normalizedHeight ω a =
      normalizedHeight η z - normalizedHeight η a := by
  have ht : BoxArrowAgreement R (translate a ω) (translate a η) := by
    intro x hx₁ hx₂
    exact h (x + a) (by simpa using hx₁) (by simpa using hx₂)
  have heq := normalizedHeight_eq_of_boxArrowAgreement ht (z - a) hz₁ hz₂
  simpa only [normalizedHeight_translate, sub_add_cancel] using heq

end SquareIce.ComponentBandBridge.O3LocalDependence
