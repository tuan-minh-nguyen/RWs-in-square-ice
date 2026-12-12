import SquareIce.TorusLimit.ZeroWindingTwoGauge

/-!
# The auxiliary edges on the square torus

We use the two diagonal edges at each square of the face lattice to index
the agreement sets in DKKLM, Definition 18.1 (arXiv:2603.06268v1).
The even and odd diagonals are paired by their common midpoint. We sum
the auxiliary-edge weights at fixed arrows before normalizing the law.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce.Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

/-- The first period restriction in Definition 18.1, written on the
normalized lift of the actual torus arrow field. -/
abbrev E8Environment (L : ℕ) :=
  {ω : IceEnvironment L // HasEightPeriodGains L (normalizedHeight (periodicLift ω))}

noncomputable instance e8EnvironmentFintype (L : ℕ) [NeZero L] :
    Fintype (E8Environment L) := by
  classical
  exact Subtype.fintype _

/-- A both-zero-winding arrow field belongs to the E8 sector. -/
def ofZeroWinding {L : ℕ} [NeZero L] (ω : ZeroWindingEnvironment L) : E8Environment L :=
  ⟨ω.1, zeroWinding_hasEightPeriodGains ω⟩

private lemma height_add_period {L : ℕ} (ω : IceEnvironment L)
    (x z : Lattice) (hz : vertexMod L z = 0) :
    normalizedHeight (periodicLift ω) (x + z) =
      normalizedHeight (periodicLift ω) x + normalizedHeight (periodicLift ω) z := by
  have ht := periodicLift_translate L ω z
  rw [hz, zero_vadd] at ht
  have hh := congrFun (normalizedHeight_translate (periodicLift ω) z) x
  rw [← ht] at hh
  omega

/-- The two E8 period gains are equivalent to divisibility of every
height gain between two lifts of the same torus vertex. -/
theorem hasEightPeriodGains_iff_same_residue {L : ℕ} [NeZero L] (ω : IceEnvironment L) :
    HasEightPeriodGains L (normalizedHeight (periodicLift ω)) ↔
      ∀ x y, vertexMod L x = vertexMod L y →
        (8 : ℤ) ∣ normalizedHeight (periodicLift ω) y - normalizedHeight (periodicLift ω) x := by
  let h := normalizedHeight (periodicLift ω)
  have hz : h 0 = 0 := normalizedHeight_zero _
  have h₁ : vertexMod L ((L : ℤ), 0) = 0 := by simp [vertexMod]
  have h₂ : vertexMod L (0, (L : ℤ)) = 0 := by simp [vertexMod]
  constructor
  · intro hE
    change (8 : ℤ) ∣ h ((L : ℤ), 0) - h 0 ∧ (8 : ℤ) ∣ h (0, (L : ℤ)) - h 0 at hE
    simp only [hz, sub_zero] at hE
    let period : AddSubgroup Lattice :=
      { carrier := {z | vertexMod L z = 0 ∧ (8 : ℤ) ∣ h z}
        zero_mem' := ⟨by simp [vertexMod], by rw [hz]; exact dvd_zero _⟩
        add_mem' := by
          intro u v hu hv
          have he : h (u + v) = h u + h v := height_add_period ω u v hv.1
          exact ⟨by rw [vertexMod_add, hu.1, hv.1, add_zero],
            by rw [he]; exact dvd_add hu.2 hv.2⟩
        neg_mem' := by
          intro u hu
          have hu' : vertexMod L (-u) = 0 := by
            rw [← zero_sub u, vertexMod_sub, hu.1, sub_zero]
            simp [vertexMod]
          refine ⟨hu', ?_⟩
          have he := height_add_period ω (-u) u hu.1
          change h (-u + u) = h (-u) + h u at he
          rw [neg_add_cancel, hz] at he
          have hneg : h (-u) = -h u := by omega
          rw [hneg]
          exact dvd_neg.mpr hu.2 }
    intro x y hxy
    let z := y - x
    have hzmod : vertexMod L z = 0 := by simp [z, hxy]
    have hzform := eq_vertexRep_vertexMod_add_periods L z
    rw [hzmod] at hzform
    have hre : vertexRep L (0 : Vertex L) = 0 := by simp [vertexRep]
    rw [hre, zero_add] at hzform
    have hzperiod : z ∈ period := by
      rw [hzform]
      exact period.add_mem (period.zsmul_mem ⟨h₁, hE.1⟩ _)
        (period.zsmul_mem ⟨h₂, hE.2⟩ _)
    have hxy' := height_add_period ω x z hzmod
    rw [show x + z = y by dsimp [z]; abel] at hxy'
    rw [hxy', add_sub_cancel_left]
    exact hzperiod.2
  · intro hE
    exact ⟨hE 0 ((L : ℤ), 0) (by rw [h₁]; simp [vertexMod]),
      hE 0 (0, (L : ℤ)) (by rw [h₂]; simp [vertexMod])⟩

/-- The two endpoints of the even diagonal of a lifted unit square. -/
noncomputable def evenDiagonal (x : Lattice) : Lattice × Lattice := by
  classical
  exact if EvenFace x then (x, x + (1, 1)) else (x + (1, 0), x + (0, 1))

/-- The complementary odd diagonal of that square. -/
noncomputable def oddDiagonal (x : Lattice) : Lattice × Lattice := by
  classical
  exact if EvenFace x then (x + (1, 0), x + (0, 1)) else (x, x + (1, 1))

private lemma diagonal_has_equal_heights {h : Lattice → ℤ} (hh : OneLipschitz h)
    (x : Lattice) : h x = h (x + (1, 1)) ∨ h (x + (1, 0)) = h (x + (0, 1)) := by
  have hab := height_step_pm hh (show Adjacent x (x + (1, 0)) from Or.inl rfl)
  have hac := height_step_pm hh (show Adjacent x (x + (0, 1)) from Or.inr (Or.inr (Or.inl rfl)))
  have hbd := height_step_pm hh (show Adjacent (x + (1, 0)) (x + (1, 1)) from
    Or.inr (Or.inr (Or.inl (by abel))))
  have hcd := height_step_pm hh (show Adjacent (x + (0, 1)) (x + (1, 1)) from
    Or.inl (by abel))
  omega

/-- Even-diagonal agreement, indexed by the corresponding unit square
on the torus. The odd dual edge has the same square index. -/
noncomputable def evenAgreements {L : ℕ} [NeZero L] (ω : IceEnvironment L) :
    Finset (Vertex L) := by
  classical
  let h := normalizedHeight (periodicLift ω)
  exact Finset.univ.filter (fun x =>
    h (evenDiagonal (vertexRep L x)).1 = h (evenDiagonal (vertexRep L x)).2)

/-- Squares whose odd diagonal has equal endpoint heights. -/
noncomputable def oddAgreements {L : ℕ} [NeZero L] (ω : IceEnvironment L) :
    Finset (Vertex L) := by
  classical
  let h := normalizedHeight (periodicLift ω)
  exact Finset.univ.filter (fun x =>
    h (oddDiagonal (vertexRep L x)).1 = h (oddDiagonal (vertexRep L x)).2)

/-- The ice rule forces agreement on at least one of the two diagonals. -/
theorem evenAgreements_union_oddAgreements {L : ℕ} [NeZero L] (ω : IceEnvironment L) :
    evenAgreements ω ∪ oddAgreements ω = Finset.univ := by
  classical
  ext x
  have h := diagonal_has_equal_heights (normalizedHeight_oneLipschitz (periodicLift ω))
    (vertexRep L x)
  simp only [Finset.mem_union, evenAgreements, oddAgreements, Finset.mem_filter,
    Finset.mem_univ, true_and, iff_true]
  let f := normalizedHeight (periodicLift ω)
  change f (evenDiagonal (vertexRep L x)).1 = f (evenDiagonal (vertexRep L x)).2 ∨
    f (oddDiagonal (vertexRep L x)).1 = f (oddDiagonal (vertexRep L x)).2
  by_cases hp : EvenFace (vertexRep L x)
  · simpa only [evenDiagonal, oddDiagonal, if_pos hp] using h
  · simpa only [evenDiagonal, oddDiagonal, if_neg hp] using h.symm

section FiniteEdges

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The two auxiliary-edge restrictions in (313) and (314). -/
abbrev Admissible (A D B : Finset α) : Prop := B ⊆ A ∧ B ∪ D = Finset.univ

private lemma admissible_iff_sdiff_subset {A D B : Finset α}
    (hcover : A ∪ D = Finset.univ) :
    Admissible A D B ↔ B ⊆ A ∧ A \ B ⊆ A ∩ D := by
  constructor
  · rintro ⟨hBA, hcover'⟩
    refine ⟨hBA, ?_⟩
    intro x hx
    rw [Finset.mem_sdiff] at hx
    apply Finset.mem_inter.mpr
    refine ⟨hx.1, ?_⟩
    have hx' : x ∈ B ∪ D := by rw [hcover']; exact Finset.mem_univ x
    exact (Finset.mem_union.mp hx').resolve_left hx.2
  · rintro ⟨hBA, hC⟩
    refine ⟨hBA, Finset.eq_univ_iff_forall.mpr ?_⟩
    intro x
    apply Finset.mem_union.mpr
    by_cases hx : x ∈ B
    · exact Or.inl hx
    · right
      have hx' : x ∈ A ∪ D := by rw [hcover]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hx' with ha | hd
      · exact (Finset.mem_inter.mp (hC (Finset.mem_sdiff.mpr ⟨ha, hx⟩))).2
      · exact hd

/-- Weight after cancelling the factors of `c` in (315). -/
noncomputable def auxiliaryWeight (c : ℝ≥0) (A D B : Finset α) : ℝ≥0 := by
  classical
  exact if Admissible A D B then (c - 1) ^ (A \ B).card else 0

/-- Pointwise equality with (313)--(315) on the E8 sector. -/
theorem auxiliaryWeight_eq_source (c : ℝ≥0) (hc : 1 ≤ c) (A D B : Finset α) :
    auxiliaryWeight c A D B =
      if Admissible A D B then c ^ A.card * c⁻¹ ^ B.card * (1 - c⁻¹) ^ (A \ B).card else 0 := by
  classical
  have hc0 : c ≠ 0 := ne_of_gt (zero_lt_one.trans_le hc)
  by_cases hB : Admissible A D B
  · simp only [auxiliaryWeight, if_pos hB]
    have hcancel : c * (1 - c⁻¹) = c - 1 := by
      rw [mul_tsub, mul_one, mul_inv_cancel₀ hc0]
    calc
      (c - 1) ^ (A \ B).card =
          (c * (1 - c⁻¹)) ^ (A \ B).card * (c * c⁻¹) ^ B.card := by
            rw [hcancel, mul_inv_cancel₀ hc0, one_pow, mul_one]
      _ = c ^ A.card * c⁻¹ ^ B.card * (1 - c⁻¹) ^ (A \ B).card := by
            rw [← Finset.card_sdiff_add_card_eq_card hB.1, pow_add, mul_pow, mul_pow]
            ac_rfl
  · simp [auxiliaryWeight, hB]

omit [Fintype α] in
private lemma sum_powerset_pow_card (u : ℝ≥0) (S : Finset α) :
    ∑ C ∈ S.powerset, u ^ C.card = (1 + u) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
      rw [Finset.sum_powerset_insert hx, Finset.card_insert_of_notMem hx, pow_succ, ← ih]
      have h : ∑ C ∈ S.powerset, u ^ (insert x C).card =
          ∑ C ∈ S.powerset, u ^ C.card * u := by
        apply Finset.sum_congr rfl
        intro C hC
        exact (congrArg (fun k : ℕ => u ^ k)
          (Finset.card_insert_of_notMem (fun hxC => hx (Finset.mem_powerset.mp hC hxC)))).trans
          (pow_succ _ _)
      rw [h, ← Finset.sum_mul, mul_add, mul_one]

/-- Summing the auxiliary-edge configurations leaves one factor of `c`
per square where both diagonals agree. -/
theorem sum_auxiliaryWeight (c : ℝ≥0) (hc : 1 ≤ c) {A D : Finset α}
    (hcover : A ∪ D = Finset.univ) :
    ∑ B : Finset α, auxiliaryWeight c A D B = c ^ (A ∩ D).card := by
  classical
  let S := Finset.univ.filter (Admissible A D)
  have hS (B : Finset α) : B ∈ S ↔ Admissible A D B := by simp [S]
  calc
    ∑ B : Finset α, auxiliaryWeight c A D B =
        ∑ B ∈ S, (c - 1) ^ (A \ B).card := by
          simp only [S, Finset.sum_filter, auxiliaryWeight]
    _ = ∑ C ∈ (A ∩ D).powerset, (c - 1) ^ C.card := by
          refine Finset.sum_nbij' (fun B => A \ B) (fun C => A \ C) ?_ ?_ ?_ ?_
            (fun _ _ => rfl)
          · intro B hB
            exact Finset.mem_powerset.mpr ((admissible_iff_sdiff_subset hcover).mp ((hS B).mp hB)).2
          · intro C hC
            have hC' := Finset.mem_powerset.mp hC
            have hCA : C ⊆ A := fun _ hx => (Finset.mem_inter.mp (hC' hx)).1
            apply (hS _).mpr
            exact (admissible_iff_sdiff_subset hcover).mpr
              ⟨Finset.sdiff_subset, by simpa only [Finset.sdiff_sdiff_eq_self hCA] using hC'⟩
          · intro B hB
            exact Finset.sdiff_sdiff_eq_self ((hS B).mp hB).1
          · intro C hC
            exact Finset.sdiff_sdiff_eq_self (fun _ hx =>
              (Finset.mem_inter.mp (Finset.mem_powerset.mp hC hx)).1)
    _ = c ^ (A ∩ D).card := by
          rw [sum_powerset_pow_card, add_comm 1, tsub_add_cancel_of_le hc]

/-- At square ice every agreement edge is open. -/
theorem auxiliaryWeight_one {A D : Finset α} (hcover : A ∪ D = Finset.univ)
    (B : Finset α) : auxiliaryWeight 1 A D B = if B = A then 1 else 0 := by
  classical
  by_cases h : B = A
  · subst B
    simp [auxiliaryWeight, Admissible, hcover]
  · rw [if_neg h]
    by_cases hB : Admissible A D B
    · have hne : (A \ B).card ≠ 0 := by
        intro hcard
        have hsub : A ⊆ B := by
          intro x hx
          by_contra hx'
          have hm := Finset.mem_sdiff.mpr ⟨hx, hx'⟩
          rw [Finset.card_eq_zero.mp hcard] at hm
          exact Finset.notMem_empty x hm
        exact h (Finset.Subset.antisymm hB.1 hsub)
      simp [auxiliaryWeight, zero_pow hne]
    · simp [auxiliaryWeight, hB]

end FiniteEdges

end SquareIce.TorusLimit.DKKLMAuxiliary
