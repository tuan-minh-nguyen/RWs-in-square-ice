import SquareIce.TorusLimit.DKKLMIsingLattice

/-!
# Signed Ising factors on the torus

The two factors of (269) use the same odd-diagonal graph. The sign fixes
which even agreements may open their dual edge. For each sign we prove
the lattice condition with the frozen open and closed edges in (263).
-/

open scoped BigOperators
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

/-- Odd torus faces, represented in the fundamental square. -/
abbrev OddTorusFace (L : ℕ) := {x : Vertex L // OddFace (vertexRep L x)}

noncomputable instance oddTorusFaceFintype (L : ℕ) [NeZero L] : Fintype (OddTorusFace L) := by
  classical
  exact Subtype.fintype _

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
private theorem oddFace_of_vertexMod_eq (hL : Even L) {x y : Lattice}
    (hxy : vertexMod L x = vertexMod L y) (hx : OddFace x) : OddFace y := by
  have hL' : Even (L : ℤ) := by exact_mod_cast hL
  obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x.1 y.1 L).mp (congrArg Prod.fst hxy)
  obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x.2 y.2 L).mp (congrArg Prod.snd hxy)
  have he₁ : Even (y.1 - x.1) := ha.symm ▸ hL'.mul_right a
  have he₂ : Even (y.2 - x.2) := hb.symm ▸ hL'.mul_right b
  rw [OddFace, Int.odd_iff] at hx ⊢
  rw [Int.even_iff] at he₁ he₂
  omega

private theorem oddTorusFace_vertexMod (hL : Even L) {x : Lattice} (hx : OddFace x) :
    OddFace (vertexRep L (vertexMod L x)) :=
  oddFace_of_vertexMod_eq hL (vertexMod_vertexRep _ _).symm hx

/-- The endpoints of the odd diagonal of a square of the even torus. -/
noncomputable def torusOddDiagonal (hL : Even L) (x : Vertex L) : OddTorusFace L × OddTorusFace L := by
  let y := vertexRep L x
  have h : OddFace (oddDiagonal y).1 ∧ OddFace (oddDiagonal y).2 := by
    by_cases hy : EvenFace y
    · simp only [oddDiagonal, if_pos hy]
      exact ⟨oddFace_of_even_adjacent (Or.inl rfl) hy,
        oddFace_of_even_adjacent (Or.inr (Or.inr (Or.inl rfl))) hy⟩
    · simp only [oddDiagonal, if_neg hy]
      have ho : OddFace y := Int.not_even_iff_odd.mp hy
      exact ⟨ho, oddFace_of_diagonal (Or.inl rfl) ho⟩
  exact (⟨vertexMod L (oddDiagonal y).1, oddTorusFace_vertexMod hL h.1⟩,
    ⟨vertexMod L (oddDiagonal y).2, oddTorusFace_vertexMod hL h.2⟩)

private def sameSignCoupling (r : ℝ) (s p q : Bool) : ℝ := if p = s ∧ q = s then r else 0

/-- Equation (263) at each square. `Q` is the revealed set of even edges
and `Qs` comprises those revealed open with sign `s`. The free agreement
edges of sign `s` have opening parameter `r = 1/c`. -/
noncomputable def torusSignedCoupling (s : Bool) (Q Qs : Finset (Vertex L)) (r : ℝ)
    (σ : Vertex L → Bool) (x : Vertex L) : ℝ :=
  if x ∈ Qs then 1 else if x ∈ Q then 0 else sameSignCoupling r s
    (σ (vertexMod L (evenDiagonal (vertexRep L x)).1)) (σ (vertexMod L (evenDiagonal (vertexRep L x)).2))

omit [NeZero L] in
theorem torusSignedCoupling_mem_Icc (s : Bool) (Q Qs : Finset (Vertex L)) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (σ : Vertex L → Bool) :
    torusSignedCoupling s Q Qs r σ ∈ Set.Icc 0 1 := by
  rcases hr with ⟨hr₀, hr₁⟩
  constructor <;> intro x <;> simp only [torusSignedCoupling, sameSignCoupling] <;>
    split_ifs <;> first | exact hr₀ | exact hr₁ | norm_num

private theorem sameSignCoupling_plus_lattice (r : ℝ) (hr : 0 ≤ r) (p q p' q' : Bool) :
    sameSignCoupling r true (p ⊓ p') (q ⊓ q') =
      min (sameSignCoupling r true p q) (sameSignCoupling r true p' q') ∧
    max (sameSignCoupling r true p q) (sameSignCoupling r true p' q') ≤
      sameSignCoupling r true (p ⊔ p') (q ⊔ q') := by
  cases p <;> cases q <;> cases p' <;> cases q' <;>
    simp [sameSignCoupling, hr]

private theorem sameSignCoupling_minus_lattice (r : ℝ) (hr : 0 ≤ r) (p q p' q' : Bool) :
    sameSignCoupling r false (p ⊔ p') (q ⊔ q') =
      min (sameSignCoupling r false p q) (sameSignCoupling r false p' q') ∧
    max (sameSignCoupling r false p q) (sameSignCoupling r false p' q') ≤
      sameSignCoupling r false (p ⊓ p') (q ⊓ q') := by
  cases p <;> cases q <;> cases p' <;> cases q' <;>
    simp [sameSignCoupling, hr]

omit [NeZero L] in
/-- The meet and join relations of (271) for the positive sign. -/
theorem torusPlusCoupling_lattice (Q Qs : Finset (Vertex L)) (r : ℝ) (hr : 0 ≤ r)
    (σ τ : Vertex L → Bool) :
    let a := torusSignedCoupling true Q Qs r
    a (σ ⊓ τ) = a σ ⊓ a τ ∧ a σ ⊔ a τ ≤ a (σ ⊔ τ) := by
  have pointwise (x : Vertex L) :
      let a := fun s => torusSignedCoupling true Q Qs r s x
      a (σ ⊓ τ) = min (a σ) (a τ) ∧ max (a σ) (a τ) ≤ a (σ ⊔ τ) := by
    by_cases h₁ : x ∈ Qs
    · simp [torusSignedCoupling, h₁]
    by_cases h₂ : x ∈ Q
    · simp [torusSignedCoupling, h₁, h₂]
    simpa only [torusSignedCoupling, if_neg h₁, if_neg h₂, Pi.inf_apply, Pi.sup_apply] using
      sameSignCoupling_plus_lattice r hr (σ _) (σ _) (τ _) (τ _)
  exact ⟨funext fun x => (pointwise x).1, fun x => (pointwise x).2⟩

omit [NeZero L] in
/-- For the negative sign the roles of the spin meet and join are reversed. -/
theorem torusMinusCoupling_lattice (Q Qs : Finset (Vertex L)) (r : ℝ) (hr : 0 ≤ r)
    (σ τ : Vertex L → Bool) :
    let a := torusSignedCoupling false Q Qs r
    a (σ ⊔ τ) = a σ ⊓ a τ ∧ a σ ⊔ a τ ≤ a (σ ⊓ τ) := by
  have pointwise (x : Vertex L) :
      let a := fun s => torusSignedCoupling false Q Qs r s x
      a (σ ⊔ τ) = min (a σ) (a τ) ∧ max (a σ) (a τ) ≤ a (σ ⊓ τ) := by
    by_cases h₁ : x ∈ Qs
    · simp [torusSignedCoupling, h₁]
    by_cases h₂ : x ∈ Q
    · simp [torusSignedCoupling, h₁, h₂]
    simpa only [torusSignedCoupling, if_neg h₁, if_neg h₂, Pi.inf_apply, Pi.sup_apply] using
      sameSignCoupling_minus_lattice r hr (σ _) (σ _) (τ _) (τ _)
  exact ⟨funext fun x => (pointwise x).1, fun x => (pointwise x).2⟩

/-- The signed Ising factor of (269) on the literal odd torus graph. -/
noncomputable def torusSignedIsingPartition (hL : Even L) (s : Bool) (Q Qs : Finset (Vertex L))
    (r : ℝ) (σ : Vertex L → Bool) : ℝ :=
  isingPartition (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
    (torusSignedCoupling s Q Qs r σ)

/-- Each signed partition function with frozen edges satisfies the lattice
condition as a function of the even spins. -/
theorem torusSignedIsingPartition_lattice (hL : Even L) (s : Bool) (Q Qs : Finset (Vertex L))
    (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (σ τ : Vertex L → Bool) :
    let Z := torusSignedIsingPartition hL s Q Qs r
    Z σ * Z τ ≤ Z (σ ⊓ τ) * Z (σ ⊔ τ) := by
  let u := fun x => (torusOddDiagonal hL x).1
  let v := fun x => (torusOddDiagonal hL x).2
  let a := torusSignedCoupling s Q Qs r
  have range (ξ : Vertex L → Bool) : a ξ ∈ Set.Icc 0 1 := torusSignedCoupling_mem_Icc s Q Qs r hr ξ
  have h := isingPartition_lattice u v (range σ).1 (range σ).2 (range τ).1 (range τ).2
  change isingPartition u v (a σ) * isingPartition u v (a τ) ≤
    isingPartition u v (a (σ ⊓ τ)) * isingPartition u v (a (σ ⊔ τ))
  cases s
  · have hc := torusMinusCoupling_lattice Q Qs r hr.1 σ τ
    change a (σ ⊔ τ) = a σ ⊓ a τ ∧ a σ ⊔ a τ ≤ a (σ ⊓ τ) at hc
    rw [← hc.1] at h
    rw [mul_comm (isingPartition u v (a (σ ⊓ τ)))]
    exact h.trans (mul_le_mul_of_nonneg_left
      (isingPartition_le_of_le u v ((range σ).1.trans le_sup_left) hc.2)
      (isingPartition_pos u v (range (σ ⊔ τ)).1).le)
  · have hc := torusPlusCoupling_lattice Q Qs r hr.1 σ τ
    change a (σ ⊓ τ) = a σ ⊓ a τ ∧ a σ ⊔ a τ ≤ a (σ ⊔ τ) at hc
    rw [← hc.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (isingPartition_le_of_le u v ((range σ).1.trans le_sup_left) hc.2)
      (isingPartition_pos u v (range (σ ⊓ τ)).1).le)

private def evenAgreementFactor (c : ℝ) (p q : Bool) : ℝ := if p = q then c else 1

private theorem evenAgreementFactor_lattice (c : ℝ) (hc : 1 ≤ c) (p q p' q' : Bool) :
    evenAgreementFactor c p q * evenAgreementFactor c p' q' ≤
    evenAgreementFactor c (p ⊓ p') (q ⊓ q') * evenAgreementFactor c (p ⊔ p') (q ⊔ q') := by
  have hcc : (1 : ℝ) ≤ c * c := by
    simpa only [one_mul] using mul_le_mul hc hc zero_le_one (zero_le_one.trans hc)
  cases p <;> cases q <;> cases p' <;> cases q' <;> simp [evenAgreementFactor, hcc]

private theorem evenAgreementPow_eq_prod (c : ℝ) (σ : Vertex L → Bool) :
    c ^ (spinEvenAgreements σ).card = ∏ x : Vertex L, evenAgreementFactor c
      (σ (vertexMod L (evenDiagonal (vertexRep L x)).1))
      (σ (vertexMod L (evenDiagonal (vertexRep L x)).2)) := by
  classical
  simp only [evenAgreementFactor, Finset.prod_ite, Finset.prod_const, one_pow, mul_one, spinEvenAgreements]

theorem evenAgreementPow_lattice (c : ℝ) (hc : 1 ≤ c) (σ τ : Vertex L → Bool) :
    c ^ (spinEvenAgreements σ).card * c ^ (spinEvenAgreements τ).card ≤
    c ^ (spinEvenAgreements (σ ⊓ τ)).card * c ^ (spinEvenAgreements (σ ⊔ τ)).card := by
  classical
  simp only [evenAgreementPow_eq_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro x _
    apply mul_nonneg <;> unfold evenAgreementFactor <;> split <;> first
    | exact zero_le_one.trans hc
    | exact zero_le_one
  · intro x _
    exact evenAgreementFactor_lattice c hc _ _ _ _

/-- The factorized weight on even spins in (269), including fixed spins
on `R` with prescribed values `ξ`. -/
noncomputable def torusFactorizedEvenSpinWeight (hL : Even L) (c : ℝ)
    (R Q Qplus Qminus : Finset (Vertex L)) (ξ σ : Vertex L → Bool) : ℝ := by
  classical
  exact if ∀ x ∈ R, σ x = ξ x then
    c ^ (spinEvenAgreements σ).card * torusSignedIsingPartition hL true Q Qplus c⁻¹ σ *
      torusSignedIsingPartition hL false Q Qminus c⁻¹ σ else 0

theorem torusFactorizedEvenSpinWeight_lattice (hL : Even L) (c : ℝ) (hc : 1 ≤ c)
    (R Q Qplus Qminus : Finset (Vertex L)) (ξ σ τ : Vertex L → Bool) :
    let w := torusFactorizedEvenSpinWeight hL c R Q Qplus Qminus ξ
    w σ * w τ ≤ w (σ ⊓ τ) * w (σ ⊔ τ) := by
  classical
  have h₀ : 0 ≤ c := zero_le_one.trans hc
  have hr : c⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr h₀, inv_le_one_of_one_le₀ hc⟩
  have hnonneg (s : Bool) (Qs : Finset (Vertex L)) (a : Vertex L → Bool) :
      0 ≤ torusSignedIsingPartition hL s Q Qs c⁻¹ a :=
    (isingPartition_pos _ _ (torusSignedCoupling_mem_Icc s Q Qs c⁻¹ hr a).1).le
  let w := torusFactorizedEvenSpinWeight hL c R Q Qplus Qminus ξ
  change w σ * w τ ≤ w (σ ⊓ τ) * w (σ ⊔ τ)
  have hw (a : Vertex L → Bool) : 0 ≤ w a := by
    unfold w torusFactorizedEvenSpinWeight
    split
    · exact mul_nonneg (mul_nonneg (pow_nonneg h₀ _) (hnonneg _ _ _)) (hnonneg _ _ _)
    · exact le_rfl
  by_cases h : (∀ x ∈ R, σ x = ξ x) ∧ (∀ x ∈ R, τ x = ξ x)
  · obtain ⟨hσ, hτ⟩ := h
    have hinf : ∀ x ∈ R, (σ ⊓ τ) x = ξ x := fun x hx => by simp [Pi.inf_apply, hσ x hx, hτ x hx]
    have hsup : ∀ x ∈ R, (σ ⊔ τ) x = ξ x := fun x hx => by simp [Pi.sup_apply, hσ x hx, hτ x hx]
    simp only [w, torusFactorizedEvenSpinWeight, if_pos hσ, if_pos hτ, if_pos hinf, if_pos hsup]
    have hbase := evenAgreementPow_lattice c hc σ τ
    have hplus := torusSignedIsingPartition_lattice hL true Q Qplus c⁻¹ hr σ τ
    have hminus := torusSignedIsingPartition_lattice hL false Q Qminus c⁻¹ hr σ τ
    dsimp only at hplus hminus
    have h := mul_le_mul (mul_le_mul hbase hplus (mul_nonneg (hnonneg _ _ _) (hnonneg _ _ _))
        (mul_nonneg (pow_nonneg h₀ _) (pow_nonneg h₀ _))) hminus
      (mul_nonneg (hnonneg _ _ _) (hnonneg _ _ _))
      (mul_nonneg (mul_nonneg (pow_nonneg h₀ _) (pow_nonneg h₀ _))
        (mul_nonneg (hnonneg _ _ _) (hnonneg _ _ _)))
    convert h using 1 <;> ac_rfl
  · rw [not_and_or] at h
    have hzero : w σ * w τ = 0 := by
      rcases h with hσ | hτ
      · simp only [w, torusFactorizedEvenSpinWeight, if_neg hσ, zero_mul]
      · simp only [w, torusFactorizedEvenSpinWeight, if_neg hτ, mul_zero]
    rw [hzero]
    exact mul_nonneg (hw _) (hw _)

end SquareIce.TorusLimit.DKKLMAuxiliary
