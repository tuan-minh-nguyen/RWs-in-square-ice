import SquareIce.TorusLimit.Entropy.FiniteBox

/-!
# Finite-box counts for colourings with a prescribed period

We follow the steps `v, v - z, v - 2 • z, …` in the box. Their last
site in the box belongs to one of four boundary strips. Thus we can
recover every colour from the values on these strips.
-/

open SquareIce Environment RaySpinkaFiniteRectangles

namespace SquareIce.TorusLimit.Entropy

noncomputable section

/-- The translation by `z` preserves the colours whenever both sites are in
the box. -/
def HasBoxPeriod (n : ℕ) (z : ℤ × ℤ) (c : BoxColoring n) : Prop :=
  ∀ v w : Rectangle (n : ℤ) (n : ℤ), w.1 = v.1 - z → c.1 w = c.1 v

/-- The finite set of box colourings with the prescribed local period. -/
def periodicBoxColorings (n : ℕ) (z : ℤ × ℤ) :
    Finset (BoxColoring n) := by
  classical
  exact Finset.univ.filter (HasBoxPeriod n z)

@[simp] lemma mem_periodicBoxColorings {n : ℕ} {z : ℤ × ℤ} {c : BoxColoring n} :
    c ∈ periodicBoxColorings n z ↔ HasBoxPeriod n z c := by
  classical
  simp [periodicBoxColorings]

private def boundaryStrips (n w : ℕ) : Finset (ℤ × ℤ) :=
  let I := Finset.Icc (0 : ℤ) (n : ℤ)
  let J := Finset.Ico (0 : ℤ) (w : ℤ)
  let K := Finset.Ioc ((n : ℤ) - w) (n : ℤ)
  ((J.product I ∪ K.product I) ∪ I.product J) ∪ I.product K

private lemma card_boundaryStrips_le (n w : ℕ) :
    (boundaryStrips n w).card ≤ 4 * w * (n + 1) := by
  have hI : (Finset.Icc (0 : ℤ) (n : ℤ)).card = n + 1 := by
    rw [Int.card_Icc]
    omega
  have hJ : (Finset.Ico (0 : ℤ) (w : ℤ)).card = w := by
    rw [Int.card_Ico]
    omega
  have hK : (Finset.Ioc ((n : ℤ) - w) (n : ℤ)).card = w := by
    rw [Int.card_Ioc]
    omega
  unfold boundaryStrips
  dsimp only
  refine (Finset.card_union_le _ _).trans ?_
  refine (add_le_add_left (Finset.card_union_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (Finset.card_union_le _ _) _) _).trans ?_
  simp only [Finset.product_eq_sprod, Finset.card_product, hI, hJ, hK]
  ring_nf
  exact le_rfl

private lemma mem_boundaryStrips_of_sub_notMem (n : ℕ) (z : ℤ × ℤ)
    (v : Rectangle (n : ℤ) (n : ℤ)) (hvz : v.1 - z ∉ Rectangle (n : ℤ) (n : ℤ)) :
    v.1 ∈ boundaryStrips n (z.1.natAbs + z.2.natAbs) := by
  have hv := v.property
  simp only [Rectangle, Set.mem_Icc, Prod.le_def, Prod.fst_sub, Prod.snd_sub] at hv hvz
  simp only [boundaryStrips, Finset.mem_union, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioc]
  omega

private def periodRank (n : ℕ) (z v : ℤ × ℤ) : ℕ :=
  ((if 0 ≤ z.1 then v.1 else (n : ℤ) - v.1) +
    (if 0 ≤ z.2 then v.2 else (n : ℤ) - v.2)).toNat

private lemma periodRank_sub_lt (n : ℕ) (z : ℤ × ℤ) (hz : z ≠ 0)
    (v : Rectangle (n : ℤ) (n : ℤ)) (hvz : v.1 - z ∈ Rectangle (n : ℤ) (n : ℤ)) :
    periodRank n z (v.1 - z) < periodRank n z v.1 := by
  have hv := v.property
  have hz' : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    contrapose! hz
    exact Prod.ext hz.1 hz.2
  simp only [Rectangle, Set.mem_Icc, Prod.le_def, Prod.fst_sub, Prod.snd_sub] at hv hvz
  by_cases h₁ : 0 ≤ z.1 <;> by_cases h₂ : 0 ≤ z.2 <;>
    simp only [periodRank, h₁, h₂, Prod.fst_sub, Prod.snd_sub, if_true, if_false] <;>
    omega

private def restrictToBoundaryStrips (n w : ℕ) (c : BoxColoring n)
    (v : boundaryStrips n w) : ZMod 3 := by
  classical
  exact if hv : v.1 ∈ Rectangle (n : ℤ) (n : ℤ) then c.1 ⟨v.1, hv⟩ else 0

private lemma eq_of_restrictToBoundaryStrips_eq (n : ℕ) {z : ℤ × ℤ} (hz : z ≠ 0)
    {c d : BoxColoring n} (hc : HasBoxPeriod n z c) (hd : HasBoxPeriod n z d)
    (h : restrictToBoundaryStrips n (z.1.natAbs + z.2.natAbs) c =
      restrictToBoundaryStrips n (z.1.natAbs + z.2.natAbs) d) : c = d := by
  apply Subtype.ext
  funext v
  let rank (v : Rectangle (n : ℤ) (n : ℤ)) := periodRank n z v.1
  induction v using (measure rank).wf.induction with
  | h v ih =>
    by_cases hv : v.1 - z ∈ Rectangle (n : ℤ) (n : ℤ)
    · let w : Rectangle (n : ℤ) (n : ℤ) := ⟨v.1 - z, hv⟩
      have hlt : rank w < rank v := periodRank_sub_lt n z hz v hv
      rw [← hc v w rfl, ← hd v w rfl]
      exact ih w hlt
    · have he := congrFun h ⟨v.1, mem_boundaryStrips_of_sub_notMem n z v hv⟩
      simpa only [restrictToBoundaryStrips, dif_pos v.property] using he

/-- A fixed nonzero period leaves at most a number of free colours linear in
the side length of the box. -/
theorem card_periodicBoxColorings_le (n : ℕ) {z : ℤ × ℤ} (hz : z ≠ 0) :
    (periodicBoxColorings n z).card ≤
      3 ^ (4 * (z.1.natAbs + z.2.natAbs) * (n + 1)) := by
  let w := z.1.natAbs + z.2.natAbs
  let f (c : periodicBoxColorings n z) := restrictToBoundaryStrips n w c.1
  have hf : Function.Injective f := by
    intro c d heq
    exact Subtype.ext (eq_of_restrictToBoundaryStrips_eq n hz
      (mem_periodicBoxColorings.mp c.property) (mem_periodicBoxColorings.mp d.property) heq)
  calc
    (periodicBoxColorings n z).card = Fintype.card (periodicBoxColorings n z) :=
      (Fintype.card_coe _).symm
    _ ≤ Fintype.card (boundaryStrips n w → ZMod 3) := Fintype.card_le_of_injective f hf
    _ = 3 ^ (boundaryStrips n w).card := by simp
    _ ≤ 3 ^ (4 * w * (n + 1)) :=
      Nat.pow_le_pow_right (by decide) (card_boundaryStrips_le n w)

end
end SquareIce.TorusLimit.Entropy
