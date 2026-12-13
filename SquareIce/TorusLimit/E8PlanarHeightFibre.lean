import SquareIce.TorusLimit.E8WindowWeight
import SquareIce.DKKLM.Circuit.PolarMarkov

set_option warningAsError true

/-!
# Planar height extensions on the both-zero exterior fibre

A height with the given exterior can be periodized using its values at the
interior representatives. Restricting to those representatives and extending
with the given exterior is the inverse operation.
-/

open scoped ENNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

variable {L : ℕ} [NeZero L]

/-- The interior faces represented in the fundamental square. -/
def planarInterior (D : PolarDomain L) : Set Lattice :=
  {x | D.Inside x ∧ vertexRep L (vertexMod L x) = x}

private theorem rep_mem_planarInterior {D : PolarDomain L} (x : Lattice) :
    vertexRep L (vertexMod L x) ∈ planarInterior D ↔ D.Inside x := by
  simp [planarInterior, PolarDomain.Inside, vertexMod_vertexRep]

private theorem same_rep_twoGaugeHeight (a : ZeroWindingEnvironment L × Bool) {x y : Lattice}
    (h : vertexMod L x = vertexMod L y) : twoGaugeHeight a x = twoGaugeHeight a y :=
  congrArg (· + twoGaugeOffset a.2) (torusHeight_apply_of_vertexMod_eq L (h := zeroWindingHeight a.1) h)

private theorem outside_of_adjacent_planarInterior {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    {x y : Lattice} (hxy : Adjacent x y) (hx : x ∈ planarInterior D) (hy : y ∉ planarInterior D) :
    ¬ D.Inside y := by
  have h := (representatives_of_adjacent_inside hD hxy hx.1).1
  have hyr : vertexRep L (vertexMod L y) = y := by
    rw [hx.2, sub_self] at h
    exact (sub_eq_zero.mp h.symm).symm
  exact fun hi => hy ⟨hi, hyr⟩

/-- Planar heights obtained by modifying the chosen exterior height on
the interior representatives. -/
abbrev PlanarHeightFibre (D : PolarDomain L) (a : ZeroWindingEnvironment L × Bool) :=
  {f : Lattice → ℤ // OneLipschitz f ∧ ∀ x ∉ planarInterior D, f x = twoGaugeHeight a x}

/-- Gauged both-zero heights with the given exterior. -/
abbrev ZeroWindingHeightFibre (D : PolarDomain L) (a : ZeroWindingEnvironment L × Bool) :=
  {b : ZeroWindingEnvironment L × Bool // ∀ x, ¬ D.Inside x → twoGaugeHeight b x = twoGaugeHeight a x}

private noncomputable def extendFibreHeight {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (b : ZeroWindingHeightFibre D a) : PlanarHeightFibre D a := by
  classical
  let f : Lattice → ℤ := fun x => if x ∈ planarInterior D then twoGaugeHeight b.1 x else twoGaugeHeight a x
  have hagree (x : Lattice) (hx : ¬ D.Inside x) : f x = twoGaugeHeight b.1 x := by
    rw [show f x = twoGaugeHeight a x from if_neg (fun h => hx h.1), b.2 x hx]
  refine ⟨f, ?_, fun _ hx => if_neg hx⟩
  intro x y hxy
  by_cases hx : x ∈ planarInterior D <;> by_cases hy : y ∈ planarInterior D
  · simpa only [f, if_pos hx, if_pos hy] using oneLipschitz_twoGaugeHeight b.1 x y hxy
  · rw [show f x = twoGaugeHeight b.1 x from if_pos hx,
      hagree y (outside_of_adjacent_planarInterior hD hxy hx hy)]
    exact oneLipschitz_twoGaugeHeight b.1 x y hxy
  · rw [hagree x (outside_of_adjacent_planarInterior hD (adjacent_symm hxy) hy hx),
      show f y = twoGaugeHeight b.1 y from if_pos hy]
    exact oneLipschitz_twoGaugeHeight b.1 x y hxy
  · simpa only [f, if_neg hx, if_neg hy] using oneLipschitz_twoGaugeHeight a x y hxy

private theorem extendFibreHeight_on_representative {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (b : ZeroWindingHeightFibre D a) (v : Vertex L) :
    (extendFibreHeight hD a b).1 (vertexRep L v) = twoGaugeHeight b.1 (vertexRep L v) := by
  classical
  by_cases h : vertexRep L v ∈ planarInterior D
  · exact if_pos h
  · change (if vertexRep L v ∈ planarInterior D then _ else _) = _
    rw [if_neg h, b.2]
    simpa [planarInterior, PolarDomain.Inside, vertexMod_vertexRep] using h

private noncomputable def periodizePlanarHeight {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (f : PlanarHeightFibre D a) : TorusHeight L := by
  let p : Lattice → ℤ := fun x => f.1 (vertexRep L (vertexMod L x))
  have hp (x : Lattice) (hx : ¬ D.Inside x) : p x = twoGaugeHeight a x :=
    (f.2.2 _ (fun h => hx ((rep_mem_planarInterior x).mp h))).trans
      (same_rep_twoGaugeHeight a (vertexMod_vertexRep _ _))
  have hl : OneLipschitz p := by
    intro x y hxy
    by_cases hx : D.Inside x
    · exact f.2.1 _ _ (representatives_of_adjacent_inside hD hxy hx).2
    by_cases hy : D.Inside y
    · exact f.2.1 _ _ (adjacent_symm (representatives_of_adjacent_inside hD (adjacent_symm hxy) hy).2)
    rw [hp x hx, hp y hy]
    exact oneLipschitz_twoGaugeHeight a x y hxy
  exact ⟨⟨fun x => p x - twoGaugeOffset a.2,
    by
      change p 0 - twoGaugeOffset a.2 = 0
      rw [hp 0 D.origin_outside, twoGaugeHeight_zero, sub_self],
    fun x y hxy => by simpa only [sub_sub_sub_cancel_right] using hl x y hxy⟩,
    fun x => by
      change p (x + ((L : ℤ), 0)) - _ = p x - _ ∧ p (x + (0, (L : ℤ))) - _ = p x - _
      simp [p, vertexMod]⟩

private noncomputable def periodizeFibreHeight {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (f : PlanarHeightFibre D a) : ZeroWindingHeightFibre D a :=
  ⟨(zeroWindingEnvironmentOfHeight L (periodizePlanarHeight hD a f), a.2), fun x hx => by
    change (zeroWindingHeight (zeroWindingEnvironmentOfHeight L (periodizePlanarHeight hD a f))).1.1 x +
      twoGaugeOffset a.2 = twoGaugeHeight a x
    rw [zeroWindingHeight_environmentOfHeight]
    change f.1 (vertexRep L (vertexMod L x)) - twoGaugeOffset a.2 + twoGaugeOffset a.2 = twoGaugeHeight a x
    rw [sub_add_cancel, f.2.2 _ (fun h => hx ((rep_mem_planarInterior x).mp h))]
    exact same_rep_twoGaugeHeight a (vertexMod_vertexRep _ _)⟩

private theorem periodizeFibreHeight_apply {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (f : PlanarHeightFibre D a) (x : Lattice) :
    twoGaugeHeight (periodizeFibreHeight hD a f).1 x = f.1 (vertexRep L (vertexMod L x)) := by
  change (zeroWindingHeight (zeroWindingEnvironmentOfHeight L (periodizePlanarHeight hD a f))).1.1 x +
    twoGaugeOffset a.2 = _
  rw [zeroWindingHeight_environmentOfHeight]
  change f.1 (vertexRep L (vertexMod L x)) - twoGaugeOffset a.2 + twoGaugeOffset a.2 = _
  exact sub_add_cancel _ _

/-- The planar completion and the actual both-zero exterior fibre have
exactly the same height extensions. -/
noncomputable def planarHeightFibreEquiv {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) : PlanarHeightFibre D a ≃ ZeroWindingHeightFibre D a where
  toFun := periodizeFibreHeight hD a
  invFun := extendFibreHeight hD a
  left_inv f := by
    classical
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ planarInterior D
    · change (if x ∈ planarInterior D then _ else _) = _
      rw [if_pos hx, periodizeFibreHeight_apply, hx.2]
    · change (if x ∈ planarInterior D then _ else _) = _
      rw [if_neg hx, f.2.2 x hx]
  right_inv b := by
    apply Subtype.ext
    apply twoGaugeHeight_injective
    funext x
    rw [periodizeFibreHeight_apply, extendFibreHeight_on_representative]
    exact same_rep_twoGaugeHeight b.1 (vertexMod_vertexRep _ _)

/-- The auxiliary state with all even agreements open. -/
noncomputable def squareIceAuxiliaryState (a : ZeroWindingEnvironment L × Bool) : ZeroWindingState L :=
  (a, evenAgreements a.1.1)

private theorem mem_support_zeroWindingPMF_one_iff [Nonempty (ZeroWindingEnvironment L)]
    (b : ZeroWindingState L) : b ∈ (zeroWindingPMF L 1 le_rfl).support ↔ b = squareIceAuxiliaryState b.1 := by
  classical
  rw [PMF.mem_support_iff, zeroWindingPMF_one_apply]
  by_cases h : b.2 = evenAgreements b.1.1.1
  · exact iff_of_true (by
      rw [if_pos h]
      exact ENNReal.inv_ne_zero.mpr
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))) (Prod.ext rfl h)
  · rw [if_neg h]
    exact iff_of_false (not_not_intro rfl) (fun hb => h (congrArg Prod.snd hb))

private theorem squareIceAuxiliaryState_mem_exteriorFibre {D : PolarDomain L}
    (a : ZeroWindingEnvironment L × Bool) (b : ZeroWindingHeightFibre D a) :
    squareIceAuxiliaryState b.1 ∈ polarExteriorFibre D (squareIceAuxiliaryState a) := by
  refine ⟨b.2, ?_⟩
  intro q hq
  classical
  have hodd := oddFace_oddDiagonal (vertexRep L q)
  have hadj := oddDiagonal_adjacent_evenDiagonal (vertexRep L q)
  obtain ⟨h₁, h₂⟩ : ¬ D.Inside (evenDiagonal (vertexRep L q)).1 ∧
      ¬ D.Inside (evenDiagonal (vertexRep L q)).2 := by
    rcases not_and_or.mp hq with h | h
    · exact ⟨outside_of_adjacent_odd hadj.1.1 hodd.1 h, outside_of_adjacent_odd hadj.1.2 hodd.1 h⟩
    · exact ⟨outside_of_adjacent_odd hadj.2.1 hodd.2 h, outside_of_adjacent_odd hadj.2.2 hodd.2 h⟩
  have he (x : ZeroWindingEnvironment L × Bool) : q ∈ evenAgreements x.1.1 ↔
      twoGaugeHeight x (evenDiagonal (vertexRep L q)).1 =
        twoGaugeHeight x (evenDiagonal (vertexRep L q)).2 :=
    evenAgreements_iff_gaugeHeight (includeZeroWinding (squareIceAuxiliaryState x)) q
  change q ∈ evenAgreements b.1.1.1 ↔ q ∈ evenAgreements a.1.1
  rw [he b.1, he a, b.2 _ h₁, b.2 _ h₂]

/-- The actual exterior fibre of a square-ice height has positive mass. -/
theorem zeroWindingPMF_one_exteriorFibre_pos [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (a : ZeroWindingEnvironment L × Bool) :
    0 < (zeroWindingPMF L 1 le_rfl).toOuterMeasure (polarExteriorFibre D (squareIceAuxiliaryState a)) := by
  have hmem := squareIceAuxiliaryState_mem_exteriorFibre a (⟨a, fun _ _ => rfl⟩ : ZeroWindingHeightFibre D a)
  have hs := (mem_support_zeroWindingPMF_one_iff (squareIceAuxiliaryState a)).mpr rfl
  refine pos_iff_ne_zero.mpr fun h => ?_
  exact Set.disjoint_left.mp ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mp h) hs hmem

/-- At square ice the support of the actual auxiliary law on the exterior
fibre is precisely the planar height carrier. -/
noncomputable def planarHeightFibreEquiv_squareIceAuxiliaryFibre [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D) (a : ZeroWindingEnvironment L × Bool) :
    PlanarHeightFibre D a ≃ ↥(polarExteriorFibre D (squareIceAuxiliaryState a) ∩
      (zeroWindingPMF L 1 le_rfl).support) :=
  (planarHeightFibreEquiv hD a).trans {
    toFun := fun b => ⟨squareIceAuxiliaryState b.1, squareIceAuxiliaryState_mem_exteriorFibre a b,
      (mem_support_zeroWindingPMF_one_iff _).mpr rfl⟩
    invFun := fun b => ⟨b.1.1, b.2.1.1⟩
    left_inv := fun _ => rfl
    right_inv := fun b => Subtype.ext ((mem_support_zeroWindingPMF_one_iff b.1).mp b.2.2).symm }

private theorem squareIce_mass_of_subset_support [Nonempty (ZeroWindingEnvironment L)]
    (A : Set (ZeroWindingState L)) (hA : A ⊆ (zeroWindingPMF L 1 le_rfl).support) :
    (zeroWindingPMF L 1 le_rfl).toOuterMeasure A =
      (Nat.card A : ℝ≥0∞) * (2 * (Fintype.card (ZeroWindingEnvironment L) : ℝ≥0∞))⁻¹ := by
  classical
  let inst : Fintype A := Fintype.ofFinite _
  have h (b : A) : zeroWindingPMF L 1 le_rfl b.1 =
      (2 * (Fintype.card (ZeroWindingEnvironment L) : ℝ≥0∞))⁻¹ := by
    rw [zeroWindingPMF_one_apply, if_pos]
    exact congrArg Prod.snd ((mem_support_zeroWindingPMF_one_iff _).mp (hA b.2))
  rw [PMF.toOuterMeasure_apply, ← tsum_subtype, tsum_fintype, Nat.card_eq_fintype_card]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The conditional probability of a planar event is its uniform counting
probability on the finite planar height fibre. -/
theorem zeroWindingPMF_one_exteriorFibre_planar_probability [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D) (a : ZeroWindingEnvironment L × Bool)
    (A : Set (PlanarHeightFibre D a)) :
    let e := planarHeightFibreEquiv_squareIceAuxiliaryFibre hD a
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    p ((fun x => (e x).1) '' A) / p (polarExteriorFibre D (squareIceAuxiliaryState a)) =
      (Nat.card A : ℝ≥0∞) / (Nat.card (PlanarHeightFibre D a) : ℝ≥0∞) := by
  let μ := zeroWindingPMF L 1 le_rfl
  let F := polarExteriorFibre D (squareIceAuxiliaryState a)
  let e := planarHeightFibreEquiv_squareIceAuxiliaryFibre hD a
  let ψ : PlanarHeightFibre D a → ZeroWindingState L := fun x => (e x).1
  have hψ : Function.Injective ψ := fun _ _ h => e.injective (Subtype.ext h)
  have hsub : ψ '' A ⊆ μ.support := by
    rintro y ⟨x, _, hx⟩
    exact hx ▸ (e x).2.2
  have hF : μ.toOuterMeasure F = μ.toOuterMeasure (F ∩ μ.support) := by
    apply μ.toOuterMeasure_apply_eq_of_inter_support_eq
    rw [Set.inter_assoc, Set.inter_self]
  change μ.toOuterMeasure (ψ '' A) / μ.toOuterMeasure F = _
  rw [hF, squareIce_mass_of_subset_support (ψ '' A) hsub,
    squareIce_mass_of_subset_support (F ∩ μ.support) Set.inter_subset_right,
    ← Nat.card_congr (Equiv.Set.image ψ A hψ), ← Nat.card_congr e]
  exact ENNReal.mul_div_mul_right _ _
    (ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)))
    (ENNReal.inv_ne_top.mpr (mul_ne_zero (by norm_num) (by
      have h := Fintype.card_pos_iff.mpr (show Nonempty (ZeroWindingEnvironment L) from inferInstance)
      exact_mod_cast h.ne')))

end SquareIce.TorusLimit.DKKLMAuxiliary
