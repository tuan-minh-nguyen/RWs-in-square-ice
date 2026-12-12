import SquareIce.RaySpinka.Exploration.ActualOrderedInitialState

set_option warningAsError true

/-! We restrict the padded height of the ordered search to its original
domain. Each height on the smaller domain has the same number of extensions,
one for each choice of the exterior signs. -/

open scoped ENNReal
open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.UnpadMarginal
open FiniteHeight EvenDomainPadding ExactAbsoluteObservation

noncomputable section

private theorem uniform_fst (X Y : Type) [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    (PMF.uniformOfFintype (X × Y)).map Prod.fst = PMF.uniformOfFintype X := by
  classical
  apply PMF.ext
  intro x
  let e : {z : X × Y // z.1 = x} ≃ Y :=
    ⟨fun z => z.1.2, fun y => ⟨(x, y), rfl⟩, fun z => Subtype.ext (Prod.ext z.2.symm rfl),
      fun _ => rfl⟩
  rw [uniformObservation_mass, Fintype.card_congr e, Fintype.card_prod,
    PMF.uniformOfFintype_apply, Nat.cast_mul, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), mul_comm _ (Fintype.card Y : ℝ≥0∞)⁻¹,
    ENNReal.mul_inv_cancel_left (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card Y ≠ 0))
      (ENNReal.natCast_ne_top _)]

variable {D E : Finset Lattice} [Nonempty (Height01 E)]

/-- We extend restriction arbitrarily off the padded fibre. -/
def project (hED : E ⊆ D) (hE : EvenBoundary E) : Height01 D → Height01 E :=
  Function.extend Subtype.val (restrict hED hE) (fun _ => Classical.arbitrary _)

variable [Fintype (PaddedHeight D E)] [Nonempty (PaddedHeight D E)]

theorem project_apply (hED : E ⊆ D) (hE : EvenBoundary E) {h : Height01 D}
    (hh : h ∈ ((PMF.uniformOfFintype (PaddedHeight D E)).map Subtype.val).support)
    (v : E) : (project hED hE h).1 v = h.1 ⟨v.1,hED v.2⟩ := by
  obtain ⟨g, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
  erw [project, Subtype.val_injective.extend_apply]
  rfl

theorem project_uniform [Fintype (Height01 E)] (hED : E ⊆ D)
    (hD : EvenBoundary D) (hE : EvenBoundary E) :
    ((PMF.uniformOfFintype (PaddedHeight D E)).map Subtype.val).map (project hED hE) =
      PMF.uniformOfFintype (Height01 E) := by
  erw [← uniform_padding_map hED hD hE, PMF.map_comp, PMF.map_comp]
  have h : project hED hE ∘ (Subtype.val ∘ paddingEquiv hED hD hE) = Prod.fst := by
    funext z
    erw [Function.comp_apply, Function.comp_apply, project, Subtype.val_injective.extend_apply]
    exact congrArg Prod.fst ((paddingEquiv hED hD hE).symm_apply_apply z)
  erw [h, uniform_fst]

end
end SquareIce.RaySpinka.UnpadMarginal
