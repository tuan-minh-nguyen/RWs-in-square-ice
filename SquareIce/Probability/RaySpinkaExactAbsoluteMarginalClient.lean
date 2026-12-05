import SquareIce.Probability.RaySpinkaExactOrderedObservation

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! The exact absolute-observation marginal, retaining all signed lifts.

The law below is the pushforward of the uniform law on the genuine exact
signed observation fibre.  Its real expectations are therefore normalized by
`exactWeight`, not by a fresh independent-sign model.  The final client
identifies both marginals of the ordered next-value coupling with this law. -/

open scoped BigOperators ENNReal
open SquareIce InfiniteVolume ProbabilityTheory MeasureTheory
namespace SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinkaPlanarFKG
noncomputable section
private local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {D : Set Lattice} [Fintype D]
variable (C : PlanarBoundaryData D) [Admissible C]

/-- The exact absolute-profile posterior induced by all signed heights in the
charged observation fibre.  Observations on the retained exterior enter
through both the fibre condition and the positive-component sign count. -/
def exactAbsoluteLaw (S : Set D) (a : D → ℤ)
    [Nonempty (ExactSignedFibre C S a)] : PMF (AbsoluteHom C) :=
  (PMF.uniformOfFintype (ExactSignedFibre C S a)).map
    (fun h => absoluteOfSignedHom C h.1)

/-- Real expectations under the exact absolute posterior have the literal
signed-component weights.  In particular, changing exterior observations can
change these weights by joining positive components. -/
theorem exactAbsoluteLaw_expect (S : Set D) (a : D → ℤ)
    [Nonempty (ExactSignedFibre C S a)] (F : PlanarProfile D → ℝ) :
    Coupling.expect (exactAbsoluteLaw C S a) (fun x => F x.1) =
      (∑ x : AbsoluteHom C, exactWeight C S a x * F x.1) /
        (Fintype.card (ExactSignedFibre C S a) : ℝ) := by
  unfold exactAbsoluteLaw
  rw [← Coupling.expect_comp_of_map _ _ _ rfl, uniform_expect]
  rw [sum_exactSignedFibre]

/-- Pointwise form of the exact posterior: its mass is the complete signed
weight of the absolute profile divided by the cardinality of the charged
signed observation fibre. -/
theorem exactAbsoluteLaw_apply_toReal (S : Set D) (a : D → ℤ)
    [Nonempty (ExactSignedFibre C S a)] (x : AbsoluteHom C) :
    (exactAbsoluteLaw C S a x).toReal = exactWeight C S a x /
      (Fintype.card (ExactSignedFibre C S a) : ℝ) := by
  classical
  have h := exactAbsoluteLaw_expect C S a
    (fun y : PlanarProfile D => if y = x.1 then (1 : ℝ) else 0)
  simpa [Coupling.expect, ← Subtype.ext_iff] using h

/-- A value in the common bounded carrier read directly from an absolute
profile.  No signed representative is chosen. -/
def boundedProfileAt {M : ℕ}
    (x : AbsoluteHom (boundedSignedData (D := D) M)) (v : D) : BoundedValue M :=
  ⟨x.1.1 v, Finset.mem_Icc.mpr ⟨x.1.2.2 v, by
    have hx := x.2 v (Or.inr (Set.mem_univ v))
    change ((-(M : ℤ) : ℤ) : EInt) ≤ (x.1.1 v : EInt) ∧
      (x.1.1 v : EInt) ≤ ((M : ℤ) : EInt) at hx
    exact WithBotTop.coe_le_coe.mp hx.2⟩⟩

omit [Fintype D] in
@[simp] lemma boundedProfileAt_absoluteOfSignedHom {M : ℕ}
    (h : SignedHom (boundedSignedData (D := D) M)) (v : D) :
    boundedProfileAt (absoluteOfSignedHom (boundedSignedData M) h) v =
      boundedAbsAt h v := rfl

variable (M : ℕ) [Admissible (boundedSignedData (D := D) M)]

omit [Fintype D] in
/-- The next-value law is precisely the one-site marginal of the exact
absolute-profile posterior on the common bounded carrier. -/
theorem nextValueLaw_eq_map_exactAbsoluteLaw (S : Set D) (a : D → ℤ)
    [Nonempty (ExactSignedFibre (boundedSignedData M) S a)] (v : D) :
    nextValueLaw M S a v =
      (exactAbsoluteLaw (boundedSignedData M) S a).map
        (fun x => boundedProfileAt x v) := by
  unfold nextValueLaw exactAbsoluteLaw
  rw [PMF.map_comp]
  rfl

/-- The quantile coupling has the two exact absolute-observation posteriors as
its one-site marginals, with ordered values throughout its support. -/
theorem exists_nextValue_orderedPMF_exactAbsoluteLaw (S : Set D) (a b : D → ℤ)
    [Nonempty (ExactSignedFibre (boundedSignedData M) S a)]
    [Nonempty (ExactSignedFibre (boundedSignedData M) S b)]
    (hab : ∀ v ∈ S, a v ≤ b v) (v : D) :
    ∃ p : PMF (BoundedValue M × BoundedValue M),
      p.map Prod.fst =
          (exactAbsoluteLaw (boundedSignedData M) S a).map
            (fun x => boundedProfileAt x v) ∧
      p.map Prod.snd =
          (exactAbsoluteLaw (boundedSignedData M) S b).map
            (fun x => boundedProfileAt x v) ∧
      ∀ z ∈ p.support, z.1.1 ≤ z.2.1 := by
  rw [← nextValueLaw_eq_map_exactAbsoluteLaw M S a v,
    ← nextValueLaw_eq_map_exactAbsoluteLaw M S b v]
  exact exists_nextValue_orderedPMF M S a b hab v

end
end SquareIce.RaySpinka.ExactAbsoluteObservation
