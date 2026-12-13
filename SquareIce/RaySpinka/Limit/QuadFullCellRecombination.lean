import SquareIce.RaySpinka.Coupling.FullCellResidualCombinatorics
import SquareIce.RaySpinka.Limit.StationaryRawCylinderExtension

set_option warningAsError true
set_option autoImplicit false

/-!
# Recombining the four cell marginals of the reflected law

The uniform torus phase is the uniform choice of a reflected cell and a
position in that cell. Reindexing each signed box gives the positive-square
marginal of the original four-source law.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.QuadFullCellRecombination

open InfiniteVolume FiniteHeight FiniteAlternating AlternatingBoundaryCount
open TorusLimit.M7 QuadReflectedAlternating QuadMaxEntropy
open TranslatedLocalMixing.DeepPhase
open TranslatedLocalMixing.DeepPhase.FullCell
open TranslatedLocalMixing.DeepPhase.FullCell.Combinatorics
open StationaryRawCylinderExtension

noncomputable section

local instance sourceMeasurableSpace (M : ℕ) : MeasurableSpace (AlternatingSource M) := ⊤

local instance sourceMeasurableSingletonClass (M : ℕ) :
    MeasurableSingletonClass (AlternatingSource M) := inferInstance

local instance sourceNonempty (M : ℕ) : Nonempty (AlternatingSource M) :=
  squareLatticeColoringNonempty (positiveSquare M) (by decide : (0 : ZMod 3) ≠ 1)

private def phaseAxisEquiv (M : ℕ) [NeZero (2 * M)] :
    Fin 2 × Fin M ≃ ZMod (2 * M) :=
  finProdFinEquiv.trans (ZMod.finEquiv (2 * M)).toEquiv

private lemma finEquiv_val {m : ℕ} [NeZero m] (a : Fin m) :
    (ZMod.finEquiv m a).val = a.val := by
  cases m with
  | zero => exact Fin.elim0 a
  | succ _ => rfl

private lemma phaseAxisEquiv_apply (M : ℕ) [NeZero (2 * M)] (i : Fin 2) (a : Fin M) :
    phaseAxisEquiv M (i, a) = fullCellAxisPhase M i a := by
  apply ZMod.val_injective (2 * M)
  rw [fullCellAxisPhase_val]
  change (ZMod.finEquiv (2 * M) (finProdFinEquiv (i, a))).val = i.val * M + a.val
  rw [finEquiv_val]
  change a.val + M * i.val = i.val * M + a.val
  ac_rfl

private def fullCellPhaseEquiv (M : ℕ) [NeZero (2 * M)] :
    (Fin 2 × Fin 2) × FullCellResidual M ≃ Vertex (2 * M) :=
  (Equiv.prodProdProdComm (Fin 2) (Fin 2) (Fin M) (Fin M)).trans
    (Equiv.prodCongr (phaseAxisEquiv M) (phaseAxisEquiv M))

private lemma fullCellPhaseEquiv_apply (M : ℕ) [NeZero (2 * M)]
    (ij : Fin 2 × Fin 2) (a : FullCellResidual M) :
    fullCellPhaseEquiv M (ij, a) = fullCellPhaseCandidate M ij.1 ij.2 a := by
  exact Prod.ext (phaseAxisEquiv_apply M ij.1 a.1) (phaseAxisEquiv_apply M ij.2 a.2)

private lemma uniform_toMeasure_prod {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] :
    (PMF.uniformOfFintype (α × β)).toMeasure =
      (PMF.uniformOfFintype α).toMeasure.prod (PMF.uniformOfFintype β).toMeasure := by
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  rw [← singleton_prod_singleton, Measure.prod_prod, singleton_prod_singleton]
  simp only [PMF.toMeasure_apply_singleton, measurableSet_singleton, PMF.uniformOfFintype_apply,
    Fintype.card_prod, Nat.cast_mul]
  exact ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))

set_option maxHeartbeats 800000 in
/-- The positive-square event probability is the equally weighted average
of the four reindexed full-cell event probabilities. -/
theorem quadReflectedAlternatingLaw_positiveSquare_real_eq_fullCell_expect
    (M N n : ℕ) (hM : 2 * n + 2 ≤ M) (E : Set (positiveSquare N → ZMod 3))
    (hE : MeasurableSet E) :
    (quadReflectedAlternatingLaw M (by omega) : Measure ProperColoring).real
      (Subtype.val ⁻¹' cylinder (positiveSquare N) E) =
    𝔼 ij : Fin 2 × Fin 2,
      (fullCellPhaseMixture M N n hM ij.1 ij.2 : Measure
        (signedBox N (cellSign (ij.1.val : ℤ)) (cellSign (ij.2.val : ℤ)) → ZMod 3)).real
        (positiveSquareReindex N (cellSign (ij.1.val : ℤ)) (cellSign (ij.2.val : ℤ)) ⁻¹' E) := by
  have hMpos : 0 < M := by omega
  let _ : NeZero (2 * M) := ⟨by omega⟩
  let _ : Nonempty (FullCellResidual M) := ⟨⟨⟨0, hMpos⟩, ⟨0, hMpos⟩⟩⟩
  let A : Set ProperColoring := Subtype.val ⁻¹' cylinder (positiveSquare N) E
  have hA : MeasurableSet A :=
    (hE.preimage (Finset.measurable_restrict (positiveSquare N))).preimage measurable_subtype_coe
  let phaseMass (p : Vertex (2 * M)) : ℝ :=
    (((PMF.uniformOfFintype (QuadSources M)).map
      (fun f => quadPhaseMap M hMpos (f, p))).toMeasure).real A
  have hphase : (quadReflectedAlternatingLaw M hMpos : Measure ProperColoring).real A =
      𝔼 p, phaseMass p := by
    change (Measure.map (quadPhaseMap M hMpos)
      ((PMF.uniformOfFintype (QuadSources M)).toMeasure.prod
        (PMF.uniformOfFintype (Vertex (2 * M))).toMeasure)).real A = _
    rw [← uniform_toMeasure_prod, PMF.toMeasure_map _ _ (measurable_quadPhaseMap M hMpos),
      uniformOfFintype_prod_eq_bind, PMF.map_bind]
    simp_rw [PMF.map_comp]
    exact uniformOfFintype_bind_real _ A hA
  change (quadReflectedAlternatingLaw M hMpos : Measure ProperColoring).real A = _
  rw [hphase]
  have hequiv := Fintype.expect_equiv (fullCellPhaseEquiv M)
    (fun x => phaseMass (fullCellPhaseCandidate M x.1.1 x.1.2 x.2)) phaseMass
    (fun x => congrArg phaseMass (fullCellPhaseEquiv_apply M x.1 x.2).symm)
  rw [← hequiv, ← Finset.univ_product_univ, Finset.expect_product]
  apply Finset.expect_congr rfl
  intro ij _hij
  let Eij := positiveSquareReindex N
    (cellSign (ij.1.val : ℤ)) (cellSign (ij.2.val : ℤ)) ⁻¹' E
  have hEij : MeasurableSet Eij := hE.preimage (measurable_positiveSquareReindex _ _ _)
  rw [fullCellPhaseMixture_real M N n hM ij.1 ij.2 _ hEij]
  apply Finset.expect_congr rfl
  intro a _ha
  let p := fullCellPhaseCandidate M ij.1 ij.2 a
  let phaseColoring : QuadSources M → ProperColoring := fun f => quadPhaseMap M hMpos (f, p)
  let observe := quadSignedObservation M N hMpos (ij.1.val : ℤ) (ij.2.val : ℤ) p
  change (((PMF.uniformOfFintype (QuadSources M)).map phaseColoring).toMeasure).real A =
    (((PMF.uniformOfFintype (QuadSources M)).map observe).toMeasure).real Eij
  have hg : Measurable phaseColoring := measurable_of_finite _
  have ho : Measurable observe := measurable_of_finite _
  rw [← PMF.toMeasure_map _ _ hg, ← PMF.toMeasure_map _ _ ho,
    map_measureReal_apply hg hA, map_measureReal_apply ho hEij]
  congr 1
  ext f
  change (positiveSquare N).restrict (phaseColoring f).1 ∈ E ↔
    positiveSquareReindex N (cellSign (ij.1.val : ℤ)) (cellSign (ij.2.val : ℤ))
      (observe f) ∈ E
  have hf : (positiveSquare N).restrict (phaseColoring f).1 =
      positiveSquareReindex N (cellSign (ij.1.val : ℤ)) (cellSign (ij.2.val : ℤ))
        (observe f) := by
    funext v
    exact (positiveSquareReindex_quadSignedObservation M N hMpos
      (ij.1.val : ℤ) (ij.2.val : ℤ) p f v).symm
  rw [hf]

end

end SquareIce.RaySpinka.QuadFullCellRecombination
