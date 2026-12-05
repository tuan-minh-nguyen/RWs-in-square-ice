import SquareIce.Probability.RaySpinkaUnconditionedStoppedReturn
import SquareIce.Probability.RaySpinkaRepeatedOuterLoss
import SquareIce.Probability.RaySpinkaInitialLoopPosteriorClient

set_option warningAsError true

/-!
# Nonempty surviving fibres at the actual corrected return depths

The radius-ten Manhattan cone is a genuine zero-boundary interior extension.
The domain-complete outermost recursion on its zero-padded ambient height has
four actual transitions.  Restricting that surviving extension to a shorter
fuel bound proves nonemptiness of every fibre through depth four.  In
particular, the fibres at `2 * zeroHeightReturnIndex j` are nonempty for
`j ≤ 3`; these depths are respectively `2,2,4,4`.

Nothing here asserts the reflection geometry or the source loop-count
probability needed for the return estimate.  Those remain separate inputs.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.SurvivingReturnFibres

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.FiniteAlternating
open LoopGeometry

noncomputable section
local instance survivingReturnPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Connectivity in the finite-alternating source model is preconnectedness
of the induced height graph. -/
private theorem preconnected_of_sourceVertexConnected {D : Set (ℤ × ℤ)}
    (h : VertexConnected D) : (latticeGraph.induce D).Preconnected := by
  intro u v
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  rw [SimpleGraph.reachable_iff_reflTransGen]
  induction h.2 u hu v hv with
  | refl => exact .refl
  | tail hrel huv ih => exact (ih huv.2.1).tail huv.1

/-- The radius-ten parent has the finite connected carrier required by the
actual uniform interior law. -/
private theorem repeatedTen_preconnected :
    (latticeGraph.induce
      ((repeatedGeometry 10).enclosed : Set (ℤ × ℤ))).Preconnected := by
  exact preconnected_of_sourceVertexConnected
    (InitialLoopPosterior.Client.diamond_vertexConnected 10)

/-- A boundary anchor on the literal radius-ten Manhattan circuit. -/
def repeatedTenAnchor : ((repeatedGeometry 10).enclosed : Set (ℤ × ℤ)) :=
  ⟨(10, 0), by norm_num [repeatedGeometry, mem_diamond_iff_latticeRadius,
    latticeRadius]⟩

lemma repeatedTenAnchor_circuit :
    repeatedTenAnchor.1 ∈ (repeatedGeometry 10).circuit := by
  rw [show (repeatedGeometry 10).circuit = repeatedCircuit 10 from rfl,
    mem_repeatedCircuit_iff]
  norm_num [repeatedTenAnchor, latticeRadius]

lemma repeatedTenZeroEven : (0 : ℤ) % 2 = 0 := by decide

/-- Finite actual interior-extension carrier; this is not a bounded-range or
finite toy replacement for the height space. -/
@[instance_reducible] noncomputable def repeatedTenInteriorFintype :
    Fintype (InteriorExtension (repeatedGeometry 10) repeatedTenAnchor 0) :=
  interiorExtensionFintypeOfPreconnected (repeatedGeometry 10)
    (diamond 10).finite_toSet repeatedTen_preconnected repeatedTenAnchor 0

/-- The radius-ten cone with its actual zero boundary on the parent circuit. -/
noncomputable def repeatedTenConeInterior :
    InteriorExtension (repeatedGeometry 10) repeatedTenAnchor 0 := by
  refine ⟨⟨fun z => repeatedConeHeight 10 z.1, ?_, ?_⟩, ?_⟩
  · intro z w hzw
    exact (isHeight_iff_adjacent (repeatedConeHeight 10)).mp
      (repeatedConeHeight_isHeight 10) z.1 w.1 hzw
  · exact repeatedConeHeight_on_own_circuit repeatedTenAnchor_circuit
  · intro z hz
    exact repeatedConeHeight_on_own_circuit hz

/-- The zero-padded ambient extension agrees with the radius-ten cone on the
entire revealed diamond. -/
lemma repeatedTenConeInterior_agrees :
    RepeatedConeAgreement (extendedHeight (repeatedGeometry 10)
      repeatedTenConeInterior) := by
  intro z hz
  exact extendInterior_of_mem (repeatedGeometry 10) _ hz

/-- The interior root is literally the radius-ten parent used by the genuine
four-transition recursion. -/
lemma repeatedTenConeInterior_root :
    interiorRoot (repeatedGeometry 10) repeatedTenAnchor 0 repeatedTenZeroEven
        repeatedTenConeInterior =
      repeatedConeParentOf (extendedHeight (repeatedGeometry 10)
        repeatedTenConeInterior) repeatedTenConeInterior_agrees := by
  rfl

/-- A concrete surviving extension of depth four.  Every cons in its trace is
produced by the genuine outermost selector, not supplied as a manual chain. -/
noncomputable def repeatedTenConeSurviving :
    SurvivingExtension (repeatedGeometry 10) repeatedTenAnchor 0
      repeatedTenZeroEven 4 := by
  refine ⟨repeatedTenConeInterior, ?_⟩
  rw [repeatedTenConeInterior_root,
    repeated_genuineEssentialTrace]
  rfl

/-- Every shorter prefix of a surviving genuine trace survives. -/
def survivingExtensionPrefix {v : ℤ × ℤ} (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    {m n : ℕ} (hmn : m ≤ n) (h : SurvivingExtension γ a H hH n) :
    SurvivingExtension γ a H hH m := by
  refine ⟨h.1, ?_⟩
  let root := interiorRoot γ a H hH h.1
  have ht := genuineEssentialTrace_take_add m (n - m) root
  have hadd : m + (n - m) = n := Nat.add_sub_of_le hmn
  rw [hadd] at ht
  change (genuineEssentialTrace m root).length = m
  rw [← ht, List.length_take_of_le]
  rw [show (genuineEssentialTrace n root).length = n from h.2]
  exact hmn

/-- All survival fibres through depth four are nonempty on the actual
radius-ten interior. -/
theorem repeatedTenSurviving_nonempty (n : ℕ) (hn : n ≤ 4) :
    Nonempty (SurvivingExtension (repeatedGeometry 10) repeatedTenAnchor 0
      repeatedTenZeroEven n) :=
  ⟨survivingExtensionPrefix (repeatedGeometry 10) repeatedTenAnchor 0
    repeatedTenZeroEven hn repeatedTenConeSurviving⟩

/-- The first four corrected-return depths really are bounded by four; the
parity correction is the source's `N' + 1 + 1_{N' even}`. -/
lemma correctedReturnDepth_le_four {j : ℕ} (hj : j ≤ 3) :
    2 * zeroHeightReturnIndex j ≤ 4 := by
  rw [two_mul_zeroHeightReturnIndex]
  interval_cases j <;> decide

/-- Constructed nonemptiness of the corrected-return fibres for `j ≤ 3`. -/
theorem repeatedTenCorrectedReturn_nonempty (j : ℕ) (hj : j ≤ 3) :
    Nonempty (SurvivingExtension (repeatedGeometry 10) repeatedTenAnchor 0
      repeatedTenZeroEven (2 * zeroHeightReturnIndex j)) :=
  repeatedTenSurviving_nonempty _ (correctedReturnDepth_le_four hj)

/-- The actual complete interior carrier is nonempty by the same cone. -/
theorem repeatedTenInterior_nonempty :
    Nonempty (InteriorExtension (repeatedGeometry 10) repeatedTenAnchor 0) :=
  ⟨repeatedTenConeInterior⟩

end
end SquareIce.RaySpinka.SurvivingReturnFibres
