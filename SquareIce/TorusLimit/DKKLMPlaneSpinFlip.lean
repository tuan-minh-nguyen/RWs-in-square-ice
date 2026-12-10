import SquareIce.TorusLimit.DKKLMPlaneSpinLaw
import SquareIce.Components.SpinSigns

/-! Gauge reversal on the full-plane spin law at square ice. -/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set
open SquareIce InfiniteVolume

namespace SquareIce.TorusLimit

lemma evenSpin_add_two (h : Lattice → ℤ) (x : Lattice) :
    evenSpin (fun z => h z + 2) x = -evenSpin h x := by
  unfold evenSpin
  rw [show (h x + 2) / 2 = h x / 2 + 1 by omega, signPow_succ]

end SquareIce.TorusLimit

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

/-- Flip the retained DKKLM gauge without changing the arrows. -/
def planeGaugeFlip : PlaneSpinState → PlaneSpinState := fun s => (s.1, !s.2)

lemma planeGaugeFlip_involutive : Function.Involutive planeGaugeFlip := by
  rintro ⟨ω, g⟩
  cases g <;> rfl

lemma evenSpin_planeGaugeFlip (s : PlaneSpinState) (z : Lattice) :
    evenSpin (planeHeight (planeGaugeFlip s)) z = -evenSpin (planeHeight s) z := by
  rcases s with ⟨ω, g⟩
  cases g <;>
    unfold planeGaugeFlip SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.planeHeight
      SquareIce.TorusLimit.twoGaugeOffset <;>
    simp [evenSpin_add_two]

/-- Gauge reversal preserves the independent uniform gauge and the arrows. -/
theorem measurePreserving_planeGaugeFlip_planeSpinLaw (π : ProbabilityMeasure Environment) :
    MeasurePreserving planeGaugeFlip (planeSpinLaw π : Measure PlaneSpinState)
      (planeSpinLaw π : Measure PlaneSpinState) := by
  have hnot : Measurable Bool.not := Measurable.of_discrete
  refine ⟨measurable_fst.prodMk (hnot.comp measurable_snd), ?_⟩
  change Measure.map (Prod.map id Bool.not)
    ((π : Measure Environment).prod (uniformGauge : Measure Bool)) = _
  rw [← Measure.map_prod_map _ _ measurable_id hnot, Measure.map_id]
  change (π : Measure Environment).prod (Measure.map Bool.not (uniformGauge : Measure Bool)) =
    (π : Measure Environment).prod (uniformGauge : Measure Bool)
  congr 1
  apply Measure.ext_of_singleton
  intro g
  rw [Measure.map_apply hnot (MeasurableSet.singleton g)]
  have he : Bool.not ⁻¹' ({g} : Set Bool) = {!g} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    cases g <;> cases x <;> decide
  rw [he]
  change (PMF.uniformOfFintype Bool).toMeasure {!g} =
    (PMF.uniformOfFintype Bool).toMeasure {g}
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton (!g)),
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton g)]
  simp only [PMF.uniformOfFintype_apply]

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
