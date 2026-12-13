import SquareIce.DKKLM.Plane.GaugeSymmetry
import SquareIce.Components.Signs.FullPlaneActualSignStationarity

set_option autoImplicit false
set_option warningAsError true

/-! # Translation with the even-spin gauge retained -/

open MeasureTheory
open SquareIce InfiniteVolume Components ComponentTranslation ComponentBandBridge

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

/-- Translate the arrows and adjust the gauge by the even spin at the
new origin. -/
def planeSpinTranslate (a : Lattice) (s : PlaneSpinState) : PlaneSpinState :=
  (translate a s.1, boolGauge (evenSpin (normalizedHeight s.1) a) s.2)

private theorem evenSpin_planeHeight (s : PlaneSpinState) (z : Lattice) :
    evenSpin (planeHeight s) z = (if s.2 then -1 else 1) * evenSpin (normalizedHeight s.1) z := by
  obtain ⟨ω, g⟩ := s
  unfold planeHeight
  cases g <;> simp [evenSpin_add_two]

theorem evenSpin_planeSpinTranslate {a : Lattice} (ha : EvenFace a) (s : PlaneSpinState)
    {z : Lattice} (hz : EvenFace z) :
    evenSpin (planeHeight (planeSpinTranslate a s)) z = evenSpin (planeHeight s) (a + z) := by
  rw [evenSpin_planeHeight, evenSpin_planeHeight]
  obtain ⟨ω, g⟩ := s
  change (if boolGauge (evenSpin (normalizedHeight ω) a) g then -1 else 1) *
    evenSpin (normalizedHeight (translate a ω)) z = (if g then -1 else 1) * evenSpin (normalizedHeight ω) (a + z)
  rw [evenSpin_normalizedHeight_translate ω ha hz, add_comm z a]
  rcases evenSpin_eq_or (normalizedHeight ω) a with h | h <;> cases g <;> simp [h]

theorem planeSpin_planeSpinTranslate {a : Lattice} (ha : EvenFace a) (s : PlaneSpinState)
    {z : Lattice} (hz : EvenFace z) :
    planeSpin (planeSpinTranslate a s) z = planeSpin s (a + z) := by
  simp only [planeSpin, evenSpin_planeSpinTranslate ha s hz]

/-- Under a stationary arrow law, translation with the gauge adjustment
preserves the independent uniform gauge law. -/
theorem measurePreserving_planeSpinTranslate {π : ProbabilityMeasure Environment} (a : Lattice)
    (ha : MeasurePreserving (translate a) (π : Measure Environment) (π : Measure Environment)) :
    MeasurePreserving (planeSpinTranslate a) (planeSpinLaw π : Measure PlaneSpinState)
      (planeSpinLaw π : Measure PlaneSpinState) := by
  change MeasurePreserving (fun s : PlaneSpinState =>
    (translate a s.1, boolGauge (evenSpin (normalizedHeight s.1) a) s.2))
    ((π : Measure Environment).prod (uniformGauge : Measure Bool))
    ((π : Measure Environment).prod (uniformGauge : Measure Bool))
  have hg : Measurable (fun s : PlaneSpinState => boolGauge (evenSpin (normalizedHeight s.1) a) s.2) := by
    unfold boolGauge
    exact Measurable.ite
      (measurableSet_eq_fun ((measurable_evenSpin_normalizedHeight a).comp measurable_fst) measurable_const)
      measurable_snd ((measurable_of_finite (fun b : Bool => !b)).comp measurable_snd)
  refine ha.skew_product (g := fun ω => boolGauge (evenSpin (normalizedHeight ω) a)) hg ?_
  have hGauge : (uniformGauge : Measure Bool) = fairSignMeasure := by
    exact uniformPMF_toMeasure_eq_uniformOn Bool
  exact ae_of_all _ (fun ω => by
    rw [hGauge]
    exact fairSignMeasure_map_boolGauge (evenSpin (normalizedHeight ω) a))

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
