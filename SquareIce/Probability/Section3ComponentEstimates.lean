import SquareIce.Probability.Section3CrossingArmTails
import SquareIce.TorusLimit.DKKLMPlaneSpinFlip
import SquareIce.Components.O1SpinFlipSourceInput

/-! We use the same DKKLM estimates of Proposition 3.4 for the component
radius, count, cutoff moments, and local reconstruction. -/

set_option autoImplicit false
set_option warningAsError true

open scoped ENNReal
open MeasureTheory Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

open SquareIce InfiniteVolume Components OrderedRectangleCrossings UnpinnedDKKLM

/-- Using DKKLM Lemma 19.1 and Theorem 19.7, we construct the estimates for
the precise rectangles and continuous annuli used in the component arguments. -/
noncomputable def section3SourceInputOfDKKLM
    (D : StationaryModel) {c β : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (hβ : 0 < β)
    (hcross : ∀ (d : Fin 4) (a b w ℓ : ℝ), 1 ≤ w → w ≤ ℓ → ℓ ≤ 48 * w →
      ∀ m : ℕ, (planeSpinLaw ⟨D.π, inferInstance⟩ : Measure PlaneSpinState)
        {s | 2 * m ≤ realOrderedCrossingCount (planeHeight s) d a b w ℓ} ≤
        ENNReal.ofReal ((1 - c ^ (ℓ / w)) ^ m))
    (harm : ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R →
      ∀ (hshift : r + 1 ≤ R - 1) (m : ℕ), (planeSpinLaw ⟨D.π, inferInstance⟩ : Measure PlaneSpinState)
        {s | m ≤ continuousSignedK (planeHeight s) x r R hshift 1 (-1)} ≤
        ENNReal.ofReal ((r / R) ^ (β * (m : ℝ) ^ 2))) :
    SourceInput D (planeSpinLaw ⟨D.π, inferInstance⟩ : Measure PlaneSpinState) Prod.fst planeHeight := by
  let q : ℝ := 1 - c ^ (48 : ℝ)
  have hq : q ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (Real.rpow_lt_one hc.1.le hc.2 (by norm_num)),
      sub_lt_self _ (Real.rpow_pos_of_pos hc.1 _)⟩
  refine SourceInput.ofSpinFlip D _ _ _ measurable_fst.aemeasurable (map_fst_planeSpinLaw ⟨D.π, inferInstance⟩)
    ?_ β hβ q hq.1 hq.2 ?_ ?_ planeGaugeFlip planeGaugeFlip_involutive
    (measurePreserving_planeGaugeFlip_planeSpinLaw ⟨D.π, inferInstance⟩) evenSpin_planeGaugeFlip
  · apply ae_of_all
    rintro ⟨ω, g⟩
    refine ⟨heightRep_add_const (normalizedHeight_rep ω) (twoGaugeOffset g), ?_⟩
    change Even (normalizedHeight ω 0 + twoGaugeOffset g)
    rw [normalizedHeight_zero, zero_add]
    cases g <;> simp [twoGaugeOffset]
  · intro x t d m ht
    let n := crossingN t
    have hn : 1 ≤ n := Nat.le_floor (by linarith)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    let a : ℝ := (crossingProgress d x + crossingStart n d : ℤ)
    let b : ℝ := (crossingOrder d x - 24 * (n : ℤ) : ℤ)
    have heq : (48 * (n : ℝ)) / n = 48 := by
      rw [mul_div_cancel_right₀ _ (by positivity)]
    have hb := hcross d a b n (48 * (n : ℝ)) hn' (by linarith) le_rfl m
    rw [heq] at hb
    refine (measure_mono ?_).trans hb
    intro s hs
    exact (le_realOrderedCrossingCount_iff _ _ (by positivity) le_rfl m).mpr hs.in_realRectangle
  · intro x R r m hr hrR hshift
    exact harm x r R hr (by linarith) hshift m

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
