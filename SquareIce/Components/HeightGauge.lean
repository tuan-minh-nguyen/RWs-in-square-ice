import SquareIce.Components.ComponentTranslation

/-!
# Reanchoring the square-ice height

An even additive change to the height multiplies both spin fields by the same
sign. The agreement edges and the complementary components are independent of
that choice of height representative.
-/

namespace SquareIce

open ComponentTranslation

theorem evenSpin_sub_even (h : ℤ × ℤ → ℤ) (a : ℤ) (ha : Even a) (u : ℤ × ℤ) :
    evenSpin (fun z => h z - a) u = signPow (a / 2) * evenSpin h u := by
  obtain ⟨k, hk⟩ := ha
  have hdiv : (h u - a) / 2 = h u / 2 - a / 2 := by omega
  unfold evenSpin
  rw [hdiv, signPow_sub, mul_comm]

theorem oddSpin_sub_even (h : ℤ × ℤ → ℤ) (a : ℤ) (ha : Even a) (v : ℤ × ℤ) :
    oddSpin (fun z => h z - a) v = signPow (a / 2) * oddSpin h v := by
  obtain ⟨k, hk⟩ := ha
  have hdiv : (h v - a - 1) / 2 = (h v - 1) / 2 - a / 2 := by omega
  unfold oddSpin
  rw [hdiv, signPow_sub, mul_comm]

private theorem signPow_ne_zero (k : ℤ) : signPow k ≠ 0 := by
  rcases signPow_eq_or k with hk | hk <;> simp [hk]

theorem agreementDiagonal_sub_even_iff {h : ℤ × ℤ → ℤ} {a : ℤ}
    (ha : Even a) (u v : ℤ × ℤ) :
    AgreementDiagonal (fun z => h z - a) u v ↔ AgreementDiagonal h u v := by
  simp only [AgreementDiagonal, evenSpin_sub_even h a ha, mul_right_inj' (signPow_ne_zero _)]

theorem oddOpenStep_sub_even_iff {h : ℤ × ℤ → ℤ} {a : ℤ}
    (ha : Even a) (u v : ℤ × ℤ) :
    OddOpenStep (fun z => h z - a) u v ↔ OddOpenStep h u v := by
  simp only [OddOpenStep, evenSpin_sub_even h a ha, ne_eq, mul_right_inj' (signPow_ne_zero _)]

theorem complementComponent_sub_even {h : ℤ × ℤ → ℤ} {a : ℤ}
    (ha : Even a) (seed : ℤ × ℤ) :
    complementComponent (fun z => h z - a) seed = complementComponent h seed := by
  have hstep : OddOpenStep (fun z => h z - a) = OddOpenStep h := by
    funext u v
    exact propext (oddOpenStep_sub_even_iff ha u v)
  unfold complementComponent
  rw [hstep]

/-- The height representative of an arrow field becomes its actual
origin-normalized height after subtracting its value at zero. -/
theorem normalizedHeight_eq_sub_origin {ω : Environment} {h : ℤ × ℤ → ℤ}
    (hh : HeightRep ω h) :
    normalizedHeight ω = fun z => h z - h 0 := by
  symm
  apply normalizedHeight_unique
  · simp
  · intro x
    obtain ⟨h₁, h₂⟩ := hh x
    exact ⟨by simpa only [sub_sub_sub_cancel_right] using h₁,
      by simpa only [sub_sub_sub_cancel_right] using h₂⟩

/-- The odd faces of each complementary component survive reanchoring the
height of a square-ice arrow field. -/
theorem complementComponent_normalizedHeight_eq_of_heightRep
    {ω : Environment} {h : ℤ × ℤ → ℤ} (hh : HeightRep ω h) (h0 : Even (h 0))
    (seed : ℤ × ℤ) :
    complementComponent (normalizedHeight ω) seed = complementComponent h seed := by
  rw [normalizedHeight_eq_sub_origin hh]
  exact complementComponent_sub_even h0 seed

/-- The dual fill is unchanged by the same even additive normalization. -/
theorem dualFill_sub_even {h : ℤ × ℤ → ℤ} {a : ℤ} (ha : Even a)
    (seed : ℤ × ℤ) (hC : (complementComponent h seed).Finite)
    (hC' : (complementComponent (fun z => h z - a) seed).Finite) :
    dualFill (fun z => h z - a) seed hC' = dualFill h seed hC := by
  classical
  have hcomp := complementComponent_sub_even (h := h) ha seed
  have hstep : ZeroStep (componentForm 1 (evenSpin (fun z => h z - a))
      (complementComponent (fun z => h z - a) seed)) =
      ZeroStep (componentForm 1 (evenSpin h) (complementComponent h seed)) := by
    funext u v
    apply propext
    have hform : componentForm 1 (evenSpin (fun z => h z - a))
        (complementComponent (fun z => h z - a) seed) u v =
        signPow (a / 2) * componentForm 1 (evenSpin h) (complementComponent h seed) u v := by
      rw [hcomp]
      simp only [componentForm, evenSpin_sub_even h a ha, one_mul]
      split_ifs <;> ring
    rw [ZeroStep, ZeroStep, hform, mul_eq_zero]
    simp only [signPow_ne_zero, false_or]
  have hfinite : hC'.toFinset = hC.toFinset := Set.Finite.toFinset_inj.mpr hcomp
  have hbound : finiteCoordinateBound hC' = finiteCoordinateBound hC := by
    unfold finiteCoordinateBound
    rw [hfinite]
  have hanchor :
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin (fun z => h z - a)) hC').anchor =
        (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).anchor := by
    change exteriorAnchor (finiteCoordinateBound hC') = exteriorAnchor (finiteCoordinateBound hC)
    rw [hbound]
  ext z
  change (¬ ZeroConnected (componentForm 1 (evenSpin (fun z => h z - a))
      (complementComponent (fun z => h z - a) seed)) z _) ↔
    (¬ ZeroConnected (componentForm 1 (evenSpin h) (complementComponent h seed)) z _)
  unfold ZeroConnected
  rw [hstep, hanchor]

theorem dualRadius_sub_even {h : ℤ × ℤ → ℤ} {a : ℤ} (ha : Even a)
    (seed : ℤ × ℤ) (hC : (complementComponent h seed).Finite)
    (hC' : (complementComponent (fun z => h z - a) seed).Finite) :
    dualRadius (fun z => h z - a) seed hC' = dualRadius h seed hC := by
  unfold dualRadius planeFill
  rw [dualFill_sub_even ha seed hC hC']

end SquareIce
