import SquareIce.Components.Geometry.ComponentTranslation
import SquareIce.Components.Bands.AlmostEverywhereActualBand
import SquareIce.TorusLimit.SquareIceNativeColoringTransferM7

set_option autoImplicit false

/-!
# Colours of odd components

Every odd component has a single colour in the proper three-colouring
associated with the arrows. The event that an infinite component has a
specified colour is measurable and invariant under translations preserving
the odd face class.
-/

open Set MeasureTheory ProbabilityTheory
open SquareIce InfiniteVolume Environment Components ComponentTranslation ComponentBandBridge

namespace SquareIce.TorusLimit.M7

/-- The height is constant along each complementary component. -/
theorem height_eq_on_complementComponent {h : Lattice → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {v w : Lattice}
    (hw : w ∈ complementComponent h v) : h w = h v := by
  have he : ∀ {x y : Lattice}, Relation.EqvGen (OddOpenStep h) x y → h x = h y := by
    intro x y hxy
    induction hxy with
    | rel x y hstep =>
      have hs := oddSpin_eq_of_openStep h0 hh hstep
      obtain ⟨_, _, u, _, hu, _, hux, huy, _, _, _⟩ := hstep
      have hx := spin_height h0 hh hux hu
      have hy := spin_height h0 hh huy hu
      rw [hs, ← hy] at hx
      simpa only [sub_add_cancel] using congrArg (fun i : ℤ => i + h u) hx
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ hxy hyz => exact hxy.trans hyz
  exact (he hw).symm

/-- The proper colour is constant on each odd component of the reconstructed
arrow environment, including infinite components. -/
theorem color_eq_on_complementComponent (c : ProperColoring) {v w : Lattice}
    (hw : w ∈ complementComponent (normalizedHeight (environmentOfColoring c)) v) :
    c.1 w = c.1 v := by
  have he := height_eq_on_complementComponent
    (normalizedHeight_zero _) (normalizedHeight_oneLipschitz _) hw
  rw [normalizedHeight_environmentOfColoring, normalizedHeight_environmentOfColoring] at he
  have hc := congrArg (fun i : ℤ => (i : ZMod 3)) he
  rw [disintegratedHeight_cast, disintegratedHeight_cast] at hc
  simpa only [sub_add_cancel] using congrArg (fun i : ZMod 3 => i + c.1 0) hc

/-- A specified colour occurs on an infinite odd component. -/
def infiniteOddColorEvent (t : ZMod 3) : Set ProperColoring :=
  {c | ∃ v : {z : Lattice // OddFace z},
    c.1 v.1 = t ∧ ¬ FiniteComponentAt v.1 (environmentOfColoring c)}

lemma measurableSet_infiniteOddColorEvent (t : ZMod 3) :
    MeasurableSet (infiniteOddColorEvent t) := by
  have he : infiniteOddColorEvent t = ⋃ v : {z : Lattice // OddFace z},
      {c : ProperColoring | c.1 v.1 = t} ∩
        environmentOfColoring ⁻¹' {ω : Environment | FiniteComponentAt v.1 ω}ᶜ := by
    ext c
    simp [infiniteOddColorEvent]
  rw [he]
  apply MeasurableSet.iUnion
  intro v
  exact (((measurable_pi_apply v.1).comp measurable_subtype_coe)
    (measurableSet_singleton t)).inter
    ((measurableSet_finiteComponentAt v.1).compl.preimage measurable_environmentOfColoring)

private lemma environmentOfColoring_colorTranslation (t : ZMod 3) (c : ProperColoring) :
    environmentOfColoring (colorTranslation t c) = environmentOfColoring c := by
  obtain ⟨p, rfl⟩ := coloringIceEquiv.surjective c
  change environmentOfColoring (colorTranslation t (shiftedIceColoring p)) =
    environmentOfColoring (shiftedIceColoring p)
  rw [colorTranslation_shiftedIceColoring, environmentOfColoring_shiftedIceColoring,
    environmentOfColoring_shiftedIceColoring]
  rfl

private lemma environmentOfColoring_nativeColorTranslate (z : Lattice) (c : ProperColoring) :
    environmentOfColoring (nativeColorTranslate z c) =
      translate z (environmentOfColoring c) := by
  obtain ⟨p, rfl⟩ := coloringIceEquiv.surjective c
  change environmentOfColoring (nativeColorTranslate z (shiftedIceColoring p)) =
    translate z (environmentOfColoring (shiftedIceColoring p))
  rw [nativeColorTranslate_shiftedIceColoring, environmentOfColoring_shiftedIceColoring,
    environmentOfColoring_shiftedIceColoring]
  rfl

private lemma finiteComponentAt_translate_iff {z : Lattice} (hz : EvenFace z)
    (v : Lattice) (ω : Environment) :
    FiniteComponentAt v (translate z ω) ↔ FiniteComponentAt (v + z) ω := by
  unfold FiniteComponentAt
  rw [complementComponent_normalizedHeight_translate ω hz v]
  exact ⟨fun h => h.of_preimage (Equiv.addRight z).surjective,
    fun h => h.preimage (Equiv.addRight z).injective.injOn⟩

/-- The colour-existence event is invariant under every translation
preserving face parity. -/
theorem nativeColorTranslate_preimage_infiniteOddColorEvent {z : Lattice}
    (hz : EvenFace z) (t : ZMod 3) :
    nativeColorTranslate z ⁻¹' infiniteOddColorEvent t = infiniteOddColorEvent t := by
  ext c
  change (∃ v : {x : Lattice // OddFace x}, c.1 (v.1 + z) = t ∧
    ¬ FiniteComponentAt v.1 (environmentOfColoring (nativeColorTranslate z c))) ↔
    ∃ w : {x : Lattice // OddFace x},
      c.1 w.1 = t ∧ ¬ FiniteComponentAt w.1 (environmentOfColoring c)
  simp only [environmentOfColoring_nativeColorTranslate, finiteComponentAt_translate_iff hz]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨⟨v.1 + z, (oddFace_add_iff hz).2 v.2⟩, hv⟩
  · rintro ⟨w, hw⟩
    have hpar : OddFace (w.1 - z) :=
      (oddFace_add_iff (x := w.1 - z) hz).1 (by simpa using w.2)
    exact ⟨⟨w.1 - z, hpar⟩, by simpa only [sub_add_cancel] using hw⟩

/-- A global colour shift permutes the three infinite-component events. -/
theorem colorTranslation_preimage_infiniteOddColorEvent (s t : ZMod 3) :
    colorTranslation s ⁻¹' infiniteOddColorEvent t = infiniteOddColorEvent (t - s) := by
  ext c
  change (∃ v : {x : Lattice // OddFace x}, c.1 v.1 + s = t ∧
    ¬ FiniteComponentAt v.1 (environmentOfColoring (colorTranslation s c))) ↔
    ∃ v : {x : Lattice // OddFace x},
      c.1 v.1 = t - s ∧ ¬ FiniteComponentAt v.1 (environmentOfColoring c)
  simp only [environmentOfColoring_colorTranslation, eq_sub_iff_add_eq]

/-- Among any three infinite odd components at least two are equal. -/
def AtMostTwoInfiniteOddComponents (ω : Environment) : Prop :=
  ∀ u v w : {x : Lattice // OddFace x},
    ¬ FiniteComponentAt u.1 ω → ¬ FiniteComponentAt v.1 ω → ¬ FiniteComponentAt w.1 ω →
      complementComponent (normalizedHeight ω) u.1 = complementComponent (normalizedHeight ω) v.1 ∨
      complementComponent (normalizedHeight ω) u.1 = complementComponent (normalizedHeight ω) w.1 ∨
      complementComponent (normalizedHeight ω) v.1 = complementComponent (normalizedHeight ω) w.1

/-- If global colour rotation fixes the three existence events almost surely,
an upper bound of two infinite components forces all odd components to be
finite. -/
theorem ae_allOddComponents_finite_of_atMostTwo_of_colorRotation
    (π : ProbabilityMeasure Environment)
    (hcount : ∀ᵐ ω ∂(π : Measure Environment), AtMostTwoInfiniteOddComponents ω)
    (hcolor : ∀ t : ZMod 3, ∀ᵐ c ∂(shiftedColoringLaw π : Measure ProperColoring),
      c ∈ infiniteOddColorEvent (t - 1) ↔ c ∈ infiniteOddColorEvent t) :
    ∀ᵐ ω ∂(π : Measure Environment), ∀ v : {z : Lattice // OddFace z},
      FiniteComponentAt v.1 ω := by
  have hmap : Measure.map environmentOfColoring (shiftedColoringLaw π : Measure ProperColoring) =
      (π : Measure Environment) := by
    rw [← anchoredEnvironmentLaw_toMeasure, anchoredEnvironmentLaw_shiftedColoringLaw]
  have hcount' : ∀ᵐ c ∂(shiftedColoringLaw π : Measure ProperColoring),
      AtMostTwoInfiniteOddComponents (environmentOfColoring c) :=
    ae_of_ae_map measurable_environmentOfColoring.aemeasurable (hmap.symm ▸ hcount)
  have hfinite : ∀ᵐ c ∂(shiftedColoringLaw π : Measure ProperColoring),
      ∀ v : {z : Lattice // OddFace z}, FiniteComponentAt v.1 (environmentOfColoring c) := by
    filter_upwards [hcount', ae_all_iff.mpr hcolor] with c hc hrot v
    by_contra hv
    let t := c.1 v.1
    have ht : c ∈ infiniteOddColorEvent t := ⟨v, rfl, hv⟩
    have ht' := (hrot t).2 ht
    obtain ⟨w, hwcolor, hw⟩ := ht'
    obtain ⟨u, hucolor, hu⟩ := (hrot (t - 1)).2 ((hrot t).2 ht)
    have hne : ∀ s : ZMod 3, s ≠ s - 1 ∧ s ≠ s - 1 - 1 ∧ s - 1 ≠ s - 1 - 1 := by decide
    have heq {a b : {z : Lattice // OddFace z}}
        (h : complementComponent (normalizedHeight (environmentOfColoring c)) a.1 =
          complementComponent (normalizedHeight (environmentOfColoring c)) b.1) :
        c.1 a.1 = c.1 b.1 := by
      apply color_eq_on_complementComponent c
      rw [← h]
      exact Relation.EqvGen.refl _
    rcases hc v w u hv hw hu with h | h | h
    · exact (hne t).1 ((heq h).trans hwcolor)
    · exact (hne t).2.1 ((heq h).trans hucolor)
    · exact (hne t).2.2 (hwcolor.symm.trans ((heq h).trans hucolor))
  apply ae_all_iff.mpr
  intro v
  rw [← hmap, ae_map_iff measurable_environmentOfColoring.aemeasurable
    (measurableSet_finiteComponentAt v.1)]
  filter_upwards [hfinite] with c hc
  exact hc v

end SquareIce.TorusLimit.M7
