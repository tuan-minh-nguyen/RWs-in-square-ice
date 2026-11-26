import SquareIce.Probability.RaySpinkaFiniteHeight
import SquareIce.TorusLimit.SquareIceNativeColoringTransferM7

/-!
# Finite alternating-boundary Ray--Spinka/native square-ice law bridge

Ray--Spinka Section 3.1 identifies the uniform alternating-boundary height
measure with the uniform proper-colouring measure by reduction modulo three.
Here both configurations are extended by their prescribed alternating values
outside the finite domain.  The height extension is converted to an actual
full-plane square-ice environment by `arrowOfHeight`.

The main equality is between the resulting *actual finite measures*.  It keeps
the origin-colour fibre: no independent uniform colour is inserted.  The
anchored native environment marginal consequently agrees exactly with the
object used by the `M7` anchored-cylinder comparison.  This is a finite planar
wired/alternating-boundary theorem, not a torus zero-winding or balanced-law
identification and not an infinite-volume Gibbs or weak-limit assertion.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.RaySpinka.FiniteNativeLawBridge

open SquareIce.RaySpinka FiniteHeight
open SquareIce.TorusLimit SquareIce.TorusLimit.M7

noncomputable section

/-- The normalized uniform law on exact `0/1` alternating-boundary heights.
This is the same finite instance used by
`FiniteHeight.uniformHeightLaw_map_mod_three`. -/
noncomputable def alternatingHeightLaw (D : Finset (ℤ × ℤ))
    (hD : ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D) : PMF (Height01 D) := by
  let e := heightColorEquiv D hD a ha
  letI : Fintype (Height01 D) := height01Fintype D a ha
  letI : Nonempty (Coloring (squareLatticeModel D 0 1)) :=
    squareLatticeColoringNonempty D (by decide)
  letI : Nonempty (Height01 D) := ⟨e.symm (Classical.choice inferInstance)⟩
  exact PMF.uniformOfFintype _

/-- Reduction modulo three sends the packaged finite height law to the actual
Ray--Spinka `μ_D^{01}` law. -/
theorem alternatingHeightLaw_map_mod_three (D : Finset (ℤ × ℤ))
    (hD : ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D) :
    (alternatingHeightLaw D hD a ha).map (heightToColor D) =
      squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1) := by
  exact uniformHeightLaw_map_mod_three D hD a ha

/-- The full-plane proper colouring obtained by retaining the prescribed
alternating colouring outside `D`. -/
noncomputable def extendedProperColoring (D : Finset (ℤ × ℤ))
    (c : Coloring (squareLatticeModel D 0 1)) : ProperColoring :=
  ⟨extendColor D c, extendColor_proper D c⟩

/-- Full-plane extension remembers every colour in the finite domain. -/
theorem extendedProperColoring_injective (D : Finset (ℤ × ℤ)) :
    Function.Injective (extendedProperColoring D) := by
  intro c d hcd
  apply Subtype.ext
  funext v
  have h := congrArg (fun q : ProperColoring => q.1 v.1) hcd
  simpa only [extendedProperColoring, extendColor, dif_pos v.2] using h

/-- The actual full-plane square-ice environment of an extended finite height. -/
noncomputable def nativeEnvironment (D : Finset (ℤ × ℤ)) (h : Height01 D) :
    Environment :=
  arrowOfHeight (extendHeight D h)
    ((isHeight_iff_oneLipschitz _).mp (extendHeight_isHeight D h))

/-- Its canonical normalized height is the extended height re-anchored at the
origin.  The unnormalised height, rather than only its modulo-three residues,
is used to determine every arrow. -/
theorem normalizedHeight_nativeEnvironment (D : Finset (ℤ × ℤ))
    (h : Height01 D) (z : ℤ × ℤ) :
    normalizedHeight (nativeEnvironment D h) z =
      extendHeight D h z - extendHeight D h 0 := by
  have H : (fun z => extendHeight D h z - extendHeight D h 0) =
      normalizedHeight (nativeEnvironment D h) := by
    apply normalizedHeight_unique
    · simp
    · intro x
      have hx := arrowOfHeight_rep (extendHeight D h)
        ((isHeight_iff_oneLipschitz _).mp (extendHeight_isHeight D h)) x
      constructor
      · change (nativeEnvironment D h).omega1 x =
          (extendHeight D h x - extendHeight D h 0) -
            (extendHeight D h (x - (0, 1)) - extendHeight D h 0)
        unfold nativeEnvironment
        rw [hx.1]
        ring
      · change (nativeEnvironment D h).omega2 x =
          (extendHeight D h (x - (1, 0)) - extendHeight D h 0) -
            (extendHeight D h x - extendHeight D h 0)
        unfold nativeEnvironment
        rw [hx.2]
        ring
  exact (congrFun H z).symm

/-- The native environment together with the *actual* origin colour of the
extended finite colouring. -/
noncomputable def nativeGauge (D : Finset (ℤ × ℤ)) (h : Height01 D) :
    Environment × ZMod 3 :=
  (nativeEnvironment D h, extendColor D (heightToColor D h) 0)

/-- The full-plane `M7` gauge map reconstructs the alternating extension of the
finite colouring exactly, including its origin colour. -/
theorem shiftedIceColoring_nativeGauge (D : Finset (ℤ × ℤ)) (h : Height01 D) :
    shiftedIceColoring (nativeGauge D h) =
      extendedProperColoring D (heightToColor D h) := by
  apply Subtype.ext
  funext z
  change (normalizedHeight (nativeEnvironment D h) z : ZMod 3) +
    extendColor D (heightToColor D h) 0 = extendColor D (heightToColor D h) z
  rw [normalizedHeight_nativeEnvironment]
  push_cast
  rw [extendHeight_color, extendHeight_color]
  abel

/-- Anchoring the extended finite colouring reconstructs its actual native
square-ice environment. -/
theorem environmentOfColoring_extendedProperColoring (D : Finset (ℤ × ℤ))
    (h : Height01 D) :
    environmentOfColoring (extendedProperColoring D (heightToColor D h)) =
      nativeEnvironment D h := by
  rw [← shiftedIceColoring_nativeGauge]
  exact environmentOfColoring_shiftedIceColoring (nativeGauge D h)

/-- The actual finite native environment/colour-fibre law. -/
noncomputable def nativeGaugeLaw (D : Finset (ℤ × ℤ))
    (hD : ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D) :
    PMF (Environment × ZMod 3) :=
  (alternatingHeightLaw D hD a ha).map (nativeGauge D)

/-- The full-plane extension of the actual finite Ray--Spinka `μ_D^{01}` law. -/
noncomputable def extendedColoringLaw (D : Finset (ℤ × ℤ)) :
    PMF ProperColoring :=
  (squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1)).map
    (extendedProperColoring D)

/-- The native environment marginal induced by the finite height law. -/
noncomputable def nativeEnvironmentLaw (D : Finset (ℤ × ℤ))
    (hD : ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D) : PMF Environment :=
  (alternatingHeightLaw D hD a ha).map (nativeEnvironment D)

/-- **Finite full-law identification.**  The native finite square-ice height
law with its actual origin colour maps by the `M7` equivalence to the
alternating-extension Ray--Spinka law. -/
theorem nativeGaugeLaw_map_shiftedIceColoring (D : Finset (ℤ × ℤ))
    (hD : ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D) :
    (nativeGaugeLaw D hD a ha).map shiftedIceColoring = extendedColoringLaw D := by
  rw [nativeGaugeLaw, PMF.map_comp]
  change (alternatingHeightLaw D hD a ha).map
      (fun h => shiftedIceColoring (nativeGauge D h)) = extendedColoringLaw D
  simp_rw [shiftedIceColoring_nativeGauge]
  change (alternatingHeightLaw D hD a ha).map
    (extendedProperColoring D ∘ heightToColor D) = extendedColoringLaw D
  rw [← PMF.map_comp, alternatingHeightLaw_map_mod_three]
  rfl

/-- The anchored native environment law is exactly the finite height-induced
square-ice environment law. -/
theorem extendedColoringLaw_map_environmentOfColoring (D : Finset (ℤ × ℤ))
    (hD : ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D) :
    (extendedColoringLaw D).map environmentOfColoring =
      nativeEnvironmentLaw D hD a ha := by
  rw [extendedColoringLaw, PMF.map_comp]
  change (squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1)).map
      (fun c => environmentOfColoring (extendedProperColoring D c)) =
    nativeEnvironmentLaw D hD a ha
  rw [← alternatingHeightLaw_map_mod_three D hD a ha, PMF.map_comp]
  change (alternatingHeightLaw D hD a ha).map
      (fun h => environmentOfColoring
        (extendedProperColoring D (heightToColor D h))) = _
  simp_rw [environmentOfColoring_extendedProperColoring]
  rfl

/-- Extension preserves each exact finite-configuration point mass. -/
theorem extendedColoringLaw_apply_extendedProperColoring (D : Finset (ℤ × ℤ))
    (c : Coloring (squareLatticeModel D 0 1)) :
    extendedColoringLaw D (extendedProperColoring D c) =
      squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1) c := by
  rw [extendedColoringLaw, PMF.map_apply, tsum_eq_single c]
  · simp
  · intro b hb
    have hne : extendedProperColoring D c ≠ extendedProperColoring D b := by
      intro h
      exact hb ((extendedProperColoring_injective D h).symm)
    simp [hne]

/-- Probability-measure packaging of the finite native gauge law. -/
noncomputable def nativeGaugeProbability (D : Finset (ℤ × ℤ))
    (hD : ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D) :
    ProbabilityMeasure (Environment × ZMod 3) :=
  ⟨(nativeGaugeLaw D hD a ha).toMeasure, inferInstance⟩

/-- Probability-measure packaging of the full-plane finite Ray--Spinka law. -/
noncomputable def extendedColoringProbability (D : Finset (ℤ × ℤ)) :
    ProbabilityMeasure ProperColoring :=
  ⟨(extendedColoringLaw D).toMeasure, inferInstance⟩

/-- Probability-measure packaging of the finite native environment law. -/
noncomputable def nativeEnvironmentProbability (D : Finset (ℤ × ℤ))
    (hD : ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D) :
    ProbabilityMeasure Environment :=
  ⟨(nativeEnvironmentLaw D hD a ha).toMeasure, inferInstance⟩

/-- Probability-measure form of the full finite-volume equality. -/
theorem nativeGaugeProbability_map_coloringIceMeasurableEquiv
    (D : Finset (ℤ × ℤ)) (hD : ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D) :
    (nativeGaugeProbability D hD a ha).map
      coloringIceMeasurableEquiv.measurable.aemeasurable = extendedColoringProbability D := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map shiftedIceColoring (nativeGaugeLaw D hD a ha).toMeasure =
    (extendedColoringLaw D).toMeasure
  rw [PMF.toMeasure_map _ _ measurable_shiftedIceColoring]
  exact congrArg PMF.toMeasure (nativeGaugeLaw_map_shiftedIceColoring D hD a ha)

/-- The finite Ray--Spinka law has exactly the native anchored environment
marginal required by the existing `M7` comparison. -/
theorem anchoredEnvironmentLaw_extendedColoringProbability
    (D : Finset (ℤ × ℤ)) (hD : ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D) :
    anchoredEnvironmentLaw (extendedColoringProbability D) =
      nativeEnvironmentProbability D hD a ha := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map environmentOfColoring (extendedColoringLaw D).toMeasure =
    (nativeEnvironmentLaw D hD a ha).toMeasure
  rw [PMF.toMeasure_map _ _ measurable_environmentOfColoring]
  exact congrArg PMF.toMeasure
    (extendedColoringLaw_map_environmentOfColoring D hD a ha)

/-- Consequently every finite normalized-height cylinder agrees exactly at
finite volume.  No intersection-of-cylinder or limiting argument is hidden. -/
theorem finite_anchored_height_cylinders (D : Finset (ℤ × ℤ))
    (hD : ExteriorConnected D) (a : ℤ × ℤ) (ha : a ∉ D)
    (C : Set Environment) (hC : C ∈ finiteHeightCylinders) :
    (anchoredEnvironmentLaw (extendedColoringProbability D) :
        Measure Environment).real C =
      (nativeEnvironmentProbability D hD a ha : Measure Environment).real C := by
  rw [anchoredEnvironmentLaw_extendedColoringProbability D hD a ha]

end

end SquareIce.RaySpinka.FiniteNativeLawBridge
