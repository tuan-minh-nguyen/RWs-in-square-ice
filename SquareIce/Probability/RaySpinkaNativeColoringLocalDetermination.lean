import SquareIce.Probability.RaySpinkaAdaptiveCommonInteriorCoupling
import SquareIce.Probability.RaySpinkaFiniteNativeLawBridge
import SquareIce.Analysis.O3ActualCellMixingAverage

/-!
# Native square-ice locality from finite proper-colouring restrictions

The finite Ray--Spinka couplings reveal colour restrictions, whereas the
finite spatial-dependence interface for the cumulative square-ice cell uses
arrow agreement. This module supplies the missing deterministic dictionary.
An arrow at a point uses its two height endpoints, so a radius-`R` arrow box
is determined by colours in the concentric radius-`R+1` box.

The map from a finite proper colouring to a native environment uses the exact
`0/1` alternating-boundary height equivalence. Its law is transported exactly,
and the locality theorem is specialized to the literal scalar cumulative-cell
observable and to the support of the adaptive common-interior coupling. No
independence, covariance decay, successful-loop probability, infinite-volume
law identification, or QIP statement is introduced.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.NativeColoringLocalDetermination

open SquareIce Environment FiniteHeight FiniteColoringModel FiniteNativeLawBridge
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3LocalDependence
open SquareIce.ComponentBandBridge.O3ActualCellMixingAverage
open SquareIce.ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.CellGrid FiniteCell FiniteCell.Grid

noncomputable section

/-- Agreement of two finite proper colourings on the radius-`R+1` box about
`z`. The one-vertex enlargement is the one needed for incident arrows. -/
def ColorBoxAgreement (D : Finset Lattice) (R : ℕ) (z : Lattice)
    (c d : Coloring (squareLatticeModel D 0 1)) : Prop :=
  ∀ y : Lattice,
    |y.1 - z.1| ≤ ((R + 1 : ℕ) : ℤ) →
    |y.2 - z.2| ≤ ((R + 1 : ℕ) : ℤ) →
    extendColor D c y = extendColor D d y

/-- Reconstruct the native alternating-extension environment from a finite
proper colouring, using the exact height/colouring equivalence. -/
noncomputable def nativeEnvironmentOfColoring (D : Finset Lattice)
    (hD : ExteriorConnected D) (a : Lattice) (ha : a ∉ D)
    (c : Coloring (squareLatticeModel D 0 1)) : Environment :=
  nativeEnvironment D ((heightColorEquiv D hD a ha).symm c)

/-- The reconstructed native environment agrees with the independently defined
full-plane anchored environment of the extended colouring. -/
theorem nativeEnvironmentOfColoring_eq_environmentOfColoring
    (D : Finset Lattice) (hD : ExteriorConnected D) (a : Lattice) (ha : a ∉ D)
    (c : Coloring (squareLatticeModel D 0 1)) :
    nativeEnvironmentOfColoring D hD a ha c =
      SquareIce.TorusLimit.M7.environmentOfColoring
        (extendedProperColoring D c) := by
  let e := heightColorEquiv D hD a ha
  change nativeEnvironment D (e.symm c) = _
  have hc : heightToColor D (e.symm c) = c := e.apply_symm_apply c
  calc
    nativeEnvironment D (e.symm c) =
        SquareIce.TorusLimit.M7.environmentOfColoring
          (extendedProperColoring D (heightToColor D (e.symm c))) :=
      (environmentOfColoring_extendedProperColoring D (e.symm c)).symm
    _ = SquareIce.TorusLimit.M7.environmentOfColoring
        (extendedProperColoring D c) := by rw [hc]

/-- The finite proper-colouring uniform law pushes forward to the literal
native environment law; no auxiliary environment law is inserted. -/
theorem squareLatticeUniformLaw_map_nativeEnvironmentOfColoring
    (D : Finset Lattice) (hD : ExteriorConnected D) (a : Lattice) (ha : a ∉ D) :
    (squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1)).map
        (nativeEnvironmentOfColoring D hD a ha) =
      nativeEnvironmentLaw D hD a ha := by
  let e := heightColorEquiv D hD a ha
  have hcomp : nativeEnvironmentOfColoring D hD a ha ∘ heightToColor D =
      nativeEnvironment D := by
    funext h
    change nativeEnvironment D (e.symm (heightToColor D h)) = nativeEnvironment D h
    have he : heightToColor D h = e h := rfl
    rw [he, e.symm_apply_apply]
  rw [← alternatingHeightLaw_map_mod_three D hD a ha, PMF.map_comp]
  change (alternatingHeightLaw D hD a ha).map
    (nativeEnvironmentOfColoring D hD a ha ∘ heightToColor D) = _
  rw [hcomp]
  rfl

/-- Modulo-three agreement on the enlarged colour box gives literal arrow
agreement on the inner box of the translated native environments. -/
theorem boxArrowAgreement_nativeEnvironment_of_colorBox
    (D : Finset Lattice) (R : ℕ) (z : Lattice) (h g : Height01 D)
    (hcol : ColorBoxAgreement D R z (heightToColor D h) (heightToColor D g)) :
    BoxArrowAgreement R (translate z (nativeEnvironment D h))
      (translate z (nativeEnvironment D g)) := by
  intro x hx₁ hx₂
  have hRR : (R : ℤ) ≤ ((R + 1 : ℕ) : ℤ) := by
    push_cast
    omega
  have hx₁' : |x.1| ≤ ((R + 1 : ℕ) : ℤ) := hx₁.trans hRR
  have hx₂' : |x.2| ≤ ((R + 1 : ℕ) : ℤ) := hx₂.trans hRR
  have hc := hcol (x + z) (by simpa using hx₁') (by simpa using hx₂')
  have hs := hcol (x + z - (0, 1))
    (by simpa using hx₁')
    (by
      have hb : |x.2 - 1| ≤ ((R + 1 : ℕ) : ℤ) := by
        rw [abs_le] at hx₂ ⊢
        push_cast
        omega
      have he : (x + z - (0, 1)).2 - z.2 = x.2 - 1 := by
        simp only [Prod.snd_sub, Prod.snd_add]
        ring
      rw [he]
      exact hb)
  have hw := hcol (x + z - (1, 0))
    (by
      have hb : |x.1 - 1| ≤ ((R + 1 : ℕ) : ℤ) := by
        rw [abs_le] at hx₁ ⊢
        push_cast
        omega
      have he : (x + z - (1, 0)).1 - z.1 = x.1 - 1 := by
        simp only [Prod.fst_sub, Prod.fst_add]
        ring
      rw [he]
      exact hb)
    (by simpa using hx₂')
  have hc' : (extendHeight D h (x + z) : ZMod 3) =
      (extendHeight D g (x + z) : ZMod 3) := by
    simpa only [extendHeight_color] using hc
  have hs' : (extendHeight D h (x + z - (0, 1)) : ZMod 3) =
      (extendHeight D g (x + z - (0, 1)) : ZMod 3) := by
    simpa only [extendHeight_color] using hs
  have hw' : (extendHeight D h (x + z - (1, 0)) : ZMod 3) =
      (extendHeight D g (x + z - (1, 0)) : ZMod 3) := by
    simpa only [extendHeight_color] using hw
  constructor
  · change (nativeEnvironment D h).omega1 (x + z) =
      (nativeEnvironment D g).omega1 (x + z)
    apply eq_of_abs_one_of_cast_eq
    · rcases (nativeEnvironment D h).omega1_pm (x + z) with hh | hh <;>
        simp [hh]
    · rcases (nativeEnvironment D g).omega1_pm (x + z) with hh | hh <;>
        simp [hh]
    · change ((extendHeight D h (x + z) -
          extendHeight D h (x + z - (0, 1)) : ℤ) : ZMod 3) =
        ((extendHeight D g (x + z) -
          extendHeight D g (x + z - (0, 1)) : ℤ) : ZMod 3)
      simp only [Int.cast_sub, hc', hs']
  · change (nativeEnvironment D h).omega2 (x + z) =
      (nativeEnvironment D g).omega2 (x + z)
    apply eq_of_abs_one_of_cast_eq
    · rcases (nativeEnvironment D h).omega2_pm (x + z) with hh | hh <;>
        simp [hh]
    · rcases (nativeEnvironment D g).omega2_pm (x + z) with hh | hh <;>
        simp [hh]
    · change ((extendHeight D h (x + z - (1, 0)) -
          extendHeight D h (x + z) : ℤ) : ZMod 3) =
        ((extendHeight D g (x + z - (1, 0)) -
          extendHeight D g (x + z) : ℤ) : ZMod 3)
      simp only [Int.cast_sub, hc', hw']

/-- The same arrow-box statement after reconstruction from proper colourings. -/
theorem boxArrowAgreement_nativeEnvironmentOfColoring
    (D : Finset Lattice) (hD : ExteriorConnected D) (a : Lattice) (ha : a ∉ D)
    (R : ℕ) (z : Lattice) {c d : Coloring (squareLatticeModel D 0 1)}
    (hcol : ColorBoxAgreement D R z c d) :
    BoxArrowAgreement R (translate z (nativeEnvironmentOfColoring D hD a ha c))
      (translate z (nativeEnvironmentOfColoring D hD a ha d)) := by
  unfold nativeEnvironmentOfColoring
  apply boxArrowAgreement_nativeEnvironment_of_colorBox D R z
  intro y hy₁ hy₂
  have hc : heightToColor D ((heightColorEquiv D hD a ha).symm c) = c :=
    (heightColorEquiv D hD a ha).apply_symm_apply c
  have hd : heightToColor D ((heightColorEquiv D hD a ha).symm d) = d :=
    (heightColorEquiv D hD a ha).apply_symm_apply d
  rw [hc, hd]
  exact hcol y hy₁ hy₂

/-- A revealed labelled restriction gives the enlarged colour-box agreement
whenever its labels cover that box. -/
theorem colorBoxAgreement_of_restrict {K : Type*} {D : Finset Lattice}
    (ι : K → D) (R : ℕ) (z : Lattice)
    (hcover : ∀ y : Lattice,
      |y.1 - z.1| ≤ ((R + 1 : ℕ) : ℤ) →
      |y.2 - z.2| ≤ ((R + 1 : ℕ) : ℤ) →
      ∃ k : K, (ι k : Lattice) = y)
    {c d : Coloring (squareLatticeModel D 0 1)}
    (hrestrict : restrict ι c.1 = restrict ι d.1) :
    ColorBoxAgreement D R z c d := by
  intro y hy₁ hy₂
  obtain ⟨k, rfl⟩ := hcover y hy₁ hy₂
  have hk := congrFun hrestrict k
  simp only [restrict, Function.comp_apply] at hk
  simpa only [extendColor, dif_pos (ι k).property] using hk

/-- Literal cumulative-cell locality on the native environment induced by a
finite proper colouring. The revealed labels must cover the enlarged colour
box selected by the existing finite-arrow cell theorem. -/
theorem exists_cumulativeCellObservable_nativeColorBox
    (S : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂S.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x : Lattice)
    (D : Finset Lattice) (hD : ExteriorConnected D) (a : Lattice) (ha : a ∉ D) :
    ∃ z : Lattice,
      |(cellAnchor U θ x - z).1| ≤ 1 ∧ |(cellAnchor U θ x - z).2| ≤ 1 ∧
      ∀ {K : Type*} (ι : K → D) (c d : Coloring (squareLatticeModel D 0 1)),
        (∀ y : Lattice,
          |y.1 - z.1| ≤ (((max U.m U.n + 1 + 2 ^ N + 1) + 1 : ℕ) : ℤ) →
          |y.2 - z.2| ≤ (((max U.m U.n + 1 + 2 ^ N + 1) + 1 : ℕ) : ℤ) →
          ∃ k : K, (ι k : Lattice) = y) →
        restrict ι c.1 = restrict ι d.1 →
        cumulativeCellObservable S hfinite N σ U θ F x
            (nativeEnvironmentOfColoring D hD a ha c) =
          cumulativeCellObservable S hfinite N σ U θ F x
            (nativeEnvironmentOfColoring D hD a ha d) := by
  obtain ⟨z, hz₁, hz₂, hobs⟩ :=
    exists_cumulativeCellObservable_arrowBox S hfinite N σ U θ F x
  refine ⟨z, hz₁, hz₂, ?_⟩
  intro K ι c d hcover hrestrict
  apply hobs
  exact boxArrowAgreement_nativeEnvironmentOfColoring D hD a ha _ _
    (colorBoxAgreement_of_restrict ι _ _ hcover hrestrict)

/-- The exact centered product of two literal cumulative cells is likewise
 determined by the two enlarged colour boxes and their restrictions. -/
theorem exists_cumulativeCellObservable_native_centered_mul
    (S : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂S.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x y : Lattice) (mx my : ℝ)
    (D : Finset Lattice) (hD : ExteriorConnected D) (a : Lattice) (ha : a ∉ D) :
    ∃ zx zy : Lattice,
      (|(cellAnchor U θ x - zx).1| ≤ 1 ∧ |(cellAnchor U θ x - zx).2| ≤ 1) ∧
      (|(cellAnchor U θ y - zy).1| ≤ 1 ∧ |(cellAnchor U θ y - zy).2| ≤ 1) ∧
      ∀ {K : Type*} (ιx ιy : K → D) (c d : Coloring (squareLatticeModel D 0 1)),
        (∀ y : Lattice,
          |y.1 - zx.1| ≤ (((max U.m U.n + 1 + 2 ^ N + 1) + 1 : ℕ) : ℤ) →
          |y.2 - zx.2| ≤ (((max U.m U.n + 1 + 2 ^ N + 1) + 1 : ℕ) : ℤ) →
          ∃ k : K, (ιx k : Lattice) = y) →
        (∀ y : Lattice,
          |y.1 - zy.1| ≤ (((max U.m U.n + 1 + 2 ^ N + 1) + 1 : ℕ) : ℤ) →
          |y.2 - zy.2| ≤ (((max U.m U.n + 1 + 2 ^ N + 1) + 1 : ℕ) : ℤ) →
          ∃ k : K, (ιy k : Lattice) = y) →
        restrict ιx c.1 = restrict ιx d.1 →
        restrict ιy c.1 = restrict ιy d.1 →
        (cumulativeCellObservable S hfinite N σ U θ F x
            (nativeEnvironmentOfColoring D hD a ha c) - mx) *
          (cumulativeCellObservable S hfinite N σ U θ F y
            (nativeEnvironmentOfColoring D hD a ha c) - my) =
        (cumulativeCellObservable S hfinite N σ U θ F x
            (nativeEnvironmentOfColoring D hD a ha d) - mx) *
          (cumulativeCellObservable S hfinite N σ U θ F y
            (nativeEnvironmentOfColoring D hD a ha d) - my) := by
  obtain ⟨zx, hzx₁, hzx₂, hx⟩ :=
    exists_cumulativeCellObservable_nativeColorBox S hfinite N σ U θ F x D hD a ha
  obtain ⟨zy, hzy₁, hzy₂, hy⟩ :=
    exists_cumulativeCellObservable_nativeColorBox S hfinite N σ U θ F y D hD a ha
  refine ⟨zx, zy, ⟨hzx₁, hzx₂⟩, ⟨hzy₁, hzy₂⟩, ?_⟩
  intro K ιx ιy c d hcx hcy hrx hry
  rw [hx ιx c d hcx hrx, hy ιy c d hcy hry]

/-- On every charged branch of the actual adaptive common-interior coupling,
a revealed region covering the required colour box determines the literal
native cumulative-cell observable. -/
theorem exists_cumulativeCellObservable_native_adaptiveCommonInteriorSupport
    (S : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂S.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x : Lattice)
    (D : Finset Lattice) (hD : ExteriorConnected D) (a : Lattice) (ha : a ∉ D)
    {H K : Type*} [Fintype K] (ι : H → K → D)
    (τ : Coloring (squareLatticeModel D 0 1) → H) :
    ∃ z : Lattice,
      |(cellAnchor U θ x - z).1| ≤ 1 ∧ |(cellAnchor U θ x - z).2| ≤ 1 ∧
      ∀ q : H × (Coloring (squareLatticeModel D 0 1) ×
        Coloring (squareLatticeModel D 0 1)),
        q ∈ (squareLatticeAdaptiveCommonInteriorCoupling D
          (by decide : (0 : ZMod 3) ≠ 1) ι τ).support →
        (∀ y : Lattice,
          |y.1 - z.1| ≤ (((max U.m U.n + 1 + 2 ^ N + 1) + 1 : ℕ) : ℤ) →
          |y.2 - z.2| ≤ (((max U.m U.n + 1 + 2 ^ N + 1) + 1 : ℕ) : ℤ) →
          ∃ k : K, (ι q.1 k : Lattice) = y) →
        cumulativeCellObservable S hfinite N σ U θ F x
            (nativeEnvironmentOfColoring D hD a ha q.2.1) =
          cumulativeCellObservable S hfinite N σ U θ F x
            (nativeEnvironmentOfColoring D hD a ha q.2.2) := by
  obtain ⟨z, hz₁, hz₂, hlocal⟩ :=
    exists_cumulativeCellObservable_nativeColorBox S hfinite N σ U θ F x D hD a ha
  refine ⟨z, hz₁, hz₂, ?_⟩
  intro q hq hcover
  have hrestrict := mem_support_squareLatticeAdaptiveCommonInteriorCoupling
    D (by decide : (0 : ZMod 3) ≠ 1) ι τ hq
  exact hlocal (ι q.1) q.2.1 q.2.2 hcover hrestrict

end

end SquareIce.RaySpinka.NativeColoringLocalDetermination


/-! Full-signature clients and dynamic module-wide axiom audit. -/
set_option pp.fullNames true
set_option pp.explicit true
set_option pp.privateNames true

#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.ColorBoxAgreement
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.nativeEnvironmentOfColoring
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.nativeEnvironmentOfColoring_eq_environmentOfColoring
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.squareLatticeUniformLaw_map_nativeEnvironmentOfColoring
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.boxArrowAgreement_nativeEnvironment_of_colorBox
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.boxArrowAgreement_nativeEnvironmentOfColoring
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.colorBoxAgreement_of_restrict
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.exists_cumulativeCellObservable_nativeColorBox
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.exists_cumulativeCellObservable_native_centered_mul
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.exists_cumulativeCellObservable_native_adaptiveCommonInteriorSupport

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut publicCount : Nat := 0
  let mut privateCount : Nat := 0
  for (name, info) in env.constants do
    if (env.getModuleIdxFor? name).isNone then
      if Lean.isPrivateName name then
        privateCount := privateCount + 1
      else
        publicCount := publicCount + 1
      let axioms ← Lean.collectAxioms name
      unless axioms.all allowed.contains do
        throwError m!"forbidden axioms for {name}: {axioms}"
      logInfo m!"{name} : {info.type}"
      if axioms.isEmpty then
        logInfo m!"'{name}' does not depend on any axioms"
      else
        logInfo m!"'{name}' depends on axioms: {axioms.toList}"
  unless publicCount == 14 do
    throwError m!"public/generated inventory size {publicCount}, expected 14"
  logInfo m!"audited public/generated declarations: {publicCount}"
  logInfo m!"audited private declarations: {privateCount}"
