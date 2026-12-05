import SquareIce.Probability.RaySpinkaAlternatingSquareLimit
import SquareIce.Probability.RaySpinkaProtectedHistoryTranslation
import SquareIce.TorusLimit.CommonLimit.MaximalColoringEntropy
import Mathlib.Algebra.Ring.Periodic

set_option warningAsError true
set_option autoImplicit false

/-!
# Stationary random-phase reflections of alternating square colourings

Finite reflected configurations and their exact source restriction.  This
module does not state maximal entropy, a full limit, Bernoullicity or O1.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.AlternatingBoundaryCount

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy

noncomputable section

private lemma reflectedIndex_eq_mem {m : ℕ} {x : ℤ} (hm : 0 < m)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ (m : ℤ)) : reflectedIndex (m : ℤ) x = x := by
  rcases lt_or_eq_of_le hx₁ with hx | rfl
  · simp [reflectedIndex, Int.ediv_eq_zero_of_lt hx₀ hx, Int.emod_eq_of_lt hx₀ hx]
  · simp [reflectedIndex, Int.ediv_self (ne_of_gt (by exact_mod_cast hm : (0 : ℤ) < m))]

lemma singleBoxReflectedHeight_eq_on_rectangle (m : ℕ) (hm : 0 < m)
    (h : BoxHeight m) {a b : ℤ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ (m : ℤ))
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ (m : ℤ)) :
    singleBoxReflectedHeight m h (a, b) = boxHeightExtension m h a b := by
  unfold singleBoxReflectedHeight reflectedBoxHeight
  rw [reflectedIndex_eq_mem hm ha₀ ha₁, reflectedIndex_eq_mem hm hb₀ hb₁]

lemma reflectedHeight_color_of_box (m : ℕ) (hm : 0 < m)
    (c : BoxColoring m) (v : RaySpinkaFiniteRectangles.Rectangle (m : ℤ) (m : ℤ)) :
    (((boxColoringHeightEquiv m c).2.1 v : ℤ) : ZMod 3) +
      (boxColoringHeightEquiv m c).1 = c.1 v := by
  let E := RaySpinkaGeneralHeight.anchoredHeightColoringEquiv_of_isFiniteSimplyConnected
    (RaySpinkaFiniteRectangles.rectangle_isFiniteSimplyConnected
      (by positivity : 0 ≤ (m : ℤ)) (by positivity : 0 ≤ (m : ℤ)) ) (boxOrigin m) 0
  have hh : E ((boxColoringHeightEquiv m c).2) = (boxColoringDecompose m c).2 := by
    exact E.apply_symm_apply (boxColoringDecompose m c).2
  change RaySpinkaGeneralHeight.heightModThree
    (RaySpinkaFiniteRectangles.Rectangle (m : ℤ) (m : ℤ)) (boxOrigin m) 0
    (boxColoringHeightEquiv m c).2 = (boxColoringDecompose m c).2 at hh
  have hh' := congrFun (congrArg Subtype.val hh) v
  have hc := (boxColoringOriginEquiv m).symm_apply_apply c
  have hv := congrFun (congrArg Subtype.val hc) v
  change (((boxColoringHeightEquiv m c).2.1 v : ℤ) : ZMod 3) +
    (boxColoringHeightEquiv m c).1 = c.1 v
  have hfirst : (((boxColoringHeightEquiv m c).2.1 v : ℤ) : ZMod 3) =
      (boxColoringDecompose m c).2.1 v := by
    exact hh'
  rw [hfirst]
  change (boxColoringDecompose m c).2.1 v + (boxColoringDecompose m c).1 = c.1 v
  rw [add_comm]
  exact hv

/-- Full proper colouring obtained by reflecting a finite box. -/
noncomputable def reflectedBoxColoring (m : ℕ) (hm : 0 < m) (c : BoxColoring m) :
    ProperColoring where
  val z := (boxColoringHeightEquiv m c).1 +
    ((singleBoxReflectedHeight m (boxColoringHeightEquiv m c).2 z : ℤ) : ZMod 3)
  property := by
    rw [isProperColoring_iff_adjacent]
    intro z w hzw
    have hh := (isHeight_iff_oneLipschitz _).mpr
      (singleBoxReflectedHeight_oneLipschitz m hm (boxColoringHeightEquiv m c).2)
    have he := (isHeight_iff_adjacent _).mp hh z w hzw
    intro heq
    have hd : ((singleBoxReflectedHeight m (boxColoringHeightEquiv m c).2 z : ℤ) :
        ZMod 3) = (singleBoxReflectedHeight m (boxColoringHeightEquiv m c).2 w : ℤ) := by
      exact add_left_cancel heq
    apply cast_ne_zero_of_abs_one he
    simp only [Int.cast_sub, hd, sub_self]

lemma reflectedBoxColoring_restrict (m : ℕ) (hm : 0 < m) (c : BoxColoring m)
    (v : RaySpinkaFiniteRectangles.Rectangle (m : ℤ) (m : ℤ)) :
    (reflectedBoxColoring m hm c).1 v =
      (boxColoringHeightEquiv m c).1 +
        ((boxHeightExtension m (boxColoringHeightEquiv m c).2 v.1.1 v.1.2 : ℤ) : ZMod 3) := by
  rcases v with ⟨⟨a, b⟩, hv⟩
  simp only [RaySpinkaFiniteRectangles.Rectangle, Set.mem_Icc, Prod.le_def] at hv
  change (boxColoringHeightEquiv m c).1 +
    ((singleBoxReflectedHeight m (boxColoringHeightEquiv m c).2 (a, b) : ℤ) : ZMod 3) = _
  rw [singleBoxReflectedHeight_eq_on_rectangle m hm _ (by omega) (by omega) (by omega) (by omega)]

lemma continuous_reflectedBoxColoring (m : ℕ) (hm : 0 < m) :
    Continuous (reflectedBoxColoring m hm) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro z
  exact continuous_of_discreteTopology

lemma reflectedBoxColoring_horizontal_period (m : ℕ) (hm : 0 < m) (c : BoxColoring m)
    (x y : ℤ) :
    (reflectedBoxColoring m hm c).1 (x + 2 * (m : ℤ), y) =
      (reflectedBoxColoring m hm c).1 (x, y) := by
  change (boxColoringHeightEquiv m c).1 +
    ((singleBoxReflectedHeight m (boxColoringHeightEquiv m c).2 (x + 2 * (m : ℤ), y) : ℤ) : ZMod 3) =
      (boxColoringHeightEquiv m c).1 +
    ((singleBoxReflectedHeight m (boxColoringHeightEquiv m c).2 (x, y) : ℤ) : ZMod 3)
  rw [singleBoxReflectedHeight_horizontal_period m hm]

lemma reflectedBoxColoring_vertical_period (m : ℕ) (hm : 0 < m) (c : BoxColoring m)
    (x y : ℤ) :
    (reflectedBoxColoring m hm c).1 (x, y + 2 * (m : ℤ)) =
      (reflectedBoxColoring m hm c).1 (x, y) := by
  change (boxColoringHeightEquiv m c).1 +
    ((singleBoxReflectedHeight m (boxColoringHeightEquiv m c).2 (x, y + 2 * (m : ℤ)) : ℤ) : ZMod 3) =
      (boxColoringHeightEquiv m c).1 +
    ((singleBoxReflectedHeight m (boxColoringHeightEquiv m c).2 (x, y) : ℤ) : ZMod 3)
  rw [singleBoxReflectedHeight_vertical_period m hm]

/-- Integer representative of a phase point. -/
def phasePoint {m : ℕ} (z : Vertex m) : ℤ × ℤ := (z.1.val, z.2.val)

/-- The independent phase/source PMF, before taking its probability measure. -/
noncomputable def reflectedAlternatingPMF (m : ℕ) (hm : 0 < m) [NeZero (2 * m)] :
    PMF ProperColoring :=
  (extendedColoringLaw (positiveSquare m)).bind fun c =>
    (PMF.uniformOfFintype (Vertex (2 * m))).map fun z =>
      nativeColorTranslate (phasePoint z) (reflectedBoxColoring m hm (boxRestriction m c))

/-- The reflected alternating source with independent uniform translation phase. -/
noncomputable def reflectedAlternatingLaw (m : ℕ) (hm : 0 < m) :
    ProbabilityMeasure ProperColoring := by
  let _ : NeZero (2 * m) := ⟨by omega⟩
  exact ⟨(reflectedAlternatingPMF m hm).toMeasure, inferInstance⟩

/-- Translate a finite phase by a lattice vector. -/
def phaseTranslate {m : ℕ} (z : Lattice) (p : Vertex m) : Vertex m :=
  (p.1 + z.1, p.2 + z.2)

/-- Translation as an additive equivalence on the phase torus. -/
def phaseTranslateEquiv {m : ℕ} (z : Lattice) : Vertex m ≃ Vertex m where
  toFun := phaseTranslate z
  invFun := phaseTranslate (-z)
  left_inv p := by
    rcases p with ⟨a, b⟩
    simp [phaseTranslate, add_assoc]
  right_inv p := by
    rcases p with ⟨a, b⟩
    simp [phaseTranslate, add_assoc]

private lemma uniformOfFintype_map_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply]
  conv_lhs => rw [← e.apply_symm_apply b]
  simp only [Equiv.apply_eq_iff_eq, PMF.uniformOfFintype_apply]
  rw [tsum_ite_eq' (e.symm b)]
  rw [Fintype.card_congr e]

private lemma nativeColorTranslate_add (z w : Lattice) (c : ProperColoring) :
    nativeColorTranslate z (nativeColorTranslate w c) = nativeColorTranslate (z + w) c := by
  apply Subtype.ext
  funext v
  exact congrArg c.1 (by abel)

lemma reflectedTranslate_phase_modEq (m : ℕ) [NeZero (2 * m)] (z : Lattice)
    (p : Vertex (2 * m)) :
    (z.1 + (phasePoint p).1) ≡ (phasePoint (phaseTranslate z p)).1 [ZMOD (2 * m : ℤ)] ∧
      (z.2 + (phasePoint p).2) ≡ (phasePoint (phaseTranslate z p)).2 [ZMOD (2 * m : ℤ)] := by
  constructor <;>
    apply (ZMod.intCast_eq_intCast_iff _ _ (2 * m)).mp <;>
    simp [phasePoint, phaseTranslate, Int.cast_add] <;> ring

lemma reflectedTranslate_of_modEq (m : ℕ) (hm : 0 < m) (c : BoxColoring m)
    (a b : Lattice) (hx : a.1 ≡ b.1 [ZMOD (2 * m : ℤ)])
    (hy : a.2 ≡ b.2 [ZMOD (2 * m : ℤ)]) :
    nativeColorTranslate a (reflectedBoxColoring m hm c) =
      nativeColorTranslate b (reflectedBoxColoring m hm c) := by
  obtain ⟨kx, hkx⟩ := Int.modEq_iff_dvd.mp hx
  obtain ⟨ky, hky⟩ := Int.modEq_iff_dvd.mp hy
  have hp : Function.Periodic (reflectedBoxColoring m hm c).1
      ((-kx) • ((2 * m : ℤ), 0)) := by
    apply Function.Periodic.zsmul
    rintro ⟨x, y⟩
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using
      reflectedBoxColoring_horizontal_period m hm c x y
  have hq : Function.Periodic (reflectedBoxColoring m hm c).1
      ((-ky) • (0, (2 * m : ℤ))) := by
    apply Function.Periodic.zsmul
    rintro ⟨x, y⟩
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using
      reflectedBoxColoring_vertical_period m hm c x y
  apply Subtype.ext
  funext v
  change (reflectedBoxColoring m hm c).1 (v + a) = (reflectedBoxColoring m hm c).1 (v + b)
  rw [show v + a = (v + b) + (-ky) • (0, (2 * m : ℤ)) + (-kx) • ((2 * m : ℤ), 0) by
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add,
        Prod.smul_mk, zsmul_eq_mul] <;>
      push_cast at hkx hky ⊢ <;> linarith]
  exact (hp _).trans (hq _)

lemma reflectedAlternatingPMF_map_nativeColorTranslate (m : ℕ) (hm : 0 < m)
    [NeZero (2 * m)] (z : Lattice) :
    (reflectedAlternatingPMF m hm).map (nativeColorTranslate z) =
      reflectedAlternatingPMF m hm := by
  rw [show reflectedAlternatingPMF m hm =
    (extendedColoringLaw (positiveSquare m)).bind (fun c =>
      (PMF.uniformOfFintype (Vertex (2 * m))).map (fun p =>
        nativeColorTranslate (phasePoint p) (reflectedBoxColoring m hm (boxRestriction m c)))) from rfl]
  rw [PMF.map_bind]
  apply congrArg (fun q => (extendedColoringLaw (positiveSquare m)).bind q)
  funext c
  rw [PMF.map_comp]
  have he : (PMF.uniformOfFintype (Vertex (2 * m))).map (phaseTranslateEquiv (m := 2 * m) z) =
      PMF.uniformOfFintype (Vertex (2 * m)) :=
    uniformOfFintype_map_equiv (phaseTranslateEquiv (m := 2 * m) z)
  rw [show nativeColorTranslate z ∘ (fun p => nativeColorTranslate (phasePoint p)
      (reflectedBoxColoring m hm (boxRestriction m c))) =
      (fun p => nativeColorTranslate (phasePoint (phaseTranslate z p))
      (reflectedBoxColoring m hm (boxRestriction m c))) by
    funext p
    simp only [Function.comp_apply]
    rw [nativeColorTranslate_add]
    exact reflectedTranslate_of_modEq m hm (boxRestriction m c) _ _
      (reflectedTranslate_phase_modEq m z p).1 (reflectedTranslate_phase_modEq m z p).2]
  change (PMF.uniformOfFintype (Vertex (2 * m))).map
    ((fun p => nativeColorTranslate (phasePoint p)
      (reflectedBoxColoring m hm (boxRestriction m c))) ∘ phaseTranslate z) = _
  rw [← PMF.map_comp, show phaseTranslate z = phaseTranslateEquiv z from rfl, he]

/-- Exact native stationarity of the reflected independent-phase law. -/
theorem measurePreserving_nativeColorTranslate_reflectedAlternatingLaw
    (m : ℕ) (hm : 0 < m) (z : Lattice) :
    MeasurePreserving (nativeColorTranslate z)
      (reflectedAlternatingLaw m hm : Measure ProperColoring)
      (reflectedAlternatingLaw m hm : Measure ProperColoring) := by
  let _ : NeZero (2 * m) := ⟨by omega⟩
  refine ⟨measurable_nativeColorTranslate z, ?_⟩
  change Measure.map (nativeColorTranslate z) (reflectedAlternatingPMF m hm).toMeasure = _
  rw [PMF.toMeasure_map _ _ (measurable_nativeColorTranslate z)]
  exact congrArg PMF.toMeasure (reflectedAlternatingPMF_map_nativeColorTranslate m hm z)

end
end SquareIce.RaySpinka.AlternatingBoundaryCount
