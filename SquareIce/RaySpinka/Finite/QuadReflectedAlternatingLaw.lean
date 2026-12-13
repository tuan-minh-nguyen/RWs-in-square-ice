import Mathlib.GroupTheory.SpecificGroups.KleinFour
import SquareIce.RaySpinka.Finite.ReflectedAlternatingLaw

set_option warningAsError true
set_option autoImplicit false

/-!
# Four-independent-source reflected alternating laws

The one-source reflected law reuses one square in all four cells of its
fundamental period. This module uses one independent exact
alternating-boundary source in each of the four parity cells. The common
integer boundary values, not just their residues modulo three, glue the heights.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.QuadReflectedAlternating

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.ConditionalFiber

noncomputable section

local instance quadPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- One named discrete measurable structure, kept local to this module. -/
local instance (priority := 1000) quadFiniteColoringMeasurableSpace
    {V : Type*} [Fintype V] (M : FiniteColoringModel V) :
    MeasurableSpace (Coloring M) := ⊤

/-- The two parities in each coordinate index the four independent sources. -/
abbrev QuadCell := ZMod 2 × ZMod 2

/-- The exact finite alternating-boundary source. -/
abbrev AlternatingSource (m : ℕ) :=
  Coloring (squareLatticeModel (positiveSquare m) 0 1)

/-- Four independent exact sources, one for each parity cell. -/
abbrev QuadSources (m : ℕ) := QuadCell → AlternatingSource m

/-- The parity cell of a pair of integer square indices. -/
def quadCellAt (i j : ℤ) : QuadCell := (i, j)

@[simp] lemma quadCellAt_add_two_right (i j : ℤ) :
    quadCellAt (i + 2) j = quadCellAt i j := by
  simp [quadCellAt, Int.cast_add, show (2 : ZMod 2) = 0 by decide]

@[simp] lemma quadCellAt_add_two_left (i j : ℤ) :
    quadCellAt i (j + 2) = quadCellAt i j := by
  simp [quadCellAt, Int.cast_add, show (2 : ZMod 2) = 0 by decide]

lemma positiveSquare_mem_internalBoundary_of_boundary {m : ℕ} (v : positiveSquare m)
    (hv : v.1.1 = 0 ∨ v.1.1 = (m : ℤ) ∨ v.1.2 = 0 ∨ v.1.2 = (m : ℤ)) :
    v ∈ internalBoundary (positiveSquare m) := by
  have hb := mem_positiveSquare.mp v.2
  rw [mem_internalBoundary]
  rcases hv with hx | hx | hy | hy
  · exact Or.inr (Or.inr (Or.inl (by
      simp only [west, mem_positiveSquare] at ⊢
      omega)))
  · exact Or.inl (by
      simp only [east, mem_positiveSquare] at ⊢
      omega)
  · exact Or.inr (Or.inr (Or.inr (by
      simp only [south, mem_positiveSquare] at ⊢
      omega)))
  · exact Or.inr (Or.inl (by
      simp only [north, mem_positiveSquare] at ⊢
      omega))

lemma positiveSquare_origin_mem_internalBoundary (m : ℕ) :
    (⟨(0, 0), mem_positiveSquare.mpr ⟨by simp, by simp⟩⟩ : positiveSquare m) ∈
      internalBoundary (positiveSquare m) := by
  apply positiveSquare_mem_internalBoundary_of_boundary
  exact Or.inl rfl

/-- Exact anchored integer height attached to an alternating source. -/
noncomputable def sourceBoxHeight (m : ℕ) (c : AlternatingSource m) : BoxHeight m := by
  let h := (FiniteAlternating.heightColorEquiv (positiveSquare m)
    (finiteSimplyConnected_positiveSquare m)).symm c
  refine ⟨fun v => h.1 ((positiveSquareBoxEquiv m).symm v), ?_, ?_⟩
  · intro v w hvw
    exact h.2.1 _ _ hvw
  · change h.1 ⟨(0, 0), _⟩ = 0
    rw [h.2.2 _ (positiveSquare_origin_mem_internalBoundary m)]
    simp [FiniteAlternating.parityHeight, EvenVertex]

lemma sourceBoxHeight_boundary (m : ℕ) (c : AlternatingSource m)
    (v : RaySpinkaFiniteRectangles.Rectangle (m : ℤ) (m : ℤ))
    (hv : v.1.1 = 0 ∨ v.1.1 = (m : ℤ) ∨ v.1.2 = 0 ∨ v.1.2 = (m : ℤ)) :
    (sourceBoxHeight m c).1 v = FiniteAlternating.parityHeight v.1 := by
  let h := (FiniteAlternating.heightColorEquiv (positiveSquare m)
    (finiteSimplyConnected_positiveSquare m)).symm c
  change h.1 ((positiveSquareBoxEquiv m).symm v) = _
  exact h.2.2 _ (positiveSquare_mem_internalBoundary_of_boundary _ hv)

/-- Modulo three, the exact height returns the original source colouring. -/
lemma sourceBoxHeight_color (m : ℕ) (c : AlternatingSource m)
    (v : RaySpinkaFiniteRectangles.Rectangle (m : ℤ) (m : ℤ)) :
    ((sourceBoxHeight m c).1 v : ZMod 3) = (alternatingColoringToBox m c).1 v := by
  let E := FiniteAlternating.heightColorEquiv (positiveSquare m)
    (finiteSimplyConnected_positiveSquare m)
  have hc := congrFun (congrArg Subtype.val (E.apply_symm_apply c))
    ((positiveSquareBoxEquiv m).symm v)
  exact hc

/-- Reflected height assembled from four independent exact source heights. -/
noncomputable def quadReflectedHeight (m : ℕ) (f : QuadSources m) : ℤ × ℤ → ℤ :=
  reflectedBoxHeight (m : ℤ) (fun i j a b =>
    boxHeightExtension m (sourceBoxHeight m (f (quadCellAt i j))) a b)

lemma quadReflectedHeight_oneLipschitz (m : ℕ) (hm : 0 < m) (f : QuadSources m) :
    OneLipschitz (quadReflectedHeight m f) := by
  apply reflectedBoxHeight_oneLipschitz (by exact_mod_cast hm)
  · intro i j a b ha₀ ha₁ hb₀ hb₁
    exact boxHeightExtension_horizontal m _ a b ha₀ ha₁ hb₀ hb₁
  · intro i j a b ha₀ ha₁ hb₀ hb₁
    exact boxHeightExtension_vertical m _ a b ha₀ ha₁ hb₀ hb₁
  · intro i j a b ha₀ ha₁ hb₀ hb₁ hb
    rw [boxHeightExtension_apply m _ ha₀ ha₁ hb₀ hb₁,
      boxHeightExtension_apply m _ ha₀ ha₁ hb₀ hb₁]
    exact (sourceBoxHeight_boundary m _ _ hb).trans
      (sourceBoxHeight_boundary m _ _ hb).symm

/-- Full proper colouring made from the four-source reflected height. -/
noncomputable def quadReflectedColoring (m : ℕ) (hm : 0 < m) (f : QuadSources m) :
    ProperColoring where
  val z := ((quadReflectedHeight m f z : ℤ) : ZMod 3)
  property := by
    rw [isProperColoring_iff_adjacent]
    intro z w hzw
    have hh := (isHeight_iff_oneLipschitz _).mpr (quadReflectedHeight_oneLipschitz m hm f)
    have he := (isHeight_iff_adjacent _).mp hh z w hzw
    intro heq
    exact cast_ne_zero_of_abs_one he (by simp only [Int.cast_sub, heq, sub_self])

lemma quadReflectedHeight_horizontal_period (m : ℕ) (hm : 0 < m)
    (f : QuadSources m) (x y : ℤ) :
    quadReflectedHeight m f (x + 2 * (m : ℤ), y) = quadReflectedHeight m f (x, y) := by
  apply reflectedBoxHeight_horizontal_period (by exact_mod_cast hm) _ 1
  intro i j a b
  rw [show i + 2 * (1 : ℤ) = i + 2 by ring, quadCellAt_add_two_right]

lemma quadReflectedHeight_vertical_period (m : ℕ) (hm : 0 < m)
    (f : QuadSources m) (x y : ℤ) :
    quadReflectedHeight m f (x, y + 2 * (m : ℤ)) = quadReflectedHeight m f (x, y) := by
  apply reflectedBoxHeight_vertical_period (by exact_mod_cast hm) _ 1
  intro i j a b
  rw [show j + 2 * (1 : ℤ) = j + 2 by ring, quadCellAt_add_two_left]

lemma quadReflectedColoring_horizontal_period (m : ℕ) (hm : 0 < m)
    (f : QuadSources m) (x y : ℤ) :
    (quadReflectedColoring m hm f).1 (x + 2 * (m : ℤ), y) =
      (quadReflectedColoring m hm f).1 (x, y) := by
  change (((quadReflectedHeight m f (x + 2 * (m : ℤ), y) : ℤ) : ZMod 3)) =
    (((quadReflectedHeight m f (x, y) : ℤ) : ZMod 3))
  rw [quadReflectedHeight_horizontal_period m hm]

lemma quadReflectedColoring_vertical_period (m : ℕ) (hm : 0 < m)
    (f : QuadSources m) (x y : ℤ) :
    (quadReflectedColoring m hm f).1 (x, y + 2 * (m : ℤ)) =
      (quadReflectedColoring m hm f).1 (x, y) := by
  change (((quadReflectedHeight m f (x, y + 2 * (m : ℤ)) : ℤ) : ZMod 3)) =
    (((quadReflectedHeight m f (x, y) : ℤ) : ZMod 3))
  rw [quadReflectedHeight_vertical_period m hm]


/-- Integer cell index associated to a binary parity. -/
def quadSourceIndex (s : ZMod 2) : ℤ := if s = 0 then 0 else 1

/-- Position in the original reflected array recovering an interior source coordinate. -/
def quadSourcePosition (s : ZMod 2) (m : ℕ) (a : ℤ) : ℤ :=
  reflectedBoxPosition (m : ℤ) (quadSourceIndex s) a

lemma quadCellAt_quadSourceIndex (s t : ZMod 2) :
    quadCellAt (quadSourceIndex s) (quadSourceIndex t) = (s, t) := by
  fin_cases s <;> fin_cases t <;> decide

lemma quadReflectedColoring_sourcePosition (m : ℕ) (hm : 0 < m)
    (f : QuadSources m) (cell : QuadCell) {a b : ℤ}
    (ha₀ : 0 < a) (ha₁ : a < (m : ℤ)) (hb₀ : 0 < b) (hb₁ : b < (m : ℤ)) :
    (quadReflectedColoring m hm f).1
      (quadSourcePosition cell.1 m a, quadSourcePosition cell.2 m b) =
        (f cell).1 ⟨(a, b), mem_positiveSquare.mpr
          ⟨⟨ha₀.le, ha₁.le⟩, hb₀.le, hb₁.le⟩⟩ := by
  change (((quadReflectedHeight m f
    (quadSourcePosition cell.1 m a, quadSourcePosition cell.2 m b) : ℤ) : ZMod 3)) = _
  unfold quadReflectedHeight quadSourcePosition
  rw [reflectedBoxHeight_at_interior (show 0 < (m : ℤ) by exact_mod_cast hm) _
    (quadSourceIndex cell.1) (quadSourceIndex cell.2) ha₀ ha₁ hb₀ hb₁]
  rw [quadCellAt_quadSourceIndex]
  rw [boxHeightExtension_apply m _ ha₀.le ha₁.le hb₀.le hb₁.le]
  exact sourceBoxHeight_color m _ _

lemma quadReflectedColoring_apply_of_modEq (m : ℕ) (hm : 0 < m)
    (f : QuadSources m) (a b : Lattice)
    (hx : a.1 ≡ b.1 [ZMOD (2 * (m : ℤ))])
    (hy : a.2 ≡ b.2 [ZMOD (2 * (m : ℤ))]) :
    (quadReflectedColoring m hm f).1 a = (quadReflectedColoring m hm f).1 b := by
  obtain ⟨kx, hkx⟩ := Int.modEq_iff_dvd.mp hx
  obtain ⟨ky, hky⟩ := Int.modEq_iff_dvd.mp hy
  have hp : Function.Periodic (quadReflectedColoring m hm f).1
      ((-kx) • ((2 * m : ℤ), 0)) := by
    apply Function.Periodic.zsmul
    rintro ⟨x, y⟩
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using
      quadReflectedColoring_horizontal_period m hm f x y
  have hq : Function.Periodic (quadReflectedColoring m hm f).1
      ((-ky) • (0, (2 * m : ℤ))) := by
    apply Function.Periodic.zsmul
    rintro ⟨x, y⟩
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using
      quadReflectedColoring_vertical_period m hm f x y
  rw [show a = b + (-ky) • (0, (2 * m : ℤ)) + (-kx) • ((2 * m : ℤ), 0) by
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add,
        Prod.smul_mk, zsmul_eq_mul] <;>
      push_cast at hkx hky ⊢ <;> linarith]
  exact (hp _).trans (hq _)

lemma quadReflectedTranslate_of_modEq (m : ℕ) (hm : 0 < m)
    (f : QuadSources m) (a b : Lattice)
    (hx : a.1 ≡ b.1 [ZMOD (2 * (m : ℤ))])
    (hy : a.2 ≡ b.2 [ZMOD (2 * (m : ℤ))]) :
    nativeColorTranslate a (quadReflectedColoring m hm f) =
      nativeColorTranslate b (quadReflectedColoring m hm f) := by
  apply Subtype.ext
  funext v
  exact quadReflectedColoring_apply_of_modEq m hm f
    (v + a) (v + b) (hx.add_left v.1) (hy.add_left v.2)

lemma quadSources_injective_of_coloring_eq (m : ℕ) (hm : 0 < m)
    {f g : QuadSources m}
    (h : quadReflectedColoring m hm f = quadReflectedColoring m hm g) : f = g := by
  funext cell
  apply Subtype.ext
  funext v
  by_cases hv : v ∈ internalBoundary (positiveSquare m)
  · exact ((f cell).2.2 v hv).trans ((g cell).2.2 v hv).symm
  · simp only [mem_internalBoundary, not_or, not_not] at hv
    rcases hv with ⟨he, hn, hw, hs⟩
    have he' := mem_positiveSquare.mp he
    have hn' := mem_positiveSquare.mp hn
    have hw' := mem_positiveSquare.mp hw
    have hs' := mem_positiveSquare.mp hs
    simp only [east] at he'
    simp only [north] at hn'
    simp only [west] at hw'
    simp only [south] at hs'
    have hvpos : 0 < v.1.1 ∧ v.1.1 < (m : ℤ) ∧ 0 < v.1.2 ∧ v.1.2 < (m : ℤ) := by
      rcases v with ⟨⟨x, y⟩, hv⟩
      simp only at he' hn' hw' hs' ⊢
      omega
    have hfg := congrArg (fun C : ProperColoring => C.1
      (quadSourcePosition cell.1 m v.1.1, quadSourcePosition cell.2 m v.1.2)) h
    rw [quadReflectedColoring_sourcePosition m hm f cell hvpos.1 hvpos.2.1
      hvpos.2.2.1 hvpos.2.2.2,
      quadReflectedColoring_sourcePosition m hm g cell hvpos.1 hvpos.2.1
      hvpos.2.2.1 hvpos.2.2.2] at hfg
    exact hfg

/-- A full-period box after any fixed phase determines all four sources. -/
lemma quadSources_injective_fullPeriodBox (m : ℕ) (hm : 0 < m)
    (p : Vertex (2 * m)) (f g : QuadSources m)
    (h : boxRestriction (2 * m - 1)
        (nativeColorTranslate (phasePoint p) (quadReflectedColoring m hm f)) =
      boxRestriction (2 * m - 1)
        (nativeColorTranslate (phasePoint p) (quadReflectedColoring m hm g))) : f = g := by
  apply quadSources_injective_of_coloring_eq m hm
  apply Subtype.ext
  funext z
  let v : Lattice := ((z.1 - (phasePoint p).1) % (2 * (m : ℤ)),
    (z.2 - (phasePoint p).2) % (2 * (m : ℤ)))
  have hN : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
  have hvx₀ : 0 ≤ v.1 := Int.emod_nonneg _ (by positivity)
  have hvx₁ : v.1 < 2 * (m : ℤ) := Int.emod_lt_of_pos _ (by positivity)
  have hvy₀ : 0 ≤ v.2 := Int.emod_nonneg _ (by positivity)
  have hvy₁ : v.2 < 2 * (m : ℤ) := Int.emod_lt_of_pos _ (by positivity)
  let vr : RaySpinkaFiniteRectangles.Rectangle ((2 * m - 1 : ℕ) : ℤ)
      ((2 * m - 1 : ℕ) : ℤ) :=
    ⟨v, by
      simp only [RaySpinkaFiniteRectangles.Rectangle, Set.mem_Icc, Prod.le_def]
      exact ⟨⟨hvx₀, hvy₀⟩, by omega, by omega⟩⟩
  have hpoint := congrArg (fun d : BoxColoring (2 * m - 1) => d.1 vr) h
  change (quadReflectedColoring m hm f).1 (v + phasePoint p) =
    (quadReflectedColoring m hm g).1 (v + phasePoint p) at hpoint
  have hx : (v + phasePoint p).1 ≡ z.1 [ZMOD (2 * (m : ℤ))] := by
    have hq := (Int.mod_modEq (z.1 - (phasePoint p).1) (2 * (m : ℤ))).add_right
      (phasePoint p).1
    change (z.1 - (phasePoint p).1) % (2 * (m : ℤ)) + (phasePoint p).1 ≡
      z.1 [ZMOD (2 * (m : ℤ))]
    simpa only [sub_add_cancel] using hq
  have hy : (v + phasePoint p).2 ≡ z.2 [ZMOD (2 * (m : ℤ))] := by
    have hq := (Int.mod_modEq (z.2 - (phasePoint p).2) (2 * (m : ℤ))).add_right
      (phasePoint p).2
    change (z.2 - (phasePoint p).2) % (2 * (m : ℤ)) + (phasePoint p).2 ≡
      z.2 [ZMOD (2 * (m : ℤ))]
    simpa only [sub_add_cancel] using hq
  exact ((quadReflectedColoring_apply_of_modEq m hm f z (v + phasePoint p)
    hx.symm hy.symm).trans hpoint).trans
    (quadReflectedColoring_apply_of_modEq m hm g (v + phasePoint p) z hx hy)


private lemma quadUniformOfFintype_map_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply]
  conv_lhs => rw [← e.apply_symm_apply b]
  simp only [Equiv.apply_eq_iff_eq, PMF.uniformOfFintype_apply]
  rw [tsum_ite_eq' (e.symm b)]
  rw [Fintype.card_congr e]

private lemma quadNativeColorTranslate_add (z w : Lattice) (c : ProperColoring) :
    nativeColorTranslate z (nativeColorTranslate w c) = nativeColorTranslate (z + w) c := by
  apply Subtype.ext
  funext v
  exact congrArg c.1 (by abel)

/-- Nonemptiness of the exact finite source, kept local to this module. -/
local instance quadAlternatingSourceNonempty (m : ℕ) : Nonempty (AlternatingSource m) :=
  squareLatticeColoringNonempty (positiveSquare m) (by decide)

/-- Uniform law on four independent exact alternating sources. -/
noncomputable def quadUniformSource (m : ℕ) : ProbabilityMeasure (QuadSources m) :=
  ⟨(PMF.uniformOfFintype (QuadSources m)).toMeasure, inferInstance⟩

/-- Uniform phase on the exact `2*m` lattice torus. -/
noncomputable def quadUniformPhase (m : ℕ) (hm : 0 < m) :
    ProbabilityMeasure (Vertex (2 * m)) := by
  let _ : NeZero (2 * m) := ⟨by omega⟩
  exact ⟨(PMF.uniformOfFintype (Vertex (2 * m))).toMeasure, inferInstance⟩

/-- Four-source reflected colouring together with its independent random phase. -/
noncomputable def quadPhaseMap (m : ℕ) (hm : 0 < m)
    (x : QuadSources m × Vertex (2 * m)) : ProperColoring :=
  nativeColorTranslate (phasePoint x.2) (quadReflectedColoring m hm x.1)

lemma measurable_quadPhaseMap (m : ℕ) (hm : 0 < m) :
    Measurable (quadPhaseMap m hm) := by
  let _ : NeZero (2 * m) := ⟨by omega⟩
  exact measurable_of_finite _

/-- Stationary random-phase law of four independent alternating sources. -/
noncomputable def quadReflectedAlternatingLaw (m : ℕ) (hm : 0 < m) :
    ProbabilityMeasure ProperColoring := by
  let _ : NeZero (2 * m) := ⟨by omega⟩
  exact ((quadUniformSource m).prod (quadUniformPhase m hm)).map
    (measurable_quadPhaseMap m hm).aemeasurable

/-- The phase action translates the four-source law without changing it. -/
private lemma quadPhase_map_translate (m : ℕ) (_hm : 0 < m) [NeZero (2 * m)]
    (z : Lattice) :
    Measure.map (Prod.map id (phaseTranslateEquiv (m := 2 * m) z))
      (((PMF.uniformOfFintype (QuadSources m)).toMeasure).prod
        (PMF.uniformOfFintype (Vertex (2 * m))).toMeasure) =
      ((PMF.uniformOfFintype (QuadSources m)).toMeasure.prod
        (PMF.uniformOfFintype (Vertex (2 * m))).toMeasure) := by
  have hphasePMF : (PMF.uniformOfFintype (Vertex (2 * m))).map
      (phaseTranslateEquiv (m := 2 * m) z) = PMF.uniformOfFintype (Vertex (2 * m)) :=
    quadUniformOfFintype_map_equiv (phaseTranslateEquiv (m := 2 * m) z)
  have hphase : Measure.map (phaseTranslateEquiv (m := 2 * m) z)
      (PMF.uniformOfFintype (Vertex (2 * m))).toMeasure =
      (PMF.uniformOfFintype (Vertex (2 * m))).toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_of_finite _), hphasePMF]
  rw [← MeasureTheory.Measure.map_prod_map _ _ measurable_id (measurable_of_finite _),
    Measure.map_id, hphase]

/-- Exact native stationarity of the four-source independent reflected law. -/
theorem measurePreserving_nativeColorTranslate_quadReflectedAlternatingLaw
    (m : ℕ) (hm : 0 < m) (z : Lattice) :
    MeasurePreserving (nativeColorTranslate z)
      (quadReflectedAlternatingLaw m hm : Measure ProperColoring)
      (quadReflectedAlternatingLaw m hm : Measure ProperColoring) := by
  let _ : NeZero (2 * m) := ⟨by omega⟩
  refine ⟨measurable_nativeColorTranslate z, ?_⟩
  let P := ((PMF.uniformOfFintype (QuadSources m)).toMeasure.prod
    (PMF.uniformOfFintype (Vertex (2 * m))).toMeasure)
  change Measure.map (nativeColorTranslate z) (Measure.map (quadPhaseMap m hm) P) =
    Measure.map (quadPhaseMap m hm) P
  rw [Measure.map_map (measurable_nativeColorTranslate z) (measurable_quadPhaseMap m hm)]
  have hfun : (nativeColorTranslate z) ∘ (quadPhaseMap m hm) =
      (quadPhaseMap m hm) ∘ Prod.map id (phaseTranslateEquiv (m := 2 * m) z) := by
    funext x
    rcases x with ⟨f, p⟩
    simp only [Function.comp_apply, quadPhaseMap, Prod.map_apply, id_eq]
    rw [quadNativeColorTranslate_add]
    exact quadReflectedTranslate_of_modEq m hm f _ _
      (reflectedTranslate_phase_modEq m z p).1 (reflectedTranslate_phase_modEq m z p).2
  rw [hfun, ← Measure.map_map (measurable_quadPhaseMap m hm)
    (measurable_id.prodMap (measurable_of_finite _)), quadPhase_map_translate m hm z]

/-- The exact full-period box observation as a map of the uniform product. -/
noncomputable def quadFullPeriodBoxMap (m : ℕ) (hm : 0 < m)
    (x : QuadSources m × Vertex (2 * m)) : BoxColoring (2 * m - 1) :=
  boxRestriction (2 * m - 1) (quadPhaseMap m hm x)

lemma measurable_quadFullPeriodBoxMap (m : ℕ) (hm : 0 < m) :
    Measurable (quadFullPeriodBoxMap m hm) := by
  let _ : NeZero (2 * m) := ⟨by omega⟩
  exact measurable_of_finite _

lemma boxLaw_quadReflectedAlternatingLaw_fullPeriod (m : ℕ) (hm : 0 < m) [NeZero (2 * m)] :
    (boxLaw (quadReflectedAlternatingLaw m hm) (2 * m - 1) :
      Measure (BoxColoring (2 * m - 1))) =
    Measure.map (quadFullPeriodBoxMap m hm)
      ((PMF.uniformOfFintype (QuadSources m)).toMeasure.prod
        (PMF.uniformOfFintype (Vertex (2 * m))).toMeasure) := by
  let _ : NeZero (2 * m) := ⟨by omega⟩
  change Measure.map (boxRestriction (2 * m - 1)) (Measure.map (quadPhaseMap m hm)
    (((PMF.uniformOfFintype (QuadSources m)).toMeasure).prod
      (PMF.uniformOfFintype (Vertex (2 * m))).toMeasure)) = _
  rw [Measure.map_map (measurable_boxRestriction _) (measurable_quadPhaseMap m hm)]
  rfl


/-- The exact source cardinality is the alternating-square cardinality. -/
lemma card_alternatingSource (m : ℕ) :
    Fintype.card (AlternatingSource m) = alternatingSquareCard m := by
  let _ : Fintype (FiniteAlternating.Height01 (positiveSquare m)) :=
    FiniteAlternating.height01Fintype _ (finiteSimplyConnected_positiveSquare m)
  unfold alternatingSquareCard
  exact (Fintype.card_congr (FiniteAlternating.heightColorEquiv (positiveSquare m)
    (finiteSimplyConnected_positiveSquare m))).symm

/-- There are exactly `alternatingSquareCard m ^ 4` independent four-source families. -/
lemma card_quadSources (m : ℕ) :
    Fintype.card (QuadSources m) = alternatingSquareCard m ^ 4 := by
  simp [QuadSources, card_alternatingSource, QuadCell]

/-- Every fixed-phase full-period fibre has at most one four-source family. -/
lemma card_quadFullPeriodBoxMap_fiber_le_one (m : ℕ) (hm : 0 < m) [NeZero (2 * m)]
    (b : BoxColoring (2 * m - 1)) (p : Vertex (2 * m)) :
    (Fintype.card {f : QuadSources m // quadFullPeriodBoxMap m hm (f, p) = b} : ℝ) ≤ 1 := by
  classical
  let F : {f : QuadSources m // quadFullPeriodBoxMap m hm (f, p) = b} → Unit := fun _ => ()
  have hF : Function.Injective F := by
    intro f g _
    apply Subtype.ext
    exact quadSources_injective_fullPeriodBox m hm p f.1 g.1 (f.2.trans g.2.symm)
  have hcard := Fintype.card_le_of_injective F hF
  exact_mod_cast hcard

/-- Every full-period atom has mass at most the reciprocal four-source count. -/
lemma measureMass_quadReflectedAlternatingLaw_fullPeriod_le
    (m : ℕ) (hm : 0 < m) [NeZero (2 * m)] (b : BoxColoring (2 * m - 1)) :
    measureMass (boxLaw (quadReflectedAlternatingLaw m hm) (2 * m - 1)) b ≤
      (1 : ℝ) / Fintype.card (QuadSources m) := by
  rw [measureMass, boxLaw_quadReflectedAlternatingLaw_fullPeriod m hm]
  exact measureReal_map_uniform_prod_le_of_card_fiber_le
    (α := QuadSources m) (β := BoxColoring (2 * m - 1)) (γ := Vertex (2 * m))
    (quadFullPeriodBoxMap m hm) (measurable_quadFullPeriodBoxMap m hm) (1 : ℝ)
    (card_quadFullPeriodBoxMap_fiber_le_one m hm) b

/-- The full-period entropy is at least the logarithm of the four-source cardinality. -/
theorem log_card_quadSources_le_probabilityEntropy_fullPeriod
    (m : ℕ) (hm : 0 < m) [NeZero (2 * m)] :
    Real.log (Fintype.card (QuadSources m)) ≤
      probabilityEntropy (boxLaw (quadReflectedAlternatingLaw m hm) (2 * m - 1)) := by
  have h := neg_log_le_probabilityEntropy_of_le
    (boxLaw (quadReflectedAlternatingLaw m hm) (2 * m - 1))
    (measureMass_quadReflectedAlternatingLaw_fullPeriod_le m hm)
  have hZ : (Fintype.card (QuadSources m) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos : 0 < Fintype.card (QuadSources m)))
  calc
    Real.log (Fintype.card (QuadSources m)) =
        -Real.log ((1 : ℝ) / Fintype.card (QuadSources m)) := by
      rw [Real.log_div one_ne_zero hZ, Real.log_one, zero_sub, neg_neg]
    _ ≤ probabilityEntropy (boxLaw (quadReflectedAlternatingLaw m hm) (2 * m - 1)) := h

/-- Exact normalization by the actual alternating-square entropy count. -/
theorem four_mul_log_alternatingSquareCard_le_probabilityEntropy_fullPeriod
    (m : ℕ) (hm : 0 < m) [NeZero (2 * m)] :
    4 * Real.log (alternatingSquareCard m) ≤
      probabilityEntropy (boxLaw (quadReflectedAlternatingLaw m hm) (2 * m - 1)) := by
  have h := log_card_quadSources_le_probabilityEntropy_fullPeriod m hm
  rw [card_quadSources] at h
  simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using h


/-- Positivity of the explicit alternating-square sides used by the density theorem. -/
lemma quadEntropySquareSide_pos (k : ℕ) : 0 < entropySquareSide k := by
  have h := two_mul_add_two_le_entropySquareSide k
  omega

/-- Four-source approximants indexed by the proved exact square-density sequence. -/
noncomputable def quadEntropyApproximant (k : ℕ) : ProbabilityMeasure ProperColoring :=
  quadReflectedAlternatingLaw (entropySquareSide k) (quadEntropySquareSide_pos k)

/-- Full-period box side for the `k`-th four-source approximant. -/
def quadEntropyBoxSide (k : ℕ) : ℕ := 2 * entropySquareSide k - 1

/-- Four independent copies of the exact alternating-square logarithmic count. -/
noncomputable def quadEntropyLower (k : ℕ) : ℝ :=
  4 * Real.log (alternatingSquareCard (entropySquareSide k))

lemma quadEntropyBoxSide_tendsto : Tendsto quadEntropyBoxSide atTop atTop := by
  apply tendsto_atTop_mono (fun k => show entropySquareSide k ≤ quadEntropyBoxSide k by
    have h := quadEntropySquareSide_pos k
    dsimp [quadEntropyBoxSide]
    omega)
  exact tendsto_entropySquareSide

/-- Exact stationarity for the approximating sequence. -/
theorem quadEntropyApproximant_stationary (k : ℕ) (z : Lattice) :
    MeasurePreserving (nativeColorTranslate z)
      (quadEntropyApproximant k : Measure ProperColoring)
      (quadEntropyApproximant k : Measure ProperColoring) := by
  exact measurePreserving_nativeColorTranslate_quadReflectedAlternatingLaw
    (entropySquareSide k) (quadEntropySquareSide_pos k) z

/-- The required `hL` inequality at the full-period box. -/
theorem quadEntropyLower_le_probabilityEntropy (k : ℕ) :
    quadEntropyLower k ≤ probabilityEntropy
      (boxLaw (quadEntropyApproximant k) (quadEntropyBoxSide k)) := by
  let _ : NeZero (2 * entropySquareSide k) := ⟨by have := quadEntropySquareSide_pos k; omega⟩
  exact four_mul_log_alternatingSquareCard_le_probabilityEntropy_fullPeriod
    (entropySquareSide k) (quadEntropySquareSide_pos k)

/-- Multiplicative conversion from period area to the exact square-density area. -/
noncomputable def quadEntropyFactor (m : ℕ) : ℝ :=
  (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2

lemma tendsto_quadEntropyFactor :
    Tendsto (fun k => quadEntropyFactor (entropySquareSide k)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun k => (1 : ℝ) / (entropySquareSide k : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_entropySquareSide
  have hr : Tendsto (fun k => ((entropySquareSide k + 1 : ℕ) : ℝ) /
      (entropySquareSide k : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    rw [add_zero] at h
    apply h.congr'
    filter_upwards with k
    have hm : (entropySquareSide k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (quadEntropySquareSide_pos k))
    push_cast
    field_simp [hm]
  have hs := hr.pow 2
  norm_num at hs
  simpa only [quadEntropyFactor, Nat.cast_add, Nat.cast_one] using hs

private lemma quad_ratio_algebra (Z M A : ℝ) (hM : M ≠ 0) (hA : A ≠ 0) :
    4 * Z / (2 * M) ^ 2 = (A / M) ^ 2 * (Z / A ^ 2) := by
  field_simp [hM, hA]
  ring

lemma quadEntropyLower_ratio (k : ℕ) :
    quadEntropyLower k / (((quadEntropyBoxSide k + 1 : ℕ) : ℝ)) ^ 2 =
      quadEntropyFactor (entropySquareSide k) *
        alternatingSquareLogDensity (entropySquareSide k) := by
  have hm := quadEntropySquareSide_pos k
  have hN : quadEntropyBoxSide k + 1 = 2 * entropySquareSide k := by
    dsimp [quadEntropyBoxSide]
    omega
  have hmR : (entropySquareSide k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hm)
  rw [hN]
  unfold quadEntropyLower quadEntropyFactor alternatingSquareLogDensity
  push_cast
  have hA : (entropySquareSide k : ℝ) + 1 ≠ 0 := by positivity
  exact quad_ratio_algebra (Real.log (alternatingSquareCard (entropySquareSide k)))
    (entropySquareSide k) ((entropySquareSide k : ℝ) + 1) hmR hA

/-- The exact finite lower package has limiting density `boxTopologicalEntropy`. -/
theorem tendsto_quadEntropyLower_ratio :
    Tendsto (fun k => quadEntropyLower k / (((quadEntropyBoxSide k + 1 : ℕ) : ℝ)) ^ 2)
      atTop (𝓝 boxTopologicalEntropy) := by
  have h := tendsto_quadEntropyFactor.mul
    tendsto_alternatingSquareLogDensity_entropySquareSide
  rw [one_mul] at h
  exact h.congr' (Filter.Eventually.of_forall (fun k => (quadEntropyLower_ratio k).symm))

/-- Every weak cluster of the four-source sequence is genuinely maximal entropy. -/
theorem exists_isMaxEntropyColoringLaw_quadEntropyApproximant_cluster :
    ∃ (μ : ProbabilityMeasure ProperColoring) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (quadEntropyApproximant ∘ φ) atTop (𝓝 μ) ∧
        IsMaxEntropyColoringLaw boxTopologicalEntropy μ := by
  obtain ⟨μ, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq quadEntropyApproximant
  refine ⟨μ, φ, hφ, hlim, isMaxEntropyColoringLaw_of_cluster hφ hlim
    quadEntropyBoxSide_tendsto quadEntropyApproximant_stationary
    quadEntropyLower_le_probabilityEntropy tendsto_quadEntropyLower_ratio⟩

/-- Under the named external maximal-entropy uniqueness input, the four-source
approximants have a genuine full maximal-entropy weak limit. -/
theorem exists_isMaxEntropyColoringLaw_and_tendsto_quadEntropyApproximant
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      IsMaxEntropyColoringLaw boxTopologicalEntropy μ ∧
        Tendsto quadEntropyApproximant atTop (𝓝 μ) := by
  exact exists_isMaxEntropyColoringLaw_and_tendsto U
    quadEntropyBoxSide_tendsto quadEntropyApproximant_stationary
    quadEntropyLower_le_probabilityEntropy tendsto_quadEntropyLower_ratio

end
end SquareIce.RaySpinka.QuadReflectedAlternating
