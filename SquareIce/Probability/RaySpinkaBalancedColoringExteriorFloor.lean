/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaNativeColoringCoupling
import SquareIce.TorusLimit.BalancedPlaneE1

/-!
# Intended balanced colourings: canonical law and the exterior disagreement floor

The independently shifted colouring of a balanced square-ice limit has anchored
native law exactly the same limit. On that intended law, every vertex colour is
uniform. Consequently any exterior coupling has disagreement probability exactly
`2/3` at a retained coordinate: exterior independence, not a special product
construction, forces this value. A rate below `2/3` requires removing the point.

This is a sharp boundary/obstruction result and an exact independent baseline,
not a positive-power local-mixing theorem.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped BigOperators ENNReal ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.M7

namespace SquareIce.RaySpinka.BalancedColoringExterior

open SquareIce.RaySpinka.LimitCoupling
open SquareIce.RaySpinka.NativeCellCovariance
open SquareIce.RaySpinka.NativeColoringCoupling

noncomputable section

/-- The intended independently shifted law of a balanced full-plane limit. -/
def balancedColoringLaw (E : E1.BalancedPlaneLimit) : ProbabilityMeasure ProperColoring :=
  shiftedColoringLaw E.law

/-- The raw three-colour field law used by `LimitCoupling.ExteriorCoupling`. -/
def rawBalancedColoringLaw (E : E1.BalancedPlaneLimit) :
    ProbabilityMeasure (Lattice → ZMod 3) :=
  (balancedColoringLaw E).map measurable_subtype_coe.aemeasurable

@[simp] theorem balancedColoringLaw_toMeasure (E : E1.BalancedPlaneLimit) :
    (balancedColoringLaw E : Measure ProperColoring) = shiftedColoringLaw E.law := rfl

@[simp] theorem rawBalancedColoringLaw_toMeasure (E : E1.BalancedPlaneLimit) :
    (rawBalancedColoringLaw E : Measure (Lattice → ZMod 3)) =
      Measure.map (Subtype.val : ProperColoring → (Lattice → ZMod 3))
        (balancedColoringLaw E : Measure ProperColoring) := rfl

/-- The canonical proper-colouring law has exactly native marginal `E.model.π`. -/
theorem map_environment_balancedColoringLaw (E : E1.BalancedPlaneLimit) :
    Measure.map environmentOfColoring (balancedColoringLaw E : Measure ProperColoring) =
      E.model.π := by
  exact congrArg ProbabilityMeasure.toMeasure
    (anchoredEnvironmentLaw_shiftedColoringLaw E.law)

/-- Every vertex colour is uniform under the intended balanced colouring. -/
theorem map_color_balancedColoringLaw (E : E1.BalancedPlaneLimit) (x : Lattice) :
    Measure.map (fun c : ProperColoring => c.1 x)
      (balancedColoringLaw E : Measure ProperColoring) = uniformShiftMeasure := by
  calc
    Measure.map (fun c : ProperColoring => c.1 x)
        (balancedColoringLaw E : Measure ProperColoring) =
      Measure.map ((fun c : ProperColoring => c.1 0) ∘ nativeColorTranslate x)
        (balancedColoringLaw E : Measure ProperColoring) := by
      congr 1
      funext c
      simp [nativeColorTranslate]
    _ = Measure.map (fun c : ProperColoring => c.1 0)
        (Measure.map (nativeColorTranslate x)
          (balancedColoringLaw E : Measure ProperColoring)) :=
      (Measure.map_map ((measurable_pi_apply 0).comp measurable_subtype_coe)
        (measurable_nativeColorTranslate x)).symm
    _ = Measure.map (fun c : ProperColoring => c.1 0)
        (balancedColoringLaw E : Measure ProperColoring) := by
      change Measure.map (fun c : ProperColoring => c.1 0)
        (Measure.map (nativeColorTranslate x)
          (shiftedColoringLaw E.law : Measure ProperColoring)) =
        Measure.map (fun c : ProperColoring => c.1 0)
          (shiftedColoringLaw E.law : Measure ProperColoring)
      rw [(measurePreserving_nativeColorTranslate_shiftedColoringLaw E.law x
        (E.model.stationary x)).map_eq]
    _ = uniformShiftMeasure := by
      exact congrArg ProbabilityMeasure.toMeasure
        (originColorLaw_shiftedColoringLaw E.law)

/-- The one-coordinate law after forgetting properness on raw configuration space. -/
theorem map_eval_rawBalancedColoringLaw (E : E1.BalancedPlaneLimit) (x : Lattice) :
    Measure.map (fun f : Lattice → ZMod 3 => f x)
      (rawBalancedColoringLaw E : Measure (Lattice → ZMod 3)) = uniformShiftMeasure := by
  rw [rawBalancedColoringLaw_toMeasure,
    Measure.map_map (measurable_pi_apply x) measurable_subtype_coe]
  exact map_color_balancedColoringLaw E x

/-- Two independent fair `ZMod 3` colours differ with real probability `2/3`. -/
theorem uniformShift_prod_disagreementReal :
    (uniformShiftMeasure.prod uniformShiftMeasure).real
      {p : ZMod 3 × ZMod 3 | p.1 ≠ p.2} = (2 : ℝ) / 3 := by
  rw [Measure.real_def, Measure.prod_apply MeasurableSet.of_discrete]
  have hpre (a : ZMod 3) : Prod.mk a ⁻¹' {p : ZMod 3 × ZMod 3 | p.1 ≠ p.2} =
      {b : ZMod 3 | a ≠ b} := rfl
  have hsingle (a : ZMod 3) : uniformShiftMeasure {a} = 1 / 3 := by
    rw [uniformShiftMeasure_apply]
    simp
  have hpoint (a : ZMod 3) : uniformShiftMeasure {b : ZMod 3 | a ≠ b} = 2 / 3 := by
    rw [show {b : ZMod 3 | a ≠ b} = {a}ᶜ by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact not_congr eq_comm]
    rw [measure_compl (measurableSet_singleton a) (measure_ne_top _ _)]
    rw [hsingle, measure_univ]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num
  simp_rw [hpre, hpoint]
  simp

private theorem map_fst_color_of_balancedCoupling
    (E : E1.BalancedPlaneLimit) {D C : Set Lattice} {r : Lattice → ℝ}
    (c : ExteriorCoupling (rawBalancedColoringLaw E) (rawBalancedColoringLaw E) D C r)
    (x : Lattice) :
    Measure.map (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) => z.1 x)
      (c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))) =
        uniformShiftMeasure := by
  have hfst : Measure.map (Prod.fst : (Lattice → ZMod 3) × (Lattice → ZMod 3) →
      (Lattice → ZMod 3)) (c.law : Measure _) =
      (rawBalancedColoringLaw E : Measure (Lattice → ZMod 3)) :=
    congrArg ProbabilityMeasure.toMeasure c.map_fst
  calc
    Measure.map (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) => z.1 x)
        (c.law : Measure _) =
      Measure.map (fun f : Lattice → ZMod 3 => f x)
        (Measure.map (Prod.fst : (Lattice → ZMod 3) × (Lattice → ZMod 3) →
          (Lattice → ZMod 3)) (c.law : Measure _)) :=
      (Measure.map_map (measurable_pi_apply x) measurable_fst).symm
    _ = Measure.map (fun f : Lattice → ZMod 3 => f x)
        (rawBalancedColoringLaw E : Measure (Lattice → ZMod 3)) := by rw [hfst]
    _ = uniformShiftMeasure := map_eval_rawBalancedColoringLaw E x

private theorem map_snd_color_of_balancedCoupling
    (E : E1.BalancedPlaneLimit) {D C : Set Lattice} {r : Lattice → ℝ}
    (c : ExteriorCoupling (rawBalancedColoringLaw E) (rawBalancedColoringLaw E) D C r)
    (x : Lattice) :
    Measure.map (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) => z.2 x)
      (c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))) =
        uniformShiftMeasure := by
  have hsnd : Measure.map (Prod.snd : (Lattice → ZMod 3) × (Lattice → ZMod 3) →
      (Lattice → ZMod 3)) (c.law : Measure _) =
      (rawBalancedColoringLaw E : Measure (Lattice → ZMod 3)) :=
    congrArg ProbabilityMeasure.toMeasure c.map_snd
  calc
    Measure.map (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) => z.2 x)
        (c.law : Measure _) =
      Measure.map (fun f : Lattice → ZMod 3 => f x)
        (Measure.map (Prod.snd : (Lattice → ZMod 3) × (Lattice → ZMod 3) →
          (Lattice → ZMod 3)) (c.law : Measure _)) :=
      (Measure.map_map (measurable_pi_apply x) measurable_snd).symm
    _ = Measure.map (fun f : Lattice → ZMod 3 => f x)
        (rawBalancedColoringLaw E : Measure (Lattice → ZMod 3)) := by rw [hsnd]
    _ = uniformShiftMeasure := map_eval_rawBalancedColoringLaw E x

/-- At every retained coordinate, independence makes the colours independent
uniform colours. The coupling inside the removed region is irrelevant. -/
theorem disagreementReal_eq_two_thirds_of_mem_retained
    (E : E1.BalancedPlaneLimit) {D C : Set Lattice} {r : Lattice → ℝ}
    (c : ExteriorCoupling (rawBalancedColoringLaw E) (rawBalancedColoringLaw E) D C r)
    {x : Lattice} (hx : x ∈ D \ C) :
    (c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))).real
      (disagreementAt (A := ZMod 3) x) = (2 : ℝ) / 3 := by
  let s : ↥(D \ C) := ⟨x, hx⟩
  have hi := c.independent.comp (measurable_pi_apply s) (measurable_pi_apply x)
  have hp := hi.map_prod_eq_prod_map_map
    (((measurable_pi_apply s).comp
      (measurable_pi_lambda _ (fun t : ↥(D \ C) =>
        (measurable_pi_apply t.1).comp measurable_fst))).aemeasurable)
    (((measurable_pi_apply x).comp measurable_snd).aemeasurable)
  change Measure.map (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) =>
    (z.1 x, z.2 x)) (c.law : Measure _) =
      (Measure.map (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) => z.1 x)
        (c.law : Measure _)).prod
      (Measure.map (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) => z.2 x)
        (c.law : Measure _)) at hp
  rw [map_fst_color_of_balancedCoupling E c x,
    map_snd_color_of_balancedCoupling E c x] at hp
  have hmeas : Measurable (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) =>
      (z.1 x, z.2 x)) :=
    ((measurable_pi_apply x).comp measurable_fst).prodMk
      ((measurable_pi_apply x).comp measurable_snd)
  have hpre : (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) =>
      (z.1 x, z.2 x)) ⁻¹' {p : ZMod 3 × ZMod 3 | p.1 ≠ p.2} =
      disagreementAt (A := ZMod 3) x := rfl
  rw [← hpre, ← map_measureReal_apply hmeas MeasurableSet.of_discrete, hp]
  exact uniformShift_prod_disagreementReal

/-- Every coordinatewise rate at a retained coordinate is at least `2/3`. -/
theorem two_thirds_le_rate_of_mem_retained
    (E : E1.BalancedPlaneLimit) {D C : Set Lattice} {r : Lattice → ℝ}
    (c : ExteriorCoupling (rawBalancedColoringLaw E) (rawBalancedColoringLaw E) D C r)
    {x : Lattice} (hx : x ∈ D \ C) :
    (2 : ℝ) / 3 ≤ r x := by
  rw [← disagreementReal_eq_two_thirds_of_mem_retained E c hx]
  exact c.disagreement_le x

/-- On a full visible field, a sub-`2/3` rate at `x` forces `x` into the removed
central region. Positive power cannot be proved while retaining the observation. -/
theorem mem_removed_of_rate_lt_two_thirds
    (E : E1.BalancedPlaneLimit) {C : Set Lattice} {r : Lattice → ℝ}
    (c : ExteriorCoupling (rawBalancedColoringLaw E) (rawBalancedColoringLaw E)
      Set.univ C r)
    {x : Lattice} (hr : r x < (2 : ℝ) / 3) : x ∈ C := by
  by_contra hx
  have hmem : x ∈ Set.univ \ C := ⟨Set.mem_univ _, hx⟩
  exact (not_lt_of_ge (two_thirds_le_rate_of_mem_retained E c hmem)) hr

/-- There is no zero-rate, empty-centre exterior coupling on the intended law. -/
theorem no_zeroRate_emptyCenter (E : E1.BalancedPlaneLimit) :
    IsEmpty (ExteriorCoupling (rawBalancedColoringLaw E) (rawBalancedColoringLaw E)
      Set.univ ∅ (fun _ => 0)) := by
  constructor
  intro c
  have h := two_thirds_le_rate_of_mem_retained E c (x := (0 : Lattice)) (by simp)
  norm_num at h

/-- Exact disagreement under the independent product of the intended raw law. -/
theorem rawBalancedProduct_disagreementReal (E : E1.BalancedPlaneLimit) (x : Lattice) :
    (((rawBalancedColoringLaw E).prod (rawBalancedColoringLaw E) :
      ProbabilityMeasure ((Lattice → ZMod 3) × (Lattice → ZMod 3))) : Measure _).real
      (disagreementAt (A := ZMod 3) x) = (2 : ℝ) / 3 := by
  let Q : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3)) :=
    (((rawBalancedColoringLaw E).prod (rawBalancedColoringLaw E) :
      ProbabilityMeasure ((Lattice → ZMod 3) × (Lattice → ZMod 3))) : Measure _)
  have hi₀ : IndepFun (Prod.fst : (Lattice → ZMod 3) × (Lattice → ZMod 3) →
      (Lattice → ZMod 3)) Prod.snd Q := by
    exact ProbabilityTheory.indepFun_prod
      (μ := (rawBalancedColoringLaw E : Measure (Lattice → ZMod 3)))
      (ν := (rawBalancedColoringLaw E : Measure (Lattice → ZMod 3)))
      (X := id) (Y := id) measurable_id measurable_id
  have hi := hi₀.comp (measurable_pi_apply x) (measurable_pi_apply x)
  have hp := hi.map_prod_eq_prod_map_map
    (((measurable_pi_apply x).comp measurable_fst).aemeasurable)
    (((measurable_pi_apply x).comp measurable_snd).aemeasurable)
  change Measure.map (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) =>
    (z.1 x, z.2 x)) Q =
      (Measure.map (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) => z.1 x) Q).prod
      (Measure.map (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) => z.2 x) Q) at hp
  have hfst : Measure.map (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) => z.1 x)
      Q = uniformShiftMeasure := by
    calc
      Measure.map (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) => z.1 x) Q =
        Measure.map (fun f : Lattice → ZMod 3 => f x)
          (Measure.map (Prod.fst : (Lattice → ZMod 3) × (Lattice → ZMod 3) →
            (Lattice → ZMod 3)) Q) :=
        (Measure.map_map (measurable_pi_apply x) measurable_fst).symm
      _ = Measure.map (fun f : Lattice → ZMod 3 => f x)
          (rawBalancedColoringLaw E : Measure (Lattice → ZMod 3)) := by
        simp only [Q, ProbabilityMeasure.toMeasure_prod, Measure.map_fst_prod,
          measure_univ, one_smul]
      _ = uniformShiftMeasure := map_eval_rawBalancedColoringLaw E x
  have hsnd : Measure.map (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) => z.2 x)
      Q = uniformShiftMeasure := by
    calc
      Measure.map (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) => z.2 x) Q =
        Measure.map (fun f : Lattice → ZMod 3 => f x)
          (Measure.map (Prod.snd : (Lattice → ZMod 3) × (Lattice → ZMod 3) →
            (Lattice → ZMod 3)) Q) :=
        (Measure.map_map (measurable_pi_apply x) measurable_snd).symm
      _ = Measure.map (fun f : Lattice → ZMod 3 => f x)
          (rawBalancedColoringLaw E : Measure (Lattice → ZMod 3)) := by
        simp only [Q, ProbabilityMeasure.toMeasure_prod, Measure.map_snd_prod,
          measure_univ, one_smul]
      _ = uniformShiftMeasure := map_eval_rawBalancedColoringLaw E x
  rw [hfst, hsnd] at hp
  have hmeas : Measurable (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) =>
      (z.1 x, z.2 x)) :=
    ((measurable_pi_apply x).comp measurable_fst).prodMk
      ((measurable_pi_apply x).comp measurable_snd)
  have hpre : (fun z : (Lattice → ZMod 3) × (Lattice → ZMod 3) =>
      (z.1 x, z.2 x)) ⁻¹' {p : ZMod 3 × ZMod 3 | p.1 ≠ p.2} =
      disagreementAt (A := ZMod 3) x := rfl
  change Q.real (disagreementAt (A := ZMod 3) x) = (2 : ℝ) / 3
  rw [← hpre, ← map_measureReal_apply hmeas MeasurableSet.of_discrete, hp]
  exact uniformShift_prod_disagreementReal

/-- The exact independent baseline coupling. It has an empty removed region and
no decaying power. -/
noncomputable def independentBalancedExteriorCoupling (E : E1.BalancedPlaneLimit) :
    ExteriorCoupling (rawBalancedColoringLaw E) (rawBalancedColoringLaw E)
      Set.univ ∅ (fun _ => (2 : ℝ) / 3) where
  law := (rawBalancedColoringLaw E).prod (rawBalancedColoringLaw E)
  map_fst := ProbabilityMeasure.map_fst_prod _ _
  map_snd := ProbabilityMeasure.map_snd_prod _ _
  independent := by
    exact ProbabilityTheory.indepFun_prod
      (μ := (rawBalancedColoringLaw E : Measure (Lattice → ZMod 3)))
      (ν := (rawBalancedColoringLaw E : Measure (Lattice → ZMod 3)))
      (X := fun f (s : ↥(Set.univ \ (∅ : Set Lattice))) => f s.1) (Y := id)
      (measurable_pi_lambda _ (fun s => measurable_pi_apply s.1)) measurable_id
  disagreement_le := by
    intro x
    apply le_of_eq
    exact rawBalancedProduct_disagreementReal E x

/-- Real-valued independence on two measurable preimages. -/
private theorem measureReal_inter_preimage_eq_mul_of_indepFun
    {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → β} {Y : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    {s : Set β} {t : Set γ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ.real (X ⁻¹' s ∩ Y ⁻¹' t) = μ.real (X ⁻¹' s) * μ.real (Y ⁻¹' t) := by
  have hfactor := (indepFun_iff_integral_comp_mul (hfm := hX) (hgm := hY)).mp hind
    (φ := s.indicator (fun _ => (1 : ℝ))) (ψ := t.indicator (fun _ => (1 : ℝ)))
    (measurable_one.indicator hs) (measurable_one.indicator ht)
    ((integrable_const 1).indicator (hX hs)) ((integrable_const 1).indicator (hY ht))
  rw [← integral_indicator_one ((hX hs).inter (hY ht)),
    ← integral_indicator_one (hX hs), ← integral_indicator_one (hY ht),
    Set.inter_indicator_one]
  exact hfactor

/-- Each fair arrow value has probability `1/2` on the intended balanced model. -/
theorem balanced_arrowReal_eq_one_half (E : E1.BalancedPlaneLimit)
    (q : Axis × Lattice) {a : ℤ} (ha : a = 1 ∨ a = -1) :
    E.model.π.real {ω | arrow q.1 ω q.2 = a} = (1 : ℝ) / 2 := by
  change (E.law : Measure Environment).real {ω | arrow q.1 ω q.2 = a} = (1 : ℝ) / 2
  rcases ha with rfl | rfl
  · have hm : MeasurableSet {ω : Environment | arrow q.1 ω q.2 = (1 : ℤ)} :=
      measurableSet_eq_fun (measurable_arrow q.1 q.2) measurable_const
    have h := E.integral_arrow_test q.1 q.2 (fun z : ℤ => if z = 1 then (1 : ℝ) else 0)
    norm_num at h
    rw [← h]
    symm
    simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, Set.mem_singleton_iff] using
      (integral_indicator_one hm)
  · have hm : MeasurableSet {ω : Environment | arrow q.1 ω q.2 = (-1 : ℤ)} :=
      measurableSet_eq_fun (measurable_arrow q.1 q.2) measurable_const
    have h := E.integral_arrow_test q.1 q.2 (fun z : ℤ => if z = -1 then (1 : ℝ) else 0)
    norm_num at h
    rw [← h]
    symm
    simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, Set.mem_singleton_iff] using
      (integral_indicator_one hm)

set_option maxHeartbeats 4000000
/-- **Native retained-arrow floor, exact form.** Exterior independence and the
balanced fair-arrow law force disagreement probability exactly `1/2`. -/
theorem arrowDisagreementReal_eq_one_half_of_mem_retained
    (E : E1.BalancedPlaneLimit) {D C : Set (Axis × Lattice)}
    {r : Axis × Lattice → ℝ} (c : NativeExteriorCoupling E.model D C r)
    {q : Axis × Lattice} (hq : q ∈ D \ C) :
    (c.law : Measure (Environment × Environment)).real (arrowDisagreementAt q) =
      (1 : ℝ) / 2 := by
  let s : ↥(D \ C) := ⟨q, hq⟩
  have hi := c.independent.comp (measurable_pi_apply s) (measurable_arrow q.1 q.2)
  change IndepFun (fun z : Environment × Environment => arrow q.1 z.1 q.2)
    (fun z => arrow q.1 z.2 q.2) (c.law : Measure _) at hi
  let X : Environment × Environment → ℤ := fun z => arrow q.1 z.1 q.2
  let Y : Environment × Environment → ℤ := fun z => arrow q.1 z.2 q.2
  have hX : Measurable X := (measurable_arrow q.1 q.2).comp measurable_fst
  have hY : Measurable Y := (measurable_arrow q.1 q.2).comp measurable_snd
  have hreal (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
      (c.law : Measure _).real (X ⁻¹' {a} ∩ Y ⁻¹' {b}) = (1 : ℝ) / 4 := by
    rw [measureReal_inter_preimage_eq_mul_of_indepFun hX hY hi
      MeasurableSet.of_discrete MeasurableSet.of_discrete]
    have hfst : (c.law : Measure _).real (X ⁻¹' {a}) =
        E.model.π.real {ω | arrow q.1 ω q.2 = a} := by
      have hma : MeasurableSet {ω : Environment | arrow q.1 ω q.2 = a} :=
        measurableSet_eq_fun (measurable_arrow q.1 q.2) measurable_const
      change (c.law : Measure (Environment × Environment)).real
        ((Prod.fst : Environment × Environment → Environment) ⁻¹'
          {ω : Environment | arrow q.1 ω q.2 = a}) = _
      rw [← map_measureReal_apply (μ := (c.law : Measure (Environment × Environment)))
        measurable_fst hma]
      rw [show Measure.map (Prod.fst : Environment × Environment → Environment)
        (c.law : Measure (Environment × Environment)) = E.model.π from c.map_fst]
    have hsnd : (c.law : Measure _).real (Y ⁻¹' {b}) =
        E.model.π.real {ω | arrow q.1 ω q.2 = b} := by
      have hmb : MeasurableSet {ω : Environment | arrow q.1 ω q.2 = b} :=
        measurableSet_eq_fun (measurable_arrow q.1 q.2) measurable_const
      change (c.law : Measure (Environment × Environment)).real
        ((Prod.snd : Environment × Environment → Environment) ⁻¹'
          {ω : Environment | arrow q.1 ω q.2 = b}) = _
      rw [← map_measureReal_apply (μ := (c.law : Measure (Environment × Environment)))
        measurable_snd hmb]
      rw [show Measure.map (Prod.snd : Environment × Environment → Environment)
        (c.law : Measure (Environment × Environment)) = E.model.π from c.map_snd]
    rw [hfst, hsnd, balanced_arrowReal_eq_one_half E q ha,
      balanced_arrowReal_eq_one_half E q hb]
    norm_num
  have hset : arrowDisagreementAt q =
      (X ⁻¹' {1} ∩ Y ⁻¹' {-1}) ∪ (X ⁻¹' {-1} ∩ Y ⁻¹' {1}) := by
    ext z
    simp only [arrowDisagreementAt, Set.mem_ofPred_eq, Set.mem_union, X, Y]
    rcases arrow_pm q.1 z.1 q.2 with ha | ha <;>
      rcases arrow_pm q.1 z.2 q.2 with hb | hb <;> simp [ha, hb]
  rw [hset, measureReal_union (by
    apply Set.disjoint_left.mpr
    intro z hz₁ hz₂
    have hab := hz₁.1.symm.trans hz₂.1
    norm_num at hab) ((hX MeasurableSet.of_discrete).inter
      (hY MeasurableSet.of_discrete))]
  rw [hreal 1 (-1) (Or.inl rfl) (Or.inr rfl), hreal (-1) 1 (Or.inr rfl) (Or.inl rfl)]
  norm_num

/-- Every native arrow rate at a retained coordinate is at least `1/2`. -/
theorem one_half_le_nativeRate_of_mem_retained
    (E : E1.BalancedPlaneLimit) {D C : Set (Axis × Lattice)}
    {r : Axis × Lattice → ℝ} (c : NativeExteriorCoupling E.model D C r)
    {q : Axis × Lattice} (hq : q ∈ D \ C) :
    (1 : ℝ) / 2 ≤ r q := by
  rw [← arrowDisagreementReal_eq_one_half_of_mem_retained E c hq]
  exact c.disagreement_le q

/-- A sub-`1/2` native arrow rate forces removal of the observed arrow. -/
theorem mem_nativeRemoved_of_rate_lt_one_half
    (E : E1.BalancedPlaneLimit) {C : Set (Axis × Lattice)}
    {r : Axis × Lattice → ℝ} (c : NativeExteriorCoupling E.model Set.univ C r)
    {q : Axis × Lattice} (hr : r q < (1 : ℝ) / 2) : q ∈ C := by
  by_contra hq
  have hmem : q ∈ Set.univ \ C := ⟨Set.mem_univ _, hq⟩
  exact (not_lt_of_ge (one_half_le_nativeRate_of_mem_retained E c hmem)) hr

/-- There is no zero-rate, empty-centre native arrow exterior coupling. -/
theorem no_zeroRate_emptyNativeCenter (E : E1.BalancedPlaneLimit) :
    IsEmpty (NativeExteriorCoupling E.model Set.univ ∅ (fun _ => 0)) := by
  constructor
  intro c
  let q : Axis × Lattice := (0, 0)
  have h := one_half_le_nativeRate_of_mem_retained E c (q := q) (by simp)
  norm_num at h

/-- Transport of the independent baseline through the native colouring dictionary.
The two-colour budget is constant and is not a power law. -/
noncomputable def independentNativeBalancedExteriorCoupling
    (E : E1.BalancedPlaneLimit) :
    NativeExteriorCoupling E.model Set.univ (arrowUnsupportedBy Set.univ)
      (fun _ => (2 : ℝ) / 3 + (2 : ℝ) / 3) := by
  let c : ExteriorCoupling
      ((balancedColoringLaw E).map measurable_subtype_coe.aemeasurable)
      ((balancedColoringLaw E).map measurable_subtype_coe.aemeasurable)
      Set.univ ∅ (fun _ => (2 : ℝ) / 3) := independentBalancedExteriorCoupling E
  simpa using nativeExteriorCouplingOfRawColoring E.model (balancedColoringLaw E)
    (map_environment_balancedColoringLaw E) ∅ (fun _ => (2 : ℝ) / 3) c

private lemma arrowUnsupportedBy_univ_eq_empty :
    arrowUnsupportedBy (Set.univ : Set Lattice) = ∅ := by
  ext q
  simp [arrowUnsupportedBy]

/-- The same actual native product law, repacked with its sharp per-arrow rate.
No central region is retained and no scale decay is asserted. -/
noncomputable def tightIndependentNativeBalancedExteriorCoupling
    (E : E1.BalancedPlaneLimit) :
    NativeExteriorCoupling E.model Set.univ ∅ (fun _ => (1 : ℝ) / 2) where
  law := (independentNativeBalancedExteriorCoupling E).law
  map_fst := (independentNativeBalancedExteriorCoupling E).map_fst
  map_snd := (independentNativeBalancedExteriorCoupling E).map_snd
  independent := by
    rw [← arrowUnsupportedBy_univ_eq_empty]
    exact (independentNativeBalancedExteriorCoupling E).independent
  disagreement_le := by
    intro q
    apply le_of_eq
    exact arrowDisagreementReal_eq_one_half_of_mem_retained E
      (independentNativeBalancedExteriorCoupling E) (by
        rw [arrowUnsupportedBy_univ_eq_empty]
        simp)

end

end SquareIce.RaySpinka.BalancedColoringExterior
