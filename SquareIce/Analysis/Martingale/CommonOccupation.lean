import SquareIce.Analysis.Martingale.CommonEnvironment

/-! # Occupation estimates on the common sequence of offsets -/

set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.NativeO3VertexExtension
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

/-- For an arbitrary event we can take a measurable superset on the
doubled grid and intersect all its sections above each phase and offset.
This also applies to events expressed with uncountably many times. -/
theorem measure_phaseOffsetPath (D : StationaryModel) (U : Rect)
    (ho : Odd U.m) (ho' : Odd U.n) (start : Lattice)
    (S : Set ((Ω × GridOffset U) × QuenchedSpace)) :
    singleQuenchedLaw D U start S = tiledAugmentedQuenchedLaw D (doubleCell U) start
      (Prod.map (phaseOffsetMap U) id ⁻¹' S) := by
  let μ := tiledAugmentedQuenchedLaw D (doubleCell U) start
  let ν := singleQuenchedLaw D U start
  let π := Prod.map (phaseOffsetMap U) (id : QuenchedSpace → QuenchedSpace)
  let B := toMeasurable μ (π ⁻¹' S)
  let lift (θ : GridOffset (doubleCell U)) (q : (Ω × GridOffset U) × QuenchedSpace) :=
    ((q.1.1.1, θ), q.2)
  let A (θ : GridOffset (doubleCell U)) := {q : (Ω × GridOffset U) × QuenchedSpace |
    ((π (lift θ q)).1.1.2, (π (lift θ q)).1.2) = (q.1.1.2, q.1.2)}
  let H := ⋂ θ, (A θ)ᶜ ∪ lift θ ⁻¹' B
  have hp : MeasurePreserving π μ ν := measurePreserving_phaseOffsetPath D U ho ho' start
  have hH : MeasurableSet H := by
    apply MeasurableSet.iInter
    intro θ
    have hL : Measurable (lift θ) :=
      (measurable_fst.fst.fst.prodMk measurable_const).prodMk measurable_snd
    have h := hp.measurable.comp hL
    have hA : MeasurableSet (A θ) :=
      measurableSet_eq_fun (h.fst.fst.snd.prodMk h.fst.snd)
        (measurable_fst.fst.snd.prodMk measurable_fst.snd)
    exact hA.compl.union (hL (measurableSet_toMeasurable _ _))
  have hsub : S ⊆ H := by
    intro q hq
    apply mem_iInter.mpr
    intro θ
    by_cases ht : q ∈ A θ
    · right
      apply subset_toMeasurable
      change ((π (lift θ q)).1.1.2, (π (lift θ q)).1.2) = (q.1.1.2, q.1.2) at ht
      have h₁ := congrArg Prod.fst ht
      have h₂ := congrArg Prod.snd ht
      have he : π (lift θ q) = q :=
        Prod.ext (Prod.ext (Prod.ext rfl h₁) h₂) rfl
      exact show π (lift θ q) ∈ S from he.symm ▸ hq
    · exact Or.inl ht
  have hpre : π ⁻¹' H ⊆ B := by
    intro a ha
    have hh := mem_iInter.mp (show π a ∈ H from ha) a.1.2
    exact hh.resolve_left (fun h => h rfl)
  refine le_antisymm ?_ (hp.measure_preimage_le S)
  calc
    ν S ≤ ν H := measure_mono hsub
    _ = μ (π ⁻¹' H) := (hp.measure_preimage hH.nullMeasurableSet).symm
    _ ≤ μ B := measure_mono hpre
    _ = μ (π ⁻¹' S) := measure_toMeasurable _

theorem commonDensity_mean (D : StationaryModel) (U : ℕ → Rect) (n : ℕ)
    (ho : Odd (U n).m) (ho' : Odd (U n).n) (R : ℝ) (P : Datum2) (s : ℝ) (e : Bool) :
    (∫ a, commonDensity U n R P s e a ∂commonLaw D U) =
      ∫ a, occupationDensity R (U n) P s e a ∂jointLaw D (doubleCell (U n)) := by
  let Φ : (Face (U n) → ℝ) → Vertex (U n) → ℝ :=
    if e then fun g => canonicalDifferenceDensity (U n) g P s
    else fun g => canonicalEnergyDensity (U n) g P
  let d (a : Ω × GridOffset (U n)) :=
    augmentedLocalVertexValue (planarAugmentedFaceField R) (U n) Φ a 0
  have h : Measurable d := (planar_vertex_measurable_bounded R (U n) Φ 0).1
  have h₁ := measurePreserving_commonProjection D U n
  have h₂ := measurePreserving_phaseOffsetMap D (U n) ho ho'
  exact (integral_map h₁.measurable.aemeasurable h.aestronglyMeasurable).symm.trans
    ((congrArg (fun ν => ∫ a, d a ∂ν) (h₁.map_eq.trans h₂.map_eq.symm)).trans
      (integral_map h₂.measurable.aemeasurable h.aestronglyMeasurable))

/-- The same walk and the same displacement enter both occupations. -/
theorem common_projection_occupation (U : ℕ → Rect) (n : ℕ)
    (d : Ω × GridOffset (U n) → ℝ) (a : Environment × GridOffset (doubleCell (U n)))
    (start : Lattice) (t : ℝ) (z : QuenchedSpace) :
    qfbCurrentOccupation (doubleCell (U n)) (d ∘ phaseOffsetMap (U n)) a start t z =
      ∫ u, d (augmentedJointTranslate (U n)
        (walkState start z.2 ((realizedJumpClock z.1).count u)) (phaseOffsetMap (U n) a))
        ∂(volume.restrict (Ioc 0 t)) := by
  simp only [qfbCurrentOccupation, tiledClockSkeletonState, tiledSkeletonState,
    Function.comp_apply, phaseOffsetMap_translate]

/-- We transfer the exceptional probability for the entire time interval.
No measurability assumption on the exceptional event is needed. -/
theorem common_occupation_le (D : StationaryModel) (U : ℕ → Rect) (n : ℕ)
    (ho : Odd (U n).m) (ho' : Odd (U n).n) (R : ℝ) (P : Datum2)
    (s : ℝ) (e : Bool) (m T x : ℝ) :
    let F := commonDensity U n R P s e
    let f := occupationDensity R (U n) P s e
    let W := doubleCell (U n)
    (commonQuenchedLaw D U 0).real {q | ∃ v ∈ Icc 0 m,
      |commonOccupation U F q.1 0 (T*v) q.2 - T*v*(∫ a, F a ∂commonLaw D U)| > x} ≤
    (tiledAugmentedQuenchedLaw D W 0).real {q | ∃ v ∈ Icc 0 m,
      |qfbCurrentOccupation W f q.1 0 (T*v) q.2 - T*v*(∫ a, f a ∂jointLaw D W)| > x} := by
  intro F f W
  let Φ : (Face (U n) → ℝ) → Vertex (U n) → ℝ :=
    if e then fun g => canonicalDifferenceDensity (U n) g P s
    else fun g => canonicalEnergyDensity (U n) g P
  let d (a : Ω × GridOffset (U n)) :=
    augmentedLocalVertexValue (planarAugmentedFaceField R) (U n) Φ a 0
  let I (a : Ω × GridOffset (U n)) (t : ℝ) (z : QuenchedSpace) :=
    ∫ u, d (augmentedJointTranslate (U n)
      (walkState 0 z.2 ((realizedJumpClock z.1).count u)) a) ∂(volume.restrict (Ioc 0 t))
  let E := ∫ a, f a ∂jointLaw D W
  let S := {q : (Ω × GridOffset (U n)) × QuenchedSpace |
    ∃ v ∈ Icc 0 m, |I q.1 (T*v) q.2 - T*v*E| > x}
  have hE : (∫ a, F a ∂commonLaw D U) = E := commonDensity_mean D U n ho ho' R P s e
  have hI : qfbCurrentOccupation W f = fun a start t z =>
      ∫ u, d (augmentedJointTranslate (U n) (walkState start z.2 ((realizedJumpClock z.1).count u))
        (phaseOffsetMap (U n) a)) ∂(volume.restrict (Ioc 0 t)) := by
    funext a start t z
    exact common_projection_occupation U n d a start t z
  rw [hE, hI]
  have hfin (V : Rect) (B : Set ((Environment × GridOffset V) × QuenchedSpace)) :
      tiledAugmentedQuenchedLaw D V 0 B ≠ ⊤ := measure_ne_top _ _
  exact ENNReal.toReal_mono (hfin W _)
    (((measurePreserving_commonProjectionPath D U n 0).measure_preimage_le S).trans_eq
      (measure_phaseOffsetPath D (U n) ho ho' 0 S))

/-- The two expectations needed on the common extension. -/
theorem commonDensity_bounds (D : StationaryModel) (U : ℕ → Rect) (n : ℕ)
    {r : ℕ} (hr : 0 < r) (ho : Odd r) (hU : U n = smallSquare r hr)
    {R s C ε : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hs : 1 ≤ s) (hC : 1 ≤ C) (hε : ε ≤ 1) (hp : ‖p‖ ≤ 2)
    (h : PlanarLocalEstimates D hr R s C ε p) :
    let F := commonDensity U n R (pair p (s • p)) s
    (∫ a, F true a ∂commonLaw D U) ≤ C * ε ∧
      (∫ a, F false a ∂commonLaw D U) ≤ 10 * C * s := by
  intro F
  let P := pair p (s • p)
  have hm (e : Bool) : (∫ a, F e a ∂commonLaw D U) =
      ∫ a, occupationDensity R (smallSquare r hr) P s e a ∂jointLaw D (doubleCell (smallSquare r hr)) := by
    unfold F
    rw [commonDensity_mean D U n (by rw [hU]; exact ho) (by rw [hU]; exact ho) R P s e, hU]
  exact ⟨(hm true).trans_le (occupationDensity_means D hr ho h).1,
    (hm false).trans_le (occupationDensity_estimates D hr ho hs hC hε hp h false).2.2.1⟩

private theorem occupation_good_bound {s C ε δ B T m E I : ℝ} (e : Bool)
    (hs : 1 ≤ s) (hC : 1 ≤ C) (hB : 0 < B) (hεB : ε ≤ B * s ^ (-δ))
    (hδ : 0 < δ) (hT : 0 < T) (hm : 0 < m)
    (hE : E ≤ if e then C * ε else 10 * C * s)
    (hI : |I - T * m * E| ≤ T * s ^ (-δ)) :
    I ≤ (1 + 10*m*C + m*C*B)*T*(if e then s ^ (-δ) else s) := by
  have h₀ := zero_lt_one.trans_le hs
  have hc := zero_lt_one.trans_le hC
  have hi := (sub_le_iff_le_add.mp (abs_le.mp hI).2).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hE (by positivity)) _)
  apply hi.trans
  cases e
  · have h₁ : s ^ (-δ) ≤ s := (Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)).trans hs
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith only [mul_le_mul_of_nonneg_left h₁ hT.le,
      show 0 ≤ m * C * B * T * s by positivity]
  · simp only [↓reduceIte]
    linarith only [mul_le_mul_of_nonneg_left hεB (show 0 ≤ T * m * C by positivity),
      show 0 ≤ m * C * T * s ^ (-δ) by positivity]

/-- Outside the exceptional event of Proposition 6.13 the occupation is
bounded by a constant times the time horizon and its respective scale. -/
theorem common_occupation_good (D : StationaryModel) (U : ℕ → Rect) (n : ℕ)
    {r : ℕ} (hr : 0 < r) (ho : Odd r) (hU : U n = smallSquare r hr)
    {R s C ε δ B T m : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hs : 1 ≤ s) (hC : 1 ≤ C) (hε : ε ≤ 1) (hB : 0 < B)
    (hεB : ε ≤ B * s ^ (-δ)) (hδ : 0 < δ) (hT : 0 < T) (hm : 0 < m)
    (hp : ‖p‖ ≤ 2) (h : PlanarLocalEstimates D hr R s C ε p)
    (q : CommonEnvironment U × QuenchedSpace) (e : Bool) :
    let F := commonDensity U n R (pair p (s • p)) s e
    (¬ ∃ v ∈ Icc 0 m, |commonOccupation U F q.1 0 (T*v) q.2 -
      T*v*(∫ a, F a ∂commonLaw D U)| > T * s ^ (-δ)) →
    commonOccupation U F q.1 0 (T*m) q.2 ≤ (1 + 10*m*C + m*C*B)*T*(if e then s ^ (-δ) else s) := by
  intro F hq
  apply occupation_good_bound (E := ∫ a, F a ∂commonLaw D U) e hs hC hB hεB hδ hT hm
  · have hb := commonDensity_bounds D U n hr ho hU hs hC hε hp h
    cases e
    · exact hb.2
    · exact hb.1
  · exact le_of_not_gt fun h' => hq ⟨m, ⟨hm.le, le_rfl⟩, h'⟩

end
end SquareIce.FiniteCell.ShortInterval
