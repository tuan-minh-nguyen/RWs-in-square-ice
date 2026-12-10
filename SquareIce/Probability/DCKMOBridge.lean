import SquareIce.Probability.DCKMOBridgeStripLimit

/-!
# Bridges across two adjacent slits

We combine the conditional bridge estimate, association of the
absolute heights, and the absolute-to-signed bridge comparison.
Exhausting the horizontal direction gives the middle-strip bridge
of DCKMO Lemma 3.7 (DOI 10.4171/JEMS/1436) at even strip heights.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology SimpleGraph
open SquareIce Environment InfiniteVolume SquareIce.RaySpinkaGeneralHeight
open SquareIce.DCKMOStripBoundary
open SquareIce.RaySpinka.DCKMOBoundaryPushing.SlitCrossingFamilies

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- Read the middle strip using rows numbered from zero. -/
noncomputable def middleStripHeight {n : ℕ} (h : stripFaces (3 * n) → ℤ) (x : Lattice) : ℤ :=
  stripHeightExtension h (x.1, x.2 + n)

theorem bridgeWindowHeight_eq_middleStripHeight {n : ℕ} {l r : ℤ}
    (F : ℤ → ℤ) (h : stripFaces (3 * n) → ℤ) (x : Lattice)
    (hx : x ∈ stripRectangle l r n) :
    bridgeWindowHeight (F ∘ restrictToStripRectangle (l := l) (r := r) h) x =
      F (middleStripHeight h x) := by
  let a : bridgeTallRectangle l r n := ⟨x, hx.1, by
    have hr : 0 ≤ x.2 ∧ x.2 ≤ (n : ℤ) := hx.2
    change -(n : ℤ) ≤ x.2 ∧ x.2 ≤ 2 * (n : ℤ)
    omega⟩
  let y := bridgeTallRectangleShift l r n a
  change heightOnLattice (fun t : bridgeTallRectangle l r n => F
    (restrictToStripRectangle (l := l) (r := r) h (bridgeTallRectangleShift l r n t))) a.1 =
    F (stripHeightExtension h y.1)
  rw [heightOnLattice_apply, stripHeightExtension_eq_rectangle]

/-- A clipped crossing with both ends in the slit, interpreted at
the transformed heights in the middle strip. -/
def middleStripCrossingEvent {n : ℕ} (I : Set ℤ) (F : ℤ → ℤ) (k : ℤ) :
    Set (StripHeights (flatStripReference (3 * n))) :=
  {h | ∃ p : ClippedStripCrossing n, p.start.1 ∈ I ∧ p.finish.1 ∈ I ∧
    ∀ x ∈ p.walk.support, k ≤ F (middleStripHeight h.1 x)}

/-- A bridge between two bottom slits in the whole middle strip. -/
def middleStripBridgeEvent {n : ℕ} (I J : Set ℤ) (F : ℤ → ℤ) (b : ℤ) :
    Set (StripHeights (flatStripReference (3 * n))) :=
  {h | StripBridgeIn (stripFaces n) I J (F ∘ middleStripHeight h.1) b}

theorem support_bounded_columns {a b : Lattice} (p : latticeGraph.Walk a b) :
    ∃ j : ℕ, ∀ x ∈ p.support, x.1 ∈ Set.Ioo (-(j : ℤ)) (j : ℤ) := by
  classical
  let A := (p.support.map (fun x : Lattice => x.1.natAbs)).toFinset
  refine ⟨A.sup id + 1, fun x hx => ?_⟩
  have hxA : x.1.natAbs ∈ A := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have ha : x.1.natAbs ≤ A.sup id := Finset.le_sup (f := id) hxA
  have habs : |x.1| ≤ ((A.sup id : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast ha
  obtain ⟨h₁, h₂⟩ := abs_le.mp habs
  constructor <;> omega

private theorem highWindowCrossing_mono {n : ℕ} {l r L R : ℤ} {I : Set ℤ}
    {f g : Lattice → ℤ} {k : ℤ} (hl : L ≤ l) (hr : r ≤ R)
    (hh : ∀ x ∈ stripRectangle l r n, f x ≤ g x) :
    highWindowCrossing l r n I f k → highWindowCrossing L R n I g k := by
  rintro ⟨p, ha, hb, hp⟩
  refine ⟨p, ha, hb, fun x hx => ?_⟩
  obtain ⟨⟨h₁, h₂⟩, h⟩ := hp x hx
  exact ⟨⟨hl.trans_lt h₁, h₂.trans_le hr⟩, h.trans (hh x ⟨⟨h₁.le, h₂.le⟩, p.rows x hx⟩)⟩

private theorem stripBridge_mono_width {n : ℕ} {l r L R : ℤ} {I J : Set ℤ}
    {f : Lattice → ℤ} {b : ℤ} (hl : L ≤ l) (hr : r ≤ R) :
    StripBridge l r n I J f b → StripBridge L R n I J f b := by
  rintro ⟨a, z, p, ha, hz, haI, hzJ, hp⟩
  exact ⟨a, z, p, ha, hz, haI, hzJ,
    fun x hx => ⟨stripRectangle_subset n hl hr (hp x hx).1, (hp x hx).2⟩⟩

private theorem middleStripCrossingEvent_eq_iUnion {n : ℕ} (I : Set ℤ) (F : ℤ → ℤ) (k : ℤ) :
    middleStripCrossingEvent (n := n) I F k =
      ⋃ j : ℕ, {h : StripHeights (flatStripReference (3 * n)) |
        highWindowCrossing (-(j : ℤ)) j n I (F ∘ middleStripHeight h.1) k} := by
  ext h
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨p, ha, hb, hp⟩
    obtain ⟨j, hj⟩ := support_bounded_columns p.walk
    exact ⟨j, p, ha, hb, fun x hx => ⟨hj x hx, hp x hx⟩⟩
  · rintro ⟨j, p, ha, hb, hp⟩
    exact ⟨p, ha, hb, fun x hx => (hp x hx).2⟩

private theorem middleStripBridgeEvent_eq_iUnion {n : ℕ} (I J : Set ℤ) (F : ℤ → ℤ) (b : ℤ) :
    middleStripBridgeEvent (n := n) I J F b =
      ⋃ j : ℕ, {h : StripHeights (flatStripReference (3 * n)) |
        StripBridge (-(j : ℤ)) j n I J (F ∘ middleStripHeight h.1) b} := by
  ext h
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨a, z, p, ha, hz, haI, hzJ, hp⟩
    obtain ⟨j, hj⟩ := support_bounded_columns p
    refine ⟨j, a, z, p, ha, hz, haI, hzJ, fun x hx => ?_⟩
    exact ⟨⟨⟨(hj x hx).1.le, (hj x hx).2.le⟩, (hp x hx).1.2⟩, (hp x hx).2⟩
  · rintro ⟨j, a, z, p, ha, hz, haI, hzJ, hp⟩
    exact ⟨a, z, p, ha, hz, haI, hzJ, fun x hx => ⟨⟨Set.mem_univ _, (hp x hx).1.2⟩, (hp x hx).2⟩⟩

section Limit

variable {n : ℕ} {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))}

private theorem tendsto_middleCrossing_windows (I : Set ℤ) (F : ℤ → ℤ) (k : ℤ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    Tendsto (fun j : ℕ => μ.real {h | highWindowCrossing (-(j : ℤ)) j n I
      (F ∘ middleStripHeight h.1) k}) atTop (𝓝 (μ.real (middleStripCrossingEvent I F k))) := by
  intro μ
  rw [middleStripCrossingEvent_eq_iUnion]
  refine (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop ?_)
  intro i j hij h hh
  exact highWindowCrossing_mono (by omega) (by omega) (fun _ _ => le_rfl) hh

theorem tendsto_middleBridge_windows (I J : Set ℤ) (F : ℤ → ℤ) (b : ℤ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    Tendsto (fun j : ℕ => μ.real {h | StripBridge (-(j : ℤ)) j n I J
      (F ∘ middleStripHeight h.1) b}) atTop (𝓝 (μ.real (middleStripBridgeEvent I J F b))) := by
  intro μ
  rw [middleStripBridgeEvent_eq_iUnion]
  refine (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop ?_)
  intro i j hij h hh
  exact stripBridge_mono_width (by omega) (by omega) hh

private theorem highWindowCrossing_clip_eq (l r : ℤ) (I : Set ℤ) (F : ℤ → ℤ) (k : ℤ) :
    {h : StripHeights (flatStripReference (3 * n)) | highWindowCrossing l r n I
      (bridgeWindowHeight (F ∘ restrictToStripRectangle (l := l) (r := r) h.1)) k} =
    {h | highWindowCrossing l r n I (F ∘ middleStripHeight h.1) k} :=
  Set.ext fun h => highWindowCrossing_congr (bridgeWindowHeight_eq_middleStripHeight F h.1)

theorem stripBridge_clip_eq (l r : ℤ) (I J : Set ℤ) (F : ℤ → ℤ) (b : ℤ) :
    {h : StripHeights (flatStripReference (3 * n)) | StripBridge l r n I J
      (bridgeWindowHeight (F ∘ restrictToStripRectangle (l := l) (r := r) h.1)) b} =
    {h | StripBridge l r n I J (F ∘ middleStripHeight h.1) b} :=
  Set.ext fun h => stripBridge_congr (bridgeWindowHeight_eq_middleStripHeight F h.1)

theorem measurableSet_middleStripCrossingEvent (I : Set ℤ) (F : ℤ → ℤ) (k : ℤ) :
    MeasurableSet (middleStripCrossingEvent (n := n) I F k) := by
  rw [middleStripCrossingEvent_eq_iUnion]
  refine MeasurableSet.iUnion fun j => ?_
  rw [← highWindowCrossing_clip_eq (-(j : ℤ)) j I F k]
  exact (isClopen_strip_window
    (fun h => highWindowCrossing (-(j : ℤ)) j n I (bridgeWindowHeight (F ∘ h)) k)).1.measurableSet

theorem measurableSet_middleStripBridgeEvent (I J : Set ℤ) (F : ℤ → ℤ) (b : ℤ) :
    MeasurableSet (middleStripBridgeEvent (n := n) I J F b) := by
  rw [middleStripBridgeEvent_eq_iUnion]
  refine MeasurableSet.iUnion fun j => ?_
  rw [← stripBridge_clip_eq (-(j : ℤ)) j I J F b]
  exact (isClopen_strip_window
    (fun h => StripBridge (-(j : ℤ)) j n I J (bridgeWindowHeight (F ∘ h)) b)).1.measurableSet

variable {φ : ℕ → ℕ} (hφ : StrictMono φ)
variable (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
  (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
  (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))

include hφ hν in
private theorem middleWindow_crossing_absolute_fkg (hn : 0 < n) {l r : ℤ} (hlr : l ≤ r)
    (I J : Set ℤ) (k : ℤ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    let H (h : StripHeights (flatStripReference (3 * n))) := abs ∘ middleStripHeight h.1
    μ.real {h | highWindowCrossing l r n I (H h) k} *
      μ.real {h | highWindowCrossing l r n J (H h) k} ≤
      μ.real {h | highWindowCrossing l r n I (H h) k ∧ highWindowCrossing l r n J (H h) k} := by
  intro μ H
  let P (I : Set ℤ) (g : stripRectangle l r (3 * n) → ℤ) :=
    highWindowCrossing l r n I (bridgeWindowHeight g) k
  have hm (I : Set ℤ) : Monotone (P I) := by
    intro f g hfg
    exact highWindowCrossing_mono le_rfl le_rfl (fun x _ => bridgeWindowHeight_mono hfg x)
  have h := referenceStripProbability_limit_absolute_fkg (by omega : 0 < 3 * n)
    (flatStripReference_isHeight (3 * n)) (flatStripReference_parity (3 * n))
    (flatStripReference_bound (3 * n)) (fun x => (flatFaceHeight_bounds x.1).1)
    hφ hν hlr (P I) (P J) (hm I) (hm J)
  change μ.real _ * μ.real _ ≤ μ.real _ at h
  rw [show {h : StripHeights (flatStripReference (3 * n)) | P I (fun x => |restrictToStripRectangle h.1 x|)} =
      _ from highWindowCrossing_clip_eq l r I abs k,
    show {h : StripHeights (flatStripReference (3 * n)) | P J (fun x => |restrictToStripRectangle h.1 x|)} =
      _ from highWindowCrossing_clip_eq l r J abs k,
    show {h : StripHeights (flatStripReference (3 * n)) | P I (fun x => |restrictToStripRectangle h.1 x|) ∧
      P J (fun x => |restrictToStripRectangle h.1 x|)} = {h | highWindowCrossing l r n I (H h) k ∧
        highWindowCrossing l r n J (H h) k} from
      Set.ext fun g => and_congr (highWindowCrossing_congr (bridgeWindowHeight_eq_middleStripHeight abs g.1))
        (highWindowCrossing_congr (bridgeWindowHeight_eq_middleStripHeight abs g.1))] at h
  exact h

private theorem flatStripReference_transport {m : ℕ} {d : ℤ} (hd : Even d) :
    flatStripReference m = transportStripHeight d (Equiv.refl ℤ) (flatStripReference m) false := by
  funext x
  change (x.1.1 + x.1.2) % 2 = (x.1.1 + -d + x.1.2) % 2
  have := Int.even_iff.mp hd
  omega

theorem flatStrip_reference_limit_transport_window {m : ℕ} {d : ℤ} (hd : Even d)
    {f : stripFaces m → ℤ} (hf : f = flatStripReference m)
    {ν₀ : ProbabilityMeasure (StripHeights (flatStripReference m))}
    {ν₁ : ProbabilityMeasure (StripHeights f)} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hν₀ : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight m)
      (flatStripReference_parity m) (flatStripReference_bound m) (-(ψ j : ℤ)) (ψ j : ℤ)) atTop (𝓝 ν₀))
    (hg : IsHeightOn (stripFaces m) f) (hgp : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hgb : ∀ x, x.1.2 = 0 → |f x| ≤ (1 : ℤ))
    (hν₁ : Tendsto (fun j => referenceStripProbability hg hgp hgb (-(ψ j : ℤ)) (ψ j : ℤ)) atTop (𝓝 ν₁))
    {l r : ℤ} (hlr : l ≤ r) (P : (stripRectangle l r m → ℤ) → Prop) :
    (ν₀ : Measure (StripHeights (flatStripReference m))).real {p | P (restrictToStripRectangle p.1)} =
      (ν₁ : Measure (StripHeights f)).real
        {p | P (restrictToStripRectangle p.1 ∘ motionRectangle false d l r m)} := by
  have he := hf.trans (flatStripReference_transport hd)
  clear hf
  subst f
  simpa only [Equiv.refl_symm, Equiv.refl_apply, Function.id_comp, Equiv.coe_refl] using
    referenceStripProbability_limit_transport_window false hd (Equiv.refl ℤ) (fun _ _ => rfl)
      (fun _ => rfl) (flatStripReference_isHeight m) (flatStripReference_parity m)
      (flatStripReference_bound m) hψ hν₀ hgb hψ hν₁ hlr P

theorem bridgeWindowHeight_motion_eq {n : ℕ} {l r d : ℤ} (F : ℤ → ℤ)
    (h : stripFaces (3 * n) → ℤ) (x : Lattice) (hx : x ∈ stripRectangle l r n) :
    bridgeWindowHeight (F ∘ restrictToStripRectangle h ∘ motionRectangle false d l r (3 * n)) x =
      F (middleStripHeight h (horizontalShift d x)) := by
  let a : bridgeTallRectangle l r n := ⟨x, hx.1, by
    have hrow : 0 ≤ x.2 ∧ x.2 ≤ (n : ℤ) := hx.2
    change -(n : ℤ) ≤ x.2 ∧ x.2 ≤ 2 * (n : ℤ)
    omega⟩
  let t := motionRectangle false d l r (3 * n) (bridgeTallRectangleShift l r n a)
  change heightOnLattice (fun z : bridgeTallRectangle l r n =>
    F ((restrictToStripRectangle h ∘ motionRectangle false d l r (3 * n))
      (bridgeTallRectangleShift l r n z))) a.1 = F (stripHeightExtension h t.1)
  rw [heightOnLattice_apply, stripHeightExtension_eq_rectangle]
  rfl

include hφ hν in
private theorem middleWindow_crossing_translate_le {l r d : ℤ} (hlr : l ≤ r) (hd : Even d)
    (I : Set ℤ) (F : ℤ → ℤ) (k : ℤ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    μ.real {h | highWindowCrossing l r n I (F ∘ middleStripHeight h.1) k} ≤
      μ.real {h | highWindowCrossing (l + d) (r + d) n {x | x - d ∈ I}
        (F ∘ middleStripHeight h.1) k} := by
  intro μ
  let P (g : stripRectangle l r (3 * n) → ℤ) := highWindowCrossing l r n I (bridgeWindowHeight (F ∘ g)) k
  rw [← highWindowCrossing_clip_eq l r I F k]
  have ht := flatStrip_reference_limit_transport_window hd rfl hφ hν
    (flatStripReference_isHeight (3 * n)) (flatStripReference_parity (3 * n))
    (flatStripReference_bound (3 * n)) hν hlr P
  change μ.real _ = μ.real _ at ht
  rw [show {h : StripHeights (flatStripReference (3 * n)) | highWindowCrossing l r n I
    (bridgeWindowHeight (F ∘ restrictToStripRectangle h.1)) k} =
    {h | P (restrictToStripRectangle h.1)} from rfl, ht]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  rintro h ⟨p, hp, hq, hhigh⟩
  refine ⟨p.horizontalTranslate d, ?_, ?_, fun x hx => ?_⟩
  · change (p.start.1 + d) - d ∈ I
    simpa using hp
  · change (p.finish.1 + d) - d ∈ I
    simpa using hq
  obtain ⟨y, hy, rfl⟩ := (mem_horizontalTranslate_support p d x).mp hx
  obtain ⟨⟨h₁, h₂⟩, hh⟩ := hhigh y hy
  refine ⟨⟨by change l + d < y.1 + d; omega, by change y.1 + d < r + d; omega⟩, ?_⟩
  change k ≤ F (middleStripHeight h.1 (horizontalShift d y))
  rw [← bridgeWindowHeight_motion_eq (d := d) F h.1 y ⟨⟨h₁.le, h₂.le⟩, p.rows y hy⟩]
  exact hh

include hφ hν in
/-- Horizontal translations through an even number of columns preserve
the middle-strip slit probability. -/
theorem middleStrip_crossing_probability_le_translate {d : ℤ} (hd : Even d)
    (I : Set ℤ) (F : ℤ → ℤ) (k : ℤ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    μ.real (middleStripCrossingEvent I F k) ≤
      μ.real (middleStripCrossingEvent {x | x - d ∈ I} F k) := by
  intro μ
  apply le_of_tendsto_of_tendsto' (tendsto_middleCrossing_windows (ν := ν) I F k) tendsto_const_nhds
  intro j
  refine (middleWindow_crossing_translate_le hφ hν (l := -(j : ℤ)) (r := j)
    (by omega) hd I F k).trans (measureReal_mono ?_)
  rintro g ⟨p, hp, hq, hh⟩
  exact ⟨p, hp, hq, fun x hx => (hh x hx).2⟩

include hφ hν in
/-- Translating the two bridge slits by an even displacement
preserves the bridge probability. -/
theorem middleStrip_bridge_probability_le_translate {d : ℤ} (hd : Even d)
    (I J : Set ℤ) (F : ℤ → ℤ) (b : ℤ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    μ.real (middleStripBridgeEvent I J F b) ≤
      μ.real (middleStripBridgeEvent {x | x - d ∈ I} {x | x - d ∈ J} F b) := by
  intro μ
  apply le_of_tendsto_of_tendsto' (tendsto_middleBridge_windows (ν := ν) I J F b) tendsto_const_nhds
  intro j
  let l := -(j : ℤ)
  let r := (j : ℤ)
  let E (g : stripRectangle l r (3 * n) → ℤ) :=
    StripBridge l r n I J (bridgeWindowHeight (F ∘ g)) b
  change μ.real {g | StripBridge l r n I J (F ∘ middleStripHeight g.1) b} ≤ _
  rw [← stripBridge_clip_eq l r I J F b]
  have htr := flatStrip_reference_limit_transport_window hd rfl hφ hν
    (flatStripReference_isHeight (3 * n)) (flatStripReference_parity (3 * n))
    (flatStripReference_bound (3 * n)) hν (by dsimp only [l, r]; omega : l ≤ r) E
  change μ.real _ = μ.real _ at htr
  rw [show {g : StripHeights (flatStripReference (3 * n)) | StripBridge l r n I J
    (bridgeWindowHeight (F ∘ restrictToStripRectangle g.1)) b} =
    {g | E (restrictToStripRectangle g.1)} from rfl, htr]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  rintro g ⟨a, z, p, ha, hz, haI, hzJ, hp⟩
  let e : latticeGraph →g latticeGraph := ⟨horizontalShift d, fun {x y} h => (horizontalShift_adj d x y).mpr h⟩
  refine ⟨horizontalShift d a, horizontalShift d z, p.map e, ha, hz, ?_, ?_, fun x hx => ?_⟩
  · change (a.1 + d) - d ∈ I
    simpa using haI
  · change (z.1 + d) - d ∈ J
    simpa using hzJ
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨hyD, hhigh⟩ := hp y hy
  refine ⟨⟨Set.mem_univ _, hyD.2⟩, ?_⟩
  change b ≤ F (middleStripHeight g.1 (horizontalShift d y))
  rw [← bridgeWindowHeight_motion_eq (d := d) F g.1 y hyD]
  exact hhigh

include hφ hν in
/-- Association for two middle-strip slit crossings of the absolute height. -/
theorem middleStrip_crossing_absolute_fkg (hn : 0 < n) (I J : Set ℤ) (k : ℤ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    μ.real (middleStripCrossingEvent I abs k) * μ.real (middleStripCrossingEvent J abs k) ≤
      μ.real (middleStripCrossingEvent I abs k ∩ middleStripCrossingEvent J abs k) := by
  intro μ
  rw [middleStripCrossingEvent_eq_iUnion I, middleStripCrossingEvent_eq_iUnion J]
  apply measureReal_mul_iUnion_le_inter_of_monotone
  · intro i j hij g hg
    exact highWindowCrossing_mono (by omega) (by omega) (fun _ _ => le_rfl) hg
  · intro i j hij g hg
    exact highWindowCrossing_mono (by omega) (by omega) (fun _ _ => le_rfl) hg
  · intro j
    exact middleWindow_crossing_absolute_fkg hφ hν hn (by omega) I J k

include hφ hν in
/-- DCKMO (3.11) in its probability form on the middle strip.
Heights are absolute and the two slits have width `w`. -/
theorem middleStrip_bridge_probability_ge_two_crossings (hn : 1 < n) (hne : Even (n : ℤ))
    {w K b : ℤ} (hw : 0 < w) (hwidth : 68 * (3 * w) ≤ (n : ℤ)) (hKn : K ≤ (n : ℤ))
    (hK : 7776 ≤ K) (hKe : Even K) (hlevel : (7775 * K + 7775) / 7776 ≤ K - 4 - b) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    let I : Set ℤ := Set.Icc 0 w
    let J : Set ℤ := Set.Icc (2 * w) (3 * w)
    (1 / 31104 : ℝ) * μ.real
      (middleStripCrossingEvent I abs (K - 1) ∩ middleStripCrossingEvent J abs (K - 1)) ≤
      μ.real (middleStripBridgeEvent I J abs b) := by
  intro μ I J
  let U (S : Set ℤ) (j : ℕ) := {g : StripHeights (flatStripReference (3 * n)) |
    highWindowCrossing (-(j : ℤ)) j n S (abs ∘ middleStripHeight g.1) (K - 1)}
  have hm (S : Set ℤ) : Monotone (U S) := by
    intro i j hij h hh
    exact highWindowCrossing_mono (by omega) (by omega) (fun _ _ => le_rfl) hh
  have hU : (⋃ j, U I j ∩ U J j) =
      middleStripCrossingEvent I abs (K - 1) ∩ middleStripCrossingEvent J abs (K - 1) := by
    rw [middleStripCrossingEvent_eq_iUnion I, middleStripCrossingEvent_eq_iUnion J]
    ext g
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨j, hj, hj'⟩
      exact ⟨⟨j, hj⟩, ⟨j, hj'⟩⟩
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact ⟨max i j, hm I (le_max_left _ _) hi, hm J (le_max_right _ _) hj⟩
  have ht : Tendsto (fun j => μ.real (U I j ∩ U J j)) atTop
      (𝓝 (μ.real (middleStripCrossingEvent I abs (K - 1) ∩ middleStripCrossingEvent J abs (K - 1)))) := by
    rw [← hU]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop (fun _ _ hij => Set.inter_subset_inter (hm I hij) (hm J hij)))
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul ht) (tendsto_middleBridge_windows (ν := ν) I J abs b)
  filter_upwards [eventually_gt_atTop ((3 * w).natAbs)] with j hj
  have h := middleWindow_bridge_probability_ge hn hne (l := -(j : ℤ)) (r := j)
    (by omega) (by omega) hw hwidth hKn hK hKe hlevel hφ hν
  change (1 / 31104 : ℝ) * μ.real _ ≤ μ.real _ at h
  have hT : {g : StripHeights (flatStripReference (3 * n)) |
      highWindowCrossing (-(j : ℤ)) j n I (bridgeWindowAbsoluteHeight (restrictToStripRectangle g.1)) (K - 1) ∧
      highWindowCrossing (-(j : ℤ)) j n J (bridgeWindowAbsoluteHeight (restrictToStripRectangle g.1)) (K - 1)}
      = U I j ∩ U J j :=
    Set.ext fun g => and_congr (highWindowCrossing_congr (bridgeWindowHeight_eq_middleStripHeight abs g.1))
      (highWindowCrossing_congr (bridgeWindowHeight_eq_middleStripHeight abs g.1))
  rw [hT] at h
  rw [← stripBridge_clip_eq (n := n) (-(j : ℤ)) j I J abs b]
  exact h

include hφ hν in
/-- The sign comparison holds on the whole middle strip. -/
theorem middleStrip_bridge_sign (hn : 0 < n) (hne : Even (n : ℤ)) {b : ℤ} (hb : 0 < b) (I J : Set ℤ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    μ.real (middleStripBridgeEvent I J abs b) ≤ 2 * μ.real (middleStripBridgeEvent I J id b) := by
  intro μ
  apply le_of_tendsto_of_tendsto' (tendsto_middleBridge_windows (ν := ν) I J abs b)
    (tendsto_const_nhds.mul (tendsto_middleBridge_windows (ν := ν) I J id b))
  intro j
  have h := middleWindow_bridge_sign hn hne (l := -(j : ℤ)) (r := j) (by omega) hb I J hφ hν
  change μ.real _ ≤ 2 * μ.real _ at h
  rw [← stripBridge_clip_eq (n := n) (-(j : ℤ)) j I J abs b,
    ← stripBridge_clip_eq (n := n) (-(j : ℤ)) j I J id b]
  exact h

include hφ hν in
/-- The signed bridge estimate of DCKMO Lemma 3.7 for the even-scale
middle strip, with the thresholds written explicitly. -/
theorem middleStrip_bridge_probability_sq_ge (hn : 1 < n) (hne : Even (n : ℤ))
    {w K b : ℤ} (hw : 0 < w) (hwidth : 68 * (3 * w) ≤ (n : ℤ)) (hKn : K ≤ (n : ℤ))
    (hK : 7776 ≤ K) (hKe : Even K) (hb : 0 < b) (hlevel : (7775 * K + 7775) / 7776 ≤ K - 4 - b) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    let I : Set ℤ := Set.Icc 0 w
    let J : Set ℤ := Set.Icc (2 * w) (3 * w)
    (1 / 62208 : ℝ) * (μ.real (middleStripCrossingEvent I id (K - 1))) ^ 2 ≤
      μ.real (middleStripBridgeEvent I J id b) := by
  intro μ I J
  have hI : μ.real (middleStripCrossingEvent I id (K - 1)) ≤
      μ.real (middleStripCrossingEvent I abs (K - 1)) := by
    refine measureReal_mono ?_ (measure_ne_top μ _)
    rintro g ⟨p, hp, hq, hh⟩
    exact ⟨p, hp, hq, fun x hx => (hh x hx).trans (le_abs_self _)⟩
  have hshift : {x | x - 2 * w ∈ I} = J := by
    ext x
    change (0 ≤ x - 2 * w ∧ x - 2 * w ≤ w) ↔ (2 * w ≤ x ∧ x ≤ 3 * w)
    omega
  have hJ := middleStrip_crossing_probability_le_translate hφ hν (d := 2 * w)
    (even_two_mul w) I abs (K - 1)
  change μ.real _ ≤ μ.real _ at hJ
  rw [hshift] at hJ
  have hprod := mul_le_mul hI (hI.trans hJ) measureReal_nonneg measureReal_nonneg
  have hfkg := middleStrip_crossing_absolute_fkg hφ hν (by omega : 0 < n) I J (K - 1)
  have hmid := middleStrip_bridge_probability_ge_two_crossings hφ hν hn hne hw hwidth hKn hK hKe hlevel
  have hsign := middleStrip_bridge_sign hφ hν (by omega : 0 < n) hne hb I J
  have hh := (mul_le_mul_of_nonneg_left (hprod.trans hfkg) (by norm_num : 0 ≤ (1 / 31104 : ℝ))).trans
    (hmid.trans hsign)
  rw [pow_two]
  linarith only [hh]

include hφ hν in
/-- A concrete choice of a bridge threshold linear in the slit height. -/
theorem middleStrip_bridge_at_divided_height (hne : Even (n : ℤ))
    {w K : ℤ} (hw : 0 < w) (hwidth : 68 * (3 * w) ≤ (n : ℤ)) (hKn : K ≤ (n : ℤ))
    (hK : 124416 ≤ K) (hKe : Even K) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    (1 / 62208 : ℝ) * (μ.real (middleStripCrossingEvent (Set.Icc 0 w) id (K - 1))) ^ 2 ≤
      μ.real (middleStripBridgeEvent (Set.Icc 0 w) (Set.Icc (2 * w) (3 * w)) id (K / 15552)) :=
  middleStrip_bridge_probability_sq_ge hφ hν (by omega) hne hw hwidth hKn
    (by omega) hKe (by omega) (by omega)

end Limit

end SquareIce.RaySpinka.DCKMOBoundaryPushing
