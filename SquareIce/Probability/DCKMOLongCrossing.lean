import SquareIce.Probability.DCKMOMiddleStripEndpoints
import SquareIce.Probability.DCKMOLongCrossingGeometry

/-!
# Long crossings from signed middle-strip bridges

Using association of the signed heights and a chain of translated
bridges, we prove the aligned-slit lower bound of DCKMO (3.13)
(DOI 10.4171/JEMS/1436) at even strip heights and slit widths.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Set Filter MeasureTheory Topology SimpleGraph
open SquareIce Environment InfiniteVolume SquareIce.RaySpinkaGeneralHeight
open SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing
open SlitCrossingFamilies

/-- Measurability of the existence of an ordinary high walk in a specified domain. -/
theorem measurableSet_middleStrip_highWalk {n : ℕ} (D A B : Set Lattice) (b : ℤ) :
    MeasurableSet {g : StripHeights (flatStripReference (3 * n)) |
      ∃ a z : Lattice, ∃ p : latticeGraph.Walk a z, a ∈ A ∧ z ∈ B ∧
        ∀ x ∈ p.support, x ∈ D ∧ b ≤ middleStripHeight g.1 x} := by
  classical
  let Ω := StripHeights (flatStripReference (3 * n))
  let _ : ∀ a z : Lattice, Countable (latticeGraph.Walk a z) := fun a z =>
    (Walk.edges_injective (G := latticeGraph) (u := a) (v := z)).countable
  have hconst (P : Prop) : MeasurableSet {g : Ω | P} := by by_cases h : P <;> simp [h]
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun p => ?_
  have hp (x : Lattice) : MeasurableSet {g : Ω | x ∈ D ∧ b ≤ middleStripHeight g.1 x} :=
    (hconst _).inter (measurable_stripHeightExtension_eval (x.1, x.2 + n) measurableSet_Ici)
  have hm : MeasurableSet {g : Ω | ∀ x ∈ p.support, x ∈ D ∧ b ≤ middleStripHeight g.1 x} := by
    have h := MeasurableSet.iInter (fun x : {x : Lattice // x ∈ p.support} => hp x.1)
    convert h using 1
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
  exact (hconst _).inter ((hconst _).inter hm)

theorem measurableSet_middleStrip_longCrossing {n : ℕ} (l r b : ℤ) :
    MeasurableSet {g : StripHeights (flatStripReference (3 * n)) |
      StripLongCrossing l r n (middleStripHeight g.1) b} :=
  measurableSet_middleStrip_highWalk (stripRectangle l r n) {x | x.1 = l} {x | x.1 = r} b

section Limit

variable {n : ℕ} {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))} {φ : ℕ → ℕ}
variable (hφ : StrictMono φ)
variable (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
  (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
  (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))

include hφ hν in
/-- Any finite collection of signed bridges is positively associated. -/
theorem middleStrip_bridgeEvents_fkg {ι : Type*} (s : Finset ι) (I J : ι → Set ℤ) (b : ℤ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    (∏ i ∈ s, μ.real (middleStripBridgeEvent (I i) (J i) id b)) ≤
      μ.real {g | ∀ i ∈ s, g ∈ middleStripBridgeEvent (I i) (J i) id b} := by
  classical
  intro μ
  let Ω := StripHeights (flatStripReference (3 * n))
  let B (i : ι) := middleStripBridgeEvent (n := n) (I i) (J i) id b
  let P (j : ℕ) (i : ι) (h : stripRectangle (-(j : ℤ)) j (3 * n) → ℤ) :=
    StripBridge (-(j : ℤ)) j n (I i) (J i) (bridgeWindowHeight h) b
  let A (j : ℕ) (i : ι) : Set Ω := {g | P j i (restrictToStripRectangle g.1)}
  have hA (j : ℕ) (i : ι) :
      A j i = {g | StripBridge (-(j : ℤ)) j n (I i) (J i) (id ∘ middleStripHeight g.1) b} :=
    stripBridge_clip_eq (-(j : ℤ)) j (I i) (J i) id b
  have ht (i : ι) : Tendsto (fun j => μ.real (A j i)) atTop (𝓝 (μ.real (B i))) := by
    simpa only [hA] using tendsto_middleBridge_windows (ν := ν) (I i) (J i) id b
  have hmono (j : ℕ) (i : ι) : Monotone (P j i) := by
    rintro f h hfh ⟨a, z, p, ha, hz, haI, hzJ, hp⟩
    exact ⟨a, z, p, ha, hz, haI, hzJ, fun x hx => ⟨(hp x hx).1, (hp x hx).2.trans
      (bridgeWindowHeight_mono hfh x)⟩⟩
  have hfinite (j : ℕ) (t : Finset ι) :
      (∏ i ∈ t, μ.real (A j i)) ≤ μ.real {g | ∀ i ∈ t, g ∈ A j i} := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      have hif : {g | ∀ k ∈ insert i t, g ∈ A j k} =
          A j i ∩ {g | ∀ k ∈ t, g ∈ A j k} := by
        ext g
        change (∀ k ∈ insert i t, g ∈ A j k) ↔ g ∈ A j i ∧ ∀ k ∈ t, g ∈ A j k
        rw [Finset.forall_mem_insert]
      have h := referenceStripProbability_limit_monotone_fkg (flatStripReference_isHeight (3 * n))
        (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n)) hφ hν
        (P j i) (fun f => ∀ k ∈ t, P j k f) (hmono j i)
        (fun _ _ hle hg k hk => hmono j k hle (hg k hk))
      rw [Finset.prod_insert hi, hif]
      exact (mul_le_mul_of_nonneg_left ih measureReal_nonneg).trans h
  apply le_of_tendsto_of_tendsto' (tendsto_finsetProd _ (fun i _ => ht i)) tendsto_const_nhds
  intro j
  refine (hfinite j s).trans (measureReal_mono ?_ (measure_ne_top μ _))
  intro g hg i hi
  have hh := hg i hi
  rw [hA] at hh
  obtain ⟨a, z, p, ha, hz, haI, hzJ, hp⟩ := hh
  exact ⟨a, z, p, ha, hz, haI, hzJ, fun x hx => ⟨⟨Set.mem_univ _, (hp x hx).1.2⟩, (hp x hx).2⟩⟩

include hφ hν in
/-- The signed long crossing bound in terms of a single aligned slit.
There are `m + 1` bridges and the two target columns are that many
slit widths apart. -/
theorem middleStrip_longCrossing_probability_ge (hne : Even (n : ℤ))
    {w K : ℤ} (hw : 0 < w) (hwe : Even w) (hwidth : 68 * (3 * w) ≤ (n : ℤ)) (hKn : K ≤ (n : ℤ))
    (hK : 124416 ≤ K) (hKe : Even K) (m : ℕ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    let P := (1 / 62208 : ℝ) * (μ.real (middleStripCrossingEvent (Set.Icc 0 w) id (K - 1))) ^ 2
    P ^ (m + 1) ≤ μ.real {g | StripLongCrossing w (((m : ℤ) + 2) * w) n (middleStripHeight g.1) (K / 15552)} := by
  intro μ P
  let B (i : ℕ) := middleStripBridgeEvent (n := n) (stripBridgeSlit w i) (stripBridgeSlit w (i + 2)) id (K / 15552)
  have hB (i : ℕ) : P ≤ μ.real (B i) := by
    have h := middleStrip_bridge_at_divided_height hφ hν hne hw hwidth hKn hK hKe
    have ht := middleStrip_bridge_probability_le_translate hφ hν (d := (i : ℤ) * w)
      (hwe.mul_left _) (Set.Icc 0 w) (Set.Icc (2 * w) (3 * w)) id (K / 15552)
    have hi₀ : {x : ℤ | x - (i : ℤ) * w ∈ Set.Icc 0 w} = stripBridgeSlit w i := by
      ext x
      change (0 ≤ x - (i : ℤ) * w ∧ x - (i : ℤ) * w ≤ w) ↔
        ((i : ℤ) * w ≤ x ∧ x ≤ ((i : ℤ) + 1) * w)
      rw [add_mul, one_mul]
      omega
    have hi₂ : {x : ℤ | x - (i : ℤ) * w ∈ Set.Icc (2 * w) (3 * w)} = stripBridgeSlit w (i + 2) := by
      ext x
      change (2 * w ≤ x - (i : ℤ) * w ∧ x - (i : ℤ) * w ≤ 3 * w) ↔
        (((i + 2 : ℕ) : ℤ) * w ≤ x ∧ x ≤ (((i + 2 : ℕ) : ℤ) + 1) * w)
      rw [Nat.cast_add, Nat.cast_ofNat, add_assoc, show (2 : ℤ) + 1 = 3 by norm_num, add_mul, add_mul]
      omega
    rw [hi₀, hi₂] at ht
    exact h.trans ht
  let s := Finset.range (m + 1)
  have hprod : P ^ (m + 1) ≤ ∏ i ∈ s, μ.real (B i) := by
    rw [← Finset.card_range (m + 1), ← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro i hi
      exact mul_nonneg (by norm_num) (sq_nonneg _)
    · intro i hi
      exact hB i
  refine hprod.trans ((middleStrip_bridgeEvents_fkg hφ hν s (stripBridgeSlit w)
    (fun i => stripBridgeSlit w (i + 2)) (K / 15552)).trans (measureReal_mono ?_ (measure_ne_top μ _)))
  intro g hg
  exact stripLongCrossing_of_consecutive_bridges hw.le (middleStripHeight g.1) m
    (fun i hi => hg i (Finset.mem_range.mpr (by omega)))

include hφ hν in
/-- The long-crossing estimate at even scales in terms of a clipped
crossing from the bottom slit to any point on the top row. -/
theorem middleStrip_longCrossing_probability_ge_topRow (hne : Even (n : ℤ))
    {w K : ℤ} (hw : 0 < w) (hwe : Even w) (hwidth : 68 * (3 * w) ≤ (n : ℤ)) (hKn : K ≤ (n : ℤ))
    (hK : 124416 ≤ K) (hKe : Even K) (m : ℕ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    let P := μ.real (middleStripCrossingBetweenEvent (Set.Icc 0 w) Set.univ (K - 1))
    ((1 / 62208 : ℝ) * (P / 3) ^ 4) ^ (m + 1) ≤
      μ.real {g | StripLongCrossing w (((m : ℤ) + 2) * w) n (middleStripHeight g.1) (K / 15552)} := by
  intro μ P
  have h := middleStrip_aligned_slit_probability_ge_topRow_sq hφ hν (by omega : 0 < n) hne w (K - 1)
  have hfour := pow_le_pow_left₀ (sq_nonneg (P / 3)) h 2
  rw [← pow_mul] at hfour
  have hbase := mul_le_mul_of_nonneg_left hfour (by norm_num : (0 : ℝ) ≤ 1 / 62208)
  exact (pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg (div_nonneg measureReal_nonneg (by norm_num)) _))
    hbase (m + 1)).trans (middleStrip_longCrossing_probability_ge hφ hν hne hw hwe hwidth hKn hK hKe m)

include hφ hν in
/-- Horizontal translations by an even number of columns preserve
long-crossing probabilities in the flat strip limit. -/
theorem middleStrip_longCrossing_translate_le {l r d : ℤ} (hlr : l ≤ r) (hd : Even d) (b : ℤ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    μ.real {g | StripLongCrossing l r n (middleStripHeight g.1) b} ≤
      μ.real {g | StripLongCrossing (l + d) (r + d) n (middleStripHeight g.1) b} := by
  intro μ
  let P (h : stripRectangle l r (3 * n) → ℤ) := StripLongCrossing l r n (bridgeWindowHeight h) b
  have hE : {g : StripHeights (flatStripReference (3 * n)) | StripLongCrossing l r n (middleStripHeight g.1) b} =
      {g | P (restrictToStripRectangle g.1)} := by
    ext g
    have he (x : Lattice) (hx : x ∈ stripRectangle l r n) :
        bridgeWindowHeight (restrictToStripRectangle g.1) x = middleStripHeight g.1 x :=
      bridgeWindowHeight_eq_middleStripHeight id g.1 x hx
    constructor <;> rintro ⟨a, z, p, ha, hz, hp⟩ <;>
      refine ⟨a, z, p, ha, hz, fun x hx => ⟨(hp x hx).1, ?_⟩⟩
    · rw [he x (hp x hx).1]
      exact (hp x hx).2
    · rw [← he x (hp x hx).1]
      exact (hp x hx).2
  rw [hE]
  have h := flatStrip_reference_limit_transport_window hd rfl hφ hν
    (flatStripReference_isHeight (3 * n)) (flatStripReference_parity (3 * n))
    (flatStripReference_bound (3 * n)) hν hlr P
  change μ.real _ = μ.real _ at h
  rw [h]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  rintro g ⟨a, z, p, ha, hz, hp⟩
  let e : latticeGraph →g latticeGraph := ⟨horizontalShift d, fun {x y} h => (horizontalShift_adj d x y).mpr h⟩
  refine ⟨horizontalShift d a, horizontalShift d z, p.map e, ?_, ?_, fun x hx => ?_⟩
  · change a.1 + d = l + d
    rw [ha]
  · change z.1 + d = r + d
    rw [hz]
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨hyD, hh⟩ := hp y hy
  refine ⟨⟨⟨add_le_add_left hyD.1.1 d, add_le_add_left hyD.1.2 d⟩, hyD.2⟩, ?_⟩
  change b ≤ id (middleStripHeight g.1 (horizontalShift d y))
  rw [← bridgeWindowHeight_motion_eq (d := d) id g.1 y hyD]
  exact hh

end Limit

end SquareIce.RaySpinka.DCKMOBoundaryPushing
