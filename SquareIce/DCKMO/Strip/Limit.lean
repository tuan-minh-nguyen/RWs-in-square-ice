import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.Lemmas
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Distributions.Uniform
import SquareIce.DCKMO.Strip.Comparison
import SquareIce.DCKMO.Comparison.HeightRestriction

/-!
# The infinite strip at square ice

The uniform finite-rectangle laws with fixed rows converge on every finite
set to a single probability measure on the admissible strip heights.
The convergence is uniform in the admissible side conditions. This is
the square-ice case of the strip exhaustion in Duminil-Copin, Karrila,
Manolescu and Oulamara, Section 3.1, DOI 10.4171/JEMS/1436.
-/

set_option autoImplicit false
set_option warningAsError true

open Filter MeasureTheory Set Topology
open scoped ENNReal
open SquareIce.RaySpinkaGeneralHeight

namespace SquareIce.DCKMOStripBoundary

/-- The four sides of a finite strip rectangle, including the two fixed rows. -/
def stripRectangleBoundary (l r : ℤ) (n : ℕ) : Set (stripRectangle l r n) :=
  {x | x.1 ∈ stripBoundary n ∨ x.1.1 = l ∨ x.1.1 = r}

/-- All heights on the infinite strip with the two prescribed rows. -/
abbrev StripHeights {n : ℕ} (ref : stripFaces n → ℤ) :=
  heightsWithTrace (Subtype.val ⁻¹' stripBoundary n) ref

private theorem isClosed_stripHeights {n : ℕ} (ref : stripFaces n → ℤ) :
    IsClosed (StripHeights ref) := by
  simp only [StripHeights, heightsWithTrace, IsHeightOn, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => ?_).inter
    ((isClosed_iInter fun x => ?_).inter (isClosed_iInter fun x => isClosed_iInter fun _ => ?_))
  · have hc : Continuous (fun f : stripFaces n → ℤ => (f x, f y)) :=
      (continuous_apply x).prodMk (continuous_apply y)
    exact (isClosed_discrete {p : ℤ × ℤ | |p.1 - p.2| = 1}).preimage hc
  · have hc : Continuous (fun f : stripFaces n → ℤ => f x) := continuous_apply x
    exact (isClosed_discrete {z : ℤ | z ≡ x.1.1 + x.1.2 [ZMOD 2]}).preimage hc
  · exact isClosed_eq (continuous_apply x) continuous_const

private theorem compactSpace_stripHeights {n M : ℕ} {ref : stripFaces n → ℤ}
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ)) : CompactSpace (StripHeights ref) := by
  apply isCompact_iff_compactSpace.mp
  have hc : IsCompact {f : stripFaces n → ℤ | ∀ x, f x ∈ Set.Icc
      (-((M : ℤ) + n)) ((M : ℤ) + n)} :=
    isCompact_pi_infinite fun _ => (Set.finite_Icc _ _).isCompact
  apply hc.of_isClosed_subset (isClosed_stripHeights ref)
  intro f hf x
  apply abs_le.mp
  apply abs_height_le_of_bounded_bottom hf.1
  intro y hy
  rw [hf.2.2 y (Or.inl hy)]
  exact hbound y hy

/-- Restrict the strip height to a finite rectangle. -/
abbrev restrictToStripRectangle {l r : ℤ} {n : ℕ} (f : stripFaces n → ℤ) :
    stripRectangle l r n → ℤ :=
  f ∘ Set.inclusion (stripRectangle_subset_stripFaces l r n)

private theorem restrictToStripRectangle_mem {l r : ℤ} {n : ℕ} {f : stripFaces n → ℤ}
    (hf : IsHeightOn (stripFaces n) f) (hp : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2]) :
    restrictToStripRectangle (l := l) (r := r) f ∈
      heightsWithTrace (stripRectangleBoundary l r n) (restrictToStripRectangle f) :=
  ⟨fun {_ _} h => hf h, fun x => hp (Set.inclusion (stripRectangle_subset_stripFaces l r n) x),
    fun _ _ => rfl⟩

/-- Every event on a finite strip rectangle is clopen in the product topology. -/
theorem isClopen_strip_window {n : ℕ} {ref : stripFaces n → ℤ} {u v : ℤ}
    (E : (stripRectangle u v n → ℤ) → Prop) :
    IsClopen {h : StripHeights ref | E (restrictToStripRectangle h.1)} := by
  have _ : Finite (stripRectangle u v n) :=
    (Set.finite_Icc u v).prod (Set.finite_Icc (0 : ℤ) n)
  have hd : DiscreteTopology (stripRectangle u v n → ℤ) := inferInstance
  have hc : Continuous (fun h : StripHeights ref => restrictToStripRectangle (l := u) (r := v) h.1) :=
    continuous_pi fun x =>
      (continuous_apply (Set.inclusion (stripRectangle_subset_stripFaces u v n) x)).comp continuous_subtype_val
  exact (isClopen_discrete {g | E g}).preimage hc

private theorem stripRectangle_side_of_adjacent_outside {l r : ℤ} {n : ℕ}
    {U : Set (ℤ × ℤ)} (hU : U ⊆ stripFaces n)
    (x : stripRectangle l r n) (y : U) (hy : y.1 ∉ stripRectangle l r n)
    (hxy : ColoringAdjacent x.1 y.1) : x.1.1 = l ∨ x.1.1 = r := by
  have hy' : y.1.1 ∉ Set.Icc l r := fun hy' => hy ⟨hy', (hU y.2).2⟩
  have hx := x.2.1
  simp only [ColoringAdjacent, east, north, Prod.ext_iff] at hxy
  simp only [Set.mem_Icc, not_and_or, not_le] at hx hy'
  rcases hxy with h | h | h | h <;> omega

private noncomputable def extendStripRectangle {l r : ℤ} {n : ℕ} {ref : stripFaces n → ℤ}
    (href : IsHeightOn (stripFaces n) ref) (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (p : heightsWithTrace (stripRectangleBoundary l r n) (restrictToStripRectangle ref)) :
    StripHeights ref := by
  have h := pasteHeight_valid (stripRectangle_subset_stripFaces l r n) (stripRectangleBoundary l r n)
    (fun x y hy hxy => Or.inr (stripRectangle_side_of_adjacent_outside Set.Subset.rfl x y hy hxy))
    href p.2.1 hpar p.2.2.1 p.2.2.2
  refine ⟨pasteHeight ref p.1, h.1, h.2, ?_⟩
  intro x hx
  by_cases hD : x.1 ∈ stripRectangle l r n
  · rw [show x = Set.inclusion (stripRectangle_subset_stripFaces l r n) ⟨x.1, hD⟩ from rfl,
      pasteHeight_apply_inside]
    exact p.2.2.2 _ (Or.inl hx)
  · exact pasteHeight_apply_outside ref p.1 x hD

private theorem extendStripRectangle_apply {l r : ℤ} {n : ℕ} {ref : stripFaces n → ℤ}
    (href : IsHeightOn (stripFaces n) ref) (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (p : heightsWithTrace (stripRectangleBoundary l r n) (restrictToStripRectangle ref))
    (x : stripRectangle l r n) : (extendStripRectangle href hpar p).1
      (Set.inclusion (stripRectangle_subset_stripFaces l r n) x) = p.1 x :=
  pasteHeight_apply_inside (stripRectangle_subset_stripFaces l r n) ref p.1 x

private noncomputable def finiteUniformProbability (α : Type*) [MeasurableSpace α]
    [Finite α] [Nonempty α] : ProbabilityMeasure α :=
  let _ : Fintype α := Fintype.ofFinite α
  ⟨(PMF.uniformOfFintype α).toMeasure, inferInstance⟩

private theorem finiteUniformProbability_real {α : Type*} [MeasurableSpace α] [Finite α] [Nonempty α]
    {A : Set α} (hA : MeasurableSet A) :
    (finiteUniformProbability α : Measure α).real A = finiteUniformMass (· ∈ A) := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype A := Fintype.ofFinite A
  unfold finiteUniformProbability
  change ((PMF.uniformOfFintype α).toMeasure A).toReal = _
  rw [PMF.toMeasure_uniformOfFintype_apply A hA, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  rfl

/-- Uniform height law on the rectangle with the reference trace, extended
by the same reference height outside the rectangle. -/
noncomputable def referenceStripProbability {n M : ℕ} {ref : stripFaces n → ℤ}
    (href : IsHeightOn (stripFaces n) ref) (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ)) (l r : ℤ) :
    ProbabilityMeasure (StripHeights ref) := by
  let A := heightsWithTrace (stripRectangleBoundary l r n) (restrictToStripRectangle ref)
  let _ : Finite A := finite_heightsWithTrace_strip (fun _ hx => Or.inl (Or.inl hx))
    (fun x hx => hbound (Set.inclusion (stripRectangle_subset_stripFaces l r n) x) hx)
  let _ : Nonempty A := ⟨⟨restrictToStripRectangle ref, restrictToStripRectangle_mem href hpar⟩⟩
  have _ : Finite (stripRectangle l r n) := (Set.finite_Icc l r).prod (Set.finite_Icc (0 : ℤ) n)
  have _ : DiscreteTopology (stripRectangle l r n → ℤ) := inferInstance
  exact (finiteUniformProbability A).map
    (continuous_of_discreteTopology (f := extendStripRectangle href hpar)).measurable.aemeasurable

/-- On every contained window the reference law is the exact normalized
count of admissible finite heights satisfying the event. -/
theorem referenceStripProbability_window {n M : ℕ} {ref : stripFaces n → ℤ}
    (href : IsHeightOn (stripFaces n) ref) (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {l r u v : ℤ} (hl : l ≤ u) (hr : v ≤ r) (E : (stripRectangle u v n → ℤ) → Prop) :
    let A := heightsWithTrace (stripRectangleBoundary l r n) (restrictToStripRectangle ref)
    let i := Set.inclusion (stripRectangle_subset n hl hr)
    (referenceStripProbability href hpar hbound l r : Measure (StripHeights ref)).real
      {h | E (restrictToStripRectangle h.1)} =
      (Nat.card {p : A // E (p.1 ∘ i)} : ℝ) / (Nat.card A : ℝ) := by
  intro A i
  let _ : Finite A := finite_heightsWithTrace_strip (fun _ hx => Or.inl (Or.inl hx))
    (fun x hx => hbound (Set.inclusion (stripRectangle_subset_stripFaces l r n) x) hx)
  let _ : Nonempty A := ⟨⟨restrictToStripRectangle ref, restrictToStripRectangle_mem href hpar⟩⟩
  have hE := (isClopen_strip_window (ref := ref) E).1.measurableSet
  have _ : Finite (stripRectangle l r n) := (Set.finite_Icc l r).prod (Set.finite_Icc (0 : ℤ) n)
  have _ : DiscreteTopology (stripRectangle l r n → ℤ) := inferInstance
  unfold referenceStripProbability
  rw [ProbabilityMeasure.toMeasure_map, measureReal_def,
      Measure.map_apply (continuous_of_discreteTopology (f := extendStripRectangle href hpar)).measurable hE]
  rw [← measureReal_def, finiteUniformProbability_real (MeasurableSet.preimage hE (by
    exact (continuous_of_discreteTopology (f := extendStripRectangle href hpar)).measurable))]
  have h (p : A) : restrictToStripRectangle (l := u) (r := v) (extendStripRectangle href hpar p).1 =
      p.1 ∘ i := funext fun x => extendStripRectangle_apply href hpar p (i x)
  simp only [finiteUniformMass, Set.mem_preimage, Set.mem_ofPred_eq, h]
  rfl

/-- Compactness gives a subsequential weak limit of the exact finite
reference-boundary laws on the centred rectangles. -/
theorem exists_referenceStripProbability_subseq {n M : ℕ} {ref : stripFaces n → ℤ}
    (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ)) :
    ∃ (μ : ProbabilityMeasure (StripHeights ref)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j => referenceStripProbability href hpar hbound
        (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 μ) := by
  let _ := compactSpace_stripHeights hbound
  exact SeqCompactSpace.tendsto_subseq
    (fun j : ℕ => referenceStripProbability href hpar hbound (-(j : ℤ)) (j : ℤ))


private theorem stripProbability_ext {n : ℕ} {ref : stripFaces n → ℤ}
    {μ ν : ProbabilityMeasure (StripHeights ref)}
    (h : ∀ (u v : ℤ), u ≤ v → ∀ E : (stripRectangle u v n → ℤ) → Prop,
      (μ : Measure (StripHeights ref)).real {p | E (restrictToStripRectangle p.1)} =
        (ν : Measure (StripHeights ref)).real {p | E (restrictToStripRectangle p.1)}) :
    μ = ν := by
  classical
  let e : StripHeights ref → (stripFaces n → ℤ) := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe (isClosed_stripHeights ref).measurableSet
  let P (I : Finset (stripFaces n)) := ((μ : Measure (StripHeights ref)).map e).map I.restrict
  have hP : IsProjectiveLimit ((μ : Measure (StripHeights ref)).map e) P := fun _ => rfl
  have hν : IsProjectiveLimit ((ν : Measure (StripHeights ref)).map e) P := by
    intro I
    have hm : Measurable (I.restrict : (stripFaces n → ℤ) → I → ℤ) :=
      measurable_pi_lambda _ (fun x => measurable_pi_apply x.1)
    apply Measure.ext
    intro A hA
    dsimp only [P]
    rw [Measure.map_apply hm hA, Measure.map_apply hm hA,
      Measure.map_apply he.measurable (hm hA), Measure.map_apply he.measurable (hm hA)]
    let N := ∑ x ∈ I, x.1.1.natAbs
    have hN (x : I) : x.1.1.1 ∈ Set.Icc (-(N : ℤ)) (N : ℤ) := by
      have hx : x.1.1.1.natAbs ≤ N :=
        Finset.single_le_sum (f := fun y : stripFaces n => y.1.1.natAbs) (fun _ _ => Nat.zero_le _) x.2
      have hx' : |x.1.1.1| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hx
      exact abs_le.mp hx'
    let E (w : stripRectangle (-(N : ℤ)) (N : ℤ) n → ℤ) :=
      (fun x : I => w ⟨x.1.1, hN x, x.1.2.2⟩) ∈ A
    have hE := h (-(N : ℤ)) (N : ℤ) (by omega) E
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact hE.symm
  apply ProbabilityMeasure.toMeasure_injective
  exact he.map_injective (hP.unique hν)

private theorem stripGeometricBound_tendsto_zero (n M : ℕ) :
    Tendsto (fun k : ℕ => 2 * (1 - stripReferenceMass n M ^ 2) ^ k) atTop (𝓝 0) := by
  have hp := stripReferenceMass_pos n M
  have hle := stripReferenceMass_le_one n M
  have h₀ : 0 ≤ 1 - stripReferenceMass n M ^ 2 :=
    sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hp.le hle 2)
  have h₁ : 1 - stripReferenceMass n M ^ 2 < 1 := sub_lt_self 1 (pow_pos hp 2)
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).const_mul 2

/-- A weak strip limit approximates every exact finite filling with the
same row trace whenever the observation lies inside the specified buffer. -/
theorem referenceStripProbability_limit_window_comparison {n M : ℕ} {ref : stripFaces n → ℤ}
    (href : IsHeightOn (stripFaces n) ref) (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {μ : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 μ)) :
      ∀ (u v : ℤ), u ≤ v → ∀ (k : ℕ) (E : (stripRectangle u v n → ℤ) → Prop),
        let s := u - stripBlockSpacing n M * (k : ℤ)
        let t := v + stripBlockSpacing n M * (k : ℤ)
        ∀ (l r : ℤ) (hls : l ≤ s) (htr : t ≤ r)
          (S : Set (stripRectangle l r n)) (f : stripRectangle l r n → ℤ),
          (∀ x, x.1 ∈ stripBoundary n → x ∈ S ∧ f x = restrictToStripRectangle ref x) →
          (∀ x ∈ S, x.1.1 ∈ Set.Icc s t → x.1 ∈ stripBoundary n) →
          Nonempty (heightsWithTrace S f) →
          let hl : l ≤ u := hls.trans (sub_le_self _ (mul_nonneg (stripBlockSpacing_pos n M).le (by positivity)))
          let hr : v ≤ r := (le_add_of_nonneg_right (mul_nonneg (stripBlockSpacing_pos n M).le (by positivity))).trans htr
          let i := Set.inclusion (stripRectangle_subset n hl hr)
          let A := heightsWithTrace S f
          |(Nat.card {p : A // E (p.1 ∘ i)} : ℝ) / (Nat.card A : ℝ) -
            (μ : Measure (StripHeights ref)).real {p | E (restrictToStripRectangle p.1)}| ≤
            2 * (1 - stripReferenceMass n M ^ 2) ^ k := by
  let μs (j : ℕ) := referenceStripProbability href hpar hbound (-(j : ℤ)) (j : ℤ)
  intro u v huv k E s t l r hls htr S f hrows hfixed hne hl hr i A
  have hsu : s ≤ u := sub_le_self _ (mul_nonneg (stripBlockSpacing_pos n M).le (by positivity))
  have hvt : v ≤ t := le_add_of_nonneg_right (mul_nonneg (stripBlockSpacing_pos n M).le (by positivity))
  let _ : Nonempty A := hne
  let _ : Finite A := finite_heightsWithTrace_strip (fun x hx => (hrows x (Or.inl hx)).1)
    (fun x hx => by rw [(hrows x (Or.inl hx)).2]; exact hbound _ hx)
  let C : Set (StripHeights ref) := {h | E (restrictToStripRectangle h.1)}
  have hC : IsClopen C := isClopen_strip_window E
  have htend : Tendsto (fun j => (μs (φ j) : Measure (StripHeights ref)).real C) atTop
      (𝓝 ((μ : Measure (StripHeights ref)).real C)) := by
    have h := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hlim hC
    simpa only [Function.comp_def, measureReal_def,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal] using
      (NNReal.continuous_coe.tendsto _).comp h
  apply le_of_tendsto (tendsto_const_nhds.sub htend).abs
  filter_upwards [eventually_gt_atTop (s.natAbs + t.natAbs)] with j hj
  let m := φ j
  have hm : s.natAbs + t.natAbs < m := hj.trans_le hφ.le_apply
  have hsl : -(m : ℤ) < s := by
    have h := (abs_le.mp (le_of_eq (Int.abs_eq_natAbs s))).1
    omega
  have hrt : t < (m : ℤ) := by have h : t ≤ (t.natAbs : ℤ) := Int.le_natAbs; omega
  let T := stripRectangleBoundary (-(m : ℤ)) (m : ℤ) n
  let g := restrictToStripRectangle (l := -(m : ℤ)) (r := (m : ℤ)) ref
  let _ : Nonempty (heightsWithTrace T g) := ⟨⟨g, restrictToStripRectangle_mem href hpar⟩⟩
  let _ : Finite (heightsWithTrace T g) := finite_heightsWithTrace_strip (fun _ hx => Or.inl (Or.inl hx))
    (fun x hx => hbound (Set.inclusion (stripRectangle_subset_stripFaces (-(m : ℤ)) (m : ℤ) n) x) hx)
  have hb := abs_sub_finiteUniformMass_strip_of_clearance (S := S) (T := T) (f := f) (g := g)
    href hpar hbound hrows (fun _ hx => ⟨Or.inl hx, rfl⟩) huv k E
    hls htr hsl.le hrt.le hsu hvt hfixed
    (fun x hx hst => hx.resolve_right (by have := hst.1; have := hst.2; omega))
  change |(Nat.card {p : A // E (p.1 ∘ i)} : ℝ) / (Nat.card A : ℝ) -
    (μs m : Measure (StripHeights ref)).real C| ≤ _
  rw [referenceStripProbability_window href hpar hbound (hsl.le.trans hsu) (hvt.trans hrt.le) E]
  exact hb

/-- Any exhausting sequence of rectangles with the same two fixed
rows has the same limiting probabilities for events on a fixed
rectangle, even when its vertical sides are read from a different
reference height. -/
theorem referenceStripProbability_tendsto_window_of_rows {n M : ℕ}
    {ref g : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    (hg : IsHeightOn (stripFaces n) g) (hgpar : ∀ x, g x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hrows : ∀ x : stripFaces n, x.1 ∈ stripBoundary n → g x = ref x)
    (l r : ℕ → ℤ) (hl : Tendsto l atTop atBot) (hr : Tendsto r atTop atTop)
    {u v : ℤ} (huv : u ≤ v) (E : (stripRectangle u v n → ℤ) → Prop) :
    let hgb (x : stripFaces n) (hx : x.1.2 = 0) : |g x| ≤ (M : ℤ) := by
      rw [hrows x (Or.inl hx)]
      exact hbound x hx
    Tendsto (fun j => (referenceStripProbability hg hgpar hgb (l j) (r j) :
      Measure (StripHeights g)).real {p | E (restrictToStripRectangle p.1)})
      atTop (𝓝 ((ν : Measure (StripHeights ref)).real {p | E (restrictToStripRectangle p.1)})) := by
  intro hgb
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.1 (stripGeometricBound_tendsto_zero n M)) ε hε).exists
  let s := u - stripBlockSpacing n M * (k : ℤ)
  let t := v + stripBlockSpacing n M * (k : ℤ)
  filter_upwards [tendsto_atBot.1 hl (s - 1), tendsto_atTop.1 hr (t + 1)] with j hlj hrj
  have hls : l j ≤ s := hlj.trans (by omega)
  have htr : t ≤ r j := (by omega : t ≤ t + 1).trans hrj
  have hsu : s ≤ u := sub_le_self _ (mul_nonneg (stripBlockSpacing_pos n M).le (by positivity))
  have hvt : v ≤ t := le_add_of_nonneg_right (mul_nonneg (stripBlockSpacing_pos n M).le (by positivity))
  let S := stripRectangleBoundary (l j) (r j) n
  let f := restrictToStripRectangle (l := l j) (r := r j) g
  have hrow (x : stripRectangle (l j) (r j) n) (hx : x.1 ∈ stripBoundary n) :
      x ∈ S ∧ f x = restrictToStripRectangle ref x :=
    ⟨Or.inl hx, hrows (Set.inclusion (stripRectangle_subset_stripFaces (l j) (r j) n) x) hx⟩
  have hfix (x : stripRectangle (l j) (r j) n) (hx : x ∈ S) (hxt : x.1.1 ∈ Set.Icc s t) :
      x.1 ∈ stripBoundary n :=
    hx.resolve_right (by have := hxt.1; have := hxt.2; omega)
  have hnonempty : Nonempty (heightsWithTrace S f) :=
    ⟨⟨f, restrictToStripRectangle_mem hg hgpar⟩⟩
  have h := referenceStripProbability_limit_window_comparison href hpar hbound hφ hν
    u v huv k E (l j) (r j) hls htr S f hrow hfix hnonempty
  have h' := referenceStripProbability_window hg hgpar hgb (hls.trans hsu) (hvt.trans htr) E
  change dist ((referenceStripProbability hg hgpar hgb (l j) (r j) : Measure (StripHeights g)).real
    {p | E (restrictToStripRectangle p.1)}) ((ν : Measure (StripHeights ref)).real
    {p | E (restrictToStripRectangle p.1)}) < ε
  rw [Real.dist_eq, h']
  have hnonneg : 0 ≤ 2 * (1 - stripReferenceMass n M ^ 2) ^ k := by
    have hp := stripReferenceMass_pos n M
    have hm := stripReferenceMass_le_one n M
    exact mul_nonneg (by norm_num) (pow_nonneg
      (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hp.le hm 2)) _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hk
  exact h.trans_lt hk

/-- The strip law exists and is uniquely determined by the finite-volume
laws. The estimate holds for every local event, for every admissible fixed
trace that prescribes the same rows, and uniformly over the heights fixed
away from the observation rectangle. -/
theorem existsUnique_stripProbability {n M : ℕ} {ref : stripFaces n → ℤ}
    (href : IsHeightOn (stripFaces n) ref) (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ)) :
    ∃! μ : ProbabilityMeasure (StripHeights ref),
      ∀ (u v : ℤ), u ≤ v → ∀ (k : ℕ) (E : (stripRectangle u v n → ℤ) → Prop),
        let s := u - stripBlockSpacing n M * (k : ℤ)
        let t := v + stripBlockSpacing n M * (k : ℤ)
        ∀ (l r : ℤ) (hls : l ≤ s) (htr : t ≤ r)
          (S : Set (stripRectangle l r n)) (f : stripRectangle l r n → ℤ),
          (∀ x, x.1 ∈ stripBoundary n → x ∈ S ∧ f x = restrictToStripRectangle ref x) →
          (∀ x ∈ S, x.1.1 ∈ Set.Icc s t → x.1 ∈ stripBoundary n) →
          Nonempty (heightsWithTrace S f) →
          let hl : l ≤ u := hls.trans (sub_le_self _ (mul_nonneg (stripBlockSpacing_pos n M).le (by positivity)))
          let hr : v ≤ r := (le_add_of_nonneg_right (mul_nonneg (stripBlockSpacing_pos n M).le (by positivity))).trans htr
          let i := Set.inclusion (stripRectangle_subset n hl hr)
          let A := heightsWithTrace S f
          |(Nat.card {p : A // E (p.1 ∘ i)} : ℝ) / (Nat.card A : ℝ) -
            (μ : Measure (StripHeights ref)).real {p | E (restrictToStripRectangle p.1)}| ≤
            2 * (1 - stripReferenceMass n M ^ 2) ^ k := by
  obtain ⟨μ, φ, hφ, hlim⟩ := exists_referenceStripProbability_subseq href hpar hbound
  have hμ := referenceStripProbability_limit_window_comparison href hpar hbound hφ hlim
  refine ⟨μ, hμ, ?_⟩
  intro ν hν
  apply stripProbability_ext
  intro u v huv E
  have hδlim := stripGeometricBound_tendsto_zero n M
  have hzero : |(ν : Measure (StripHeights ref)).real {p | E (restrictToStripRectangle p.1)} -
      (μ : Measure (StripHeights ref)).real {p | E (restrictToStripRectangle p.1)}| ≤ 0 := by
    apply le_of_tendsto_of_tendsto' (f := fun _ : ℕ => _) tendsto_const_nhds
      (by simpa only [add_zero] using hδlim.add hδlim)
    intro k
    let d := stripBlockSpacing n M
    let s := u - d * (k : ℤ)
    let t := v + d * (k : ℤ)
    have hs : s - 1 ≤ s := by omega
    have ht : t ≤ t + 1 := by omega
    let S := stripRectangleBoundary (s - 1) (t + 1) n
    let f := restrictToStripRectangle (l := s - 1) (r := t + 1) ref
    have hrows (x : stripRectangle (s - 1) (t + 1) n) (hx : x.1 ∈ stripBoundary n) :
        x ∈ S ∧ f x = restrictToStripRectangle ref x := ⟨Or.inl hx, rfl⟩
    have hfix (x : stripRectangle (s - 1) (t + 1) n) (hx : x ∈ S)
        (hxt : x.1.1 ∈ Set.Icc s t) : x.1 ∈ stripBoundary n := by
      exact hx.resolve_right (by have := hxt.1; have := hxt.2; omega)
    have hne : Nonempty (heightsWithTrace S f) := ⟨⟨f, restrictToStripRectangle_mem href hpar⟩⟩
    have h₂ := hν u v huv k E (s - 1) (t + 1) hs ht S f hrows hfix hne
    have h₁ := hμ u v huv k E (s - 1) (t + 1) hs ht S f hrows hfix hne
    dsimp only at h₁ h₂
    exact (abs_sub_le _ _ _).trans (add_le_add (by rwa [abs_sub_comm]) h₁)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))

/-- The same strip law approximates any finite uniform height law in the
strip that contains the buffered rectangle. Interior trace values are
free except for the two prescribed rows. We condition on the actual
exterior and the two sides of the rectangle. -/
theorem exists_stripProbability_finite_domain_approximation {n M : ℕ} {ref : stripFaces n → ℤ}
    (href : IsHeightOn (stripFaces n) ref) (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ)) :
    ∃ μ : ProbabilityMeasure (StripHeights ref),
      ∀ (u v : ℤ), u ≤ v → ∀ (k : ℕ) (E : (stripRectangle u v n → ℤ) → Prop),
        let s := u - stripBlockSpacing n M * (k : ℤ)
        let t := v + stripBlockSpacing n M * (k : ℤ)
        ∀ (U : Set (ℤ × ℤ)) (hU : U ⊆ stripFaces n)
          (hD : stripRectangle (s - 1) (t + 1) n ⊆ U) (S : Set U) (f : U → ℤ)
          [Finite (heightsWithTrace S f)] [Nonempty (heightsWithTrace S f)],
          (∀ x, x.1 ∈ stripBoundary n → x ∈ S ∧ f x = ref (Set.inclusion hU x)) →
          (∀ x ∈ S, x.1.1 ∈ Set.Icc s t → x.1 ∈ stripBoundary n) →
          let hsu : s - 1 ≤ u :=
            (sub_le_self s (by norm_num)).trans
              (sub_le_self u (mul_nonneg (stripBlockSpacing_pos n M).le (by positivity)))
          let hvt : v ≤ t + 1 :=
            (le_add_of_nonneg_right (mul_nonneg (stripBlockSpacing_pos n M).le
              (by positivity))).trans (le_add_of_nonneg_right (by norm_num))
          let j := Set.inclusion ((stripRectangle_subset n hsu hvt).trans hD)
          |finiteUniformMass (fun p : heightsWithTrace S f => E (p.1 ∘ j)) -
            (μ : Measure (StripHeights ref)).real {p | E (restrictToStripRectangle p.1)}| ≤
            2 * (1 - stripReferenceMass n M ^ 2) ^ k := by
  obtain ⟨μ, hμ, _⟩ := existsUnique_stripProbability href hpar hbound
  refine ⟨μ, ?_⟩
  intro u v huv k E s t U hU hD S f _ _ hrows hfixed hsu hvt j
  let i := Set.inclusion hD
  let T := stripRectangleBoundary (s - 1) (t + 1) n ∪ i ⁻¹' S
  let X := heightTraceExterior hD T
  let τ (p : heightsWithTrace S f) := X.domRestrict p.1
  apply abs_sub_finiteUniformMass_le_of_fibres τ
  intro p
  let g := p.1 ∘ i
  let e : {q // τ q = τ p} ≃ heightsWithTrace T g :=
    heightTraceFibreEquiv hD T (fun x y hy hxy =>
      Or.inl (Or.inr (stripRectangle_side_of_adjacent_outside hU x y hy hxy)))
      (fun _ hx => Or.inr hx) p
  let B := heightsWithTrace T g
  let w := Set.inclusion (stripRectangle_subset n hsu hvt)
  have eqv' : {q // τ q = τ p ∧ E (q.1 ∘ j)} ≃ {q : B // E (q.1 ∘ w)} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun q => τ q = τ p) (fun q => E (q.1 ∘ j))).symm.trans
      (e.subtypeEquiv fun _ => Iff.rfl)
  have hp : Nonempty B :=
    ⟨⟨g, fun {_ _} hh => p.2.1 hh, fun x => p.2.2.1 (i x), fun _ _ => rfl⟩⟩
  have hrow (x : stripRectangle (s - 1) (t + 1) n) (hx : x.1 ∈ stripBoundary n) :
      x ∈ T ∧ g x = restrictToStripRectangle ref x :=
    ⟨Or.inl (Or.inl hx), (p.2.2.2 (i x) (hrows (i x) hx).1).trans (hrows (i x) hx).2⟩
  have hfix (x : stripRectangle (s - 1) (t + 1) n) (hx : x ∈ T) (hxt : x.1.1 ∈ Set.Icc s t) :
      x.1 ∈ stripBoundary n := by
    rcases hx with hx | hx
    · exact hx.resolve_right (by have := hxt.1; have := hxt.2; omega)
    · exact hfixed (i x) hx hxt
  rw [Nat.card_congr e, Nat.card_congr eqv']
  exact hμ u v huv k E (s - 1) (t + 1) (by omega) (by omega) T g hrow hfix hp


end SquareIce.DCKMOStripBoundary

