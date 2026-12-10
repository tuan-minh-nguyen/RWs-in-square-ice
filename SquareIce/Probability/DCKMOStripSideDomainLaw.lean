import SquareIce.Probability.DCKMOStripSideComparison
import SquareIce.Probability.DCKMOSideCrossingSelection
import SquareIce.Probability.DCKMOCappedTraceComparison

/-!
# From the joint strip event to a flat law on an enclosed domain

We condition on the two extremal low crossings and their boundary
values. After an even height shift, each resulting crossing probability
is at most its value under a flat boundary. Maximizing over the finitely
many enclosed domains gives the comparison in DCKMO (3.15),
DOI 10.4171/JEMS/1436.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped Function
open Set Filter MeasureTheory Topology SimpleGraph SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOStripBoundary SquareIce.DCKMOQuadParity
open SquareIce.RaySpinkaPlanarFKG SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.RaySpinka.DCKMOBoundaryPushing.SlitCrossingFamilies

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

private abbrev SideCrossingPair (a b : ℤ) (n : ℕ) :=
  latticeGraph.Walk (b + (n : ℤ) + 1, 0) (b + (n : ℤ) + 1, (n : ℤ)) ×
    latticeGraph.Walk (-(a - (n : ℤ) - 1), 0) (-(a - (n : ℤ) - 1), (n : ℤ))

private def selectsSideCrossingPair {a b : ℤ} {n : ℕ}
    (h : Lattice → ℤ) (k : ℤ) (s : SideCrossingPair a b n) : Prop :=
  let l := a - (n : ℤ) - 1
  let r := b + (n : ℤ) + 1
  let I := Set.Icc (a - (n : ℤ)) a
  let J := Set.Icc b (b + (n : ℤ))
  let H := sideCrossingHeight a b n h k
  IsLeftmostStripCrossing l r n I I H k s.1 ∧ IsRightmostStripCrossing l r n J J H k s.2

private theorem measurableSet_selectsSideCrossingPair {Ω : Type*} [MeasurableSpace Ω]
    {a b k : ℤ} {n : ℕ} (H : Ω → Lattice → ℤ) (hH : ∀ x, Measurable (fun g => H g x))
    (s : SideCrossingPair a b n) : MeasurableSet {g | selectsSideCrossingPair (H g) k s} := by
  classical
  let Q (g : Ω) := sideCrossingHeight a b n (H g) k
  have hQ (x : Lattice) : Measurable (fun g => Q g x) := by
    by_cases hx : x.1 ∈ Set.Icc (a - (n : ℤ)) a ∪ Set.Icc b (b + (n : ℤ))
    · simpa only [Q, sideCrossingHeight, if_pos hx] using hH x
    · simpa only [Q, sideCrossingHeight, if_neg hx] using
        (measurable_const : Measurable (fun _ : Ω => k + 1))
  exact (measurableSet_isLeftmostStripCrossing Q hQ s.1).inter
    (measurableSet_isLeftmostStripCrossing (fun g => Q g ∘ verticalFaceReflection 0)
      (fun x => hQ (verticalFaceReflection 0 x)) s.2)

private theorem selectsSideCrossingPair_congr {a b k : ℤ} {n : ℕ}
    (hn : 1 < n) (hab : a < b) (s : SideCrossingPair a b n) {V : Set Lattice}
    (hL : V ⊆ latticeCycleInterior (s.1.append (stripRightClosingArc (b + n + 1) n)))
    (hR : verticalPrimalReflection 0 ⁻¹' V ⊆ latticeCycleInterior
      (s.2.append (stripRightClosingArc (-(a - (n : ℤ) - 1)) n)))
    {f g : Lattice → ℤ} (hfg : ∀ x, ¬ faceCorners x ⊆ V → f x = g x) :
    selectsSideCrossingPair f k s ↔ selectsSideCrossingPair g k s := by
  have hlr : a - (n : ℤ) - 1 < b + n + 1 := by omega
  have hObs (x : Lattice) (hx : ¬ faceCorners x ⊆ V) :
      sideCrossingHeight a b n f k x = sideCrossingHeight a b n g k x := by
    simp only [sideCrossingHeight, hfg x hx]
  exact and_congr (isLeftmostStripCrossing_congr_of_agree hlr hn hL hObs)
    (isRightmostStripCrossing_congr_of_agree hlr hn hR hObs)

private theorem flatStrip_heightExtension_row_le {n : ℕ} (g : StripHeights (flatStripReference n))
    {k : ℤ} (hk : 1 ≤ k) (x : Lattice) (hx : x.2 = 0 ∨ x.2 = (n : ℤ)) :
    stripHeightExtension g.1 x ≤ k := by
  have hxS : x ∈ stripFaces n := by
    exact ⟨Set.mem_univ _, by change 0 ≤ x.2 ∧ x.2 ≤ (n : ℤ); omega⟩
  rw [stripHeightExtension, dif_pos hxS, g.2.2.2 ⟨x, hxS⟩ hx]
  exact (flatFaceHeight_bounds x).2.trans hk

private theorem horizontalHigh_monotone {E : Set Lattice} {a b t : ℤ} {n : ℕ}
    {f g : E → ℤ} (hfg : f ≤ g) :
    stripHorizontalHighCrossing a b n f t → stripHorizontalHighCrossing a b n g t := by
  rintro ⟨γ, hnγ, ha, hb, hm, hc⟩
  exact ⟨γ, hnγ, ha, hb, fun x hx => ⟨(hm x hx).1, (hm x hx).2.trans (hfg x)⟩, hc⟩

/-- Probability of the horizontal crossing under the flat boundary
on a generated domain contained in the strip window. -/
def flatGeneratedHorizontalProbability {V : Set Lattice} {u v : ℤ} {n : ℕ}
    (hD : generatedFaceDomain V ⊆ stripRectangle u v n) (a b t : ℤ) : ℝ :=
  let _ : Fintype (generatedFaceDomain V) :=
    (((Set.finite_Icc u v).prod (Set.finite_Icc (0 : ℤ) n)).subset hD).fintype
  let _ : Admissible (flatGeneratedBoundary V).data := flatGeneratedBoundary_admissible hD
  (planarSignedUniformMeasure (flatGeneratedBoundary V).data).real
    {g | stripHorizontalHighCrossing a b n g.1.1 t}

private theorem strip_sideCrossingPair_inter_le_mul {a b k t c : ℤ} {n : ℕ}
    (hn : 1 < n) (hab : a + 1 < b) (hkc : k ≤ c) (he : Even c)
    {ν : ProbabilityMeasure (StripHeights (flatStripReference n))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight n)
      (flatStripReference_parity n) (flatStripReference_bound n)
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    (s : SideCrossingPair a b n) {V : Set Lattice}
    (hC : stripRectangle a b n ⊆ generatedFaceDomain V)
    (hD : generatedFaceDomain V ⊆ stripRectangle (a - n) (b + n) n)
    (hL : V ⊆ latticeCycleInterior (s.1.append (stripRightClosingArc (b + n + 1) n)))
    (hR : verticalPrimalReflection 0 ⁻¹' V ⊆ latticeCycleInterior
      (s.2.append (stripRightClosingArc (-(a - (n : ℤ) - 1)) n)))
    (hcap : ∀ g : StripHeights (flatStripReference n), selectsSideCrossingPair (stripHeightExtension g.1) k s →
      ∀ x ∈ generatedFaceBoundary V, stripHeightExtension g.1 x.1 ≤ k) :
    let μ := (ν : Measure (StripHeights (flatStripReference n)))
    let A := {g : StripHeights (flatStripReference n) | selectsSideCrossingPair (stripHeightExtension g.1) k s}
    let H := {g : StripHeights (flatStripReference n) | stripHorizontalHighCrossing a b n g.1 (t + c)}
    let Q := flatGeneratedHorizontalProbability hD a b t
    μ.real (A ∩ H) ≤ Q * μ.real A := by
  classical
  intro μ A H Q
  let Ω := StripHeights (flatStripReference n)
  let D := generatedFaceDomain V
  let _ : Fintype D :=
    (((Set.finite_Icc (a - (n : ℤ)) (b + (n : ℤ))).prod (Set.finite_Icc (0 : ℤ) n)).subset hD).fintype
  let _ : Admissible (flatGeneratedBoundary V).data := flatGeneratedBoundary_admissible hD
  let B := generatedFaceBoundary V
  let hDS := hD.trans (stripRectangle_subset_stripFaces (a - n) (b + n) n)
  let τ (g : Ω) (x : B) := restrictToSubset hDS g.1 x.1
  let P (g : D → ℤ) := stripHorizontalHighCrossing a b n g t
  let R (g : D → ℤ) := P (fun x => g x - c)
  let _ : Fintype B := Fintype.ofFinite B
  let O (z : B → ℤ) : Set Ω := {g | τ g = z ∧ g ∈ A}
  have ht (x : B) : Measurable (fun g => τ g x) :=
    (measurable_pi_apply (Set.inclusion hDS x.1)).comp measurable_subtype_coe
  have hA : MeasurableSet A := measurableSet_selectsSideCrossingPair (fun g : Ω => stripHeightExtension g.1)
    measurable_stripHeightExtension_eval s
  have hO (z : B → ℤ) : MeasurableSet (O z) :=
    ((measurable_pi_lambda _ ht) (measurableSet_singleton z)).inter hA
  have hdisj : Pairwise (Disjoint on O) := by
    intro z z' hne
    exact Set.disjoint_left.mpr fun _ hg hg' => hne (hg.1.symm.trans hg'.1)
  have hcover : (⋃ z : B → ℤ, O z) = A := by
    ext g
    exact ⟨fun hg => let ⟨_, hz⟩ := Set.mem_iUnion.mp hg; hz.2,
      fun hg => Set.mem_iUnion.mpr ⟨τ g, rfl, hg⟩⟩
  obtain ⟨F, hF, hselect⟩ := exists_measurable_observedStripPredicate hDS
    (fun h => selectsSideCrossingPair h k s)
    (fun _ _ => selectsSideCrossingPair_congr hn (by omega) s hL hR)
    (fun H hH => measurableSet_selectsSideCrossingPair H hH s)
  have hHigh : {g : Ω | R (restrictToSubset hDS g.1)} = H := by
    ext g
    change R (restrictToSubset hDS g.1) ↔ stripHorizontalHighCrossing a b n g.1 (t + c)
    have hevent : (fun x : D => t ≤ restrictToSubset hDS g.1 x - c) =
        (fun x : stripFaces n => t + c ≤ g.1 x) ∘ Set.inclusion hDS := by
      funext x
      change (t ≤ g.1 (Set.inclusion hDS x) - c) = (t + c ≤ g.1 (Set.inclusion hDS x))
      exact propext (by omega)
    change faceCrossing (stripRectangle a b n) Prod.fst a b
      (fun x : D => t ≤ restrictToSubset hDS g.1 x - c) ↔ _
    rw [hevent]
    exact faceCrossing_iff_window hC hDS Prod.fst a b _
  have hbnd (z : B → ℤ) : μ.real (O z ∩ H) ≤ Q * μ.real (O z) := by
    by_cases hne : (O z).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
    obtain ⟨f, hf⟩ := hne
    let ξ := restrictToSubset hDS f.1
    let C := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2) B ξ
    let _ : Finite C := (finite_nonempty_generatedFaceTrace_of_stripHeight (flatStripReference_bound n) hD f).1
    let _ : Nonempty C := (finite_nonempty_generatedFaceTrace_of_stripHeight (flatStripReference_bound n) hD f).2
    have hcap' (x : D) (hx : x ∈ B) : f.1 (Set.inclusion hDS x) ≤ c := by
      have hh := hcap f hf.2 x hx
      rw [stripHeightExtension, dif_pos (hDS x.2)] at hh
      exact hh.trans hkc
    have hcompare : finiteUniformMass (fun g : C => R g.1) ≤ Q :=
      cappedStripTrace_mass_le_flat hD f he hcap' P (fun _ _ hfg => horizontalHigh_monotone hfg)
    have hobs : {g : Ω | (∀ x ∈ B, restrictToSubset hDS g.1 x = ξ x) ∧
        (heightTraceExterior hDS B).domRestrict g.1 ∈ F} = O z := by
      ext g
      change ((∀ x ∈ B, restrictToSubset hDS g.1 x = ξ x) ∧
        (heightTraceExterior hDS B).domRestrict g.1 ∈ F) ↔ (τ g = z ∧ g ∈ A)
      rw [← hselect g.1]
      apply and_congr_left'
      constructor
      · intro hg
        exact (funext fun x : B => hg x.1 x.2).trans hf.1
      · intro hg x hx
        exact congrFun (hg.trans hf.1.symm) ⟨x, hx⟩
    have heq := generatedFace_referenceStripProbability_limit_spatialMarkov
      (flatStripReference_isHeight n) (flatStripReference_parity n) (flatStripReference_bound n)
      hφ hν hD ξ (fun _ _ h _ => f.2.1 h) R F hF
    change μ.real (_ ∩ {g | R (restrictToSubset hDS g.1)}) = finiteUniformMass (fun g : C => R g.1) * μ.real _ at heq
    rw [hobs, hHigh] at heq
    exact heq.trans_le (mul_le_mul_of_nonneg_right hcompare measureReal_nonneg)
  have hub := measureReal_iUnion_inter_le_mul μ O H (show 0 ≤ Q from measureReal_nonneg) hO hdisj hbnd
  rwa [hcover] at hub

/-- A deterministic enclosed domain with the flat boundary retains
at least the probability of the joint strip crossing event. The
horizontal height threshold is lowered by the even boundary cap. -/
theorem exists_flat_domain_crossing_ge_strip_joint {a b m c : ℤ} {n : ℕ}
    (hn : 1 < n) (hab : a + 1 < b) (hm : 2 < m) (hcap : m + 2 ≤ c) (he : Even c)
    {ν : ProbabilityMeasure (StripHeights (flatStripReference n))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight n)
      (flatStripReference_parity n) (flatStripReference_bound n)
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    ∃ V : Set Lattice, ∃ (_ : stripRectangle a b n ⊆ generatedFaceDomain V)
      (hD : generatedFaceDomain V ⊆ stripRectangle (a - n) (b + n) n),
        (ν : Measure (StripHeights (flatStripReference n))).real {g | stripJointSideCrossings a b n g.1 m} ≤
          flatGeneratedHorizontalProbability hD a b (2 * m - 1 - c) := by
  classical
  let W := stripRectangle (a - n) (b + n) n
  let 𝒟 : Set (Set Lattice) :=
    {V | stripRectangle a b n ⊆ generatedFaceDomain V ∧ generatedFaceDomain V ⊆ W}
  have hfin : W.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have hfD : 𝒟.Finite := hfin.finite_subsets.subset (fun V hV x hx =>
    hV.2 ⟨x, by simp [faceCorners], hx⟩)
  have hnonempty : 𝒟.Nonempty := by
    refine ⟨rectangularPrimalCells a b 0 n, ?_⟩
    change (stripRectangle a b n ⊆ generatedFaceDomain (rectangularPrimalCells a b 0 n)) ∧ _
    rw [generatedFaceDomain_rectangle_eq (by omega : a < b) (by omega : 0 < n)]
    exact ⟨Subset.rfl, stripRectangle_subset n (by omega) (by omega)⟩
  let t := 2 * m - 1 - c
  let q (V : Set Lattice) : ℝ := if h : V ∈ 𝒟 then flatGeneratedHorizontalProbability h.2 a b t else 0
  obtain ⟨V₀, hV₀, hmax⟩ := 𝒟.exists_max_image q hfD hnonempty
  let Q := q V₀
  let Ω := StripHeights (flatStripReference n)
  let μ := (ν : Measure Ω)
  let k := m + 2
  let A (s : SideCrossingPair a b n) : Set Ω := {g | selectsSideCrossingPair (stripHeightExtension g.1) k s}
  let H : Set Ω := {g | stripHorizontalHighCrossing a b n g.1 (t + c)}
  let J : Set Ω := {g | stripJointSideCrossings a b n g.1 m}
  let _ : Countable (SideCrossingPair a b n) := by
    let _ : Countable (latticeGraph.Walk (b + (n : ℤ) + 1, 0) (b + (n : ℤ) + 1, (n : ℤ))) :=
      Walk.edges_injective.countable
    let _ : Countable (latticeGraph.Walk (-(a - (n : ℤ) - 1), 0) (-(a - (n : ℤ) - 1), (n : ℤ))) :=
      Walk.edges_injective.countable
    infer_instance
  have hQ : 0 ≤ Q := by
    rw [show Q = flatGeneratedHorizontalProbability hV₀.2 a b t from dif_pos hV₀]
    exact measureReal_nonneg
  have hsub : J ⊆ (⋃ s, A s) ∩ H := by
    intro g hg
    obtain ⟨P, R, hs⟩ := exists_extremal_sideCrossings hn (by omega : a < b)
      (stripRectangle_subset_stripFaces (a - n) (b + n) n) g.1 hg.2.1 hg.2.2
    refine ⟨Set.mem_iUnion.mpr ⟨(P, R), hs⟩, ?_⟩
    change stripHorizontalHighCrossing a b n g.1 (t + c)
    simpa only [t, sub_add_cancel] using hg.1
  have hA (s : SideCrossingPair a b n) : MeasurableSet (A s) :=
    measurableSet_selectsSideCrossingPair (fun g : Ω => stripHeightExtension g.1) measurable_stripHeightExtension_eval s
  have hdisj : Pairwise (Disjoint on A) := by
    intro s r hne
    apply Set.disjoint_left.mpr
    intro g hg hr
    have hlr : a - (n : ℤ) - 1 < b + n + 1 := by omega
    exact hne (Prod.ext (isLeftmostStripCrossing_unique hlr hn hg.1 hr.1)
      (isRightmostStripCrossing_unique hlr hn hg.2 hr.2))
  have hbnd (s : SideCrossingPair a b n) : μ.real (A s ∩ H) ≤ Q * μ.real (A s) := by
    by_cases hne : (A s).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
    obtain ⟨g, hg⟩ := hne
    have hrows (f : Ω) := flatStrip_heightExtension_row_le f (show 1 ≤ k by dsimp only [k]; omega)
    obtain ⟨V, _, hC, hD, hVL, hVR, htrace⟩ := exists_domain_of_extremal_sideCrossings hn hab s.1 s.2
      (stripHeightExtension g.1) (hrows g) hg
    have hq : flatGeneratedHorizontalProbability hD a b t ≤ Q := by
      have hV : V ∈ 𝒟 := ⟨hC, hD⟩
      simpa only [q, dif_pos hV] using (show q V ≤ Q from hmax V hV)
    have h := strip_sideCrossingPair_inter_le_mul (t := t) (k := k) hn hab hcap he
      hφ hν s hC hD hVL hVR (fun f hf => htrace (stripHeightExtension f.1) (hrows f) hf)
    exact h.trans (mul_le_mul_of_nonneg_right hq measureReal_nonneg)
  have hub := measureReal_iUnion_inter_le_mul μ A H hQ hA hdisj hbnd
  have hle : μ.real J ≤ Q := (measureReal_mono hsub).trans (hub.trans
    (mul_le_of_le_one_right hQ (measureReal_le_one)))
  exact ⟨V₀, hV₀.1, hV₀.2, hle.trans_eq (dif_pos hV₀)⟩

/-- The (18n)-wide crossing has a deterministic flat comparison
domain between the two side squares. The even cap is the least even
integer greater than or equal to the side-crossing threshold. -/
theorem exists_flat_domain_crossing_ge_middleStrip {n : ℕ} (hne : Even (n : ℤ))
    {K : ℤ} (hKn : K ≤ (n : ℤ)) (hK : 124416 ≤ K) (hKe : Even K)
    {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    let p := μ.real (middleStripVerticalEvent (Set.Icc 0 (2 * ((n : ℤ) / 408))) (K - 1))
    let m := K / 15552 / 2
    let c := 2 * ((m + 3) / 2)
    ∃ V : Set Lattice, ∃ (_ : stripRectangle 0 (18 * (n : ℤ)) (3 * n) ⊆ generatedFaceDomain V)
      (hD : generatedFaceDomain V ⊆ stripRectangle (0 - ((3 * n : ℕ) : ℤ))
        (18 * (n : ℤ) + ((3 * n : ℕ) : ℤ)) (3 * n)),
        (1 / 4 : ℝ) * ((1 / 62208 : ℝ) * (p / 48012) ^ 4) ^ 4000 ≤
          flatGeneratedHorizontalProbability hD 0 (18 * (n : ℤ)) (2 * m - 1 - c) := by
  intro μ p m c
  obtain ⟨V, hC, hD, h⟩ := exists_flat_domain_crossing_ge_strip_joint (a := 0) (b := 18 * (n : ℤ))
    (m := m) (c := c) (by omega) (by omega) (by dsimp only [m]; omega)
    (by dsimp only [c]; omega) (even_two_mul _) hφ hν
  exact ⟨V, hC, hD, (strip_eighteen_joint_side_crossings hne hKn hK hKe hφ hν).trans h⟩

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
