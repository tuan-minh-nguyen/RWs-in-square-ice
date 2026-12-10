import SquareIce.Probability.DCKMOSlitEstimate
import SquareIce.Probability.DCKMOStripOrder

/-!
# Comparison and association for clipped slit events

We restrict the finite path witnesses to rectangles and let the width
increase after applying the signed strip comparisons.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology SimpleGraph
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing
open SlitCrossingFamilies

/-- The path test for heights given on a finite rectangle. -/
def clippedCrossingInRectangle {n : ℕ} (P : Set (ClippedStripCrossing n))
    (l r : ℤ) (S : Set ℤ) (h : stripRectangle l r n → ℤ) : Prop :=
  ∃ p ∈ P, ∃ hs : ∀ x ∈ p.walk.support, x ∈ stripRectangle l r n,
    ∀ x (hx : x ∈ p.walk.support), h ⟨x, hs x hx⟩ ∈ S

theorem clippedCrossingInRectangle_high_mono {n : ℕ} (P : Set (ClippedStripCrossing n))
    (l r t : ℤ) : Monotone (clippedCrossingInRectangle P l r (Set.Ici t)) := by
  rintro f g hfg ⟨p, hp, hs, hf⟩
  exact ⟨p, hp, hs, fun x hx => (hf x hx).trans (hfg ⟨x, hs x hx⟩)⟩

theorem clippedCrossingInRectangle_low_antitone {n : ℕ} (P : Set (ClippedStripCrossing n))
    (l r t : ℤ) : Antitone (clippedCrossingInRectangle P l r (Set.Iic t)) := by
  rintro f g hfg ⟨p, hp, hs, hg⟩
  exact ⟨p, hp, hs, fun x hx => (hfg ⟨x, hs x hx⟩).trans (hg x hx)⟩

theorem stripHeightExtension_eq_rectangle {n : ℕ} {l r : ℤ}
    (g : stripFaces n → ℤ) (x : stripRectangle l r n) :
    stripHeightExtension g x.1 = restrictToStripRectangle g x := by
  simp only [stripHeightExtension, dif_pos (stripRectangle_subset_stripFaces l r n x.2)]
  rfl

theorem clippedCrossingInRectangle_event_eq {n : ℕ} {ref : stripFaces n → ℤ}
    (P : Set (ClippedStripCrossing n)) (l r : ℤ) (S : Set ℤ) :
    {g : StripHeights ref | clippedCrossingInRectangle P l r S (restrictToStripRectangle g.1)} =
      clippedStripCrossingEvent (P ∩ {p | ∀ x ∈ p.walk.support, x ∈ stripRectangle l r n}) S := by
  ext g
  constructor
  · rintro ⟨p, hp, hs, hf⟩
    refine ⟨p, ⟨hp, hs⟩, fun x hx => ?_⟩
    exact stripHeightExtension_eq_rectangle g.1 ⟨x, hs x hx⟩ ▸ hf x hx
  · rintro ⟨p, ⟨hp, hs⟩, hf⟩
    refine ⟨p, hp, hs, fun x hx => ?_⟩
    exact (stripHeightExtension_eq_rectangle g.1 ⟨x, hs x hx⟩).symm ▸ hf x hx

private theorem clippedCrossingInRectangle_mono_width {n : ℕ} {ref : stripFaces n → ℤ}
    (P : Set (ClippedStripCrossing n)) (S : Set ℤ) :
    Monotone (fun j : ℕ => {g : StripHeights ref |
      clippedCrossingInRectangle P (-(j : ℤ)) j S (restrictToStripRectangle g.1)}) := by
  intro i j hij
  change {g : StripHeights ref | clippedCrossingInRectangle P (-(i : ℤ)) i S
      (restrictToStripRectangle g.1)} ⊆
    {g : StripHeights ref | clippedCrossingInRectangle P (-(j : ℤ)) j S (restrictToStripRectangle g.1)}
  rw [clippedCrossingInRectangle_event_eq, clippedCrossingInRectangle_event_eq]
  rintro g ⟨p, ⟨hp, hs⟩, hg⟩
  exact ⟨p, ⟨hp, fun x hx => stripRectangle_subset n (by omega) (by omega) (hs x hx)⟩, hg⟩

theorem clippedStripCrossingEvent_eq_iUnion {n : ℕ} {ref : stripFaces n → ℤ}
    (P : Set (ClippedStripCrossing n)) (S : Set ℤ) :
    clippedStripCrossingEvent (ref := ref) P S =
      ⋃ j : ℕ, {g : StripHeights ref |
        clippedCrossingInRectangle P (-(j : ℤ)) j S (restrictToStripRectangle g.1)} := by
  classical
  ext g
  constructor
  · rintro ⟨p, hp, hf⟩
    let A := (p.walk.support.map (fun x : Lattice => x.1.natAbs)).toFinset
    let j := A.sup id
    apply Set.mem_iUnion.mpr
    refine ⟨j, ?_⟩
    rw [clippedCrossingInRectangle_event_eq]
    refine ⟨p, ⟨hp, fun x hx => ?_⟩, hf⟩
    have hm : x.1.natAbs ∈ A := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have hle : x.1.natAbs ≤ j := Finset.le_sup (f := id) hm
    have ha : |x.1| ≤ (j : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hle
    exact ⟨abs_le.mp ha, p.rows x hx⟩
  · intro hg
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hg
    rw [clippedCrossingInRectangle_event_eq] at hj
    exact ⟨hj.choose, hj.choose_spec.1.1, hj.choose_spec.2⟩

/-- Passage from the increasing sequence of finite path events to
the full strip event. -/
theorem tendsto_clippedCrossingInRectangle {n : ℕ} {ref : stripFaces n → ℤ}
    (μ : Measure (StripHeights ref)) [IsFiniteMeasure μ] (P : Set (ClippedStripCrossing n)) (S : Set ℤ) :
    Tendsto (fun j : ℕ => μ.real {g | clippedCrossingInRectangle P (-(j : ℤ)) j S
      (restrictToStripRectangle g.1)}) atTop (𝓝 (μ.real (clippedStripCrossingEvent P S))) := by
  rw [clippedStripCrossingEvent_eq_iUnion]
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (clippedCrossingInRectangle_mono_width P S))

/-- Signed boundary comparison for high crossing events in the strip. -/
theorem clippedStripCrossingEvent_limit_cbc {n M N : ℕ}
    {f g : stripFaces n → ℤ}
    (hf : IsHeightOn (stripFaces n) f) (hg : IsHeightOn (stripFaces n) g)
    (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hgpar : ∀ x, g x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hfbound : ∀ x, x.1.2 = 0 → |f x| ≤ (M : ℤ))
    (hgbound : ∀ x, x.1.2 = 0 → |g x| ≤ (N : ℤ))
    {ν : ProbabilityMeasure (StripHeights f)} {ν' : ProbabilityMeasure (StripHeights g)}
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hν : Tendsto (fun j => referenceStripProbability hf hfpar hfbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    (hν' : Tendsto (fun j => referenceStripProbability hg hgpar hgbound
      (-(ψ j : ℤ)) (ψ j : ℤ)) atTop (𝓝 ν'))
    (hrows : ∀ x : stripFaces n, x.1 ∈ stripBoundary n → f x ≤ g x)
    (P : Set (ClippedStripCrossing n)) (t : ℤ) :
    (ν : Measure (StripHeights f)).real (clippedStripCrossingEvent P (Set.Ici t)) ≤
      (ν' : Measure (StripHeights g)).real (clippedStripCrossingEvent P (Set.Ici t)) := by
  apply le_of_tendsto_of_tendsto' (tendsto_clippedCrossingInRectangle _ P (Set.Ici t))
    (tendsto_clippedCrossingInRectangle _ P (Set.Ici t))
  intro j
  exact referenceStripProbability_limit_window_cbc hf hg hfpar hgpar hfbound hgbound hφ hψ hν hν'
    hrows (by omega)
    (clippedCrossingInRectangle P (-(j : ℤ)) j (Set.Ici t))
    (clippedCrossingInRectangle_high_mono P _ _ t)

/-- A finite family of low clipped crossings is positively associated
in the strip. The proof uses a common bound on the columns visited by
the finitely many path witnesses. -/
theorem clippedStripCrossingEvents_low_fkg {ι : Type*} [DecidableEq ι] {n M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    (P : ι → Set (ClippedStripCrossing n)) (t : ℤ) (s : Finset ι) :
    let μ : Measure (StripHeights ref) := ν
    (∏ i ∈ s, μ.real (clippedStripCrossingEvent (P i) (Set.Iic t))) ≤
      μ.real {g | ∀ i ∈ s, g ∈ clippedStripCrossingEvent (P i) (Set.Iic t)} := by
  classical
  intro μ
  let Ω := StripHeights ref
  let L (i : ι) : Set Ω := clippedStripCrossingEvent (P i) (Set.Iic t)
  let C (m : ℕ) (i : ι) := clippedCrossingInRectangle (P i) (-(m : ℤ)) m (Set.Iic t)
  let W (m : ℕ) (i : ι) : Set Ω := {g | C m i (restrictToStripRectangle g.1)}
  let A (m : ℕ) (b : Finset ι) : Set Ω := {g | ∀ i ∈ b, g ∈ W m i}
  have hW (i : ι) : Monotone (fun m => W m i) := clippedCrossingInRectangle_mono_width _ _
  have hA (b : Finset ι) : Monotone (fun m => A m b) :=
    fun _ _ h g hg i hi => hW i h (hg i hi)
  have hfinite (m : ℕ) (b : Finset ι) :
      (∏ i ∈ b, μ.real (W m i)) ≤ μ.real (A m b) := by
    induction b using Finset.induction_on with
    | empty =>
      simp [A, probReal_univ]
    | @insert i b hi ih =>
      have hin : A m (insert i b) = W m i ∩ A m b := by
        ext g
        change (∀ j ∈ insert i b, g ∈ W m j) ↔ g ∈ W m i ∧ ∀ j ∈ b, g ∈ W m j
        rw [Finset.forall_mem_insert]
      have hfg := referenceStripProbability_limit_antitone_fkg href hpar hbound hφ hν (C m i)
        (fun h => ∀ j ∈ b, C m j h)
        (fun _ _ hfg => clippedCrossingInRectangle_low_antitone _ _ _ _ hfg)
        (fun _ _ hfg hA j hj => clippedCrossingInRectangle_low_antitone _ _ _ _ hfg (hA j hj))
      rw [Finset.prod_insert hi, hin]
      exact (mul_le_mul_of_nonneg_left ih measureReal_nonneg).trans hfg
  have hcover : (⋃ m, A m s) = {g | ∀ i ∈ s, g ∈ L i} := by
    ext g
    constructor
    · intro hg i hi
      rw [show L i = ⋃ m, W m i from clippedStripCrossingEvent_eq_iUnion _ _]
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hg
      exact Set.mem_iUnion.mpr ⟨m, hm i hi⟩
    · intro hg
      have hm (b : Finset ι) (hb : b ⊆ s) : ∃ m, g ∈ A m b := by
        induction b using Finset.induction_on with
        | empty => exact ⟨0, fun i hi => (Finset.notMem_empty i hi).elim⟩
        | @insert i b hi ih =>
          obtain ⟨m, hm⟩ := ih (Finset.subset_insert _ _ |>.trans hb)
          have hmi := hg i (hb (Finset.mem_insert_self _ _))
          rw [show L i = ⋃ m, W m i from clippedStripCrossingEvent_eq_iUnion _ _] at hmi
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmi
          refine ⟨max m j, fun k hk => ?_⟩
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hW _ (le_max_right _ _) hj
          · exact hW _ (le_max_left _ _) (hm k hk)
      exact Set.mem_iUnion.mpr (hm s Subset.rfl)
  have hsum : Tendsto (fun m => μ.real (A m s)) atTop (𝓝 (μ.real (⋃ m, A m s))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (hA s))
  have ht : Tendsto (fun m => ∏ i ∈ s, μ.real (W m i)) atTop
      (𝓝 (∏ i ∈ s, μ.real (L i))) :=
    tendsto_finsetProd _ (fun i _ => tendsto_clippedCrossingInRectangle μ (P i) (Set.Iic t))
  rw [hcover] at hsum
  exact le_of_tendsto_of_tendsto' ht hsum (fun m => hfinite m s)

end SquareIce.RaySpinka.DCKMOBoundaryPushing
