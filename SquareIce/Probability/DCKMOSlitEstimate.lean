import SquareIce.Probability.DCKMOSlitSelection

/-!
# The six witnesses in DCKMO's slit estimate

We use clipped crossings in the six witness events. The two inner low
paths can be chosen from any of the low crossing witnesses between the
specified intervals. Only the outer witnesses retain the excursion
restriction in the conditional estimate.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory SimpleGraph Topology
open scoped ENNReal Function
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOStripBoundary SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing
open SlitCrossingFamilies

/-- The indices in the slit from `j * w` to `(j + 1) * w`. -/
def slitColumns (w j : ℤ) : Set ℤ := Set.Icc (j * w) ((j + 1) * w)

/-- A clipped crossing between the corresponding slits on the two rows.
All its vertices have their first component in `C`. -/
def clippedSlitPaths {n : ℕ} (w j : ℤ) (C : Set ℤ) : Set (ClippedStripCrossing n) :=
  {p | p.start.1 ∈ slitColumns w j ∧ p.finish.1 ∈ slitColumns w j ∧
    ∀ x ∈ p.walk.support, x.1 ∈ C}

/-- The three excursion alternatives, with a separate event for each
direction of excursion. -/
inductive SlitExcursion where
  | bounded
  | left
  | right
  deriving DecidableEq

instance : Fintype SlitExcursion :=
  ⟨{.bounded, .left, .right}, fun a => by cases a <;> simp⟩

/-- The clipped paths used for the three alternatives in DCKMO (3.5). -/
def slitExcursionPaths {n : ℕ} (w j : ℤ) (a : SlitExcursion) : Set (ClippedStripCrossing n) :=
  {p | p ∈ clippedSlitPaths w j Set.univ ∧
    match a with
    | .bounded => ∀ x ∈ p.walk.support, (j - 5) * w < x.1 ∧ x.1 < (j + 6) * w
    | .left => ∃ x ∈ p.walk.support, x.1 ≤ (j - 5) * w
    | .right => ∃ x ∈ p.walk.support, (j + 6) * w ≤ x.1}

/-- A boundary-to-boundary crossing from the specified family of paths
with all heights in the given set. -/
def clippedStripCrossingEvent {n : ℕ} {ref : stripFaces n → ℤ}
    (P : Set (ClippedStripCrossing n)) (S : Set ℤ) : Set (StripHeights ref) :=
  {g | ∃ p ∈ P, p.heightsIn (stripHeightExtension g.1) S}

theorem measurableSet_clippedStripCrossingEvent {n : ℕ} {ref : stripFaces n → ℤ}
    (P : Set (ClippedStripCrossing n)) {S : Set ℤ} (hS : MeasurableSet S) :
    MeasurableSet (clippedStripCrossingEvent (ref := ref) P S) :=
  ClippedStripCrossing.measurableSet_exists_heightsIn P measurable_stripHeightExtension_eval hS

private def slitFamilies {n : ℕ} (w : ℤ) (a : SlitExcursion) {L R : ClippedStripCrossing n}
    (hL : L.start.1 ∈ slitColumns w (-1)) (hR : R.start.1 ∈ slitColumns w 1) :
    SlitCrossingFamilies L R where
  outerLeft := slitExcursionPaths w (-3) a
  highLeft := clippedSlitPaths w (-2) Set.univ
  highRight := clippedSlitPaths w 2 Set.univ
  outerRight := slitExcursionPaths w 3 a
  outerLeft_le_highLeft _ hp _ hq := by
    have h₁ : _ ≤ (-3 + 1) * w := hp.1.1.2
    have h₂ : (-2 : ℤ) * w ≤ _ := hq.1.1
    exact h₁.trans h₂
  highLeft_le_start _ hq := by
    have h₁ : _ ≤ (-2 + 1) * w := hq.1.2
    exact h₁.trans hL.1
  start_le_highRight _ hq := by
    have h₁ : _ ≤ (1 + 1) * w := hR.2
    exact h₁.trans hq.1.1
  highRight_le_outerRight _ hp _ hq := by
    have h₁ : _ ≤ (2 + 1) * w := hp.1.2
    exact h₁.trans hq.1.1.1

private theorem slitFamilies_hasExcursionBounds {n : ℕ} {w : ℤ} (hw : 0 < w)
    (hn : 17 * w ≤ (n : ℤ)) (a : SlitExcursion) {L R : ClippedStripCrossing n}
    (hL : L.start.1 ∈ slitColumns w (-1)) (hR : R.start.1 ∈ slitColumns w 1) :
    (slitFamilies w a hL hR).HasExcursionBounds := by
  have hL' : -w ≤ L.start.1 ∧ L.start.1 ≤ 0 := by simpa [slitColumns] using hL
  have hR' : w ≤ R.start.1 ∧ R.start.1 ≤ 2 * w := by simpa [slitColumns] using hR
  cases a with
  | bounded =>
    left
    refine ⟨-8 * w, ?_, ?_⟩
    · intro p hp x hx
      have hh := hp.2 x hx
      change (-3 - 5) * w < x.1 ∧ x.1 < (-3 + 6) * w at hh
      exact hh.1
    · intro p hp x hx
      have hh := hp.2 x hx
      change (3 - 5) * w < x.1 ∧ x.1 < (3 + 6) * w at hh
      omega
  | left =>
    right
    right
    refine ⟨-2 * w, by omega, fun p hp => ?_⟩
    obtain ⟨x, hx, hh⟩ := hp.2
    exact ⟨x, hx, hh⟩
  | right =>
    right
    left
    refine ⟨3 * w, by omega, fun p hp => ?_⟩
    obtain ⟨x, hx, hh⟩ := hp.2
    exact ⟨x, hx, hh⟩

/-- The four observation witnesses and the existence of a low crossing
in each of the two inner slits. The two artificial vertical sides bound
the inner crossings used to select the extremal paths. -/
def slitSixWitnesses {n : ℕ} {ref : stripFaces n → ℤ} (l r w k : ℤ) (a : SlitExcursion) :
    Set (StripHeights ref) :=
  {g | (∃ L ∈ clippedSlitPaths (n := n) w (-1) (Set.Ico l r), L.heightsIn (stripHeightExtension g.1) (Set.Iic (k / 4))) ∧
    (∃ R ∈ clippedSlitPaths (n := n) w 1 (Set.Ioc l r), R.heightsIn (stripHeightExtension g.1) (Set.Iic (k / 4))) ∧
    (∃ p ∈ slitExcursionPaths (n := n) w (-3) a, p.heightsIn (stripHeightExtension g.1) (Set.Iic (k / 4))) ∧
    (∃ p ∈ clippedSlitPaths (n := n) w (-2) Set.univ, p.heightsIn (stripHeightExtension g.1) (Set.Ici ((3 * k + 3) / 4))) ∧
    (∃ p ∈ clippedSlitPaths (n := n) w 2 Set.univ, p.heightsIn (stripHeightExtension g.1) (Set.Ici ((3 * k + 3) / 4))) ∧
    (∃ p ∈ slitExcursionPaths (n := n) w 3 a, p.heightsIn (stripHeightExtension g.1) (Set.Iic (k / 4)))}

private theorem stripHeightExtension_le_of_row {n : ℕ} {ref : stripFaces n → ℤ} {c : ℤ}
    {I : Set ℤ}
    (hcap : ∀ x : stripFaces n, x.1 ∈ stripBoundary n → x.1.1 ∈ I → ref x ≤ c)
    (g : StripHeights ref) {x : Lattice} (hx : x ∈ stripBoundary n) (hI : x.1 ∈ I) :
    stripHeightExtension g.1 x ≤ c := by
  have hm := stripBoundary_subset_stripFaces n hx
  rw [stripHeightExtension, dif_pos hm, g.2.2.2 ⟨x, hm⟩ hx]
  exact hcap ⟨x, hm⟩ hx hI

/-- DCKMO (3.7) for clipped witnesses. We sum over the extremal walks;
for each pair the clipped portions are chosen before taking the
conditional probability. It suffices to include pairs realised with
the central high crossing, and these have disjoint low portions. -/
theorem slit_high_probability_on_six_witnesses_le_half {n M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    {l r w k : ℤ} (hw : 0 < w) (hn : 17 * w ≤ (n : ℤ)) (hk : 44 ≤ k)
    (hl : l < -w) (hr : 2 * w < r) (a : SlitExcursion)
    (hcap : ∀ x : stripFaces n, x.1 ∈ stripBoundary n → ref x ≤ k)
    (hlow : ∀ x : stripFaces n, x.1 ∈ stripBoundary n →
      x.1.1 ∈ slitColumns w (-1) ∪ slitColumns w 1 → ref x ≤ k / 4) :
    let μ : Measure (StripHeights ref) := ν
    let E := slitSixWitnesses (ref := ref) l r w k a
    let H := stripHighSlitCrossing (ref := ref) (Set.Ioo 0 w) (slitColumns w 0) ((3 * k + 3) / 4)
    μ.real (E ∩ H) ≤ (1 / 2 : ℝ) * μ.real E := by
  classical
  intro μ E H
  let Ω := StripHeights ref
  let I := slitColumns w (-1)
  let J := slitColumns w 1
  let lo := k / 4
  let hi := (3 * k + 3) / 4
  have hn' : 1 < n := by omega
  have hlr : l < r := by omega
  have hlt : lo < hi := by dsimp only [lo, hi]; omega
  have hI (x : ℤ) (hx : x ∈ I) : -w ≤ x ∧ x ≤ 0 := by simpa [I, slitColumns] using hx
  have hJ (x : ℤ) (hx : x ∈ J) : w ≤ x ∧ x ≤ 2 * w := by simpa [J, slitColumns] using hx
  let W₁ := latticeGraph.Walk (r, 0) (r, (n : ℤ))
  let W₂ := latticeGraph.Walk (-l, 0) (-l, (n : ℤ))
  let _ : Countable W₁ := (Walk.edges_injective (G := latticeGraph)).countable
  let _ : Countable W₂ := (Walk.edges_injective (G := latticeGraph)).countable
  let Left (g : Ω) (p : W₁) := IsLeftmostStripCrossing l r n I I (stripHeightExtension g.1) lo p
  let Right (g : Ω) (p : W₂) := IsRightmostStripCrossing l r n J J (stripHeightExtension g.1) lo p
  let T := {s : W₁ × W₂ | ∃ g ∈ E ∩ H, Left g s.1 ∧ Right g s.2}
  let g (s : T) := s.2.choose
  have hg (s : T) : g s ∈ E ∩ H ∧ Left (g s) s.1.1 ∧ Right (g s) s.1.2 := s.2.choose_spec
  have hLeft (s : T) : ∃ L : ClippedStripCrossing n, ∀ f : Ω, Left f s.1.1 →
      L.start.1 ∈ I ∧ L.finish.1 ∈ I ∧
        ∀ x ∈ L.walk.support, x.1 ∈ Set.Ico l r ∧ stripHeightExtension f.1 x ≤ lo := by
    obtain ⟨L, hL⟩ := exists_clipped_portion_of_leftmost hn' (hg s).2.1
    refine ⟨L, fun f hf => hL (stripHeightExtension f.1) ?_ ?_ hf⟩
    · intro x hx
      have hle := (hI x hx).2
      exact ⟨by omega, stripHeightExtension_le_of_row (fun y hy h => hlow y hy (.inl h))
        f (show (x, 0) ∈ stripBoundary n from .inl rfl) hx⟩
    · intro x hx
      have hle := (hI x hx).2
      exact ⟨by omega, stripHeightExtension_le_of_row (fun y hy h => hlow y hy (.inl h))
        f (show (x, (n : ℤ)) ∈ stripBoundary n from .inr rfl) hx⟩
  have hRight (s : T) : ∃ R : ClippedStripCrossing n, ∀ f : Ω, Right f s.1.2 →
      R.start.1 ∈ J ∧ R.finish.1 ∈ J ∧
        ∀ x ∈ R.walk.support, x.1 ∈ Set.Ioc l r ∧ stripHeightExtension f.1 x ≤ lo := by
    obtain ⟨R, hR⟩ := exists_clipped_portion_of_rightmost hn' (hg s).2.2
    refine ⟨R, fun f hf => hR (stripHeightExtension f.1) ?_ ?_ hf⟩
    · intro x hx
      have hle := (hJ x hx).1
      exact ⟨by omega, stripHeightExtension_le_of_row (fun y hy h => hlow y hy (.inr h))
        f (show (x, 0) ∈ stripBoundary n from .inl rfl) hx⟩
    · intro x hx
      have hle := (hJ x hx).1
      exact ⟨by omega, stripHeightExtension_le_of_row (fun y hy h => hlow y hy (.inr h))
        f (show (x, (n : ℤ)) ∈ stripBoundary n from .inr rfl) hx⟩
  choose L hL using hLeft
  choose R hR using hRight
  let A (s : T) := slitFamilies w a (hL s (g s) (hg s).2.1).1 (hR s (g s) (hg s).2.2).1
  let Obs (s : T) : Set Ω := (A s).selectedObservation (lo := lo) (hi := hi) I I J J s.1.1 s.1.2
  have hmeas (s : T) : MeasurableSet (Obs s) :=
    (A s).measurableSet_selectedObservation I I J J s.1.1 s.1.2
  have hdata (s : T) (f : Ω) (hf : f ∈ Obs s) : f ∈ E := by
    obtain ⟨hLsel, hRsel⟩ := hf.1
    obtain ⟨hLI, hLJ, hLbox⟩ := hL s f hLsel
    obtain ⟨hRI, hRJ, hRbox⟩ := hR s f hRsel
    exact ⟨⟨L s, ⟨hLI, hLJ, fun x hx => (hLbox x hx).1⟩, hf.2.1⟩,
      ⟨R s, ⟨hRI, hRJ, fun x hx => (hRbox x hx).1⟩, hf.2.2.1⟩, hf.2.2.2⟩
  have hdisj : Pairwise (Disjoint on Obs) := by
    intro s t hne
    change Disjoint (Obs s) (Obs t)
    rw [Set.disjoint_left]
    intro f hs ht
    apply hne
    exact Subtype.ext (Prod.ext (isLeftmostStripCrossing_unique hlr hn' hs.1.1 ht.1.1)
      (isRightmostStripCrossing_unique hlr hn' hs.1.2 ht.1.2))
  have hhalf (s : T) : μ.real (Obs s ∩ H) ≤ (1 / 2 : ℝ) * μ.real (Obs s) := by
    have hs := hg s
    have hlbox := hL s (g s) hs.2.1
    have hrbox := hR s (g s) hs.2.2
    have hlstart := (hI (L s).start.1 hlbox.1).2
    have hrstart := (hJ (R s).start.1 hrbox.1).1
    have hlend := (hI (L s).finish.1 hlbox.2.1).2
    have hrend := (hJ (R s).finish.1 hrbox.2.1).1
    have h₀ : (L s).start.1 < (R s).start.1 := by omega
    have h₁ : (L s).finish.1 ≤ (R s).finish.1 := by omega
    have hmid (x : ℤ) (hx : x ∈ Set.Ioo (0 : ℤ) w) :
        (L s).start.1 < x ∧ x < (R s).start.1 := ⟨hlstart.trans_lt hx.1, hx.2.trans_le hrstart⟩
    obtain ⟨b, c, p, hb, hbI, hc, _, hP⟩ := hs.1.2
    have hd := ClippedStripCrossing.disjoint_of_crossing_between (L s) (R s)
      (by omega) p hb hc (hmid _ hbI) (fun x hx => ⟨(hP x hx).1, (hP x hx).2.1⟩)
      (fun x hx hy => (not_le_of_gt hlt) ((hP x hx).2.2.trans (hlbox.2.2 x hy).2))
      (fun x hx hy => (not_le_of_gt hlt) ((hP x hx).2.2.trans (hrbox.2.2 x hy).2))
    obtain ⟨hp, hq, hD⟩ := betweenCycle_subset_selected_domains hlr hn' hs.2.1 hs.2.2
      (L s) (R s) h₀ h₁ hd hlbox hrbox
    have ha := slitFamilies_hasExcursionBounds hw hn a hlbox.1 hrbox.1
    have hbnd := (A s).strip_high_probability_given_selected_crossings_le_half
      href hpar hbound hφ hν hlr hn' hk I I J J s.1.1 s.1.2 h₀ h₁ hd rfl hp hq hD hcap
      (Set.Ioo 0 w) (slitColumns w 0) hmid ha
    simpa [traceObservation, Obs, H, μ] using hbnd
  have hcover : E ∩ H ⊆ (⋃ s : T, Obs s) ∩ H := by
    intro f hf
    obtain ⟨⟨L₀, hL₀, hLf⟩, ⟨R₀, hR₀, hRf⟩, hW⟩ := hf.1
    have hfirst : StripLowCrossing l r n I I (stripHeightExtension f.1) lo :=
      ⟨L₀.start, L₀.finish, L₀.walk, L₀.start_row, hL₀.1, L₀.finish_row, hL₀.2.1, L₀.isPath,
        fun x hx => ⟨⟨hL₀.2.2 x hx, L₀.rows x hx⟩, hLf x hx⟩, L₀.bottom, L₀.top⟩
    obtain ⟨p, hp, _⟩ := existsUnique_leftmostStripCrossing hlr hn' hfirst
    obtain ⟨q, hq⟩ := exists_rightmost_of_clipped hlr hn' R₀ hR₀.1 hR₀.2.1
      (fun x hx => ⟨hR₀.2.2 x hx, hRf x hx⟩)
    let s : T := ⟨(p, q), f, hf, hp, hq⟩
    exact ⟨Set.mem_iUnion.mpr ⟨s, ⟨hp, hq⟩, (fun x hx => (hL s f hp).2.2 x hx |>.2),
      (fun x hx => (hR s f hq).2.2 x hx |>.2), hW⟩, hf.2⟩
  have hsub : (⋃ s : T, Obs s) ⊆ E := Set.iUnion_subset hdata
  exact (measureReal_mono hcover).trans
    ((strip_high_probability_le_half_of_trace_partition μ Obs H hmeas hdisj hhalf).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by norm_num)))

/-- The four low crossing events on the odd slits, with the same
excursion alternative at each slit. -/
def slitFourLowEvents {n : ℕ} {ref : stripFaces n → ℤ} (w k : ℤ) (a : SlitExcursion) :
    Set (StripHeights ref) :=
  clippedStripCrossingEvent (slitExcursionPaths (n := n) w (-3) a) (Set.Iic (k / 4)) ∩
    (clippedStripCrossingEvent (slitExcursionPaths (n := n) w (-1) a) (Set.Iic (k / 4)) ∩
      (clippedStripCrossingEvent (slitExcursionPaths (n := n) w 1 a) (Set.Iic (k / 4)) ∩
        clippedStripCrossingEvent (slitExcursionPaths (n := n) w 3 a) (Set.Iic (k / 4))))

/-- A high clipped crossing of a slit appearing in the six-witness
event. The threshold is the integer ceiling of `3 * k / 4`. -/
def slitHighEvent {n : ℕ} {ref : stripFaces n → ℤ} (w k j : ℤ) : Set (StripHeights ref) :=
  clippedStripCrossingEvent (clippedSlitPaths (n := n) w j Set.univ) (Set.Ici ((3 * k + 3) / 4))

private theorem exists_column_bound {n : ℕ} (p : ClippedStripCrossing n) :
    ∃ m : ℕ, ∀ x ∈ p.walk.support, -(m : ℤ) ≤ x.1 ∧ x.1 ≤ m := by
  classical
  let S := (p.walk.support.map (fun x : Lattice => x.1.natAbs)).toFinset
  refine ⟨S.sup id, fun x hx => ?_⟩
  have hmem : x.1.natAbs ∈ S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hle : x.1.natAbs ≤ S.sup id := Finset.le_sup (f := id) hmem
  have hu : x.1 ≤ (x.1.natAbs : ℤ) := Int.le_natAbs
  have hl : -(x.1.natAbs : ℤ) ≤ x.1 := (abs_le.mp (le_of_eq (Int.abs_eq_natAbs x.1))).1
  omega

private theorem slitSixWitnesses_mono {n : ℕ} {ref : stripFaces n → ℤ} {l r l' r' : ℤ}
    (hl : l' ≤ l) (hr : r ≤ r') (w k : ℤ) (a : SlitExcursion) :
    slitSixWitnesses (ref := ref) l r w k a ⊆ slitSixWitnesses l' r' w k a := by
  intro g hg
  obtain ⟨⟨L, hL, hLf⟩, ⟨R, hR, hRf⟩, hW⟩ := hg
  refine ⟨⟨L, ⟨hL.1, hL.2.1, fun x hx => ?_⟩, hLf⟩,
    ⟨R, ⟨hR.1, hR.2.1, fun x hx => ?_⟩, hRf⟩, hW⟩
  · exact ⟨hl.trans (hL.2.2 x hx).1, (hL.2.2 x hx).2.trans_le hr⟩
  · exact ⟨hl.trans_lt (hR.2.2 x hx).1, (hR.2.2 x hx).2.trans hr⟩

private theorem slitHighEvent_subset_open_crossing {n : ℕ} {ref : stripFaces n → ℤ}
    {w k : ℤ} (hw : 0 < w) (hk : 44 ≤ k)
    (hlow : ∀ x : stripFaces n, x.1 ∈ stripBoundary n →
      x.1.1 ∈ slitColumns w (-1) ∪ slitColumns w 1 → ref x ≤ k / 4) :
    slitHighEvent (ref := ref) w k 0 ⊆
      stripHighSlitCrossing (Set.Ioo 0 w) (slitColumns w 0) ((3 * k + 3) / 4) := by
  rintro g ⟨p, hp, hh⟩
  have h₀ : 0 ≤ p.start.1 ∧ p.start.1 ≤ w := by simpa [slitColumns] using hp.1
  have hne : p.start.1 ≠ 0 ∧ p.start.1 ≠ w := by
    have hbound (hm : p.start.1 ∈ slitColumns w (-1) ∪ slitColumns w 1) : False := by
      have hlo := stripHeightExtension_le_of_row hlow g (Or.inl p.start_row) hm
      have hhi : (3 * k + 3) / 4 ≤ stripHeightExtension g.1 p.start :=
        hh p.start p.walk.start_mem_support
      omega
    exact ⟨fun he => hbound (.inl (by rw [he]; simp [slitColumns, hw.le])),
      fun he => hbound (.inr (by rw [he]; simp [slitColumns]; omega))⟩
  exact ⟨p.start, p.finish, p.walk, p.start_row, ⟨by omega, by omega⟩, p.finish_row, hp.2.1,
    fun x hx => ⟨(p.rows x hx).1, (p.rows x hx).2, hh x hx⟩⟩

/-- The one-half estimate for the union of all artificial rectangles.
This is the infinite-strip form of the clipped-witness comparison. -/
theorem slit_high_probability_on_witnesses_le_half {n M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    {w k : ℤ} (hw : 0 < w) (hn : 17 * w ≤ (n : ℤ)) (hk : 44 ≤ k) (a : SlitExcursion)
    (hcap : ∀ x : stripFaces n, x.1 ∈ stripBoundary n → ref x ≤ k)
    (hlow : ∀ x : stripFaces n, x.1 ∈ stripBoundary n →
      x.1.1 ∈ slitColumns w (-1) ∪ slitColumns w 1 → ref x ≤ k / 4) :
    let μ : Measure (StripHeights ref) := ν
    let E := ⋃ m : ℕ, slitSixWitnesses (ref := ref) (-(m : ℤ) - (2 * w + 1)) ((m : ℤ) + (2 * w + 1)) w k a
    μ.real (E ∩ slitHighEvent w k 0) ≤ (1 / 2 : ℝ) * μ.real E := by
  intro μ E
  let Eₘ (m : ℕ) := slitSixWitnesses (ref := ref) (-(m : ℤ) - (2 * w + 1)) ((m : ℤ) + (2 * w + 1)) w k a
  let H := slitHighEvent (ref := ref) w k 0
  have hmono : Monotone Eₘ := fun i j hij =>
    slitSixWitnesses_mono (by omega) (by omega) w k a
  have hH := slitHighEvent_subset_open_crossing (ref := ref) hw hk hlow
  have hhalf (m : ℕ) : μ.real (Eₘ m ∩ H) ≤ (1 / 2 : ℝ) * μ.real (Eₘ m) :=
    (measureReal_mono (Set.inter_subset_inter_right _ hH)).trans
      (slit_high_probability_on_six_witnesses_le_half href hpar hbound hφ hν hw hn hk
        (l := -(m : ℤ) - (2 * w + 1)) (r := (m : ℤ) + (2 * w + 1)) (by omega) (by omega) a hcap hlow)
  change μ.real ((⋃ m, Eₘ m) ∩ H) ≤ (1 / 2 : ℝ) * μ.real (⋃ m, Eₘ m)
  rw [iUnion_inter]
  have ht {S : ℕ → Set (StripHeights ref)} (hs : Monotone S) :
      Tendsto (fun j => μ.real (S j)) atTop (𝓝 (μ.real (⋃ j, S j))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hs)
  exact le_of_tendsto_of_tendsto' (ht (fun _ _ hij => Set.inter_subset_inter_left _ (hmono hij)))
    (tendsto_const_nhds.mul (ht hmono)) hhalf

private theorem slitFourLowEvents_inter_highSides_subset_six {n : ℕ} {ref : stripFaces n → ℤ}
    {w k : ℤ} (hw : 0 < w) (a : SlitExcursion) :
    (slitFourLowEvents (ref := ref) w k a ∩ (slitHighEvent w k (-2) ∩ slitHighEvent w k 2)) ⊆
      ⋃ m : ℕ, slitSixWitnesses (-(m : ℤ) - (2 * w + 1)) ((m : ℤ) + (2 * w + 1)) w k a := by
  intro g hg
  have hLows : g ∈ slitFourLowEvents w k a := hg.1
  have hneg₂ : g ∈ slitHighEvent w k (-2) := hg.2.1
  have h₂ : g ∈ slitHighEvent w k 2 := hg.2.2
  obtain ⟨hu, hL', hR', hv⟩ := hLows
  obtain ⟨L, hL, hLf⟩ := hL'
  obtain ⟨R, hR, hRf⟩ := hR'
  obtain ⟨aL, haL⟩ := exists_column_bound L
  obtain ⟨aR, haR⟩ := exists_column_bound R
  let m := max aL aR
  apply Set.mem_iUnion.mpr
  refine ⟨m, ⟨⟨L, ⟨hL.1.1, hL.1.2.1, fun x hx => ?_⟩, hLf⟩,
    ⟨R, ⟨hR.1.1, hR.1.2.1, fun x hx => ?_⟩, hRf⟩, hu, hneg₂, h₂, hv⟩⟩
  · have h := haL x hx
    have hm : (aL : ℤ) ≤ m := by exact_mod_cast le_max_left aL aR
    exact ⟨by omega, by omega⟩
  · have h := haR x hx
    have hm : (aR : ℤ) ≤ m := by exact_mod_cast le_max_right aL aR
    exact ⟨by omega, by omega⟩

/-- The deficit estimate of DCKMO Lemma 3.5 before comparison with the
single-slit law. One of the three clipped high events has deficit at
least one sixth of the four-low-event probability. -/
theorem exists_slitHighEvent_le_one_sub_sixth {n M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    {w k : ℤ} (hw : 0 < w) (hn : 17 * w ≤ (n : ℤ)) (hk : 44 ≤ k) (a : SlitExcursion)
    (hcap : ∀ x : stripFaces n, x.1 ∈ stripBoundary n → ref x ≤ k)
    (hlow : ∀ x : stripFaces n, x.1 ∈ stripBoundary n →
      x.1.1 ∈ slitColumns w (-1) ∪ slitColumns w 1 → ref x ≤ k / 4) :
    let μ : Measure (StripHeights ref) := ν
    ∃ j ∈ ({-2, 0, 2} : Finset ℤ), μ.real (slitHighEvent w k j) ≤
      1 - μ.real (slitFourLowEvents w k a) / 6 := by
  classical
  intro μ
  let L := slitFourLowEvents (ref := ref) w k a
  let H (j : ℤ) := slitHighEvent (ref := ref) w k j
  let E := ⋃ m : ℕ, slitSixWitnesses (ref := ref) (-(m : ℤ) - (2 * w + 1)) ((m : ℤ) + (2 * w + 1)) w k a
  have hm (j : ℤ) : MeasurableSet (H j) := measurableSet_clippedStripCrossingEvent _ measurableSet_Ici
  have h₀ := slit_high_probability_on_witnesses_le_half href hpar hbound hφ hν hw hn hk a hcap hlow
  have h₁ : μ.real (E ∩ H 0) + μ.real (E \ H 0) = μ.real E :=
    measureReal_inter_add_sdiff (hm 0)
  have hC j : μ.real (H j)ᶜ = 1 - μ.real (H j) := by
    rw [measureReal_compl (hm j), probReal_univ]
  have h₂ : μ.real (E \ H 0) ≤ 1 - μ.real (H 0) := by
    rw [← hC 0]
    exact measureReal_mono (fun _ hx => hx.2)
  have hE : μ.real E ≤ 2 * (1 - μ.real (H 0)) := by
    change μ.real (E ∩ H 0) ≤ (1 / 2 : ℝ) * μ.real E at h₀
    linarith
  have hsub : L ⊆ E ∪ ((H (-2))ᶜ ∪ (H 2)ᶜ) := by
    intro f hf
    by_cases hleft : f ∈ H (-2)
    · by_cases hright : f ∈ H 2
      · exact .inl (slitFourLowEvents_inter_highSides_subset_six hw a ⟨hf, hleft, hright⟩)
      · exact .inr (.inr hright)
    · exact .inr (.inl hleft)
  have h₃ : μ.real L ≤ μ.real E + (1 - μ.real (H (-2))) + (1 - μ.real (H 2)) := by
    have h := (measureReal_mono (μ := μ) hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _)))
    rw [hC (-2), hC 2] at h
    linarith
  have htop (j : ℤ) : μ.real (H j) ≤ 1 := by
    rw [← probReal_univ (μ := μ)]
    exact measureReal_mono (Set.subset_univ _)
  by_contra! h
  have hneg := h (-2) (by simp)
  have hzero := h 0 (by simp)
  have hpos := h 2 (by simp)
  change 1 - μ.real L / 6 < μ.real (H (-2)) at hneg
  change 1 - μ.real L / 6 < μ.real (H 0) at hzero
  change 1 - μ.real L / 6 < μ.real (H 2) at hpos
  linarith [htop (-2), htop 2]

end SquareIce.RaySpinka.DCKMOBoundaryPushing
