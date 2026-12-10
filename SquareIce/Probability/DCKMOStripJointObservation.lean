import SquareIce.Probability.DCKMOStripExtremalObservation
import SquareIce.Probability.DCKMOSlitComparison
import SquareIce.Probability.DCKMOStripBetween

/-!
# Conditioning on the two extremal strip crossings

The rightmost path is selected by reflection. Once the region between
the crossings lies on the resampling side of both, their joint
selection is determined by the exterior and boundary heights.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology
open SquareIce Environment InfiniteVolume SimpleGraph
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOQuadParity SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- The rightmost crossing is the leftmost crossing of the reflected
strip, with the intervals and heights reflected as well. -/
def IsRightmostStripCrossing (l r : ℤ) (n : ℕ) (I J : Set ℤ) (h : Lattice → ℤ) (k : ℤ)
    (p : latticeGraph.Walk (-l, 0) (-l, (n : ℤ))) : Prop :=
  IsLeftmostStripCrossing (-r) (-l) n ((fun x : ℤ => -x) ⁻¹' I) ((fun x : ℤ => -x) ⁻¹' J)
    (h ∘ verticalFaceReflection 0) k p

private theorem walk_map_verticalReflection_contact {a b z : Lattice} (m : ℤ)
    (p : latticeGraph.Walk a b) {y : ℤ} (hp : ∀ x ∈ p.support, x.2 = y → x = z) :
    ∀ x ∈ (p.map (latticeGraphVerticalReflection m).toHom).support,
      x.2 = y → x = verticalFaceReflection m z := by
  intro x hx hy
  have he := hp _ ((mem_walk_map_verticalReflection_support p m x).mp hx) hy
  simpa only [verticalFaceReflection_involutive] using congrArg (verticalFaceReflection m) he

private theorem low_walk_map_verticalReflection_support {a b : Lattice} {l r k : ℤ} {n : ℕ}
    {h : Lattice → ℤ} (p : latticeGraph.Walk a b)
    (hp : ∀ x ∈ p.support, x ∈ Set.Ioc l r ×ˢ Set.Icc (0 : ℤ) n ∧ h x ≤ k) :
    ∀ x ∈ (p.map (latticeGraphVerticalReflection 0).toHom).support,
      x ∈ Set.Ico (-r) (-l) ×ˢ Set.Icc (0 : ℤ) n ∧ (h ∘ verticalFaceReflection 0) x ≤ k := by
  intro x hx
  obtain ⟨⟨⟨hlo, hhi⟩, hy⟩, hh⟩ := hp _ ((mem_walk_map_verticalReflection_support p 0 x).mp hx)
  change l < 2 * 0 - x.1 at hlo
  change 2 * 0 - x.1 ≤ r at hhi
  exact ⟨⟨⟨by omega, by omega⟩, hy⟩, hh⟩

private theorem neg_interval_mem_verticalReflection {a : Lattice} {I : Set ℤ} (ha : a.1 ∈ I) :
    (verticalFaceReflection 0 a).1 ∈ (fun x : ℤ => -x) ⁻¹' I := by
  change -(2 * 0 - a.1) ∈ I
  simpa using ha

/-- A low crossing strictly inside the artificial vertical sides
determines a unique rightmost crossing. -/
theorem existsUnique_rightmostStripCrossing {l r : ℤ} {n : ℕ} (hlr : l < r) (hn : 1 < n)
    {I J : Set ℤ} {h : Lattice → ℤ} {k : ℤ}
    (hcross : StripLowCrossing (l + 1) r n I J h k) :
    ∃! p, IsRightmostStripCrossing l r n I J h k p := by
  apply existsUnique_leftmostStripCrossing (by omega : -r < -l) hn
  obtain ⟨a, b, p, ha, hI, hb, hJ, hp, hbox, hbot, htop⟩ := hcross
  let R := latticeGraphVerticalReflection 0
  have hp' (x : Lattice) (hx : x ∈ p.support) :
      x ∈ Set.Ioc l r ×ˢ Set.Icc (0 : ℤ) n ∧ h x ≤ k := by
    obtain ⟨⟨⟨hlo, hhi⟩, hy⟩, hh⟩ := hbox x hx
    exact ⟨⟨⟨by omega, hhi.le⟩, hy⟩, hh⟩
  refine ⟨verticalFaceReflection 0 a, verticalFaceReflection 0 b, p.map R.toHom,
    ha, neg_interval_mem_verticalReflection hI, hb, neg_interval_mem_verticalReflection hJ,
    hp.map R.injective, low_walk_map_verticalReflection_support p hp',
    walk_map_verticalReflection_contact 0 p hbot, walk_map_verticalReflection_contact 0 p htop⟩

/-- Agreement on the observed faces of the original domain gives
agreement on the observed faces of the reflected domain. -/
theorem isRightmostStripCrossing_congr_of_agree {l r : ℤ} {n : ℕ} (hlr : l < r) (hn : 1 < n)
    {I J : Set ℤ} {k : ℤ} {f g : Lattice → ℤ}
    {w : latticeGraph.Walk (-l, 0) (-l, (n : ℤ))}
    {V : Set Lattice}
    (hV : verticalPrimalReflection 0 ⁻¹' V ⊆ latticeCycleInterior (w.append (stripRightClosingArc (-l) n)))
    (hfg : ∀ x, ¬ faceCorners x ⊆ V → f x = g x) :
    IsRightmostStripCrossing l r n I J f k w ↔ IsRightmostStripCrossing l r n I J g k w := by
  apply isLeftmostStripCrossing_congr_of_agree (show -r < -l by omega) hn hV
  intro x hx
  apply hfg (verticalFaceReflection 0 x)
  intro hall
  apply hx
  intro y hy
  exact hall ((verticalReflection_mem_faceCorners_iff 0 y x).mpr hy)

private theorem mem_stripRowPath_verticalReflection_edges {a b : Lattice} (m : ℤ)
    (h : a.1 ≤ b.1) (hy : a.2 = b.2)
    (h' : (verticalFaceReflection m b).1 ≤ (verticalFaceReflection m a).1)
    (hy' : (verticalFaceReflection m b).2 = (verticalFaceReflection m a).2)
    (e : Sym2 Lattice) :
    Sym2.map (verticalFaceReflection m) e ∈
      (stripRowPath (a := verticalFaceReflection m b) (b := verticalFaceReflection m a) h' hy').edges ↔
      e ∈ (stripRowPath (a := a) (b := b) h hy).edges := by
  rw [mem_stripRowPath_edges (a := verticalFaceReflection m b) (b := verticalFaceReflection m a),
    mem_stripRowPath_edges (a := a) (b := b)]
  change (∃ j, 2 * m - b.1 ≤ j ∧ j < 2 * m - a.1 ∧
      Sym2.map (verticalFaceReflection m) e = s((j, b.2), (j + 1, b.2))) ↔ _
  constructor
  · rintro ⟨j, h₁, h₂, he⟩
    let i := 2 * m - j - 1
    refine ⟨i, by dsimp [i]; omega, by dsimp [i]; omega, ?_⟩
    have he' := congrArg (Sym2.map (verticalFaceReflection m)) he
    rw [verticalFaceReflection_map_edge_involutive, Sym2.map_mk] at he'
    have hl : verticalFaceReflection m (j, b.2) = (i + 1, a.2) :=
      Prod.ext (by dsimp [i, verticalFaceReflection]; omega) hy.symm
    have hr : verticalFaceReflection m (j + 1, b.2) = (i, a.2) :=
      Prod.ext (by dsimp [i, verticalFaceReflection]; omega) hy.symm
    rw [hl, hr, Sym2.eq_swap] at he'
    exact he'
  · rintro ⟨i, h₁, h₂, rfl⟩
    let j := 2 * m - i - 1
    refine ⟨j, by dsimp [j]; omega, by dsimp [j]; omega, ?_⟩
    have hl : verticalFaceReflection m (i, a.2) = (j + 1, b.2) :=
      Prod.ext (by dsimp [j, verticalFaceReflection]; omega) hy
    have hr : verticalFaceReflection m (i + 1, a.2) = (j, b.2) :=
      Prod.ext (by dsimp [j, verticalFaceReflection]; omega) hy
    rw [Sym2.map_mk, hl, hr, Sym2.eq_swap]

/-- The reflected between-crossings cycle starts at the reflection of
the right path, which is now the left path. -/
def reflectedStripBetweenCycle {a b c d : Lattice} (m : ℤ)
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2) :
    latticeGraph.Walk (verticalFaceReflection m c) (verticalFaceReflection m c) :=
  let R := (latticeGraphVerticalReflection m).toHom
  stripBetweenCycle (q.map R) (p.map R)
    (show (verticalFaceReflection m c).1 ≤ (verticalFaceReflection m a).1 from by
      dsimp [verticalFaceReflection]; omega)
    (show (verticalFaceReflection m d).1 ≤ (verticalFaceReflection m b).1 from by
      dsimp [verticalFaceReflection]; omega)
    ha.symm hb.symm

/-- The region between two crossings is reflected into the region
between the two reflected crossings. -/
theorem latticeCycleInterior_reflectedStripBetweenCycle {a b c d : Lattice} (m : ℤ)
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2)
    (hγ : (stripBetweenCycle p q hac hbd ha hb).IsTrail)
    (hδ : (reflectedStripBetweenCycle m p q hac hbd ha hb).IsTrail) (x : Lattice) :
    verticalPrimalReflection m x ∈ latticeCycleInterior (reflectedStripBetweenCycle m p q hac hbd ha hb) ↔
      x ∈ latticeCycleInterior (stripBetweenCycle p q hac hbd ha hb) := by
  apply latticeCycleInterior_verticalReflection_of_edges _ _ hγ hδ m _ x
  intro e
  let R := (latticeGraphVerticalReflection m).toHom
  let P : latticeGraph.Walk (verticalFaceReflection m a) (verticalFaceReflection m b) := p.map R
  let Q : latticeGraph.Walk (verticalFaceReflection m c) (verticalFaceReflection m d) := q.map R
  have hbot : (verticalFaceReflection m c).1 ≤ (verticalFaceReflection m a).1 := by
    dsimp [verticalFaceReflection]
    omega
  have htop : (verticalFaceReflection m d).1 ≤ (verticalFaceReflection m b).1 := by
    dsimp [verticalFaceReflection]
    omega
  let B : latticeGraph.Walk (verticalFaceReflection m c) (verticalFaceReflection m a) :=
    stripRowPath hbot ha.symm
  let T : latticeGraph.Walk (verticalFaceReflection m d) (verticalFaceReflection m b) :=
    stripRowPath htop hb.symm
  have hB : Sym2.map (verticalFaceReflection m) e ∈ B.edges ↔
      e ∈ (stripRowPath (a := a) (b := c) hac ha).edges :=
    mem_stripRowPath_verticalReflection_edges (a := a) (b := c) m hac ha hbot ha.symm e
  have hT : Sym2.map (verticalFaceReflection m) e ∈ T.edges ↔
      e ∈ (stripRowPath (a := b) (b := d) hbd hb).edges :=
    mem_stripRowPath_verticalReflection_edges (a := b) (b := d) m hbd hb htop hb.symm e
  have hP : Sym2.map (verticalFaceReflection m) e ∈ P.edges ↔ e ∈ p.edges :=
    (mem_walk_map_verticalReflection_edges p m (Sym2.map (verticalFaceReflection m) e)).trans
      (by rw [verticalFaceReflection_map_edge_involutive])
  have hQ : Sym2.map (verticalFaceReflection m) e ∈ Q.edges ↔ e ∈ q.edges :=
    (mem_walk_map_verticalReflection_edges q m (Sym2.map (verticalFaceReflection m) e)).trans
      (by rw [verticalFaceReflection_map_edge_involutive])
  have hE₁ : Sym2.map (verticalFaceReflection m) e ∈ (reflectedStripBetweenCycle m p q hac hbd ha hb).edges ↔
      (Sym2.map (verticalFaceReflection m) e ∈ Q.edges ∨ Sym2.map (verticalFaceReflection m) e ∈ T.edges) ∨
        Sym2.map (verticalFaceReflection m) e ∈ P.edges ∨ Sym2.map (verticalFaceReflection m) e ∈ B.edges :=
    mem_stripBetweenCycle_edges Q P hbot htop ha.symm hb.symm (Sym2.map (verticalFaceReflection m) e)
  have hE₂ := mem_stripBetweenCycle_edges p q hac hbd ha hb e
  constructor
  · intro he
    apply hE₂.mpr
    rcases hE₁.mp he with (he | he) | he | he
    · exact Or.inr (Or.inl (hQ.mp he))
    · exact Or.inl (Or.inr (hT.mp he))
    · exact Or.inl (Or.inl (hP.mp he))
    · exact Or.inr (Or.inr (hB.mp he))
  · intro he
    apply hE₁.mpr
    rcases hE₂.mp he with (he | he) | he | he
    · exact Or.inr (Or.inl (hP.mpr he))
    · exact Or.inl (Or.inr (hT.mpr he))
    · exact Or.inl (Or.inl (hQ.mpr he))
    · exact Or.inr (Or.inr (hB.mpr he))

/-- If the two original crossings are disjoint and ordered on both
rows, their reflection still bounds a simple cycle. -/
theorem reflectedStripBetweenCycle_isCycle {a b c d : Lattice} (m : ℤ)
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d) (hp : p.IsPath) (hq : q.IsPath)
    (hac : a.1 < c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2) (hab : a.2 < b.2)
    (hp₀ : ∀ x ∈ p.support, x.2 = a.2 → x = a) (hp₁ : ∀ x ∈ p.support, x.2 = b.2 → x = b)
    (hq₀ : ∀ x ∈ q.support, x.2 = c.2 → x = c) (hq₁ : ∀ x ∈ q.support, x.2 = d.2 → x = d)
    (hdisj : ∀ x ∈ p.support, x ∉ q.support) :
    (reflectedStripBetweenCycle m p q hac.le hbd ha hb).IsCycle := by
  let R := latticeGraphVerticalReflection m
  have hstrict : (verticalFaceReflection m c).1 < (verticalFaceReflection m a).1 := by
    dsimp [verticalFaceReflection]
    omega
  have hrow : c.2 < d.2 := by omega
  change (stripBetweenCycle (q.map R.toHom) (p.map R.toHom) hstrict.le
    (show (verticalFaceReflection m d).1 ≤ (verticalFaceReflection m b).1 by
      dsimp [verticalFaceReflection]; omega) ha.symm hb.symm).IsCycle
  apply stripBetweenCycle_isCycle _ _ (hq.map R.injective) (hp.map R.injective)
    hstrict _ ha.symm hb.symm hrow
    (walk_map_verticalReflection_contact m q hq₀) (walk_map_verticalReflection_contact m q hq₁)
    (walk_map_verticalReflection_contact m p hp₀) (walk_map_verticalReflection_contact m p hp₁)
  intro x hx hxp
  exact (hdisj _ ((mem_walk_map_verticalReflection_support p m x).mp hxp)
    ((mem_walk_map_verticalReflection_support q m x).mp hx)).elim

/-- The between-crossings region lies on the resampling side of the
rightmost path when its right boundary is an admissible crossing
between the same intervals. -/
theorem stripBetweenCycleInterior_subset_rightmost {a b c d : Lattice}
    {l r : ℤ} {n : ℕ} {I J : Set ℤ} {h : Lattice → ℤ} {k : ℤ} (hlr : l < r) (hn : 1 < n)
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hac : a.1 < c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = 0) (hc : c.2 = 0) (hb : b.2 = n) (hd : d.2 = n)
    (hq : q.IsPath) (hI : c.1 ∈ I) (hJ : d.1 ∈ J)
    (hP : ∀ x ∈ p.support, x ∈ Set.Icc l r ×ˢ Set.Icc (0 : ℤ) n)
    (hQ : ∀ x ∈ q.support, x ∈ Set.Ioc l r ×ˢ Set.Icc (0 : ℤ) n ∧ h x ≤ k)
    (hbot : ∀ x ∈ q.support, x.2 = 0 → x = c) (htop : ∀ x ∈ q.support, x.2 = n → x = d)
    (hγ : (stripBetweenCycle p q hac.le hbd (ha.trans hc.symm) (hb.trans hd.symm)).IsCycle)
    (hδ : (reflectedStripBetweenCycle 0 p q hac.le hbd (ha.trans hc.symm) (hb.trans hd.symm)).IsCycle)
    {w : latticeGraph.Walk (-l, 0) (-l, (n : ℤ))}
    (hw : IsRightmostStripCrossing l r n I J h k w) :
    verticalPrimalReflection 0 ⁻¹' latticeCycleInterior
      (stripBetweenCycle p q hac.le hbd (ha.trans hc.symm) (hb.trans hd.symm)) ⊆
      latticeCycleInterior (w.append (stripRightClosingArc (-l) n)) := by
  let R := latticeGraphVerticalReflection 0
  let L := q.map R.toHom
  let U := p.map R.toHom
  have hU (x : Lattice) (hx : x ∈ U.support) :
      x ∈ Set.Icc (-r) (-l) ×ˢ Set.Icc (0 : ℤ) n := by
    obtain ⟨⟨hlo, hhi⟩, hy⟩ := hP _ ((mem_walk_map_verticalReflection_support p 0 x).mp hx)
    change l ≤ 2 * 0 - x.1 at hlo
    change 2 * 0 - x.1 ≤ r at hhi
    exact ⟨⟨by omega, by omega⟩, hy⟩
  have hca : (verticalFaceReflection 0 c).1 < (verticalFaceReflection 0 a).1 := by
    simpa [verticalFaceReflection] using hac
  have hdb : (verticalFaceReflection 0 d).1 ≤ (verticalFaceReflection 0 b).1 := by
    simpa [verticalFaceReflection] using hbd
  have hinc : latticeCycleInterior (reflectedStripBetweenCycle 0 p q hac.le
      hbd (ha.trans hc.symm) (hb.trans hd.symm)) ⊆ latticeCycleInterior (w.append (stripRightClosingArc (-l) n)) :=
    stripBetweenCycleInterior_subset_leftmost (by omega : -r < -l) hn L U hca hdb
      hc ha hd hb (hq.map R.injective) (neg_interval_mem_verticalReflection hI)
      (neg_interval_mem_verticalReflection hJ) (low_walk_map_verticalReflection_support q hQ) hU
      (walk_map_verticalReflection_contact 0 q hbot) (walk_map_verticalReflection_contact 0 q htop) hδ hw
  intro z hz
  have hz' := (latticeCycleInterior_reflectedStripBetweenCycle 0 p q hac.le hbd (ha.trans hc.symm)
    (hb.trans hd.symm) hγ.isTrail hδ.isTrail (verticalPrimalReflection 0 z)).mpr hz
  exact hinc (by simpa only [verticalPrimalReflection_involutive] using hz')

/-- Both selected strip crossings are determined by the observed
heights of any region on the resampling side of both. -/
theorem exists_measurable_strip_extrema_exterior {l r : ℤ} {n : ℕ}
    (hlr : l < r) (hn : 1 < n) (I J I' J' : Set ℤ) (k : ℤ)
    (p : latticeGraph.Walk (r, 0) (r, (n : ℤ)))
    (q : latticeGraph.Walk (-l, 0) (-l, (n : ℤ)))
    {V : Set Lattice} (hDS : generatedFaceDomain V ⊆ stripFaces n)
    (hV : V ⊆ latticeCycleInterior (p.append (stripRightClosingArc r n)))
    (hR : verticalPrimalReflection 0 ⁻¹' V ⊆ latticeCycleInterior (q.append (stripRightClosingArc (-l) n))) :
    let X := heightTraceExterior hDS (generatedFaceBoundary V)
    ∃ F : Set (X → ℤ), MeasurableSet F ∧ ∀ h : stripFaces n → ℤ,
      (IsLeftmostStripCrossing l r n I J (stripHeightExtension h) k p ∧
        IsRightmostStripCrossing l r n I' J' (stripHeightExtension h) k q) ↔ X.domRestrict h ∈ F := by
  apply exists_measurable_observedStripPredicate hDS
    (fun h => IsLeftmostStripCrossing l r n I J h k p ∧ IsRightmostStripCrossing l r n I' J' h k q)
  · intro f g hagree
    exact and_congr (isLeftmostStripCrossing_congr_of_agree hlr hn hV hagree)
      (isRightmostStripCrossing_congr_of_agree hlr hn hR hagree)
  · intro H hH
    exact (measurableSet_isLeftmostStripCrossing H hH p).inter
      (measurableSet_isLeftmostStripCrossing (fun g => H g ∘ verticalFaceReflection 0)
        (fun x => hH (verticalFaceReflection 0 x)) q)

/-- The two simultaneous extremal selections give the exact uniform
law at a realised boundary trace. -/
theorem generatedFace_stripProbability_extrema_spatialMarkov {n M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    {l r : ℤ} (hlr : l < r) (hn : 1 < n)
    (I J I' J' : Set ℤ) (k : ℤ) (p : latticeGraph.Walk (r, 0) (r, (n : ℤ)))
    (q : latticeGraph.Walk (-l, 0) (-l, (n : ℤ)))
    {V : Set Lattice} {u v : ℤ} (hD : generatedFaceDomain V ⊆ stripRectangle u v n)
    (hV : V ⊆ latticeCycleInterior (p.append (stripRightClosingArc r n)))
    (hR : verticalPrimalReflection 0 ⁻¹' V ⊆ latticeCycleInterior (q.append (stripRightClosingArc (-l) n)))
    (f : StripHeights ref)
    (P : (generatedFaceDomain V → ℤ) → Prop) :
    let hDS := hD.trans (stripRectangle_subset_stripFaces u v n)
    let ξ := restrictToSubset hDS f.1
    let A := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ
    let _ : Finite A := (finite_nonempty_generatedFaceTrace_of_stripHeight hbound hD f).1
    let _ : Nonempty A := (finite_nonempty_generatedFaceTrace_of_stripHeight hbound hD f).2
    let μ : Measure (StripHeights ref) := ν
    let Obs := {g : StripHeights ref |
      (∀ x ∈ generatedFaceBoundary V, restrictToSubset hDS g.1 x = ξ x) ∧
      (IsLeftmostStripCrossing l r n I J (stripHeightExtension g.1) k p ∧
        IsRightmostStripCrossing l r n I' J' (stripHeightExtension g.1) k q)}
    μ.real (Obs ∩ {g | P (restrictToSubset hDS g.1)}) =
      finiteUniformMass (fun g : A => P g.1) * μ.real Obs := by
  let hDS := hD.trans (stripRectangle_subset_stripFaces u v n)
  let ξ := restrictToSubset hDS f.1
  let A := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
    (generatedFaceBoundary V) ξ
  let _ : Finite A := (finite_nonempty_generatedFaceTrace_of_stripHeight hbound hD f).1
  let _ : Nonempty A := (finite_nonempty_generatedFaceTrace_of_stripHeight hbound hD f).2
  let X := heightTraceExterior hDS (generatedFaceBoundary V)
  let μ : Measure (StripHeights ref) := ν
  let Obs := {g : StripHeights ref |
    (∀ x ∈ generatedFaceBoundary V, restrictToSubset hDS g.1 x = ξ x) ∧
    (IsLeftmostStripCrossing l r n I J (stripHeightExtension g.1) k p ∧
      IsRightmostStripCrossing l r n I' J' (stripHeightExtension g.1) k q)}
  change μ.real (Obs ∩ _) = finiteUniformMass (fun g : A => P g.1) * μ.real Obs
  obtain ⟨F, hF, hselect⟩ := exists_measurable_strip_extrema_exterior hlr hn I J I' J' k p q hDS hV hR
  have hObs : Obs = {g : StripHeights ref |
      (∀ x ∈ generatedFaceBoundary V, restrictToSubset hDS g.1 x = ξ x) ∧ X.domRestrict g.1 ∈ F} := by
    ext g
    exact and_congr_right (fun _ => hselect g.1)
  rw [hObs]
  exact generatedFace_referenceStripProbability_limit_spatialMarkov href hpar hbound hφ hν hD ξ
    (fun _ _ h _ => f.2.1 h) P F hF

end SquareIce.RaySpinka.DCKMOBoundaryPushing
