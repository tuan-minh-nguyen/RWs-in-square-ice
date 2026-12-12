import SquareIce.DCKMO.Comparison.MiddleStripReflection

/-!
# From the whole top row to the aligned slit

We split a clipped crossing according to its top endpoint. The two
off-slit events are compared to their reflected events. Their
intersections contain an aligned crossing. This proves the
endpoint estimate of DCKMO (3.14) with the factor $1/9$
(DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology SimpleGraph
open SquareIce Environment InfiniteVolume SquareIce.RaySpinkaGeneralHeight
open SquareIce.DCKMOStripBoundary SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- A high crossing in the middle strip from the bottom set to
the top set, with only one contact with each of these rows. -/
def middleStripCrossingBetweenEvent {n : ℕ} (I J : Set ℤ) (k : ℤ) :
    Set (StripHeights (flatStripReference (3 * n))) :=
  {g | ∃ p : ClippedStripCrossing n, p.start.1 ∈ I ∧ p.finish.1 ∈ J ∧
    ∀ x ∈ p.walk.support, k ≤ middleStripHeight g.1 x}

private def middleWindowCrossingBetween {n : ℕ} {l r : ℤ}
    (I J : Set ℤ) (k : ℤ) (g : stripRectangle l r (3 * n) → ℤ) : Prop :=
  clippedCrossingInRectangle (n := n) {p | p.start.1 ∈ I ∧ p.finish.1 ∈ J} l r (Set.Ici k)
    (fun x => bridgeWindowHeight g x.1)

private theorem middleWindowCrossingBetween_mono {n : ℕ} {l r : ℤ} (I J : Set ℤ) (k : ℤ) :
    Monotone (middleWindowCrossingBetween (n := n) (l := l) (r := r) I J k) :=
  fun _ _ hh => clippedCrossingInRectangle_high_mono _ _ _ _ (fun x => bridgeWindowHeight_mono hh x.1)

section Limit

variable {n : ℕ} {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))}

private def middleCrossingWindows (I J : Set ℤ) (k : ℤ) (j : ℕ) :
    Set (StripHeights (flatStripReference (3 * n))) :=
  {g | middleWindowCrossingBetween (l := -(j : ℤ)) (r := j) I J k (restrictToStripRectangle g.1)}

private theorem middleCrossingWindows_eq (I J : Set ℤ) (k : ℤ) (j : ℕ) :
    middleCrossingWindows (n := n) I J k j =
      {g | ∃ p : ClippedStripCrossing n, p.start.1 ∈ I ∧ p.finish.1 ∈ J ∧
        ∀ x ∈ p.walk.support, x ∈ stripRectangle (-(j : ℤ)) j n ∧ k ≤ middleStripHeight g.1 x} := by
  ext g
  constructor
  · rintro ⟨p, hp, hs, hh⟩
    refine ⟨p, hp.1, hp.2, fun x hx => ⟨hs x hx, ?_⟩⟩
    change k ≤ id (middleStripHeight g.1 x)
    rw [← bridgeWindowHeight_eq_middleStripHeight id g.1 x (hs x hx)]
    exact hh x hx
  · rintro ⟨p, ha, hz, hp⟩
    refine ⟨p, ⟨ha, hz⟩, fun x hx => (hp x hx).1, fun x hx => ?_⟩
    change k ≤ bridgeWindowHeight (id ∘ restrictToStripRectangle g.1) x
    rw [bridgeWindowHeight_eq_middleStripHeight id g.1 x (hp x hx).1]
    exact (hp x hx).2

private theorem middleCrossingWindows_mono (I J : Set ℤ) (k : ℤ) :
    Monotone (middleCrossingWindows (n := n) I J k) := by
  intro i j hij
  rw [middleCrossingWindows_eq, middleCrossingWindows_eq]
  rintro g ⟨p, ha, hz, hp⟩
  exact ⟨p, ha, hz, fun x hx =>
    ⟨stripRectangle_subset n (by omega) (by omega) (hp x hx).1, (hp x hx).2⟩⟩

private theorem middleStripCrossingBetweenEvent_eq_iUnion (I J : Set ℤ) (k : ℤ) :
    middleStripCrossingBetweenEvent (n := n) I J k = ⋃ j, middleCrossingWindows I J k j := by
  ext g
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨p, ha, hz, hp⟩
    obtain ⟨j, hj⟩ := support_bounded_columns p.walk
    refine ⟨j, ?_⟩
    rw [middleCrossingWindows_eq]
    exact ⟨p, ha, hz, fun x hx =>
      ⟨⟨⟨(hj x hx).1.le, (hj x hx).2.le⟩, p.rows x hx⟩, hp x hx⟩⟩
  · rintro ⟨j, hj⟩
    rw [middleCrossingWindows_eq] at hj
    obtain ⟨p, ha, hz, hp⟩ := hj
    exact ⟨p, ha, hz, fun x hx => (hp x hx).2⟩

private theorem tendsto_middleCrossingBetween_windows (I J : Set ℤ) (k : ℤ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    Tendsto (fun j => μ.real (middleCrossingWindows I J k j)) atTop
      (𝓝 (μ.real (middleStripCrossingBetweenEvent I J k))) := by
  intro μ
  rw [middleStripCrossingBetweenEvent_eq_iUnion]
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (middleCrossingWindows_mono I J k))

theorem measurableSet_middleStripCrossingBetweenEvent (I J : Set ℤ) (k : ℤ) :
    MeasurableSet (middleStripCrossingBetweenEvent (n := n) I J k) := by
  rw [middleStripCrossingBetweenEvent_eq_iUnion]
  exact MeasurableSet.iUnion (fun j => (isClopen_strip_window
    (middleWindowCrossingBetween (l := -(j : ℤ)) (r := j) I J k)).1.measurableSet)

variable {φ : ℕ → ℕ} (hφ : StrictMono φ)
variable (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
  (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
  (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))

include hφ hν in
theorem middleStripCrossingBetween_events_fkg (I J L R : Set ℤ) (k : ℤ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    μ.real (middleStripCrossingBetweenEvent I J k) * μ.real (middleStripCrossingBetweenEvent L R k) ≤
      μ.real (middleStripCrossingBetweenEvent I J k ∩ middleStripCrossingBetweenEvent L R k) := by
  intro μ
  rw [middleStripCrossingBetweenEvent_eq_iUnion I, middleStripCrossingBetweenEvent_eq_iUnion L]
  apply measureReal_mul_iUnion_le_inter_of_monotone μ
    (middleCrossingWindows_mono I J k) (middleCrossingWindows_mono L R k)
  intro j
  exact referenceStripProbability_limit_monotone_fkg (flatStripReference_isHeight (3 * n))
    (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n)) hφ hν
    (middleWindowCrossingBetween I J k) (middleWindowCrossingBetween L R k)
    (middleWindowCrossingBetween_mono I J k) (middleWindowCrossingBetween_mono L R k)

private theorem bridgeWindowHeight_reflect_eq {l r : ℤ} (h : stripFaces (3 * n) → ℤ)
    (x : Lattice) (hx : x ∈ stripRectangle l r n) :
    bridgeWindowHeight (restrictToStripRectangle h ∘ reflectRectangleRows l r (3 * n)) x =
      middleStripHeight h (reflectStripRows n x) := by
  let a : bridgeTallRectangle l r n := ⟨x, hx.1, by
    have hr : 0 ≤ x.2 ∧ x.2 ≤ (n : ℤ) := hx.2
    change -(n : ℤ) ≤ x.2 ∧ x.2 ≤ 2 * (n : ℤ)
    omega⟩
  let y := reflectRectangleRows l r (3 * n) (bridgeTallRectangleShift l r n a)
  change heightOnLattice (fun t : bridgeTallRectangle l r n => restrictToStripRectangle h
    (reflectRectangleRows l r (3 * n) (bridgeTallRectangleShift l r n t))) a.1 =
    stripHeightExtension h (x.1, (n : ℤ) - x.2 + (n : ℤ))
  rw [heightOnLattice_apply, ← stripHeightExtension_eq_rectangle h y]
  congr 1
  exact Prod.ext rfl (by change ((3 * n : ℕ) : ℤ) - (x.2 + (n : ℤ)) = (n : ℤ) - x.2 + (n : ℤ); omega)

include hφ hν in
/-- In the flat strip the probability of a clipped slit crossing is
invariant under exchanging its bottom and top slits. -/
theorem middleStripCrossingBetween_reflection_le (hn : 0 < n) (hne : Even (n : ℤ)) (I J : Set ℤ) (k : ℤ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    μ.real (middleStripCrossingBetweenEvent I J k) ≤ μ.real (middleStripCrossingBetweenEvent J I k) := by
  intro μ
  apply le_of_tendsto_of_tendsto' (tendsto_middleCrossingBetween_windows (ν := ν) I J k) tendsto_const_nhds
  intro j
  let P := middleWindowCrossingBetween (l := -(j : ℤ)) (r := j) (n := n) I J k
  have he : Even ((3 * n : ℕ) : ℤ) := by exact_mod_cast hne.mul_left 3
  have h := flatStrip_limit_reflect_rows_window (by omega : 0 < 3 * n) he hφ hν (by omega) P
  change μ.real (middleCrossingWindows I J k j) = μ.real _ at h
  rw [h]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  rintro g ⟨p, hp, hs, hh⟩
  refine ⟨p.reflectRows, hp.2, hp.1, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (mem_reflectRows_support p x).mp hx
  have hyh := hh y hy
  change k ≤ bridgeWindowHeight (restrictToStripRectangle g.1 ∘ reflectRectangleRows (-(j : ℤ)) j (3 * n)) y at hyh
  rw [← bridgeWindowHeight_reflect_eq g.1 y (hs y hy)]
  exact hyh

private theorem clippedStripCrossing_join {n : ℕ} (hn : 0 < n) (p q : ClippedStripCrossing n)
    (hord : (p.start.1 < q.start.1 ∧ q.finish.1 < p.finish.1) ∨
      (q.start.1 < p.start.1 ∧ p.finish.1 < q.finish.1)) :
    ∃ t : ClippedStripCrossing n, t.start = p.start ∧ t.finish = q.finish ∧
      ∀ x ∈ t.walk.support, x ∈ p.walk.support ∨ x ∈ q.walk.support := by
  classical
  have hab : p.start.2 < p.finish.2 := by rw [p.start_row, p.finish_row]; exact_mod_cast hn
  obtain ⟨x, hx, hx'⟩ := stripCrossings_intersect_of_reversed_order p.walk p.isPath hab
    (fun y hy => by rw [p.start_row, p.finish_row]; exact p.rows y hy)
    (fun y hy h => p.bottom y hy (h.trans p.start_row))
    (fun y hy h => p.top y hy (h.trans p.finish_row))
    q.walk (q.start_row.trans p.start_row.symm) (q.finish_row.trans p.finish_row.symm)
    (fun y hy => by rw [p.start_row, p.finish_row]; exact q.rows y hy)
    (hord.elim (fun h => .inl ⟨h.1.le, h.2.le⟩) (fun h => .inr ⟨h.1.le, h.2.le⟩))
  have hpEnd : p.finish ≠ x := by
    intro he
    have h := q.top p.finish (he.symm ▸ hx') p.finish_row
    exact (hord.elim (fun h => h.2.ne.symm) (fun h => h.2.ne)) (congrArg Prod.fst h)
  have hqStart : q.start ≠ x := by
    intro he
    have h := p.bottom q.start (he.symm ▸ hx) q.start_row
    exact (hord.elim (fun h => h.1.ne.symm) (fun h => h.1.ne)) (congrArg Prod.fst h)
  have hrev : x ∈ q.walk.reverse.support := by simpa only [Walk.support_reverse, List.mem_reverse] using hx'
  let u := p.walk.takeUntil x hx
  let v := q.walk.reverse.takeUntil x hrev
  let w := (u.append v.reverse).bypass
  have hsplit (y : Lattice) (hy : y ∈ w.support) : y ∈ u.support ∨ y ∈ v.support := by
    have hy' := (u.append v.reverse).support_bypass_subset_support hy
    simpa only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] using hy'
  have hpSub {y : Lattice} (hy : y ∈ u.support) : y ∈ p.walk.support :=
    p.walk.support_takeUntil_subset_support hx hy
  have hqSub {y : Lattice} (hy : y ∈ v.support) : y ∈ q.walk.support := by
    simpa only [Walk.support_reverse, List.mem_reverse] using q.walk.reverse.support_takeUntil_subset_support hrev hy
  have htop : p.finish ∉ u.support := Walk.endpoint_notMem_support_takeUntil p.isPath hx hpEnd
  have hbot : q.start ∉ v.support := Walk.endpoint_notMem_support_takeUntil q.isPath.reverse hrev hqStart
  refine ⟨⟨p.start, q.finish, w, p.start_row, q.finish_row, Walk.bypass_isPath _, ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
  · intro y hy
    exact (hsplit y hy).elim (fun h => p.rows y (hpSub h)) (fun h => q.rows y (hqSub h))
  · intro y hy hy₀
    rcases hsplit y hy with h | h
    · exact p.bottom y (hpSub h) hy₀
    · exact (hbot ((q.bottom y (hqSub h) hy₀) ▸ h)).elim
  · intro y hy hyn
    rcases hsplit y hy with h | h
    · exact (htop ((p.top y (hpSub h) hyn) ▸ h)).elim
    · exact q.top y (hqSub h) hyn
  · intro y hy
    exact (hsplit y hy).imp hpSub hqSub

include hφ hν in
private theorem middleStrip_aligned_slit_probability_ge_side_sq (hn : 0 < n) (hne : Even (n : ℤ))
    (I J : Set ℤ) (k : ℤ)
    (hord : (∀ i ∈ I, ∀ j ∈ J, i < j) ∨ (∀ i ∈ I, ∀ j ∈ J, j < i)) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    (μ.real (middleStripCrossingBetweenEvent I J k)) ^ 2 ≤
      μ.real (middleStripCrossingBetweenEvent I I k) := by
  intro μ
  have hr := middleStripCrossingBetween_reflection_le hφ hν hn hne I J k
  have hf := middleStripCrossingBetween_events_fkg hφ hν I J J I k
  rw [pow_two]
  apply (mul_le_mul_of_nonneg_left hr measureReal_nonneg).trans (hf.trans ?_)
  refine measureReal_mono ?_ (measure_ne_top μ _)
  rintro g ⟨⟨p, hp₀, hp₁, hp⟩, ⟨q, hq₀, hq₁, hq⟩⟩
  have he : (p.start.1 < q.start.1 ∧ q.finish.1 < p.finish.1) ∨
      (q.start.1 < p.start.1 ∧ p.finish.1 < q.finish.1) :=
    hord.elim (fun h => .inl ⟨h _ hp₀ _ hq₀, h _ hq₁ _ hp₁⟩)
      (fun h => .inr ⟨h _ hp₀ _ hq₀, h _ hq₁ _ hp₁⟩)
  obtain ⟨t, ht₀, ht₁, ht⟩ := clippedStripCrossing_join hn p q he
  exact ⟨t, ht₀.symm ▸ hp₀, ht₁.symm ▸ hq₁, fun x hx => (ht x hx).elim (hp x) (hq x)⟩

include hφ hν in
/-- The aligned-slit probability is at least one ninth of the square
of the probability of reaching the top row. -/
theorem middleStrip_aligned_slit_probability_ge_topRow_sq (hn : 0 < n) (hne : Even (n : ℤ))
    (w k : ℤ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    let I : Set ℤ := Set.Icc 0 w
    ((μ.real (middleStripCrossingBetweenEvent I Set.univ k)) / 3) ^ 2 ≤
      μ.real (middleStripCrossingEvent I id k) := by
  intro μ I
  let A (J : Set ℤ) := middleStripCrossingBetweenEvent (n := n) I J k
  let J : Set ℤ := Set.Iio 0
  let L : Set ℤ := Set.Ioi w
  let t := μ.real (A Set.univ) / 3
  have ht : 0 ≤ t := div_nonneg measureReal_nonneg (by norm_num)
  have ht' : t ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 3)).mpr (measureReal_le_one.trans (by norm_num))
  have hcover : A Set.univ ⊆ A I ∪ (A J ∪ A L) := by
    rintro g ⟨p, hp₀, _, hp⟩
    rcases lt_or_ge p.finish.1 0 with h₀ | h₀
    · exact Or.inr (Or.inl ⟨p, hp₀, h₀, hp⟩)
    rcases le_or_gt p.finish.1 w with h₁ | h₁
    · exact Or.inl ⟨p, hp₀, ⟨h₀, h₁⟩, hp⟩
    · exact Or.inr (Or.inr ⟨p, hp₀, h₁, hp⟩)
  have hsum := (measureReal_mono hcover (measure_ne_top μ _)).trans
    ((measureReal_union_le (μ := μ) (A I) (A J ∪ A L)).trans
      (add_le_add le_rfl (measureReal_union_le (μ := μ) (A J) (A L))))
  have hcase : t ≤ μ.real (A I) ∨ t ≤ μ.real (A J) ∨ t ≤ μ.real (A L) := by
    by_contra! h
    dsimp only [t] at h
    linarith only [hsum, h.1, h.2.1, h.2.2]
  change t ^ 2 ≤ μ.real (A I)
  rcases hcase with h | h | h
  · exact (pow_two t ▸ mul_le_of_le_one_right ht ht').trans h
  · exact (pow_le_pow_left₀ ht h 2).trans (middleStrip_aligned_slit_probability_ge_side_sq hφ hν hn hne
      I J k (Or.inr (fun i hi j hj => lt_of_lt_of_le (show j < 0 from hj) hi.1)))
  · exact (pow_le_pow_left₀ ht h 2).trans (middleStrip_aligned_slit_probability_ge_side_sq hφ hν hn hne
      I L k (Or.inl (fun i hi j hj => lt_of_le_of_lt hi.2 (show w < j from hj))))

include hφ hν in
/-- Horizontal translations by an even number of columns preserve
the probability of a crossing between arbitrary slits. -/
theorem middleStripCrossingBetween_translate_le {d : ℤ} (hd : Even d) (I J : Set ℤ) (k : ℤ) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    μ.real (middleStripCrossingBetweenEvent I J k) ≤
      μ.real (middleStripCrossingBetweenEvent {x | x - d ∈ I} {x | x - d ∈ J} k) := by
  intro μ
  apply le_of_tendsto_of_tendsto' (tendsto_middleCrossingBetween_windows (ν := ν) I J k) tendsto_const_nhds
  intro j
  let P := middleWindowCrossingBetween (l := -(j : ℤ)) (r := j) (n := n) I J k
  have h := flatStrip_reference_limit_transport_window hd rfl hφ hν
    (flatStripReference_isHeight (3 * n)) (flatStripReference_parity (3 * n))
    (flatStripReference_bound (3 * n)) hν (by omega) P
  change μ.real (middleCrossingWindows I J k j) = μ.real _ at h
  rw [h]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  rintro g ⟨p, hp, hs, hh⟩
  refine ⟨p.horizontalTranslate d, ?_, ?_, fun x hx => ?_⟩
  · change p.start.1 + d - d ∈ I
    simpa using hp.1
  · change p.finish.1 + d - d ∈ J
    simpa using hp.2
  obtain ⟨y, hy, rfl⟩ := (mem_horizontalTranslate_support p d x).mp hx
  change k ≤ id (middleStripHeight g.1 (horizontalShift d y))
  rw [← bridgeWindowHeight_motion_eq (d := d) id g.1 y (hs y hy)]
  exact hh y hy

end Limit

end SquareIce.RaySpinka.DCKMOBoundaryPushing
