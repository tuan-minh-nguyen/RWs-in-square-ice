import SquareIce.Probability.DCKMOSlitHalfBound
import SquareIce.Probability.DCKMOSlitObservation

/-!
# The right excursion in the slit comparison

The domain between the two low paths is enlarged by the reflected
first-hit region. We compare the high and low crossings under the
same enlarged law, as in DCKMO Lemma 3.5 (DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory SimpleGraph
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.SignedCrossingSign SquareIce.RaySpinkaPlanarFKG
open SquareIce.DCKMOQuadParity SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private theorem mem_generatedFaceDomain_of_cycle_support {a x : Lattice}
    (γ : latticeGraph.Walk a a) (hγ : γ.IsCycle) (hx : x ∈ γ.support) :
    x ∈ generatedFaceDomain (latticeCycleInterior γ) := by
  let _ : Fintype (latticeCycleInterior γ) := (latticeCycleInterior_finite γ).fintype
  obtain ⟨e, he, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hγ.not_nil).mp hx
  apply mem_generatedFaceDomain_of_ambient_boundary (e := e) _ hxe
  rw [ambientGeneratedFaceBoundaryEdges_latticeCycleInterior γ hγ.isTrail]
  exact List.mem_toFinset.mpr he

private theorem stripBetween_bottom_le {n : ℕ} {L R : ClippedStripCrossing n}
    (hn : 0 < n) (h₀ : L.start.1 ≤ R.start.1) (h₁ : L.finish.1 ≤ R.finish.1)
    (hγ : (L.betweenCycle R h₀ h₁).IsCycle) {x : Lattice}
    (hx : x ∈ generatedFaceDomain (latticeCycleInterior (L.betweenCycle R h₀ h₁)))
    (hrow : x.2 = 0)
    (hrows : ∀ y ∈ generatedFaceDomain (latticeCycleInterior (L.betweenCycle R h₀ h₁)),
      L.start.2 ≤ y.2 ∧ y.2 ≤ L.finish.2) :
    x.1 ≤ R.start.1 := by
  let γ := L.betweenCycle R h₀ h₁
  let V := latticeCycleInterior γ
  let _ : Fintype V := (latticeCycleInterior_finite γ).fintype
  let u : generatedFaceDomain V := ⟨x, hx⟩
  have hB : u ∈ generatedFaceBoundary V :=
    mem_generatedFaceBoundary_of_extremal_row hrows u (.inl (hrow.trans L.start_row.symm))
  have hs := (mem_generatedFaceBoundary_latticeCycleInterior_iff γ hγ u).mp hB
  change x ∈ (stripBetweenCycle L.walk R.walk h₀ h₁
    (L.start_row.trans R.start_row.symm) (L.finish_row.trans R.finish_row.symm)).support at hs
  simp only [stripBetweenCycle, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hs
  rcases hs with (h | h) | h | h
  · rw [L.bottom x h hrow]
    exact h₀
  · have h' := ((mem_stripRowPath_support h₁ (L.finish_row.trans R.finish_row.symm) x).mp h).2
    have hn' := L.finish_row
    omega
  · rw [R.bottom x h hrow]
  · exact ((mem_stripRowPath_support h₀ (L.start_row.trans R.start_row.symm) x).mp h).1.2

/-- The conditional one-half bound in the right-excursion geometry.
The boundary height has been translated by an even integer so the
two low sides have height at most one. -/
theorem slit_right_excursion_high_probability_le_half {n : ℕ} {L R : ClippedStripCrossing n}
    (hn : 0 < n) (h₀ : L.start.1 < R.start.1) (h₁ : L.finish.1 ≤ R.finish.1)
    (hLR : L.walk.support.Disjoint R.walk.support)
    {m K t : ℤ} (hm : R.start.1 < m) (hHit : ∃ x ∈ L.walk.support, x.1 = m)
    {V : Set Lattice} (hV : V = latticeCycleInterior (L.betweenCycle R h₀.le h₁))
    [Fintype (generatedFaceDomain V)]
    (g : PlanarHeight (generatedFaceDomain V))
    (hlo : ∀ x : generatedFaceDomain V, x.1 ∈ L.walk.support ∨ x.1 ∈ R.walk.support → g.1 x ≤ 1)
    (hKe : Even K) (hK : 1 ≤ K) (hcap : ∀ x ∈ generatedFaceBoundary V, g.1 x ≤ K)
    (ht : 4 ≤ t) (htK : t - 3 < K) (hmargin : K + 1 ≤ 2 * (t - 5))
    [Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) g.1)]
    [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) g.1)]
    (S A B : Set (generatedFaceDomain V))
    (hA : ∀ u ∈ A, u.1.2 = 0 ∧ L.start.1 < u.1.1 ∧ u.1.1 < m)
    (hB : ∀ v ∈ B, v.1.2 = n) :
    finiteUniformMass (fun f : ExactBoundaryHeight (generatedFaceGraph V)
        (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) g.1 =>
      Crossing S A B (planarGraph (generatedFaceDomain V)).Adj (fun u => t ≤ f.1 u)) ≤ 1 / 2 := by
  classical
  subst V
  let γ := L.betweenCycle R h₀.le h₁
  let V := latticeCycleInterior γ
  let D := generatedFaceDomain V
  have hγ : γ.IsCycle := L.betweenCycle_isCycle hn h₀ h₁ hLR
  have hmL := h₀.trans hm
  obtain ⟨z, p, hz, hp, hsub, hleft⟩ := exists_first_vertical_line_prefix L.walk L.isPath hmL hHit
  let δ := reflectedSlitCycle p hmL.le hz
  let U := latticeCycleInterior δ
  let W : Set Lattice := V ∪ U
  let E := generatedFaceDomain W
  have hVU : V ⊆ W := Set.subset_union_left
  have hUW : U ⊆ W := Set.subset_union_right
  let i := Set.inclusion (generatedFaceDomain_mono hVU)
  let j := Set.inclusion (generatedFaceDomain_mono hUW)
  have hbot (x : Lattice) (hx : x ∈ p.support) (he : x.2 = L.start.2) : x = L.start :=
    L.bottom x (hsub.support_subset hx) (he.trans L.start_row)
  have hδ : δ.IsCycle := reflectedSlitCycle_isCycle p hmL hz hp hbot hleft
  let T := {x : Lattice | x ∈ L.walk.support ∨ x ∈ R.walk.support}
  have hT : T.Finite := (L.walk.support.toFinset.finite_toSet.union
    R.walk.support.toFinset.finite_toSet).subset (fun x hx => by simpa only
      [T, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, List.mem_toFinset] using hx)
  obtain ⟨l, hl⟩ := (hT.image (fun x => x.1)).bddBelow
  obtain ⟨r, hr⟩ := (hT.image (fun x => x.1)).bddAbove
  have hcol (x : Lattice) (hx : x ∈ T) : x.1 ∈ Set.Icc l r :=
    ⟨hl ⟨x, hx, rfl⟩, hr ⟨x, hx, rfl⟩⟩
  have hLbox (x : Lattice) (hx : x ∈ L.walk.support) : x ∈ Set.Icc l r ×ˢ Set.Icc (0 : ℤ) n :=
    ⟨hcol x (.inl hx), L.rows x hx⟩
  have hVbox : D ⊆ Set.Icc l r ×ˢ Set.Icc (0 : ℤ) n :=
    generatedFaceDomain_stripBetweenCycle_subset L.walk R.walk h₀.le h₁
      (L.start_row.trans R.start_row.symm) (L.finish_row.trans R.finish_row.symm)
      hLbox (fun x hx => ⟨hcol x (.inr hx), R.rows x hx⟩)
  have hUbox : generatedFaceDomain U ⊆ Set.Icc l (2 * m - l) ×ˢ Set.Icc (0 : ℤ) n :=
    generatedFaceDomain_reflectedSlitCycle_subset_rectangle p hmL.le hz (fun x hx =>
      ⟨⟨(hLbox x (hsub.support_subset hx)).1.1, by
        by_cases he : x = z
        · exact (he.symm ▸ hz).le
        · exact (hleft x hx he).le⟩, L.rows x (hsub.support_subset hx)⟩)
  have hWbox : E ⊆ Set.Icc l (max r (2 * m - l)) ×ˢ Set.Icc (0 : ℤ) n := by
    rintro x ⟨y, hy, hyV | hyU⟩
    · have hb := hVbox ⟨y, hy, hyV⟩
      exact ⟨⟨hb.1.1, hb.1.2.trans (le_max_left _ _)⟩, hb.2⟩
    · have hb := hUbox ⟨y, hy, hyU⟩
      exact ⟨⟨hb.1.1, hb.1.2.trans (le_max_right _ _)⟩, hb.2⟩
  let _ : Fintype (generatedFaceDomain U) :=
    (((Set.finite_Icc l (2 * m - l)).prod (Set.finite_Icc (0 : ℤ) n)).subset hUbox).fintype
  let _ : Fintype E :=
    (((Set.finite_Icc l (max r (2 * m - l))).prod (Set.finite_Icc (0 : ℤ) n)).subset hWbox).fintype
  have hrowsV (x : Lattice) (hx : x ∈ D) : L.start.2 ≤ x.2 ∧ x.2 ≤ L.finish.2 := by
    simpa only [L.start_row, L.finish_row] using Set.mem_Icc.mp (hVbox hx).2
  have hrowsW (x : Lattice) (hx : x ∈ E) : L.start.2 ≤ x.2 ∧ x.2 ≤ L.finish.2 := by
    simpa only [L.start_row, L.finish_row] using Set.mem_Icc.mp (hWbox hx).2
  let _ : Fintype D := inferInstanceAs (Fintype (generatedFaceDomain (latticeCycleInterior (L.betweenCycle R h₀.le h₁))))
  obtain ⟨X, hX, hXB, hXcap, hXout, hXin, hpush⟩ :=
    exists_slit_pushed_high_comparison L.walk R.walk (V := V) (W := W) h₀.le h₁
      (L.start_row.trans R.start_row.symm) (L.finish_row.trans R.finish_row.symm)
      hγ rfl hVU hrowsV hrowsW g hlo hK hcap
  let _ : Admissible X.data := hX
  have hcommon (x : generatedFaceDomain U)
      (hx : x.1 ∈ p.support ∨ x.1.2 = L.start.2 ∧ m ≤ x.1.1 ∧ x.1.1 ≤ 2 * m - L.start.1) :
      j x ∈ X.B ∧ X.ξ (j x) ≤ 1 := by
    have hB' := (reflectedSlit_arcs_on_common_boundary L.walk R.walk p hsub hp hbot
      h₀ h₁ (L.start_row.trans R.start_row.symm) (L.finish_row.trans R.finish_row.symm)
      hmL hz hγ hδ (fun y hy => (hrowsV y hy).1)
      (fun y hy => L.start_row.symm ▸ (hUbox hy).2.1) x.1 hx).2
    have hxB : j x ∈ X.B := hXB.symm ▸ hB'
    refine ⟨hxB, ?_⟩
    rcases hx with hx | hx
    · have hxL := hsub.support_subset hx
      have hxγ : x.1 ∈ γ.support := by
        change x.1 ∈ ((L.walk.append _).append _).support
        exact (Walk.mem_support_append_iff _ _).mpr (.inl ((Walk.mem_support_append_iff _ _).mpr (.inl hxL)))
      let u : D := ⟨x.1, mem_generatedFaceDomain_of_cycle_support γ hγ hxγ⟩
      have he : i u = j x := rfl
      have hu : i u ∈ X.B := he.symm ▸ hxB
      rw [← he, hXin u hu]
      exact max_le (hlo u (.inl hxL)) (by simpa using levelFloorValue_le_add_one 0 u)
    · have hxD : x.1 ∉ D := by
        intro h
        have hle := stripBetween_bottom_le hn h₀.le h₁ hγ h (hx.1.trans L.start_row) hrowsV
        omega
      rw [hXout (j x) hxD]
      simpa using levelFloorValue_le_add_one 0 (j x)
  refine (hpush S A B t (by omega) (fun u hu => (hA u hu).1.trans L.start_row.symm)).trans ?_
  apply reflectedSlit_outer_high_probability_le_half p hmL hz hp hbot hleft rfl hUW X hXB hKe hK
    hXcap htK (by omega : K + 1 ≤ 2 * (t - 3 - 2)) hcommon hrowsW (by
      rw [L.start_row, L.finish_row]
      exact_mod_cast hn) (by omega : 1 ≤ t - 3) (by omega : t - 3 < t - 2)
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hr, hl, hm⟩ := hA u hu
    exact ⟨hr.trans L.start_row.symm, hl, hm⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (hB v hv).trans L.finish_row.symm

private def exactBoundaryHeight_addEvenEquiv {X : Type*} (G : SimpleGraph X)
    (p : X → ℤ) (B : Set X) (ξ : X → ℤ) (d : ℤ) (hd : Even d) :
    ExactBoundaryHeight G p B ξ ≃ ExactBoundaryHeight G p B (fun x => ξ x + d) := by
  let shift {η : X → ℤ} (e : ℤ) (he : Even e) (f : ExactBoundaryHeight G p B η) :
      ExactBoundaryHeight G p B (fun x => η x + e) :=
    ⟨fun x => f.1 x + e, fun x y h => by
      change |(f.1 x + e) - (f.1 y + e)| = 1
      rw [show f.1 x + e - (f.1 y + e) = f.1 x - f.1 y by omega]
      exact f.2.1 x y h, fun x => by
      change (f.1 x + e) % 2 = p x % 2
      rw [Int.add_emod, f.2.2.1 x, Int.even_iff.mp he, add_zero, Int.emod_emod],
      fun x hx => congrArg (· + e) (f.2.2.2 x hx)⟩
  refine ⟨shift d hd, fun g => ⟨(shift (-d) hd.neg g).1, ?_⟩, ?_, ?_⟩
  · simpa only [ExactHeightCondition, add_neg_cancel_right] using (shift (-d) hd.neg g).2
  · intro f
    exact Subtype.ext (funext fun x => add_neg_cancel_right (f.1 x) d)
  · intro g
    exact Subtype.ext (funext fun x => neg_add_cancel_right (g.1 x) d)

/-- Verify a slit comparison at the original thresholds by an even
translation of the exact height law. The normalized bounds give
enough room for the two domain comparisons. -/
theorem slit_high_probability_le_half_of_even_translation {V : Set Lattice}
    (g : PlanarHeight (generatedFaceDomain V)) (lowSides : Set (generatedFaceDomain V))
    {k : ℤ} (hk : 44 ≤ k) (hlo : ∀ x ∈ lowSides, g.1 x ≤ k / 4)
    (hcap : ∀ x ∈ generatedFaceBoundary V, g.1 x ≤ k)
    [Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) g.1)]
    [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) g.1)]
    (S A B : Set (generatedFaceDomain V))
    (hcompare : ∀ (g' : PlanarHeight (generatedFaceDomain V)) (K t : ℤ), Even K →
      1 ≤ K → 4 ≤ t → t - 3 < K → K + 1 ≤ 2 * (t - 5) →
      (∀ x ∈ lowSides, g'.1 x ≤ 1) → (∀ x ∈ generatedFaceBoundary V, g'.1 x ≤ K) →
      ∀ [Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
          (generatedFaceBoundary V) g'.1)]
        [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
          (generatedFaceBoundary V) g'.1)],
        finiteUniformMass (fun f : ExactBoundaryHeight (generatedFaceGraph V)
            (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) g'.1 =>
          Crossing S A B (planarGraph (generatedFaceDomain V)).Adj (fun u => t ≤ f.1 u)) ≤ 1 / 2) :
    finiteUniformMass (fun f : ExactBoundaryHeight (generatedFaceGraph V)
        (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) g.1 =>
      Crossing S A B (planarGraph (generatedFaceDomain V)).Adj
        (fun u => (3 * k + 3) / 4 ≤ f.1 u)) ≤ 1 / 2 := by
  let a := 2 * (k / 8)
  let K := 2 * ((k + 1) / 2) - a
  let t := (3 * k + 3) / 4 - a
  have hlevels : Even a ∧ Even K ∧ k / 4 - a ≤ 1 ∧ k - a ≤ K ∧
      1 ≤ K ∧ 1 < t - 2 ∧ t - 3 < K ∧ K + 1 ≤ 2 * (t - 5) := slit_even_levels hk
  obtain ⟨ha, hKe, hl, hKcap, hK, ht, htK, hmargin⟩ := hlevels
  let D := generatedFaceDomain V
  let g' := heightTranslate (-a) ha.neg g
  let F := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
    (generatedFaceBoundary V) g.1
  let F' := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
    (generatedFaceBoundary V) g'.1
  let e : F ≃ F' := exactBoundaryHeight_addEvenEquiv (generatedFaceGraph V) _
    (generatedFaceBoundary V) g.1 (-a) ha.neg
  let _ : Finite F' := Finite.of_equiv F e
  let _ : Nonempty F' := Nonempty.map e inferInstance
  have hlo' (x : D) (hx : x ∈ lowSides) : g'.1 x ≤ 1 := by
    change g.1 x + -a ≤ 1
    have := hlo x hx
    omega
  have hcap' (x : D) (hx : x ∈ generatedFaceBoundary V) : g'.1 x ≤ K := by
    change g.1 x + -a ≤ K
    have := hcap x hx
    omega
  have hb := hcompare g' K t hKe hK (by omega : 4 ≤ t) htK hmargin hlo' hcap'
  let P (f : F) := Crossing S A B (planarGraph D).Adj (fun x => (3 * k + 3) / 4 ≤ f.1 x)
  let P' (f : F') := Crossing S A B (planarGraph D).Adj (fun x => t ≤ f.1 x)
  have eP : {f : F // P f} ≃ {f : F' // P' f} := e.subtypeEquiv (fun f => by
    have he : (fun x : D => (3 * k + 3) / 4 ≤ f.1 x) = fun x => t ≤ (e f).1 x := by
      funext x
      change ((3 * k + 3) / 4 ≤ f.1 x) = ((3 * k + 3) / 4 - a ≤ f.1 x + -a)
      exact propext (by omega)
    change (Crossing S A B (planarGraph D).Adj _) ↔ Crossing S A B (planarGraph D).Adj _
    rw [he])
  change finiteUniformMass P ≤ 1 / 2
  unfold finiteUniformMass
  rw [Nat.card_congr eP, Nat.card_congr e]
  exact hb

/-- The right-excursion comparison at the original integer levels of
DCKMO (3.8). A low side has height at most `⌊k/4⌋`; the high
crossing is at level `⌈3k/4⌉`. -/
theorem slit_right_excursion_probability_le_half {n : ℕ} {L R : ClippedStripCrossing n}
    (hn : 0 < n) (h₀ : L.start.1 < R.start.1) (h₁ : L.finish.1 ≤ R.finish.1)
    (hLR : L.walk.support.Disjoint R.walk.support)
    {m k : ℤ} (hm : R.start.1 < m) (hHit : ∃ x ∈ L.walk.support, x.1 = m)
    {V : Set Lattice} (hV : V = latticeCycleInterior (L.betweenCycle R h₀.le h₁))
    [Fintype (generatedFaceDomain V)] (g : PlanarHeight (generatedFaceDomain V))
    (hk : 44 ≤ k)
    (hlo : ∀ x : generatedFaceDomain V, x.1 ∈ L.walk.support ∨ x.1 ∈ R.walk.support → g.1 x ≤ k / 4)
    (hcap : ∀ x ∈ generatedFaceBoundary V, g.1 x ≤ k)
    [Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) g.1)]
    [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) g.1)]
    (S A B : Set (generatedFaceDomain V))
    (hA : ∀ u ∈ A, u.1.2 = 0 ∧ L.start.1 < u.1.1 ∧ u.1.1 < m)
    (hB : ∀ v ∈ B, v.1.2 = n) :
    finiteUniformMass (fun f : ExactBoundaryHeight (generatedFaceGraph V)
        (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) g.1 =>
      Crossing S A B (planarGraph (generatedFaceDomain V)).Adj
        (fun u => (3 * k + 3) / 4 ≤ f.1 u)) ≤ 1 / 2 := by
  apply slit_high_probability_le_half_of_even_translation g
    {x | x.1 ∈ L.walk.support ∨ x.1 ∈ R.walk.support} hk hlo hcap S A B
  intro g' K t hKe hK ht htK hmargin hlo' hcap' _ _
  exact slit_right_excursion_high_probability_le_half hn h₀ h₁ hLR hm hHit hV
    g' hlo' hKe hK hcap' ht htK hmargin S A B hA hB

end SquareIce.RaySpinka.DCKMOBoundaryPushing
