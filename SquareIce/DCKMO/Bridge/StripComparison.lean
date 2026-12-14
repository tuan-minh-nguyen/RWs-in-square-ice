import SquareIce.DCKMO.Comparison.AbsoluteStripFKG
import SquareIce.DCKMO.Bridge.Slit
import SquareIce.DCKMO.Slit.Bound

/-!
# Boundary pushing from a quad to the raised strip law

A crossing that starts on the fixed lower row uses the boundary
comparison with factor one. We apply it in exhausting rectangles
and then take the strip limit.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology SimpleGraph
open SquareIce Environment InfiniteVolume SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaPlanarFKG SquareIce.RaySpinka.HeightRSW SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private theorem stripRectangle_signed_crossing_eq_count {n : ℕ} (hn : 0 < n)
    {l r u v : ℤ} (hlu : l ≤ u) (hvr : v ≤ r)
    (X : NonnegativeExactBoundary (stripRectangle l r n)) [Admissible X.data]
    (P : (stripRectangle u v n → ℤ) → Prop) :
    let i := Set.inclusion (stripRectangle_subset n hlu hvr)
    let H := heightsWithTrace X.B X.ξ
    (planarSignedUniformMeasure X.data).real {h | P (h.1.1 ∘ i)} =
      (Nat.card {h : H // P (h.1 ∘ i)} : ℝ) / (Nat.card H : ℝ) := by
  intro i H
  rw [planarSignedUniformMeasure_real_eq_natCard_div]
  let e := stripExactBoundaryEquivSigned hn X
  have eP : {h : H // P (h.1 ∘ i)} ≃ {h : SignedHom X.data // P (h.1.1 ∘ i)} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  rw [Nat.card_congr eP, Nat.card_congr e]
  rfl

private theorem generatedDomain_crossing_le_refRectangle {V : Set Lattice}
    [Fintype (generatedFaceDomain V)] {n M : ℕ} (hn : 0 < n)
    {u v : ℤ} (hD : generatedFaceDomain V ⊆ stripRectangle u v n)
    (Y : NonnegativeExactBoundary (generatedFaceDomain V)) [Admissible Y.data]
    (hYB : Y.B = generatedFaceBoundary V)
    {f : stripFaces n → ℤ} (hf : IsHeightOn (stripFaces n) f)
    (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hfbound : ∀ x, x.1.2 = 0 → |f x| ≤ (M : ℤ)) (hf0 : ∀ x, 0 ≤ f x)
    (hrow : ∀ x ∈ Y.B, x.1 ∈ stripBoundary n →
      Y.ξ x ≤ f (Set.inclusion (hD.trans (stripRectangle_subset_stripFaces u v n)) x))
    (hside : ∀ x ∈ Y.B, x.1 ∉ stripBoundary n → Y.ξ x ≤ 1)
    (A T : Set (generatedFaceDomain V)) (hA : ∀ x ∈ A, x.1.2 = 0)
    {t l r : ℤ} (ht : 0 < t) (hlu : l < u) (hvr : v < r) :
    let D := generatedFaceDomain V
    let i := Set.inclusion hD
    let P (h : stripRectangle u v n → ℤ) := Crossing Set.univ A T (planarGraph D).Adj (fun x => t ≤ h (i x))
    (planarSignedUniformMeasure Y.data).real
      (posCrossingEvent Set.univ A T (planarGraph D).Adj (fun (g : SignedHom Y.data) x => g.1.1 x)
        (t + 2)) ≤
      (referenceStripProbability hf hfpar hfbound l r : Measure (StripHeights f)).real
        {g | P (restrictToStripRectangle g.1)} := by
  classical
  intro D i P
  let E := stripRectangle l r n
  let B := stripRectangleBoundary l r n
  let ξ := restrictToStripRectangle (l := l) (r := r) f
  let X : NonnegativeExactBoundary E := ⟨B, ξ, fun x _ => hf0 _⟩
  let hDE := hD.trans (stripRectangle_subset n hlu.le hvr.le)
  let _ : Fintype E := Fintype.ofFinite E
  have hξ : ξ ∈ heightsWithTrace B ξ :=
    ⟨fun {_ _} h => hf h, fun x => hfpar (Set.inclusion (stripRectangle_subset_stripFaces l r n) x),
      fun _ _ => rfl⟩
  let _ : Finite (heightsWithTrace B ξ) :=
    finite_heightsWithTrace_strip (fun _ hx => Or.inl (Or.inl hx)) (fun x hx => hfbound _ hx)
  let _ : Admissible X.data :=
    ⟨Finite.of_equiv _ (stripExactBoundaryEquivSigned hn X), ⟨stripExactBoundaryEquivSigned hn X ⟨ξ, hξ⟩⟩⟩
  have hDrows (x : Lattice) (hx : x ∈ D) : 0 ≤ x.2 ∧ x.2 ≤ (n : ℤ) := (hD hx).2
  have hsep (x : D) (y : E) (hy : y.1 ∉ D) (hxy : ColoringAdjacent x.1 y.1) : x ∈ Y.B :=
    hYB.symm ▸ mem_generatedFaceBoundary_of_adjacent_outside x hy hxy
  have hshared (x : D) (hx : Set.inclusion hDE x ∈ X.B) : x ∈ Y.B := by
    have hx' : x.1 ∈ stripBoundary n ∨ x.1.1 = l ∨ x.1.1 = r := hx
    have hbox : u ≤ x.1.1 ∧ x.1.1 ≤ v := (hD x.2).1
    refine hYB.symm ▸ mem_generatedFaceBoundary_of_extremal_row hDrows x
      (hx'.resolve_right ?_)
    omega
  have horder (x : D) (hx : x ∈ Y.B) :
      Y.ξ x ≤ (X.shiftedRaisedRestrictedBoundary hDE Y.B).ξ x := by
    change Y.ξ x ≤ X.raisedValue (Set.inclusion hDE x) + 2
    by_cases hr : x.1 ∈ stripBoundary n
    · have hb : Set.inclusion hDE x ∈ X.B := Or.inl hr
      have hz := hrow x hx hr
      rw [X.raisedValue_eq_on_boundary _ hb]
      have he : X.ξ (Set.inclusion hDE x) = f (Set.inclusion (hD.trans
          (stripRectangle_subset_stripFaces u v n)) x) := rfl
      rw [he]
      exact hz.trans (le_add_of_nonneg_right (by norm_num))
    · exact (hside x hx hr).trans (by have := X.raisedValue_lower (Set.inclusion hDE x); omega)
  have hcontact (γ : List D) (hγ : IsCrossingPath Set.univ A T (planarGraph D).Adj (fun _ => True) γ) :
      ∃ x ∈ γ, Set.inclusion hDE x ∈ X.B := by
    obtain ⟨hne, hhead, _, _, _⟩ := hγ
    exact ⟨γ.head hne, List.head_mem hne, Or.inl (Or.inl (hA _ hhead))⟩
  have hcompare := X.boundaryCrossingProbability_le_outer_of_contact_of_le
    (oddParityPropagating_stripRectangle hn) hDE Y horder hsep hshared Set.univ A T t ht hcontact
  apply hcompare.trans
  rw [referenceStripProbability_window hf hfpar hfbound hlu.le hvr.le P,
    ← stripRectangle_signed_crossing_eq_count hn hlu.le hvr.le X P]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro g hg
  exact (crossing_image_inclusion_iff hDE Set.univ A T (fun x => t ≤ g.1.1 x)).mp hg

private theorem inner_crossing_subset_highSlit {V : Set Lattice} {n : ℕ} {u v w i t : ℤ}
    (hD : generatedFaceDomain V ⊆ stripRectangle u v n) {f : stripFaces n → ℤ}
    (A T : Set (generatedFaceDomain V))
    (hA : ∀ x ∈ A, x.1.2 = 0 ∧ x.1.1 ∈ Set.Icc 0 w)
    (hT : ∀ x ∈ T, x.1.2 = (n : ℤ) ∧ x.1.1 ∈ Set.Icc i (i + w)) :
    {g : StripHeights f | Crossing Set.univ A T (planarGraph (generatedFaceDomain V)).Adj
      (fun x => t ≤ restrictToStripRectangle g.1 (Set.inclusion hD x))} ⊆
      highSlitCrossingEvent w i t := by
  intro g hg
  obtain ⟨γ, hne, hhead, hlast, hmem, hchain⟩ := hg
  let p := Walk.ofSupport γ hne hchain
  let incl : planarGraph (generatedFaceDomain V) →g latticeGraph := ⟨Subtype.val, fun h => h⟩
  refine ⟨_, _, p.map incl, (hA _ hhead).1, (hT _ hlast).1, (hA _ hhead).2, (hT _ hlast).2, ?_⟩
  intro z hz
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  have hx' : x ∈ γ := by simpa only [p, Walk.support_ofSupport] using hx
  let U := Set.inclusion hD x
  exact ⟨stripRectangle_subset_stripFaces u v n U.2,
    (stripHeightExtension_eq_rectangle g.1 U).symm ▸ (hmem x hx').2⟩

/-- Passing the boundary comparison to the displaced slit law bounds the
high crossing probability in one of the slices used in DCKMO Lemma 4.4. -/
theorem generatedDomain_high_probability_le_slits {V : Set Lattice}
    [Fintype (generatedFaceDomain V)] {n : ℕ} (hn : 0 < n)
    {u v w i K t : ℤ} (huv : u ≤ v) (hD : generatedFaceDomain V ⊆ stripRectangle u v n)
    (hw : 0 ≤ w) (hwidth : 68 * w ≤ (n : ℤ)) (hK : 7776 ≤ K) (ht : (7775 * K + 7775) / 7776 ≤ t)
    (Y : NonnegativeExactBoundary (generatedFaceDomain V)) [Admissible Y.data]
    (hYB : Y.B = generatedFaceBoundary V) (hside : ∀ x ∈ Y.B, x.1 ∉ stripBoundary n → Y.ξ x ≤ 1)
    (hcap : ∀ x ∈ Y.B, Y.ξ x ≤ K)
    (hcones : ∀ x ∈ Y.B, x.1 ∈ stripBoundary n → ∀ y ∈ flatOffSlits n w i,
      Y.ξ x ≤ flatFaceHeight y + (|x.1.1 - y.1| + |x.1.2 - y.2|))
    (A T : Set (generatedFaceDomain V))
    (hA : ∀ x ∈ A, x.1.2 = 0 ∧ x.1.1 ∈ Set.Icc 0 w)
    (hT : ∀ x ∈ T, x.1.2 = (n : ℤ) ∧ x.1.1 ∈ Set.Icc i (i + w)) :
    (planarSignedUniformMeasure Y.data).real
      (posCrossingEvent Set.univ A T (planarGraph (generatedFaceDomain V)).Adj
        (fun (g : SignedHom Y.data) x => g.1.1 x) (t + 2)) ≤ 1 - 1 / 7776 := by
  classical
  obtain ⟨f, hf, hfpar, hfcap, hfslit, hconesF⟩ := exists_capped_slit_height n w i K (by omega)
  have hfbound (x : stripFaces n) (_ : x.1.2 = 0) : |f x| ≤ (K.toNat : ℤ) := by
    rw [abs_of_nonneg (hfcap x).1, Int.toNat_of_nonneg (by omega)]
    exact (hfcap x).2
  obtain ⟨ν, φ, hφ, hν⟩ := exists_referenceStripProbability_subseq hf hfpar hfbound
  let g : SignedHom Y.data := Classical.choice inferInstance
  have hpar (x : generatedFaceDomain V) (hx : x ∈ Y.B) : Y.ξ x ≡ x.1.1 + x.1.2 [ZMOD 2] := by
    rw [← (Y.signedCondition_data_iff g.1).mp g.2 x hx]
    by_cases h : EvenVertex x.1
    · exact (Int.even_iff.mp (g.1.2.2 x h)).trans (Int.even_iff.mp h).symm
    · have ho := odd_height_value_of_oddParityPropagating (oddParityPropagating_generatedFaceDomain V) g.1 x h
      exact (Int.odd_iff.mp ho).trans (Int.odd_iff.mp (Int.not_even_iff_odd.mp h)).symm
  have hrow (x : generatedFaceDomain V) (hx : x ∈ Y.B) (hr : x.1 ∈ stripBoundary n) :
      Y.ξ x ≤ f (Set.inclusion (hD.trans (stripRectangle_subset_stripFaces u v n)) x) :=
    hconesF _ _ (hcap x hx) (hpar x hx) (hcones x hx hr)
  let P (h : stripRectangle u v n → ℤ) := Crossing Set.univ A T (planarGraph (generatedFaceDomain V)).Adj
    (fun x => t ≤ h (Set.inclusion hD x))
  have h₁ : (planarSignedUniformMeasure Y.data).real
      (posCrossingEvent Set.univ A T (planarGraph (generatedFaceDomain V)).Adj
        (fun (g : SignedHom Y.data) x => g.1.1 x) (t + 2)) ≤
      (ν : Measure (StripHeights f)).real {g | P (restrictToStripRectangle g.1)} := by
    have hL : Tendsto (fun j : ℕ => (-(j : ℤ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    have hR : Tendsto (fun j : ℕ => (j : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (referenceStripProbability_tendsto_window_of_rows hf hfpar hfbound hφ hν
        hf hfpar (fun _ _ => rfl) _ _ hL hR huv P)
    filter_upwards [eventually_gt_atTop (u.natAbs + v.natAbs)] with j hj
    exact generatedDomain_crossing_le_refRectangle hn hD Y hYB hf hfpar hfbound
      (fun x => (hfcap x).1) hrow hside A T (fun x hx => (hA x hx).1) (by omega) (by omega) (by omega)
  refine h₁.trans ((measureReal_mono (inner_crossing_subset_highSlit hD A T hA hT)).trans ?_)
  refine (measureReal_mono (show highSlitCrossingEvent (f := f) w i t ⊆
      highSlitCrossingEvent w i ((7775 * K + 7775) / 7776) from ?_)).trans ?_
  · rintro g ⟨a, b, p, ha, hb, hu, hv, hp⟩
    exact ⟨a, b, p, ha, hb, hu, hv, fun x hx => ⟨(hp x hx).1, ht.trans (hp x hx).2⟩⟩
  · exact highSlitCrossing_probability_le hw hwidth hK hf hfpar hfslit hfbound hφ hν

/-- The aligned case for the two paths in the bridge estimate. -/
theorem generatedDomain_high_probability_le_alignedSlit {V : Set Lattice}
    [Fintype (generatedFaceDomain V)] {n : ℕ} (hn : 0 < n)
    {u v w K t : ℤ} (huv : u ≤ v) (hD : generatedFaceDomain V ⊆ stripRectangle u v n)
    (hw : 0 ≤ w) (hwidth : 68 * w ≤ (n : ℤ)) (hK : 7776 ≤ K) (ht : (7775 * K + 7775) / 7776 ≤ t)
    (Y : NonnegativeExactBoundary (generatedFaceDomain V)) [Admissible Y.data]
    (hYB : Y.B = generatedFaceBoundary V) (hside : ∀ x ∈ Y.B, x.1 ∉ stripBoundary n → Y.ξ x ≤ 1)
    (hcap : ∀ x ∈ Y.B, Y.ξ x ≤ K)
    (hcones : ∀ x ∈ Y.B, x.1 ∈ stripBoundary n → ∀ y ∈ flatOffAlignedSlit n w,
      Y.ξ x ≤ flatFaceHeight y + (|x.1.1 - y.1| + |x.1.2 - y.2|))
    (A T : Set (generatedFaceDomain V))
    (hA : ∀ x ∈ A, x.1.2 = 0 ∧ x.1.1 ∈ Set.Icc 0 w)
    (hT : ∀ x ∈ T, x.1.2 = (n : ℤ) ∧ x.1.1 ∈ Set.Icc 0 w) :
    (planarSignedUniformMeasure Y.data).real
      (posCrossingEvent Set.univ A T (planarGraph (generatedFaceDomain V)).Adj
        (fun (g : SignedHom Y.data) x => g.1.1 x) (t + 2)) ≤ 1 - 1 / 7776 := by
  refine generatedDomain_high_probability_le_slits (i := 0) hn huv hD hw hwidth hK ht Y hYB hside
    hcap (fun x hx hr y hy => hcones x hx hr y ?_) A T hA (by simpa only [zero_add] using hT)
  rcases hy with ⟨hy, hyw⟩ | ⟨hy, hyw⟩
  · exact ⟨Or.inl hy, hyw⟩
  · exact ⟨Or.inr hy, by simpa only [zero_add] using hyw⟩

/-- A tight quad with the specified side and row heights has a low
crossing between its side arcs with probability at least `1 / 7776`.
The two short row arcs may be horizontally displaced. -/
theorem generatedFaceQuad_low_probability_ge_of_slits {V : Set Lattice}
    [Fintype V] [Fintype (generatedFaceDomain V)] {n : ℕ} (hn : 0 < n)
    {u v w i K t : ℤ} (huv : u ≤ v) (hD : generatedFaceDomain V ⊆ stripRectangle u v n)
    (hw : 0 ≤ w) (hwidth : 68 * w ≤ (n : ℤ)) (hK : 7776 ≤ K) (ht : (7775 * K + 7775) / 7776 ≤ t)
    (Y : NonnegativeExactBoundary (generatedFaceDomain V)) [Admissible Y.data]
    (hYB : Y.B = generatedFaceBoundary V) (hside : ∀ x ∈ Y.B, x.1 ∉ stripBoundary n → Y.ξ x ≤ 1)
    (hcap : ∀ x ∈ Y.B, Y.ξ x ≤ K)
    (hcones : ∀ x ∈ Y.B, x.1 ∈ stripBoundary n → ∀ y ∈ flatOffSlits n w i,
      Y.ξ x ≤ flatFaceHeight y + (|x.1.1 - y.1| + |x.1.2 - y.2|))
    {a b c d : Lattice} (ab : latticeGraph.Walk a b) (bc : latticeGraph.Walk b c)
    (cd : latticeGraph.Walk c d) (da : latticeGraph.Walk d a)
    (had : a ≠ d) (hcb : c ≠ b) (hcycle : (ab.append (bc.append (cd.append da))).IsCycle)
    (hboundary : (ab.append (bc.append (cd.append da))).edges.toFinset = ambientGeneratedFaceBoundaryEdges V)
    (hbot : ∀ x ∈ ab.support, x.2 = 0 ∧ x.1 ∈ Set.Icc 0 w)
    (htop : ∀ x ∈ cd.support, x.2 = (n : ℤ) ∧ x.1 ∈ Set.Icc i (i + w)) :
    (1 / 7776 : ℝ) ≤ (planarSignedUniformMeasure Y.data).real
      {g | Crossing Set.univ {x | x.1 ∈ bc.support} {x | x.1 ∈ da.support}
        (planarGraph (generatedFaceDomain V)).Adj (fun x => g.1.1 x ≤ t + 2)} := by
  let D := generatedFaceDomain V
  let A : Set D := {x | x.1 ∈ ab.support}
  let T : Set D := {x | x.1 ∈ cd.support}
  let H := posCrossingEvent Set.univ A T (planarGraph D).Adj
    (fun (g : SignedHom Y.data) x => g.1.1 x) (t + 2)
  let μ := planarSignedUniformMeasure Y.data
  have hH : μ.real H ≤ 1 - 1 / 7776 :=
    generatedDomain_high_probability_le_slits hn huv hD hw hwidth hK ht Y hYB hside hcap hcones
      A T (fun x hx => hbot x.1 hx) (fun x hx => htop x.1 hx)
  have hcompl : (1 / 7776 : ℝ) ≤ μ.real Hᶜ := by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    linarith
  refine hcompl.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro g hg
  have hhigh : ¬ Crossing Set.univ A T (generatedFaceGraph V).Adj (fun x => t + 2 ≤ g.1.1 x) := by
    rintro ⟨γ, hne, ha, hb, hm, hc⟩
    exact hg ⟨γ, hne, ha, hb, hm, hc.imp fun _ _ h => h.1⟩
  obtain ⟨γ, hne, ha, hb, hm, hc⟩ := generatedFaceQuad_low_ordinary_crossing_of_ambient
    ab bc cd da had hcb hcycle hboundary g.1.1 (t + 2) (fun _ _ h => g.1.2.1 h.1) hhigh
  exact ⟨γ, hne, ha, hb, hm, hc.imp fun _ _ h => h.1⟩

end SquareIce.RaySpinka.DCKMOBoundaryPushing
