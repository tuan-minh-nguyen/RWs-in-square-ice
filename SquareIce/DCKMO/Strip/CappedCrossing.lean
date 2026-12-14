import SquareIce.DCKMO.Comparison.CappedTraceComparison
import SquareIce.DCKMO.Strip.SideComparison
import SquareIce.RaySpinka.Limit.LimitCoupling

/-!
# Crossings between capped boundary heights

We pass the finite-domain comparison in DCKMO, Lemma 4.5, to the
flat strip law. The path starts in the specified interval on the
bottom row of the middle strip, and may return to that row.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology SimpleGraph SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW SquareIce.RaySpinka.AbsoluteCrossingSelection
open SquareIce.RaySpinka.SignedCrossingSign SquareIce.DCKMOStripBoundary SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

private def middleRows (n : ℕ) (D : Set Lattice) : Set D :=
  {x | (n : ℤ) ≤ x.1.2 ∧ x.1.2 ≤ 2 * (n : ℤ)}

private def middleBottom (n : ℕ) (I : Set ℤ) (D : Set Lattice) : Set D :=
  {x | x.1.2 = (n : ℤ) ∧ x.1.1 ∈ I}

private def middleTop (n : ℕ) (D : Set Lattice) : Set D :=
  {x | x.1.2 = 2 * (n : ℤ)}

private theorem middleWindowCrossing_subset_verticalEvent {n : ℕ} {u v k : ℤ} {I : Set ℤ}
    {g : StripHeights (flatStripReference (3 * n))}
    (h : Crossing (middleRows n (stripRectangle u v (3 * n)))
      (middleBottom n I _) (middleTop n _) (planarGraph _).Adj
      (fun x => k ≤ restrictToStripRectangle g.1 x)) :
    g ∈ middleStripVerticalEvent I k := by
  obtain ⟨γ, hne, hbot, htop, hpts, hchain⟩ := h
  let down (x : stripRectangle u v (3 * n)) : Lattice := (x.1.1, x.1.2 - n)
  let e : planarGraph (stripRectangle u v (3 * n)) →g latticeGraph := ⟨down, by
    intro a b hab
    change ColoringAdjacent a.1 b.1 at hab
    change ColoringAdjacent (down a) (down b)
    simp only [ColoringAdjacent, down, east, north, Prod.ext_iff] at hab ⊢
    omega⟩
  let p := (Walk.ofSupport γ hne hchain).map e
  refine ⟨_, _, p, ?_, ?_, hbot.2, ?_⟩
  · change (γ.head hne).1.2 - (n : ℤ) = 0
    exact sub_eq_zero.mpr hbot.1
  · change (γ.getLast hne).1.2 - (n : ℤ) = (n : ℤ)
    have hz := htop
    change (γ.getLast hne).1.2 = 2 * (n : ℤ) at hz
    omega
  · intro x hx
    change x ∈ ((Walk.ofSupport γ hne hchain).map e).support at hx
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Walk.support_ofSupport] at hy
    have hr := (hpts y hy).1
    change (n : ℤ) ≤ y.1.2 ∧ y.1.2 ≤ 2 * (n : ℤ) at hr
    refine ⟨⟨mem_univ _, by change 0 ≤ y.1.2 - (n : ℤ) ∧ y.1.2 - (n : ℤ) ≤ n; omega⟩, ?_⟩
    have hxy : ((down y).1, (down y).2 + n) = y.1 := Prod.ext rfl (sub_add_cancel _ _)
    change k ≤ stripHeightExtension g.1 ((down y).1, (down y).2 + n)
    rw [hxy, stripHeightExtension_eq_rectangle g.1 y]
    exact (hpts y hy).2

/-- In a domain between low boundary paths, the probability of a high
crossing of its middle strip is bounded by twice the flat strip crossing
probability. The boundary cap costs two additional height units. -/
theorem cappedExactBoundary_middleStrip_crossing_le {n : ℕ} (hn : 0 < n)
    {u v : ℤ} (huv : u < v) {V : Set Lattice}
    (hV : V ⊆ rectangularPrimalCells u v 0 (3 * n)) [Fintype (generatedFaceDomain V)]
    (ξ : generatedFaceDomain V → ℤ)
    [Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ)]
    [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ)]
    {c k : ℤ} (hc : Even c) (hk : 0 < k) (hcap : ∀ x ∈ generatedFaceBoundary V, ξ x ≤ c)
    (I : Set ℤ) {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    let D := generatedFaceDomain V
    let C := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ
    finiteUniformMass (fun g : C => Crossing {x : D | (n : ℤ) ≤ x.1.2 ∧ x.1.2 ≤ 2 * (n : ℤ)}
      {x | x.1.2 = (n : ℤ) ∧ x.1.1 ∈ I} {x | x.1.2 = 2 * (n : ℤ)} (planarGraph D).Adj
      (fun x => k + 2 + c ≤ g.1 x)) ≤
      2 * (ν : Measure (StripHeights (flatStripReference (3 * n)))).real (middleStripVerticalEvent I k) := by
  classical
  intro D C
  let M := 3 * n
  have hM : 0 < M := by dsimp [M]; omega
  let U := stripRectangle u v M
  let S := middleRows n D
  let A := middleBottom n I D
  let B := middleTop n D
  let p (g : U → ℤ) := Crossing (middleRows n U) (middleBottom n I U) (middleTop n U)
    (planarGraph U).Adj (fun x => k ≤ g x)
  let q := finiteUniformMass (fun g : C => Crossing S A B (planarGraph D).Adj (fun x => k + 2 + c ≤ g.1 x))
  have hD : D ⊆ U := (generatedFaceDomain_mono hV).trans
    (le_of_eq (generatedFaceDomain_rectangle_eq huv hM))
  let μ := (ν : Measure (StripHeights (flatStripReference M)))
  have hs : IsClopen {g : StripHeights (flatStripReference M) | p (restrictToStripRectangle g.1)} :=
    isClopen_strip_window p
  have hreal := SquareIce.RaySpinka.LimitCoupling.tendsto_measureReal_of_isClopen hν hs
  have hle : q ≤ 2 * μ.real {g | p (restrictToStripRectangle g.1)} := by
    apply ge_of_tendsto (tendsto_const_nhds.mul hreal)
    filter_upwards [eventually_ge_atTop (u.natAbs + v.natAbs + 1)] with j hj
    have hj' : j ≤ φ j := hφ.id_le j
    let L : ℤ := -(φ j : ℤ)
    let R : ℤ := φ j
    have hL : L ≤ u := by dsimp [L]; omega
    have hR : v ≤ R := by dsimp [R]; omega
    have hLR : L < R := hL.trans_lt (huv.trans_le hR)
    let W := rectangularPrimalCells L R 0 M
    let E := generatedFaceDomain W
    have hE : E = stripRectangle L R M := generatedFaceDomain_rectangle_eq hLR hM
    have hVW : V ⊆ W := hV.trans (fun x hx => ⟨⟨hL.trans_lt hx.1.1, hx.1.2.trans hR⟩, hx.2⟩)
    let i := Set.inclusion (generatedFaceDomain_mono hVW)
    let a := Set.inclusion (stripRectangle_subset M hL hR)
    let _ : Finite E := hE.symm ▸ (inferInstance : Finite (stripRectangle L R M))
    let _ : Fintype E := Fintype.ofFinite _
    let _ : Fintype (stripRectangle L R M) := Fintype.ofFinite _
    let X := flatGeneratedBoundary W
    let Y := flatExactStripBoundary L R M
    let _ : Admissible X.data := flatGeneratedBoundary_admissible (le_of_eq hE)
    let _ : Admissible Y.data := flatExactStripBoundary_admissible hM
    let e : E ≃ stripRectangle L R M := Equiv.setCongr hE
    have hb (x : E) : x ∈ X.B ↔ e x ∈ Y.B := by
      change x ∈ generatedFaceBoundary W ↔ e x ∈ stripRectangleBoundary L R M
      rw [generatedFaceBoundary_rectangle_iff hLR hM x]
      change _ ↔ (x.1.2 = 0 ∨ x.1.2 = (M : ℤ)) ∨ x.1.1 = L ∨ x.1.1 = R
      tauto
    let F := GeneratedApplication.signedHomTransport e X Y (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) hb
      (fun _ => rfl)
    change q ≤ 2 * ((referenceStripProbability (flatStripReference_isHeight M)
      (flatStripReference_parity M) (flatStripReference_bound M) L R :
        Measure (StripHeights (flatStripReference M))).real
        {g | p (restrictToStripRectangle g.1)})
    rw [referenceFlatStripProbability_window_signed hM hL hR p]
    refine (cappedExactBoundary_crossing_le_two_mul_outer hVW (le_of_eq hE) ξ hc hk hcap S A B).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← planarSignedUniformMeasure_real_preimage_equiv F]
    apply measureReal_mono _ (measure_ne_top _ _)
    intro g hg
    obtain ⟨γ, hne, hhead, hlast, hγ, hchain⟩ := (crossing_image_inclusion_iff
      (generatedFaceDomain_mono hVW) S A B (fun x => k ≤ g.1.1 x)).mp hg
    let d := Set.inclusion hD
    have hgval (x : D) : (F g).1.1 (a (d x)) = g.1.1 (i x) :=
      GeneratedApplication.signedHomTransport_apply e X Y _ _ hb _ g (i x)
    refine ⟨γ.map d, fun h => hne (List.map_eq_nil_iff.mp h), ?_, ?_, ?_,
      (List.isChain_map _).mpr (hchain.imp fun _ _ hh => hh)⟩
    · rwa [List.head_map]
    · rwa [List.getLast_map]
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      refine ⟨(hγ y hy).1, ?_⟩
      change k ≤ (F g).1.1 (a (d y))
      rw [hgval y]
      exact (hγ y hy).2
  exact hle.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (fun _ hg => middleWindowCrossing_subset_verticalEvent hg) (measure_ne_top _ _))
    (by norm_num))

/-- The middle-strip comparison with the exact heights on an induced
domain. The observed boundary contains every face with a neighbour
outside the domain. -/
theorem cappedInducedBoundary_middleStrip_crossing_le {n : ℕ} (hn : 0 < n)
    {u v : ℤ} (huv : u ≤ v) {D : Set Lattice}
    (hD : D ⊆ stripRectangle u v (3 * n)) [Fintype D] (hodd : OddParityPropagating D)
    (B : Set D) (ξ : D → ℤ)
    [Finite (ExactBoundaryHeight (planarGraph D) (fun x => x.1.1 + x.1.2) B ξ)]
    [Nonempty (ExactBoundaryHeight (planarGraph D) (fun x => x.1.1 + x.1.2) B ξ)]
    (hsep : ∀ x : D, x ∉ B → ∀ y : Lattice, ColoringAdjacent x.1 y → y ∈ D)
    {c k : ℤ} (hc : Even c) (hk : 0 < k) (hcap : ∀ x ∈ B, ξ x ≤ c)
    (I : Set ℤ) {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    let C := ExactBoundaryHeight (planarGraph D) (fun x => x.1.1 + x.1.2) B ξ
    finiteUniformMass (fun g : C => Crossing {x : D | (n : ℤ) ≤ x.1.2 ∧ x.1.2 ≤ 2 * (n : ℤ)}
      {x | x.1.2 = (n : ℤ) ∧ x.1.1 ∈ I} {x | x.1.2 = 2 * (n : ℤ)} (planarGraph D).Adj
      (fun x => k + 2 + c ≤ g.1 x)) ≤
      2 * (ν : Measure (StripHeights (flatStripReference (3 * n)))).real (middleStripVerticalEvent I k) := by
  classical
  intro C
  let M := 3 * n
  have hM : 0 < M := by dsimp [M]; omega
  let U := stripRectangle u v M
  let S := middleRows n D
  let A := middleBottom n I D
  let T := middleTop n D
  let p (g : U → ℤ) := Crossing (middleRows n U) (middleBottom n I U) (middleTop n U)
    (planarGraph U).Adj (fun x => k ≤ g x)
  let q := finiteUniformMass (fun g : C => Crossing S A T (planarGraph D).Adj (fun x => k + 2 + c ≤ g.1 x))
  let μ := (ν : Measure (StripHeights (flatStripReference M)))
  have hs : IsClopen {g : StripHeights (flatStripReference M) | p (restrictToStripRectangle g.1)} :=
    isClopen_strip_window p
  have hreal := SquareIce.RaySpinka.LimitCoupling.tendsto_measureReal_of_isClopen hν hs
  have hle : q ≤ 2 * μ.real {g | p (restrictToStripRectangle g.1)} := by
    apply ge_of_tendsto (tendsto_const_nhds.mul hreal)
    filter_upwards [eventually_ge_atTop (u.natAbs + v.natAbs + 1)] with j hj
    have hj' : j ≤ φ j := hφ.id_le j
    let L : ℤ := -(φ j : ℤ)
    let R : ℤ := φ j
    have hL : L < u := by dsimp [L]; omega
    have hR : v < R := by dsimp [R]; omega
    let E := stripRectangle L R M
    let X := flatExactStripBoundary L R M
    let _ : Fintype E := Fintype.ofFinite _
    let _ : Admissible X.data := flatExactStripBoundary_admissible hM
    let hUE := stripRectangle_subset M hL.le hR.le
    let hDE := hD.trans hUE
    have hshared (x : D) (hx : Set.inclusion hDE x ∈ X.B) : x ∈ B := by
      have hxU := hD x.2
      change (x.1.2 = 0 ∨ x.1.2 = (M : ℤ)) ∨ x.1.1 = L ∨ x.1.1 = R at hx
      have hxrow : x.1.2 = 0 ∨ x.1.2 = (M : ℤ) := by
        obtain ⟨⟨hl, hr⟩, _, _⟩ := hxU
        omega
      by_contra hb
      rcases hxrow with hx₀ | hx₁
      · have hy : (x.1.1, x.1.2 - 1) ∈ D := hsep x hb _
          (Or.inr (Or.inr (Or.inr (Prod.ext rfl (by change x.1.2 - 1 + 1 = x.1.2; omega)))))
        have hlo : 0 ≤ x.1.2 - 1 := (hD hy).2.1
        omega
      · have hy : north x.1 ∈ D := hsep x hb _ (Or.inr (Or.inr (Or.inl rfl)))
        have hhi : x.1.2 + 1 ≤ (M : ℤ) := (hD hy).2.2
        omega
    change q ≤ 2 * ((referenceStripProbability (flatStripReference_isHeight M)
      (flatStripReference_parity M) (flatStripReference_bound M) L R :
        Measure (StripHeights (flatStripReference M))).real {g | p (restrictToStripRectangle g.1)})
    rw [referenceFlatStripProbability_window_signed hM hL.le hR.le p]
    refine (cappedInducedBoundary_crossing_le_two_mul_outer hodd (oddParityPropagating_stripRectangle hM)
      X hDE B ξ (fun x y hy hxy => by_contra fun hx => hy (hsep x hx y.1 hxy)) hshared hc hk hcap S A T).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro g hg
    obtain ⟨γ, hne, hhead, hlast, hγ, hchain⟩ :=
      (crossing_image_inclusion_iff hDE S A T (fun x => k ≤ g.1.1 x)).mp hg
    let d := Set.inclusion hD
    refine ⟨γ.map d, fun h => hne (List.map_eq_nil_iff.mp h), ?_, ?_, ?_,
      (List.isChain_map _).mpr (hchain.imp fun _ _ hh => hh)⟩
    · rwa [List.head_map]
    · rwa [List.getLast_map]
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (hγ y hy)
  exact hle.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (fun _ hg => middleWindowCrossing_subset_verticalEvent hg) (measure_ne_top _ _))
    (by norm_num))

end
end SquareIce.RaySpinka.DCKMOBoundaryPushing
