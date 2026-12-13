import SquareIce.DKKLM.Square.CircuitLaw
import SquareIce.DKKLM.Square.Enclosure
import SquareIce.DKKLM.Circuit.IntermediateLevelSeparation
import SquareIce.Analysis.Reversible.ReversibleHeightSource
import SquareIce.Components.Annuli.ActualContinuousCircuitDefect
import SquareIce.TorusLimit.PlanarLocality
import SquareIce.TorusLimit.E8PlanarHeightFibre
import SquareIce.TorusLimit.SignedCircuitEvents
import SquareIce.TorusLimit.WiredRadiusCalibration
import SquareIce.Components.Geometry.ComponentTranslation
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Intermediate circuits on the zero-boundary square

Using a height-`100` ordinary circuit, we obtain the exact-level circuits
`12, 14, …, 98` in DKKLM, Lemma 16.5. The ordinary circuit uses physical
face centres. We translate its trace to the integer embedding and retain
the native annulus of radii `n` and `2 * n`. The first twenty circuits
have room for the change of centre and radii in DKKLM (297).
-/

set_option warningAsError true

open Set
open SquareIce Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.SignedCrossingSign SquareIce.RaySpinka.PlanarDuality
open SquareIce.DKKLMIntermediateLevelGeometry
open SquareIce.TorusLimit.DKKLMAuxiliary SquareIce.TorusLimit.DKKLMPolarExplored

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

private lemma squareEvenBoundary_of_adjacent_outside {a m : ℤ} {u v : Lattice}
    (hu : u ∈ squareEvenDomainFaces a m) (hv : v ∉ squareEvenDomainFaces a m)
    (huv : Adjacent u v) : u ∈ squareEvenBoundary a m := by
  rcases hu with hu | hu
  · have hv' : v ∉ squareFaces a m := fun h => hv (Or.inl h)
    by_cases hue : EvenFace u
    · right
      refine ⟨⟨hu, ?_⟩, hue⟩
      simp only [squareFaces, Set.mem_ofPred_eq] at hu hv'
      have hxy := adjacent_iff_coords.mp huv
      omega
    · have huodd := (evenFace_or_oddFace u).resolve_left hue
      have hve := evenFace_of_odd_adjacent (adjacent_symm huv) huodd
      apply (hv (Or.inr ⟨hve, ?_⟩)).elim
      simp only [squareFaces, Set.mem_ofPred_eq] at hu hv'
      have hxy := adjacent_iff_coords.mp huv
      omega
  · exact Or.inl hu

private noncomputable def squareHeightExtension {a m : ℤ}
    (g : SignedHom (squareEvenZeroBoundary a m).data) (u : Lattice) : ℤ := by
  classical
  exact if hu : u ∈ squareEvenDomainFaces a m then g.1.1 ⟨u, hu⟩
    else if EvenFace u then 0 else 1

private lemma squareHeightExtension_eq {a m : ℤ}
    (g : SignedHom (squareEvenZeroBoundary a m).data) {u : Lattice}
    (hu : u ∈ squareEvenDomainFaces a m) : squareHeightExtension g u = g.1.1 ⟨u, hu⟩ := by
  simp only [squareHeightExtension, dif_pos hu]

private lemma squareHeightExtension_oneLipschitz {a m : ℤ}
    (g : SignedHom (squareEvenZeroBoundary a m).data) :
    OneLipschitz (squareHeightExtension g) := by
  have step {u v : Lattice} (hu : u ∈ squareEvenDomainFaces a m)
      (hv : v ∉ squareEvenDomainFaces a m) (huv : Adjacent u v) :
      |squareHeightExtension g u - squareHeightExtension g v| = 1 := by
    have huB := squareEvenBoundary_of_adjacent_outside hu hv huv
    have hue : EvenFace u := huB.elim (fun h => h.1) (fun h => h.2)
    have hvodd := oddFace_of_even_adjacent huv hue
    have hu0 : g.1.1 ⟨u, hu⟩ = 0 :=
      ((squareEvenZeroBoundary a m).signedCondition_data_iff g.1).mp g.2 ⟨u, hu⟩ huB
    norm_num [squareHeightExtension, hu, hv, hu0, not_evenFace_of_oddFace hvodd]
  intro u v huv
  by_cases hu : u ∈ squareEvenDomainFaces a m <;> by_cases hv : v ∈ squareEvenDomainFaces a m
  · rw [squareHeightExtension_eq g hu, squareHeightExtension_eq g hv]
    exact g.1.2.1 ((coloringAdjacent_iff_adjacent u v).mpr huv)
  · exact step hu hv huv
  · rw [abs_sub_comm]
    exact step hv hu (adjacent_symm huv)
  · rcases evenFace_or_oddFace u with hue | huo
    · have hvo := oddFace_of_even_adjacent huv hue
      norm_num [squareHeightExtension, hu, hv, hue, not_evenFace_of_oddFace hvo]
    · have hve := evenFace_of_odd_adjacent (adjacent_symm huv) huo
      norm_num [squareHeightExtension, hu, hv, hve, not_evenFace_of_oddFace huo]

private lemma squareHeightExtension_odd {a m : ℤ}
    (g : SignedHom (squareEvenZeroBoundary a m).data) (u : Lattice) (hu : OddFace u) :
    Odd (squareHeightExtension g u) := by
  let h := squareHeightExtension g
  have he : Even (h 0) := by
    by_cases h0 : (0 : Lattice) ∈ squareEvenDomainFaces a m
    · rw [show h 0 = _ from squareHeightExtension_eq g h0]
      exact g.1.2.2 ⟨0, h0⟩ ⟨0, by simp⟩
    · simp [h, squareHeightExtension, h0, show EvenFace 0 from ⟨0, by simp⟩]
  let f := fun v => h v - h 0
  have hf : OneLipschitz f := by
    intro x y hxy
    simpa only [f, sub_sub_sub_cancel_right] using squareHeightExtension_oneLipschitz g x y hxy
  have hmod := (height_modEq_two (show f 0 = 0 by simp [f]) hf u).dvd
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := he
  obtain ⟨l, hl⟩ := hmod
  change Odd (h u)
  refine ⟨i + j - l, ?_⟩
  dsimp only [f] at hl
  omega

private lemma squareHeightExtension_strictly_inside {a m : ℤ}
    (g : SignedHom (squareEvenZeroBoundary a m).data) {u : Lattice}
    (hu : 1 < squareHeightExtension g u) :
    a < u.1 ∧ u.1 < a + m ∧ a < u.2 ∧ u.2 < a + m := by
  have huD : u ∈ squareEvenDomainFaces a m := by
    by_contra h
    by_cases he : EvenFace u <;> simp [squareHeightExtension, h, he] at hu
  have huS : u ∈ squareFaces a m := by
    rcases huD with h | h
    · exact h
    · have huD' : u ∈ squareEvenDomainFaces a m := Or.inr h
      have he := ((squareEvenZeroBoundary a m).signedCondition_data_iff g.1).mp
        g.2 ⟨u, huD'⟩ (Or.inl h)
      change g.1.1 ⟨u, huD'⟩ = 0 at he
      rw [squareHeightExtension_eq g huD', he] at hu
      omega
  have huP : u ∉ squarePerimeter a m := by
    intro hp
    have hb := (abs_le.mp (squarePerimeter_abs_le_one a m g ⟨u, huD⟩ hp)).2
    rw [squareHeightExtension_eq g huD] at hu
    exact (not_lt_of_ge hb) hu
  change a ≤ u.1 ∧ u.1 ≤ a + m ∧ a ≤ u.2 ∧ u.2 ≤ a + m at huS
  have hne : ¬ (u.1 = a ∨ u.1 = a + m ∨ u.2 = a ∨ u.2 = a + m) :=
    fun h => huP ⟨huS, h⟩
  omega

private lemma squareHeightExtension_le_perimeter_distance {a m : ℤ}
    (g : SignedHom (squareEvenZeroBoundary a m).data) (u w : Lattice)
    (hw : w ∈ squarePerimeter a m) :
    squareHeightExtension g u ≤ (l1Distance u w : ℤ) + 1 := by
  have hwD := squareFaces_subset_squareEvenDomainFaces a m hw.1
  have hwH := (abs_le.mp (squarePerimeter_abs_le_one a m g ⟨w, hwD⟩ hw)).2
  rw [← squareHeightExtension_eq g hwD] at hwH
  have hdist := StationaryModel.ReversibleHeight.abs_height_sub_le_l1Distance
    (squareHeightExtension_oneLipschitz g) u w
  have := (le_abs_self _).trans hdist
  omega

private lemma squareHeightExtension_outer_margin {n : ℕ}
    (g : SignedHom (squareEvenZeroBoundary (-2 * (n : ℤ) - 1) (4 * (n : ℤ) + 1)).data)
    {u : Lattice} (hu : 12 ≤ squareHeightExtension g u) :
    latticeRadius (0 : Lattice) u + 10 ≤ 2 * n := by
  let a := -2 * (n : ℤ) - 1
  let m := 4 * (n : ℤ) + 1
  have hu' : 1 < squareHeightExtension g u := by omega
  obtain ⟨hx, hx', hy, hy'⟩ := squareHeightExtension_strictly_inside g hu'
  change a < u.1 at hx
  change u.1 < a + m at hx'
  change a < u.2 at hy
  change u.2 < a + m at hy'
  have hw₁ : (a, u.2) ∈ squarePerimeter a m :=
    ⟨⟨le_rfl, by omega, hy.le, hy'.le⟩, Or.inl rfl⟩
  have hw₂ : (a + m, u.2) ∈ squarePerimeter a m :=
    ⟨⟨by omega, le_rfl, hy.le, hy'.le⟩, Or.inr (Or.inl rfl)⟩
  have hw₃ : (u.1, a) ∈ squarePerimeter a m :=
    ⟨⟨hx.le, hx'.le, le_rfl, by omega⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  have hw₄ : (u.1, a + m) ∈ squarePerimeter a m :=
    ⟨⟨hx.le, hx'.le, by omega, le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩
  have h₁ := squareHeightExtension_le_perimeter_distance g u _ hw₁
  have h₂ := squareHeightExtension_le_perimeter_distance g u _ hw₂
  have h₃ := squareHeightExtension_le_perimeter_distance g u _ hw₃
  have h₄ := squareHeightExtension_le_perimeter_distance g u _ hw₄
  simp only [l1Distance, sub_self, Int.natAbs_zero, add_zero, zero_add] at h₁ h₂ h₃ h₄
  simp only [latticeRadius, Prod.fst_zero, Prod.snd_zero, sub_zero]
  dsimp [a, m] at hx hx' hy hy' h₁ h₂ h₃ h₄
  omega

private def centreShift : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  Homeomorph.addLeft ((1 / 2 : ℝ), (1 / 2 : ℝ))

private lemma centreShift_toReal (v : Lattice) :
    centreShift (Pick.toReal v) = squareIceFaceCentre v := by
  change ((1 / 2 : ℝ), (1 / 2 : ℝ)) + Pick.toReal v = squareIceFaceCentre v
  simp [Pick.toReal, squareIceFaceCentre, add_comm]

private lemma centreShift_image_segment (u v : Lattice) :
    centreShift '' segment ℝ (Pick.toReal u) (Pick.toReal v) =
      segment ℝ (squareIceFaceCentre u) (squareIceFaceCentre v) := by
  change (fun z : ℝ × ℝ => ((1 / 2 : ℝ), (1 / 2 : ℝ)) +ᵥ z) '' _ = _
  rw [Set.image_vadd, vadd_segment]
  exact congrArg₂ (segment ℝ) (centreShift_toReal _) (centreShift_toReal _)

private lemma consecutive_indices {γ : List Lattice} {x y : Lattice}
    (h : Consecutive γ x y) :
    ∃ (i : ℕ) (hi : i + 1 < γ.length), γ[i] = x ∧ γ[i + 1] = y := by
  obtain ⟨pre, post, rfl⟩ := h
  let i := pre.length
  have hi : i + 1 < (pre ++ x :: y :: post).length := by
    simp only [i, List.length_append, List.length_cons]
    omega
  exact ⟨i, hi, by simp [i], by simp [i]⟩

private lemma image_pathTrace_support_eq_diagonalWalkTrace {V : Set Lattice} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) :
    centreShift '' PathTrace (p.support.map Subtype.val) = diagonalWalkTrace p := by
  let δ := p.support.map Subtype.val
  have hlen : δ.length = p.length + 1 := by simp [δ, p.length_support]
  have hget {i : ℕ} (hi : i ≤ p.length) : δ[i]'(by omega) = (p.getVert i).1 := by
    simp only [δ, List.getElem_map, p.support_getElem_eq_getVert]
  have htrace : PathTrace δ = ⋃ i : Fin p.length,
      segment ℝ (Pick.toReal (p.getVert i).1) (Pick.toReal (p.getVert (i + 1)).1) := by
    ext q
    constructor
    · rintro ⟨x, y, hxy, hq⟩
      obtain ⟨i, hi, hx, hy⟩ := consecutive_indices hxy
      refine Set.mem_iUnion.mpr ⟨⟨i, by omega⟩, ?_⟩
      rw [← hget (show i ≤ p.length by omega), ← hget (show i + 1 ≤ p.length by omega)]
      change q ∈ segment ℝ (Pick.toReal x) (Pick.toReal y) at hq
      simpa only [hx, hy] using hq
    · intro hq
      obtain ⟨i, hq⟩ := Set.mem_iUnion.mp hq
      have hi : (i : ℕ) + 1 < δ.length := by omega
      refine ⟨δ[i.1], δ[i.1 + 1], SquareIce.PartialCircuitBlocking.consecutive_getElem hi, ?_⟩
      change q ∈ segment ℝ (Pick.toReal δ[i.1]) (Pick.toReal δ[i.1 + 1])
      simpa only [hget i.isLt.le, hget (Nat.succ_le_of_lt i.isLt)] using hq
  rw [htrace, Set.image_iUnion, diagonalWalkTrace]
  simp only [centreShift_image_segment]

private lemma bounded_component_unshift {V : Set Lattice} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) {q : ℝ × ℝ}
    (hq : centreShift q ∈ boundedComplement (diagonalWalkTrace p)) :
    Bornology.IsBounded (connectedComponentIn (PathTrace (p.support.map Subtype.val))ᶜ q) := by
  let T := PathTrace (p.support.map Subtype.val)
  have hshift : centreShift '' T = diagonalWalkTrace p := image_pathTrace_support_eq_diagonalWalkTrace p
  have hqT : q ∈ Tᶜ := fun h => hq.1 (hshift ▸ ⟨q, h, rfl⟩)
  have heq := centreShift.image_connectedComponentIn hqT
  have hshiftCompl : centreShift '' Tᶜ = (diagonalWalkTrace p)ᶜ := by
    change centreShift.toEquiv '' Tᶜ = _
    rw [centreShift.toEquiv.image_compl]
    exact congrArg Set.compl hshift
  rw [hshiftCompl] at heq
  have hbound : Bornology.IsBounded (centreShift '' connectedComponentIn Tᶜ q) :=
    heq.symm ▸ hq.2
  have hLip : LipschitzWith 1 (centreShift.symm : (ℝ × ℝ) → ℝ × ℝ) :=
    (isometry_vadd (ℝ × ℝ) (-((1 / 2 : ℝ), (1 / 2 : ℝ)))).lipschitz
  simpa only [Set.image_image, centreShift.symm_apply_apply, show (fun x : ℝ × ℝ => x) = id from rfl,
    Set.image_id] using
    hLip.isBounded_image hbound

private lemma centreShift_toReal_mem_innerSquare {n : ℕ} {v : Lattice}
    (hv : latticeRadius (0 : Lattice) v < n) :
    centreShift (Pick.toReal v) ∈ closedSquare ((n : ℝ) - 1 / 2) := by
  have hv' : v.1.natAbs < n ∧ v.2.natAbs < n := by
    simpa [latticeRadius, max_lt_iff] using hv
  have h₁ : -(n : ℤ) + 1 ≤ v.1 ∧ v.1 ≤ (n : ℤ) - 1 := by omega
  have h₂ : -(n : ℤ) + 1 ≤ v.2 ∧ v.2 ≤ (n : ℤ) - 1 := by omega
  rw [centreShift_toReal]
  change (-((n : ℝ) - 1 / 2) ≤ (v.1 : ℝ) + 1 / 2 ∧
      (v.1 : ℝ) + 1 / 2 ≤ (n : ℝ) - 1 / 2) ∧
    (-((n : ℝ) - 1 / 2) ≤ (v.2 : ℝ) + 1 / 2 ∧
      (v.2 : ℝ) + 1 / 2 ≤ (n : ℝ) - 1 / 2)
  have h₁R : -(n : ℝ) + 1 ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast h₁
  have h₂R : -(n : ℝ) + 1 ≤ (v.2 : ℝ) ∧ (v.2 : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast h₂
  exact ⟨⟨by linarith [h₁R.1], by linarith [h₁R.2]⟩,
    ⟨by linarith [h₂R.1], by linarith [h₂R.2]⟩⟩

private lemma exists_near_innerSquare {n : ℕ} (hn : 0 < n) {u : Lattice}
    (hu : latticeRadius (0 : Lattice) u ≤ n + 3) :
    ∃ v : Lattice, latticeRadius (0 : Lattice) v < n ∧
      dist (Pick.toReal u) (Pick.toReal v) ≤ 4 := by
  let clamp (s : ℤ) : ℤ := max (1 - (n : ℤ)) (min ((n : ℤ) - 1) s)
  have hs (s : ℤ) (h : s.natAbs ≤ n + 3) :
      (clamp s).natAbs < n ∧ |s - clamp s| ≤ 4 := by
    dsimp [clamp]
    rw [abs_le]
    omega
  have hu' : u.1.natAbs ≤ n + 3 ∧ u.2.natAbs ≤ n + 3 := by
    simpa [latticeRadius, max_le_iff] using hu
  refine ⟨(clamp u.1, clamp u.2), ?_, ?_⟩
  · simpa [latticeRadius, max_lt_iff] using ⟨(hs _ hu'.1).1, (hs _ hu'.2).1⟩
  · simp only [Prod.dist_eq, Real.dist_eq, Pick.toReal, max_le_iff]
    exact ⟨by exact_mod_cast (hs _ hu'.1).2, by exact_mod_cast (hs _ hu'.2).2⟩

private lemma height_at_least_ninety_of_near_highPath {h : Lattice → ℤ}
    (hh : OneLipschitz h) {δ : List Lattice} (hδ : δ.IsChain Adjacent)
    (hhigh : ∀ w ∈ δ, 100 ≤ h w) {u v : Lattice}
    (hnear : dist (Pick.toReal u) (Pick.toReal v) ≤ 4)
    (hnot : ¬ Bornology.IsBounded (connectedComponentIn (PathTrace δ)ᶜ (Pick.toReal u)))
    (hv : Bornology.IsBounded (connectedComponentIn (PathTrace δ)ᶜ (Pick.toReal v))) :
    90 ≤ h u := by
  obtain ⟨z, hz, a, b, hab, hseg⟩ :
      ∃ z ∈ segment ℝ (Pick.toReal u) (Pick.toReal v), z ∈ PathTrace δ := by
    by_contra! hd
    have hseg := (convex_segment (𝕜 := ℝ) (Pick.toReal u) (Pick.toReal v)).isPreconnected
    have hu := hseg.subset_connectedComponentIn (right_mem_segment ℝ _ _)
      (fun z hz hzt => hd z hz hzt) (left_mem_segment ℝ _ _)
    exact hnot (connectedComponentIn_eq hu ▸ hv)
  have ha : a ∈ δ := by
    obtain ⟨pre, post, rfl⟩ := hab
    simp
  have hstep : dist (Pick.toReal a) (Pick.toReal b) ≤ 1 := by
    have hab' : |a.1 - b.1| ≤ (1 : ℤ) ∧ |a.2 - b.2| ≤ 1 := by
      rw [abs_le, abs_le]
      rcases adjacent_iff_coords.mp (Consecutive.rel hδ hab) with e | e | e | e <;> omega
    simp only [Prod.dist_eq, Real.dist_eq, Pick.toReal, max_le_iff]
    exact ⟨by exact_mod_cast hab'.1, by exact_mod_cast hab'.2⟩
  have hdist : dist (Pick.toReal u) (Pick.toReal a) ≤ 5 := by
    have hzu := (segment_subset_closedBall_left (Pick.toReal u) (Pick.toReal v) hz).trans hnear
    have hza := (segment_subset_closedBall_left (Pick.toReal a) (Pick.toReal b) hseg).trans hstep
    exact (dist_triangle _ z _).trans (by rw [dist_comm (Pick.toReal u) z]; linarith)
  have hxy : |u.1 - a.1| ≤ (5 : ℤ) ∧ |u.2 - a.2| ≤ 5 := by
    simp only [Prod.dist_eq, Real.dist_eq, Pick.toReal, max_le_iff] at hdist
    exact ⟨by exact_mod_cast hdist.1, by exact_mod_cast hdist.2⟩
  have hL := StationaryModel.ReversibleHeight.abs_height_sub_le_l1Distance hh a u
  have hL' := (le_abs_self _).trans hL
  have hhighA := hhigh a ha
  simp only [l1Distance] at hL'
  have h₁ := abs_le.mp hxy.1
  have h₂ := abs_le.mp hxy.2
  omega

/-- On the canonical square, any height-`100` ordinary circuit supplies
the whole exact intermediate family. The same family holds in any height
agreeing with the square sample there. -/
theorem exists_squareIntermediateLevelFamily_of_height100 {n : ℕ} (hn : 0 < n)
    (g : SignedHom (squareEvenZeroBoundary (-2 * (n : ℤ) - 1) (4 * (n : ℤ) + 1)).data)
    (hg : g.1 ∈ positiveSquareAnnulusCircuitEvent
      (squareEvenDomainFaces (-2 * (n : ℤ) - 1) (4 * (n : ℤ) + 1))
      ((n : ℝ) - 1 / 2) (2 * (n : ℝ)) 100)
    {h : Lattice → ℤ}
    (hh : ∀ u (hu : u ∈ squareEvenDomainFaces (-2 * (n : ℤ) - 1) (4 * (n : ℤ) + 1)),
      h u = g.1.1 ⟨u, hu⟩) :
    ∃ F : IntermediateLevelCircuitFamily h 0 n (2 * n),
      F.StrictlyNested ∧ ∀ i u, u ∈ F.circuit i →
        latticeRadius (0 : Lattice) u + 10 ≤ 2 * n ∧
        ((i : ℕ) < 20 → n + 4 ≤ latticeRadius (0 : Lattice) u) := by
  obtain ⟨v, p, hp, hhigh⟩ := hg
  let δ := p.support.map Subtype.val
  have hlen : 2 ≤ δ.length := by
    simp only [δ, List.length_map, p.length_support]
    have := hp.1.isCircuit.three_le_length
    omega
  have hpath : δ.IsChain Adjacent := by
    rw [List.isChain_map]
    exact p.isChain_adj_support.imp fun {_ _} ha =>
      (coloringAdjacent_iff_adjacent _ _).mp ha
  obtain ⟨seed, hseed, hseedOdd, hseedTrace⟩ := exists_oddVertex_on_pathTrace hlen hpath
  let f := squareHeightExtension g
  have hδ : ∀ u ∈ δ, 100 ≤ f u := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    obtain ⟨hwD, hwH⟩ := hhigh w hw
    rw [show f w.1 = _ from squareHeightExtension_eq g hwD]
    exact hwH
  have hbounded (u : Lattice) (hu : latticeRadius (0 : Lattice) u < n) :
      Bornology.IsBounded (connectedComponentIn (PathTrace δ)ᶜ (Pick.toReal u)) :=
    bounded_component_unshift p (hp.2.2 (centreShift_toReal_mem_innerSquare hu))
  have hfamily (i : Fin 44) :
      ∃ (γ : List Lattice) (C : ExactLevelAgreementCircuit h (dkklmIntermediateLevel i) γ)
        (Cf : ExactLevelAgreementCircuit f (dkklmIntermediateLevel i) γ),
        CircuitInAnnulus 0 n (2 * n) γ ∧
        Pick.toReal (0 : Lattice) ∈ boundedComplementInterior (agreementCircuitPolygon C.1) ∧
        (∀ u ∈ γ, latticeRadius (0 : Lattice) u + 10 ≤ 2 * n ∧
          ((i : ℕ) < 20 → n + 4 ≤ latticeRadius (0 : Lattice) u)) ∧
        (∀ u ∈ oddSuperlevelComponent f (dkklmIntermediateLevel i) seed,
          Pick.toReal u ∈ boundedComplementInterior (agreementCircuitPolygon Cf.1)) ∧
        (∀ u ∈ γ, ∃ v ∈ oddSuperlevelComponent f (dkklmIntermediateLevel i) seed, Adjacent u v) := by
    let k := dkklmIntermediateLevel i
    have hkLo : 1 < k := by linarith [(dkklmIntermediateLevel_bounds i).1]
    have hkHi : k < 100 := by linarith [(dkklmIntermediateLevel_bounds i).2]
    have hke : Even k :=
      ⟨6 + (i : ℤ), by dsimp [k, dkklmIntermediateLevel]; ring⟩
    have hfin : {u : Lattice | OddFace u ∧ k < f u}.Finite :=
      (Set.toFinite (squareEvenDomainFaces (-2 * (n : ℤ) - 1) (4 * (n : ℤ) + 1))).subset
        (fun u hu => Or.inl (by
          have hs := squareHeightExtension_strictly_inside g (hkLo.trans hu.2)
          exact ⟨hs.1.le, hs.2.1.le, hs.2.2.1.le, hs.2.2.2.le⟩))
    obtain ⟨γ, C, hin, hComponent, hNeighbours⟩ := exists_exactLevelCircuit_enclosing_highPath
      (squareHeightExtension_oneLipschitz g) (squareHeightExtension_odd g) hke hfin hpath
      (fun u hu => hkHi.trans_le (hδ u hu))
      hseed hseedOdd hseedTrace
    have hcatch {u : Lattice} (hu : u ∈ γ) :
        -2 * (n : ℤ) - 1 < u.1 ∧ u.1 < 2 * (n : ℤ) ∧
        -2 * (n : ℤ) - 1 < u.2 ∧ u.2 < 2 * (n : ℤ) := by
      have hstrict := squareHeightExtension_strictly_inside g
        (show 1 < squareHeightExtension g u by rw [C.2 u hu]; exact hkLo)
      convert hstrict using 2 <;> omega
    have huS (u : Lattice) (hu : u ∈ γ) :
        u ∈ squareFaces (-2 * (n : ℤ) - 1) (4 * (n : ℤ) + 1) := by
      have hs := hcatch hu
      change _ ≤ u.1 ∧ u.1 ≤ _ ∧ _ ≤ u.2 ∧ u.2 ≤ _
      omega
    have hsame (u : Lattice) (hu : u ∈ γ) : f u = h u := by
      have hmem := squareFaces_subset_squareEvenDomainFaces _ _ (huS u hu)
      exact (squareHeightExtension_eq g hmem).trans (hh u hmem).symm
    have Ch : ExactLevelAgreementCircuit h k γ :=
      ⟨(signedAgreementCircuit_congr_of_evenSpin
        (fun u hu _ => congrArg (fun a : ℤ => signPow (a / 2)) (hsame u hu))).mp C.1,
        fun u hu => (hsame u hu).symm.trans (C.2 u hu)⟩
    have htrap (u : Lattice) (hu : latticeRadius (0 : Lattice) u < n) :
        Pick.toReal u ∈ boundedComplementInterior (agreementCircuitPolygon C.1) :=
      hin _ (hbounded u hu)
    refine ⟨γ, Ch, C, List.forall_iff_forall_mem.mpr ?_, ?_, ?_, hComponent, hNeighbours⟩
    · intro u hu
      have hs := hcatch hu
      refine ⟨mem_centeredFaceBox.mpr ?_, ?_⟩
      · simp only [Prod.fst_zero, Prod.snd_zero, Nat.cast_mul, Nat.cast_ofNat]
        omega
      · by_contra! hr
        exact (htrap u hr).1 (toReal_mem_agreementCircuitPolygon_boundary_of_mem C.1 hu)
    · exact htrap 0 (by simpa [latticeRadius] using hn)
    · intro u hu
      have heq := C.2 u hu
      refine ⟨squareHeightExtension_outer_margin g (heq.symm ▸ (dkklmIntermediateLevel_bounds i).1), ?_⟩
      intro hi
      by_contra! hne
      obtain ⟨v, hv, hd⟩ := exists_near_innerSquare hn (u := u) (by omega)
      have hout : ¬ Bornology.IsBounded (connectedComponentIn (PathTrace δ)ᶜ (Pick.toReal u)) :=
        fun hb => (hin _ hb).1 (toReal_mem_agreementCircuitPolygon_boundary_of_mem C.1 hu)
      have h90 := height_at_least_ninety_of_near_highPath
        (squareHeightExtension_oneLipschitz g) hpath hδ hd hout (hbounded v hv)
      change f u = dkklmIntermediateLevel i at heq
      change 90 ≤ f u at h90
      simp only [dkklmIntermediateLevel] at heq
      omega
  choose γ C Cf hAnn hSur hMargins hComponent hNeighbours using hfamily
  refine ⟨⟨γ, C, hAnn, hSur⟩, ?_, hMargins⟩
  intro i j hij
  have hlt : dkklmIntermediateLevel i < dkklmIntermediateLevel j := by
    change (i : ℕ) < (j : ℕ) at hij
    simp only [dkklmIntermediateLevel]
    omega
  exact exactLevelCircuit_strictly_nested_of_superlevel hlt (Cf i) (Cf j) (hComponent i) (hNeighbours j)

private lemma boundary_subset_realSquareAnnulus_of_margins
    {h : Lattice → ℤ} {k : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h k γ)
    {n : ℕ} {r : ℝ} (hr : (n : ℝ) - 1 < r) (hr' : r ≤ n)
    {x : ℝ × ℝ} (hx : dist x 0 ≤ 2)
    (hγ : ∀ u ∈ γ, latticeRadius (0 : Lattice) u + 10 ≤ 2 * n ∧
      n + 4 ≤ latticeRadius (0 : Lattice) u) :
    (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r (2 * r) := by
  intro z hz
  obtain ⟨j, hj, hz⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hz
  let u := γ[j]'(by omega)
  have hd := (Consecutive.rel C.path.2 (SquareIce.PartialCircuitBlocking.consecutive_getElem hj)).1
  have hzu : dist z (Pick.toReal u) ≤ 1 :=
    (segment_subset_closedBall_left _ _ hz).trans (dist_toReal_unitDiagonal hd).le
  have hrad := hγ u (List.getElem_mem _)
  have hf : dist (Pick.toReal u) (0 : ℝ × ℝ) = (latticeRadius (0 : Lattice) u : ℝ) := by
    simpa only [show Pick.toReal (0 : Lattice) = 0 by simp [Pick.toReal]] using
      dist_toReal_eq_latticeRadius 0 u
  have hhi : dist (Pick.toReal u) 0 + 10 ≤ 2 * (n : ℝ) := by
    rw [hf]
    exact_mod_cast hrad.1
  have hlo : (n : ℝ) + 4 ≤ dist (Pick.toReal u) 0 := by
    rw [hf]
    exact_mod_cast hrad.2
  have hzx := dist_triangle z 0 x
  have hz0 := dist_triangle z (Pick.toReal u) 0
  have hu0 := dist_triangle (Pick.toReal u) z (0 : ℝ × ℝ)
  have hzo := dist_triangle z x 0
  rw [dist_comm (0 : ℝ × ℝ) x] at hzx
  rw [dist_comm (Pick.toReal u) z] at hu0
  have hz' : r < dist z x ∧ dist z x ≤ 2 * r := ⟨by linarith, by linarith⟩
  simpa only [realSquareAnnulus, mem_ofPred_eq, Prod.dist_eq, Real.dist_eq] using hz'

/-- The first two exact levels give the alternating pair in the real
annulus of DKKLM (297) for the nearby centre and rounded radius. -/
theorem continuousNestedCircuit_of_square_height100 {n : ℕ}
    {r : ℝ} (hr₀ : 4 ≤ r) (hr : (n : ℝ) - 1 < r) (hr' : r ≤ n)
    {x : ℝ × ℝ} (hx : dist x 0 ≤ 2)
    (g : SignedHom (squareEvenZeroBoundary (-2 * (n : ℤ) - 1) (4 * (n : ℤ) + 1)).data)
    (hg : g.1 ∈ positiveSquareAnnulusCircuitEvent
      (squareEvenDomainFaces (-2 * (n : ℤ) - 1) (4 * (n : ℤ) + 1))
      ((n : ℝ) - 1 / 2) (2 * (n : ℝ)) 100)
    {h : Lattice → ℤ}
    (hh : ∀ u (hu : u ∈ squareEvenDomainFaces (-2 * (n : ℤ) - 1) (4 * (n : ℤ) + 1)),
      h u = g.1.1 ⟨u, hu⟩) :
    continuousNestedCircuit h x r (2 * r) 1 (-1) := by
  have hn : 0 < n := by
    have hn' : 0 < (n : ℝ) := by linarith
    exact_mod_cast hn'
  obtain ⟨F, hF, hmargin⟩ := exists_squareIntermediateLevelFamily_of_height100 hn g hg hh
  let A := F.toNestedAlternatingCircuits hF
  have ho := boundary_subset_realSquareAnnulus_of_margins A.outer_signed hr hr' hx
    (fun u hu => ⟨(hmargin 0 u hu).1, (hmargin 0 u hu).2 (by decide)⟩)
  have hi := boundary_subset_realSquareAnnulus_of_margins A.inner_signed hr hr' hx
    (fun u hu => ⟨(hmargin 1 u hu).1, (hmargin 1 u hu).2 (by decide)⟩)
  let P := agreementCircuitPolygon A.inner_signed
  have hoff : segment ℝ (0 : ℝ × ℝ) x ⊆ P.boundaryᶜ := by
    intro y hy hyB
    have hdist : dist y x ≤ 2 :=
      (segment_subset_closedBall_right 0 x hy).trans (by rwa [dist_comm])
    have hyR := (hi hyB).1
    simp only [Prod.dist_eq, Real.dist_eq] at hdist
    exact (not_lt_of_ge (hdist.trans (by linarith))) hyR
  have hc := (convex_segment (𝕜 := ℝ) (0 : ℝ × ℝ) x).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ _ _) hoff (right_mem_segment ℝ _ _)
  have hxP : x ∈ boundedComplementInterior P := by
    refine ⟨hoff (right_mem_segment ℝ _ _), ?_⟩
    rw [← connectedComponentIn_eq hc]
    simpa only [show Pick.toReal (0 : Lattice) = 0 by simp [Pick.toReal]] using A.inner_inside.2
  have hdis := F.disjoint_pathTrace (by decide : (0 : Fin 44) ≠ 1)
  refine ⟨A.outer, A.inner, A.outer_signed.2.2.2, A.inner_signed.2.2.2, A.outer_signed, A.inner_signed,
    ho, hi, ?_, hxP, A.nested⟩
  exact hdis.mono (SquareIce.PartialCircuitBlocking.agreementCircuitPolygon_boundary_subset_pathTrace
    A.outer_signed) (SquareIce.PartialCircuitBlocking.agreementCircuitPolygon_boundary_subset_pathTrace
    A.inner_signed)

/-- The exact intermediate-level circuit event in the zero-boundary square. -/
def squareIntermediateLevelEvent (n : ℕ) :
    Set (SignedHom (squareEvenZeroBoundary (-2 * (n : ℤ) - 1) (4 * (n : ℤ) + 1)).data) :=
  {g | ∃ F : IntermediateLevelCircuitFamily (squareHeightExtension g) 0 n (2 * n), F.StrictlyNested}

/-- The height-`100` event is contained in the intermediate-level event
on the same sample space. -/
theorem squareHeight100_event_subset_intermediateLevelEvent (n : ℕ) (hn : 0 < n) :
    ((fun g => g.1) ⁻¹' positiveSquareAnnulusCircuitEvent
      (squareEvenDomainFaces (-2 * (n : ℤ) - 1) (4 * (n : ℤ) + 1))
      ((n : ℝ) - 1 / 2) (2 * (n : ℝ)) 100) ⊆ squareIntermediateLevelEvent n := by
  intro g hg
  obtain ⟨F, hF, _⟩ := exists_squareIntermediateLevelFamily_of_height100 hn g hg
    (fun _ hu => squareHeightExtension_eq g hu)
  exact ⟨F, hF⟩

/-- The positive outer circuit and negative inner circuit in the real annulus. -/
def squareContinuousNestedCircuitEvent (n : ℕ) (x : ℝ × ℝ) (r : ℝ) :
    Set (SignedHom (squareEvenZeroBoundary (-2 * (n : ℤ) - 1) (4 * (n : ℤ) + 1)).data) :=
  {g | continuousNestedCircuit (squareHeightExtension g) x r (2 * r) 1 (-1)}

/-- The event inclusion for the alternating pair at nearby real centres. -/
theorem squareHeight100_event_subset_continuousNestedCircuit {n : ℕ} {r : ℝ}
    (hr₀ : 4 ≤ r) (hr : (n : ℝ) - 1 < r) (hr' : r ≤ n) {x : ℝ × ℝ} (hx : dist x 0 ≤ 2) :
    ((fun g => g.1) ⁻¹' positiveSquareAnnulusCircuitEvent
      (squareEvenDomainFaces (-2 * (n : ℤ) - 1) (4 * (n : ℤ) + 1))
      ((n : ℝ) - 1 / 2) (2 * (n : ℝ)) 100) ⊆
        squareContinuousNestedCircuitEvent n x r := by
  intro g hg
  exact continuousNestedCircuit_of_square_height100 hr₀ hr hr' hx g hg
    (fun _ hu => squareHeightExtension_eq g hu)

open ComponentTranslation

private lemma squareEvenBoundary_even {a m : ℤ} {z : Lattice}
    (hz : z ∈ squareEvenBoundary a m) : EvenFace z :=
  hz.elim (fun h => h.1) (fun h => h.2)

private lemma corner_mem_squareEvenBoundary (a : ℤ) {m : ℤ} (hm : 0 ≤ m) :
    (a, a) ∈ squareEvenBoundary a m := by
  apply Or.inr
  exact ⟨⟨⟨le_rfl, by omega, le_rfl, by omega⟩, Or.inl rfl⟩, ⟨a, by simp⟩⟩

private lemma squareHeightExtension_eq_flat_on_compl {a m : ℤ}
    (g : SignedHom (squareEvenZeroBoundary a m).data) {z : Lattice}
    (hz : z ∉ squareEvenDomainFaces a m \ squareEvenBoundary a m) :
    squareHeightExtension g z = flatOddHeight z := by
  by_cases hD : z ∈ squareEvenDomainFaces a m
  · have hB : z ∈ squareEvenBoundary a m := by
      by_contra h
      exact hz ⟨hD, h⟩
    rw [squareHeightExtension_eq g hD,
      ((squareEvenZeroBoundary a m).signedCondition_data_iff g.1).mp g.2 ⟨z, hD⟩ hB,
      flatOddHeight_apply, if_pos (squareEvenBoundary_even hB)]
    rfl
  · simp [squareHeightExtension, hD, flatOddHeight_apply]

/-- The heights with exact zero values on the even square boundary are
equivalent to all whole-plane heights with the flat exterior on its
complement. The boundary belongs to both the finite square and the fixed
exterior. -/
def squareEvenZeroBoundaryEquiv_flatExterior (a : ℤ) {m : ℤ} (hm : 0 ≤ m) :
    SignedHom (squareEvenZeroBoundary a m).data ≃
      {f : Lattice → ℤ // OneLipschitz f ∧
        ∀ z ∉ squareEvenDomainFaces a m \ squareEvenBoundary a m, f z = flatOddHeight z} where
  toFun g := ⟨squareHeightExtension g, squareHeightExtension_oneLipschitz g,
    fun _ => squareHeightExtension_eq_flat_on_compl g⟩
  invFun f := by
    let z : Lattice := (a, a)
    have hzB := corner_mem_squareEvenBoundary a hm
    have hzEven : EvenFace z := squareEvenBoundary_even hzB
    have hz : f.1 z = 0 := by
      rw [f.2.2 z (fun h => h.2 hzB), flatOddHeight_apply, if_pos hzEven]
    let h := translatedHeight f.1 z
    have h0 : h 0 = 0 := translatedHeight_zero f.1 z
    have hL : OneLipschitz h := translatedHeight_oneLipschitz f.2.1 z
    let g : PlanarHeight (squareEvenDomainFaces a m) :=
      ⟨fun v => f.1 v.1, ⟨fun {u v} huv =>
        f.2.1 _ _ ((coloringAdjacent_iff_adjacent _ _).mp huv), fun v hv => by
        have hv' : EvenFace (v.1 - z) :=
          (evenFace_add_iff hzEven).mp (by rwa [sub_add_cancel])
        have he := even_height h0 hL hv'
        simpa [h, translatedHeight, hz] using he⟩⟩
    refine ⟨g, ((squareEvenZeroBoundary a m).signedCondition_data_iff g).mpr ?_⟩
    intro v hv
    change f.1 v.1 = 0
    rw [f.2.2 v.1 (fun h => h.2 hv), flatOddHeight_apply,
      if_pos (squareEvenBoundary_even hv)]
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    exact squareHeightExtension_eq g v.2
  right_inv f := by
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ squareEvenDomainFaces a m
    · exact squareHeightExtension_eq _ hz
    · exact (squareHeightExtension_eq_flat_on_compl _ (fun h => hz h.1)).trans
        (f.2.2 z (fun h => hz h.1)).symm

/-- The zero-even-boundary square law lives on an actual flat-exterior
height fibre when the periodic window has the prescribed planar interior. -/
def squareEvenZeroBoundaryEquiv_planarHeightFibre
    {L : ℕ} [NeZero L] {D : PolarDomain L} (a : ℤ) {m : ℤ} (hm : 0 ≤ m)
    (s : ZeroWindingEnvironment L × Bool)
    (hI : planarInterior D = squareEvenDomainFaces a m \ squareEvenBoundary a m)
    (hflat : twoGaugeHeight s = flatOddHeight) :
    SignedHom (squareEvenZeroBoundary a m).data ≃ PlanarHeightFibre D s :=
  (squareEvenZeroBoundaryEquiv_flatExterior a hm).trans
    (Equiv.subtypeEquivRight fun _ => by rw [hI, hflat])

/-- The equivalence preserves the entire extended height. -/
theorem squareEvenZeroBoundaryEquiv_planarHeightFibre_apply
    {L : ℕ} [NeZero L] {D : PolarDomain L} (a : ℤ) {m : ℤ} (hm : 0 ≤ m)
    (s : ZeroWindingEnvironment L × Bool)
    (hI : planarInterior D = squareEvenDomainFaces a m \ squareEvenBoundary a m)
    (hflat : twoGaugeHeight s = flatOddHeight)
    (g : SignedHom (squareEvenZeroBoundary a m).data) :
    (squareEvenZeroBoundaryEquiv_planarHeightFibre a hm s hI hflat g).1 =
      squareHeightExtension g := rfl

end
end SquareIce.RaySpinka.DCKMOBoundaryPushing
