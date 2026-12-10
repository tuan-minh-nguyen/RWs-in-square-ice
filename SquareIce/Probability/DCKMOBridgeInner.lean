import SquareIce.Probability.DCKMOBridgeGeometry
import SquareIce.Probability.DCKMOBridgeStripComparison

/-!
# The bridge probability under the least high-path boundary

Height reflection turns the desired bridge into a low crossing of
the quad. It exists whenever the high vertical crossing fails.
Pushing the reflected boundary into the strip bounds the probability
of the latter event.
-/

set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory SimpleGraph
open SquareIce Environment InfiniteVolume SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaPlanarFKG SquareIce.RaySpinka.HeightRSW SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.DCKMOStripBoundary SquareIce.DCKMOQuadParity
open SquareIce.RaySpinka.DCKMOBoundaryPushing.SlitCrossingFamilies

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- The bridge in the generated quad with the least high-path
boundary has probability at least the deficit in the strip estimate. -/
theorem stripBetween_bridge_probability_ge {n : ℕ} (hn : 0 < n)
    (p q : ClippedStripCrossing n) (hbot : p.start.1 ≤ q.start.1) (htop : p.finish.1 ≤ q.finish.1)
    (hγ : (p.betweenCycle q hbot htop).IsCycle)
    {w K b : ℤ} (hw : 0 ≤ w) (hwidth : 68 * w ≤ (n : ℤ)) (hKn : K ≤ (n : ℤ))
    (hK : 7776 ≤ K) (hKe : Even K)
    (hlevel : (7775 * K + 7775) / 7776 ≤ K - 4 - b)
    (hp0 : p.start.1 ∈ Set.Icc 0 w) (hq0 : q.start.1 ∈ Set.Icc 0 w)
    (hp1 : p.finish.1 ∈ Set.Icc 0 w) (hq1 : q.finish.1 ∈ Set.Icc 0 w)
    {u v : ℤ} (huv : u ≤ v)
    (hP : ∀ x ∈ p.walk.support, x ∈ stripRectangle u v n)
    (hQ : ∀ x ∈ q.walk.support, x ∈ stripRectangle u v n)
    {z : Lattice → ℤ} (hz : ∀ x, z x ≤ K)
    (hzpath : ∀ x, x ∈ p.walk.support ∨ x ∈ q.walk.support → z x = K - flatFaceHeight x)
    (hcone : ∀ x y, y ∈ p.walk.support ∨ y ∈ q.walk.support →
      K - z x ≤ flatFaceHeight y + (|x.1 - y.1| + |x.2 - y.2|)) :
    let V := latticeCycleInterior (p.betweenCycle q hbot htop)
    let D := generatedFaceDomain V
    let _ : Fintype D :=
      ((Set.finite_Icc u v).prod (Set.finite_Icc (0 : ℤ) (n : ℤ))).subset
        (generatedFaceDomain_stripBetweenCycle_subset p.walk q.walk hbot htop
          (p.start_row.trans q.start_row.symm) (p.finish_row.trans q.finish_row.symm) hP hQ) |>.fintype
    ∀ (X : NonnegativeExactBoundary D) [Admissible X.data],
      X.B = generatedFaceBoundary V → (∀ x ∈ X.B, X.ξ x = z x.1) →
      (1 / 7776 : ℝ) ≤ (planarSignedUniformMeasure X.data).real
        (posCrossingEvent Set.univ {x | x.1 ∈ q.walk.support} {x | x.1 ∈ p.walk.support}
          (planarGraph D).Adj (fun (g : SignedHom X.data) x => g.1.1 x) (b + 2)) := by
  classical
  intro V D _ X _ hXB hX
  let U := stripRowPath hbot (p.start_row.trans q.start_row.symm)
  let W := stripRowPath htop (p.finish_row.trans q.finish_row.symm)
  let A : Set D := {x | x.1 ∈ U.support}
  let T : Set D := {x | x.1 ∈ W.support}
  let t := K - 4 - b
  have hAK (x : D) (hx : x ∈ X.B) : X.ξ x ≤ K := (hX x hx).trans_le (hz x.1)
  let Y := X.reflect K hAK
  let _ : Admissible Y.data := reflectAdmissible X K hAK hKe
  have hYB : Y.B = generatedFaceBoundary V := hXB
  have hYr (x : D) (hx : x ∈ Y.B) : Y.ξ x = K - z x.1 := by
    change K - X.ξ x = _
    rw [hX x hx]
  have hcases (x : D) (hx : x ∈ Y.B) :=
    stripBetween_boundary_cases p.walk q.walk hbot htop (p.start_row.trans q.start_row.symm)
      (p.finish_row.trans q.finish_row.symm) hγ x (hYB ▸ hx)
  have hside (x : D) (hx : x ∈ Y.B) (hr : x.1 ∉ stripBoundary n) : Y.ξ x ≤ 1 := by
    rw [hYr x hx]
    rcases hcases x hx with h | ⟨_, h⟩ | ⟨_, h⟩
    · rw [hzpath _ h, sub_sub_cancel]
      exact (flatFaceHeight_bounds x.1).2
    · exact (hr (Or.inl (h.trans p.start_row))).elim
    · exact (hr (Or.inr (h.trans p.finish_row))).elim
  have hYcap (x : D) (hx : x ∈ Y.B) : Y.ξ x ≤ K :=
    sub_le_self _ (X.nonneg x hx)
  have hconeY (x : D) (hx : x ∈ Y.B) (hr : x.1 ∈ stripBoundary n)
      (y : Lattice) (hy : y ∈ flatOffAlignedSlit n w) :
      Y.ξ x ≤ flatFaceHeight y + (|x.1.1 - y.1| + |x.1.2 - y.2|) := by
    rw [hYr x hx]
    rcases hcases x hx with h | ⟨h, hrow⟩ | ⟨h, hrow⟩
    · rw [hzpath _ h, sub_sub_cancel]
      have hs := (abs_le.mp (flatFaceHeight_abs_sub_le x.1 y)).2
      omega
    · exact bridgeHeight_reflected_le_cone_on_alignedSlit hKn
        (by simpa only [hX x hx] using X.nonneg x hx) hrow.symm
        (q.start_row.trans (p.start_row.symm.trans hrow.symm)) hr
        hp0.1 hq0.2 h hy
        (hcone _ _ (Or.inl p.walk.start_mem_support)) (hcone _ _ (Or.inr q.walk.start_mem_support))
    · exact bridgeHeight_reflected_le_cone_on_alignedSlit hKn
        (by simpa only [hX x hx] using X.nonneg x hx) hrow.symm
        (q.finish_row.trans (p.finish_row.symm.trans hrow.symm)) hr
        hp1.1 hq1.2 h hy
        (hcone _ _ (Or.inl p.walk.end_mem_support)) (hcone _ _ (Or.inr q.walk.end_mem_support))
  have hA (x : D) (hx : x ∈ A) : x.1.2 = 0 ∧ x.1.1 ∈ Set.Icc 0 w := by
    obtain ⟨he, hs⟩ := (mem_stripRowPath_support hbot (p.start_row.trans q.start_row.symm) x.1).mp hx
    exact ⟨hs.trans p.start_row, hp0.1.trans he.1, he.2.trans hq0.2⟩
  have hT (x : D) (hx : x ∈ T) : x.1.2 = (n : ℤ) ∧ x.1.1 ∈ Set.Icc 0 w := by
    obtain ⟨he, hs⟩ := (mem_stripRowPath_support htop (p.finish_row.trans q.finish_row.symm) x.1).mp hx
    exact ⟨hs.trans p.finish_row, hp1.1.trans he.1, he.2.trans hq1.2⟩
  have hD : D ⊆ stripRectangle u v n :=
    generatedFaceDomain_stripBetweenCycle_subset p.walk q.walk hbot htop
      (p.start_row.trans q.start_row.symm) (p.finish_row.trans q.finish_row.symm) hP hQ
  let H := posCrossingEvent Set.univ A T (planarGraph D).Adj
    (fun (g : SignedHom Y.data) x => g.1.1 x) (t + 2)
  let L : Set (SignedHom Y.data) := {g | Crossing Set.univ {x | x.1 ∈ q.walk.support}
      {x | x.1 ∈ p.walk.support} (planarGraph D).Adj (fun x => g.1.1 x ≤ t + 2)}
  have hH : (planarSignedUniformMeasure Y.data).real H ≤ 1 - 1 / 7776 :=
    generatedDomain_high_probability_le_alignedSlit hn huv hD hw hwidth hK hlevel Y hYB hside
      hYcap hconeY A T hA hT
  have hHL : Hᶜ ⊆ L := by
    intro g hg
    have hhigh : ¬ Crossing Set.univ A T (generatedFaceGraph V).Adj (fun x => t + 2 ≤ g.1.1 x) := by
      rintro ⟨path, hne, ha, hb, hP, hchain⟩
      exact hg ⟨path, hne, ha, hb, hP, hchain.imp (fun _ _ h => h.1)⟩
    obtain ⟨path, hne, ha, hb, hp, hchain⟩ :=
      stripBetween_low_bridge_of_no_high_crossing p.walk q.walk hbot htop
        (p.start_row.trans q.start_row.symm) (p.finish_row.trans q.finish_row.symm)
        (by rw [p.start_row, p.finish_row]; exact_mod_cast hn) hγ g.1.1 (t + 2)
        (fun _ _ h => g.1.2.1 h.1) hhigh
    exact ⟨path, hne, ha, hb, hp, hchain.imp (fun _ _ h => h.1)⟩
  have hL : (1 / 7776 : ℝ) ≤ (planarSignedUniformMeasure Y.data).real L := by
    have hh := measureReal_mono (μ := planarSignedUniformMeasure Y.data) hHL
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hh
    linarith
  have hEq := reflected_exactBoundary_measureReal X hKe hAK
    (fun h => Crossing Set.univ {x | x.1 ∈ q.walk.support} {x | x.1 ∈ p.walk.support}
      (planarGraph D).Adj (fun x => h x ≤ t + 2))
  have hlevels (h : SignedHom X.data) : (fun x : D => K - h.1.1 x ≤ t + 2) =
      fun x => b + 2 ≤ h.1.1 x := funext fun _ => propext (by dsimp only [t]; omega)
  change (planarSignedUniformMeasure Y.data).real L =
    (planarSignedUniformMeasure X.data).real {h | Crossing Set.univ {x | x.1 ∈ q.walk.support}
      {x | x.1 ∈ p.walk.support} (planarGraph D).Adj (fun x => K - h.1.1 x ≤ t + 2)} at hEq
  rw [hEq] at hL
  simpa only [hlevels, posCrossingEvent] using hL

end SquareIce.RaySpinka.DCKMOBoundaryPushing
