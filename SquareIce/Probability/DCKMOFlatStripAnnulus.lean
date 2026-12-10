import SquareIce.Probability.DCKMOFlatStripCircuit
import SquareIce.Probability.DCKMOContinuousCycle

/-!
# The continuous annulus event under the flat square law

The four rectangle crossings give an ordinary circuit whose actual
face-centre trace encloses the inner square. We keep one unit of
margin in the radii for the passage from lattice face indices to the
real embedding.
-/

set_option autoImplicit false
set_option warningAsError true

open Filter MeasureTheory Topology SimpleGraph SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaPlanarFKG SquareIce.RaySpinka.SignedCrossingSign SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

/-- The high ordinary circuit event in the annulus centred at the
centre of the flat square. The real inner and outer radii are
`6n - 1` and `9n + 1`. -/
def stripSquareHighAnnulusCircuit {n : ℕ} (h : stripComparisonSquare n → ℤ) (t : ℤ) : Prop :=
  let o : Lattice := (9 * (n : ℤ), 12 * (n : ℤ))
  ∃ (u : (Set.univ : Set Lattice)) (p : (planarGraph (Set.univ : Set Lattice)).Walk u u),
    centredAnnulusCircuit (Pick.toReal o) (6 * (n : ℝ) - 1) (9 * (n : ℝ) + 1) p ∧
      ∀ v ∈ p.support, ∃ hv : v.1 ∈ stripComparisonSquare n, t ≤ h ⟨v.1, hv⟩

theorem stripSquareHighAnnulusCircuit_of_lattice {n : ℕ} (hn : 0 < n)
    {h : stripComparisonSquare n → ℤ} {t : ℤ} (hcycle : stripSquareHighCircuit h t) :
    stripSquareHighAnnulusCircuit h t := by
  obtain ⟨u, p, hp, ho, hbox⟩ := hcycle
  have hann := centredAnnulusCircuit_of_rayParity p hp ho
    (r := 6 * (n : ℤ)) (R := 9 * (n : ℤ)) (by omega) (fun v hv => (hbox v hv).1)
  refine ⟨⟨u, Set.mem_univ _⟩, latticeWalkOnFaces p, ?_, fun x hx => ?_⟩
  · simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hann
  · exact (hbox _ (mem_support_of_latticeWalkOnFaces p hx)).2

/-- Probability of the continuous annulus circuit under the flat
square law. -/
def flatStripSquareHighAnnulusProbability {n : ℕ} (hn : 0 < n) (t : ℤ) : ℝ :=
  let _ : Fintype (stripComparisonSquare n) := (Set.finite_Icc _ _ |>.prod (Set.finite_Icc _ _)).fintype
  let _ : Admissible (stripComparisonSquareBoundary n).data := flatExactStripBoundary_admissible (by omega)
  (planarSignedUniformMeasure (stripComparisonSquareBoundary n).data).real
    {g | stripSquareHighAnnulusCircuit g.1.1 t}

theorem flatStripSquareHighCircuitProbability_le_continuous {n : ℕ} (hn : 0 < n) (t : ℤ) :
    flatStripSquareHighCircuitProbability hn t ≤ flatStripSquareHighAnnulusProbability hn t := by
  unfold flatStripSquareHighCircuitProbability flatStripSquareHighAnnulusProbability
  exact measureReal_mono (fun _ => stripSquareHighAnnulusCircuit_of_lattice hn)

/-- A high crossing in the middle strip bounds the probability of the
continuous annulus event at even scales under the flat square law. -/
theorem flatStripSquareHighAnnulusProbability_ge_middleStrip {n : ℕ} (hne : Even (n : ℤ))
    {K : ℤ} (hKn : K ≤ (n : ℤ)) (hK : 186624 ≤ K) (hKe : Even K)
    {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    let p := μ.real (middleStripVerticalEvent (Set.Icc 0 (2 * ((n : ℤ) / 408))) (K - 1))
    let m := K / 15552 / 2
    let c := 2 * ((m + 3) / 2)
    ((1 / 8 : ℝ) * ((1 / 62208 : ℝ) * (p / 48012) ^ 4) ^ 4000) ^ 4 ≤
      flatStripSquareHighAnnulusProbability (by omega : 0 < n) (2 * m - 3 - c) := by
  intro μ p m c
  exact (flatStripSquareHighCircuitProbability_ge_middleStrip hne hKn hK hKe hφ hν).trans
    (flatStripSquareHighCircuitProbability_le_continuous (by omega : 0 < n) _)

/-- Increasing the prescribed circuit height decreases the event. -/
theorem flatStripSquareHighAnnulusProbability_antitone {n : ℕ} (hn : 0 < n) :
    Antitone (flatStripSquareHighAnnulusProbability hn) := by
  intro s t hst
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro _ ⟨u, p, hp, hvals⟩
  refine ⟨u, p, hp, fun x hx => ?_⟩
  obtain ⟨hdom, hhigh⟩ := hvals x hx
  exact ⟨hdom, hst.trans hhigh⟩

/-- A fixed vertical crossing level gives the height-102 annulus
estimate used in the subsequent circuit comparison. -/
theorem flatStripSquareHighAnnulusProbability_height102_ge_middleStrip {n : ℕ}
    (hne : Even (n : ℤ)) (hn : 3359232 ≤ (n : ℤ))
    {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    let p := μ.real (middleStripVerticalEvent (Set.Icc 0 (2 * ((n : ℤ) / 408))) 3359231)
    ((1 / 8 : ℝ) * ((1 / 62208 : ℝ) * (p / 48012) ^ 4) ^ 4000) ^ 4 ≤
      flatStripSquareHighAnnulusProbability (by omega : 0 < n) 102 := by
  intro μ p
  have h := flatStripSquareHighAnnulusProbability_ge_middleStrip hne hn (by norm_num)
    (show Even (3359232 : ℤ) from ⟨1679616, by norm_num⟩) hφ hν
  change ((1 / 8 : ℝ) * ((1 / 62208 : ℝ) * (p / 48012) ^ 4) ^ 4000) ^ 4 ≤
    flatStripSquareHighAnnulusProbability (by omega : 0 < n) 103 at h
  exact h.trans (flatStripSquareHighAnnulusProbability_antitone (by omega : 0 < n) (by norm_num))

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
