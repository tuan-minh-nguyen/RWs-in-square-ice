import SquareIce.Probability.DCKMOSlitWitnessComparison

/-!
# Conditional slit estimate on a realised trace

We combine the three finite-domain comparisons with the spatial Markov
identity for the four witnesses and the selected crossing paths. The
ambient high event is bounded by its restriction between the two low
paths. This is the estimate of DCKMO (3.8) on the observed trace
(DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Filter MeasureTheory Set SimpleGraph Topology
open scoped ENNReal Function
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinkaPlanarFKG SquareIce.DCKMOQuadParity SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing.SlitCrossingFamilies

variable {n : ℕ} {L R : ClippedStripCrossing n}

private theorem stripRestriction_eq_extension {V : Set Lattice}
    (hDS : generatedFaceDomain V ⊆ stripFaces n) (f : stripFaces n → ℤ)
    (x : generatedFaceDomain V) :
    restrictToSubset hDS f x = stripHeightExtension f x.1 := by
  simp only [stripHeightExtension, dif_pos (hDS x.2)]
  rfl

private def stripRestriction_planarHeight {V : Set Lattice} {ref : stripFaces n → ℤ}
    (hDS : generatedFaceDomain V ⊆ stripFaces n) (f : StripHeights ref) :
    PlanarHeight (generatedFaceDomain V) := by
  refine ⟨restrictToSubset hDS f.1, fun _ _ h => f.2.1 h, ?_⟩
  intro x hx
  have hp : restrictToSubset hDS f.1 x % 2 = (x.1.1 + x.1.2) % 2 := f.2.2.1 (Set.inclusion hDS x)
  exact Int.even_iff.mpr (hp.trans (Int.even_iff.mp hx))

/-- A high strip crossing between the two specified intervals. -/
def stripHighSlitCrossing {ref : stripFaces n → ℤ} (I J : Set ℤ) (t : ℤ) :
    Set (StripHeights ref) :=
  {g | ∃ a b : Lattice, ∃ w : latticeGraph.Walk a b,
    a.2 = 0 ∧ a.1 ∈ I ∧ b.2 = (n : ℤ) ∧ b.1 ∈ J ∧
    ∀ x ∈ w.support, 0 ≤ x.2 ∧ x.2 ≤ (n : ℤ) ∧ t ≤ stripHeightExtension g.1 x}

/-- The one-half estimate for the high slit crossing on a realised
trace and the selected crossings. We retain the simultaneous
observation of the four witnesses in the probability on both sides. -/
theorem strip_high_probability_on_trace_le_half {M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    (A : SlitCrossingFamilies L R) {l r k : ℤ} (hlr : l < r) (hn : 1 < n) (hk : 44 ≤ k)
    (I J I' J' : Set ℤ) (p : latticeGraph.Walk (r, 0) (r, (n : ℤ)))
    (q : latticeGraph.Walk (-l, 0) (-l, (n : ℤ)))
    (h₀ : L.start.1 < R.start.1) (h₁ : L.finish.1 ≤ R.finish.1)
    (hLR : L.walk.support.Disjoint R.walk.support)
    {V : Set Lattice} (hV : V = latticeCycleInterior (L.betweenCycle R h₀.le h₁))
    (hp : V ⊆ latticeCycleInterior (p.append (stripRightClosingArc r n)))
    (hq : verticalPrimalReflection 0 ⁻¹' V ⊆ latticeCycleInterior (q.append (stripRightClosingArc (-l) n)))
    {u v : ℤ} (hD : generatedFaceDomain V ⊆ stripRectangle u v n)
    (f : StripHeights ref)
    (hfL : L.heightsIn (stripHeightExtension f.1) (Set.Iic (k / 4)))
    (hfR : R.heightsIn (stripHeightExtension f.1) (Set.Iic (k / 4)))
    (hfA : A.occurs (k / 4) ((3 * k + 3) / 4) (stripHeightExtension f.1))
    (hcap : ∀ x : stripFaces n, x.1 ∈ stripBoundary n → ref x ≤ k)
    (I₀ J₀ : Set ℤ) (hI₀ : ∀ i ∈ I₀, L.start.1 < i ∧ i < R.start.1)
    (hgeometry : A.HasExcursionBounds) :
    let hDS := hD.trans (stripRectangle_subset_stripFaces u v n)
    let ξ := restrictToSubset hDS f.1
    let μ : Measure (StripHeights ref) := ν
    let Obs := A.traceObservation (ref := ref) (lo := k / 4) (hi := (3 * k + 3) / 4) I J I' J' p q hDS ξ
    let High := stripHighSlitCrossing (ref := ref) I₀ J₀ ((3 * k + 3) / 4)
    μ.real (Obs ∩ High) ≤ (1 / 2 : ℝ) * μ.real Obs := by
  classical
  subst V
  intro hDS ξ μ Obs High
  let V := latticeCycleInterior (L.betweenCycle R h₀.le h₁)
  let D := generatedFaceDomain V
  let _ : Fintype D :=
    (((Set.finite_Icc u v).prod (Set.finite_Icc (0 : ℤ) n)).subset hD).fintype
  let C := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
    (generatedFaceBoundary V) ξ
  let _ : Finite C := (finite_nonempty_generatedFaceTrace_of_stripHeight hbound hD f).1
  let _ : Nonempty C := (finite_nonempty_generatedFaceTrace_of_stripHeight hbound hD f).2
  let P (g : D → ℤ) :=
    Crossing Set.univ {x : D | x.1.2 = 0 ∧ x.1.1 ∈ I₀} {x : D | x.1.2 = (n : ℤ) ∧ x.1.1 ∈ J₀}
      (planarGraph D).Adj (fun x => (3 * k + 3) / 4 ≤ g x)
  let g := stripRestriction_planarHeight hDS f
  let _ : Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
    (generatedFaceBoundary V) g.1) := inferInstanceAs (Finite C)
  let _ : Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
    (generatedFaceBoundary V) g.1) := inferInstanceAs (Nonempty C)
  have hlt : k / 4 < (3 * k + 3) / 4 := by omega
  have hcycle : (L.betweenCycle R h₀.le h₁).IsCycle := L.betweenCycle_isCycle (by omega) h₀ h₁ hLR
  have hcapD (x : D) (hx : x ∈ generatedFaceBoundary V) : g.1 x ≤ k := by
    have hrow (hy : x.1 ∈ stripBoundary n) : g.1 x ≤ k :=
      (f.2.2.2 (Set.inclusion hDS x) hy).trans_le (hcap (Set.inclusion hDS x) hy)
    let γ := L.betweenCycle R h₀.le h₁
    let _ : Fintype (latticeCycleInterior γ) := (latticeCycleInterior_finite γ).fintype
    have hs := (mem_generatedFaceBoundary_latticeCycleInterior_iff γ hcycle x).mp hx
    change x.1 ∈ (stripBetweenCycle L.walk R.walk h₀.le h₁
      (L.start_row.trans R.start_row.symm) (L.finish_row.trans R.finish_row.symm)).support at hs
    simp only [stripBetweenCycle, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hs
    rcases hs with (h | h) | h | h
    · exact (stripRestriction_eq_extension hDS f.1 x).trans_le ((hfL x.1 h).trans (by omega))
    · exact hrow (.inr (((mem_stripRowPath_support h₁ (L.finish_row.trans R.finish_row.symm) x.1).mp h).2.trans
        L.finish_row))
    · exact (stripRestriction_eq_extension hDS f.1 x).trans_le ((hfR x.1 h).trans (by omega))
    · exact hrow (.inl (((mem_stripRowPath_support h₀.le (L.start_row.trans R.start_row.symm) x.1).mp h).2.trans
        L.start_row))
  have hprob : finiteUniformMass (fun h : C => P h.1) ≤ 1 / 2 :=
    A.trace_high_probability_le_half hn h₀ h₁ hLR hk hfL hfR hfA (V := V) rfl g
      (stripRestriction_eq_extension hDS f.1) hcapD I₀ J₀ hI₀ hgeometry
  have he : μ.real (Obs ∩ {h | P (restrictToSubset hDS h.1)}) =
      finiteUniformMass (fun h : C => P h.1) * μ.real Obs :=
    A.spatialMarkov_with_extrema href hpar hbound hφ hν hlr hn hlt I J I' J' p q
      h₀.le h₁ hcycle (V := V) rfl hp hq hD f P
  have hsub : Obs ∩ High ⊆ Obs ∩ {g | P (restrictToSubset hDS g.1)} := by
    intro g hg
    obtain ⟨a, b, w, ha, hai, hb, hbj, hw⟩ := hg.2
    have hgL := hg.1.2.2.1
    have hgR := hg.1.2.2.2.1
    have hcross := ClippedStripCrossing.crossing_between_of_avoiding (by omega) h₀.le h₁ w ha hb
      ⟨(hI₀ a.1 hai).1, (hI₀ a.1 hai).2.le⟩ (fun x hx => ⟨(hw x hx).1, (hw x hx).2.1⟩)
      (fun x hx hL => (not_le_of_gt hlt) ((hw x hx).2.2.trans (hgL x hL)))
      (fun x hx hR => (not_le_of_gt hlt) ((hw x hx).2.2.trans (hgR x hR)))
      I₀ J₀ hai hbj (fun x => (3 * k + 3) / 4 ≤ stripHeightExtension g.1 x)
      (fun x hx => (hw x hx).2.2)
    have hh : (fun x : D => (3 * k + 3) / 4 ≤ stripHeightExtension g.1 x.1) =
        fun x : D => (3 * k + 3) / 4 ≤ restrictToSubset hDS g.1 x := by
      funext x
      rw [stripRestriction_eq_extension]
    change Crossing Set.univ {x : D | x.1.2 = 0 ∧ x.1.1 ∈ I₀}
      {x : D | x.1.2 = (n : ℤ) ∧ x.1.1 ∈ J₀} (planarGraph D).Adj _ at hcross
    rw [hh] at hcross
    exact ⟨hg.1, hcross⟩
  exact (measureReal_mono hsub).trans (he.trans_le (mul_le_mul_of_nonneg_right hprob measureReal_nonneg))

/-- The half-probability estimate passes from the observed traces to
their union. Only the observed events need to be measurable. -/
theorem strip_high_probability_le_half_of_trace_partition
    {Ω T : Type*} [MeasurableSpace Ω] [Countable T]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (Obs : T → Set Ω) (High : Set Ω)
    (hObs : ∀ i, MeasurableSet (Obs i)) (hdisj : Pairwise (Disjoint on Obs))
    (hhalf : ∀ i, μ.real (Obs i ∩ High) ≤ (1 / 2 : ℝ) * μ.real (Obs i)) :
    μ.real ((⋃ i, Obs i) ∩ High) ≤ (1 / 2 : ℝ) * μ.real (⋃ i, Obs i) := by
  have hf (i : T) : μ (Obs i ∩ High) ≤ ENNReal.ofReal (1 / 2) * μ (Obs i) := by
    have h := ENNReal.ofReal_le_ofReal (hhalf i)
    change ENNReal.ofReal ((μ (Obs i ∩ High)).toReal) ≤
      ENNReal.ofReal ((1 / 2) * (μ (Obs i)).toReal) at h
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_toReal (measure_ne_top μ _)] at h
    exact h
  have hm : μ ((⋃ i, Obs i) ∩ High) ≤ ENNReal.ofReal (1 / 2) * μ (⋃ i, Obs i) := by
    rw [iUnion_inter, measure_iUnion hdisj hObs]
    calc
      μ (⋃ i, Obs i ∩ High) ≤ ∑' i, μ (Obs i ∩ High) := measure_iUnion_le _
      _ ≤ ∑' i, ENNReal.ofReal (1 / 2) * μ (Obs i) := ENNReal.tsum_le_tsum hf
      _ = ENNReal.ofReal (1 / 2) * ∑' i, μ (Obs i) := ENNReal.tsum_mul_left
  have hfin : ENNReal.ofReal (1 / 2) * μ (⋃ i, Obs i) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)
  have h := ENNReal.toReal_mono hfin hm
  simpa only [measureReal_def, ENNReal.toReal_ofReal_mul _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] using h

/-- Averaging over the realised traces removes the trace restriction
for fixed selected crossings and the same four witnesses. -/
theorem strip_high_probability_given_selected_crossings_le_half {M : ℕ}
    {ref : stripFaces n → ℤ} (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights ref)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability href hpar hbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    (A : SlitCrossingFamilies L R) {l r k : ℤ} (hlr : l < r) (hn : 1 < n) (hk : 44 ≤ k)
    (I J I' J' : Set ℤ) (p : latticeGraph.Walk (r, 0) (r, (n : ℤ)))
    (q : latticeGraph.Walk (-l, 0) (-l, (n : ℤ)))
    (h₀ : L.start.1 < R.start.1) (h₁ : L.finish.1 ≤ R.finish.1)
    (hLR : L.walk.support.Disjoint R.walk.support)
    {V : Set Lattice} (hV : V = latticeCycleInterior (L.betweenCycle R h₀.le h₁))
    (hp : V ⊆ latticeCycleInterior (p.append (stripRightClosingArc r n)))
    (hq : verticalPrimalReflection 0 ⁻¹' V ⊆ latticeCycleInterior (q.append (stripRightClosingArc (-l) n)))
    {u v : ℤ} (hD : generatedFaceDomain V ⊆ stripRectangle u v n)
    (hcap : ∀ x : stripFaces n, x.1 ∈ stripBoundary n → ref x ≤ k)
    (I₀ J₀ : Set ℤ) (hI₀ : ∀ i ∈ I₀, L.start.1 < i ∧ i < R.start.1)
    (hgeometry : A.HasExcursionBounds) :
    let hDS := hD.trans (stripRectangle_subset_stripFaces u v n)
    let μ : Measure (StripHeights ref) := ν
    let Obs := {g : StripHeights ref | g ∈ A.traceObservation (lo := k / 4) (hi := (3 * k + 3) / 4)
      I J I' J' p q hDS (restrictToSubset hDS g.1)}
    μ.real (Obs ∩ stripHighSlitCrossing I₀ J₀ ((3 * k + 3) / 4)) ≤ (1 / 2 : ℝ) * μ.real Obs := by
  classical
  intro hDS μ Obs
  let Ω := StripHeights ref
  let B := generatedFaceBoundary V
  let D := generatedFaceDomain V
  let _ : Fintype D :=
    (((Set.finite_Icc u v).prod (Set.finite_Icc (0 : ℤ) n)).subset hD).fintype
  let _ : Finite B := Finite.of_injective (Subtype.val : B → D) Subtype.val_injective
  let _ : Fintype B := Fintype.ofFinite B
  let τ (g : Ω) (x : B) := restrictToSubset hDS g.1 x.1
  let T := Set.range τ
  let F (z : T) := z.2.choose
  have hF (z : T) : τ (F z) = z.1 := z.2.choose_spec
  let H := stripHighSlitCrossing (ref := ref) I₀ J₀ ((3 * k + 3) / 4)
  let O (g : Ω) : Set Ω := A.traceObservation (lo := k / 4) (hi := (3 * k + 3) / 4)
    I J I' J' p q hDS (restrictToSubset hDS g.1)
  have Oeq (g g' : Ω) (he : τ g = τ g') : O g = O g' := by
    ext x
    constructor
    · intro hx
      exact ⟨fun v hv => (hx.1 v hv).trans (congrFun he ⟨v, hv⟩), hx.2⟩
    · intro hx
      exact ⟨fun v hv => (hx.1 v hv).trans (congrFun he.symm ⟨v, hv⟩), hx.2⟩
  have htag (g f : Ω) (hg : g ∈ O f) : τ g = τ f := funext fun x => hg.1 x.1 x.2
  have hcover : (⋃ z : T, O (F z)) = Obs := by
    ext g
    constructor
    · intro hg
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hg
      change g ∈ O g
      exact Oeq (F z) g (htag g (F z) hz).symm ▸ hz
    · intro hg
      let z : T := ⟨τ g, Set.mem_range_self g⟩
      exact Set.mem_iUnion.mpr ⟨z, Oeq g (F z) (hF z).symm ▸ (show g ∈ O g from hg)⟩
  have hdisj : Pairwise (Disjoint on fun z : T => O (F z)) := by
    intro z z' hne
    change Disjoint (O (F z)) (O (F z'))
    rw [Set.disjoint_left]
    intro g hz hz'
    apply hne (Subtype.ext ?_)
    exact (hF z).symm.trans ((htag g (F z) hz).symm.trans ((htag g (F z') hz').trans (hF z')))
  have hmeas (z : T) : MeasurableSet (O (F z)) :=
    A.measurableSet_traceObservation I J I' J' p q hDS _
  have hhalf (z : T) : μ.real (O (F z) ∩ H) ≤ (1 / 2 : ℝ) * μ.real (O (F z)) := by
    by_cases hne : (O (F z)).Nonempty
    · obtain ⟨g, hg⟩ := hne
      rw [Oeq (F z) g (htag g (F z) hg).symm]
      exact A.strip_high_probability_on_trace_le_half href hpar hbound hφ hν hlr hn hk
        I J I' J' p q h₀ h₁ hLR hV hp hq hD g hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2 hcap I₀ J₀ hI₀ hgeometry
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
  have h := strip_high_probability_le_half_of_trace_partition μ (fun z : T => O (F z)) H hmeas hdisj hhalf
  rw [hcover] at h
  exact h

end SquareIce.RaySpinka.DCKMOBoundaryPushing.SlitCrossingFamilies
