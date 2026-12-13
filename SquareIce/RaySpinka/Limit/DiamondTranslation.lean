import SquareIce.RaySpinka.Limit.DiamondLimit
import SquareIce.RaySpinka.Estimates.Proposition41
import SquareIce.RaySpinka.Estimates.AnnulusComparison

/-!
# Translation of the finite diamond laws

For an odd translation we find a surrounding boundary at height $3$ or
$-3$ before translating. After translating, this is an even boundary of
colour zero. The uniform law inside it is compared with the same
centred-diamond limit.
-/

set_option warningAsError true
set_option autoImplicit false

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open SquareIce InfiniteVolume TorusLimit.M7
open FiniteAlternating (FiniteSimplyConnected VertexConnected)
open FiniteHeight FiniteColoringModel EvenDomainPadding MaximalEvenDomain
open ProtectedHistoryTranslation
open Coupling SelectedZero DiagonalLoop
open MaximalDomainSelectionFibre ExactAbsoluteObservation
open FiniteNativeLawBridge
open SecondLargeDomain (expect_bind_fintype probability_map_preimage probability_eq_toMeasure_real)
open SecondLargeDomain.Client (pmfProbabilityMeasure pmfProbabilityMeasure_map)
open HistoryLimit

noncomputable section

/-- We fill the component of the upper level set attached to the inner
domain. Its boundary has the exact separating level. -/
private theorem exists_level_boundary_between
    {D E : Finset Lattice} (hD : FiniteSimplyConnected D)
    (hE : VertexConnected (E : Set Lattice)) (hED : E ⊆ D)
    {h : Lattice → ℤ} (hstep : ∀ v ∈ D, ∀ w ∈ D, ColoringAdjacent v w → |h v - h w| = 1)
    {L : ℤ} (hout : ∀ v ∈ bd D, h v < L) (hin : ∀ v ∈ bd E, L ≤ h v) :
    ∃ F, E ⊆ F ∧ F ⊆ D ∧ FiniteSimplyConnected F ∧ ∀ v ∈ bd F, h v = L := by
  classical
  obtain ⟨o, ho⟩ := hE.1
  obtain ⟨a, ha⟩ := hD.complement.1
  let S : Set Lattice := {v | v ∈ D ∧ (v ∈ E ∨ L ≤ h v)}
  let U := D.filter fun v => Reach S o v
  have hSD : (E : Set Lattice) ⊆ S := fun _ hv => ⟨hED hv, Or.inl hv⟩
  have hEU : E ⊆ U := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hED hv, ?_⟩
    have hp := hE.2 o ho v hv
    induction hp with
    | refl => exact .refl
    | tail _ e ih => exact (ih e.2.1).tail ⟨e.1, hSD e.2.1, hSD e.2.2⟩
  have hUD : U ⊆ D := fun _ hv => (Finset.mem_filter.mp hv).1
  have hreach {v : Lattice} (p : Reach S o v) : Reach (U : Set Lattice) o v := by
    induction p with
    | refl => exact .refl
    | tail p e ih =>
      exact ih.tail ⟨e.1, Finset.mem_filter.mpr ⟨e.2.1.1, p⟩,
        Finset.mem_filter.mpr ⟨e.2.2.1, p.tail e⟩⟩
  have hU : VertexConnected (U : Set Lattice) := by
    refine ⟨⟨o, hEU ho⟩, ?_⟩
    intro v hv w hw
    exact (DiamondConnectivity.vertexReach_symm (hreach (Finset.mem_filter.mp hv).2)).trans
      (hreach (Finset.mem_filter.mp hw).2)
  refine ⟨fill D U a, hEU.trans (subset_fill hUD a), fill_subset D U a,
    simplyConnected_fill hUD hD hU ha, ?_⟩
  intro v hv
  obtain ⟨hvU, w, hwU, hadj⟩ := mem_bd_iff.mp (bd_fill_subset hUD hD.complement ha hv)
  have hp := (Finset.mem_filter.mp hvU).2
  have hvS : v ∈ S := by
    cases hp with
    | refl => exact hSD ho
    | tail _ e => exact e.2.2
  have hvL : L ≤ h v := by
    rcases hvS.2 with hvE | hvL
    · exact hin v (mem_bd_iff.mpr ⟨hvE, w, fun hw => hwU (hEU hw), hadj⟩)
    · exact hvL
  have hwD : w ∈ D := by
    by_contra hw
    exact (not_lt_of_ge hvL) (hout v (mem_bd_iff.mpr ⟨hUD hvU, w, hw, hadj⟩))
  have hwL : h w < L := by
    by_contra hn
    have hwS : w ∈ S := ⟨hwD, Or.inr (le_of_not_gt hn)⟩
    exact hwU (Finset.mem_filter.mpr ⟨hwD, hp.tail ⟨hadj, hvS, hwS⟩⟩)
  have hu := hstep v (hUD hvU) w hwD hadj
  rw [abs_of_nonneg (by omega)] at hu
  omega

private theorem exists_odd_zero_color_boundary {D E : Finset Lattice} (hD : FiniteSimplyConnected D)
    (heD : EvenBoundary D) (x : Height01 D) {L : ℤ}
    (hE : Admissible D 0 (fun v => extendHeight D x v = L) E) (hL : 4 ≤ |L|) :
    ∃ F H, E ⊆ F ∧ F ⊆ D ∧ FiniteSimplyConnected F ∧
      (H = 3 ∨ H = -3) ∧ ∀ v ∈ bd F, ¬ EvenVertex v ∧ extendHeight D x v = H := by
  let h := extendHeight D x
  have hstep v (hv : v ∈ D) w (hw : w ∈ D) (hadj : ColoringAdjacent v w) :
      |h v - h w| = 1 := by
    simpa only [h, extendHeight, dif_pos hv, dif_pos hw] using x.2.1 ⟨v, hv⟩ ⟨w, hw⟩ hadj
  have hout v (hv : v ∈ bd D) : h v = 0 := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    change extendHeight D x w = 0
    rw [extendHeight, dif_pos w.2]
    exact height_boundary_zero heD x w hw
  have hboundary (F : Finset Lattice) (H : ℤ) (hFD : F ⊆ D) (hH : H = 3 ∨ H = -3)
      (hf : ∀ v ∈ bd F, h v = H) : ∀ v ∈ bd F, ¬ EvenVertex v ∧ h v = H := by
    intro v hv
    refine ⟨?_, hf v hv⟩
    intro he
    have hvD := hFD (bd_subset F hv)
    have hh := (CommonDomainObservation.planarOfHeight01 x).2.2 ⟨v, hvD⟩ he
    change Even (x.1 ⟨v, hvD⟩) at hh
    have hval := hf v hv
    simp only [h, extendHeight, dif_pos hvD] at hval
    rw [hval, Int.even_iff] at hh
    rcases hH with hH | hH <;> omega
  by_cases hpos : 0 ≤ L
  · rw [abs_of_nonneg hpos] at hL
    obtain ⟨F, hEF, hFD, hF, hf⟩ := exists_level_boundary_between hD hE.2.2.1.domain hE.1 hstep
      (L := 3) (fun v hv => by rw [hout v hv]; decide)
      (fun v hv => by
        have hval : h v = L := (hE.2.2.2 v hv).2
        omega)
    exact ⟨F, 3, hEF, hFD, hF, Or.inl rfl, hboundary F 3 hFD (Or.inl rfl) hf⟩
  · rw [abs_of_neg (lt_of_not_ge hpos)] at hL
    have hneg v (hv : v ∈ D) w (hw : w ∈ D) (hadj : ColoringAdjacent v w) :
        |(-h v) - (-h w)| = 1 := by
      rw [show -h v - -h w = h w - h v by ring, abs_sub_comm]
      exact hstep v hv w hw hadj
    obtain ⟨F, hEF, hFD, hF, hf⟩ := exists_level_boundary_between hD hE.2.2.1.domain hE.1 hneg
      (L := 3) (fun v hv => by rw [hout v hv]; decide)
      (fun v hv => by
        have hval : h v = L := (hE.2.2.2 v hv).2
        omega)
    exact ⟨F, -3, hEF, hFD, hF, Or.inr rfl,
      hboundary F (-3) hFD (Or.inr rfl) (fun v hv => by have := hf v hv; omega)⟩

/-- Under a uniform even-boundary height law, the probability of finding
no surrounding boundary of height at least four in absolute value can
be made small by increasing the outer radius. -/
private theorem exists_large_boundary_probability_bound (hs : OneAnnulusEstimate)
    (q : ℕ) (hq : 200 ≤ 2 ^ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℕ, ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D → vertexBox 0 (2 ^ (q + u)) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D)) {x |
        ¬ ∃ E L, Admissible D 0 (fun v => extendHeight D x v = L) E ∧
          vertexBox 0 (2 ^ q) ⊆ E ∧ 4 ≤ |L|} ≤ ε := by
  obtain ⟨C, c, _, hc, hAnnulus⟩ := proposition41 hs
  have hpower : Tendsto (fun m : ℕ => 1 / (2 ^ m : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
  obtain ⟨m, hm⟩ := (hpower.eventually (gt_mem_nhds (half_pos hε))).exists
  have hgrowth : Tendsto (fun u : ℕ => c * (u : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hdecay : Tendsto (fun u : ℕ => C * Real.exp (-(c * (u : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hgrowth)).const_mul C
  obtain ⟨u, hu, hcount, hdec⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((hgrowth.eventually (eventually_ge_atTop ((2 * m + 1 : ℕ) : ℝ))).and
      (hdecay.eventually (gt_mem_nhds (half_pos hε))))).exists
  refine ⟨u, ?_⟩
  intro D _ _ hD hEven hbox
  have hcount' : 2 * m + 2 ≤ ⌊c * (u : ℝ)⌋₊ + 1 :=
    Nat.succ_le_succ (Nat.le_floor hcount)
  refine (probability_no_large_boundary_le q u m).trans ?_
  have htail := (hAnnulus D hD hEven (2 ^ q) u hq hu).2
    (by simpa only [pow_add, mul_comm ((2 : ℕ) ^ q)] using hbox)
  rw [mul_comm ((2 : ℕ) ^ u), ← pow_add] at htail
  have hin (x : Height01 D)
      (hx : CountAtLeast (Contained (2 ^ q) (2 ^ (q + u))) x (⌊c * (u : ℝ)⌋₊ + 1) D 0) :
      InAnnulus q u (2 * m + 1) x :=
    inAnnulus_of_nested hD hEven hbox
      (nestedBoundaries_of_loops hD (CountAtLeast.mono hx hcount' (fun _ h => h)))
  have hsub : {x : Height01 D | ¬ InAnnulus q u (2 * m + 1) x} ⊆
      {x | ¬ CountAtLeast (Contained (2 ^ q) (2 ^ (q + u))) x (⌊c * (u : ℝ)⌋₊ + 1) D 0} :=
    fun x hx h => hx (hin x h)
  have hm' := (probability_mono hsub).trans htail
  rw [show -c * (u : ℝ) = -(c * (u : ℝ)) by ring] at hm'
  exact (add_le_add hm' hm.le).trans ((add_le_add hdec.le le_rfl).trans (le_of_eq (add_halves ε)))

private theorem exists_even_zero_color_domain_of_odd_translate {D E : Finset Lattice}
    (hD : FiniteSimplyConnected D) (heD : EvenBoundary D) (x : Height01 D) {L : ℤ}
    (hE : Admissible D 0 (fun v => extendHeight D x v = L) E) (hL : 4 ≤ |L|)
    (z : Lattice) (hz : ¬ EvenVertex z) {t : ℕ}
    (hcover : smallSourceDomain t ⊆ translateDomain z E) :
    ∃ F, smallSourceDomain t ⊆ F ∧
      Admissible (translateDomain z D) 0
        (fun v => extendAlternatingColor (translateDomain z D)
          (translatedColoringEquiv z D 0 1 (heightToColor D x)) v = 0) F := by
  obtain ⟨G, H, hEG, hGD, hG, hH, hbd⟩ := exists_odd_zero_color_boundary hD heD x hE hL
  have hsub : translateDomain z G ⊆ translateDomain z D := fun v hv =>
    (mem_translateDomain z D v).mpr (hGD ((mem_translateDomain z G v).mp hv))
  have hinc : smallSourceDomain t ⊆ translateDomain z G := fun v hv =>
    (mem_translateDomain z G v).mpr (hEG ((mem_translateDomain z E v).mp (hcover hv)))
  refine ⟨translateDomain z G, hinc, hsub, hinc ?_,
    FiniteGeometry.finiteSimplyConnected_translateDomain z G hG, ?_⟩
  · simp only [smallSourceDomain, mem_diamond_iff_latticeRadius, latticeRadius,
      Prod.fst_zero, Prod.snd_zero, Int.natAbs_zero, Nat.zero_add, Nat.zero_le]
  intro v hv
  have hvG := bd_subset _ hv
  have hv' : (⟨v, hvG⟩ : translateDomain z G) ∈ internalBoundary (translateDomain z G) := by
    obtain ⟨_, u, hu, hadj⟩ := mem_bd_iff.mp hv
    exact boundary_of_adjacent_outside hvG hu hadj
  have hvG' := (mem_translateDomain z G v).mp hvG
  have hval := hbd (v + z) (Finset.mem_image.mpr
    ⟨⟨v + z, hvG'⟩, (mem_internalBoundary_translateDomain z G hvG).mpr hv', rfl⟩)
  refine ⟨?_, ?_⟩
  · simp only [EvenVertex, Int.even_iff, Prod.fst_add, Prod.snd_add] at hz hval ⊢
    have := hval.1
    omega
  · have hvD := hsub hvG
    have hvD' := hGD hvG'
    have hc := hval.2
    rw [extendHeight, dif_pos hvD'] at hc
    change extendAlternatingColor (translateDomain z D)
      (translatedColoringEquiv z D 0 1 (heightToColor D x)) v = 0
    simp only [extendAlternatingColor, dif_pos hvD]
    change (x.1 ⟨v + z, hvD'⟩ : ZMod 3) = 0
    rw [hc]
    rcases hH with rfl | rfl <;> decide

section Exterior

variable {D E : Finset Lattice} {i j : ZMod 3} {a : Lattice}

private def zeroColorDomain (hD : FiniteSimplyConnected D) (ha : a ∉ D)
    (c : Coloring (squareLatticeModel D i j)) : Option (Finset Lattice) :=
  largestActual hD ha 0 (fun _ => True) (fun v => extendAlternatingColor D c v = 0)

private def colorRecord (hD : FiniteSimplyConnected D) (ha : a ∉ D)
    (c : Coloring (squareLatticeModel D i j)) : Option (Finset Lattice) × (D → ZMod 3) :=
  match zeroColorDomain hD ha c with
  | none => (none, c.1)
  | some E => (some E, fun v => if v.1 ∉ E ∨ v.1 ∈ bd E then c.1 v else 0)

private theorem colorRecord_eq_iff (hD : FiniteSimplyConnected D) (ha : a ∉ D)
    {c x : Coloring (squareLatticeModel D i j)} (hE : zeroColorDomain hD ha c = some E) :
    colorRecord hD ha x = colorRecord hD ha c ↔
      ∀ v : D, v.1 ∉ E ∨ v.1 ∈ bd E → x.1 v = c.1 v := by
  constructor
  · intro h v hv
    have hs : zeroColorDomain hD ha x = some E := by
      have hh := congrArg Prod.fst h
      unfold colorRecord at hh
      rw [hE] at hh
      cases hsel : zeroColorDomain hD ha x with
      | none => simp [hsel] at hh
      | some F => simpa [hsel] using hh
    unfold colorRecord at h
    rw [hs, hE] at h
    simpa only [if_pos hv] using congrFun (congrArg Prod.snd h) v
  · intro h
    have hs : zeroColorDomain hD ha x = some E := by
      apply largestActual_stable hD ha hE
      intro v hv
      by_cases hmem : v ∈ D
      · simp only [extendAlternatingColor, dif_pos hmem, h ⟨v, hmem⟩ hv]
      · simp only [extendAlternatingColor, dif_neg hmem]
    unfold colorRecord
    rw [hs, hE]
    apply Prod.ext
    · rfl
    · funext v
      by_cases hv : v.1 ∉ E ∨ v.1 ∈ bd E
      · exact (if_pos hv).trans ((h v hv).trans (if_pos hv).symm)
      · exact (if_neg hv).trans (if_neg hv).symm

/-- Once the largest even zero-colour boundary is recorded, its strict
interior ranges over all proper colourings with that boundary. -/
private def colorRecordFibreEquiv (hD : FiniteSimplyConnected D) (ha : a ∉ D)
    (c : Coloring (squareLatticeModel D i j)) (hE : zeroColorDomain hD ha c = some E) :
    Coloring (squareLatticeModel E 0 1) ≃
      {x : Coloring (squareLatticeModel D i j) // colorRecord hD ha x = colorRecord hD ha c} := by
  have hdata := (largestActual_some hD ha hE).1
  have hED : E ⊆ D := hdata.1
  have hbd (v : E) (hv : v ∈ internalBoundary E) : EvenVertex v.1 ∧ c.1 ⟨v.1, hED v.2⟩ = 0 := by
    have hh := hdata.2.2.2 v.1 (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    exact ⟨hh.1, by simpa only [extendAlternatingColor, dif_pos (hED v.2)] using hh.2.2⟩
  have hzero (k : Coloring (squareLatticeModel E 0 1)) (v : E)
      (hv : v ∈ internalBoundary E) : k.1 v = 0 := by
    have hk := k.2.2 v hv
    change k.1 v = alternatingColor 0 1 v.1 at hk
    simpa only [alternatingColor, if_pos (hbd v hv).1] using hk
  let value (k : Coloring (squareLatticeModel E 0 1)) (v : D) : ZMod 3 :=
    if hv : v.1 ∈ E then k.1 ⟨v.1, hv⟩ else c.1 v
  have hret (k : Coloring (squareLatticeModel E 0 1)) (v : D)
      (hv : v.1 ∉ E ∨ v.1 ∈ bd E) : value k v = c.1 v := by
    rcases hv with hv | hv
    · exact dif_neg hv
    · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hv
      have hm : v.1 ∈ E := hwe ▸ w.2
      have hb : (⟨v.1, hm⟩ : E) ∈ internalBoundary E := by
        rwa [show (⟨v.1, hm⟩ : E) = w from Subtype.ext hwe.symm]
      exact (dif_pos hm).trans ((hzero k _ hb).trans (hbd _ hb).2.symm)
  let splice (k : Coloring (squareLatticeModel E 0 1)) : Coloring (squareLatticeModel D i j) :=
    ⟨value k, by
      constructor
      · intro v w hvw
        by_cases hv : v.1 ∈ E <;> by_cases hw : w.1 ∈ E
        · simpa only [value, dif_pos hv, dif_pos hw] using k.2.1 ⟨v.1, hv⟩ ⟨w.1, hw⟩ hvw
        · rw [hret k v (Or.inr (mem_bd_iff.mpr ⟨hv, w.1, hw, hvw⟩)), hret k w (Or.inl hw)]
          exact c.2.1 v w hvw
        · rw [hret k v (Or.inl hv),
            hret k w (Or.inr (mem_bd_iff.mpr ⟨hw, v.1, hv, coloringAdjacent_symm hvw⟩))]
          exact c.2.1 v w hvw
        · rw [hret k v (Or.inl hv), hret k w (Or.inl hw)]
          exact c.2.1 v w hvw
      · intro v hv
        have hmem : v.1 ∈ bd D := Finset.mem_image.mpr ⟨v, hv, rfl⟩
        exact (hret k v (query_preserves_interior hED hmem)).trans (c.2.2 v hv)⟩
  let restrict (x : {x : Coloring (squareLatticeModel D i j) //
      colorRecord hD ha x = colorRecord hD ha c}) : Coloring (squareLatticeModel E 0 1) :=
    ⟨fun v => x.1.1 ⟨v.1, hED v.2⟩, by
      constructor
      · intro v w hvw
        exact x.1.2.1 ⟨v.1, hED v.2⟩ ⟨w.1, hED w.2⟩ hvw
      · intro v hv
        have he := (hbd v hv).1
        change x.1.1 ⟨v.1, hED v.2⟩ = alternatingColor 0 1 v.1
        rw [alternatingColor, if_pos he]
        exact ((colorRecord_eq_iff hD ha hE).mp x.2 _
          (Or.inr (Finset.mem_image.mpr ⟨v, hv, rfl⟩))).trans (hbd v hv).2⟩
  refine ⟨fun k => ⟨splice k, (colorRecord_eq_iff hD ha hE).mpr (hret k)⟩, restrict, ?_, ?_⟩
  · intro k
    apply Subtype.ext
    funext v
    exact dif_pos v.2
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    funext v
    by_cases hv : v.1 ∈ E
    · exact dif_pos hv
    · exact (dif_neg hv).trans (((colorRecord_eq_iff hD ha hE).mp x.2 v (Or.inl hv)).symm)

end Exterior

private theorem probability_cylinder_eq
    {D : Finset Lattice} {i j : ZMod 3} (hij : i ≠ j)
    (I : Finset Lattice) (F : Set (I → ZMod 3)) :
    probability (squareLatticeUniformLaw D hij)
        {c | extendAlternatingColor D c ∈ cylinder I F} =
      (((extendedAlternatingColoringProbability D hij).map measurable_subtype_coe.aemeasurable :
        Measure (Lattice → ZMod 3))).real (cylinder I F) := by
  let _ : MeasurableSpace (Coloring (squareLatticeModel D i j)) := ⊤
  let _ : MeasurableSingletonClass (Coloring (squareLatticeModel D i j)) := ⟨fun _ => trivial⟩
  have hext : Measurable (extendAlternatingColor D :
      Coloring (squareLatticeModel D i j) → Lattice → ZMod 3) := measurable_of_finite _
  have hF : MeasurableSet (cylinder (ι := Lattice) (α := fun _ => ZMod 3) I F) :=
    MeasurableSet.of_discrete.preimage (Finset.measurable_restrict I)
  have hmap : (extendedAlternatingColoringProbability D hij).map measurable_subtype_coe.aemeasurable =
      pmfProbabilityMeasure ((squareLatticeUniformLaw D hij).map (extendAlternatingColor D)) := by
    change (pmfProbabilityMeasure (extendedAlternatingColoringLaw D hij)).map
      measurable_subtype_coe.aemeasurable = _
    rw [← pmfProbabilityMeasure_map _ _ measurable_subtype_coe,
      extendedAlternatingColoringLaw, PMF.map_comp]
    rfl
  rw [hmap]
  change _ = ((squareLatticeUniformLaw D hij).map (extendAlternatingColor D)).toMeasure.real
    (cylinder I F)
  rw [← PMF.toMeasure_map _ _ hext, map_measureReal_apply hext hF]
  exact probability_eq_toMeasure_real _ (hext hF)

/-- A uniform fibre comparison controls the original probability, with an
extra error bounded by the probability of the discarded records. -/
private theorem probability_dist_le_of_posterior {X A : Type*} [Fintype X] [Nonempty X]
    (obs : X → A) (S B : Set X) {p ε : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hε : 0 ≤ ε)
    (hclose : ∀ x, x ∉ B → dist (probability (uniformPosterior obs (obs x)) S) p ≤ ε) :
    dist (probability (PMF.uniformOfFintype X) S) p ≤ ε + probability (PMF.uniformOfFintype X) B := by
  classical
  let P : PMF X := PMF.uniformOfFintype X
  let Q (x : X) := uniformPosterior obs (obs x)
  have hP : P.bind Q = P := by
    simpa only [P, Q, PMF.bind_map, Function.comp_def] using bind_uniformPosterior obs
  have hprob (k : PMF X) (T : Set X) :
      probability k T = expect k (fun x => if x ∈ T then 1 else 0) := by
    unfold probability expect
    exact Finset.sum_congr rfl (fun x _ => by by_cases hx : x ∈ T <;> simp [hx])
  have hsum : (∑ x, (P x).toReal) = 1 := by
    simpa only [probability, Set.indicator_univ] using probability_univ P
  have havg : probability P S = ∑ x, (P x).toReal * probability (Q x) S := by
    simp_rw [hprob _ S]
    conv_lhs => rw [← hP]
    exact expect_bind_fintype P Q _
  have hdiff : probability P S - p = ∑ x, (P x).toReal * (probability (Q x) S - p) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, havg]
  have hpoint (x) : |probability (Q x) S - p| ≤ ε + if x ∈ B then 1 else 0 := by
    by_cases hx : x ∈ B
    · rw [if_pos hx, abs_le]
      constructor <;> linarith only [hp₀, hp₁, hε,
        probability_nonneg (Q x) S, probability_le_one (Q x) S]
    · simpa only [Q, Real.dist_eq, if_neg hx, add_zero] using hclose x hx
  rw [Real.dist_eq, hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, (P x).toReal * (ε + if x ∈ B then 1 else 0) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hpoint x) ENNReal.toReal_nonneg
    _ = ε + probability P B := by
      rw [hprob, expect]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]

private theorem posterior_cylinder_eq
    {D E : Finset Lattice} {i j : ZMod 3} {a : Lattice}
    [Nonempty (Coloring (squareLatticeModel D i j))]
    (hD : FiniteSimplyConnected D) (ha : a ∉ D)
    (c : Coloring (squareLatticeModel D i j)) (hsel : zeroColorDomain hD ha c = some E)
    (I : Finset Lattice) (F : Set (I → ZMod 3)) (hI : I ⊆ E) :
    probability (uniformPosterior (colorRecord (i := i) (j := j) hD ha) (colorRecord hD ha c))
        {x | extendAlternatingColor D x ∈ cylinder I F} =
      (HistoryLimit.rawLargeLaw E : Measure (Lattice → ZMod 3)).real (cylinder I F) := by
  classical
  have h01 : (0 : ZMod 3) ≠ 1 := zero_ne_one
  let _ := squareLatticeColoringNonempty E h01
  let e := colorRecordFibreEquiv hD ha c hsel
  have hmap : uniformPosterior (colorRecord (i := i) (j := j) hD ha) (colorRecord hD ha c) =
      (squareLatticeUniformLaw E h01).map (fun k => (e k).1) := by
    have hp := SearchExteriorPosterior.map_posterior_of_equiv (colorRecord hD ha) c id e
    simpa only [PMF.map_id, id_eq, squareLatticeUniformLaw] using hp
  have hraw := congrArg (fun ν : ProbabilityMeasure ProperColoring =>
    (ν.map measurable_subtype_coe.aemeasurable : Measure (Lattice → ZMod 3)).real (cylinder I F))
    (extendedAlternatingColoringProbability_zero_one E)
  have hsrc : probability (squareLatticeUniformLaw E h01)
      {k | extendAlternatingColor E k ∈ cylinder I F} =
      (rawLargeLaw E : Measure (Lattice → ZMod 3)).real (cylinder I F) :=
    (probability_cylinder_eq h01 I F).trans hraw
  rw [hmap, probability_map_preimage, ← hsrc]
  congr 1
  ext k
  change (I.restrict (extendAlternatingColor D (e k).1) ∈ F) ↔
    (I.restrict (extendAlternatingColor E k) ∈ F)
  have hres : I.restrict (extendAlternatingColor D (e k).1) =
      I.restrict (extendAlternatingColor E k) := by
    funext v
    have hvE := hI v.2
    have hED := (largestActual_some hD ha hsel).1.1
    simp only [Finset.restrict, extendAlternatingColor, dif_pos hvE, dif_pos (hED hvE)]
    change (if hv : v.1 ∈ E then k.1 ⟨v.1, hv⟩ else c.1 ⟨v.1, hED hvE⟩) = k.1 ⟨v.1, hvE⟩
    rw [dif_pos hvE]
  rw [hres]

/-- An odd translation has the same limit as the centred diamond laws.
We compare its conditional interior law on an even colour-zero boundary
with the centred law on a common observation box. -/
theorem measurePreserving_oddTranslate_diamond_limit
    (hs : OneAnnulusEstimate) {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop (𝓝 μ))
    {C₀ : ℕ} {C c b : ℝ} (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c)
    (hb : 0 < b) (hb₁ : b < 1)
    (hexplore : ∀ (t : ℕ) (D : Finset Lattice), FiniteSimplyConnected D → EvenBoundary D →
      smallSourceDomain t ⊆ D → ∃ N, Nonempty (RaySpinkaExploration D t N C₀ C c b))
    (z : Lattice) (hz : ¬ EvenVertex z) :
    MeasurePreserving (nativeColorTranslate z) (μ : Measure ProperColoring) μ := by
  classical
  obtain ⟨α, A, hα, hA, hbound⟩ :=
    exists_evenDomain_cylinder_bound hμ hC₀ hC hc hb hb₁ hexplore
  apply measurePreserving_of_translated_diamond_cylinders hμ z
  intro I F ε hε
  obtain ⟨r, hr, hI⟩ := exists_positive_vertexBox_cover 0 I
  obtain ⟨t, ht, hrate⟩ := ((eventually_ge_atTop (128 * (C₀ * r))).and
    ((tendsto_protectedRate (P := A) hα r).eventually (gt_mem_nhds (half_pos hε)))).exists
  have hboxSmall : vertexBox 0 r ⊆ smallSourceDomain t := by
    rw [smallSourceDomain, vertexBox_subset_diamond_iff]
    have hrt : r ≤ C₀ * r := by simpa only [one_mul] using Nat.mul_le_mul_right r hC₀
    omega
  obtain ⟨k, _, hcover⟩ := exists_positive_vertexBox_cover 0 ((smallSourceDomain t).image (· + z))
  let q := k + 8
  have hq : 200 ≤ (2 : ℕ) ^ q :=
    (by decide : 200 ≤ (2 : ℕ) ^ 8).trans (Nat.pow_le_pow_right (by decide) (by dsimp [q]; omega))
  have hkq : k ≤ (2 : ℕ) ^ q :=
    (Nat.le_add_right k 8).trans Nat.lt_two_pow_self.le
  obtain ⟨u, hlarge⟩ := exists_large_boundary_probability_bound hs q hq (half_pos hε)
  filter_upwards [eventually_ge_atTop (2 ^ (q + u))] with n hn
  let D := largeSourceDomain 0 n
  let D' := translateDomain z D
  have hD : FiniteSimplyConnected D := TwoSearchCoupling.diamond_simplyConnected _
  have heD : EvenBoundary D := TwoSearchCoupling.diamond_even _
  have hD' := FiniteGeometry.finiteSimplyConnected_translateDomain z D hD
  obtain ⟨a, ha⟩ := hD.complement.1
  change a ∉ D at ha
  have ha' : a - z ∉ D' := by simpa only [D', mem_translateDomain, sub_add_cancel] using ha
  let _ := height01Fintype D a ha
  let _ := NestedSearch.height_nonempty D
  have hExt : ExteriorConnected D := fun v w hv hw => hD.complement.2 v hv w hw
  let i := translatedEvenColor z 0 1
  let j := translatedOddColor z 0 1
  have hij : i ≠ j := translatedEvenColor_ne_translatedOddColor (by decide) z
  let _ := squareLatticeColoringNonempty D' hij
  let e := (heightColorEquiv D hExt a ha).trans (translatedColoringEquiv z D 0 1)
  let S : Set (Coloring (squareLatticeModel D' i j)) :=
    {x | extendAlternatingColor D' x ∈ cylinder I F}
  let B : Set (Coloring (squareLatticeModel D' i j)) :=
    {x | ¬ ∃ E, zeroColorDomain hD' ha' x = some E ∧ smallSourceDomain t ⊆ E}
  have hB : probability (PMF.uniformOfFintype (Coloring (squareLatticeModel D' i j))) B ≤ ε / 2 := by
    rw [← map_uniform_equiv e, probability_map_preimage]
    refine (probability_mono ?_).trans (hlarge D hD heD ?_)
    · intro x hx
      rintro ⟨E, L, hE, hbig, hL⟩
      have hinc : smallSourceDomain t ⊆ translateDomain z E := by
        intro v hv
        refine (mem_translateDomain z E v).mpr (hbig ?_)
        exact vertexBox_subset_vertexBox 0 hkq
          (hcover (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
      obtain ⟨G, hG, hAdm⟩ := exists_even_zero_color_domain_of_odd_translate hD heD x hE hL z hz hinc
      have hAdm' : Admissible D' 0 (fun v => True ∧ extendAlternatingColor D' (e x) v = 0) G :=
        ⟨hAdm.1, hAdm.2.1, hAdm.2.2.1, fun v hv =>
          ⟨(hAdm.2.2.2 v hv).1, trivial, (hAdm.2.2.2 v hv).2⟩⟩
      apply hx
      cases hsel : zeroColorDomain hD' ha' (e x) with
      | none =>
        exact ((largestPossible_none_iff hD' ha' 0 _ _ D').mp hsel
          ⟨G, actual_compatible D' hAdm'⟩).elim
      | some J =>
        exact ⟨J, rfl, hG.trans ((largestActual_some hD' ha' hsel).2 G hAdm')⟩
    · change vertexBox 0 (2 ^ (q + u)) ⊆ diamond (2 * (0 + n + 2))
      rw [vertexBox_subset_diamond_iff]
      omega
  rw [extendedColoringProbability_map_nativeColorTranslate, ← probability_cylinder_eq hij I F]
  refine (probability_dist_le_of_posterior (colorRecord hD' ha') S B
    (ε := A * ((r : ℝ) / t) ^ α) measureReal_nonneg measureReal_le_one (by positivity) ?_).trans ?_
  · intro x hx
    have hx' : ∃ E, zeroColorDomain hD' ha' x = some E ∧ smallSourceDomain t ⊆ E :=
      not_not.mp hx
    obtain ⟨E, hsel, hE⟩ := hx'
    have data := (largestActual_some hD' ha' hsel).1
    have evenE : EvenBoundary E := fun v hv =>
      (data.2.2.2 v.1 (Finset.mem_image.mpr ⟨v, hv, rfl⟩)).1
    rw [posterior_cylinder_eq hD' ha' x hsel I F (hI.trans (hboxSmall.trans hE))]
    exact hbound I F hr hI ht E data.2.2.1 evenE hE
  · exact (add_le_add hrate.le hB).trans (le_of_eq (add_halves ε))

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
