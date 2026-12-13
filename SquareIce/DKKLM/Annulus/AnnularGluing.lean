import SquareIce.DKKLM.Circuit.ExteriorCircuit
import SquareIce.DKKLM.Annulus.CircuitTail
import SquareIce.DKKLM.Plane.EvenSpinAssociation

set_option autoImplicit false
set_option warningAsError true

/-!
# Circuits in annuli of ratio five quarters

We use same-sign circuits in doubled squares centred along the perimeter
of an intermediate square. Their interiors cut every odd path from the
centre to the exterior. We use the conditional circuit estimate and the
conditional FKG inequality of Duminil-Copin, Kozlowski, Lammers and
Manolescu, arXiv:2603.06268v1, Corollary 16.6 and Theorem 17.1(v)–(vi).
-/

open MeasureTheory Set
open scoped BigOperators ENNReal
open SquareIce InfiniteVolume TorusLimit TorusLimit.DKKLMExteriorCircuit

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior

open Client Entropy M7

private def perimeterCentre (x : ℝ × ℝ) (a : ℝ) (i : Bool × Bool × Fin 65) : ℝ × ℝ :=
  let side := if i.2.1 then 32 * a else -(32 * a)
  let along := (i.2.2.val : ℝ) * a - 32 * a
  if i.1 then (x.1 + side, x.2 + along) else (x.1 + along, x.2 + side)

private theorem dist_perimeterCentre (x : ℝ × ℝ) {a : ℝ} (ha : 0 ≤ a)
    (i : Bool × Bool × Fin 65) : dist (perimeterCentre x a i) x = 32 * a := by
  obtain ⟨s, t, i⟩ := i
  have hi : (i.val : ℝ) ≤ 64 := by exact_mod_cast (show i.val ≤ 64 by omega)
  have hia : (i.val : ℝ) * a ≤ 64 * a := mul_le_mul_of_nonneg_right hi ha
  have h0 : 0 ≤ (i.val : ℝ) * a := by positivity
  have halong : |(i.val : ℝ) * a - 32 * a| ≤ 32 * a :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hside : 0 ≤ 32 * a := by positivity
  cases s <;> cases t <;>
    simp [perimeterCentre, Prod.dist_eq, abs_of_nonneg ha, max_eq_left halong, max_eq_right halong]

private theorem exists_meshPoint {a u : ℝ} (ha : 0 < a) (hu : |u| ≤ 32 * a) :
    ∃ i : Fin 65, |u - ((i.val : ℝ) * a - 32 * a)| ≤ a := by
  let v := (u + 32 * a) / a
  have hv₀ : 0 ≤ v := div_nonneg (by linarith [(abs_le.mp hu).1]) ha.le
  have hv₁ : v ≤ 64 := (div_le_iff₀ ha).mpr (by linarith [(abs_le.mp hu).2])
  have hl : 0 ≤ ⌊v⌋ := Int.floor_nonneg.mpr hv₀
  have hh : ⌊v⌋ ≤ 64 := by exact_mod_cast (Int.floor_le v).trans hv₁
  let i : Fin 65 := ⟨⌊v⌋.toNat, by omega⟩
  have hi : (i.val : ℝ) = (⌊v⌋ : ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg hl
  refine ⟨i, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hf := (le_div_iff₀ ha).mp (Int.floor_le v)
    rw [hi]
    linarith
  · have hf := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one v)
    rw [hi]
    linarith

private theorem exists_perimeterCentre_of_dist (x z : ℝ × ℝ) {a : ℝ} (ha : 1 ≤ a)
    (hlo : 32 * a - 1 < dist z x) (hhi : dist z x ≤ 32 * a) :
    ∃ i : Bool × Bool × Fin 65, z ∈ Metric.closedBall (perimeterCentre x a i) a := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, lt_max_iff] at hlo
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hhi
  have htangent (y u : ℝ) (i : Fin 65) (h : |(y - u) - ((i.val : ℝ) * a - 32 * a)| ≤ a) :
      |y - (u + ((i.val : ℝ) * a - 32 * a))| ≤ a := by
    convert h using 2
    ring
  have hside (y u : ℝ) (hs : 32 * a - 1 < |y - u|) (ht : |y - u| ≤ 32 * a) :
      |y - (u + (if 0 ≤ y - u then 32 * a else -(32 * a)))| ≤ a := by
    by_cases h : 0 ≤ y - u
    · rw [if_pos h]
      rw [abs_of_nonneg h] at hs ht
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [if_neg h]
      rw [abs_of_neg (lt_of_not_ge h)] at hs ht
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases hlo with hx | hy
  · obtain ⟨i, hi⟩ := exists_meshPoint (show 0 < a by linarith) hhi.2
    refine ⟨(true, decide (0 ≤ z.1 - x.1), i), ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
    simpa only [perimeterCentre, Bool.true_eq, if_true, decide_eq_true_eq] using
      And.intro (hside _ _ hx hhi.1) (htangent _ _ i hi)
  · obtain ⟨i, hi⟩ := exists_meshPoint (show 0 < a by linarith) hhi.1
    refine ⟨(false, decide (0 ≤ z.2 - x.2), i), ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
    simpa only [perimeterCentre, Bool.false_eq_true, if_false, decide_eq_true_eq] using
      And.intro (htangent _ _ i hi) (hside _ _ hy hhi.2)

private theorem planeAnnularCircuitEvent_of_perimeterCentre
    (x : ℝ × ℝ) {r : ℝ} (hr : 128 ≤ r) (κ : ℤ) :
    let a := 9 * r / 256
    {ω | ∀ i, ω ∈ planeAnnularCircuitEvent (perimeterCentre x a i) a (2 * a) κ} ⊆
      planeAnnularCircuitEvent x r (5 / 4 * r) κ := by
  dsimp only
  intro ω hω
  let a := 9 * r / 256
  change ∀ i, ω ∈ planeAnnularCircuitEvent (perimeterCentre x a i) a (2 * a) κ at hω
  have ha : 4 ≤ a := by dsimp [a]; linarith
  refine exists_signedAgreementCircuit_of_annulus_cover (b := 32 * a)
    (by linarith) (by linarith) (by dsimp [a]; linarith) (by linarith)
    (perimeterCentre x a) hω ?_ ?_
  · intro i z hz
    have hd := dist_perimeterCentre x (show 0 ≤ a by linarith) i
    have hzi : dist z (perimeterCentre x a i) ≤ 2 * a := by
      simpa only [Prod.dist_eq, Real.dist_eq] using hz.2
    have hupper := dist_triangle z (perimeterCentre x a i) x
    have hlower := dist_triangle (perimeterCentre x a i) z x
    rw [dist_comm (perimeterCentre x a i) z] at hlower
    change r < squareDistance x z ∧ squareDistance x z ≤ 5 / 4 * r
    rw [squareDistance_eq_dist]
    dsimp [a] at *
    exact ⟨by linarith, by linarith⟩
  · intro z hlo hhi
    exact exists_perimeterCentre_of_dist x (Pick.toReal z) (by linarith) hlo hhi

private theorem planeAnnularCircuitEvent_mono_sign {x : ℝ × ℝ} {r R : ℝ} {κ : ℤ}
    {s t : PlaneSpinState}
    (h : ∀ z ∈ annulusEvenFaces x r R, evenSpin (planeHeight s) z = κ →
      evenSpin (planeHeight t) z = κ) (hs : s ∈ planeAnnularCircuitEvent x r R κ) :
    t ∈ planeAnnularCircuitEvent x r R κ := by
  obtain ⟨γ, C, hC, hx⟩ := hs
  have hs' : ∀ z ∈ γ, EvenFace z ∧ evenSpin (planeHeight t) z = κ := by
    intro z hz
    obtain ⟨he, hv⟩ := List.forall_iff_forall_mem.mp C.path.1 z hz
    have hzA := hC (toReal_mem_agreementCircuitPolygon_boundary_of_mem C hz)
    change r < squareDistance x (Pick.toReal z) ∧ squareDistance x (Pick.toReal z) ≤ R at hzA
    rw [squareDistance_eq_dist] at hzA
    exact ⟨he, h z ((mem_annulusEvenFaces _ _ _ _).mpr ⟨he, hzA.1.le, hzA.2⟩) hv⟩
  have D : SignedAgreementCircuit (planeHeight t) κ γ := by
    refine ⟨⟨List.forall_iff_forall_mem.mpr hs', ?_⟩, C.2.1, C.2.2.1, C.2.2.2⟩
    exact C.path.2.imp_of_mem_imp (fun u v hu hv huv =>
      ⟨huv.1, (hs' u hu).1, (hs' u hu).2.trans (hs' v hv).2.symm⟩)
  exact ⟨γ, D, hC, hx⟩

private theorem pow_mul_le_measureReal_inter_biInter {ι : Type*} {E : Set PlaneSpinState}
    (μ : Measure PlaneSpinState) [IsFiniteMeasure μ] {δ : ℝ} (hδ : 0 ≤ δ)
    (A : ι → Set PlaneSpinState) (s : Finset ι)
    (hA : ∀ i, δ * μ.real E ≤ μ.real (E ∩ A i))
    (hfkg : ∀ i (t : Finset ι), μ.real (E ∩ A i) * μ.real (E ∩ {ω | ∀ j ∈ t, ω ∈ A j}) ≤
      μ.real E * μ.real (E ∩ (A i ∩ {ω | ∀ j ∈ t, ω ∈ A j}))) :
    δ ^ s.card * μ.real E ≤ μ.real (E ∩ {ω | ∀ j ∈ s, ω ∈ A j}) := by
  classical
  rcases eq_or_lt_of_le (show 0 ≤ μ.real E from measureReal_nonneg) with hzero | hpos
  · simp only [← hzero, mul_zero, measureReal_nonneg]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ]
    have heq : {ω | ∀ j ∈ insert i t, ω ∈ A j} =
        A i ∩ {ω | ∀ j ∈ t, ω ∈ A j} := by ext; simp
    rw [heq]
    apply le_of_mul_le_mul_left _ hpos
    calc
      μ.real E * (δ ^ t.card * δ * μ.real E) =
          (δ * μ.real E) * (δ ^ t.card * μ.real E) := by ring
      _ ≤ μ.real (E ∩ A i) * μ.real (E ∩ {ω | ∀ j ∈ t, ω ∈ A j}) :=
        mul_le_mul (hA i) ih (by positivity) measureReal_nonneg
      _ ≤ _ := hfkg i t

/-- The exterior-conditional estimate on doubled annuli and FKG under a
finite exterior spin observation bound the circuit probability in the
annulus of ratio five quarters. The 260 local circuits use the same sign.
The extension to arbitrary exterior events is by finite-cylinder approximation. -/
theorem measure_planeAnnularCircuitEvent_lower_of_doubling
    (H : RectangularTorusLimitInput) (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hcircuits : ∀ (y : ℝ × ℝ) (a : ℝ), 4 ≤ a → ∀ κ : ℤ, (κ = 1 ∨ κ = -1) →
      ∀ (F : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces y 0 (2 * a))] F →
        δ * (planeSpinLaw H.law : Measure PlaneSpinState).real F ≤
          (planeSpinLaw H.law : Measure PlaneSpinState).real (F ∩ planeAnnularCircuitEvent y a (2 * a) κ))
    (x : ℝ × ℝ) {r : ℝ} (hr : 128 ≤ r) (κ : ℤ) (hκ : κ = 1 ∨ κ = -1)
    {E : Set PlaneSpinState}
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 (5 / 4 * r))] E) :
    let μ : Measure PlaneSpinState := planeSpinLaw H.law
    δ ^ (260 : ℕ) * μ.real E ≤ μ.real (E ∩ planeAnnularCircuitEvent x r (5 / 4 * r) κ) := by
  classical
  let μ : Measure PlaneSpinState := planeSpinLaw H.law
  let a := 9 * r / 256
  let S := annulusEvenFaces x 0 (5 / 4 * r)
  let T := planeAnnularCircuitEvent x r (5 / 4 * r) κ
  let A (i : Bool × Bool × Fin 65) := planeAnnularCircuitEvent (perimeterCentre x a i) a (2 * a) κ
  have ha : 4 ≤ a := by dsimp [a]; linarith
  have hclopen := fun i => isClopen_planeAnnularCircuitEvent (perimeterCentre x a i) a (2 * a) κ
  have hS (i : Bool × Bool × Fin 65) :
      annulusEvenFaces (perimeterCentre x a i) 0 (2 * a) ⊆ S := by
    intro z hz
    obtain ⟨hzE, _, hzD⟩ := (mem_annulusEvenFaces _ _ _ _).mp hz
    refine (mem_annulusEvenFaces _ _ _ _).mpr ⟨hzE, dist_nonneg, ?_⟩
    have hd := dist_perimeterCentre x (show 0 ≤ a by linarith) i
    have ht := dist_triangle (Pick.toReal z) (perimeterCentre x a i) x
    change dist (Pick.toReal z) (perimeterCentre x a i) ≤ 2 * a at hzD
    change dist (Pick.toReal z) x ≤ 5 / 4 * r
    dsimp [a] at hd hzD ht
    linarith
  have hmono (i : Bool × Bool × Fin 65) (s t : PlaneSpinState)
      (h : ∀ z ∈ S, planeSpin s z = decide (κ = 1) → planeSpin t z = decide (κ = 1))
      (hs : s ∈ A i) : t ∈ A i := by
    apply planeAnnularCircuitEvent_mono_sign _ hs
    intro z hz hsκ
    obtain ⟨hzE, _, hzD⟩ := (mem_annulusEvenFaces _ _ _ _).mp hz
    have hzS := hS i ((mem_annulusEvenFaces _ _ _ _).mpr ⟨hzE, dist_nonneg, hzD⟩)
    have hp := h z hzS
    rw [evenSpin_eq_if_planeSpin] at hsκ ⊢
    rcases hκ with rfl | rfl <;> cases hsz : planeSpin s z <;> cases htz : planeSpin t z <;>
      simp_all
  have hclopenInter (t : Finset (Bool × Bool × Fin 65)) :
      IsClopen {ω | ∀ j ∈ t, ω ∈ A j} := by
    rw [show {ω | ∀ j ∈ t, ω ∈ A j} = ⋂ j ∈ t, A j by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter]]
    exact isClopen_biInter_finset (fun j _ => hclopen j)
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  apply mul_measureReal_exterior_le_inter_of_cylinders μ S
    (measurableSet_planeAnnularCircuitEvent _ _ _ _) (by positivity)
    (pow_le_one₀ hδ.le hδ₁) _ hB
  intro I F
  let C (ξ : I → Bool) : Set PlaneSpinState := exteriorEvenSpinField S ⁻¹' cylinder I {ξ}
  have hC (ξ : I → Bool) : MeasurableSet[annulusExteriorSigma S] (C ξ) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨_, MeasurableSet.cylinder _ MeasurableSet.of_discrete, rfl⟩
  have hCa (ξ : I → Bool) : MeasurableSet (C ξ) :=
    measurable_exteriorEvenSpinField S (MeasurableSet.cylinder _ MeasurableSet.of_discrete)
  let J : Finset Lattice := I.image Subtype.val
  let e : I ≃ J := Equiv.ofBijective
    (fun z : I => ⟨z.1.1, Finset.mem_image_of_mem _ z.2⟩)
    ⟨by
      intro v w h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : J => z.1) h, by
      intro z
      obtain ⟨v, hv, hvz⟩ := Finset.mem_image.mp z.2
      exact ⟨⟨v, hv⟩, Subtype.ext hvz⟩⟩
  have hJ (z : Lattice) (hz : z ∈ J) : EvenFace z := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
    exact v.2.1
  have hpinned (ξ : I → Bool) : C ξ = planePatternCell J (ξ ∘ e.symm) := by
    ext ω
    change I.restrict (exteriorEvenSpinField S ω) = ξ ↔ finitePlaneObservation J ω = ξ ∘ e.symm
    rw [funext_iff, funext_iff]
    constructor
    · intro h z
      have hz := h (e.symm z)
      have he := congrArg Subtype.val (e.apply_symm_apply z)
      change (e.symm z).1.1 = z.1 at he
      simpa only [finitePlaneObservation, Function.comp_apply, Finset.restrict, exteriorEvenSpinField,
        he] using hz
    · intro h z
      change planeSpin ω z.1.1 = ξ z
      have he : (e z).1 = z.1.1 := rfl
      simpa only [finitePlaneObservation, Function.comp_apply, Equiv.symm_apply_apply, he] using h (e z)
  have hfkg (ξ : I → Bool) (i : Bool × Bool × Fin 65) (t : Finset (Bool × Bool × Fin 65)) :
      μ.real (C ξ ∩ A i) * μ.real (C ξ ∩ {ω | ∀ j ∈ t, ω ∈ A j}) ≤
        μ.real (C ξ) * μ.real (C ξ ∩ (A i ∩ {ω | ∀ j ∈ t, ω ∈ A j})) := by
    rw [hpinned ξ]
    exact planeSpinLaw_evenSpin_association H U J S hJ
      (fun z hz => (mem_annulusEvenFaces _ _ _ _).mp hz |>.1) (ξ ∘ e.symm) (decide (κ = 1))
      (hclopen i) (hclopenInter t) (hmono i)
      (fun s t h hs j hj => hmono j s t h (hs j hj))
  have hatom (ξ : I → Bool) : δ ^ (260 : ℕ) * μ.real (C ξ) ≤ μ.real (C ξ ∩ T) := by
    have hprod := pow_mul_le_measureReal_inter_biInter μ hδ.le A Finset.univ
      (fun i => hcircuits _ a ha κ hκ _ (annulusExteriorSigma_antitone (hS i) _ (hC ξ)))
      (hfkg ξ)
    have hsubset : {ω | ∀ j ∈ (Finset.univ : Finset (Bool × Bool × Fin 65)), ω ∈ A j} ⊆ T := by
      simpa only [Finset.mem_univ, true_implies] using planeAnnularCircuitEvent_of_perimeterCentre x hr κ
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hprod
    exact hprod.trans (measureReal_mono (μ := μ) (inter_subset_inter_right (C ξ) hsubset))
  let f := F.toFinite.toFinset
  have hu : exteriorEvenSpinField S ⁻¹' cylinder I F = ⋃ ξ ∈ f, C ξ := by
    ext ω
    simp [C, f, cylinder]
  have hdis : PairwiseDisjoint (↑f) C := by
    intro ξ _ ζ _ hne
    apply disjoint_left.mpr
    intro ω hω hω'
    apply hne
    have h1 := show (I.restrict (exteriorEvenSpinField S ω)) = ξ by simpa [C, cylinder] using hω
    have h2 := show (I.restrict (exteriorEvenSpinField S ω)) = ζ by simpa [C, cylinder] using hω'
    exact h1.symm.trans h2
  have hdis' : PairwiseDisjoint (↑f) (fun ξ => C ξ ∩ T) :=
    fun i hi j hj hij => (hdis hi hj hij).mono inter_subset_left inter_subset_left
  rw [hu]
  simp_rw [iUnion_inter]
  rw [measureReal_biUnion_finset hdis (fun ξ _ => hCa ξ),
    measureReal_biUnion_finset hdis' (fun ξ _ => (hCa ξ).inter
      (measurableSet_planeAnnularCircuitEvent _ _ _ _)), Finset.mul_sum]
  exact Finset.sum_le_sum fun ξ _ => hatom ξ

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
