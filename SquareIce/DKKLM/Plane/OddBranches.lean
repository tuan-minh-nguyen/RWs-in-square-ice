import Mathlib.Logic.Equiv.Bool
import SquareIce.DKKLM.Plane.SpinOverwrite
import SquareIce.DKKLM.Plane.SpinRecurrence
import SquareIce.DKKLM.Spin.E8ArrowLimitClient
import SquareIce.TorusLimit.OddGraphStationaryBranches
import SquareIce.TorusLimit.OddComponentColoring

set_option autoImplicit false

/-!
# Checkerboard changes of the full-plane E8 even spins

Using finite energy, the prescribed checkerboard change preserves null
events of the even spins. We apply the finite connected separator count
to the resulting odd graph.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open SquareIce InfiniteVolume Components ComponentBandBridge Environment

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

open EnvironmentCompact Entropy M7

noncomputable section

private def centeredShift (r : ℤ) : Lattice := (-r, -r)

private def centeredSpinField (r : ℤ) (σ : {z : Lattice // EvenFace z} → Bool)
    (p : Lattice) : Bool :=
  σ ⟨evenDiagonalFace (centeredShift r + p), evenFace_evenDiagonalFace _⟩

private def centeredBranchEvent (r : ℤ) : Set ({z : Lattice // EvenFace z} → Bool) :=
  {σ | Nonempty (ThreeInfiniteBranches (checkerboardDualGraph (centeredSpinField r σ))
    (checkerboardDualRegion (2 * r) : Set Lattice))}

private lemma measurableSet_centeredBranchEvent (r : ℤ) :
    MeasurableSet (centeredBranchEvent r) :=
  measurableSet_threeInfiniteBranches _ (fun u v =>
    measurableSet_checkerboardDualGraph_adj (σ := centeredSpinField r) (fun p =>
      measurable_pi_apply (⟨evenDiagonalFace (centeredShift r + p),
        evenFace_evenDiagonalFace _⟩ : {z : Lattice // EvenFace z})) u v) _

private lemma checkerboardDualGraph_planeSpin_eq_arrowOddGraph (s : PlaneSpinState) :
    checkerboardDualGraph (fun p => planeSpin s (evenDiagonalFace p)) = arrowOddGraph s.1 := by
  rcases s with ⟨ω, g⟩
  have hzero : checkerboardDualGraph (fun p => planeSpin (ω, false) (evenDiagonalFace p)) =
      arrowOddGraph ω := by
    unfold arrowOddGraph
    congr 1
    funext p
    have he : PlaneExterior.planeHeight (ω, false) = normalizedHeight ω := by
      funext v
      change normalizedHeight ω v + twoGaugeOffset false = normalizedHeight ω v
      simp [twoGaugeOffset]
    simp only [planeSpin, he]
  cases g
  · exact hzero
  · have hflip : (fun p => planeSpin (ω, true) (evenDiagonalFace p)) =
        Bool.not ∘ (fun p => planeSpin (ω, false) (evenDiagonalFace p)) := by
      funext p
      exact planeSpin_planeGaugeFlip (ω, false) (evenDiagonalFace p)
    rw [hflip, checkerboardDualGraph_comp_of_injective _ Bool.not_injective]
    exact hzero

private lemma measure_centeredBranchEvent_eq_zero
    (H : RectangularTorusLimitInput) {P : ProbabilityMeasure PlaneSpinState}
    (hP : Measure.map Prod.fst (P : Measure PlaneSpinState) = (H.law : Measure Environment))
    (r : ℤ) :
    (P : Measure PlaneSpinState) (evenSpinField ⁻¹' centeredBranchEvent r) = 0 := by
  let K := checkerboardDualRegion (2 * r)
  let S := K.image (fun p => centeredShift r + p)
  let A := {ω | Nonempty (ThreeInfiniteBranches (arrowOddGraph ω) (S : Set Lattice))}
  have hA : MeasurableSet A :=
    measurableSet_threeInfiniteBranches _ measurableSet_arrowOddGraph_adj _
  have hstat := measurePreserving_translate_of_torus_cluster (φ := id)
    (by simpa only [Function.comp_id] using H.torus_tendsto)
  have hnull : (H.law : Measure Environment) A = 0 :=
    measure_arrowOddGraph_threeInfiniteBranches_eq_zero _ hstat S
  have hpre : evenSpinField ⁻¹' centeredBranchEvent r = Prod.fst ⁻¹' A := by
    ext s
    let f : Lattice → Bool := fun p => planeSpin s (evenDiagonalFace p)
    let e := checkerboardDualGraph_translateIso f (centeredShift r)
    have hb : Set.BijOn e (K : Set Lattice) (S : Set Lattice) := by
      change Set.BijOn (fun p => centeredShift r + p) (K : Set Lattice) (S : Set Lattice)
      rw [Finset.coe_image]
      exact (Equiv.addLeft (centeredShift r)).injective.bijOn_image
    change Nonempty (ThreeInfiniteBranches
      (checkerboardDualGraph (fun p => f (centeredShift r + p))) (K : Set Lattice)) ↔
      Nonempty (ThreeInfiniteBranches (arrowOddGraph s.1) (S : Set Lattice))
    rw [← checkerboardDualGraph_planeSpin_eq_arrowOddGraph s]
    exact ThreeInfiniteBranches.nonempty_iff_of_iso e hb
  rw [hpre, ← Measure.map_apply measurable_fst hA, hP]
  exact hnull

private def centeredOverwriteSupport (r : ℤ) : Finset Lattice :=
  (checkerboardSquare (2 * r)).image (fun p => evenDiagonalFace (centeredShift r + p))

private def centeredPattern (r : ℤ) (v : centeredOverwriteSupport r) : Bool :=
  decide (Even (v.1.1 + 2 * r))

private lemma centeredSpinField_overwriteEvenSpins (r : ℤ)
    (σ : {z : Lattice // EvenFace z} → Bool) :
    centeredSpinField r (overwriteEvenSpins (centeredOverwriteSupport r) (centeredPattern r) σ) =
      checkerboardOverwrite (2 * r) true (centeredSpinField r σ) := by
  funext p
  have hf : Function.Injective (fun p => evenDiagonalFace (centeredShift r + p)) :=
    evenDiagonalFace_injective.comp (Equiv.addLeft _).injective
  have he : evenDiagonalFace (centeredShift r + p) ∈ centeredOverwriteSupport r ↔
      p ∈ checkerboardSquare (2 * r) := by
    simp only [centeredOverwriteSupport, Finset.mem_image, hf.eq_iff, exists_eq_right]
  unfold centeredSpinField overwriteEvenSpins checkerboardOverwrite
  by_cases hp : p ∈ checkerboardSquare (2 * r)
  · rw [dif_pos (he.2 hp), if_pos hp]
    have hval : (evenDiagonalFace (centeredShift r + p)).1 + 2 * r = p.1 + p.2 := by
      simp only [evenDiagonalFace, centeredShift, Prod.fst_add, Prod.snd_add]
      omega
    simp [centeredPattern, hval]
  · rw [dif_neg (he.not.mpr hp), if_neg hp]

private lemma ae_no_centeredBranch_afterOverwrite
    (H : RectangularTorusLimitInput)
    {P : ProbabilityMeasure PlaneSpinState}
    (hmap : Measure.map Prod.fst (P : Measure PlaneSpinState) = (H.law : Measure Environment))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hP : Tendsto (e8Sequence ∘ φ) atTop (𝓝 P))
    (r : ℤ) :
    ∀ᵐ s ∂(P : Measure PlaneSpinState), ¬ Nonempty (ThreeInfiniteBranches
      (checkerboardDualGraph (checkerboardOverwrite (2 * r) true
        (centeredSpinField r (evenSpinField s)))) (checkerboardDualRegion (2 * r) : Set Lattice)) := by
  have hS : ∀ v ∈ centeredOverwriteSupport r, EvenFace v := by
    intro v hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    exact evenFace_evenDiagonalFace _
  have hn := measure_eq_zero_of_overwriteEvenSpins hφ.tendsto_atTop hP
    (centeredOverwriteSupport r) hS (centeredPattern r) (measurableSet_centeredBranchEvent r)
    (measure_centeredBranchEvent_eq_zero H hmap r)
  have hnot : ∀ᵐ s ∂(P : Measure PlaneSpinState),
      s ∉ (overwriteEvenSpins (centeredOverwriteSupport r) (centeredPattern r) ∘ evenSpinField)
        ⁻¹' centeredBranchEvent r := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq]
    exact hn
  filter_upwards [hnot] with s hs
  change ¬ (overwriteEvenSpins (centeredOverwriteSupport r) (centeredPattern r) (evenSpinField s) ∈
    centeredBranchEvent r) at hs
  simpa only [centeredBranchEvent, mem_ofPred_eq, centeredSpinField_overwriteEvenSpins] using hs

private lemma centered_reachable_iff (s : PlaneSpinState) (r : ℤ) (v w : Lattice) :
    (checkerboardDualGraph (centeredSpinField r (evenSpinField s))).Reachable v w ↔
      (arrowOddGraph s.1).Reachable (centeredShift r + v) (centeredShift r + w) := by
  rw [← checkerboardDualGraph_planeSpin_eq_arrowOddGraph s]
  exact (SimpleGraph.Iso.reachable_iff (φ := checkerboardDualGraph_translateIso
    (fun p => planeSpin s (evenDiagonalFace p)) (centeredShift r))).symm

private lemma arrowOddGraph_reachable_iff_component_eq (ω : Environment) (u v : Lattice) :
    (arrowOddGraph ω).Reachable u v ↔
      complementComponent (normalizedHeight ω) (oddDiagonalFace u) =
        complementComponent (normalizedHeight ω) (oddDiagonalFace v) := by
  rw [show (arrowOddGraph ω).Reachable u v ↔
      Relation.EqvGen (OddOpenStep (normalizedHeight ω)) (oddDiagonalFace u) (oddDiagonalFace v)
      from checkerboardDualGraph_reachable_iff.trans dualOpenStep_eqvGen_iff]
  constructor
  · intro h
    ext w
    exact ⟨fun hu => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hu,
      fun hv => Relation.EqvGen.trans _ _ _ h hv⟩
  · intro h
    change oddDiagonalFace v ∈ complementComponent (normalizedHeight ω) (oddDiagonalFace u)
    rw [h]
    exact seed_mem_complementComponent _ _

private lemma measurableSet_atMostTwoInfiniteOddComponents :
    MeasurableSet {ω | AtMostTwoInfiniteOddComponents ω} := by
  have hEq (u v : {x : Lattice // OddFace x}) :
      MeasurableSet {ω : Environment | complementComponent (normalizedHeight ω) u.1 =
        complementComponent (normalizedHeight ω) v.1} := by
    obtain ⟨a, ha⟩ := exists_oddDiagonalFace u.2
    obtain ⟨b, hb⟩ := exists_oddDiagonalFace v.2
    rw [← ha, ← hb]
    simpa only [arrowOddGraph_reachable_iff_component_eq] using
      measurableSet_graph_reachable arrowOddGraph measurableSet_arrowOddGraph_adj a b
  apply Measurable.setOf
  unfold AtMostTwoInfiniteOddComponents
  exact .forall fun u => .forall fun v => .forall fun w =>
    (measurableSet_finiteComponentAt u.1).mem.not.imp
      ((measurableSet_finiteComponentAt v.1).mem.not.imp
        ((measurableSet_finiteComponentAt w.1).mem.not.imp
          ((hEq u v).mem.or ((hEq u w).mem.or (hEq v w).mem))))

/-- A square-ice arrow law has at most two infinite odd components. We use
arbitrarily large squares with isolated corner cells to bring any three
candidate components into a single finite overwrite. -/
theorem ae_atMostTwoInfiniteOddComponents (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    ∀ᵐ ω ∂(H.law : Measure Environment), AtMostTwoInfiniteOddComponents ω := by
  obtain ⟨P, φ, hφ, hP⟩ := SeqCompactSpace.tendsto_subseq e8Sequence
  have hmap := map_fst_eq_of_e8Sequence_cluster H U hφ hP
  rw [← hmap, ae_map_iff measurable_fst.aemeasurable measurableSet_atMostTwoInfiniteOddComponents]
  let radius (n : ℕ) : ℤ := 2 * ((n : ℤ) + 1)
  have hno := ae_all_iff.mpr fun n : ℕ => ae_no_centeredBranch_afterOverwrite H hmap hφ hP (radius n)
  have hcorner := ae_forall_exists_ge_planeAllPlus_centeredCorners_of_tendsto_e8Sequence
    hφ.tendsto_atTop hP
  filter_upwards [hno, hcorner] with s hno hcorner
  intro a b c ha hb hc
  by_contra! hneq
  let v : Fin 3 → {z : Lattice // OddFace z} := ![a, b, c]
  have hinfinite (i : Fin 3) : ¬ FiniteComponentAt (v i).1 s.1 := by
    fin_cases i <;> assumption
  have hpair : Pairwise fun i j : Fin 3 =>
      complementComponent (normalizedHeight s.1) (v i).1 ≠
        complementComponent (normalizedHeight s.1) (v j).1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [v, eq_comm]
  choose p hp using fun i => exists_oddDiagonalFace (v i).2
  let R : ℕ := Finset.univ.sup (fun i : Fin 3 => (p i).1.natAbs + (p i).2.natAbs)
  obtain ⟨n, hn, hplus⟩ := hcorner R
  let r := radius n
  let u (i : Fin 3) : Lattice := p i - centeredShift r
  have hu (i : Fin 3) : u i ∈ checkerboardDualRegion (2 * r) := by
    have hR : (p i).1.natAbs + (p i).2.natAbs ≤ R :=
      Finset.le_sup (f := fun j : Fin 3 => (p j).1.natAbs + (p j).2.natAbs) (Finset.mem_univ i)
    rw [mem_checkerboardDualRegion]
    left
    simp only [u, centeredShift, Prod.fst_sub, Prod.snd_sub]
    dsimp [r, radius]
    omega
  have hpos : 0 < 2 * r := by dsimp [r, radius]; omega
  have hshift (i : Fin 3) : centeredShift r + u i = p i := by dsimp [u]; abel
  have hinf (i : Fin 3) : {w | (checkerboardDualGraph
      (centeredSpinField r (evenSpinField s))).Reachable (u i) w}.Infinite := by
    have hinf' : {w | (arrowOddGraph s.1).Reachable (p i) w}.Infinite := by
      intro hfin
      apply hinfinite i
      change (complementComponent (normalizedHeight s.1) (v i).1).Finite
      rw [← hp i]
      exact (finite_reachable_checkerboardDualGraph_iff (p i)).1 hfin
    have he : {w | (checkerboardDualGraph
        (centeredSpinField r (evenSpinField s))).Reachable (u i) w} =
        (fun w => centeredShift r + w) ⁻¹' {w | (arrowOddGraph s.1).Reachable (p i) w} := by
      ext w
      simpa only [mem_ofPred_eq, mem_preimage, hshift] using centered_reachable_iff s r (u i) w
    rw [he]
    exact hinf'.preimage (fun w _ => (Equiv.addLeft (centeredShift r)).surjective w)
  have hdist : Pairwise fun i j =>
      ¬ (checkerboardDualGraph (centeredSpinField r (evenSpinField s))).Reachable (u i) (u j) := by
    intro i j hij hijReach
    have hr := (centered_reachable_iff s r (u i) (u j)).1 hijReach
    rw [hshift, hshift, arrowOddGraph_reachable_iff_component_eq, hp, hp] at hr
    exact hpair hij hr
  have hgood : ∀ c ∈ checkerboardDualCorners (2 * r), ∀ a,
      ¬ DualOpenStep (centeredSpinField r (evenSpinField s)) a c :=
    fun _ hc _ => not_dualOpenStep_of_checkerboardCenteredCornerSupport (fun z hz => hplus z hz) hc
  exact hno n
    (nonempty_threeInfiniteBranches_checkerboardOverwrite_of_infinite_components
      (phase := true) hpos hgood u hu hinf hdist)

end

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
