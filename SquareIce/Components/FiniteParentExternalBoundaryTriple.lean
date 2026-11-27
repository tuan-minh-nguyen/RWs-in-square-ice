import SquareIce.Components.FiniteParentExternalBoundary

/-!
# A three-entry actual finite parent/client geometry

The radial `NestedTent` has finite complementary components at Manhattan
radii one, three and five.  Their external signed circuits at radii two, four
and six have signs `-1,+1,-1` and strictly nested Jordan bounded interiors.
All three actual potentials are nonzero at `(1,0)`.
-/

open scoped BigOperators Topology
open Set Filter Classical

namespace SquareIce
namespace FiniteParentExternalBoundary

open Components ComponentBandBridge InfiniteVolume
open NestedParentExternalBoundary

noncomputable section

private def planeL1 (p : ℝ × ℝ) : ℝ := |p.1| + |p.2|
private def openDiamond (r : ℝ) : Set (ℝ × ℝ) := {p | planeL1 p < r}

private lemma planeL1_segment_of_sameSign {a b : ℝ × ℝ} {r t : ℝ}
    (ha : planeL1 a = r) (hb : planeL1 b = r)
    (hx : (0 ≤ a.1 ∧ 0 ≤ b.1) ∨ (a.1 ≤ 0 ∧ b.1 ≤ 0))
    (hy : (0 ≤ a.2 ∧ 0 ≤ b.2) ∨ (a.2 ≤ 0 ∧ b.2 ≤ 0))
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    planeL1 ((1 - t) • a + t • b) = r := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  simp only [planeL1, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at ha hb ⊢
  rcases hx with hx | hx
  · have hx' : |(1 - t) * a.1 + t * b.1| = (1 - t) * a.1 + t * b.1 :=
      abs_of_nonneg (by nlinarith)
    rw [hx']
    rcases hy with hy | hy
    · rw [abs_of_nonneg (show 0 ≤ (1 - t) * a.2 + t * b.2 by nlinarith)]
      rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1] at ha
      rw [abs_of_nonneg hx.2, abs_of_nonneg hy.2] at hb
      nlinarith
    · rw [abs_of_nonpos (show (1 - t) * a.2 + t * b.2 ≤ 0 by nlinarith)]
      rw [abs_of_nonneg hx.1, abs_of_nonpos hy.1] at ha
      rw [abs_of_nonneg hx.2, abs_of_nonpos hy.2] at hb
      nlinarith
  · have hx' : |(1 - t) * a.1 + t * b.1| = -((1 - t) * a.1 + t * b.1) :=
      abs_of_nonpos (by nlinarith)
    rw [hx']
    rcases hy with hy | hy
    · rw [abs_of_nonneg (show 0 ≤ (1 - t) * a.2 + t * b.2 by nlinarith)]
      rw [abs_of_nonpos hx.1, abs_of_nonneg hy.1] at ha
      rw [abs_of_nonpos hx.2, abs_of_nonneg hy.2] at hb
      nlinarith
    · rw [abs_of_nonpos (show (1 - t) * a.2 + t * b.2 ≤ 0 by nlinarith)]
      rw [abs_of_nonpos hx.1, abs_of_nonpos hy.1] at ha
      rw [abs_of_nonpos hx.2, abs_of_nonpos hy.2] at hb
      nlinarith

private lemma convex_openDiamond (r : ℝ) : Convex ℝ (openDiamond r) := by
  intro x hx y hy a b ha hb hab
  simp only [openDiamond, Set.mem_ofPred_eq] at hx hy ⊢
  have hxc : |(a • x + b • y).1| ≤ a * |x.1| + b * |y.1| := by
    change |a * x.1 + b * y.1| ≤ _
    calc
      |a * x.1 + b * y.1| ≤ |a * x.1| + |b * y.1| := abs_add_le _ _
      _ = a * |x.1| + b * |y.1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hyc : |(a • x + b • y).2| ≤ a * |x.2| + b * |y.2| := by
    change |a * x.2 + b * y.2| ≤ _
    calc
      |a * x.2 + b * y.2| ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
      _ = a * |x.2| + b * |y.2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  change |(a • x + b • y).1| + |(a • x + b • y).2| < r
  calc
    _ ≤ a * planeL1 x + b * planeL1 y := by
      simp only [planeL1]
      nlinarith
    _ < a * r + b * r := by
      rcases eq_or_lt_of_le ha with ha0 | ha0
      · have hb1 : b = 1 := by linarith
        simp [← ha0, hb1, hy]
      · have h1 := mul_lt_mul_of_pos_left hx ha0
        have h2 := mul_le_mul_of_nonneg_left hy.le hb
        linarith
    _ = r := by calc
      a * r + b * r = (a + b) * r := by ring
      _ = r := by rw [hab, one_mul]

private noncomputable def outwardDirection (q : ℝ × ℝ) : ℝ × ℝ :=
  (if 0 ≤ q.1 then 1 else -1, if 0 ≤ q.2 then 1 else -1)

private lemma planeL1_add_outward (q : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    planeL1 (q + t • outwardDirection q) = planeL1 q + 2 * t := by
  have hx : |q.1 + t * (if 0 ≤ q.1 then (1 : ℝ) else -1)| = |q.1| + t := by
    by_cases h : 0 ≤ q.1
    · rw [if_pos h, abs_of_nonneg (by nlinarith), abs_of_nonneg h]
      ring
    · have h' : q.1 < 0 := lt_of_not_ge h
      rw [if_neg h, abs_of_nonpos (by nlinarith), abs_of_neg h']
      ring
  have hy : |q.2 + t * (if 0 ≤ q.2 then (1 : ℝ) else -1)| = |q.2| + t := by
    by_cases h : 0 ≤ q.2
    · rw [if_pos h, abs_of_nonneg (by nlinarith), abs_of_nonneg h]
      ring
    · have h' : q.2 < 0 := lt_of_not_ge h
      rw [if_neg h, abs_of_nonpos (by nlinarith), abs_of_neg h']
      ring
  simp only [planeL1, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, outwardDirection] at hx hy ⊢
  rw [hx, hy]
  ring

private lemma not_mem_boundedComplementInterior_of_planeL1_lt
    (P : Pick.LatticePolygon) {r : ℝ}
    (htrace : ∀ p ∈ P.boundary, planeL1 p = r)
    {q : ℝ × ℝ} (hq : r < planeL1 q) :
    q ∉ boundedComplementInterior P := by
  rintro ⟨hqP, hb⟩
  let v : ℝ × ℝ := outwardDirection q
  let S : Set (ℝ × ℝ) := (fun t : ℝ => q + t • v) '' Set.Ici 0
  have hpre : IsPreconnected S := by
    apply (convex_Ici 0).isPreconnected.image
    fun_prop
  have hqS : q ∈ S := ⟨0, by simp, by simp [v]⟩
  have hsub : S ⊆ P.boundaryᶜ := by
    rintro p ⟨t, ht, rfl⟩ hp
    dsimp only [v] at hp
    have hr := htrace (q + t • outwardDirection q) hp
    have hout := planeL1_add_outward q ht
    rw [hout] at hr
    have ht0 : 0 ≤ t := ht
    linarith
  have hScomp : S ⊆ connectedComponentIn P.boundaryᶜ q :=
    hpre.subset_connectedComponentIn hqS hsub
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hb
  let t : ℝ := max R 0 + 1
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hRt : R < t := by
    dsimp [t]
    exact lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  have hpS : q + t • v ∈ S := ⟨t, ht0, rfl⟩
  have hpcomp := hScomp hpS
  have hpball := hR hpcomp
  rw [Metric.mem_closedBall, dist_zero_right] at hpball
  have hx : |(q + t • v).1| = |q.1| + t := by
    change |q.1 + t * (if 0 ≤ q.1 then (1 : ℝ) else -1)| = |q.1| + t
    by_cases h : 0 ≤ q.1
    · rw [if_pos h, abs_of_nonneg (by nlinarith), abs_of_nonneg h]
      ring
    · have h' : q.1 < 0 := lt_of_not_ge h
      rw [if_neg h, abs_of_nonpos (by nlinarith), abs_of_neg h']
      ring
  have hnorm : t ≤ ‖q + t • v‖ := by
    calc
      t ≤ |q.1| + t := le_add_of_nonneg_left (abs_nonneg _)
      _ = |(q + t • v).1| := hx.symm
      _ = ‖(q + t • v).1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖q + t • v‖ := by
        rw [Prod.norm_def]
        exact le_max_left _ _
  linarith

private lemma openDiamond_subset_boundedComplementInterior
    (P : Pick.LatticePolygon) (hS : P.IsSimple) {r : ℝ} (hr : 0 < r)
    (htrace : ∀ p ∈ P.boundary, planeL1 p = r)
    (hw : P.winding 0 = 1) :
    openDiamond r ⊆ boundedComplementInterior P := by
  have h0 : (0 : ℝ × ℝ) ∈ openDiamond r := by
    simp only [openDiamond, Set.mem_ofPred_eq, planeL1, Prod.fst_zero, Prod.snd_zero,
      abs_zero, add_zero]
    exact hr
  have hsub : openDiamond r ⊆ P.boundaryᶜ := by
    intro q hq hqb
    have ht := htrace q hqb
    exact (ne_of_lt hq) ht
  intro q hq
  apply (mem_boundedComplementInterior_iff_winding P hS q).mpr
  refine ⟨hsub hq, ?_⟩
  have hc := Pick.winding_const_of_isPreconnected P hsub
    (convex_openDiamond r).isPreconnected hq h0
  rw [hc, hw]
  norm_num

private lemma sum_zmod_eq_sum_fin (n : ℕ) [NeZero n] (f : ZMod n → ℤ) :
    (∑ j, f j) = ∑ i : Fin n, f (ZMod.finEquiv n i) :=
  (Equiv.sum_comp (ZMod.finEquiv n).toEquiv f).symm

/-- The new innermost physical seed of the three-component example. -/
def innermostSeed : Lattice := (1, 0)

lemma oddFace_innermostSeed : OddFace innermostSeed := by
  norm_num [OddFace, Int.odd_iff, innermostSeed]

lemma finite_innermost : (complementComponent NestedTent.height innermostSeed).Finite :=
  NestedTent.finite_complementComponent innermostSeed

/-- Manhattan-radius-two external circuit of the radius-one component. -/
def innermostExternalCircuit : List Lattice :=
  [(2,0),(1,1),(0,2),(-1,1),(-2,0),(-1,-1),(0,-2),(1,-1),(2,0)]

theorem signedCircuit_innermostExternalCircuit :
    SignedAgreementCircuit NestedTent.height (-1) innermostExternalCircuit := by
  norm_num [SignedAgreementCircuit, SignedAgreementPath, innermostExternalCircuit,
    AgreementDiagonal, NestedTent.height, NestedTent.profile, NestedTent.radius,
    evenSpin, signPow, DiagonalAdjacent, EvenFace, Int.even_iff]

@[simp] theorem oddSpin_innermostSeed :
    oddSpin NestedTent.height innermostSeed = 1 := by
  norm_num [oddSpin, innermostSeed, NestedTent.height, NestedTent.profile,
    NestedTent.radius, signPow]

/-- Exact native primitive values on the innermost axial chain. -/
theorem potential_innermost_axis :
    componentPotential NestedTent.height innermostSeed finite_innermost (0, 0) = -2 ∧
    componentPotential NestedTent.height innermostSeed finite_innermost (1, 0) = -1 ∧
    componentPotential NestedTent.height innermostSeed finite_innermost (2, 0) = 0 := by
  have htwo : componentPotential NestedTent.height innermostSeed finite_innermost (2, 0) = 0 := by
    apply NestedTent.componentPotential_eq_zero_on_east_axis finite_innermost
    norm_num [innermostSeed, NestedTent.radius]
  have h12 := componentPotential_gradient NestedTent.height innermostSeed finite_innermost
    (u := ((2, 0) : Lattice)) (v := ((1, 0) : Lattice))
    (by norm_num [Adjacent])
  rw [componentForm_even_mem 1 _ (by norm_num [EvenFace, Int.even_iff])
    (by exact seed_mem_complementComponent NestedTent.height innermostSeed)] at h12
  simp only [one_mul, NestedTent.evenSpin_east_two] at h12
  have h01 := componentPotential_gradient NestedTent.height innermostSeed finite_innermost
    (u := ((0, 0) : Lattice)) (v := ((1, 0) : Lattice))
    (by norm_num [Adjacent])
  rw [componentForm_even_mem 1 _ (by norm_num [EvenFace, Int.even_iff])
    (by exact seed_mem_complementComponent NestedTent.height innermostSeed)] at h01
  simp only [one_mul, NestedTent.evenSpin_east_zero] at h01
  exact ⟨by omega, by omega, htwo⟩

/-- The radius-three primitive is also nonzero at the innermost face. -/
theorem potential_inner_at_innermost :
    componentPotential NestedTent.height NestedTent.seedInner NestedTent.finite_inner
      innermostSeed = 2 := by
  have h01 := componentPotential_gradient NestedTent.height NestedTent.seedInner
    NestedTent.finite_inner (u := ((0, 0) : Lattice)) (v := innermostSeed)
    (by norm_num [Adjacent, innermostSeed])
  rw [componentForm_even_not_mem 1 _ (by norm_num [EvenFace, Int.even_iff])
    (by
      apply NestedTent.not_mem_inner_of_radius_ne_three
      norm_num [NestedTent.radius, innermostSeed])] at h01
  have hp := NestedTent.potential_inner_axis.1
  change componentPotential NestedTent.height NestedTent.seedInner NestedTent.finite_inner (0, 0) = 2 at hp
  change componentPotential NestedTent.height NestedTent.seedInner NestedTent.finite_inner
    (1, 0) - componentPotential NestedTent.height NestedTent.seedInner
      NestedTent.finite_inner (0, 0) = 0 at h01
  change componentPotential NestedTent.height NestedTent.seedInner
    NestedTent.finite_inner (1, 0) = 2
  omega

/-- The radius-five primitive is nonzero at the innermost face. -/
theorem potential_child_at_innermost :
    componentPotential NestedTent.height NestedTent.seedChild NestedTent.finite_child
      innermostSeed = -2 := by
  have h01 := componentPotential_gradient NestedTent.height NestedTent.seedChild
    NestedTent.finite_child (u := ((0, 0) : Lattice)) (v := innermostSeed)
    (by norm_num [Adjacent, innermostSeed])
  rw [componentForm_even_not_mem 1 _ (by norm_num [EvenFace, Int.even_iff])
    (by
      apply NestedTent.not_mem_child_of_radius_ne_five
      norm_num [NestedTent.radius, innermostSeed])] at h01
  have hp := NestedTent.potential_child_axis.1
  change componentPotential NestedTent.height NestedTent.seedChild NestedTent.finite_child (0, 0) = -2 at hp
  change componentPotential NestedTent.height NestedTent.seedChild NestedTent.finite_child
    (1, 0) - componentPotential NestedTent.height NestedTent.seedChild
      NestedTent.finite_child (0, 0) = 0 at h01
  change componentPotential NestedTent.height NestedTent.seedChild
    NestedTent.finite_child (1, 0) = -2
  omega

private def innermostVertex : ℕ → ℤ × ℤ
  | 0 => (2, 0)
  | 1 => (1, 1)
  | 2 => (0, 2)
  | 3 => (-1, 1)
  | 4 => (-2, 0)
  | 5 => (-1, -1)
  | 6 => (0, -2)
  | 7 => (1, -1)
  | _ => (2, 0)

private def innermostPolygon : Pick.LatticePolygon where
  n := 8
  pos := by norm_num
  vert := fun i : ZMod 8 => innermostVertex i.val

private def fourVertex : ℕ → ℤ × ℤ
  | 0 => (4, 0)
  | 1 => (3, 1)
  | 2 => (2, 2)
  | 3 => (1, 3)
  | 4 => (0, 4)
  | 5 => (-1, 3)
  | 6 => (-2, 2)
  | 7 => (-3, 1)
  | 8 => (-4, 0)
  | 9 => (-3, -1)
  | 10 => (-2, -2)
  | 11 => (-1, -3)
  | 12 => (0, -4)
  | 13 => (1, -3)
  | 14 => (2, -2)
  | 15 => (3, -1)
  | _ => (4, 0)

private def fourPolygon : Pick.LatticePolygon where
  n := 16
  pos := by norm_num
  vert := fun i : ZMod 16 => fourVertex i.val

private lemma innermostPolygon_eq_circuit :
    innermostPolygon = agreementCircuitPolygon signedCircuit_innermostExternalCircuit := by
  have hlen : innermostExternalCircuit.dropLast.length = 8 := by
    norm_num [innermostExternalCircuit]
  unfold innermostPolygon agreementCircuitPolygon closedListPolygon
  cases hlen
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma fourPolygon_eq_circuit :
    fourPolygon = agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit := by
  have hlen : NestedTent.innerExternalCircuit.dropLast.length = 16 := by
    norm_num [NestedTent.innerExternalCircuit]
  unfold fourPolygon agreementCircuitPolygon closedListPolygon
  cases hlen
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma innermost_winding_zero :
    (agreementCircuitPolygon signedCircuit_innermostExternalCircuit).winding 0 = 1 := by
  rw [← innermostPolygon_eq_circuit]
  have hw : innermostPolygon.winding (Pick.toReal (0, 0)) = 1 := by
    rw [Pick.winding_toReal_eq, sum_zmod_eq_sum_fin]
    unfold innermostPolygon
    dsimp only
    decide
  have hz : (Pick.toReal (0, 0) : ℝ × ℝ) = 0 := by
    ext <;> norm_num [Pick.toReal]
  rw [← hz]
  exact hw

private lemma four_winding_zero :
    (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit).winding 0 = 1 := by
  rw [← fourPolygon_eq_circuit]
  have hw : fourPolygon.winding (Pick.toReal (0, 0)) = 1 := by
    rw [Pick.winding_toReal_eq, sum_zmod_eq_sum_fin]
    unfold fourPolygon
    dsimp only
    decide
  have hz : (Pick.toReal (0, 0) : ℝ × ℝ) = 0 := by
    ext <;> norm_num [Pick.toReal]
  rw [← hz]
  exact hw

private lemma innermost_boundary_planeL1 (p : ℝ × ℝ)
    (hp : p ∈ (agreementCircuitPolygon signedCircuit_innermostExternalCircuit).boundary) :
    planeL1 p = 2 := by
  obtain ⟨k, hk, hp⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary
    signedCircuit_innermostExternalCircuit hp
  have hk' : k < 8 := by simp [innermostExternalCircuit] at hk; omega
  rw [segment_eq_image] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  refine planeL1_segment_of_sameSign ?_ ?_ ?_ ?_ ht
  all_goals
    interval_cases k <;>
      norm_num [innermostExternalCircuit, Pick.toReal, planeL1]

private lemma four_boundary_planeL1 (p : ℝ × ℝ)
    (hp : p ∈ (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit).boundary) :
    planeL1 p = 4 := by
  obtain ⟨k, hk, hp⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary
    NestedTent.signedCircuit_innerExternalCircuit hp
  have hk' : k < 16 := by simp [NestedTent.innerExternalCircuit] at hk; omega
  rw [segment_eq_image] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  refine planeL1_segment_of_sameSign ?_ ?_ ?_ ?_ ht
  all_goals
    interval_cases k <;>
      norm_num [NestedTent.innerExternalCircuit, Pick.toReal, planeL1]

private lemma openDiamond_two_subset_innermost :
    openDiamond 2 ⊆ boundedComplementInterior
      (agreementCircuitPolygon signedCircuit_innermostExternalCircuit) :=
  openDiamond_subset_boundedComplementInterior
    (agreementCircuitPolygon signedCircuit_innermostExternalCircuit)
    (agreementCircuitPolygon_isSimple _) (by norm_num)
    innermost_boundary_planeL1 innermost_winding_zero

private lemma openDiamond_four_subset_four :
    openDiamond 4 ⊆ boundedComplementInterior
      (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit) :=
  openDiamond_subset_boundedComplementInterior
    (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit)
    (agreementCircuitPolygon_isSimple _) (by norm_num)
    four_boundary_planeL1 four_winding_zero

/-- The new radius-two and existing radius-four Jordan interiors are strictly
nested.  The outward-ray argument excludes every point with `planeL1 > 2`;
the open radius-four diamond supplies both inclusion and the separating point. -/
theorem innermost_externalInterior_ssubset_four :
    boundedComplementInterior (agreementCircuitPolygon signedCircuit_innermostExternalCircuit) ⊂
    boundedComplementInterior
      (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit) := by
  have hle {q : ℝ × ℝ} (hq : q ∈ boundedComplementInterior
      (agreementCircuitPolygon signedCircuit_innermostExternalCircuit)) : planeL1 q ≤ 2 := by
    by_contra hn
    exact not_mem_boundedComplementInterior_of_planeL1_lt
      (agreementCircuitPolygon signedCircuit_innermostExternalCircuit)
      innermost_boundary_planeL1 (lt_of_not_ge hn) hq
  constructor
  · intro q hq
    apply openDiamond_four_subset_four
    exact lt_of_le_of_lt (hle hq) (by norm_num)
  · intro hsub
    let q : ℝ × ℝ := (3, 0)
    have hq4 : q ∈ openDiamond (4 : ℝ) := by
      norm_num [q, openDiamond, planeL1]
    have hout : q ∉ boundedComplementInterior
        (agreementCircuitPolygon signedCircuit_innermostExternalCircuit) := by
      apply not_mem_boundedComplementInterior_of_planeL1_lt
        (agreementCircuitPolygon signedCircuit_innermostExternalCircuit)
        innermost_boundary_planeL1
      norm_num [q, planeL1]
    exact hout (hsub (openDiamond_four_subset_four hq4))

/-- Seeds of the three nested actual components, from innermost outward. -/
def tripleSeed : Fin 3 → Lattice :=
  ![innermostSeed, NestedTent.seedInner, NestedTent.seedChild]

lemma tripleFinite (i : Fin 3) :
    (complementComponent NestedTent.height (tripleSeed i)).Finite := by
  fin_cases i
  · exact finite_innermost
  · exact NestedTent.finite_inner
  · exact NestedTent.finite_child

/-- The actual source-simple external circuits. -/
def tripleCircuit : Fin 3 → List Lattice :=
  ![innermostExternalCircuit, NestedTent.innerExternalCircuit,
    NestedTent.childExternalCircuit]

lemma tripleSignedCircuit (i : Fin 3) :
    SignedAgreementCircuit NestedTent.height (![-1, 1, -1] i) (tripleCircuit i) := by
  fin_cases i
  · exact signedCircuit_innermostExternalCircuit
  · exact NestedTent.signedCircuit_innerExternalCircuit
  · exact NestedTent.signedCircuit_childExternalCircuit

/-- The three-component geometry: native primitives/fills and actual Jordan
bounded sides, with signs read from the three signed circuits. -/
noncomputable def tripleGeometry : Geometry (Fin 3) (ℝ × ℝ) Lattice where
  toAmbient := integerToPlane
  potential i := componentPotential NestedTent.height (tripleSeed i) (tripleFinite i)
  fill i := planeFill NestedTent.height (tripleSeed i) (tripleFinite i)
  interior := ![
    boundedComplementInterior (agreementCircuitPolygon signedCircuit_innermostExternalCircuit),
    boundedComplementInterior
      (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit),
    boundedComplementInterior
      (agreementCircuitPolygon NestedTent.signedCircuit_childExternalCircuit)]
  boundarySign := ![-1, 1, -1]
  boundarySign_values i := by fin_cases i <;> norm_num
  fill_bounded i := planeFill_bounded NestedTent.height (tripleSeed i) (tripleFinite i)

/-- The example is a genuine source-simple finite physical geometry, not a
metric-ball or constant-sign substitute. -/
noncomputable def tripleSourceSimple : SourceSimpleFiniteGeometry NestedTent.height (Fin 3) where
  geometry := tripleGeometry
  seed := tripleSeed
  finite := tripleFinite
  circuit := tripleCircuit
  signedCircuit := tripleSignedCircuit
  potential_eq _ := rfl
  fill_eq _ := rfl
  interior_eq i := by fin_cases i <;> rfl

theorem triplePrec_zero_one : tripleGeometry.Prec 0 1 := by
  exact innermost_externalInterior_ssubset_four

theorem triplePrec_one_two : tripleGeometry.Prec 1 2 := by
  exact NestedParentExternalBoundary.inner_externalInterior_ssubset_child

theorem triplePrec_zero_two : tripleGeometry.Prec 0 2 := by
  exact triplePrec_zero_one.trans triplePrec_one_two

/-- Every one of the three native components affects the common face. -/
theorem tripleActive (i : Fin 3) : tripleGeometry.Active i innermostSeed := by
  fin_cases i
  · change componentPotential NestedTent.height innermostSeed finite_innermost (1, 0) ≠ 0
    rw [potential_innermost_axis.2.1]
    norm_num
  · change componentPotential NestedTent.height NestedTent.seedInner
      NestedTent.finite_inner innermostSeed ≠ 0
    rw [potential_inner_at_innermost]
    norm_num
  · change componentPotential NestedTent.height NestedTent.seedChild
      NestedTent.finite_child innermostSeed ≠ 0
    rw [potential_child_at_innermost]
    norm_num

/-- The common active face is in all three actual Jordan interiors. -/
theorem tripleCommonFace_mem_interior (i : Fin 3) :
    tripleGeometry.toAmbient innermostSeed ∈ tripleGeometry.interior i := by
  have hq2 : integerToPlane innermostSeed ∈ openDiamond 2 := by
    norm_num [integerToPlane, innermostSeed, openDiamond, planeL1]
  have hq4 : integerToPlane innermostSeed ∈ openDiamond 4 := by
    norm_num [integerToPlane, innermostSeed, openDiamond, planeL1]
  fin_cases i
  · exact openDiamond_two_subset_innermost hq2
  · exact openDiamond_four_subset_four hq4
  · exact NestedParentExternalBoundary.inner_externalInterior_ssubset_child.1
      (openDiamond_four_subset_four hq4)

theorem tripleConsecutive_zero_one :
    tripleGeometry.ConsecutiveAt innermostSeed 0 1 := by
  refine ⟨tripleActive 0, tripleActive 1, triplePrec_zero_one, ?_⟩
  intro e he hbetween
  fin_cases e
  · exact hbetween.1.2 Set.Subset.rfl
  · exact hbetween.2.2 Set.Subset.rfl
  · exact triplePrec_one_two.2 hbetween.2.1

theorem tripleConsecutive_one_two :
    tripleGeometry.ConsecutiveAt innermostSeed 1 2 := by
  refine ⟨tripleActive 1, tripleActive 2, triplePrec_one_two, ?_⟩
  intro e he hbetween
  fin_cases e
  · exact triplePrec_zero_one.2 hbetween.1.1
  · exact hbetween.1.2 Set.Subset.rfl
  · exact hbetween.2.2 Set.Subset.rfl

/-- The actual three-entry example discharges the finite parent inputs without
any fill-nesting or probabilistic assumption. -/
theorem tripleNestingInput : NestingAlternationInputAt tripleGeometry innermostSeed where
  nested := by
    intro c d _ _
    fin_cases c <;> fin_cases d
    · exact Or.inl rfl
    · exact Or.inr (Or.inl triplePrec_zero_one)
    · exact Or.inr (Or.inl triplePrec_zero_two)
    · exact Or.inr (Or.inr triplePrec_zero_one)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl triplePrec_one_two)
    · exact Or.inr (Or.inr triplePrec_zero_two)
    · exact Or.inr (Or.inr triplePrec_one_two)
    · exact Or.inl rfl
  sign_alternation {c d} h := by
    have hp := h.2.2.1
    have hno := h.2.2.2
    fin_cases c <;> fin_cases d
    · exact False.elim (hp.2 Set.Subset.rfl)
    · rfl
    · exact False.elim (hno 1 (tripleActive 1) ⟨triplePrec_zero_one, triplePrec_one_two⟩)
    · exact False.elim (triplePrec_zero_one.2 hp.1)
    · exact False.elim (hp.2 Set.Subset.rfl)
    · rfl
    · exact False.elim (triplePrec_zero_two.2 hp.1)
    · exact False.elim (triplePrec_one_two.2 hp.1)
    · exact False.elim (hp.2 Set.Subset.rfl)

/-- Every index is active, so the active family has cardinal three. -/
def tripleActiveEquiv : tripleGeometry.ActiveComponent innermostSeed ≃ Fin 3 where
  toFun c := c.1
  invFun i := ⟨i, tripleActive i⟩
  left_inv _c := Subtype.ext rfl
  right_inv _ := rfl

theorem tripleActive_card :
    Fintype.card (tripleGeometry.ActiveComponent innermostSeed) = 3 := by
  rw [Fintype.card_congr tripleActiveEquiv, Fintype.card_fin]

lemma tripleCard_zero : 0 + 1 < Fintype.card
    (tripleGeometry.ActiveComponent innermostSeed) := by
  rw [tripleActive_card]
  norm_num

lemma tripleCard_one : 1 + 1 < Fintype.card
    (tripleGeometry.ActiveComponent innermostSeed) := by
  rw [tripleActive_card]
  norm_num

/-- Enumeration position zero is the new radius-one component. -/
theorem triple_first_child :
    finiteChildEntry tripleGeometry innermostSeed tripleNestingInput 0 tripleCard_zero = 0 := by
  apply finiteChildEntry_zero_eq_of_minimal tripleGeometry innermostSeed tripleNestingInput
    tripleCard_zero (tripleActive 0)
  intro e he hprec
  fin_cases e
  · exact hprec.2 Set.Subset.rfl
  · exact triplePrec_zero_one.2 hprec.1
  · exact triplePrec_zero_two.2 hprec.1

/-- The first generic parent is exactly the existing radius-three component. -/
theorem triple_parent_zero :
    finiteParentEntry tripleGeometry innermostSeed tripleNestingInput 0 tripleCard_zero = 1 := by
  apply finiteParentEntry_eq_of_consecutive tripleGeometry innermostSeed tripleNestingInput
    0 tripleCard_zero
  rw [triple_first_child]
  exact tripleConsecutive_zero_one

/-- The second generic parent is exactly the radius-five component. -/
theorem triple_parent_one :
    finiteParentEntry tripleGeometry innermostSeed tripleNestingInput 1 tripleCard_one = 2 := by
  apply finiteParentEntry_eq_of_consecutive tripleGeometry innermostSeed tripleNestingInput
    1 tripleCard_one
  have hc : finiteChildEntry tripleGeometry innermostSeed tripleNestingInput 1 tripleCard_one = 1 :=
    (finiteChildEntry_succ_eq_finiteParentEntry tripleGeometry innermostSeed tripleNestingInput
      0 tripleCard_zero tripleCard_one).trans triple_parent_zero
  rw [hc]
  exact tripleConsecutive_one_two

theorem triple_parent_signs :
    tripleGeometry.boundarySign 1 = -tripleGeometry.boundarySign 0 ∧
      tripleGeometry.boundarySign 2 = -tripleGeometry.boundarySign 1 := by
  constructor <;> rfl

/-- Exterior-oriented raw potential of the new innermost component. -/
noncomputable def innermostPaperPotential : Lattice → ℤ :=
  orientedComponentPotential (-1) NestedTent.height innermostSeed finite_innermost

theorem innermostPaperPotential_axis :
    innermostPaperPotential (0, 0) = 2 ∧
      innermostPaperPotential (1, 0) = 1 ∧ innermostPaperPotential (2, 0) = 0 := by
  have hp := potential_innermost_axis
  unfold innermostPaperPotential orientedComponentPotential
  rw [hp.1, hp.2.1, hp.2.2]
  norm_num

/-- New component: its odd spin is opposite to its exterior sign, so the raw
height difference is `flip - h`, not `h - flip`. -/
theorem innermost_raw_reconstruction (z : Lattice) :
    uncenteredComponentFlip NestedTent.height innermostSeed finite_innermost z -
      NestedTent.height z = 2 * innermostPaperPotential z := by
  exact uncenteredComponentFlip_sub_height (-1) NestedTent.height innermostSeed
    finite_innermost (by simp [oddSpin_innermostSeed]) z

/-- Its origin-normalized form retains the nonzero raw origin potential `2`. -/
theorem innermost_normalized_reconstruction (z : Lattice) :
    componentFlip NestedTent.height innermostSeed finite_innermost z -
      NestedTent.height z = 2 * (innermostPaperPotential z - innermostPaperPotential 0) :=
  tripleSourceSimple.normalized_sub_height 0 (by
    simp [tripleGeometry, tripleSeed, tripleSourceSimple, oddSpin_innermostSeed]) z

/-- Nonzero raw gauge at the origin and zero normalized gauge at the origin. -/
theorem innermost_origin_gauge :
    uncenteredComponentFlip NestedTent.height innermostSeed finite_innermost 0 -
        NestedTent.height 0 = 4 ∧
      componentFlip NestedTent.height innermostSeed finite_innermost 0 -
        NestedTent.height 0 = 0 := by
  constructor
  · rw [innermost_raw_reconstruction]
    change 2 * innermostPaperPotential (0, 0) = 4
    rw [innermostPaperPotential_axis.1]
    norm_num
  · rw [innermost_normalized_reconstruction]
    norm_num

/-- Away from the component the raw potential vanishes but its origin
normalization leaves the nonzero value `-4` in the height difference. -/
theorem innermost_normalized_at_two :
    componentFlip NestedTent.height innermostSeed finite_innermost (2, 0) -
      NestedTent.height (2, 0) = -4 := by
  rw [innermost_normalized_reconstruction]
  change 2 * (innermostPaperPotential (2, 0) - innermostPaperPotential (0, 0)) = -4
  rw [innermostPaperPotential_axis.2.2, innermostPaperPotential_axis.1]
  norm_num

/-- The conjunction of the three literal fixed-circuit conditions on actual
ice environments. -/
def tripleCircuitEvent : Set Environment := {ω |
  SignedAgreementCircuit (normalizedHeight ω) (-1) innermostExternalCircuit ∧
  SignedAgreementCircuit (normalizedHeight ω) 1 NestedTent.innerExternalCircuit ∧
  SignedAgreementCircuit (normalizedHeight ω) (-1) NestedTent.childExternalCircuit}

/-- Finite-height persistence makes the three-circuit event measurable in the
native arrow-cylinder sigma algebra. -/
theorem measurableSet_tripleCircuitEvent : MeasurableSet tripleCircuitEvent := by
  rw [show tripleCircuitEvent =
    ({ω | SignedAgreementCircuit (normalizedHeight ω) (-1) innermostExternalCircuit} ∩
      ({ω | SignedAgreementCircuit (normalizedHeight ω) 1 NestedTent.innerExternalCircuit} ∩
      {ω | SignedAgreementCircuit (normalizedHeight ω) (-1) NestedTent.childExternalCircuit})) by
    ext ω
    simp only [tripleCircuitEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]]
  exact (measurableSet_fixedAgreementCircuit (-1) innermostExternalCircuit).inter
    ((measurableSet_fixedAgreementCircuit 1 NestedTent.innerExternalCircuit).inter
      (measurableSet_fixedAgreementCircuit (-1) NestedTent.childExternalCircuit))

end
end FiniteParentExternalBoundary
end SquareIce
