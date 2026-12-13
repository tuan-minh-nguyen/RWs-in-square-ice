import SquareIce.Components.Geometry.ExternalBoundaryNestingClient
import SquareIce.TorusLimit.SourceJordanArm

open scoped BigOperators Topology
open Set Filter Classical
namespace SquareIce
namespace NestedParentExternalBoundary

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

private def innerVertex : ℕ → ℤ × ℤ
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

private def innerPolygon : Pick.LatticePolygon where
  n := 16
  pos := by norm_num
  vert := fun i : ZMod 16 => innerVertex i.val
private def childVertex : ℕ → ℤ × ℤ
  | 0 => (6, 0)
  | 1 => (5, 1)
  | 2 => (4, 2)
  | 3 => (3, 3)
  | 4 => (2, 4)
  | 5 => (1, 5)
  | 6 => (0, 6)
  | 7 => (-1, 5)
  | 8 => (-2, 4)
  | 9 => (-3, 3)
  | 10 => (-4, 2)
  | 11 => (-5, 1)
  | 12 => (-6, 0)
  | 13 => (-5, -1)
  | 14 => (-4, -2)
  | 15 => (-3, -3)
  | 16 => (-2, -4)
  | 17 => (-1, -5)
  | 18 => (0, -6)
  | 19 => (1, -5)
  | 20 => (2, -4)
  | 21 => (3, -3)
  | 22 => (4, -2)
  | 23 => (5, -1)
  | _ => (6, 0)

private def childPolygon : Pick.LatticePolygon where
  n := 24
  pos := by norm_num
  vert := fun i : ZMod 24 => childVertex i.val

private lemma innerPolygon_eq_circuit :
    innerPolygon = agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit := by
  have hlen : NestedTent.innerExternalCircuit.dropLast.length = 16 := by
    norm_num [NestedTent.innerExternalCircuit]
  unfold innerPolygon agreementCircuitPolygon closedListPolygon
  cases hlen
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma childPolygon_eq_circuit :
    childPolygon = agreementCircuitPolygon NestedTent.signedCircuit_childExternalCircuit := by
  have hlen : NestedTent.childExternalCircuit.dropLast.length = 24 := by
    norm_num [NestedTent.childExternalCircuit]
  unfold childPolygon agreementCircuitPolygon closedListPolygon
  cases hlen
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma inner_winding_zero :
    (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit).winding 0 = 1 := by
  rw [← innerPolygon_eq_circuit]
  have hw : innerPolygon.winding (Pick.toReal (0, 0)) = 1 := by
    rw [Pick.winding_toReal_eq, sum_zmod_eq_sum_fin]
    unfold innerPolygon
    dsimp only
    decide
  have hz : (Pick.toReal (0, 0) : ℝ × ℝ) = 0 := by
    ext <;> norm_num [Pick.toReal]
  rw [← hz]
  exact hw

private lemma child_winding_zero :
    (agreementCircuitPolygon NestedTent.signedCircuit_childExternalCircuit).winding 0 = 1 := by
  rw [← childPolygon_eq_circuit]
  have hw : childPolygon.winding (Pick.toReal (0, 0)) = 1 := by
    rw [Pick.winding_toReal_eq, sum_zmod_eq_sum_fin]
    unfold childPolygon
    dsimp only
    decide
  have hz : (Pick.toReal (0, 0) : ℝ × ℝ) = 0 := by
    ext <;> norm_num [Pick.toReal]
  rw [← hz]
  exact hw

private lemma inner_boundary_planeL1 (p : ℝ × ℝ)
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

private lemma child_boundary_planeL1 (p : ℝ × ℝ)
    (hp : p ∈ (agreementCircuitPolygon NestedTent.signedCircuit_childExternalCircuit).boundary) :
    planeL1 p = 6 := by
  obtain ⟨k, hk, hp⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary
    NestedTent.signedCircuit_childExternalCircuit hp
  have hk' : k < 24 := by simp [NestedTent.childExternalCircuit] at hk; omega
  rw [segment_eq_image] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  refine planeL1_segment_of_sameSign ?_ ?_ ?_ ?_ ht
  all_goals
    interval_cases k <;>
      norm_num [NestedTent.childExternalCircuit, Pick.toReal, planeL1]

private lemma inner_planeL1_le_four_of_mem {q : ℝ × ℝ}
    (hq : q ∈ boundedComplementInterior
      (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit)) :
    planeL1 q ≤ 4 := by
  by_contra hn
  have hlt : 4 < planeL1 q := lt_of_not_ge hn
  exact not_mem_boundedComplementInterior_of_planeL1_lt
    (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit)
    inner_boundary_planeL1 hlt hq

private lemma openDiamond_six_subset_child :
    openDiamond 6 ⊆ boundedComplementInterior
      (agreementCircuitPolygon NestedTent.signedCircuit_childExternalCircuit) :=
  openDiamond_subset_boundedComplementInterior
    (agreementCircuitPolygon NestedTent.signedCircuit_childExternalCircuit)
    (agreementCircuitPolygon_isSimple _) (by norm_num)
    child_boundary_planeL1 child_winding_zero

/-- The actual Jordan bounded sides of the two signed agreement circuits are
strictly nested, with the radius-three component on the inside. -/
theorem inner_externalInterior_ssubset_child :
    boundedComplementInterior
      (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit) ⊂
    boundedComplementInterior
      (agreementCircuitPolygon NestedTent.signedCircuit_childExternalCircuit) := by
  constructor
  · intro q hq
    apply openDiamond_six_subset_child
    exact lt_of_le_of_lt (inner_planeL1_le_four_of_mem hq) (by norm_num)
  · intro hsub
    let q : ℝ × ℝ := (9 / 2, 0)
    have hq6 : q ∈ openDiamond (6 : ℝ) := by
      norm_num [q, openDiamond, planeL1]
    have hout : q ∉ boundedComplementInterior
        (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit) := by
      apply not_mem_boundedComplementInterior_of_planeL1_lt
        (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit)
        inner_boundary_planeL1
      norm_num [q, planeL1]
    exact hout (hsub (openDiamond_six_subset_child hq6))

/-- Multiply a native component primitive by its actual external selected sign.
The native raw primitive uses `componentForm 1`; this orientation changes its
gradient to the source's `componentForm s`, rather than merely renaming it. -/
noncomputable def orientedComponentPotential (s : ℤ) (h : ℤ × ℤ → ℤ)
    (seed : ℤ × ℤ) (hC : (complementComponent h seed).Finite) : ℤ × ℤ → ℤ :=
  fun z => s * componentPotential h seed hC z

private lemma componentForm_one_smul (s : ℤ) (sigma : ℤ × ℤ → ℤ)
    (C : Set (ℤ × ℤ)) (u v : ℤ × ℤ) :
    s * componentForm 1 sigma C u v = componentForm s sigma C u v := by
  by_cases hu : EvenFace u
  · simp only [componentForm, hu, if_pos, one_mul]
    ring
  · by_cases hv : EvenFace v
    · simp only [componentForm, if_neg hu, if_pos hv, one_mul]
      ring
    · simp [componentForm, hu, hv]

/-- Exact source one-form of the externally oriented primitive. -/
theorem orientedComponentPotential_gradient (s : ℤ) (h : ℤ × ℤ → ℤ)
    (seed : ℤ × ℤ) (hC : (complementComponent h seed).Finite) :
    HasGradient (orientedComponentPotential s h seed hC)
      (componentForm s (evenSpin h) (complementComponent h seed)) := by
  intro u v huv
  have hg := componentPotential_gradient h seed hC huv
  calc
    orientedComponentPotential s h seed hC v - orientedComponentPotential s h seed hC u =
        s * (componentPotential h seed hC v - componentPotential h seed hC u) := by
      simp only [orientedComponentPotential]
      ring
    _ = s * componentForm 1 (evenSpin h) (complementComponent h seed) u v := by rw [hg]
    _ = componentForm s (evenSpin h) (complementComponent h seed) u v :=
      componentForm_one_smul s _ _ _ _

/-- Orientation does not change the exterior-anchored zero normalization. -/
theorem orientedComponentPotential_anchor (s : ℤ) (h : ℤ × ℤ → ℤ)
    (seed : ℤ × ℤ) (hC : (complementComponent h seed).Finite) :
    orientedComponentPotential s h seed hC
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).anchor = 0 := by
  simp [orientedComponentPotential, componentPotential_anchor]

/-- The externally oriented potential is finitely supported on the same actual
bounded component data as the native primitive. -/
theorem orientedComponentPotential_finite (s : ℤ) (h : ℤ × ℤ → ℤ)
    (seed : ℤ × ℤ) (hC : (complementComponent h seed).Finite) :
    (Function.support (orientedComponentPotential s h seed hC)).Finite := by
  apply (componentPotential_finite h seed hC).subset
  intro z hz
  by_contra hz0
  simp only [Function.mem_support, not_not] at hz0
  exact hz (by simp [orientedComponentPotential, hz0])

/-- The component flip before subtracting the constant which re-anchors its
value at the origin.  The two heights share their exterior value, as in the
source proof of `potential.dif`. -/
noncomputable def uncenteredComponentFlip (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) : ℤ × ℤ → ℤ :=
  fun z => h z - 2 * oddSpin h seed * componentPotential h seed hC z

/-- If the original component spin already gives the `+` orientation, the
source height difference is exactly twice the externally oriented potential. -/
theorem height_sub_uncenteredComponentFlip (s : ℤ) (h : ℤ × ℤ → ℤ)
    (seed : ℤ × ℤ) (hC : (complementComponent h seed).Finite)
    (hs : oddSpin h seed = s) (z : ℤ × ℤ) :
    h z - uncenteredComponentFlip h seed hC z =
      2 * orientedComponentPotential s h seed hC z := by
  simp only [uncenteredComponentFlip, orientedComponentPotential, hs]
  ring

/-- In the opposite orientation, interchange the two heights. -/
theorem uncenteredComponentFlip_sub_height (s : ℤ) (h : ℤ × ℤ → ℤ)
    (seed : ℤ × ℤ) (hC : (complementComponent h seed).Finite)
    (hs : oddSpin h seed = -s) (z : ℤ × ℤ) :
    uncenteredComponentFlip h seed hC z - h z =
      2 * orientedComponentPotential s h seed hC z := by
  simp only [uncenteredComponentFlip, orientedComponentPotential, hs]
  ring

/-- The native origin-normalized flip differs by the source potential's value
at the origin.  This is the exact gauge correction, not an assertion that the
uncentred potential vanishes at the origin. -/
theorem height_sub_componentFlip (s : ℤ) (h : ℤ × ℤ → ℤ)
    (seed : ℤ × ℤ) (hC : (complementComponent h seed).Finite)
    (hs : oddSpin h seed = s) (z : ℤ × ℤ) :
    h z - componentFlip h seed hC z =
      2 * (orientedComponentPotential s h seed hC z -
        orientedComponentPotential s h seed hC 0) := by
  simp only [componentFlip, orientedComponentPotential, hs]
  ring

/-- The paper-oriented potentials of the two nested physical components. -/
noncomputable def innerPaperPotential : ℤ × ℤ → ℤ :=
  orientedComponentPotential 1 NestedTent.height NestedTent.seedInner NestedTent.finite_inner

noncomputable def childPaperPotential : ℤ × ℤ → ℤ :=
  orientedComponentPotential (-1) NestedTent.height NestedTent.seedChild NestedTent.finite_child

/-- Exact nonnegative values on the inner axial chain. -/
theorem innerPaperPotential_axis :
    innerPaperPotential (0, 0) = 2 ∧ innerPaperPotential (3, 0) = 1 ∧
      innerPaperPotential (4, 0) = 0 := by
  have hp := NestedTent.potential_inner_axis
  unfold innerPaperPotential orientedComponentPotential
  rw [hp.1, hp.2.1, hp.2.2]
  norm_num [innerPaperPotential, orientedComponentPotential]

/-- Exact nonnegative values on the parent/child axial chain. -/
theorem childPaperPotential_axis :
    childPaperPotential (0, 0) = 2 ∧ childPaperPotential (3, 0) = 2 ∧
      childPaperPotential (4, 0) = 2 ∧ childPaperPotential (5, 0) = 1 ∧
        childPaperPotential (6, 0) = 0 := by
  have hp := NestedTent.potential_child_axis
  unfold childPaperPotential orientedComponentPotential
  rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]
  norm_num [childPaperPotential, orientedComponentPotential]

/-- The source `potential.dif` identity for the outer component.  The original
height is the `+` configuration because its odd spin equals the exterior sign
`-1`; the uncentred flip is the `-` configuration. -/
theorem child_source_potential_dif (z : ℤ × ℤ) :
    NestedTent.height z -
      uncenteredComponentFlip NestedTent.height NestedTent.seedChild NestedTent.finite_child z =
        2 * childPaperPotential z :=
  height_sub_uncenteredComponentFlip (-1) NestedTent.height NestedTent.seedChild
    NestedTent.finite_child NestedTent.oddSpin_seedChild z

/-- The same identity after the native origin-normalization, with the nonzero
value `childPaperPotential 0 = 2` retained explicitly. -/
theorem child_normalized_potential_dif (z : ℤ × ℤ) :
    NestedTent.height z -
      componentFlip NestedTent.height NestedTent.seedChild NestedTent.finite_child z =
        2 * (childPaperPotential z - childPaperPotential 0) :=
  height_sub_componentFlip (-1) NestedTent.height NestedTent.seedChild
    NestedTent.finite_child NestedTent.oddSpin_seedChild z

/-- Consecutive actual exterior selected signs reverse exactly. -/
theorem parent_externalSign_reversal :
    evenSpin NestedTent.height (6, 0) = -evenSpin NestedTent.height (4, 0) := by
  norm_num [NestedTent.evenSpin_east_six, NestedTent.evenSpin_east_four]

/-- The corrected two-component geometry.  Unlike the older obstruction
client, its interiors are the actual Jordan bounded sides and its signs are
read from the actual opposite-spin circuits.  Potentials and dual fills remain
the native ones; no nesting or strict-fill field is hidden in this definition. -/
noncomputable def actualNestedGeometry :
    Components.Geometry (Fin 2) (ℝ × ℝ) (ℤ × ℤ) where
  toAmbient := Components.integerToPlane
  potential i := componentPotential NestedTent.height (NestedTent.pairSeed i)
    (NestedTent.pairFinite i)
  fill i := planeFill NestedTent.height (NestedTent.pairSeed i) (NestedTent.pairFinite i)
  interior := ![
    boundedComplementInterior
      (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit),
    boundedComplementInterior
      (agreementCircuitPolygon NestedTent.signedCircuit_childExternalCircuit)]
  boundarySign := ![1, -1]
  boundarySign_values i := by fin_cases i <;> norm_num
  fill_bounded i := planeFill_bounded NestedTent.height (NestedTent.pairSeed i)
    (NestedTent.pairFinite i)

/-- The parent order really is strict inclusion of the source Jordan
interiors, not inclusion of the earlier substitute metric balls. -/
theorem actualNestedGeometry_inner_prec_child : actualNestedGeometry.Prec 0 1 :=
  inner_externalInterior_ssubset_child

/-- The two external boundaries form a total nesting order. -/
theorem actualNestedGeometry_total_nested {c d : Fin 2} :
    c = d ∨ actualNestedGeometry.Prec c d ∨ actualNestedGeometry.Prec d c := by
  fin_cases c <;> fin_cases d
  · exact Or.inl rfl
  · exact Or.inr (Or.inl actualNestedGeometry_inner_prec_child)
  · exact Or.inr (Or.inr actualNestedGeometry_inner_prec_child)
  · exact Or.inl rfl

/-- Both actual physical components affect the common inner odd face, the
inner one is the immediate predecessor, and the exterior signs reverse. -/
theorem actualNestedGeometry_consecutive_and_sign_reversal :
    actualNestedGeometry.ConsecutiveAt NestedTent.seedInner 0 1 ∧
      actualNestedGeometry.boundarySign 1 = -actualNestedGeometry.boundarySign 0 := by
  have hi : actualNestedGeometry.Active 0 NestedTent.seedInner := by
    exact NestedTent.inner_active_at_seedInner
  have hc : actualNestedGeometry.Active 1 NestedTent.seedInner := by
    exact NestedTent.child_active_at_seedInner
  constructor
  · refine ⟨hi, hc, actualNestedGeometry_inner_prec_child, ?_⟩
    intro e he hbetween
    fin_cases e
    · exact hbetween.1.2 Set.Subset.rfl
    · exact hbetween.2.2 Set.Subset.rfl
  · rfl

end NestedParentExternalBoundary
end SquareIce
