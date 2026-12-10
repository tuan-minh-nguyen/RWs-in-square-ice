import SquareIce.Probability.DCKMOSlitExcursion

/-!
# Reflection of the left excursion

Reflection in a vertical column maps the left excursion to the right
excursion. It preserves the exact uniform height law and the
checkerboard parity, as in DCKMO Lemma 3.5 (DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinkaPlanarFKG SquareIce.DCKMOQuadParity SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- Reflection in the vertical axis preserves the two endpoint rows and the
clipping condition. -/
def ClippedStripCrossing.reflectVertical {n : ℕ} (p : ClippedStripCrossing n) :
    ClippedStripCrossing n where
  start := verticalFaceReflection 0 p.start
  finish := verticalFaceReflection 0 p.finish
  walk := p.walk.map (latticeGraphVerticalReflection 0).toHom
  start_row := p.start_row
  finish_row := p.finish_row
  isPath := p.isPath.map (latticeGraphVerticalReflection 0).injective
  rows x hx := p.rows (verticalFaceReflection 0 x) ((mem_walk_map_verticalReflection_support p.walk 0 x).mp hx)
  bottom x hx hy := by
    have he := p.bottom _ ((mem_walk_map_verticalReflection_support p.walk 0 x).mp hx) hy
    simpa only [verticalFaceReflection_involutive] using congrArg (verticalFaceReflection 0) he
  top x hx hy := by
    have he := p.top _ ((mem_walk_map_verticalReflection_support p.walk 0 x).mp hx) hy
    simpa only [verticalFaceReflection_involutive] using congrArg (verticalFaceReflection 0) he

private theorem reflection_faceDomain_iff {V W : Set Lattice}
    (hVW : ∀ x, verticalPrimalReflection 0 x ∈ W ↔ x ∈ V) (x : Lattice) :
    verticalFaceReflection 0 x ∈ generatedFaceDomain W ↔ x ∈ generatedFaceDomain V := by
  constructor
  · rintro ⟨p, hp, hpW⟩
    have he := verticalPrimalReflection_involutive 0 p
    exact ⟨verticalPrimalReflection 0 p,
      (verticalReflection_mem_faceCorners_iff 0 _ x).mp (by rwa [he]),
      (hVW _).mp (by rwa [he])⟩
  · rintro ⟨p, hp, hpV⟩
    exact ⟨verticalPrimalReflection 0 p, (verticalReflection_mem_faceCorners_iff 0 p x).mpr hp,
      (hVW p).mpr hpV⟩

private def reflection_faceEquiv {V W : Set Lattice}
    (hVW : ∀ x, verticalPrimalReflection 0 x ∈ W ↔ x ∈ V) :
    generatedFaceDomain V ≃ generatedFaceDomain W where
  toFun x := ⟨verticalFaceReflection 0 x.1, (reflection_faceDomain_iff hVW x.1).mpr x.2⟩
  invFun y := ⟨verticalFaceReflection 0 y.1, (reflection_faceDomain_iff hVW _).mp (by simpa only
    [verticalFaceReflection_involutive] using y.2)⟩
  left_inv x := Subtype.ext (verticalFaceReflection_involutive 0 x.1)
  right_inv y := Subtype.ext (verticalFaceReflection_involutive 0 y.1)

private theorem reflection_faceEquiv_boundary {V W : Set Lattice}
    (hVW : ∀ x, verticalPrimalReflection 0 x ∈ W ↔ x ∈ V) (x : generatedFaceDomain V) :
    reflection_faceEquiv hVW x ∈ generatedFaceBoundary W ↔ x ∈ generatedFaceBoundary V := by
  change (¬ faceCorners (verticalFaceReflection 0 x.1) ⊆ W) ↔ ¬ faceCorners x.1 ⊆ V
  apply not_congr
  constructor
  · intro h p hp
    exact (hVW p).mp (h ((verticalReflection_mem_faceCorners_iff 0 p x.1).mpr hp))
  · intro h p hp
    have he := verticalPrimalReflection_involutive 0 p
    have hp' := (verticalReflection_mem_faceCorners_iff 0 (verticalPrimalReflection 0 p) x.1).mp (by rwa [he])
    have hm := (hVW _).mpr (h hp')
    rwa [he] at hm

private theorem reflection_faceEquiv_adj {V W : Set Lattice}
    (hVW : ∀ x, verticalPrimalReflection 0 x ∈ W ↔ x ∈ V)
    (x y : generatedFaceDomain V) :
    (generatedFaceGraph W).Adj (reflection_faceEquiv hVW x) (reflection_faceEquiv hVW y) ↔
      (generatedFaceGraph V).Adj x y := by
  constructor
  · rintro ⟨h, p, hpx, hpy, hp⟩
    have he := verticalPrimalReflection_involutive 0 p
    exact ⟨(latticeGraphVerticalReflection 0).map_rel_iff.mp h, verticalPrimalReflection 0 p,
      (verticalReflection_mem_faceCorners_iff 0 _ x.1).mp (by rwa [he]),
      (verticalReflection_mem_faceCorners_iff 0 _ y.1).mp (by rwa [he]),
      (hVW _).mp (by rwa [he])⟩
  · rintro ⟨h, p, hpx, hpy, hp⟩
    exact ⟨(latticeGraphVerticalReflection 0).map_rel_iff.mpr h, verticalPrimalReflection 0 p,
      (verticalReflection_mem_faceCorners_iff 0 p x.1).mpr hpx,
      (verticalReflection_mem_faceCorners_iff 0 p y.1).mpr hpy, (hVW p).mpr hp⟩

private theorem reflection_parity (x : Lattice) :
    ((verticalFaceReflection 0 x).1 + (verticalFaceReflection 0 x).2) % 2 =
      (x.1 + x.2) % 2 := by
  change (2 * 0 - x.1 + x.2) % 2 = (x.1 + x.2) % 2
  omega

private def reflection_heightEquiv {V W : Set Lattice}
    (hVW : ∀ x, verticalPrimalReflection 0 x ∈ W ↔ x ∈ V) (ξ : generatedFaceDomain V → ℤ) :
    ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) ξ ≃
      ExactBoundaryHeight (generatedFaceGraph W) (fun x => x.1.1 + x.1.2) (generatedFaceBoundary W)
        (ξ ∘ (reflection_faceEquiv hVW).symm) := by
  let e := reflection_faceEquiv hVW
  have he (y : generatedFaceDomain W) : e (e.symm y) = y := e.apply_symm_apply y
  let forward (f : ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) ξ) :
      ExactBoundaryHeight (generatedFaceGraph W) (fun x => x.1.1 + x.1.2)
        (generatedFaceBoundary W) (ξ ∘ e.symm) := by
    refine ⟨f.1 ∘ e.symm, fun x y hadj => ?_, fun y => ?_, fun y hy => ?_⟩
    · apply f.2.1
      apply (reflection_faceEquiv_adj hVW _ _).mp
      change (generatedFaceGraph W).Adj (e (e.symm x)) (e (e.symm y))
      simpa only [he] using hadj
    · exact (f.2.2.1 (e.symm y)).trans (reflection_parity y.1)
    · apply f.2.2.2 _ ((reflection_faceEquiv_boundary hVW _).mp ?_)
      change e (e.symm y) ∈ generatedFaceBoundary W
      simpa only [he] using hy
  let backward (g : ExactBoundaryHeight (generatedFaceGraph W) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary W) (ξ ∘ e.symm)) :
      ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
        (generatedFaceBoundary V) ξ := by
    refine ⟨g.1 ∘ e, fun x y hadj => g.2.1 _ _ ((reflection_faceEquiv_adj hVW x y).mpr hadj),
      fun x => (g.2.2.1 (e x)).trans (reflection_parity x.1), fun x hx => ?_⟩
    exact (g.2.2.2 _ ((reflection_faceEquiv_boundary hVW x).mpr hx)).trans (congrArg ξ (e.symm_apply_apply x))
  refine ⟨forward, backward, ?_, ?_⟩
  · intro f
    exact Subtype.ext (funext fun x => congrArg f.1 (e.symm_apply_apply x))
  · intro g
    exact Subtype.ext (funext fun x => congrArg g.1 (e.apply_symm_apply x))

private theorem reflection_crossing {V W : Set Lattice}
    (hVW : ∀ x, verticalPrimalReflection 0 x ∈ W ↔ x ∈ V)
    (S A B : Set (generatedFaceDomain V)) (P : generatedFaceDomain V → Prop)
    (h : Crossing S A B (planarGraph (generatedFaceDomain V)).Adj P) :
    let e := reflection_faceEquiv hVW
    Crossing (e '' S) (e '' A) (e '' B)
      (planarGraph (generatedFaceDomain W)).Adj (P ∘ e.symm) := by
  intro e
  obtain ⟨p, hn, ha, hb, hpts, hc⟩ := h
  refine ⟨p.map e, by simpa using hn, ?_, ?_, ?_, ?_⟩
  · simpa only [List.head_map] using mem_image_of_mem e ha
  · simpa only [List.getLast_map] using mem_image_of_mem e hb
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨mem_image_of_mem e (hpts x hx).1, by simpa only [Function.comp_apply, Equiv.symm_apply_apply]
      using (hpts x hx).2⟩
  · apply (List.isChain_map e).mpr
    exact hc.imp (fun x y h => (latticeGraphVerticalReflection 0).map_rel_iff.mpr h)

/-- The conditional one-half bound when the right low path reaches
the comparison line to the left of both starting faces. -/
theorem slit_left_excursion_probability_le_half {n : ℕ} {L R : ClippedStripCrossing n}
    (hn : 0 < n) (h₀ : L.start.1 < R.start.1) (h₁ : L.finish.1 ≤ R.finish.1)
    (hLR : L.walk.support.Disjoint R.walk.support)
    {m k : ℤ} (hm : m < L.start.1) (hHit : ∃ x ∈ R.walk.support, x.1 = m)
    {V : Set Lattice} (hV : V = latticeCycleInterior (L.betweenCycle R h₀.le h₁))
    [Fintype (generatedFaceDomain V)] (g : PlanarHeight (generatedFaceDomain V))
    (hk : 44 ≤ k)
    (hlo : ∀ x : generatedFaceDomain V, x.1 ∈ L.walk.support ∨ x.1 ∈ R.walk.support → g.1 x ≤ k / 4)
    (hcap : ∀ x ∈ generatedFaceBoundary V, g.1 x ≤ k)
    [Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) g.1)]
    [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) g.1)]
    (S A B : Set (generatedFaceDomain V))
    (hA : ∀ u ∈ A, u.1.2 = 0 ∧ m < u.1.1 ∧ u.1.1 < R.start.1)
    (hB : ∀ v ∈ B, v.1.2 = n) :
    finiteUniformMass (fun f : ExactBoundaryHeight (generatedFaceGraph V)
        (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) g.1 =>
      Crossing S A B (planarGraph (generatedFaceDomain V)).Adj
        (fun u => (3 * k + 3) / 4 ≤ f.1 u)) ≤ 1 / 2 := by
  classical
  let L' := R.reflectVertical
  let R' := L.reflectVertical
  have h₀' : L'.start.1 < R'.start.1 := by
    change 2 * 0 - R.start.1 < 2 * 0 - L.start.1
    omega
  have h₁' : L'.finish.1 ≤ R'.finish.1 := by
    change 2 * 0 - R.finish.1 ≤ 2 * 0 - L.finish.1
    omega
  have hsL (x : Lattice) : x ∈ L'.walk.support ↔ verticalFaceReflection 0 x ∈ R.walk.support :=
    mem_walk_map_verticalReflection_support R.walk 0 x
  have hsR (x : Lattice) : x ∈ R'.walk.support ↔ verticalFaceReflection 0 x ∈ L.walk.support :=
    mem_walk_map_verticalReflection_support L.walk 0 x
  have hLR' : L'.walk.support.Disjoint R'.walk.support := by
    rw [List.disjoint_left]
    exact fun x hx hy => List.disjoint_left.mp hLR ((hsR x).mp hy) ((hsL x).mp hx)
  let δ := L'.betweenCycle R' h₀'.le h₁'
  let W := latticeCycleInterior δ
  let D := generatedFaceDomain V
  let E := generatedFaceDomain W
  have hrel (x : Lattice) : verticalPrimalReflection 0 x ∈ W ↔ x ∈ V := by
    rw [hV]
    exact latticeCycleInterior_reflectedStripBetweenCycle 0 L.walk R.walk h₀.le h₁
      (L.start_row.trans R.start_row.symm) (L.finish_row.trans R.finish_row.symm)
      (L.betweenCycle_isCycle hn h₀ h₁ hLR).isTrail
      (L'.betweenCycle_isCycle hn h₀' h₁' hLR').isTrail x
  let e := reflection_faceEquiv hrel
  let _ : Fintype E := Fintype.ofEquiv D e
  let g' : PlanarHeight E := by
    refine ⟨g.1 ∘ e.symm, ?_, ?_⟩
    · intro x y hxy
      exact g.2.1 ((latticeGraphVerticalReflection 0).map_rel_iff.mpr hxy)
    · intro x hx
      have he : EvenVertex (e.symm x).1 := Int.even_iff.mpr
        ((reflection_parity x.1).trans (Int.even_iff.mp hx))
      exact g.2.2 _ he
  let C := ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
    (generatedFaceBoundary V) g.1
  let C' := ExactBoundaryHeight (generatedFaceGraph W) (fun x => x.1.1 + x.1.2)
    (generatedFaceBoundary W) g'.1
  let eC : C ≃ C' := reflection_heightEquiv hrel g.1
  let _ : Finite C' := Finite.of_equiv C eC
  let _ : Nonempty C' := Nonempty.map eC inferInstance
  have hm' : R'.start.1 < -m := by
    change 2 * 0 - L.start.1 < -m
    omega
  have hHit' : ∃ x ∈ L'.walk.support, x.1 = -m := by
    obtain ⟨x, hx, hxm⟩ := hHit
    exact ⟨verticalFaceReflection 0 x,
      (hsL _).mpr (by simpa only [verticalFaceReflection_involutive] using hx), by
        change 2 * 0 - x.1 = -m
        omega⟩
  have hlo' (x : E) (hx : x.1 ∈ L'.walk.support ∨ x.1 ∈ R'.walk.support) : g'.1 x ≤ k / 4 := by
    exact hlo (e.symm x) (hx.elim (fun h => .inr ((hsL _).mp h)) (fun h => .inl ((hsR _).mp h)))
  have hcap' (x : E) (hx : x ∈ generatedFaceBoundary W) : g'.1 x ≤ k := by
    apply hcap (e.symm x)
    exact (reflection_faceEquiv_boundary hrel _).mp (by simpa only [e, Equiv.apply_symm_apply] using hx)
  have ha' (u : E) (hu : u ∈ e '' A) :
      u.1.2 = 0 ∧ L'.start.1 < u.1.1 ∧ u.1.1 < -m := by
    obtain ⟨v, hv, rfl⟩ := hu
    have ha := hA v hv
    change v.1.2 = 0 ∧ 2 * 0 - R.start.1 < 2 * 0 - v.1.1 ∧ 2 * 0 - v.1.1 < -m
    omega
  have hb' (v : E) (hv : v ∈ e '' B) : v.1.2 = n := by
    obtain ⟨u, hu, rfl⟩ := hv
    exact hB u hu
  have hr := slit_right_excursion_probability_le_half hn h₀' h₁' hLR' hm' hHit' (V := W) rfl
    g' hk hlo' hcap' (e '' S) (e '' A) (e '' B) ha' hb'
  let P (f : C) := Crossing S A B (planarGraph D).Adj (fun x => (3 * k + 3) / 4 ≤ f.1 x)
  let P' (f : C') := Crossing (e '' S) (e '' A) (e '' B) (planarGraph E).Adj
    (fun x => (3 * k + 3) / 4 ≤ f.1 x)
  have hmap (f : C) (hf : P f) : P' (eC f) :=
    reflection_crossing hrel S A B (fun x => (3 * k + 3) / 4 ≤ f.1 x) hf
  let F (f : {f : C // P f}) : {f : C' // P' f} := ⟨eC f.1, hmap f.1 f.2⟩
  have hinj : Function.Injective F :=
    fun _ _ he => Subtype.ext (eC.injective (congrArg Subtype.val he))
  refine le_trans ?_ hr
  change finiteUniformMass P ≤ finiteUniformMass P'
  unfold finiteUniformMass
  rw [Nat.card_congr eC]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_le_card_of_injective F hinj

end SquareIce.RaySpinka.DCKMOBoundaryPushing
