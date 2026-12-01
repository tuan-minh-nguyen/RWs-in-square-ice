import SquareIce.TorusLimit.TorusHeightRepresentatives

/-!
# Local arrow replacements on a square torus

A full-plane ice configuration that agrees with a periodic lift outside a
finite set of starting vertices defines an ice configuration on a large
torus. Its lift agrees with the full-plane replacement on any fixed finite
set of vertices when reduction modulo the period separates the relevant
vertices.
-/

open Filter MeasureTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

private def arrowOfInt (a : ℤ) : Arrow :=
  if a = 1 then .forward else .backward

private theorem arrowIntValue_injective : Function.Injective arrowIntValue := by
  intro a b h
  cases a <;> cases b <;> first | rfl | simp [arrowIntValue] at h

private theorem arrowIntValue_arrowOfInt (ω : Environment) (i : Axis) (x : Lattice) :
    arrowIntValue (arrowOfInt (arrow i ω x)) = arrow i ω x := by
  rcases arrow_pm i ω x with h | h <;> simp [arrowOfInt, h, arrowIntValue]

private def intSumIndices : ℤ → Finset ℤ
  | .ofNat n => (Finset.range n).image (fun k : ℕ => (k : ℤ))
  | .negSucc n => (Finset.range (n + 1)).image (fun k : ℕ => -((k : ℤ) + 1))

private theorem intSum_eq_of_agree {a b : ℤ → ℤ} (n : ℤ)
    (h : ∀ j ∈ intSumIndices n, a j = b j) : intSum a n = intSum b n := by
  cases n with
  | ofNat n =>
    rw [intSum_ofNat, intSum_ofNat]
    exact Finset.sum_congr rfl (fun j hj => h _ (Finset.mem_image_of_mem _ hj))
  | negSucc n =>
    rw [intSum_negSucc, intSum_negSucc]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => h _ (Finset.mem_image_of_mem _ hj))

private def heightArrowSites (z : Lattice) : Finset Lattice :=
  ((intSumIndices z.2).image (fun j => ((0, j) : Lattice) + (0, 1))) ∪
    ((intSumIndices z.1).image (fun i => ((i, z.2) : Lattice) + (1, 0)))

/-- For any finite set of height evaluations, a fixed finite set of arrow
evaluations determines all their values in the origin normalization. -/
theorem exists_arrowSites_for_normalizedHeight (J : Finset Lattice) :
    ∃ I : Finset Lattice, ∀ ω η : Environment,
      (∀ x ∈ I, ∀ i : Axis, arrow i ω x = arrow i η x) →
      ∀ z ∈ J, normalizedHeight ω z = normalizedHeight η z := by
  refine ⟨J.biUnion heightArrowSites, ?_⟩
  intro ω η h z hz
  change intSum (fun j => verticalForm ω (0, j)) z.2 +
      intSum (fun j => horizontalForm ω (j, z.2)) z.1 =
    intSum (fun j => verticalForm η (0, j)) z.2 +
      intSum (fun j => horizontalForm η (j, z.2)) z.1
  congr 1
  · apply intSum_eq_of_agree
    intro j hj
    exact h _ (Finset.mem_biUnion.mpr ⟨z, hz,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)⟩) 0
  · apply intSum_eq_of_agree
    intro j hj
    exact congrArg Neg.neg (h _ (Finset.mem_biUnion.mpr ⟨z, hz,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)⟩) 1)

/-- The two positive steps and all starting vertices of incoming arrows at
vertices affected by the replacement. -/
private def localReplacementSites (S J : Finset Lattice) : Finset Lattice :=
  let A := S ∪ (S.image (· + InfiniteVolume.step 0)) ∪ (S.image (· + InfiniteVolume.step 1))
  J ∪ A ∪ (A.image (· - InfiniteVolume.step 0)) ∪ (A.image (· - InfiniteVolume.step 1))

/-- For every sufficiently large period, a local change to a periodic lift
can be reproduced on its torus and on any fixed finite set of observations. -/
theorem eventually_exists_periodicLocalReplacement (S J : Finset Lattice) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (ω : IceEnvironment (n + 1)) (η : Environment),
      (∀ x ∉ S, ∀ i : Axis, arrow i η x = arrow i (periodicLift ω) x) →
      ∃ w : IceEnvironment (n + 1),
        (∀ x ∈ J, ∀ i : Axis, arrow i (periodicLift w) x = arrow i η x) ∧
        (∀ v ∉ S.image (vertexMod (n + 1)), ∀ i : Axis, w.1.arrow v i = ω.1.arrow v i) := by
  classical
  let A := S ∪ (S.image (· + InfiniteVolume.step 0)) ∪ (S.image (· + InfiniteVolume.step 1))
  let T := localReplacementSites S J
  have hSep : ∀ᶠ n : ℕ in Filter.atTop, Set.InjOn (vertexMod (n + 1)) (↑T : Set Lattice) := by
    apply (T.eventually_all).2
    intro x hx
    apply (T.eventually_all).2
    intro y hy
    by_cases hxy : x = y
    · exact Filter.Eventually.of_forall (fun _ _ => hxy)
    · filter_upwards [Filter.eventually_ge_atTop (2 * l1Distance x y)] with n hn heq
      have hd := torusL1Distance_vertexMod_of_two_mul_lt (n + 1) x y (by omega)
      rw [heq] at hd
      have hzero : l1Distance x y = 0 := by
        simpa [torusL1Distance, cyclicDistance] using hd.symm
      apply False.elim
      apply hxy
      apply Prod.ext <;> simp only [l1Distance] at hzero <;> omega
  filter_upwards [hSep] with n hInj
  intro ω η hOutside
  let changeArrow (v : Vertex (n + 1)) (i : Axis) : Arrow :=
    if h : ∃ x ∈ S, vertexMod (n + 1) x = v then
      arrowOfInt (arrow i η (Classical.choose h))
    else ω.1.arrow v i
  have hPatch (x : Lattice) (hx : x ∈ T) (i : Axis) :
      arrowIntValue (changeArrow (vertexMod (n + 1) x) i) = arrow i η x := by
    unfold changeArrow
    split
    next h =>
      obtain ⟨hy, hval⟩ := Classical.choose_spec h
      have hyT : Classical.choose h ∈ T := by
        simp only [T, localReplacementSites, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl hy))))
      rw [hInj hyT hx hval, arrowIntValue_arrowOfInt]
    next h =>
      have hxS : x ∉ S := fun hxS => h ⟨x, hxS, rfl⟩
      rw [hOutside x hxS i, periodicLift_arrow]
  let c : Configuration (n + 1) := ⟨changeArrow⟩
  have hc : IceConfiguration c := by
    intro v
    by_cases hv : ∃ x ∈ A, vertexMod (n + 1) x = v
    · obtain ⟨x, hx, rfl⟩ := hv
      have hxT : x ∈ T :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
      have hm (i : Axis) : x - InfiniteVolume.step i ∈ T := by
        fin_cases i
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ hx))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
      have hsub (i : Axis) :
          vertexMod (n + 1) x - Environment.Torus.step (n + 1) i =
            vertexMod (n + 1) (x - InfiniteVolume.step i) := by simp
      simp only [IceAt, Fin.sum_univ_two, c, hsub, ← coe_arrowIntValue,
        hPatch x hxT, hPatch _ (hm 0), hPatch _ (hm 1), arrow_zero, arrow_one]
      exact_mod_cast η.ice x
    · have hNoChange (i : Axis) : changeArrow v i = ω.1.arrow v i := by
        apply dif_neg
        rintro ⟨x, hx, heq⟩
        exact hv ⟨x, Finset.mem_union_left _ (Finset.mem_union_left _ hx), heq⟩
      have hNoChangeIn (i : Axis) :
          changeArrow (v - Environment.Torus.step (n + 1) i) i =
            ω.1.arrow (v - Environment.Torus.step (n + 1) i) i := by
        apply dif_neg
        rintro ⟨x, hx, heq⟩
        apply hv
        refine ⟨x + InfiniteVolume.step i, ?_, ?_⟩
        · fin_cases i
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ hx))
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
        · simp [vertexMod_add, heq]
      simpa only [IceAt, c, hNoChange, hNoChangeIn] using ω.2 v
  let w : IceEnvironment (n + 1) := ⟨c, hc⟩
  refine ⟨w, ?_, ?_⟩
  · intro x hx i
    rw [periodicLift_arrow]
    exact hPatch x (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ hx))) i
  · intro v hv i
    change changeArrow v i = ω.1.arrow v i
    apply dif_neg
    rintro ⟨x, hx, heq⟩
    exact hv (Finset.mem_image.mpr ⟨x, hx, heq⟩)

/-- A full-plane involution supported on finitely many starting vertices,
whose updates are determined by finitely many arrows, induces a permutation
on each sufficiently large torus. Its lift implements the involution on
any prescribed finite set of arrow observations. -/
theorem eventually_exists_periodicLocalInvolution
    (T : Environment → Environment) (hT : Function.Involutive T)
    (S I J : Finset Lattice)
    (hOutside : ∀ ω x, x ∉ S → ∀ i : Axis, arrow i (T ω) x = arrow i ω x)
    (hLocal : ∀ ω η, (∀ x ∈ I, ∀ i : Axis, arrow i ω x = arrow i η x) →
      ∀ x ∈ S, ∀ i : Axis, arrow i (T ω) x = arrow i (T η) x) :
    ∀ᶠ n : ℕ in atTop, ∃ e : Equiv.Perm (IceEnvironment (n + 1)),
      ∀ ω x, x ∈ J → ∀ i : Axis,
        arrow i (periodicLift (e ω)) x = arrow i (T (periodicLift ω)) x := by
  classical
  filter_upwards [eventually_exists_periodicLocalReplacement S (S ∪ I ∪ J)] with n hn
  have hpatch (ω : IceEnvironment (n + 1)) :=
    hn ω (T (periodicLift ω)) (hOutside (periodicLift ω))
  let f : IceEnvironment (n + 1) → IceEnvironment (n + 1) :=
    fun ω => Classical.choose (hpatch ω)
  have hf (ω : IceEnvironment (n + 1)) := Classical.choose_spec (hpatch ω)
  have hfInvol : Function.Involutive f := by
    intro ω
    apply Subtype.ext
    apply Configuration.ext
    funext v i
    by_cases hv : v ∈ S.image (vertexMod (n + 1))
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      have hxIn : x ∈ S ∪ I ∪ J := Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      have hmatch :
          arrow i (periodicLift (f (f ω))) x = arrow i (periodicLift ω) x := calc
        _ = arrow i (T (periodicLift (f ω))) x := (hf (f ω)).1 x hxIn i
        _ = arrow i (T (T (periodicLift ω))) x :=
          hLocal _ _ (fun y hy j => (hf ω).1 y
            (Finset.mem_union_left _ (Finset.mem_union_right _ hy)) j) x hx i
        _ = _ := by rw [hT]
      apply arrowIntValue_injective
      simpa only [periodicLift_arrow] using hmatch
    · exact ((hf (f ω)).2 v hv i).trans ((hf ω).2 v hv i)
  refine ⟨⟨f, f, hfInvol, hfInvol⟩, ?_⟩
  intro ω x hx i
  exact (hf ω).1 x (Finset.mem_union_right _ hx) i

/-- Periodization preserves the uniform torus mass of each event with a
fixed finite set of arrow observations, after a local involution. -/
theorem eventually_finiteVolumeMeasure_preimage_eq_of_localInvolution
    (T : Environment → Environment) (hT : Function.Involutive T)
    (hTm : Measurable T) (S I J : Finset Lattice)
    (hOutside : ∀ ω x, x ∉ S → ∀ i : Axis, arrow i (T ω) x = arrow i ω x)
    (hLocal : ∀ ω η, (∀ x ∈ I, ∀ i : Axis, arrow i ω x = arrow i η x) →
      ∀ x ∈ S, ∀ i : Axis, arrow i (T ω) x = arrow i (T η) x)
    {C : Set Environment} (hC : MeasurableSet C)
    (hCLocal : ∀ ω η, (∀ x ∈ J, ∀ i : Axis, arrow i ω x = arrow i η x) →
      (ω ∈ C ↔ η ∈ C)) :
    ∀ᶠ n : ℕ in atTop,
      finiteVolumeMeasure (n + 1) (T ⁻¹' C) = finiteVolumeMeasure (n + 1) C := by
  filter_upwards [eventually_exists_periodicLocalInvolution T hT S I J hOutside hLocal]
    with n hn
  obtain ⟨e, he⟩ := hn
  let μ := uniformMeasure (n + 1)
  have hpre :
      (periodicLift : IceEnvironment (n + 1) → Environment) ⁻¹' (T ⁻¹' C) =
        e ⁻¹' (periodicLift ⁻¹' C) := by
    ext ω
    exact (hCLocal (periodicLift (e ω)) (T (periodicLift ω)) (he ω)).symm
  unfold finiteVolumeMeasure
  rw [Measure.map_apply (measurable_periodicLift _) (hTm hC),
    Measure.map_apply (measurable_periodicLift _) hC, hpre]
  calc
    μ (e ⁻¹' (periodicLift ⁻¹' C)) = (Measure.map e μ) (periodicLift ⁻¹' C) :=
      (Measure.map_apply Measurable.of_discrete ((measurable_periodicLift _) hC)).symm
    _ = μ (periodicLift ⁻¹' C) := by rw [uniformMeasure_map_equiv (n + 1) e]

end SquareIce.TorusLimit
