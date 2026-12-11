import SquareIce.InfiniteVolume.PhaseFaceGradient
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! # Transverse energy on the checkerboard-phase space -/

set_option autoImplicit false

open Filter InnerProductSpace RCLike
open scoped BigOperators InnerProductSpace InnerProduct ComplexConjugate Topology

namespace SquareIce.Analysis.RealRadiusCutoffSpectral

open InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open PhaseAugmented.StreamResolvent.O2ForwardProjection

noncomputable section

private def direction (D : StationaryModel) (i : Fin 2) :
    phaseH D →L[ℂ] PiLp 2 (fun _ : Fin 2 => phaseH D) :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j =>
      if j = i then ContinuousLinearMap.id ℂ (phaseH D) else 0)

private lemma direction_apply (D : StationaryModel) (i j : Fin 2) (u : phaseH D) :
    direction D i u j = if j = i then u else 0 := by
  change (if j = i then ContinuousLinearMap.id ℂ (phaseH D) else 0) u = _
  split_ifs <;> rfl

private lemma norm_direction (D : StationaryModel) (i : Fin 2) (u : phaseH D) :
    ‖direction D i u‖ = ‖u‖ := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, direction_apply, direction_apply]
  fin_cases i <;> simp

private lemma forwardGradient_apply (D : StationaryModel) (u : phaseH D) (i : Fin 2) :
    forwardGradient D u i = phaseDifference D (step i) u := by
  fin_cases i <;> rfl

private lemma direction_inner (D : StationaryModel) (i : Fin 2) (u : phaseH D)
    (v : PiLp 2 (fun _ : Fin 2 => phaseH D)) :
    ⟪direction D i u, v⟫_ℂ = ⟪u, v i⟫_ℂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, direction_apply, direction_apply]
  fin_cases i <;> simp

private lemma forwardGradient_adjoint_direction (D : StationaryModel)
    (i : Fin 2) (u : phaseH D) :
    (forwardGradient D).adjoint (direction D i u) = phaseDifference D (-step i) u := by
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, direction_inner, forwardGradient_apply,
    ← adjoint_phaseDifference, ContinuousLinearMap.adjoint_inner_left]

private lemma gram_forwardGradient_eq (D : StationaryModel) :
    (forwardGradient D).adjoint.comp (forwardGradient D) =
      phaseGram (phaseDifference D (step 0)) + phaseGram (phaseDifference D (step 1)) := by
  apply ContinuousLinearMap.ext
  intro u
  have h : forwardGradient D u = direction D 0 (phaseDifference D (step 0) u) +
      direction D 1 (phaseDifference D (step 1) u) := by
    ext i : 1
    rw [forwardGradient_apply]
    fin_cases i <;> simp [direction_apply]
  simp only [phaseGram, ContinuousLinearMap.comp_apply, h, map_add, add_apply,
    forwardGradient_adjoint_direction, adjoint_phaseDifference]

private lemma difference_comm (D : StationaryModel) (x y : Lattice) :
    (phaseDifference D x).comp (phaseDifference D y) =
      (phaseDifference D y).comp (phaseDifference D x) := by
  simp only [phaseDifference, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, phaseTranslate_comp, add_comm x y]
  abel

private lemma difference_gram_forwardGradient_comm (D : StationaryModel) (x : Lattice)
    (u : phaseH D) :
    phaseDifference D x ((forwardGradient D).adjoint.comp (forwardGradient D) u) =
      (forwardGradient D).adjoint.comp (forwardGradient D) (phaseDifference D x u) := by
  have h (a : Lattice) (v : phaseH D) :
      phaseDifference D x (phaseDifference D a v) =
      phaseDifference D a (phaseDifference D x v) :=
    congrArg (fun A : phaseH D →L[ℂ] phaseH D => A v) (difference_comm D x a)
  simp only [gram_forwardGradient_eq, add_apply, phaseGram, ContinuousLinearMap.comp_apply,
    adjoint_phaseDifference, map_add]
  rw [h (-step 0), h (step 0), h (-step 1), h (step 1)]

private lemma project_direction_gram (D : StationaryModel) (i : Fin 2) (u : phaseH D) :
    (forwardGradient D).range.topologicalClosure.starProjection
      (direction D i ((forwardGradient D).adjoint.comp (forwardGradient D) u)) =
      forwardGradient D (phaseDifference D (-step i) u) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact (forwardGradient D).range.le_topologicalClosure ⟨_, rfl⟩
  · rw [Submodule.orthogonal_closure, ContinuousLinearMap.orthogonal_range]
    change (forwardGradient D).adjoint _ = 0
    rw [map_sub, sub_eq_zero, forwardGradient_adjoint_direction,
      difference_gram_forwardGradient_comm]
    rfl

private lemma project_direction_trace (D : StationaryModel) (u : phaseH D)
    (hu : u ∈ ((forwardGradient D).adjoint.comp (forwardGradient D)).range.topologicalClosure) :
    (∑ i : Fin 2, ‖(forwardGradient D).range.topologicalClosure.starProjection
      (direction D i u)‖ ^ 2) = ‖u‖ ^ 2 := by
  let W := (forwardGradient D).range.topologicalClosure
  have hc (i : Fin 2) :
      Continuous (fun v : phaseH D => ‖W.starProjection (direction D i v)‖ ^ 2) :=
    (continuous_norm.comp (W.starProjection.comp (direction D i)).continuous).pow 2
  have hclosed : IsClosed {v : phaseH D |
      (∑ i : Fin 2, ‖W.starProjection (direction D i v)‖ ^ 2) = ‖v‖ ^ 2} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => hc i) (continuous_norm.pow 2)
  apply closure_minimal (t := {v : phaseH D |
      (∑ i : Fin 2, ‖W.starProjection (direction D i v)‖ ^ 2) = ‖v‖ ^ 2}) _ hclosed hu
  rintro _ ⟨v, rfl⟩
  let A := (forwardGradient D).adjoint.comp (forwardGradient D)
  have he (i : Fin 2) :
      ‖W.starProjection (direction D i (A v))‖ ^ 2 =
        re ⟪A v, phaseDifference D (step i) (phaseDifference D (-step i) v)⟫_ℂ := by
    let Y := direction D i (A v)
    have horth := W.starProjection_inner_eq_zero Y (W.starProjection Y)
      (W.starProjection_apply_mem Y)
    rw [inner_sub_left, sub_eq_zero] at horth
    change ‖W.starProjection Y‖ ^ 2 = _
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← horth]
    dsimp only [Y, W, A]
    rw [project_direction_gram, direction_inner, forwardGradient_apply]
  change (∑ i : Fin 2, ‖W.starProjection (direction D i (A v))‖ ^ 2) = ‖A v‖ ^ 2
  rw [Finset.sum_congr rfl (fun i _ => he i), ← map_sum, ← inner_sum, Fin.sum_univ_two]
  have h (i : Fin 2) :
      phaseDifference D (step i) (phaseDifference D (-step i) v) =
        phaseGram (phaseDifference D (step i)) v := by
    simpa only [phaseGram, ContinuousLinearMap.comp_apply, adjoint_phaseDifference] using
      congrArg (fun B : phaseH D →L[ℂ] phaseH D => B v)
        (difference_comm D (step i) (-step i))
  rw [h 0, h 1, ← add_apply, ← gram_forwardGradient_eq, inner_self_eq_norm_sq]

/-- A lower bound for the projected stream energy in terms of the height
variance and the two nearest-neighbour differences. -/
theorem transverseEnergy_lower_of_mem_dirichlet_range (D : StationaryModel) (u : phaseH D)
    (hu : u ∈ ((forwardGradient D).adjoint.comp (forwardGradient D)).range.topologicalClosure) :
    2 * ‖u‖ ^ 2 - ‖phaseDifference D (-step 0) u‖ ^ 2 -
      ‖phaseDifference D (-step 1) u‖ ^ 2 ≤ transverseEnergy D u := by
  let W := (forwardGradient D).range.topologicalClosure
  have hlower (i j : Fin 2) :
      2 * ‖W.starProjection (direction D i u)‖ ^ 2 -
        ‖phaseDifference D (-step j) u‖ ^ 2 ≤
      ‖W.starProjection (direction D i (u + phaseTranslate D (-step j) u))‖ ^ 2 := by
    let P := W.starProjection.comp (direction D i)
    have h := norm_sub_le (P (u + phaseTranslate D (-step j) u))
      (P (phaseDifference D (-step j) u))
    have he : P (u + phaseTranslate D (-step j) u) - P (phaseDifference D (-step j) u) =
        (2 : ℂ) • P u := by
      simp only [phaseDifference, sub_apply, ContinuousLinearMap.id_apply, map_add, map_sub,
        two_smul]
      abel
    rw [he, norm_smul] at h
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num] at h
    have hh := (pow_le_pow_left₀ (by positivity) h 2)
    have hb : ‖P (phaseDifference D (-step j) u)‖ ≤ ‖phaseDifference D (-step j) u‖ := by
      exact (W.norm_starProjection_apply_le _).trans_eq (norm_direction D i _)
    have hb' := pow_le_pow_left₀ (norm_nonneg _) hb 2
    change 2 * ‖P u‖ ^ 2 - ‖phaseDifference D (-step j) u‖ ^ 2 ≤
      ‖P (u + phaseTranslate D (-step j) u)‖ ^ 2
    nlinarith only [hh, hb', sq_nonneg
      (‖P (u + phaseTranslate D (-step j) u)‖ - ‖P (phaseDifference D (-step j) u)‖)]
  have h1 : streamCurrentOne D u = direction D 1 (u + phaseTranslate D (-step 0) u) := by
    ext i : 1
    fin_cases i <;> simp [direction_apply]
  have h2 : streamCurrentTwo D u = -direction D 0 (u + phaseTranslate D (-step 1) u) := by
    ext i : 1
    fin_cases i <;> simp [direction_apply, sub_eq_add_neg, neg_add_rev, add_comm]
  have ht := project_direction_trace D u hu
  rw [Fin.sum_univ_two] at ht
  unfold transverseEnergy
  rw [h1, h2, map_neg, norm_neg]
  linarith only [ht, hlower 1 0, hlower 0 1]

/-- Orthogonal spaced translates exclude the part invariant under the first
lattice translation. In particular the field is in the closed range of the
stationary Dirichlet operator. -/
private theorem mem_dirichlet_range_of_spaced_translates (D : StationaryModel)
    (u : phaseH D) (M : ℕ)
    (horth : ∀ i j : ℕ, i ≠ j →
      ⟪phaseTranslate D ((i * M : ℕ), 0) u, phaseTranslate D ((j * M : ℕ), 0) u⟫_ℂ = 0) :
    u ∈ ((forwardGradient D).adjoint.comp (forwardGradient D)).range.topologicalClosure := by
  by_cases hu : u = 0
  · rw [hu]
    exact Submodule.zero_mem _
  let A := (forwardGradient D).adjoint.comp (forwardGradient D)
  have hA : A.adjoint = A := by simp [A, ContinuousLinearMap.adjoint_comp]
  have hker := A.orthogonal_ker
  rw [hA] at hker
  change u ∈ A.range.topologicalClosure
  rw [← hker, ContinuousLinearMap.ker_adjoint_comp_self]
  intro w hw
  have hstep : phaseTranslate D (step 0) w = w := by
    have hg : forwardGradient D w = 0 := hw
    have hg₀ := congrArg (fun f : PiLp 2 (fun _ : Fin 2 => phaseH D) => f 0) hg
    simpa only [forwardGradient_zero, PiLp.zero_apply, phaseDifference, sub_apply,
      ContinuousLinearMap.id_apply, sub_eq_zero] using hg₀
  have hinv (k : ℕ) : phaseTranslate D (k, 0) w = w := by
    induction k with
    | zero => exact phaseTranslate_zero_operator D ▸ rfl
    | succ k ih =>
      rw [show ((↑(k + 1) : ℤ), (0 : ℤ)) = (↑k, 0) + step 0 by simp [step_zero],
        ← phaseTranslate_comp, ContinuousLinearMap.comp_apply, hstep, ih]
  let v (i : ℕ) := (↑‖u‖ : ℂ)⁻¹ • phaseTranslateUnitary D ((i * M : ℕ), 0) u
  have hv : Orthonormal ℂ v := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simp [v, norm_smul, norm_inv, norm_ne_zero_iff.mpr hu]
    · have ho : ⟪phaseTranslateUnitary D ((i * M : ℕ), 0) u,
          phaseTranslateUnitary D ((j * M : ℕ), 0) u⟫_ℂ = 0 := horth i j hij
      simp only [v, inner_smul_left, inner_smul_right, ho, mul_zero]
  have he (i : ℕ) : ⟪v i, w⟫_ℂ =
      (starRingEnd ℂ) (↑‖u‖)⁻¹ * ⟪u, w⟫_ℂ := by
    rw [inner_smul_left]
    have hi : phaseTranslateUnitary D ((i * M : ℕ), 0) w = w := hinv (i * M)
    calc
      _ = (starRingEnd ℂ) (↑‖u‖)⁻¹ *
          ⟪phaseTranslateUnitary D ((i * M : ℕ), 0) u,
            phaseTranslateUnitary D ((i * M : ℕ), 0) w⟫_ℂ := by rw [hi]
      _ = _ := by simp
  have hlim := (hv.inner_products_summable w).tendsto_atTop_zero
  simp_rw [he] at hlim
  have hz : ‖(starRingEnd ℂ) (↑‖u‖)⁻¹ * ⟪u, w⟫_ℂ‖ ^ 2 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  have hnon : (starRingEnd ℂ) (↑‖u‖)⁻¹ ≠ 0 := by simp [norm_ne_zero_iff.mpr hu]
  have hz' : ‖(starRingEnd ℂ) (↑‖u‖)⁻¹ * ⟪u, w⟫_ℂ‖ = 0 := by nlinarith only [hz]
  have hzero : ⟪u, w⟫_ℂ = 0 :=
    (mul_eq_zero.mp (norm_eq_zero.mp hz')).resolve_left hnon
  exact inner_eq_zero_symm.mp hzero

/-- The height variance controls the transverse energy once the covariance
vanishes between sufficiently far translates. -/
theorem transverseEnergy_lower_of_spaced_translates (D : StationaryModel)
    (u : phaseH D) (M : ℕ)
    (horth : ∀ i j : ℕ, i ≠ j →
      ⟪phaseTranslate D ((i * M : ℕ), 0) u, phaseTranslate D ((j * M : ℕ), 0) u⟫_ℂ = 0) :
    2 * ‖u‖ ^ 2 - ‖phaseDifference D (-step 0) u‖ ^ 2 -
      ‖phaseDifference D (-step 1) u‖ ^ 2 ≤ transverseEnergy D u :=
  transverseEnergy_lower_of_mem_dirichlet_range D u
    (mem_dirichlet_range_of_spaced_translates D u M horth)

end

end SquareIce.Analysis.RealRadiusCutoffSpectral
