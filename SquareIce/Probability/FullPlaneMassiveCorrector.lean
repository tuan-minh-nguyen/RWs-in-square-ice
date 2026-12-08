import SquareIce.InfiniteVolume.DirichletEnergy
import SquareIce.Probability.FullPlaneStationaryResponse

/-!
# Massive corrector on the full-plane square-ice environment

We pass from the bounded resolvent on the stationary space to the quenched
equation of Section 2.3 of the manuscript. Since the lattice is countable,
the equation holds at every vertex on one event of full measure.
-/

open Filter Finset MeasureTheory ContinuousLinearMap
open scoped BigOperators ENNReal

namespace SquareIce.FullPlaneWalk

open InfiniteVolume StationaryModel

/-- The quenched generator at a vertex of the full-plane lattice. -/
noncomputable def quenchedGenerator (ω : Environment) (f : Lattice → ℝ) (x : Lattice) : ℝ :=
  ∑ c : Choice, currentRate ω x c * (f (x + spatialJump c) - f x)

theorem quenchedGenerator_add (ω : Environment) (f g : Lattice → ℝ) (x : Lattice) :
    quenchedGenerator ω (fun y => f y + g y) x =
      quenchedGenerator ω f x + quenchedGenerator ω g x := by
  simp only [quenchedGenerator, ← Finset.sum_add_distrib, add_sub_add_comm, mul_add]

theorem quenchedGenerator_translate (ω : Environment) (F : Environment → ℝ) (x : Lattice) :
    quenchedGenerator ω (fun y => F (translate y ω)) x =
      environmentGenerator F (translate x ω) := by
  unfold quenchedGenerator environmentGenerator
  apply Finset.sum_congr rfl
  intro c _
  rw [← currentRate_translate, translate_translate, add_comm (spatialJump c) x]

/-- The linear function `x ↦ xᵢ`. -/
def axisPosition (i : Axis) (x : Lattice) : ℝ :=
  ![(x.1 : ℝ), (x.2 : ℝ)] i

theorem quenchedGenerator_axisPosition (ω : Environment) (i : Axis) (x : Lattice) :
    quenchedGenerator ω (axisPosition i) x = (drift i (translate x ω)).re := by
  rw [quenchedGenerator, Fintype.sum_prod_type]
  fin_cases i <;>
    simp [axisPosition, spatialJump, currentRate, currentForwardRate, currentBackwardRate,
      Fin.sum_univ_two, drift, step, arrow_translate, sub_eq_add_neg, add_comm] <;> ring

variable (D : StationaryModel)

/-- We evaluate the real representative of the massive resolvent at the
translated environment. -/
noncomputable def massiveCorrector {lambda : ℝ} (hlambda : 0 < lambda) (i : Axis)
    (ω : Environment) (x : Lattice) : ℝ :=
  (D.resolventEquiv hlambda (D.phi i) (translate x ω)).re

private theorem massiveResolvent_eq {lambda : ℝ} (hlambda : 0 < lambda) (i : Axis) :
    (lambda : ℂ) • D.resolventEquiv hlambda (D.phi i) - D.G (D.resolventEquiv hlambda (D.phi i)) =
      D.phi i := by
  simpa only [sub_apply, smul_apply,
    ContinuousLinearMap.id_apply] using D.resolventEquiv_spec hlambda (D.phi i)

theorem integral_massiveCorrector {lambda : ℝ} (hlambda : 0 < lambda) (i : Axis)
    (hrev : MeasurePreserving (reverse : Environment → Environment) D.π D.π) :
    ∫ ω, massiveCorrector D hlambda i ω 0 ∂D.π = 0 := by
  let u := D.resolventEquiv hlambda (D.phi i)
  have h := congrArg D.expectation (massiveResolvent_eq D hlambda i)
  change D.expectation ((lambda : ℂ) • u - D.G u) = D.expectation (D.phi i) at h
  rw [map_sub, map_smul, D.expectation_G, sub_zero, D.expectation_phi hrev i,
    smul_eq_mul] at h
  have hmean : D.expectation u = 0 :=
    (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hlambda.ne')
  have hu : Integrable (fun ω => u ω) D.π := (Lp.memLp u).integrable (by norm_num)
  simpa [massiveCorrector, u, ← D.expectation_apply, hmean] using
    (integral_re hu)

private theorem massiveResolvent_ae {lambda : ℝ} (hlambda : 0 < lambda) (i : Axis) :
    ∀ᵐ ω ∂D.π, lambda * massiveCorrector D hlambda i ω 0 -
      environmentGenerator (fun η => massiveCorrector D hlambda i η 0) ω = (drift i ω).re := by
  let u := D.resolventEquiv hlambda (D.phi i)
  have hgen : D.G u =ᵐ[D.π] complexEnvironmentGenerator (fun ω => u ω) := D.coeFn_G u
  filter_upwards [Lp.coeFn_sub ((lambda : ℂ) • u) (D.G u), Lp.coeFn_smul (lambda : ℂ) u,
    hgen, D.coeFn_phi i] with ω hsub hsmul hG hphi
  have h := congrArg (fun v : D.H => v ω) (massiveResolvent_eq D hlambda i)
  change ((lambda : ℂ) • u - D.G u) ω = D.phi i ω at h
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hG, hphi] at h
  simpa [massiveCorrector, u, Complex.sub_re, Complex.mul_re, complexEnvironmentGenerator_re]
    using congrArg Complex.re h

theorem quenchedGenerator_massiveCorrector {lambda : ℝ} (hlambda : 0 < lambda) (i : Axis)
    (ω : Environment) (x : Lattice) :
    quenchedGenerator ω (massiveCorrector D hlambda i ω) x =
      environmentGenerator (fun η => massiveCorrector D hlambda i η 0) (translate x ω) := by
  unfold massiveCorrector
  simp only [translate_zero]
  exact quenchedGenerator_translate ω (fun η => (D.resolventEquiv hlambda (D.phi i) η).re) x

/-- The resolvent equation holds at every vertex for almost every environment. -/
theorem ae_massiveCorrector_equation {lambda : ℝ} (hlambda : 0 < lambda) (i : Axis) :
    ∀ᵐ ω ∂D.π, ∀ x : Lattice,
      lambda * massiveCorrector D hlambda i ω x -
        quenchedGenerator ω (fun y => axisPosition i y + massiveCorrector D hlambda i ω y) x =
        0 := by
  filter_upwards [ae_all_iff.mpr (fun x : Lattice => D.ae_translate x
    (massiveResolvent_ae D hlambda i))] with ω hω
  intro x
  rw [quenchedGenerator_add, quenchedGenerator_axisPosition, quenchedGenerator_massiveCorrector]
  have hshift : massiveCorrector D hlambda i (translate x ω) 0 = massiveCorrector D hlambda i ω x := by
    simp [massiveCorrector]
  have h := hω x
  rw [hshift] at h
  linarith

end SquareIce.FullPlaneWalk
