import SquareIce.TorusLimit.AdaptedProfileOrderedUpdate

/-!
# Supported finite laws and zero-off-support heat-bath dynamics

A `SupportedFiniteLaw` is nonnegative on a finite ambient type, strictly
positive exactly on an explicitly named support, and zero off that support.
Its total mass need not be one.  The normalized law on the support subtype is
positive, so the existing irreducible heat-bath convergence theorem applies
there.  The results below transport that theorem back to the ambient type
without changing any raw one-coordinate kernel.
-/

open scoped BigOperators Topology
open Filter

namespace SquareIce.TorusLimit

open PositiveFiniteLaw

noncomputable section

local instance supportedFiniteLawPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- A nonnegative finite weight with an explicit exact support.  No mass is
assigned to an empty support; constructions using the normalized law require
`Nonempty (State μ)` explicitly. -/
structure SupportedFiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  support : Ω → Prop
  weight_nonneg : ∀ x, 0 ≤ weight x
  weight_pos : ∀ x, support x → 0 < weight x
  weight_eq_zero : ∀ x, ¬ support x → weight x = 0

namespace SupportedFiniteLaw

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- The actual supported states, not the whole ambient type. -/
abbrev State (μ : SupportedFiniteLaw Ω) := Subtype μ.support

/-- Sum over supported states equals the ambient sum for a function which
vanishes off support. -/
theorem sum_state_of_eq_zero (μ : SupportedFiniteLaw Ω)
    (F : Ω → ℝ) (hF : ∀ x, ¬ μ.support x → F x = 0) :
    (∑ x : State μ, F x.1) = ∑ x, F x := by
  classical
  have hsub := Finset.sum_subtype (p := μ.support) (F := inferInstance)
    (Finset.univ.filter μ.support)
    (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) F
  change (∑ x : Subtype μ.support, F x.1) = ∑ x, F x
  rw [← hsub, Finset.sum_filter]
  symm
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : μ.support x
  · simp [hx]
  · simp [hx, hF x hx]

/-- The unnormalized supported total mass. -/
def normalization (μ : SupportedFiniteLaw Ω) [Nonempty (State μ)] : ℝ :=
  ∑ x : State μ, μ.weight x.1

lemma normalization_pos (μ : SupportedFiniteLaw Ω) [Nonempty (State μ)] :
    0 < normalization μ := by
  exact Finset.sum_pos (fun x _ => μ.weight_pos x.1 x.2) Finset.univ_nonempty

lemma normalization_eq_ambient_sum (μ : SupportedFiniteLaw Ω) [Nonempty (State μ)] :
    normalization μ = ∑ x, μ.weight x := by
  exact sum_state_of_eq_zero μ μ.weight μ.weight_eq_zero

/-- The strictly positive normalized law on the exact support subtype. -/
def toPositive (μ : SupportedFiniteLaw Ω) [Nonempty (State μ)] :
    PositiveFiniteLaw (State μ) where
  weight x := μ.weight x.1 / normalization μ
  weight_pos x := div_pos (μ.weight_pos x.1 x.2) (normalization_pos μ)
  sum_weight := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (normalization_pos μ))

/-- The raw and normalized supported fibre kernels are exactly equal. -/
theorem fiberKernel_toPositive (μ : SupportedFiniteLaw Ω) [Nonempty (State μ)]
    (outside : Ω → Ω → Prop) (x y : State μ) :
    fiberKernel μ.toPositive.weight (fun a b : State μ => outside a.1 b.1) x y =
      fiberKernel μ.weight outside x.1 y.1 := by
  change fiberKernel (fun z : State μ => μ.weight z.1 / normalization μ)
    (fun a b : State μ => outside a.1 b.1) x y = _
  rw [fiberKernel_div_const (fun z : State μ => μ.weight z.1)
    (fun a b : State μ => outside a.1 b.1)
    (normalization μ) (ne_of_gt (normalization_pos μ)) x y]
  unfold fiberKernel fiberNorm fiberWeight
  rw [sum_state_of_eq_zero μ
    (fun z => if outside x.1 z then μ.weight z else 0)
    (fun z hz => by simp [μ.weight_eq_zero z hz])]

/-- A raw fibre kernel has no mass at a forbidden target. -/
lemma fiberKernel_eq_zero_offSupport (μ : SupportedFiniteLaw Ω)
    (outside : Ω → Ω → Prop) (x y : Ω) (hy : ¬ μ.support y) :
    fiberKernel μ.weight outside x y = 0 := by
  simp [fiberKernel, fiberWeight, μ.weight_eq_zero y hy]

/-- One update agrees with the update on the support whenever its source is
zero off support. -/
lemma heatBathStep_toPositive (μ : SupportedFiniteLaw Ω) [Nonempty (State μ)]
    (outside : Ω → Ω → Prop) (source : Ω → ℝ)
    (hsource : ∀ x, ¬ μ.support x → source x = 0) (y : State μ) :
    heatBathStep μ.toPositive.weight (fun a b : State μ => outside a.1 b.1)
        (fun x => source x.1) y =
      heatBathStep μ.weight outside source y.1 := by
  unfold heatBathStep
  calc
    (∑ x : State μ, source x.1 *
        fiberKernel μ.toPositive.weight (fun a b : State μ => outside a.1 b.1) x y) =
        ∑ x : State μ, source x.1 * fiberKernel μ.weight outside x.1 y.1 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [fiberKernel_toPositive]
    _ = ∑ x, source x * fiberKernel μ.weight outside x y.1 := by
      exact sum_state_of_eq_zero μ
        (fun x => source x * fiberKernel μ.weight outside x y.1)
        (fun x hx => by simp [hsource x hx])

lemma heatBathStep_eq_zero_offSupport (μ : SupportedFiniteLaw Ω)
    (outside : Ω → Ω → Prop) (source : Ω → ℝ) (y : Ω) (hy : ¬ μ.support y) :
    heatBathStep μ.weight outside source y = 0 := by
  unfold heatBathStep
  apply Finset.sum_eq_zero
  intro x _
  simp [fiberKernel_eq_zero_offSupport μ outside x y hy]

/-- Support is conserved by every finite scheduled raw run. -/
theorem iterateUpdates_eq_zero_offSupport (μ : SupportedFiniteLaw Ω)
    (outside : ι → Ω → Ω → Prop) (schedule : ℕ → ι) (source : Ω → ℝ)
    (hsource : ∀ x, ¬ μ.support x → source x = 0) (n : ℕ)
    (y : Ω) (hy : ¬ μ.support y) :
    iterateUpdates μ.weight outside schedule source n y = 0 := by
  induction n with
  | zero => exact hsource y hy
  | succ n ih =>
    exact heatBathStep_eq_zero_offSupport μ (outside (schedule n))
      (iterateUpdates μ.weight outside schedule source n) y hy

/-- Exact finite-time transport from the support subtype to the common
ambient type. -/
theorem iterateUpdates_toPositive (μ : SupportedFiniteLaw Ω) [Nonempty (State μ)]
    (outside : ι → Ω → Ω → Prop) (schedule : ℕ → ι) (source : Ω → ℝ)
    (hsource : ∀ x, ¬ μ.support x → source x = 0) (n : ℕ) (y : State μ) :
    iterateUpdates μ.toPositive.weight
        (fun v (a b : State μ) => outside v a.1 b.1) schedule
        (fun x => source x.1) n y =
      iterateUpdates μ.weight outside schedule source n y.1 := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    change heatBathStep μ.toPositive.weight
      (fun a b : State μ => outside (schedule n) a.1 b.1)
      (iterateUpdates μ.toPositive.weight
        (fun v (a b : State μ) => outside v a.1 b.1) schedule
        (fun x => source x.1) n) y =
      heatBathStep μ.weight (outside (schedule n))
        (iterateUpdates μ.weight outside schedule source n) y.1
    have hfun : iterateUpdates μ.toPositive.weight
        (fun v (a b : State μ) => outside v a.1 b.1) schedule
        (fun x => source x.1) n =
        (fun x : State μ => iterateUpdates μ.weight outside schedule source n x.1) := by
      funext x
      exact ih x
    rw [hfun]
    exact heatBathStep_toPositive μ (outside (schedule n))
      (iterateUpdates μ.weight outside schedule source n)
      (fun x hx => iterateUpdates_eq_zero_offSupport μ outside schedule source
        hsource n x hx) y

lemma pointMass_eq_zero_offSupport (μ : SupportedFiniteLaw Ω) (x : State μ)
    (y : Ω) (hy : ¬ μ.support y) : pointMass x.1 y = 0 := by
  have hyx : y ≠ x.1 := by
    intro h
    subst y
    exact hy x.2
  simp [pointMass, hyx]

lemma pointMass_state (μ : SupportedFiniteLaw Ω) (x : State μ) :
    pointMass x = (fun y : State μ => pointMass x.1 y.1) := by
  funext y
  by_cases h : y = x
  · subst y
    simp [pointMass]
  · have hv : y.1 ≠ x.1 := fun hv => h (Subtype.ext hv)
    simp [pointMass, h, hv]

lemma toPositive_expectation (μ : SupportedFiniteLaw Ω) [Nonempty (State μ)]
    (F : Ω → ℝ) :
    (∑ x : State μ, μ.toPositive.weight x * F x.1) =
      (∑ x, μ.weight x * F x) / ∑ x, μ.weight x := by
  change (∑ x : State μ, (μ.weight x.1 / normalization μ) * F x.1) = _
  calc
    (∑ x : State μ, (μ.weight x.1 / normalization μ) * F x.1) =
        (∑ x : State μ, μ.weight x.1 * F x.1) / normalization μ := by
      simp_rw [div_mul_eq_mul_div]
      rw [Finset.sum_div]
    _ = (∑ x, μ.weight x * F x) / normalization μ := by
      rw [sum_state_of_eq_zero μ (fun x => μ.weight x * F x)
        (fun x hx => by simp [μ.weight_eq_zero x hx])]
    _ = _ := by rw [normalization_eq_ambient_sum]

/-- **Zero-off-support point-mass convergence.**  Irreducibility is required
only for the actual supported states.  The limit is normalized by the actual
raw total, and every finite-time raw kernel is unchanged. -/
theorem tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_irreducible
    (μ : SupportedFiniteLaw Ω) [Nonempty (State μ)]
    (outside : ι → Ω → Ω → Prop)
    (hrefl : ∀ v x, outside v x x)
    (hsymm : ∀ v {x y}, outside v x y → outside v y x)
    (htrans : ∀ v {x y z}, outside v x y → outside v y z → outside v x z)
    {schedule : ℕ → ι} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hirr : UpdateIrreducible schedule
      (fun v (a b : State μ) => outside v a.1 b.1))
    (x : State μ) (F : Ω → ℝ) :
    Tendsto (fun k => ∑ y,
      iterateUpdates μ.weight outside schedule (pointMass x.1) k y * F y)
      atTop (𝓝 ((∑ y, μ.weight y * F y) / ∑ y, μ.weight y)) := by
  have hzero := pointMass_eq_zero_offSupport μ x
  have hconv := PositiveFiniteLaw.tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_irreducible
    μ.toPositive
    (fun v a => hrefl v a.1)
    (fun v {a b} h => hsymm v (x := a.1) (y := b.1) h)
    (fun v {a b c} hxy hyz =>
      htrans v (x := a.1) (y := b.1) (z := c.1) hxy hyz)
    hT hperiod hirr x (fun y : State μ => F y.1)
  have hpm : pointMass x = (fun y : State μ => pointMass x.1 y.1) :=
    pointMass_state μ x
  rw [hpm] at hconv
  have hseq : (fun k => ∑ y : State μ,
      iterateUpdates μ.toPositive.weight
        (fun v (a b : State μ) => outside v a.1 b.1) schedule
        (fun z => pointMass x.1 z.1) k y * F y.1) =
      (fun k => ∑ y, iterateUpdates μ.weight outside schedule
        (pointMass x.1) k y * F y) := by
    funext k
    calc
      (∑ y : State μ, iterateUpdates μ.toPositive.weight
          (fun v (a b : State μ) => outside v a.1 b.1) schedule
          (fun z => pointMass x.1 z.1) k y * F y.1) =
          ∑ y : State μ, iterateUpdates μ.weight outside schedule
            (pointMass x.1) k y.1 * F y.1 := by
        apply Finset.sum_congr rfl
        intro y _
        rw [iterateUpdates_toPositive μ outside schedule (pointMass x.1) hzero k y]
      _ = _ := sum_state_of_eq_zero μ
        (fun y => iterateUpdates μ.weight outside schedule (pointMass x.1) k y * F y)
        (fun y hy => by simp [iterateUpdates_eq_zero_offSupport μ outside schedule
          (pointMass x.1) hzero k y hy])
  rw [hseq, toPositive_expectation] at hconv
  exact hconv

/-- A periodic block which is strictly positive between every pair of actual
supported states.  Its entries are the unchanged raw ambient iterates. -/
theorem exists_periodic_positive_block_of_irreducible
    (μ : SupportedFiniteLaw Ω) [Nonempty (State μ)]
    (outside : ι → Ω → Ω → Prop) (hrefl : ∀ v x, outside v x x)
    {schedule : ℕ → ι} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hirr : UpdateIrreducible schedule
      (fun v (a b : State μ) => outside v a.1 b.1)) :
    ∃ L : ℕ, 0 < L ∧ (∀ j, schedule (j + L) = schedule j) ∧
      ∀ x y : State μ, 0 < iterateUpdates μ.weight outside schedule
        (pointMass x.1) L y.1 := by
  obtain ⟨L, hL, hperiodL, hblock⟩ :=
    PositiveFiniteLaw.exists_periodic_positive_block_of_irreducible μ.toPositive
      (fun v a => hrefl v a.1) hT hperiod hirr
  refine ⟨L, hL, hperiodL, ?_⟩
  intro x y
  have h := hblock x y
  have hpm : pointMass x = (fun z : State μ => pointMass x.1 z.1) :=
    pointMass_state μ x
  rw [hpm] at h
  rw [iterateUpdates_toPositive μ outside schedule (pointMass x.1)
    (pointMass_eq_zero_offSupport μ x) L y] at h
  exact h

/-- Static connectivity on supported states also suffices when every
coordinate is visited cofinally. -/
theorem tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_updateConnected
    (μ : SupportedFiniteLaw Ω) [Nonempty (State μ)]
    (outside : ι → Ω → Ω → Prop)
    (hrefl : ∀ v x, outside v x x)
    (hsymm : ∀ v {x y}, outside v x y → outside v y x)
    (htrans : ∀ v {x y z}, outside v x y → outside v y z → outside v x z)
    {schedule : ℕ → ι} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hfair : CofinalSchedule schedule)
    (hconn : UpdateConnected (fun v (a b : State μ) => outside v a.1 b.1))
    (x : State μ) (F : Ω → ℝ) :
    Tendsto (fun k => ∑ y,
      iterateUpdates μ.weight outside schedule (pointMass x.1) k y * F y)
      atTop (𝓝 ((∑ y, μ.weight y * F y) / ∑ y, μ.weight y)) := by
  apply tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_irreducible
    μ outside hrefl hsymm htrans hT hperiod
  exact updateIrreducible_of_cofinalSchedule_of_updateConnected
    (fun v a => hrefl v a.1) hfair hconn

end SupportedFiniteLaw

end
end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.SupportedFiniteLaw.tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_irreducible
#print axioms SquareIce.TorusLimit.SupportedFiniteLaw.exists_periodic_positive_block_of_irreducible
#print axioms SquareIce.TorusLimit.SupportedFiniteLaw.tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_updateConnected
