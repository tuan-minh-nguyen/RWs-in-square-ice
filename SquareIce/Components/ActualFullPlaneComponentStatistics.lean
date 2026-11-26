import SquareIce.TorusLimit.WiredRootedSmallScaleMoment
import SquareIce.TorusLimit.ActualComponentPotentialValues
import SquareIce.TorusLimit.SourceInitialDyadicCell
import SquareIce.Components.Moments
import SquareIce.Components.ComponentRadiusInfiniteWeightedFamilyMoments

set_option maxHeartbeats 800000

/-!
# Actual full-plane component count and radius statistics

The finite duplicate-free source count `sourceSameScaleCount` is a genuine
Borel random variable. We prove this without restricting to the almost-sure
finite-component event: finitely many candidate component-equality and
activity predicates form a finite measurable signature, and the quotient
count is a deterministic function of that signature.

The crossing/arm law and the geometric inputs are kept separate. The former
is the unconditional, prefactor-two specialization of DKKLM Lemma 19.1 and
Theorem 19.7 used by the manuscript. The latter are native circuit-trapping
and nested-crossing assertions. Together they give the physical (not
marked-seed) same-scale exponential count tail and all its natural moments.
The radius statement retains `componentRadiusTop` in `ℝ≥0∞`. No Gibbs law or
nesting theorem is manufactured here.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open SquareIce Environment

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

/-- The finite information needed to compute a rooted quotient count. -/
abbrev RootedCountSignature (α : Type*) := (α → α → Prop) × (α → Prop)

/-- Compute a quotient count from a raw finite signature. Invalid signatures
return zero; actual component-equality signatures are always valid. -/
noncomputable def rootedCountFromSignature {α : Type*} [Fintype α]
    (s : RootedCountSignature α) : ℕ := by
  classical
  exact if h : Equivalence s.1 then
    let S : Setoid α := ⟨s.1, h⟩
    Fintype.card {c : Quotient S // s.2 (Quotient.out c)}
  else 0

/-- Component equality and rooted activity on a finite candidate family. -/
def actualRootedCountSignature (h : Lattice → ℤ) (s : Finset Lattice)
    (x : Lattice) (R L : ℝ) : RootedCountSignature (↥s) :=
  (fun a b => complementComponent h a.1 = complementComponent h b.1,
    fun a => RootedActive h a.1 x R L)

/-- The quotient construction is exactly the existing duplicate-free rooted
shell count; no representative or multiplicity convention is changed. -/
theorem rootedCountFromSignature_actual (h : Lattice → ℤ) (s : Finset Lattice)
    (x : Lattice) (R L : ℝ) :
    rootedCountFromSignature (actualRootedCountSignature h s x R L) =
      rootedShellCount h s x R L := by
  classical
  have heq : Equivalence (actualRootedCountSignature h s x R L).1 := by
    exact {
      refl := fun _ => rfl
      symm := fun hab => hab.symm
      trans := fun hab hbc => hab.trans hbc }
  unfold rootedCountFromSignature
  rw [dif_pos heq]
  rfl

/-- Rooted activity is measurable for each odd seed, including its zero value
on an infinite component. -/
theorem measurable_rootedActive {seed : Lattice} (hseed : OddFace seed)
    (x : Lattice) (R L : ℝ) :
    MeasurableSet {ω : Environment |
      RootedActive (normalizedHeight ω) seed x R L} := by
  have hp : Measurable (fun ω : Environment =>
      componentPotentialOrZero (normalizedHeight ω) seed x) :=
    measurable_componentPotentialOrZero seed x
  have hr : Measurable (fun ω : Environment =>
      componentRadiusTop (normalizedHeight ω) seed) :=
    measurable_componentRadiusTop seed hseed
  have hp0 : MeasurableSet {ω : Environment |
      componentPotentialOrZero (normalizedHeight ω) seed x ≠ 0} := by
    exact hp (measurableSet_singleton 0).compl
  have hset : {ω : Environment | RootedActive (normalizedHeight ω) seed x R L} =
      {ω : Environment | componentPotentialOrZero (normalizedHeight ω) seed x ≠ 0} ∩
        ({ω : Environment | ENNReal.ofReal R <
            componentRadiusTop (normalizedHeight ω) seed} ∩
          {ω : Environment | componentRadiusTop (normalizedHeight ω) seed ≤
            ENNReal.ofReal L}) := rfl
  rw [hset]
  exact hp0.inter ((measurableSet_lt measurable_const hr).inter
    (measurableSet_le hr measurable_const))

/-- Membership in an agreement component is an open finite-height-cylinder
event, hence measurable even when the component is infinite. -/
theorem measurableSet_mem_complementComponent (seed z : Lattice) :
    MeasurableSet {ω : Environment |
      z ∈ complementComponent (normalizedHeight ω) seed} :=
  measurableSet_of_heightLocallyPersistent
    (heightLocallyPersistent_mem_complementComponent seed z)

/-- Equality of two arbitrary agreement components is Borel measurable. -/
theorem measurableSet_complementComponent_eq (seed seed' : Lattice) :
    MeasurableSet {ω : Environment |
      complementComponent (normalizedHeight ω) seed =
        complementComponent (normalizedHeight ω) seed'} := by
  let A (z : Lattice) := {ω : Environment |
    z ∈ complementComponent (normalizedHeight ω) seed}
  let B (z : Lattice) := {ω : Environment |
    z ∈ complementComponent (normalizedHeight ω) seed'}
  have hset : {ω : Environment |
      complementComponent (normalizedHeight ω) seed =
        complementComponent (normalizedHeight ω) seed'} =
      ⋂ z : Lattice, (A z ∩ B z) ∪ ((A z)ᶜ ∩ (B z)ᶜ) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro h z
      change (z ∈ complementComponent (normalizedHeight ω) seed ∧
          z ∈ complementComponent (normalizedHeight ω) seed') ∨
        (z ∉ complementComponent (normalizedHeight ω) seed ∧
          z ∉ complementComponent (normalizedHeight ω) seed')
      rw [h]
      by_cases hz : z ∈ complementComponent (normalizedHeight ω) seed'
      · exact Or.inl ⟨hz, hz⟩
      · exact Or.inr ⟨hz, hz⟩
    · intro h
      ext z
      have hz := h z
      change z ∈ complementComponent (normalizedHeight ω) seed ↔
        z ∈ complementComponent (normalizedHeight ω) seed'
      change (z ∈ complementComponent (normalizedHeight ω) seed ∧
          z ∈ complementComponent (normalizedHeight ω) seed') ∨
        (z ∉ complementComponent (normalizedHeight ω) seed ∧
          z ∉ complementComponent (normalizedHeight ω) seed') at hz
      by_cases hs : z ∈ complementComponent (normalizedHeight ω) seed <;>
        by_cases ht : z ∈ complementComponent (normalizedHeight ω) seed' <;>
        simp [hs, ht] at hz ⊢
  rw [hset]
  apply MeasurableSet.iInter
  intro z
  exact ((measurableSet_mem_complementComponent seed z).inter
    (measurableSet_mem_complementComponent seed' z)).union
      ((measurableSet_mem_complementComponent seed z).compl.inter
        (measurableSet_mem_complementComponent seed' z).compl)

/-- The complete finite rooted signature is measurable. -/
theorem measurable_actualRootedCountSignature (s : Finset Lattice)
    (hs : ∀ a ∈ s, OddFace a) (x : Lattice) (R L : ℝ) :
    Measurable (fun ω : Environment =>
      actualRootedCountSignature (normalizedHeight ω) s x R L) := by
  classical
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro a
    apply measurable_pi_lambda
    intro b
    apply measurable_to_prop
    rw [Set.preimage_singleton_true]
    exact measurableSet_complementComponent_eq a.1 b.1
  · apply measurable_pi_lambda
    intro a
    apply measurable_to_prop
    rw [Set.preimage_singleton_true]
    exact measurable_rootedActive (hs a.1 a.2) x R L

/-- Every finite-family duplicate-free rooted shell count is measurable. -/
theorem measurable_rootedShellCount (s : Finset Lattice)
    (hs : ∀ a ∈ s, OddFace a) (x : Lattice) (R L : ℝ) :
    Measurable (fun ω : Environment =>
      rootedShellCount (normalizedHeight ω) s x R L) := by
  classical
  rw [show (fun ω : Environment =>
      rootedShellCount (normalizedHeight ω) s x R L) =
      (fun sig : RootedCountSignature (↥s) => rootedCountFromSignature sig) ∘
        (fun ω : Environment =>
          actualRootedCountSignature (normalizedHeight ω) s x R L) by
    funext ω
    exact (rootedCountFromSignature_actual (normalizedHeight ω) s x R L).symm]
  exact (measurable_of_finite _).comp
    (measurable_actualRootedCountSignature s hs x R L)

/-- The literal full-plane source count `N_t(x)` is Borel measurable at every
root and scale. -/
theorem measurable_sourceSameScaleCount (x : Lattice) (t : ℝ) :
    Measurable (fun ω : Environment =>
      sourceSameScaleCount (normalizedHeight ω) x t) := by
  apply measurable_rootedShellCount
  intro a ha
  exact (mem_rootedSeedCandidates.mp ha).2

/-- Native circuit-trapping interface for the actual top-valued radius. This
is geometric input, not part of the DKKLM probability estimate. -/
def ActualRadiusCircuitInterface (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π) : Prop :=
  ∀ (ω : Environment) (seed : Lattice) (L : ℝ), 64 ≤ L →
    E.K ω seed (L / 8) 4 = 0 →
      componentRadiusTop (normalizedHeight ω) seed ≤ ENNReal.ofReal L

/-- Native nested-circuit/crossing interface for the duplicate-free source
count. It is deliberately separate from the external rectangle tail. -/
def ActualSameScaleCrossingInterface (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π) : Prop :=
  ∀ (ω : Environment) (x : Lattice) (t : ℝ), 32 ≤ t →
    sourceSameScaleCount (normalizedHeight ω) x t ≤
      2 + ∑ d, E.Z ω x t d


/-- The additional potential coordinate needed for a rooted shell energy. -/
abbrev RootedEnergySignature (α : Type*) := RootedCountSignature α × (α → ℤ)

/-- A real squared-potential quotient sum computed from a countable discrete
signature. -/
noncomputable def rootedEnergyFromSignature {α : Type*} [Fintype α]
    (s : RootedEnergySignature α) : ℝ := by
  classical
  exact if h : Equivalence s.1.1 then
    let S : Setoid α := ⟨s.1.1, h⟩
    ∑ c : Quotient S, if s.1.2 (Quotient.out c) then
      (s.2 (Quotient.out c) : ℝ) ^ 2 else 0
  else 0

/-- The full component/activity/potential signature of a finite family. -/
def actualRootedEnergySignature (h : Lattice → ℤ) (s : Finset Lattice)
    (x : Lattice) (R L : ℝ) : RootedEnergySignature (↥s) :=
  (actualRootedCountSignature h s x R L,
    fun a => componentPotentialOrZero h a.1 x)

/-- The computed signature energy is definitionally the actual rooted shell
energy on valid component signatures. -/
theorem rootedEnergyFromSignature_actual (h : Lattice → ℤ) (s : Finset Lattice)
    (x : Lattice) (R L : ℝ) :
    rootedEnergyFromSignature (actualRootedEnergySignature h s x R L) =
      rootedShellEnergy h s x R L := by
  classical
  have heq : Equivalence (actualRootedEnergySignature h s x R L).1.1 := by
    exact {
      refl := fun _ => rfl
      symm := fun hab => hab.symm
      trans := fun hab hbc => hab.trans hbc }
  unfold rootedEnergyFromSignature
  rw [dif_pos heq]
  rfl

/-- The complete countable rooted energy signature is measurable. -/
theorem measurable_actualRootedEnergySignature (s : Finset Lattice)
    (hs : ∀ a ∈ s, OddFace a) (x : Lattice) (R L : ℝ) :
    Measurable (fun ω : Environment =>
      actualRootedEnergySignature (normalizedHeight ω) s x R L) := by
  classical
  apply Measurable.prodMk
  · exact measurable_actualRootedCountSignature s hs x R L
  · apply measurable_pi_lambda
    intro a
    exact measurable_componentPotentialOrZero a.1 x

/-- Every finite-family duplicate-free rooted squared-potential energy is
Borel measurable, including on configurations with infinite components. -/
theorem measurable_rootedShellEnergy (s : Finset Lattice)
    (hs : ∀ a ∈ s, OddFace a) (x : Lattice) (R L : ℝ) :
    Measurable (fun ω : Environment =>
      rootedShellEnergy (normalizedHeight ω) s x R L) := by
  classical
  rw [show (fun ω : Environment =>
      rootedShellEnergy (normalizedHeight ω) s x R L) =
      (fun sig : RootedEnergySignature (↥s) => rootedEnergyFromSignature sig) ∘
        (fun ω : Environment =>
          actualRootedEnergySignature (normalizedHeight ω) s x R L) by
    funext ω
    exact (rootedEnergyFromSignature_actual (normalizedHeight ω) s x R L).symm]
  exact (measurable_of_countable _).comp
    (measurable_actualRootedEnergySignature s hs x R L)

/-- The literal full-plane dyadic squared-potential energy is measurable at
 every root and dyadic index. -/
theorem measurable_sourceDyadicEnergy (x : Lattice) (j : ℕ) :
    Measurable (fun ω : Environment =>
      sourceDyadicEnergy (normalizedHeight ω) x j) := by
  by_cases hj : j = 0
  · subst j
    rw [show (fun ω : Environment =>
        sourceDyadicEnergy (normalizedHeight ω) x 0) = fun ω =>
        rootedShellEnergy (normalizedHeight ω) (rootedSeedCandidates x 2) x 0 2 by
      funext ω
      exact sourceDyadicEnergy_zero (normalizedHeight ω) x]
    exact measurable_rootedShellEnergy _ (fun a ha =>
      (mem_rootedSeedCandidates.mp ha).2) x 0 2
  · simp only [sourceDyadicEnergy, hj, if_false]
    exact measurable_rootedShellEnergy _ (fun a ha =>
      (mem_rootedSeedCandidates.mp ha).2) x _ _

/-- Nonnegativity of every actual dyadic energy, without a finite-component
hypothesis. -/
theorem sourceDyadicEnergy_nonneg (h : Lattice → ℤ) (x : Lattice) (j : ℕ) :
    0 ≤ sourceDyadicEnergy h x j := by
  unfold sourceDyadicEnergy
  split_ifs <;> exact rootedShellEnergy_nonneg _ _ _ _ _

/-- The crossing/arm law gives a literal top-valued radius tail at every seed.
The only geometric premise is the native circuit-trapping implication. -/
theorem componentRadiusTop_tail_of_crossingArmTails (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (seed : Lattice) (L : ℝ)
    (hL : 64 ≤ L) :
    D.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤
      ENNReal.ofReal ((2 * (32 : ℝ) ^ E.beta) * L ^ (-E.beta)) := by
  have hR : (4 : ℝ) ≤ (L / 8) / 2 := by linarith
  have hsub : {ω | ENNReal.ofReal L <
      componentRadiusTop (normalizedHeight ω) seed} ⊆
      {ω | 1 ≤ E.K ω seed (L / 8) 4} := by
    intro ω hω
    by_contra hK
    have hK0 : E.K ω seed (L / 8) 4 = 0 :=
      Nat.eq_zero_of_not_pos (fun hpos => hK (by omega : 1 ≤ E.K ω seed (L / 8) 4))
    exact (not_lt_of_ge (hradius ω seed L hL hK0)) hω
  have hL0 : 0 < L := by linarith
  calc
    D.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤
        D.π {ω | 1 ≤ E.K ω seed (L / 8) 4} := measure_mono hsub
    _ ≤ ENNReal.ofReal
        (2 * (4 / (L / 8)) ^ (E.beta * ((1 : ℕ) : ℝ) ^ 2)) :=
      E.quadratic_arm_tail seed (L / 8) 4 1 (by norm_num) hR
    _ = ENNReal.ofReal ((2 * (32 : ℝ) ^ E.beta) * L ^ (-E.beta)) := by
      congr 1
      simp only [Nat.cast_one, one_pow, mul_one]
      have hbase : 4 / (L / 8) = 32 / L := by ring
      rw [hbase]
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 32) hL0.le]
      rw [Real.rpow_neg hL0.le]
      field_simp

/-- One common probability-one event on which every odd-face complementary
component is finite. No stationarity or separate tail at each seed is needed:
the circuit input applies directly at every seed. -/
theorem ae_allOddFacesFinite_of_crossingArmTails (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) :
    ∀ᵐ ω ∂D.π, ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω := by
  apply ae_all_iff.mpr
  intro i
  exact ae_finiteComponent_of_dkklm_radius_tail D i.1
    (2 * (32 : ℝ) ^ E.beta) E.beta E.beta_pos
    (componentRadiusTop_tail_of_crossingArmTails D E hradius i.1)

/-- The literal source count with its geometric crossing interface, packaged
in the existing conditional moment carrier. -/
noncomputable def actualComponentCountData (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E) :
    ComponentCountData Environment Lattice Lattice D.π where
  toCrossingArmTails := E
  N := fun ω x t => sourceSameScaleCount (normalizedHeight ω) x t
  smallScaleBound := sourceSmallScaleBound
  large_scale_interface := hcross
  small_scale_interface := by
    intro ω x t ht hts
    exact sourceSameScaleCount_le_small (normalizedHeight ω) x ht hts

/-- The physical duplicate-free same-scale count has the exact uniform
exponential tail produced by the four-rectangle union bound and the proved
small-scale box estimate. -/
theorem measure_sourceSameScaleCount_ge_le_exp (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (x : Lattice) {t : ℝ} (ht : 1 ≤ t) (m : ℕ) :
    D.π {ω | m ≤ sourceSameScaleCount (normalizedHeight ω) x t} ≤
      ENNReal.ofReal (ComponentCountData.uniformTailPrefactor
          (actualComponentCountData D E hcross) *
        Real.exp (-ComponentCountData.countRate
          (actualComponentCountData D E hcross) * (m : ℝ))) :=
  (actualComponentCountData D E hcross).measure_count_ge_le_exp x ht m

/-- One bound works simultaneously at every root and every scale. -/
theorem exists_uniform_sourceSameScaleCount_momentBound (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E) (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (t : ℝ), 1 ≤ t →
      (∫ ω, (sourceSameScaleCount (normalizedHeight ω) x t : ℝ) ^ p ∂D.π) ≤ Cp :=
  (actualComponentCountData D E hcross).exists_uniform_moment_bound
    (fun x t => measurable_sourceSameScaleCount x t) p


/-- All natural moments of the actual dyadic squared-potential energy are
uniformly bounded. At zero we use the exact unit-cell bound `36`; at every
positive index we use `S_{j+1} ≤ 4*N_{2^(j+1)}` and the physical count tail. -/
theorem exists_uniform_sourceDyadicEnergy_momentBound (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E) (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (j : ℕ),
      (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p ∂D.π) ≤ Cp := by
  obtain ⟨Cn, hCn, hmoment⟩ :=
    exists_uniform_sourceSameScaleCount_momentBound D E hcross p
  refine ⟨(36 : ℝ) ^ p + (4 : ℝ) ^ p * Cn, by positivity, ?_⟩
  intro x j
  cases j with
  | zero =>
      have hpoint (ω : Environment) :
          (sourceDyadicEnergy (normalizedHeight ω) x 0) ^ p ≤ (36 : ℝ) ^ p :=
        pow_le_pow_left₀ (sourceDyadicEnergy_nonneg _ _ _)
          (sourceDyadicEnergy_zero_le_thirtySix _ _) p
      calc
        (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x 0) ^ p ∂D.π) ≤
            ∫ _ω : Environment, (36 : ℝ) ^ p ∂D.π :=
          integral_mono_of_nonneg
            (ae_of_all _ (fun ω => pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _))
            (integrable_const _) (ae_of_all _ hpoint)
        _ = (36 : ℝ) ^ p := by simp
        _ ≤ (36 : ℝ) ^ p + (4 : ℝ) ^ p * Cn :=
          le_add_of_nonneg_right (mul_nonneg (by positivity) hCn.le)
  | succ j =>
      have ht : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
      let A := actualComponentCountData D E hcross
      let T : NatExponentialTail Environment D.π := {
        N := fun ω => sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1))
        measurable_N := measurable_sourceSameScaleCount x _
        C := ComponentCountData.uniformTailPrefactor A
        c := ComponentCountData.countRate A
        C_pos := ComponentCountData.uniformTailPrefactor_pos A
        c_pos := ComponentCountData.countRate_pos A
        tail := by
          intro m
          exact measure_sourceSameScaleCount_ge_le_exp D E hcross x ht m }
      have hNi : Integrable (fun ω =>
          (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p) D.π :=
        T.integrable_moment p
      have hpoint (ω : Environment) :
          (sourceDyadicEnergy (normalizedHeight ω) x (j + 1)) ^ p ≤
            (4 : ℝ) ^ p *
              (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p := by
        have hp := pow_le_pow_left₀ (sourceDyadicEnergy_nonneg _ _ _)
          (sourceDyadicEnergy_succ_le_four_mul_sourceSameScaleCount
            (normalizedHeight ω) x j) p
        simpa only [mul_pow] using hp
      have hg : Integrable (fun ω => (4 : ℝ) ^ p *
          (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p) D.π :=
        hNi.const_mul _
      calc
        (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x (j + 1)) ^ p ∂D.π) ≤
            ∫ ω, (4 : ℝ) ^ p *
              (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p ∂D.π :=
          integral_mono_of_nonneg
            (ae_of_all _ (fun ω => pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _))
            hg (ae_of_all _ hpoint)
        _ = (4 : ℝ) ^ p * ∫ ω,
              (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p ∂D.π :=
          integral_const_mul _ _
        _ ≤ (4 : ℝ) ^ p * Cn := by
          exact mul_le_mul_of_nonneg_left (hmoment x _ ht) (by positivity)
        _ ≤ (36 : ℝ) ^ p + (4 : ℝ) ^ p * Cn :=
          le_add_of_nonneg_left (by positivity)


/-- The uniform per-odd-seed finite-component field extracted from the common
AE event. Keeping this definition avoids choosing a fresh band witness. -/
theorem actualOddFiniteField (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) :
    ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω :=
  fun i => (ae_allOddFacesFinite_of_crossingArmTails D E hradius).mono
    (fun _ h => h i)

/-- The actual odd-seed saturated AE band on the supplied law and its native
circuit input. -/
noncomputable def actualSaturatedBandData (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (scale : ℝ) :
    AEActualBandData D OddFaceIndex :=
  AEActualBandData.saturated D scale (actualOddFiniteField D E hradius)

@[simp] theorem actualSaturatedBandData_seed (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (scale : ℝ) (i : OddFaceIndex) :
    (actualSaturatedBandData D E hradius scale).seed i = i.1 := rfl

/-- The constructed saturated band has every physical mark finite on one
common probability-one event. -/
theorem ae_allFiniteAt_actualSaturatedBandData (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (scale : ℝ) :
    ∀ᵐ ω ∂D.π, (actualSaturatedBandData D E hradius scale).AllFiniteAt ω :=
  AEActualBandData.ae_allFiniteAt _

/-- Every dyadic-level consumer can reuse exactly the same odd finite field. -/
noncomputable def actualDyadicBandData (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (n : ℕ) :
    AEActualBandData D OddFaceIndex :=
  AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) n

/-- A single auditable native package on one full-plane stationary law. The
probability estimate is `E`; the two remaining hypotheses are geometric and
are not relabelled as probability theorems. -/
theorem actual_fullPlane_component_statistics (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E) (p : ℕ) :
    (∀ᵐ ω ∂D.π, ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) ∧
    (∀ (i : OddFaceIndex) (q : ℝ), 0 < q → q < E.beta →
      (∫⁻ ω, (componentRadiusTop (normalizedHeight ω) i.1) ^ q ∂D.π) ≤
        ENNReal.ofReal (componentRadiusRealMomentBound
          (2 * (32 : ℝ) ^ E.beta) E.beta q)) ∧
    (∀ (i : OddFaceIndex) (x : Lattice) (p : ℕ), 0 < p → (p : ℝ) < E.beta →
      MemLp (fun ω =>
        (componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)) p D.π) ∧
    (∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (t : ℝ), 1 ≤ t →
      (∫ ω, (sourceSameScaleCount (normalizedHeight ω) x t : ℝ) ^ p ∂D.π) ≤ Cp) ∧
    (∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (j : ℕ),
      (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p ∂D.π) ≤ Cp) := by
  have hC : 0 ≤ 2 * (32 : ℝ) ^ E.beta :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨ae_allOddFacesFinite_of_crossingArmTails D E hradius, ?_, ?_,
    exists_uniform_sourceSameScaleCount_momentBound D E hcross p,
    exists_uniform_sourceDyadicEnergy_momentBound D E hcross p⟩
  · intro i q hq0 hq
    exact lintegral_componentRadiusTop_rpow_le_of_large_tail D i.1 i.2
      (2 * (32 : ℝ) ^ E.beta) E.beta q hC hq0 hq
      (componentRadiusTop_tail_of_crossingArmTails D E hradius i.1)
  · intro i x p hp0 hp
    exact memLp_componentPotentialOrZero_of_large_tail i.1 x i.2
      (2 * (32 : ℝ) ^ E.beta) E.beta hC p hp0 hp
      (componentRadiusTop_tail_of_crossingArmTails D E hradius i.1)

end
end SquareIce.TorusLimit
