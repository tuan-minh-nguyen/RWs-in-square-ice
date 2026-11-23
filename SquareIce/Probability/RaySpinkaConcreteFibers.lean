import SquareIce.Probability.RaySpinkaCovariance

/-!
# Concrete alternating fibers for the finite Ray--Spinka laws

The general common-interior coupling in `RaySpinkaFinite` presupposes a law on
jointly feasible interior patterns.  This module exhibits such a pattern for
the actual finite square-lattice models with alternating internal boundary.
It also computes the point masses of the independent product of two uniform
laws and obtains an explicit strictly positive lower bound for exact agreement
on a common embedded region.

The lower bound is only the finite enumeration bound.  It is not uniform in
the domain cardinality and is not the loop/exploration estimate needed for
Ray--Spinka spatial mixing.  No infinite-volume measure is used.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

/-- The alternating pattern on a labeled region of a finite square lattice. -/
noncomputable def alternatingPattern (D : Finset (ℤ × ℤ)) (i j : ZMod 3)
    {K : Type*} (ι : K → D) : K → ZMod 3 :=
  fun k => alternatingColor i j (ι k).1

/-- The alternating global coloring is an extension of its restriction to any
labeled region.  In particular it respects the frozen internal boundary. -/
noncomputable def alternatingExtension (D : Finset (ℤ × ℤ)) {i j : ZMod 3}
    (hij : i ≠ j) {K : Type*} [Fintype K] (ι : K → D) :
    Extension (squareLatticeModel D i j) ι (alternatingPattern D i j ι) := by
  classical
  exact ⟨alternatingSquareLatticeColoring D hij, rfl⟩

/-- Two square-lattice domains with literally the same embedded coordinates
have an explicit jointly feasible pattern, namely the alternating one. -/
noncomputable def alternatingJointlyFeasible
    (D E : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    {K : Type*} [Fintype K] (ι : K → D) (κ : K → E)
    (hικ : ∀ k, (ι k).1 = (κ k).1) :
    JointlyFeasible (squareLatticeModel D i j) (squareLatticeModel E i j) ι κ := by
  classical
  refine ⟨alternatingPattern D i j ι, ⟨⟨alternatingExtension D hij ι⟩, ?_⟩⟩
  refine ⟨⟨alternatingSquareLatticeColoring E hij, ?_⟩⟩
  change (fun k => alternatingColor i j (κ k).1) = alternatingPattern D i j ι
  funext k
  rw [← hικ k]
  rfl

/-- The successful pattern spaces in the alternating-boundary finite models
are nonempty whenever the two labels refer to the same actual coordinates. -/
theorem jointlyFeasibleNonempty_of_sameCoordinates
    (D E : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    {K : Type*} [Fintype K] (ι : K → D) (κ : K → E)
    (hικ : ∀ k, (ι k).1 = (κ k).1) :
    Nonempty (JointlyFeasible
      (squareLatticeModel D i j) (squareLatticeModel E i j) ι κ) :=
  ⟨alternatingJointlyFeasible D E hij ι κ hικ⟩

/-- Independent product of two finite coloring laws, with the first coordinate
sampled from `μ` and the second independently from `ν`. -/
noncomputable def independentColoringCoupling
    {V W : Type*} [Fintype V] [Fintype W]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (μ : PMF (Coloring M)) (ν : PMF (Coloring N)) :
    PMF (Coloring M × Coloring N) :=
  μ.bind fun c => ν.map fun d => (c, d)

/-- Exact point mass of the independent finite coloring coupling. -/
theorem independentColoringCoupling_apply
    {V W : Type*} [Fintype V] [Fintype W]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (μ : PMF (Coloring M)) (ν : PMF (Coloring N))
    (c : Coloring M) (d : Coloring N) :
    independentColoringCoupling μ ν (c, d) = μ c * ν d := by
  classical
  rw [independentColoringCoupling, PMF.bind_apply]
  have hmap (c' : Coloring M) :
      (ν.map fun d' => (c', d')) (c, d) = if c' = c then ν d else 0 := by
    by_cases hc : c' = c
    · subst c'
      simp only [PMF.map_apply, Prod.mk.injEq, true_and, if_true]
      exact (tsum_eq_single d (fun d' hd' => if_neg (Ne.symm hd'))).trans (if_pos rfl)
    · simp [PMF.map_apply, hc, Ne.symm hc]
  simp_rw [hmap]
  rw [tsum_eq_single c]
  · simp
  · intro c' hc'
    simp [hc']

/-- The first marginal of the independent coloring coupling is exact. -/
@[simp] theorem independentColoringCoupling_fst
    {V W : Type*} [Fintype V] [Fintype W]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (μ : PMF (Coloring M)) (ν : PMF (Coloring N)) :
    (independentColoringCoupling μ ν).map Prod.fst = μ := by
  classical
  simp only [independentColoringCoupling, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst (a : Coloring M) :
      PMF.map (fun _ : Coloring N => a) ν = PMF.pure a := by
    convert PMF.map_const ν a
    rfl
  simp_rw [hconst]
  exact PMF.bind_pure μ

/-- The second marginal of the independent coloring coupling is exact. -/
@[simp] theorem independentColoringCoupling_snd
    {V W : Type*} [Fintype V] [Fintype W]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (μ : PMF (Coloring M)) (ν : PMF (Coloring N)) :
    (independentColoringCoupling μ ν).map Prod.snd = ν := by
  classical
  simp only [independentColoringCoupling, PMF.map_bind, PMF.map_comp, Function.comp_def,
    PMF.bind_const]
  exact PMF.map_id ν

/-- The explicit pair of alternating colorings agrees on every common region
whose two labels have the same actual lattice coordinates. -/
theorem alternatingPair_mem_commonAgreement
    (D E : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    {K : Type*} (ι : K → D) (κ : K → E)
    (hικ : ∀ k, (ι k).1 = (κ k).1) :
    restrict ι (alternatingSquareLatticeColoring D hij).1 =
      restrict κ (alternatingSquareLatticeColoring E hij).1 := by
  funext k
  change alternatingColor i j (ι k).1 = alternatingColor i j (κ k).1
  rw [hικ k]

/-- Exact mass of the successful alternating pair under the independent
product of the actual finite alternating-boundary uniform laws. -/
theorem independent_squareLatticeUniformLaw_alternatingPair_apply
    (D E : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j) :
    independentColoringCoupling
        (squareLatticeUniformLaw D hij) (squareLatticeUniformLaw E hij)
        (alternatingSquareLatticeColoring D hij,
          alternatingSquareLatticeColoring E hij) =
      (Fintype.card (Coloring (squareLatticeModel D i j)) : ℝ≥0∞)⁻¹ *
        (Fintype.card (Coloring (squareLatticeModel E i j)) : ℝ≥0∞)⁻¹ := by
  rw [independentColoringCoupling_apply, squareLatticeUniformLaw_apply,
    squareLatticeUniformLaw_apply]

/-- A concrete positive lower bound for exact agreement on a whole common
region under two independent actual finite uniform coloring laws. -/
theorem independent_squareLatticeUniformLaw_commonAgreement_lowerBound
    (D E : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    {K : Type*} (ι : K → D) (κ : K → E)
    (hικ : ∀ k, (ι k).1 = (κ k).1) :
    (Fintype.card (Coloring (squareLatticeModel D i j)) : ℝ≥0∞)⁻¹ *
        (Fintype.card (Coloring (squareLatticeModel E i j)) : ℝ≥0∞)⁻¹ ≤
      (independentColoringCoupling
        (squareLatticeUniformLaw D hij) (squareLatticeUniformLaw E hij)).toOuterMeasure
        {p | restrict ι p.1.1 = restrict κ p.2.1} := by
  let μ := independentColoringCoupling
    (squareLatticeUniformLaw D hij) (squareLatticeUniformLaw E hij)
  let p : Coloring (squareLatticeModel D i j) × Coloring (squareLatticeModel E i j) :=
    (alternatingSquareLatticeColoring D hij, alternatingSquareLatticeColoring E hij)
  have hp : p ∈ {p | restrict ι p.1.1 = restrict κ p.2.1} :=
    alternatingPair_mem_commonAgreement D E hij ι κ hικ
  calc
    _ = μ p := (independent_squareLatticeUniformLaw_alternatingPair_apply D E hij).symm
    _ = μ.toOuterMeasure {p} := (PMF.toOuterMeasure_apply_singleton μ p).symm
    _ ≤ μ.toOuterMeasure {p | restrict ι p.1.1 = restrict κ p.2.1} :=
      μ.toOuterMeasure.mono (Set.singleton_subset_iff.mpr hp)

/-- The finite lower bound is strictly positive for every pair of nonempty
finite configuration spaces. -/
theorem independent_squareLatticeUniformLaw_commonAgreement_pos
    (D E : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    {K : Type*} (ι : K → D) (κ : K → E)
    (hικ : ∀ k, (ι k).1 = (κ k).1) :
    0 < (independentColoringCoupling
        (squareLatticeUniformLaw D hij) (squareLatticeUniformLaw E hij)).toOuterMeasure
        {p | restrict ι p.1.1 = restrict κ p.2.1} := by
  have h := independent_squareLatticeUniformLaw_commonAgreement_lowerBound
    D E hij ι κ hικ
  have hpos : 0 <
      (Fintype.card (Coloring (squareLatticeModel D i j)) : ℝ≥0∞)⁻¹ *
        (Fintype.card (Coloring (squareLatticeModel E i j)) : ℝ≥0∞)⁻¹ := by
    exact ENNReal.mul_pos (by simp) (by simp)
  exact lt_of_lt_of_le hpos h

/-- Convert an ENNReal lower bound on a PMF outer measure to the real finite
probability used by the covariance module. -/
lemma Coupling.probability_ge_toOuterMeasure_toReal
    {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (S : Set Ω) {δ : ℝ≥0∞}
    (hδ : δ ≤ μ.toOuterMeasure S) :
    δ.toReal ≤ Coupling.probability μ S := by
  rw [Coupling.probability_eq_toOuterMeasure_toReal]
  have htop : μ.toOuterMeasure S ≠ ∞ := by
    rw [PMF.toOuterMeasure_apply]
    exact μ.tsum_coe_indicator_ne_top S
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top htop hδ) htop).2 hδ

/-- Exact cross-factorization for the independent product coupling.  This does
not assert any independence under the marginal law `μ` itself. -/
lemma independentColoringCoupling_cross_expect
    {V : Type*} [Fintype V] {M : FiniteColoringModel V}
    (μ : PMF (Coloring M)) (F H : Coloring M → ℝ) :
    Coupling.expect (independentColoringCoupling μ μ) (fun z => F z.2 * H z.1) =
      Coupling.expect μ F * Coupling.expect μ H := by
  classical
  unfold Coupling.expect
  rw [Fintype.sum_prod_type]
  simp_rw [independentColoringCoupling_apply, ENNReal.toReal_mul]
  calc
    _ = ∑ c, ∑ d, ((μ c).toReal * H c) * ((μ d).toReal * F d) := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = (∑ c, (μ c).toReal * H c) * (∑ d, (μ d).toReal * F d) :=
      (Fintype.sum_mul_sum _ _).symm
    _ = _ := by ring

/-- The type of pairs having exactly the same restriction to the two labels
of their common region. -/
def AgreementPairs
    {V W K : Type*} [Fintype V] [Fintype W] [Fintype K]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : K → V) (κ : K → W) :=
  {p : Coloring M × Coloring N // restrict ι p.1.1 = restrict κ p.2.1}

noncomputable instance agreementPairsFintype
    {V W K : Type*} [Fintype V] [Fintype W] [Fintype K]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : K → V) (κ : K → W) : Fintype (AgreementPairs M N ι κ) := by
  classical
  exact Subtype.fintype _

noncomputable instance agreementPairsDecidableEq
    {V W K : Type*} [Fintype V] [Fintype W] [Fintype K]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : K → V) (κ : K → W) : DecidableEq (AgreementPairs M N ι κ) := by
  classical
  infer_instance

/-- Agreement pairs are equivalently a common pattern together with one
boundary-compatible extension of that pattern on each side. -/
noncomputable def agreementPairsEquiv
    {V W K : Type*} [Fintype V] [Fintype W] [Fintype K]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : K → V) (κ : K → W) :
    AgreementPairs M N ι κ ≃
      (Σ f : K → ZMod 3, Extension M ι f × Extension N κ f) where
  toFun p :=
    ⟨restrict ι p.1.1.1,
      (⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.symm⟩)⟩
  invFun x :=
    ⟨(x.2.1.1, x.2.2.1), x.2.1.2.trans x.2.2.2.symm⟩
  left_inv p := by
    rcases p with ⟨⟨c, d⟩, h⟩
    rfl
  right_inv x := by
    rcases x with ⟨f, ⟨⟨c, hc⟩, ⟨d, hd⟩⟩⟩
    cases hc
    rfl

/-- Exact cardinality of the common-region agreement event. -/
theorem card_agreementPairs
    {V W K : Type*} [Fintype V] [Fintype W] [Fintype K] [DecidableEq K]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : K → V) (κ : K → W) :
    Fintype.card (AgreementPairs M N ι κ) =
      ∑ f : K → ZMod 3,
        Fintype.card (Extension M ι f) * Fintype.card (Extension N κ f) := by
  classical
  calc
    _ = Fintype.card (Σ f : K → ZMod 3, Extension M ι f × Extension N κ f) :=
      Fintype.card_congr (agreementPairsEquiv M N ι κ)
    _ = ∑ f : K → ZMod 3, Fintype.card (Extension M ι f × Extension N κ f) :=
      Fintype.card_sigma
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      exact Fintype.card_prod _ _

/-- The independent product of two nonempty uniform finite laws is the uniform
law on the product configuration space. -/
theorem independentColoringCoupling_uniform
    {V W : Type*} [Fintype V] [Fintype W]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    independentColoringCoupling
        (PMF.uniformOfFintype (Coloring M)) (PMF.uniformOfFintype (Coloring N)) =
      PMF.uniformOfFintype (Coloring M × Coloring N) := by
  classical
  apply PMF.ext
  rintro ⟨c, d⟩
  simp only [independentColoringCoupling_apply, PMF.uniformOfFintype_apply,
    Fintype.card_prod, Nat.cast_mul]
  exact (ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))).symm

/-- Exact common-region probability for independent arbitrary finite uniform
coloring laws: enumerate the common pattern and its two extension fibers. -/
theorem independentColoringCoupling_uniform_agreement
    {V W K : Type*} [Fintype V] [Fintype W] [Fintype K] [DecidableEq K]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : K → V) (κ : K → W)
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    (independentColoringCoupling
        (PMF.uniformOfFintype (Coloring M)) (PMF.uniformOfFintype (Coloring N))).toOuterMeasure
        {p | restrict ι p.1.1 = restrict κ p.2.1} =
      ((∑ f : K → ZMod 3,
          Fintype.card (Extension M ι f) * Fintype.card (Extension N κ f) : ℕ) : ℝ≥0∞) /
        ((Fintype.card (Coloring M) : ℝ≥0∞) * Fintype.card (Coloring N)) := by
  classical
  rw [independentColoringCoupling_uniform, PMF.toOuterMeasure_uniformOfFintype_apply]
  change (Fintype.card (AgreementPairs M N ι κ) : ℝ≥0∞) /
      (Fintype.card (Coloring M × Coloring N) : ℝ≥0∞) = _
  rw [card_agreementPairs, Fintype.card_prod, Nat.cast_mul]

/-- Specialization of the exact fiber formula to the actual finite
alternating-internal-boundary square-lattice laws. -/
theorem independent_squareLatticeUniformLaw_commonAgreement_exact
    (D E : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    {K : Type*} [Fintype K] [DecidableEq K] (ι : K → D) (κ : K → E) :
    (independentColoringCoupling
        (squareLatticeUniformLaw D hij) (squareLatticeUniformLaw E hij)).toOuterMeasure
        {p | restrict ι p.1.1 = restrict κ p.2.1} =
      ((∑ f : K → ZMod 3,
          Fintype.card (Extension (squareLatticeModel D i j) ι f) *
            Fintype.card (Extension (squareLatticeModel E i j) κ f) : ℕ) : ℝ≥0∞) /
        ((Fintype.card (Coloring (squareLatticeModel D i j)) : ℝ≥0∞) *
          Fintype.card (Coloring (squareLatticeModel E i j))) := by
  let _ := squareLatticeColoringNonempty D hij
  let _ := squareLatticeColoringNonempty E hij
  exact independentColoringCoupling_uniform_agreement
    (squareLatticeModel D i j) (squareLatticeModel E i j) ι κ

end SquareIce.RaySpinka


namespace SquareIce.RaySpinka

open FiniteColoringModel

/-- Concrete two-region covariance comparison for the actual finite
alternating-boundary square-lattice law.  The coupling consists of two
independent copies; the alternating pair supplies the quantitative success
lower bound.  The resulting constant is enumerative and is not uniform in
`D`, so this is not the Ray--Spinka mixing rate. -/
theorem squareLattice_covariance_abs_le_alternatingFiber
    (D : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    {K : Type*} [Fintype K] (ι : K → D)
    (f : (K → ZMod 3) → ℝ) (H : Coloring (squareLatticeModel D i j) → ℝ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ A) (hH : ∀ c, |H c| ≤ B) :
    |Coupling.covariance (squareLatticeUniformLaw D hij)
        (fun c => f (restrict ι c.1)) H| ≤
      2 * A * B * (1 -
        (Fintype.card (Coloring (squareLatticeModel D i j)) : ℝ)⁻¹ *
          (Fintype.card (Coloring (squareLatticeModel D i j)) : ℝ)⁻¹) := by
  let μ := squareLatticeUniformLaw D hij
  let γ := independentColoringCoupling μ μ
  have hsuccess :
      (Fintype.card (Coloring (squareLatticeModel D i j)) : ℝ)⁻¹ *
          (Fintype.card (Coloring (squareLatticeModel D i j)) : ℝ)⁻¹ ≤
        Coupling.probability γ
          {p | restrict ι p.1.1 = restrict ι p.2.1} := by
    have hδ := independent_squareLatticeUniformLaw_commonAgreement_lowerBound
      D D hij ι ι (fun _ => rfl)
    have hreal := Coupling.probability_ge_toOuterMeasure_toReal γ _ hδ
    simpa [γ, μ] using hreal
  refine Coupling.covariance_abs_le_of_success_ge γ μ _ _
    {p | restrict ι p.1.1 = restrict ι p.2.1} A B _ hA hB ?_ ?_ ?_ ?_ ?_ hsuccess
  · intro c
    exact hf (restrict ι c.1)
  · exact hH
  · exact independentColoringCoupling_fst μ μ
  · simpa [γ] using independentColoringCoupling_cross_expect μ
      (fun c => f (restrict ι c.1)) H
  · intro z hz
    exact congrArg f hz

end SquareIce.RaySpinka
