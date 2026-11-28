import SquareIce.TorusLimit.CommonLimit.MaximalColoringEntropy

/-!
# Finite entropy rigidity for mixtures of proper-colouring laws

This module develops the finite-dimensional strict-concavity mechanism relevant
to `MaxEntropyColoringUniquenessInput`.  It does not prove that sourced input.
In particular, no entropy-rate affinity, ergodic decomposition, or
Sheffield--CPST classification is assumed or constructed.
-/

open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment
open unitInterval

namespace SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- The unit-interval convex combination of two probability measures. -/
noncomputable def probabilityMix {α : Type*} [MeasurableSpace α]
    (p : I) (μ ν : ProbabilityMeasure α) : ProbabilityMeasure α :=
  ⟨toNNReal p • (μ : Measure α) + toNNReal (σ p) • (ν : Measure α), inferInstance⟩

/-- Atom masses of a probability mixture are the corresponding real convex
combination. -/
lemma measureMass_probabilityMix {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : I) (μ ν : ProbabilityMeasure α) (a : α) :
    measureMass (probabilityMix p μ ν) a =
      (p : ℝ) * measureMass μ a + (1 - (p : ℝ)) * measureMass ν a := by
  change ((toNNReal p • (μ : Measure α) + toNNReal (σ p) • (ν : Measure α)).real
    {a}) = (p : ℝ) * (μ : Measure α).real {a} +
      (1 - (p : ℝ)) * (ν : Measure α).real {a}
  rw [measureReal_add_apply (by finiteness) (by finiteness)]
  rw [measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]
  simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- Finite Shannon entropy is concave on every pair of probability laws. -/
lemma weighted_probabilityEntropy_le {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : I) (μ ν : ProbabilityMeasure α) :
    (p : ℝ) * probabilityEntropy μ + (1 - (p : ℝ)) * probabilityEntropy ν ≤
      probabilityEntropy (probabilityMix p μ ν) := by
  unfold probabilityEntropy entropy
  simp_rw [measureMass_probabilityMix]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have h := Real.concaveOn_negMulLog.2 (measureMass_nonneg μ a)
    (measureMass_nonneg ν a) p.2.1 (unitInterval.one_minus_nonneg p) (by simp)
  simpa only [smul_eq_mul] using h

/-- Strict entropy gain for an interior mixture of two distinct finite
probability laws. -/
lemma weighted_probabilityEntropy_lt {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ ν : ProbabilityMeasure α} (hμν : μ ≠ ν) (p : I)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    (p : ℝ) * probabilityEntropy μ + (1 - (p : ℝ)) * probabilityEntropy ν <
      probabilityEntropy (probabilityMix p μ ν) := by
  have hmass : measureMass μ ≠ measureMass ν := by
    intro h
    apply hμν
    apply ProbabilityMeasure.toMeasure_injective
    exact MeasureTheory.Measure.ext_of_measureReal_singleton (fun a => congrFun h a)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hmass
  unfold probabilityEntropy entropy
  simp_rw [measureMass_probabilityMix]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro b _
    have h := Real.concaveOn_negMulLog.2 (measureMass_nonneg μ b)
      (measureMass_nonneg ν b) p.2.1 (unitInterval.one_minus_nonneg p) (by simp)
    simpa only [smul_eq_mul] using h
  · refine ⟨a, Finset.mem_univ a, ?_⟩
    have h := Real.strictConcaveOn_negMulLog.2 (measureMass_nonneg μ a)
      (measureMass_nonneg ν a) ha hp₀ (by linarith : 0 < 1 - (p : ℝ)) (by simp)
    simpa only [smul_eq_mul] using h

end
end SquareIce.TorusLimit.FiniteEntropy

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- Finite-box restriction commutes with probability mixtures. -/
lemma boxLaw_probabilityMix (p : I) (μ ν : ProbabilityMeasure ProperColoring)
    (m : ℕ) :
    boxLaw (probabilityMix p μ ν) m =
      probabilityMix p (boxLaw μ m) (boxLaw ν m) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (boxRestriction m)
      (toNNReal p • (μ : Measure ProperColoring) +
        toNNReal (σ p) • (ν : Measure ProperColoring)) =
    toNNReal p • Measure.map (boxRestriction m) (μ : Measure ProperColoring) +
      toNNReal (σ p) • Measure.map (boxRestriction m) (ν : Measure ProperColoring)
  rw [Measure.map_add _ _ (measurable_boxRestriction m)]
  simp only [Measure.map_smul]

/-- Native stationarity is preserved by a unit-interval probability mixture. -/
lemma measurePreserving_nativeColorTranslate_probabilityMix
    {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring))
    (hν : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (ν : Measure ProperColoring) (ν : Measure ProperColoring))
    (p : I) (z : Lattice) :
    MeasurePreserving (nativeColorTranslate z)
      (probabilityMix p μ ν : Measure ProperColoring)
      (probabilityMix p μ ν : Measure ProperColoring) := by
  exact ((hμ z).smul_measure (toNNReal p)).add_measure
    ((hν z).smul_measure (toNNReal (σ p)))

/-- The existing maximal finite-box entropy interface is convex: every
unit-interval mixture of two maximal laws is again maximal. -/
theorem isMaxEntropyColoringLaw_probabilityMix {htop : ℝ}
    {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : IsMaxEntropyColoringLaw htop μ)
    (hν : IsMaxEntropyColoringLaw htop ν) (p : I) :
    IsMaxEntropyColoringLaw htop (probabilityMix p μ ν) := by
  constructor
  · exact measurePreserving_nativeColorTranslate_probabilityMix hμ.1 hν.1 p
  · intro m
    rw [boxLaw_probabilityMix]
    have hc := weighted_probabilityEntropy_le p (boxLaw μ m) (boxLaw ν m)
    have hμ' := hμ.2 m
    have hν' := hν.2 m
    have hvol : 0 < (((m + 1 : ℕ) : ℝ)) ^ 2 := by positivity
    calc
      htop = (p : ℝ) * htop + (1 - (p : ℝ)) * htop := by ring
      _ ≤ (p : ℝ) * (probabilityEntropy (boxLaw μ m) /
            (((m + 1 : ℕ) : ℝ)) ^ 2) +
          (1 - (p : ℝ)) * (probabilityEntropy (boxLaw ν m) /
            (((m + 1 : ℕ) : ℝ)) ^ 2) := by
              exact add_le_add
                (mul_le_mul_of_nonneg_left hμ' p.2.1)
                (mul_le_mul_of_nonneg_left hν' (unitInterval.one_minus_nonneg p))
      _ = ((p : ℝ) * probabilityEntropy (boxLaw μ m) +
          (1 - (p : ℝ)) * probabilityEntropy (boxLaw ν m)) /
            (((m + 1 : ℕ) : ℝ)) ^ 2 := by field_simp
      _ ≤ probabilityEntropy (probabilityMix p (boxLaw μ m) (boxLaw ν m)) /
            (((m + 1 : ℕ) : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right hc hvol.le

end
end SquareIce.TorusLimit.M7


namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.RaySpinkaFiniteRectangles
open SquareIce.RaySpinkaGeneralHeight

noncomputable section

/-- Coordinate restriction of a box colouring to a finite cylinder whose
translated vertices are known to lie in that box. -/
def boxCylinderRestriction (n : ℕ) (z : Lattice) (s : Finset Lattice)
    (hs : ∀ i : s, (i : Lattice) + z ∈ Rectangle (n : ℤ) (n : ℤ))
    (c : BoxColoring n) : (∀ _i : s, ZMod 3) :=
  fun i => c.1 ⟨(i : Lattice) + z, hs i⟩

lemma boxCylinderRestriction_comp (n : ℕ) (z : Lattice) (s : Finset Lattice)
    (hs : ∀ i : s, (i : Lattice) + z ∈ Rectangle (n : ℤ) (n : ℤ)) :
    boxCylinderRestriction n z s hs ∘ boxRestriction n =
      s.restrict ∘ (Subtype.val : ProperColoring → Lattice → ZMod 3) ∘
        nativeColorTranslate z := by
  funext c i
  change c.1 ((i : Lattice) + z) = c.1 ((i : Lattice) + z)
  rfl

/-- Every finite cylinder can be translated into a positive square box with
side at most twice a common absolute-coordinate bound. -/
lemma exists_box_for_finite_cylinder (s : Finset Lattice) :
    ∃ (n : ℕ) (z : Lattice), ∀ i : s,
      (i : Lattice) + z ∈ Rectangle (n : ℤ) (n : ℤ) := by
  obtain ⟨N, hN⟩ := Finset.exists_le
    (s.image fun v : Lattice => max v.1.natAbs v.2.natAbs)
  let z : Lattice := ((N : ℤ), (N : ℤ))
  refine ⟨2 * N, z, ?_⟩
  rintro ⟨⟨x, y⟩, hi⟩
  have hiN : max x.natAbs y.natAbs ≤ N :=
    hN _ (Finset.mem_image.mpr ⟨(x, y), hi, rfl⟩)
  have hxN : x.natAbs ≤ N := (le_max_left _ _).trans hiN
  have hyN : y.natAbs ≤ N := (le_max_right _ _).trans hiN
  have hx : |x| ≤ (N : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hxN
  have hy : |y| ≤ (N : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hyN
  have hx' := (abs_le).mp hx
  have hy' := (abs_le).mp hy
  dsimp [z]
  simp only [Rectangle, Set.mem_Icc, Prod.le_def]
  omega

end
end SquareIce.TorusLimit.M7


namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.RaySpinkaFiniteRectangles
open SquareIce.RaySpinkaGeneralHeight

noncomputable section

/-- On a stationary proper-colouring law, every sufficiently large box computes
the law of a prescribed finite cylinder. -/
lemma map_boxCylinderRestriction_eq_restrict (μ : ProbabilityMeasure ProperColoring)
    (hstat : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring))
    (n : ℕ) (z : Lattice) (s : Finset Lattice)
    (hs : ∀ i : s, (i : Lattice) + z ∈ Rectangle (n : ℤ) (n : ℤ)) :
    Measure.map (boxCylinderRestriction n z s hs) (boxLaw μ n : Measure (BoxColoring n)) =
      Measure.map s.restrict (Measure.map
        (Subtype.val : ProperColoring → Lattice → ZMod 3) (μ : Measure ProperColoring)) := by
  have hbox : Measurable (boxCylinderRestriction n z s hs) := Measurable.of_discrete
  have hF : Measurable (s.restrict ∘
      (Subtype.val : ProperColoring → Lattice → ZMod 3)) :=
    (Finset.measurable_restrict s).comp measurable_subtype_coe
  calc
    Measure.map (boxCylinderRestriction n z s hs) (boxLaw μ n : Measure (BoxColoring n)) =
        Measure.map (boxCylinderRestriction n z s hs ∘ boxRestriction n)
          (μ : Measure ProperColoring) := by
            rw [boxLaw_toMeasure, ← Measure.map_map hbox (measurable_boxRestriction n)]
    _ = Measure.map (s.restrict ∘
        (Subtype.val : ProperColoring → Lattice → ZMod 3) ∘ nativeColorTranslate z)
          (μ : Measure ProperColoring) := by rw [boxCylinderRestriction_comp]
    _ = Measure.map (s.restrict ∘
        (Subtype.val : ProperColoring → Lattice → ZMod 3))
          (Measure.map (nativeColorTranslate z) (μ : Measure ProperColoring)) := by
            rw [Measure.map_map hF (measurable_nativeColorTranslate z),
              Function.comp_assoc]
    _ = Measure.map (s.restrict ∘
        (Subtype.val : ProperColoring → Lattice → ZMod 3))
          (μ : Measure ProperColoring) := by rw [(hstat z).map_eq]
    _ = Measure.map s.restrict (Measure.map
        (Subtype.val : ProperColoring → Lattice → ZMod 3)
          (μ : Measure ProperColoring)) :=
      (Measure.map_map (Finset.measurable_restrict s) measurable_subtype_coe).symm

/-- All finite-cylinder laws are determined by the positive-box marginals and
native stationarity. -/
lemma finiteCylinderLaw_eq_of_boxLaw_eq {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring))
    (hν : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (ν : Measure ProperColoring) (ν : Measure ProperColoring))
    (hbox : ∀ m, boxLaw μ m = boxLaw ν m) (s : Finset Lattice) :
    Measure.map s.restrict (Measure.map
      (Subtype.val : ProperColoring → Lattice → ZMod 3) (μ : Measure ProperColoring)) =
    Measure.map s.restrict (Measure.map
      (Subtype.val : ProperColoring → Lattice → ZMod 3) (ν : Measure ProperColoring)) := by
  obtain ⟨n, z, hs⟩ := exists_box_for_finite_cylinder s
  rw [← map_boxCylinderRestriction_eq_restrict μ hμ n z s hs,
    ← map_boxCylinderRestriction_eq_restrict ν hν n z s hs, hbox]

/-- Stationary proper-colouring laws are equal if every existing positive-box
marginal is equal. -/
theorem probabilityMeasure_eq_of_boxLaw_eq {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring))
    (hν : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (ν : Measure ProperColoring) (ν : Measure ProperColoring))
    (hbox : ∀ m, boxLaw μ m = boxLaw ν m) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply (MeasurableEmbedding.subtype_coe
    isClosed_setOf_isProperColoring.measurableSet).map_injective
  apply ext_of_generate_finite (measurableCylinders fun _ : Lattice => ZMod 3)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro T hT
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hT
    calc
      Measure.map (Subtype.val : ProperColoring → Lattice → ZMod 3)
          (μ : Measure ProperColoring) (cylinder s S) =
        Measure.map s.restrict (Measure.map
          (Subtype.val : ProperColoring → Lattice → ZMod 3)
            (μ : Measure ProperColoring)) S := by
              rw [Measure.map_apply (Finset.measurable_restrict s) hS]
              rfl
      _ = Measure.map s.restrict (Measure.map
          (Subtype.val : ProperColoring → Lattice → ZMod 3)
            (ν : Measure ProperColoring)) S :=
        congrArg (fun ρ : Measure (∀ i : s, ZMod 3) => ρ S)
          (finiteCylinderLaw_eq_of_boxLaw_eq hμ hν hbox s)
      _ = Measure.map (Subtype.val : ProperColoring → Lattice → ZMod 3)
          (ν : Measure ProperColoring) (cylinder s S) := by
              rw [Measure.map_apply (Finset.measurable_restrict s) hS]
              rfl
  · rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
    simp

end
end SquareIce.TorusLimit.M7


namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- Two distinct stationary proper-colouring laws differ on at least one
positive-box marginal. -/
theorem exists_boxLaw_ne_of_ne {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring))
    (hν : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (ν : Measure ProperColoring) (ν : Measure ProperColoring))
    (hne : μ ≠ ν) : ∃ m, boxLaw μ m ≠ boxLaw ν m := by
  by_contra h
  push Not at h
  exact hne (probabilityMeasure_eq_of_boxLaw_eq hμ hν h)

/-- Interior mixtures of two distinct maximal-entropy colouring laws have a
strict finite-Shannon-entropy gain on some positive box. -/
theorem exists_weighted_boxEntropy_lt_of_ne {htop : ℝ}
    {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : IsMaxEntropyColoringLaw htop μ)
    (hν : IsMaxEntropyColoringLaw htop ν) (hne : μ ≠ ν) (p : I)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∃ m, (p : ℝ) * probabilityEntropy (boxLaw μ m) +
      (1 - (p : ℝ)) * probabilityEntropy (boxLaw ν m) <
        probabilityEntropy (boxLaw (probabilityMix p μ ν) m) := by
  obtain ⟨m, hm⟩ := exists_boxLaw_ne_of_ne hμ.1 hν.1 hne
  refine ⟨m, ?_⟩
  rw [boxLaw_probabilityMix]
  exact weighted_probabilityEntropy_lt hm p hp₀ hp₁

end
end SquareIce.TorusLimit.M7
