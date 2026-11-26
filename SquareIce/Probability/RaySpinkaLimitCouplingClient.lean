import SquareIce.Probability.RaySpinkaLimitCoupling

/-!
# Executable client for the asymmetric limit-coupling mechanism

The input is the genuinely non-deterministic infinite fair Boolean product
law.  Its two-field coupling is the independent product.  This is only a test
of the abstract mechanism, not an instance of the Ray--Spinka colouring law.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology unitInterval
open scoped BoundedContinuousFunction ENNReal ProbabilityTheory Topology

namespace SquareIce.RaySpinka.LimitCoupling.Client

noncomputable section

set_option maxHeartbeats 400000

/-- The full-field infinite fair Boolean product law. -/
noncomputable def booleanFieldLaw : ProbabilityMeasure (ℕ → Bool) :=
  ⟨Measure.infinitePi (fun _ : ℕ =>
    Ber(false, true, (⟨1 / 2, by norm_num [unitInterval]⟩ : unitInterval))),
    inferInstance⟩

/-- Two independent samples of `booleanFieldLaw`. -/
noncomputable def booleanIndependentPair : ProbabilityMeasure ((ℕ → Bool) × (ℕ → Bool)) :=
  booleanFieldLaw.prod booleanFieldLaw

/-- The constant coupling sequence used by the client. -/
noncomputable def booleanQ (_i _j : ℕ) : ProbabilityMeasure ((ℕ → Bool) × (ℕ → Bool)) :=
  booleanIndependentPair

private lemma boolean_fst (i j : ℕ) :
    (booleanQ i j).map measurable_fst.aemeasurable = booleanFieldLaw := by
  change booleanIndependentPair.map measurable_fst.aemeasurable = booleanFieldLaw
  exact ProbabilityMeasure.map_fst_prod _ _

private lemma boolean_snd (i j : ℕ) :
    (booleanQ i j).map measurable_snd.aemeasurable = booleanFieldLaw := by
  change booleanIndependentPair.map measurable_snd.aemeasurable = booleanFieldLaw
  exact ProbabilityMeasure.map_snd_prod _ _

private lemma boolean_independent (i j : ℕ) : IndepFun
    (fun (ω : (ℕ → Bool) × (ℕ → Bool)) (s : ↥(Set.univ \ {0})) => ω.1 s.1)
    Prod.snd (booleanQ i j : Measure _) := by
  have h := indepFun_prod
    (μ := (booleanFieldLaw : Measure (ℕ → Bool)))
    (ν := (booleanFieldLaw : Measure (ℕ → Bool)))
    (X := fun f (s : ↥(Set.univ \ {0})) => f s.1)
    (Y := id)
    (measurable_pi_lambda _ (fun s => measurable_pi_apply s.1)) measurable_id
  simpa only [id_eq, booleanQ, booleanIndependentPair,
    ProbabilityMeasure.toMeasure_prod] using h

/-- Application of the full ordered-limit construction to the explicit fair
Boolean sequence, with the origin removed and unit disagreement bound. -/
noncomputable def booleanOrderedLimitCouplings :
    OrderedLimitCouplings (fun _ => booleanFieldLaw) booleanFieldLaw
      (fun _ => Set.univ) {0} (fun _ => 1) :=
  (nonempty_orderedLimitCouplings
    (Q := booleanQ)
    (μ := fun _ => booleanFieldLaw) (ν := booleanFieldLaw)
    (D := fun _ => Set.univ) (C := {0}) (r := fun _ => 1)
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => booleanFieldLaw) atTop
      (𝓝 booleanFieldLaw))
    boolean_fst boolean_snd
    (fun _ => Eventually.of_forall (fun _ => Set.mem_univ _))
    boolean_independent
    (fun _ _ _ => measureReal_le_one)).some

private abbrev booleanBoth := booleanOrderedLimitCouplings.limit_limit

example : booleanBoth.law.map measurable_fst.aemeasurable = booleanFieldLaw :=
  booleanBoth.map_fst

example : booleanBoth.law.map measurable_snd.aemeasurable = booleanFieldLaw :=
  booleanBoth.map_snd

example : IndepFun
    (fun (ω : (ℕ → Bool) × (ℕ → Bool)) (s : ↥(Set.univ \ {0})) => ω.1 s.1)
    Prod.snd (booleanBoth.law : Measure _) :=
  booleanBoth.independent

example (v : ℕ) :
    (booleanBoth.law : Measure _).real (disagreementAt (A := Bool) v) ≤ 1 :=
  booleanBoth.disagreement_le v

example :
    (booleanBoth.law : Measure ((ℕ → Bool) × (ℕ → Bool))).map
      (fun ω => ((fun (s : ↥(Set.univ \ {0})) => ω.1 s.1), ω.2)) =
      ((booleanBoth.law : Measure ((ℕ → Bool) × (ℕ → Bool))).map
        (fun ω (s : ↥(Set.univ \ {0})) => ω.1 s.1)).prod
        ((booleanBoth.law : Measure ((ℕ → Bool) × (ℕ → Bool))).map Prod.snd) :=
  booleanBoth.joint_law_eq_prod

end

end SquareIce.RaySpinka.LimitCoupling.Client
