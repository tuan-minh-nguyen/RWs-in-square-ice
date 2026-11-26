import SquareIce.Probability.RaySpinkaVisibleRestriction

open Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open TopologicalSpace Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace SquareIce.RaySpinka.VisibleRestriction.Client

noncomputable section

open M7 LimitCoupling

/-- A nonconstant deterministic three-colouring of the two-dimensional
integer lattice. -/
def walkColour (x : Fin 2 → ℤ) : Fin 3 :=
  ⟨(x 0).natAbs % 3, Nat.mod_lt _ (by decide)⟩

lemma walkColour_nonconstant : walkColour (fun _ => 0) ≠ walkColour (fun _ => 1) := by
  intro h
  have hv := congrArg Fin.val h
  simp [walkColour] at hv

/-- Visible restrictions of the same global colouring to increasing boxes. -/
noncomputable def walkField (i : ℕ) : M7.FieldLaw (Fin 2 → ℤ) (Fin 3) where
  domain := (M7.integerBox 2 (i + 1) : Set (Fin 2 → ℤ))
  law := MeasureTheory.diracProba (fun x => walkColour x.1)

/-- The point carrying the law of `walkField i`. -/
def walkVisible (i : ℕ) : ((walkField i).domain → Fin 3) :=
  fun x => walkColour x.1

lemma walkField_law (i : ℕ) : (walkField i).law = MeasureTheory.diracProba (walkVisible i) := rfl

/-- The exact zero rate function. -/
def zeroRate : ℕ → ℝ := fun _ => 0

lemma zeroRate_rateFunction : M7.RateFunction zeroRate where
  nonneg := by intro n; simp [zeroRate]
  nonincreasing := by intro m n hmn; simp [zeroRate]
  tendsto_zero := by
    change Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)
    exact tendsto_const_nhds

/-- The diagonal Dirac coupling of deterministic restrictions is locally
mixing at rate zero, with the literal asymmetric exterior condition. -/
lemma walkField_locallyMixing :
    M7.LocallyMixing (M7.integerBox 2) (M7.integerBox_mono 2)
      (Set.range walkField) zeroRate := by
  intro n hn p q hpM hqM hp hq
  obtain ⟨i, rfl⟩ := hpM
  obtain ⟨j, rfl⟩ := hqM
  let wi : ((walkField i).domain → Fin 3) := walkVisible i
  let wj : ((walkField j).domain → Fin 3) := walkVisible j
  let ν : ProbabilityMeasure (((walkField i).domain → Fin 3) ×
      ((walkField j).domain → Fin 3)) := MeasureTheory.diracProba (wi, wj)
  have hfst : (ν : Measure (((walkField i).domain → Fin 3) ×
      ((walkField j).domain → Fin 3))).map Prod.fst = (walkField i).law.toMeasure := by
    change (Measure.dirac (wi, wj)).map Prod.fst = Measure.dirac wi
    rw [Measure.map_dirac' measurable_fst]
  have hsnd : (ν : Measure (((walkField i).domain → Fin 3) ×
      ((walkField j).domain → Fin 3))).map Prod.snd = (walkField j).law.toMeasure := by
    change (Measure.dirac (wi, wj)).map Prod.snd = Measure.dirac wj
    rw [Measure.map_dirac' measurable_snd]
  have hconst : IndepFun
      (fun _ : ((walkField i).domain → Fin 3) × ((walkField j).domain → Fin 3) =>
        (walkField i).outsideRestriction (M7.integerBox 2 n) wi)
      (fun _ => wj) (ν : Measure (((walkField i).domain → Fin 3) × ((walkField j).domain → Fin 3))) := indepFun_const_left _ _
  have hi : IndepFun
      (fun z => (walkField i).outsideRestriction (M7.integerBox 2 n) z.1)
      Prod.snd (ν : Measure (((walkField i).domain → Fin 3) × ((walkField j).domain → Fin 3))) := by
    apply hconst.congr
    · change ∀ᵐ z ∂Measure.dirac (wi, wj),
        (walkField i).outsideRestriction (M7.integerBox 2 n) wi =
          (walkField i).outsideRestriction (M7.integerBox 2 n) z.1
      apply (ae_dirac_iff (measurableSet_eq_fun measurable_const
        (((walkField i).measurable_outsideRestriction (M7.integerBox 2 n)).comp
          measurable_fst))).2
      rfl
    · change ∀ᵐ z ∂Measure.dirac (wi, wj), wj = z.2
      apply (ae_dirac_iff (measurableSet_eq_fun measurable_const measurable_snd)).2
      rfl
  refine ⟨ν, hfst, hsnd, hi, ?_⟩
  intro k hk v hv
  have hm : MeasurableSet {z : ((walkField i).domain → Fin 3) ×
      ((walkField j).domain → Fin 3) |
      z.1 ⟨v, hp (M7.integerBox_mono 2 hk hv)⟩ ≠
        z.2 ⟨v, hq (M7.integerBox_mono 2 hk hv)⟩} :=
    (LimitCoupling.isClopen_domainDisagreementAt (walkField i).domain (walkField j).domain
      v (hp (M7.integerBox_mono 2 hk hv)) (hq (M7.integerBox_mono 2 hk hv))).1.measurableSet
  change (Measure.dirac (wi, wj)).real _ ≤ 0
  have hnot : (wi, wj) ∉ {z : ((walkField i).domain → Fin 3) ×
      ((walkField j).domain → Fin 3) |
      z.1 ⟨v, hp (M7.integerBox_mono 2 hk hv)⟩ ≠
        z.2 ⟨v, hq (M7.integerBox_mono 2 hk hv)⟩} := by
    simp only [Set.mem_ofPred_eq, not_not]
    rfl
  rw [Measure.real_def, Measure.dirac_apply' _ hm, Set.indicator_of_notMem hnot]
  simp

/-- The visible boxes exhaust the lattice pointwise. -/
lemma walkField_exhausts (v : Fin 2 → ℤ) :
    ∀ᶠ i in atTop, v ∈ (walkField i).domain := by
  obtain ⟨k, hk⟩ := M7.exists_integerBox_cover 2 v
  filter_upwards [eventually_ge_atTop k] with i hi
  exact M7.integerBox_mono 2 (show k ≤ i + 1 by omega) hk

/-- An actual application of the original Proposition 2.2 assembly to the
nonconstant deterministic three-colour source, with all weak-limit and
original visible-domain local-mixing conclusions. -/
theorem deterministic_threeColour_client :
    ∃ π : ProbabilityMeasure ((Fin 2 → ℤ) → Fin 3),
      (∀ a₀ : Fin 3, Tendsto (fun i => (walkField i).paddedLaw a₀) atTop (𝓝 π)) ∧
      M7.LocallyMixing (M7.integerBox 2) (M7.integerBox_mono 2)
        (Set.range walkField ∪ {fullFieldLaw π}) zeroRate := by
  exact raySpinka_proposition_2_2 zeroRate_rateFunction walkField
    walkField_locallyMixing walkField_exhausts

end
end SquareIce.RaySpinka.VisibleRestriction.Client
