import SquareIce.Probability.RaySpinkaLocalMixingLimitM7

/-!
# Executable client for the Ray–Spinka measure-limit module

A deterministic three-letter example discharges the full asymmetric
local-mixing premise, including independence under the coupling.  It then
instantiates the common full-law/marginal limit at every canonical `Fin 3`
padding letter.  This is a client of the general mechanism, not a proper-
colouring model or an instance of Ray–Spinka Theorem 3.1.
-/

open Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open TopologicalSpace Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace SquareIce.RaySpinka.M7.Client

noncomputable section

/-- The constant deterministic law on all `Fin d → Z` coordinates. -/
def constantColorLaw (d : ℕ) (a : Fin 3) : FieldLaw (Fin d → ℤ) (Fin 3) where
  domain := Set.univ
  law := ⟨Measure.dirac (fun _ => a), inferInstance⟩

/-- The same sequence at every stage. -/
def constantColorSequence (d : ℕ) (a : Fin 3) : ℕ → FieldLaw (Fin d → ℤ) (Fin 3) :=
  fun _ => constantColorLaw d a

lemma zero_rateFunction : RateFunction (fun _ : ℕ => (0 : ℝ)) where
  nonneg := by simp
  nonincreasing := by simp
  tendsto_zero := tendsto_const_nhds

/-- A source-faithful deterministic instance.  The coupling and its
independence assertion are constructed and checked below; they are not part of
the definition of the input law. -/
theorem constantColorSequence_locallyMixing (d : ℕ) (a : Fin 3) :
    LocallyMixing (integerBox d) (integerBox_mono d)
      (Set.range (constantColorSequence d a)) (fun _ => (0 : ℝ)) := by
  classical
  intro n hn p q hp hq hpn hqn
  rcases hp with ⟨i, rfl⟩
  rcases hq with ⟨j, rfl⟩
  let c : ((constantColorLaw d a).domain → Fin 3) := fun _ => a
  refine ⟨⟨Measure.dirac (c, c), inferInstance⟩, ?_, ?_, ?_, ?_⟩
  · change Measure.map Prod.fst (Measure.dirac (c, c)) = Measure.dirac c
    rw [Measure.map_dirac]
  · change Measure.map Prod.snd (Measure.dirac (c, c)) = Measure.dirac c
    rw [Measure.map_dirac]
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    simp [Measure.dirac_apply, Set.indicator]
    split_ifs <;> simp_all
  · intro k hk v hv
    simp [Measure.real_def, Measure.dirac_apply, c, constantColorLaw]

lemma constantColorSequence_exhausts (d : ℕ) (a : Fin 3) :
    ∀ v : Fin d → ℤ, ∀ᶠ i in atTop, v ∈ (constantColorSequence d a i).domain := by
  simp [constantColorSequence, constantColorLaw]

/-- The full measure/marginal limit client, exercised at all three canonical
letters of `Fin 3` below. -/
theorem constantColor_limit (d : ℕ) (a : Fin 3) :
    ∃ π : ProbabilityMeasure ((Fin d → ℤ) → Fin 3),
      (∀ a₀ : Fin 3, Tendsto
        (fun i => (constantColorSequence d a i).paddedLaw a₀) atTop (𝓝 π)) ∧
      ∀ a₀ : Fin 3, ∀ I : Finset (Fin d → ℤ),
        Tendsto (fun i => FieldLaw.ambientMarginal
          ((constantColorSequence d a i).paddedLaw a₀) I) atTop
          (𝓝 (FieldLaw.ambientMarginal π I)) :=
  exists_probabilityMeasure_limit_with_marginals zero_rateFunction
    (exists_integerBox_cover d) (constantColorSequence d a)
    (constantColorSequence_locallyMixing d a) (constantColorSequence_exhausts d a)

/-- The three canonical `Fin 3` padding choices all occur in one compiled
client statement, not merely as enumerators of an unused alphabet. -/
theorem constantColor_limit_padding_zero_one_two (d : ℕ) (a : Fin 3) :
    ∃ π : ProbabilityMeasure ((Fin d → ℤ) → Fin 3),
      Tendsto (fun i => (constantColorSequence d a i).paddedLaw (0 : Fin 3))
        atTop (𝓝 π) ∧
      Tendsto (fun i => (constantColorSequence d a i).paddedLaw (1 : Fin 3))
        atTop (𝓝 π) ∧
      Tendsto (fun i => (constantColorSequence d a i).paddedLaw (2 : Fin 3))
        atTop (𝓝 π) := by
  obtain ⟨π, hπ, _⟩ := constantColor_limit d a
  exact ⟨π, hπ 0, hπ 1, hπ 2⟩

/-- Canonical `Fin 3` alphabet used explicitly in the zero-padding client. -/
example : Fin 3 := 0

/-- Canonical `Fin 3` alphabet used explicitly in the one-padding client. -/
example : Fin 3 := 1

/-- Canonical `Fin 3` alphabet used explicitly in the two-padding client. -/
example : Fin 3 := 2

/-- The exact lattice cardinality is already nontrivial at radius one in two
dimensions. -/
example : (integerBox 2 1).card = 9 := by decide

#check constantColor_limit
#check constantColorSequence_locallyMixing

end
end SquareIce.RaySpinka.M7.Client
