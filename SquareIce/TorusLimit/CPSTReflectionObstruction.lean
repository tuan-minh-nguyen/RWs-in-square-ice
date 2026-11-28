import SquareIce.TorusLimit.MaxEntropyMixtureRigidity

/-!
# The CPST reflection obstruction and its colouring boundary

This module isolates the final algebraic/measure-theoretic step in Section 3 of
Chandgotia--Peled--Sheffield--Tassy, arXiv:1810.10124v4. It does not state or
prove their difficult uniqueness-up-to-an-additive-constant theorem for ergodic
Gibbs measures. Instead, it proves that the conclusion of that theorem cannot
be coupled with the CPST reflection: a nonzero translation of an integer
probability law would result.

The mod-three dictionary makes the boundary with proper colourings explicit:
a vertical shift by six is invisible to colourings. Thus equality of maximal-
entropy proper-colouring laws is not the CPST height assertion.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set
open SquareIce Environment

namespace SquareIce.TorusLimit.CPST

open SquareIce.TorusLimit.M7

noncomputable section

/-- The exact parity and unit-increment carrier of homomorphism height functions.
CPST's parity condition is expressed using coordinate-sum parity, equivalent to
`L1` parity on the integer lattice. -/
def IsHomHeight (f : (ℤ × ℤ) → ℤ) : Prop :=
  IsHeight f ∧ ∀ v, 2 ∣ f v - (v.1 + v.2)

/-- Unanchored CPST homomorphism heights. Proper colourings are obtained only
after reducing modulo three; no origin value is discarded here. -/
abbrev HomHeight := {f : (ℤ × ℤ) → ℤ // IsHomHeight f}

/-- Add the even constant `2*k`, as in CPST's uniqueness conclusion. -/
def verticalShift (k : ℤ) (f : HomHeight) : HomHeight where
  val v := f.1 v + 2 * k
  property := by
    refine ⟨?_, ?_⟩
    · intro v
      simpa only [add_sub_add_right_eq_sub] using f.2.1 v
    · intro v
      obtain ⟨q, hq⟩ := f.2.2 v
      exact ⟨q + k, by dsimp; omega⟩

/-- Even vertical translation by a nonzero `2*k` is nontrivial on heights. -/
lemma verticalShift_ne_self {k : ℤ} (hk : k ≠ 0) (f : HomHeight) :
    verticalShift k f ≠ f := by
  intro h
  have h0 := congrArg (fun g : HomHeight => g.1 0) h
  dsimp [verticalShift] at h0
  omega

end

end SquareIce.TorusLimit.CPST

namespace SquareIce.TorusLimit.CPST

noncomputable section

/-- The raw CPST reflection `f ↦ f(1-x,-y)-1`. -/
def reflectionRaw (f : HomHeight) (v : ℤ × ℤ) : ℤ :=
  f.1 (1 - v.1, -v.2) - 1

/-- The CPST reflection preserves the homomorphism-height carrier. -/
def reflection (f : HomHeight) : HomHeight where
  val := reflectionRaw f
  property := by
    refine ⟨?_, ?_⟩
    · intro v
      rcases v with ⟨x, y⟩
      constructor
      · have h := (f.2.1 (-x, -y)).1
        rw [abs_sub_comm] at h
        convert h using 1
        all_goals simp [reflectionRaw, east]
        all_goals ring_nf
      · have h := (f.2.1 (1 - x, -y - 1)).2
        rw [abs_sub_comm] at h
        convert h using 1
        all_goals simp [reflectionRaw, north]
        all_goals ring_nf
    · intro v
      obtain ⟨q, hq⟩ := f.2.2 (1 - v.1, -v.2)
      exact ⟨q - v.1 - v.2, by
        rcases v with ⟨x, y⟩
        dsimp [reflectionRaw] at *
        omega⟩

lemma measurable_reflection : Measurable reflection := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro v
  exact ((measurable_pi_apply (1 - v.1, -v.2)).comp
    measurable_subtype_coe).sub measurable_const

/-- The two observable values used in CPST's final contradiction. -/
def pairSum (f : HomHeight) : ℤ := f.1 0 + f.1 (1, 0)

lemma measurable_pairSum : Measurable pairSum := by
  exact (((measurable_pi_apply 0).comp measurable_subtype_coe).add
    ((measurable_pi_apply (1, 0)).comp measurable_subtype_coe))

@[simp] lemma pairSum_reflection (f : HomHeight) :
    pairSum (reflection f) = pairSum f - 2 := by
  change (f.1 (1, 0) - 1) + (f.1 (0, 0) - 1) =
    f.1 0 + f.1 (1, 0) - 2
  rw [show (0 : ℤ × ℤ) = (0, 0) from rfl]
  ring_nf

@[simp] lemma pairSum_verticalShift (k : ℤ) (f : HomHeight) :
    pairSum (verticalShift k f) = pairSum f + 4 * k := by
  simp [pairSum, verticalShift]
  ring_nf

/-- Reduction of an unanchored CPST height to the actual proper-colouring
carrier used by M7. -/
def coloring (f : HomHeight) : SquareIce.TorusLimit.M7.ProperColoring :=
  ⟨fun v => (f.1 v : ZMod 3), SquareIce.height_isProperColoring f.1 f.2.1⟩

/-- An even vertical shift by six is invisible to proper three-colourings. -/
@[simp] lemma coloring_verticalShift_three (f : HomHeight) :
    coloring (verticalShift 3 f) = coloring f := by
  apply Subtype.ext
  funext v
  change (((f.1 v + 2 * 3 : ℤ) : ZMod 3)) = (f.1 v : ZMod 3)
  push_cast
  rw [show (6 : ZMod 3) = 0 by decide, add_zero]

lemma measurable_verticalShift (k : ℤ) : Measurable (verticalShift k) := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro v
  exact ((measurable_pi_apply v).comp measurable_subtype_coe).add measurable_const

lemma measurable_coloring : Measurable coloring := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro v
  exact (continuous_of_discreteTopology :
    Continuous (fun n : ℤ => (n : ZMod 3))).measurable.comp
      ((measurable_pi_apply v).comp measurable_subtype_coe)

/-- The mod-three colouring law is unchanged by pushforward under the nontrivial
vertical shift by six. -/
@[simp] lemma map_coloring_verticalShift_three (ρ : Measure HomHeight) :
    Measure.map coloring (Measure.map (verticalShift 3) ρ) = Measure.map coloring ρ := by
  rw [Measure.map_map measurable_coloring (measurable_verticalShift 3)]
  simp only [Function.comp_def, coloring_verticalShift_three]

end

end SquareIce.TorusLimit.CPST

namespace SquareIce.TorusLimit.CPST

noncomputable section

/-- A probability law on the integers cannot be invariant under translation by
a nonzero integer.  No integrability of the integer-valued observable is used:
a positive-mass point has an infinite pairwise-disjoint orbit of equal mass. -/
theorem map_add_right_ne_self (ρ : Measure ℤ) [IsProbabilityMeasure ρ]
    {c : ℤ} (hc : c ≠ 0) :
    Measure.map (fun x : ℤ => x + c) ρ ≠ ρ := by
  intro hmap
  have hs (a : ℤ) : ρ {a + c} = ρ {a} := by
    have hm := congrArg (fun τ : Measure ℤ => τ {a + c}) hmap
    have hpre : (fun x : ℤ => x + c) ⁻¹' ({a + c} : Set ℤ) = {a} := by
      ext x
      simp
    have hm' := Measure.map_apply (μ := ρ) (f := fun x : ℤ => x + c)
      (measurable_id.add_const c) (s := {a + c}) (measurableSet_singleton _)
    rw [hm', hpre] at hm
    exact hm.symm
  obtain ⟨a, ha⟩ := ρ.toPMF.support_nonempty
  have ha0 : ρ {a} ≠ 0 := by
    simpa only [PMF.mem_support_iff, Measure.toPMF_apply] using ha
  let point : ℕ → ℤ := fun n => a + (n : ℤ) * c
  have hpoint (n : ℕ) : ρ {point n} = ρ {a} := by
    induction n with
    | zero => simp [point]
    | succ n ih =>
        rw [show point (n + 1) = point n + c by
          simp only [point, Nat.cast_add, Nat.cast_one]
          ring, hs, ih]
  have hinj : Function.Injective point := by
    intro m n hmn
    dsimp [point] at hmn
    have hmul : (m : ℤ) * c = (n : ℤ) * c := add_left_cancel hmn
    exact_mod_cast mul_right_cancel₀ hc hmul
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => ({point n} : Set ℤ)) := by
    intro m n hmn
    simp only [Function.onFun, Set.disjoint_singleton]
    exact fun h => hmn (hinj h)
  have htop : (∑' n : ℕ, ρ {point n}) ≤ (1 : ℝ≥0∞) := by
    calc
      (∑' n : ℕ, ρ {point n}) ≤ ρ (⋃ n : ℕ, {point n}) :=
        tsum_meas_le_meas_iUnion_of_disjoint ρ (fun _ => measurableSet_singleton _)
          hdisj
      _ ≤ ρ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  simp_rw [hpoint] at htop
  rw [ENNReal.tsum_const_eq_top_of_ne_zero ha0] at htop
  simp at htop

end

end SquareIce.TorusLimit.CPST

namespace SquareIce.TorusLimit.CPST

noncomputable section

/-- The conclusion of CPST's uniqueness theorem, specialized to a law and its
reflected law.  The integer `k`, the coupling, its two marginals and the almost-
sure relation `f = g + 2*k` are all explicit.  This predicate is intentionally
not asserted as an axiom or as a consequence of maximal-entropy colourings. -/
def VerticalReflectionCoupling (μ : ProbabilityMeasure HomHeight) : Prop :=
  ∃ (k : ℤ) (κ : ProbabilityMeasure (HomHeight × HomHeight)),
    Measure.map Prod.fst (κ : Measure (HomHeight × HomHeight)) =
      (μ : Measure HomHeight) ∧
    Measure.map Prod.snd (κ : Measure (HomHeight × HomHeight)) =
      Measure.map reflection (μ : Measure HomHeight) ∧
    ∀ᵐ p ∂(κ : Measure (HomHeight × HomHeight)),
      p.1 = verticalShift k p.2

end

end SquareIce.TorusLimit.CPST

namespace SquareIce.TorusLimit.CPST

noncomputable section

/-- CPST's final reflection obstruction.  No probability law on the actual
homomorphism-height carrier can admit the stated vertical coupling with its
reflected law: on `pairSum`, that coupling would be invariance under translation
by `4*k - 2`, a nonzero integer.

This does not assume or prove that the law is Gibbs, ergodic, or even-translation
invariant.  Those are hypotheses of the source theorem that could supply
`VerticalReflectionCoupling`; the contradiction proved here is entirely
independent of them. -/
theorem not_verticalReflectionCoupling (μ : ProbabilityMeasure HomHeight) :
    ¬ VerticalReflectionCoupling μ := by
  rintro ⟨k, κ, hfst, hsnd, hrel⟩
  let ρ : Measure ℤ := Measure.map pairSum (μ : Measure HomHeight)
  have : IsProbabilityMeasure ρ := by
    dsimp [ρ]
    exact Measure.isProbabilityMeasure_map measurable_pairSum.aemeasurable
  have hpair : (fun p : HomHeight × HomHeight => pairSum p.1) =ᵐ[
      (κ : Measure (HomHeight × HomHeight))]
      (fun p => pairSum p.2 + 4 * k) := by
    filter_upwards [hrel] with p hp
    rw [hp, pairSum_verticalShift]
  have hleft : Measure.map (fun p : HomHeight × HomHeight => pairSum p.1)
      (κ : Measure (HomHeight × HomHeight)) = ρ := by
    change Measure.map (pairSum ∘ Prod.fst)
      (κ : Measure (HomHeight × HomHeight)) = ρ
    rw [← Measure.map_map measurable_pairSum measurable_fst, hfst]
  have hright : Measure.map (fun p : HomHeight × HomHeight => pairSum p.2 + 4 * k)
      (κ : Measure (HomHeight × HomHeight)) =
      Measure.map (fun z : ℤ => z + (4 * k - 2)) ρ := by
    calc
      Measure.map (fun p : HomHeight × HomHeight => pairSum p.2 + 4 * k)
          (κ : Measure (HomHeight × HomHeight)) =
          Measure.map (fun z : ℤ => z + 4 * k)
            (Measure.map pairSum (Measure.map Prod.snd
              (κ : Measure (HomHeight × HomHeight)))) := by
        rw [Measure.map_map (Measurable.of_discrete :
            Measurable (fun z : ℤ => z + 4 * k)) measurable_pairSum,
          Measure.map_map ((Measurable.of_discrete :
            Measurable (fun z : ℤ => z + 4 * k)).comp measurable_pairSum)
            measurable_snd]
        rfl
      _ = Measure.map (fun z : ℤ => z + 4 * k)
            (Measure.map pairSum (Measure.map reflection
              (μ : Measure HomHeight))) := by rw [hsnd]
      _ = Measure.map (fun z : ℤ => z + 4 * k)
            (Measure.map (fun f : HomHeight => pairSum f - 2)
              (μ : Measure HomHeight)) := by
        rw [Measure.map_map measurable_pairSum measurable_reflection]
        simp only [Function.comp_def, pairSum_reflection]
      _ = Measure.map (fun z : ℤ => z + 4 * k)
          (Measure.map (fun z : ℤ => z - 2) ρ) := by
        dsimp [ρ]
        congr 1
        rw [Measure.map_map (Measurable.of_discrete :
          Measurable (fun z : ℤ => z - 2)) measurable_pairSum]
        rfl
      _ = Measure.map (fun z : ℤ => z + (4 * k - 2)) ρ := by
        rw [Measure.map_map (Measurable.of_discrete :
            Measurable (fun z : ℤ => z + 4 * k))
          (Measurable.of_discrete : Measurable (fun z : ℤ => z - 2))]
        apply Measure.map_congr
        filter_upwards [] with z
        dsimp [Function.comp_def]
        ring
  have hshift : Measure.map (fun z : ℤ => z + (4 * k - 2)) ρ = ρ := by
    rw [← hright, ← hleft]
    exact Measure.map_congr hpair.symm
  exact map_add_right_ne_self ρ (c := 4 * k - 2) (by omega) hshift

end

end SquareIce.TorusLimit.CPST
