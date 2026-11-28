import SquareIce.TorusLimit.CPSTReflectionObstruction

/-!
# The proper-colouring fibres of CPST homomorphism heights

CPST v4, Section 1.1.2, defines homomorphism heights by the unit-increment
condition (3) and the parity condition (2).  The anchored proper-colouring
lift already in `HeightColoring` upgrades to that carrier when its anchor is
even.  This file proves the resulting exact statement: after fixing an even
integer representative of the origin colour there is a unique CPST lift, and
without an anchor the fibre is precisely the orbit of vertical translation by
six.

The same modulus has a measure-theoretic consequence.  Every probability law
on CPST heights has a different law, its vertical-six pushforward, with exactly
the same proper-colouring pushforward.  Thus a colouring law determines no
CPST height law without anchoring information.

This is only the deterministic compatibility and information-loss statement.
It does not prove CPST's Theorem 3.1 (proved in Section 6 of v4), the reflection
argument of Section 3, Gibbs existence or extremality, ergodic decomposition,
entropy-rate affinity, maximal-entropy uniqueness, or a height-law uniqueness
theorem.  No square-ice, Gibbs, or maximal-entropy law is constructed here.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set
open SquareIce Environment

namespace SquareIce.TorusLimit.CPST

open SquareIce.TorusLimit.M7

noncomputable section

/-- The CPST parity condition propagates from an even origin value through
any unit-increment height.  This is the full-plane specialization of the parity
part of CPST v4, Section 1.1.2, with coordinate-sum parity used for `ℤ²`. -/
theorem isHomHeight_of_isHeight_of_even_origin {h : (ℤ × ℤ) → ℤ}
    (hh : IsHeight h) (h0 : Even (h 0)) : IsHomHeight h := by
  refine ⟨hh, fun v => ?_⟩
  let h' : (ℤ × ℤ) → ℤ := fun w => h w - h 0
  have h'0 : h' 0 = 0 := by simp [h']
  have h'Lip : OneLipschitz h' := by
    have hLip : OneLipschitz h := (isHeight_iff_oneLipschitz h).mp hh
    intro x y hxy
    have hstep := hLip x y hxy
    change |(h x - h 0) - (h y - h 0)| = 1
    have hid : (h x - h 0) - (h y - h 0) = h x - h y := by ring
    rw [hid]
    exact hstep
  have hmod := (height_modEq_two h'0 h'Lip v).dvd
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := hmod
  refine ⟨a - b, ?_⟩
  dsimp only [h'] at hb
  omega

/-- **Anchored CPST fibre.**  An even integer with the prescribed residue at
the origin determines exactly one homomorphism height with a prescribed proper
three-colouring.  Both the parity and the modulo-three anchor are explicit. -/
theorem existsUnique_homHeight_of_properColoring (c : ProperColoring) (h₀ : ℤ)
    (h₀even : Even h₀) (hanchor : ((h₀ : ℤ) : ZMod 3) = c.1 0) :
    ∃! f : HomHeight, f.1 0 = h₀ ∧ coloring f = c := by
  obtain ⟨h, ⟨hh, h0, hcolor⟩, hunique⟩ :=
    existsUnique_height_of_properColoring c.1 c.2 h₀ hanchor
  have h0even : Even (h 0) := by
    change Even (h (0, 0))
    rw [h0]
    exact h₀even
  let f : HomHeight := ⟨h, isHomHeight_of_isHeight_of_even_origin hh h0even⟩
  refine ⟨f, ⟨h0, ?_⟩, ?_⟩
  · apply Subtype.ext
    funext v
    exact hcolor v
  · intro g hg
    apply Subtype.ext
    apply hunique g.1
    refine ⟨g.2.1, hg.1, fun v => ?_⟩
    have hc := congrArg (fun q : ProperColoring => q.1 v) hg.2
    exact hc

/-- Every modulo-three colour has an even integer representative.  The three
cases give `0`, `4`, and `2`, respectively; in particular no odd anchor is
silently admitted to the CPST carrier. -/
theorem exists_even_intCast_anchor (a : ZMod 3) :
    ∃ h₀ : ℤ, Even h₀ ∧ ((h₀ : ℤ) : ZMod 3) = a := by
  fin_cases a
  · refine ⟨0, by decide, ?_⟩
    change ((0 : ℤ) : ZMod 3) = (0 : ZMod 3)
    decide
  · refine ⟨4, by decide, ?_⟩
    change ((4 : ℤ) : ZMod 3) = (1 : ZMod 3)
    decide
  · refine ⟨2, by decide, ?_⟩
    change ((2 : ℤ) : ZMod 3) = (2 : ZMod 3)
    decide

/-- Modulo-three reduction is surjective from unanchored CPST heights onto the
actual full-plane proper-colouring carrier. -/
theorem coloring_surjective : Function.Surjective coloring := by
  intro c
  obtain ⟨h₀, h₀even, hanchor⟩ := exists_even_intCast_anchor (c.1 0)
  obtain ⟨f, hf, _⟩ := existsUnique_homHeight_of_properColoring c h₀ h₀even hanchor
  exact ⟨f, hf.2⟩

/-- Vertical translation by any integer multiple of six is invisible after
reduction modulo three. -/
@[simp] lemma coloring_verticalShift_three_mul (k : ℤ) (f : HomHeight) :
    coloring (verticalShift (3 * k) f) = coloring f := by
  apply Subtype.ext
  funext v
  change (((f.1 v + 2 * (3 * k) : ℤ) : ZMod 3)) = (f.1 v : ZMod 3)
  push_cast
  ring_nf
  simp [show (6 : ZMod 3) = 0 by decide]

/-- **Exact unanchored fibre.**  Two CPST heights have the same proper
colouring iff they differ by a vertical six-shift.  The integer indexing the
shift is unique. -/
theorem coloring_eq_iff_existsUnique_verticalShift_three_mul {f g : HomHeight} :
    coloring f = coloring g ↔ ∃! k : ℤ, f = verticalShift (3 * k) g := by
  constructor
  · intro hcolor
    have hc (v : ℤ × ℤ) : ((f.1 v : ℤ) : ZMod 3) = (g.1 v : ZMod 3) :=
      congrArg (fun q : ProperColoring => q.1 v) hcolor
    have hmod3 : (3 : ℤ) ∣ f.1 0 - g.1 0 := by
      have hm := (ZMod.intCast_eq_intCast_iff_dvd_sub (g.1 0) (f.1 0) 3).mp (hc 0).symm
      exact_mod_cast hm
    have hmod2 : (2 : ℤ) ∣ f.1 0 - g.1 0 := by
      have hf := f.2.2 0
      have hg := g.2.2 0
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero] at hf hg
      exact (Int.even_sub.mpr (iff_of_true (even_iff_two_dvd.mpr hf)
        (even_iff_two_dvd.mpr hg))).two_dvd
    obtain ⟨a, ha⟩ := hmod2
    obtain ⟨b, hb⟩ := hmod3
    let k : ℤ := a - b
    have hk : f.1 0 = g.1 0 + 2 * (3 * k) := by
      dsimp only [k]
      omega
    refine ⟨k, ?_, ?_⟩
    · apply Subtype.ext
      apply height_ext_of_mod_three f.2.1 (verticalShift (3 * k) g).2.1
      · intro v
        have hs := congrArg (fun q : ProperColoring => q.1 v)
          (coloring_verticalShift_three_mul k g)
        exact (hc v).trans hs.symm
      · exact hk
    · intro l hl
      have h0 := congrArg (fun q : HomHeight => q.1 0) hl
      change f.1 0 = g.1 0 + 2 * (3 * l) at h0
      dsimp only [k]
      omega
  · rintro ⟨k, hk, _⟩
    rw [hk, coloring_verticalShift_three_mul]

/-- Vertical translation by six changes every probability law on CPST heights.
The origin marginal would otherwise be a probability law on `ℤ` invariant
under translation by the nonzero integer `6`. -/
theorem map_verticalShift_three_ne_self (μ : ProbabilityMeasure HomHeight) :
    Measure.map (verticalShift 3) (μ : Measure HomHeight) ≠ μ := by
  intro hshift
  let origin : HomHeight → ℤ := fun f => f.1 0
  have morigin : Measurable origin := (measurable_pi_apply 0).comp measurable_subtype_coe
  let ρ : Measure ℤ := Measure.map origin (μ : Measure HomHeight)
  have : IsProbabilityMeasure ρ := by
    dsimp only [ρ]
    exact Measure.isProbabilityMeasure_map morigin.aemeasurable
  have hρ : Measure.map (fun z : ℤ => z + 6) ρ = ρ := by
    calc
      Measure.map (fun z : ℤ => z + 6) ρ =
          Measure.map ((fun z : ℤ => z + 6) ∘ origin) (μ : Measure HomHeight) := by
        dsimp only [ρ]
        rw [Measure.map_map (Measurable.of_discrete : Measurable (fun z : ℤ => z + 6)) morigin]
      _ = Measure.map (origin ∘ verticalShift 3) (μ : Measure HomHeight) := by
        apply congrArg (fun q : HomHeight → ℤ => Measure.map q (μ : Measure HomHeight))
        funext f
        simp [origin, verticalShift]
      _ = Measure.map origin (Measure.map (verticalShift 3) (μ : Measure HomHeight)) := by
        rw [Measure.map_map morigin (measurable_verticalShift 3)]
      _ = ρ := by rw [hshift]
  exact map_add_right_ne_self ρ (by norm_num : (6 : ℤ) ≠ 0) hρ

/-- **Colouring does not determine a CPST height law.**  For every CPST height
probability law, the distinct vertical-six pushforward has exactly the same
proper-colouring law.  These are derived comparison laws, not an asserted
realization of any intended square-ice or Gibbs law. -/
theorem exists_ne_probabilityMeasure_with_same_coloring_law
    (μ : ProbabilityMeasure HomHeight) :
    ∃ ν : ProbabilityMeasure HomHeight, ν ≠ μ ∧
      Measure.map coloring (ν : Measure HomHeight) =
        Measure.map coloring (μ : Measure HomHeight) := by
  let ν : ProbabilityMeasure HomHeight := μ.map (measurable_verticalShift 3).aemeasurable
  refine ⟨ν, ?_, ?_⟩
  · intro hν
    apply map_verticalShift_three_ne_self μ
    exact congrArg (fun q : ProbabilityMeasure HomHeight => q.toMeasure) hν
  · exact map_coloring_verticalShift_three (μ : Measure HomHeight)

end

end SquareIce.TorusLimit.CPST
