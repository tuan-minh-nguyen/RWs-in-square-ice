import SquareIce.Probability.RaySpinkaProposition41StoppedApplicability

set_option warningAsError true

/-!
# Proposition 4.1 with the source exponent, and its global count event

The source upper tail in Ray--Spinka (4.1) has
`log (min (n / a) k)`, not `log (min a k)`. This file keeps that primary
statement verbatim and derives the native global `{N ≥ 2, N' ≤ b}` event.
The only geometric comparison is the one at the scale being estimated.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.ExactProposition41GlobalMass

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.Equation48GlobalMass
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open SquareIce.RaySpinka.UnconditionedStoppedReturn
open SquareIce.RaySpinka.UnconditionedReturnEmptyFibres
open SquareIce.RaySpinka.Cor43SourceGeometry
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.Coupling
open LoopGeometry

noncomputable section

local instance exactProposition41PropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Ray--Spinka Proposition 4.1 on a prescribed stopped native trace. In
particular `intersecting` is literally (4.1), including the real quotient
`n / a` inside the logarithm. The desired global good event is not a field. -/
structure ExactSourceProposition41OnStoppedLaw {α : Type*} [Fintype α]
    (μ : PMF α) (height : α → ℤ × ℤ → ℤ)
    (root : ∀ x, EssentialLoopDatum (height x) v) (stop : α → ℕ) : Type where
  stop_stopped : ∀ x, IsStoppedTrace (stop x) (root x)
  outsideC : ℝ
  outsidec : ℝ
  insideC : ℝ
  insidec : ℝ
  outsideC_pos : 0 < outsideC
  outsidec_pos : 0 < outsidec
  insideC_pos : 0 < insideC
  insidec_pos : 0 < insidec
  intersecting : ∀ (k a n : ℕ), 200 ≤ k → 1 ≤ a →
    outsideC * a ≤ (n : ℝ) →
    Coupling.probability μ {x |
      n ≤ annulusIntersectionCount (vertexBox v k) (vertexBox v (2 ^ a * k))
        (genuineEssentialTrace (stop x) (root x))} ≤
      Real.exp (-outsidec * n * Real.log (min ((n : ℝ) / (a : ℝ)) (k : ℝ)))
  contained : ∀ (k a kInner : ℕ), 1 ≤ a → 200 ≤ kInner →
    k = 2 ^ a * kInner → BoxDomainHypothesis v k root →
    Coupling.probability μ {x |
      (annulusContainedCount (vertexBox v kInner) (vertexBox v k)
        (genuineEssentialTrace (stop x) (root x)) : ℝ) ≤ insidec * a} ≤
      insideC * Real.exp (-insidec * a)

/-- The outside-count coefficient depends only on the constants in the
upper tail. -/
theorem exists_sourceOutsideCountCap (C c : ℝ) (hc : 0 < c) :
    ∃ B : ℕ, 2 ≤ B ∧ C ≤ (B : ℝ) ∧ Real.log 4 ≤ c * B * Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨B, hB⟩ := exists_nat_gt (max 2 (max C (Real.log 4 / (c * Real.log 2))))
  have htwo : (2 : ℝ) ≤ B := (le_max_left _ _).trans hB.le
  have hC : C ≤ (B : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hB.le)
  have hquot : Real.log 4 / (c * Real.log 2) ≤ (B : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hB.le)
  have hbudget := (div_le_iff₀ (mul_pos hc hlog)).1 hquot
  refine ⟨B, by exact_mod_cast htwo, hC, ?_⟩
  calc
    Real.log 4 ≤ (B : ℝ) * (c * Real.log 2) := hbudget
    _ = c * B * Real.log 2 := by ring

/-- The width of the inner annulus depends only on the constants in the
lower tail. -/
theorem exists_sourceInnerExponent (C c : ℝ) (hc : 0 < c) :
    ∃ d : ℕ, 1 ≤ d ∧ max 1 (Real.log (4 * C)) ≤ c * d := by
  obtain ⟨d, hd⟩ := exists_nat_gt (max 1 (max 1 (Real.log (4 * C)) / c))
  have hd1 : (1 : ℝ) ≤ d := (le_max_left _ _).trans hd.le
  have hquot := (le_max_right (1 : ℝ) (max 1 (Real.log (4 * C)) / c)).trans hd.le
  exact ⟨d, by exact_mod_cast hd1, by
    simpa only [mul_comm] using (div_le_iff₀ hc).1 hquot⟩

/-- Every sufficiently large dyadic test box admits an inner box of the
prescribed annulus width and radius at least 200. -/
theorem exists_sourceInnerScale {d s : ℕ} (hs : 2 ^ (d + 8) ≤ (2 : ℕ) ^ s) :
    ∃ k : ℕ, 200 ≤ k ∧ 2 ^ s = 2 ^ d * k := by
  have hds : d + 8 ≤ s := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).1 hs
  refine ⟨2 ^ (s - d), ?_, ?_⟩
  · exact (by decide : 200 ≤ 2 ^ 8).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [← pow_add]
    congr 1
    omega

/-- With this coefficient, the outside-count tail is at most one quarter
uniformly over the annulus and the stopped interior law. -/
theorem outsideCount_tail_le_quarter_of_exactSource {α : Type*} [Fintype α]
    (μ : PMF α) (height : α → ℤ × ℤ → ℤ)
    (root : ∀ x, EssentialLoopDatum (height x) v) (stop : α → ℕ)
    (P : ExactSourceProposition41OnStoppedLaw μ height root stop)
    {k a B : ℕ} (hk : 200 ≤ k) (ha : 1 ≤ a)
    (hB : 2 ≤ B) (hBC : P.outsideC ≤ B)
    (hlog : Real.log 4 ≤ P.outsidec * B * Real.log 2)
    (hcomp : ∀ x, outsideCount (vertexBox v k)
        (genuineDomainTrace (stop x) (root x)) ≤
      annulusIntersectionCount (vertexBox v k) (vertexBox v (2 ^ a * k))
        (genuineEssentialTrace (stop x) (root x))) :
    Coupling.probability μ {x | B * a + 1 ≤ outsideCount (vertexBox v k)
      (genuineDomainTrace (stop x) (root x))} ≤ 1 / 4 := by
  let n := B * a + 1
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have han : (B : ℝ) * a ≤ (n : ℝ) := by
    exact_mod_cast (Nat.le_succ (B * a))
  have hthreshold : P.outsideC * a ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_right hBC ha0.le).trans han
  have hBn : (B : ℝ) ≤ n := by
    have hnat : B ≤ n :=
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left B ha : B ≤ B * a).trans
        (Nat.le_succ _)
    exact_mod_cast hnat
  have htwo : (2 : ℝ) ≤ min ((n : ℝ) / a) (k : ℝ) :=
    le_min ((by exact_mod_cast hB : (2 : ℝ) ≤ B).trans ((le_div_iff₀ ha0).2 han))
      (by exact_mod_cast (show 2 ≤ k by omega))
  have hlogMin := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) htwo
  have hlogn : Real.log 4 ≤ P.outsidec * n * Real.log (min ((n : ℝ) / a) (k : ℝ)) :=
    hlog.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hBn P.outsidec_pos.le) hlogMin
      (Real.log_nonneg (by norm_num)) (mul_nonneg P.outsidec_pos.le (Nat.cast_nonneg n)))
  have htail : Real.exp (-P.outsidec * n * Real.log (min ((n : ℝ) / a) (k : ℝ))) ≤
      1 / 4 := calc
    _ ≤ Real.exp (-Real.log 4) :=
      Real.exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg hlogn)
    _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
  refine (Coupling.probability_mono ?_).trans
    ((P.intersecting k a n hk ha hthreshold).trans htail)
  intro x hx
  exact hx.trans (hcomp x)

/-- The same outside-count estimate with its coefficient chosen from the
cited tail constants. -/
theorem exists_nativeOutsideConstant_tail_of_exactSource {α : Type*} [Fintype α]
    (μ : PMF α) (height : α → ℤ × ℤ → ℤ)
    (root : ∀ x, EssentialLoopDatum (height x) v) (stop : α → ℕ)
    (P : ExactSourceProposition41OnStoppedLaw μ height root stop)
    {k a : ℕ} (hk : 200 ≤ k) (ha : 1 ≤ a)
    (hcomp : ∀ x, outsideCount (vertexBox v k)
        (genuineDomainTrace (stop x) (root x)) ≤
      annulusIntersectionCount (vertexBox v k) (vertexBox v (2 ^ a * k))
        (genuineEssentialTrace (stop x) (root x))) :
    ∃ b C : ℕ, b = C * a ∧
      P.outsideC * a ≤ (b + 1 : ℝ) ∧
      Coupling.probability μ {x | b + 1 ≤ outsideCount (vertexBox v k)
        (genuineDomainTrace (stop x) (root x))} ≤ 1 / 4 := by
  obtain ⟨B, hB, hBC, hlog⟩ := exists_sourceOutsideCountCap _ _ P.outsidec_pos
  refine ⟨B * a, B, rfl, ?_, outsideCount_tail_le_quarter_of_exactSource
    μ height root stop P hk ha hB hBC hlog hcomp⟩
  calc
    P.outsideC * a ≤ (B : ℝ) * a := mul_le_mul_of_nonneg_right hBC (Nat.cast_nonneg a)
    _ ≤ ((B * a : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_mul]
      exact le_add_of_nonneg_right zero_le_one

/-- The stopped count event has mass at least one half at a prescribed
outside-count coefficient. -/
theorem globalMass_half_of_exactSource_at_cap {α : Type*} [Fintype α]
    (μ : PMF α) (height : α → ℤ × ℤ → ℤ)
    (root : ∀ x, EssentialLoopDatum (height x) v) (stop : α → ℕ)
    (P : ExactSourceProposition41OnStoppedLaw μ height root stop)
    {k a aInner kInner B : ℕ} (hk : 200 ≤ k)
    (haInner : 1 ≤ aInner) (hkInner : 200 ≤ kInner)
    (hscale : k = 2 ^ aInner * kInner)
    (hbox : BoxDomainHypothesis v k root)
    (hlarge : max 1 (Real.log (4 * P.insideC)) ≤ P.insidec * aInner)
    (hB : 2 ≤ B) (hBC : P.outsideC ≤ B)
    (hlog : Real.log 4 ≤ P.outsidec * B * Real.log 2)
    (hcomp : ∀ x, outsideCount (vertexBox v k)
        (genuineDomainTrace (stop x) (root x)) ≤
      annulusIntersectionCount (vertexBox v k) (vertexBox v (2 ^ (a + 1) * k))
        (genuineEssentialTrace (stop x) (root x))) :
    1 / 2 ≤ Coupling.probability μ
      {x | StoppedCountGood (vertexBox v k) (B * (a + 1)) root stop x} := by
  let b := B * (a + 1)
  have hout := outsideCount_tail_le_quarter_of_exactSource
    μ height root stop P hk (Nat.zero_lt_succ a) hB hBC hlog hcomp
  let G : Set α := {x | StoppedCountGood (vertexBox v k) b root stop x}
  let U : Set α := {x | b + 1 ≤ outsideCount (vertexBox v k)
    (genuineDomainTrace (stop x) (root x))}
  let I : Set α := {x | (insideCount (vertexBox v k)
    (genuineDomainTrace (stop x) (root x)) : ℝ) ≤ P.insidec * aInner}
  have hin : Coupling.probability μ I ≤ 1 / 4 := by
    apply (Coupling.probability_mono ?_).trans
      ((P.contained k aInner kInner haInner hkInner hscale hbox).trans
        (contained_tail_le_quarter P.insideC_pos hlarge))
    intro x hx
    have hle := annulusContainedCount_le_insideCount
      (vertexBox v kInner) (vertexBox v k) (genuineEssentialTrace (stop x) (root x))
    change (annulusContainedCount (vertexBox v kInner) (vertexBox v k)
      (genuineEssentialTrace (stop x) (root x)) : ℝ) ≤ P.insidec * aInner
    change (insideCount (vertexBox v k)
      (genuineDomainTrace (stop x) (root x)) : ℝ) ≤ P.insidec * aInner at hx
    exact (by exact_mod_cast hle : (annulusContainedCount (vertexBox v kInner)
        (vertexBox v k) (genuineEssentialTrace (stop x) (root x)) : ℝ) ≤
      (insideCount (vertexBox v k) (genuineDomainTrace (stop x) (root x)) : ℝ)).trans hx
  have hcsub : Gᶜ ⊆ U ∪ I := by
    intro x hx
    have hx' : ¬ (2 ≤ insideCount (vertexBox v k)
        (genuineDomainTrace (stop x) (root x)) ∧
      outsideCount (vertexBox v k) (genuineDomainTrace (stop x) (root x)) ≤ b) := hx
    by_cases hN : 2 ≤ insideCount (vertexBox v k)
      (genuineDomainTrace (stop x) (root x))
    · have hgt : b < outsideCount (vertexBox v k)
          (genuineDomainTrace (stop x) (root x)) := by
        by_contra hn
        exact hx' ⟨hN, by omega⟩
      exact Or.inl (by exact_mod_cast hgt)
    · exact Or.inr (by
        change (insideCount (vertexBox v k)
          (genuineDomainTrace (stop x) (root x)) : ℝ) ≤ P.insidec * aInner
        have hlevel : 1 ≤ P.insidec * aInner := (le_max_left _ _).trans hlarge
        have hnr : (insideCount (vertexBox v k)
          (genuineDomainTrace (stop x) (root x)) : ℝ) ≤ 1 := by
          exact_mod_cast (by omega)
        exact hnr.trans hlevel)
  have hbad : Coupling.probability μ Gᶜ ≤ 1 / 2 := by
    calc
      Coupling.probability μ Gᶜ ≤ Coupling.probability μ (U ∪ I) :=
        Coupling.probability_mono hcsub
      _ ≤ Coupling.probability μ U + Coupling.probability μ I :=
        SecondLargeDomain.probability_union_le μ U I
      _ ≤ 1 / 2 := by
        have houtU : Coupling.probability μ U ≤ 1 / 4 := hout
        linarith
  have hadd := Coupling.probability_add_compl μ G
  change 1 / 2 ≤ Coupling.probability μ G
  linarith

/-- The actual global stopped count event, derived from the literal primary
Proposition 4.1. Only one one-scale upper-count comparison is required. -/
theorem exists_globalMass_half_of_exactSource {α : Type*} [Fintype α]
    (μ : PMF α) (height : α → ℤ × ℤ → ℤ)
    (root : ∀ x, EssentialLoopDatum (height x) v) (stop : α → ℕ)
    (P : ExactSourceProposition41OnStoppedLaw μ height root stop)
    {k a aInner kInner : ℕ} (hk : 200 ≤ k)
    (haInner : 1 ≤ aInner) (hkInner : 200 ≤ kInner)
    (hscale : k = 2 ^ aInner * kInner)
    (hbox : BoxDomainHypothesis v k root)
    (hlarge : max 1 (Real.log (4 * P.insideC)) ≤ P.insidec * aInner)
    (hcomp : ∀ x, outsideCount (vertexBox v k)
        (genuineDomainTrace (stop x) (root x)) ≤
      annulusIntersectionCount (vertexBox v k) (vertexBox v (2 ^ (a + 1) * k))
        (genuineEssentialTrace (stop x) (root x))) :
    ∃ C : ℕ, 1 / 2 ≤ Coupling.probability μ
      {x | StoppedCountGood (vertexBox v k) (C * (a + 1)) root stop x} := by
  obtain ⟨B, hB, hBC, hlog⟩ := exists_sourceOutsideCountCap _ _ P.outsidec_pos
  exact ⟨B, globalMass_half_of_exactSource_at_cap
    μ height root stop P hk haInner hkInner hscale hbox hlarge hB hBC hlog hcomp⟩

/-- Exact Proposition 4.1 on an unconditioned uniform interior law. -/
abbrev InteriorExactProposition41Input (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (stop : InteriorExtension γ a 0 → ℕ)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)] :=
  ExactSourceProposition41OnStoppedLaw (interiorUniformLaw γ a 0)
    (fun h => extendedHeight γ h)
    (fun h => interiorRoot γ a 0 h0 h) stop

/-- The stopped count estimate on a uniform interior of the current domain. -/
theorem sourceDomain_completeSourceLoopCountEvent_half_of_exactSource_at_cap
    {K a s : ℕ} (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    (stop : InteriorExtension G.current a0 0 → ℕ)
    (P : InteriorExactProposition41Input G.current a0 h0 stop)
    (H : DomainDataOutsideCountLeAnnulusIntersection G a0 h0 stop)
    {aInner kInner B : ℕ} (hk : 200 ≤ K) (haInner : 1 ≤ aInner)
    (hkInner : 200 ≤ kInner)
    (hscale : 2 ^ (s - a) = 2 ^ aInner * kInner)
    (hlarge : max 1 (Real.log (4 * P.insideC)) ≤ P.insidec * aInner)
    (hB : 2 ≤ B) (hBC : P.outsideC ≤ B)
    (hlog : Real.log 4 ≤ P.outsidec * B * Real.log 2) :
    1 / 2 ≤ Coupling.probability (interiorUniformLaw G.current a0 0)
      {x | CompleteSourceLoopCountEvent (testBox G) G.current a0 h0
        (loopCountBound G B) x} := by
  have hk' : 200 ≤ 2 ^ (s - a) := hk.trans G.largeTest
  have hcomp : ∀ x, outsideCount (vertexBox v (2 ^ (s - a)))
      (genuineDomainTrace (stop x) (interiorRoot G.current a0 0 h0 x)) ≤
    annulusIntersectionCount (vertexBox v (2 ^ (s - a)))
      (vertexBox v (2 ^ (a + 1) * 2 ^ (s - a)))
      (genuineEssentialTrace (stop x) (interiorRoot G.current a0 0 h0 x)) := by
    intro x
    rw [(domainData_annulus_scales G).1]
    exact H x
  have hmass := globalMass_half_of_exactSource_at_cap
    (interiorUniformLaw G.current a0 0) (fun x => extendedHeight G.current x)
    (fun x => interiorRoot G.current a0 0 h0 x) stop P hk' haInner hkInner
    hscale (sourceDomain_boxDomainHypothesis G a0 h0) hlarge hB hBC hlog hcomp
  apply hmass.trans
  apply Coupling.probability_mono
  intro x hx
  exact ⟨stop x, P.stop_stopped x, hx.1, hx.2⟩

/-- The global good-count mass on the actual `DomainData` law, using the exact
source exponent and only the stated one-scale enclosure comparison. -/
theorem exists_sourceDomain_completeSourceLoopCountEvent_half_of_exactSource
    {K a s : ℕ} (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    (stop : InteriorExtension G.current a0 0 → ℕ)
    (P : InteriorExactProposition41Input G.current a0 h0 stop)
    (H : DomainDataOutsideCountLeAnnulusIntersection G a0 h0 stop)
    {aInner kInner : ℕ} (hk : 200 ≤ K) (haInner : 1 ≤ aInner)
    (hkInner : 200 ≤ kInner)
    (hscale : 2 ^ (s - a) = 2 ^ aInner * kInner)
    (hlarge : max 1 (Real.log (4 * P.insideC)) ≤ P.insidec * aInner) :
    ∃ C : ℕ, 1 / 2 ≤ Coupling.probability (interiorUniformLaw G.current a0 0)
      {x | CompleteSourceLoopCountEvent (testBox G) G.current a0 h0
        (loopCountBound G C) x} := by
  obtain ⟨B, hB, hBC, hlog⟩ := exists_sourceOutsideCountCap _ _ P.outsidec_pos
  exact ⟨B, sourceDomain_completeSourceLoopCountEvent_half_of_exactSource_at_cap
    G a0 h0 stop P H hk haInner hkInner hscale hlarge hB hBC hlog⟩

/-- The return probability at a prescribed outside-count coefficient. -/
theorem sourceDomain_returnDepth_exactZero_of_exactSource_at_cap
    {K a s : ℕ} (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ)))
    (ha : a0.1 ∈ G.current.circuit) (h0 : (0 : ℤ) % 2 = 0)
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    (stop : InteriorExtension G.current a0 0 → ℕ)
    (P : InteriorExactProposition41Input G.current a0 h0 stop)
    (H : DomainDataOutsideCountLeAnnulusIntersection G a0 h0 stop)
    {aInner kInner B : ℕ} (hk : 200 ≤ K) (haInner : 1 ≤ aInner)
    (hkInner : 200 ≤ kInner)
    (hscale : 2 ^ (s - a) = 2 ^ aInner * kInner)
    (hlarge : max 1 (Real.log (4 * P.insideC)) ≤ P.insidec * aInner)
    (hB : 2 ≤ B) (hBC : P.outsideC ≤ B)
    (hlog : Real.log 4 ≤ P.outsidec * B * Real.log 2)
    (hgeom : ∀ j, j ≤ loopCountBound G B →
      Nonempty (SurvivingExtension G.current a0 0 h0
        (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry G.current a0 ha 0 h0
        (2 * zeroHeightReturnIndex j)) :
    1 / (4 * Real.sqrt (loopCountBound G B + 2)) ≤
      Coupling.probability (interiorUniformLaw G.current a0 0)
        {x | HasExactZeroFirstInsideOnInterior (testBox G) G.current a0 h0
          (returnDepth G B) x} := by
  have hgood := sourceDomain_completeSourceLoopCountEvent_half_of_exactSource_at_cap
    G a0 h0 stop P H hk haInner hkInner hscale hlarge hB hBC hlog
  exact probability_sourceDomain_unconditioned_stopped_returnDepth_exactZeroFirstInside_uniform_lower
    G B a0 ha h0 hgeom hgood

/-- Exact-source return client. The only non-source geometric inputs are the
one-scale upper-count comparison and the per-return reflection geometry. -/
theorem exists_sourceDomain_returnDepth_exactZero_of_exactSource
    {K a s : ℕ} (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ)))
    (ha : a0.1 ∈ G.current.circuit) (h0 : (0 : ℤ) % 2 = 0)
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    (stop : InteriorExtension G.current a0 0 → ℕ)
    (P : InteriorExactProposition41Input G.current a0 h0 stop)
    (H : DomainDataOutsideCountLeAnnulusIntersection G a0 h0 stop)
    {aInner kInner : ℕ} (hk : 200 ≤ K) (haInner : 1 ≤ aInner)
    (hkInner : 200 ≤ kInner)
    (hscale : 2 ^ (s - a) = 2 ^ aInner * kInner)
    (hlarge : max 1 (Real.log (4 * P.insideC)) ≤ P.insidec * aInner)
    (hgeom : ∀ C j, j ≤ loopCountBound G C →
      Nonempty (SurvivingExtension G.current a0 0 h0
        (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry G.current a0 ha 0 h0
        (2 * zeroHeightReturnIndex j)) :
    ∃ C : ℕ, 1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
      Coupling.probability (interiorUniformLaw G.current a0 0)
        {x | HasExactZeroFirstInsideOnInterior (testBox G) G.current a0 h0
          (returnDepth G C) x} := by
  obtain ⟨B, hB, hBC, hlog⟩ := exists_sourceOutsideCountCap _ _ P.outsidec_pos
  exact ⟨B, sourceDomain_returnDepth_exactZero_of_exactSource_at_cap
    G a0 ha h0 stop P H hk haInner hkInner hscale hlarge hB hBC hlog (hgeom B)⟩

end
end SquareIce.RaySpinka.ExactProposition41GlobalMass
