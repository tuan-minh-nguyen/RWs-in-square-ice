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

/-- Select an outside-count cap from the *exact* source upper tail. The
comparison is required only at this one annulus, not at every scale. -/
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
  have hk2 : 2 ≤ k := by omega
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let T : ℝ := max 2 (max (P.outsideC * a)
    (Real.log 4 / (P.outsidec * Real.log 2)))
  obtain ⟨N, hN⟩ := exists_nat_gt T
  have hN2real : (2 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hN2lt : 2 < N := by exact_mod_cast hN2real
  have hN2 : 2 ≤ N := by omega
  let b : ℕ := N * a
  let n : ℕ := b + 1
  have hthresholdNat : P.outsideC * a ≤ (N : ℝ) := by
    calc
      P.outsideC * a ≤ max (P.outsideC * a) (Real.log 4 / (P.outsidec * Real.log 2)) :=
        le_max_left _ _
      _ ≤ max 2 (max (P.outsideC * a)
          (Real.log 4 / (P.outsidec * Real.log 2))) := le_max_right _ _
      _ = T := rfl
      _ ≤ (N : ℝ) := hN.le
  have hNb : (N : ℝ) ≤ n := by
    dsimp [n, b]
    exact_mod_cast (show N ≤ N * a + 1 by
      calc N = N * 1 := by ring
        _ ≤ N * a := Nat.mul_le_mul_left N (by omega)
        _ ≤ N * a + 1 := by omega)
  have hNq : (N : ℝ) ≤ (n : ℝ) / (a : ℝ) := by
    apply (le_div_iff₀ ha0).2
    have hb : (N : ℝ) * a ≤ (n : ℝ) := by
      have hnat : N * a ≤ n := by dsimp [n, b]; omega
      exact_mod_cast hnat
    exact hb
  have hmin : min (N : ℝ) (k : ℝ) ≤ min ((n : ℝ) / (a : ℝ)) (k : ℝ) :=
    min_le_min hNq (le_refl _)
  have htwoMin : (2 : ℝ) ≤ min (N : ℝ) (k : ℝ) := by
    apply le_min
    · exact_mod_cast hN2
    · exact_mod_cast hk2
  have hlogMin : Real.log 2 ≤ Real.log (min ((n : ℝ) / (a : ℝ)) (k : ℝ)) := by
    apply Real.log_le_log (by linarith [htwoMin])
    exact htwoMin.trans hmin
  have hlog4N : Real.log 4 < P.outsidec * N * Real.log 2 := by
    have hle : Real.log 4 / (P.outsidec * Real.log 2) ≤ T := by
      dsimp [T]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hquot : Real.log 4 / (P.outsidec * Real.log 2) < (N : ℝ) :=
      hle.trans_lt hN
    have hm := (div_lt_iff₀ (mul_pos P.outsidec_pos hlog2)).mp hquot
    nlinarith
  have hexp : Real.exp (-P.outsidec * n * Real.log (min ((n : ℝ) / (a : ℝ))
      (k : ℝ))) ≤ 1 / 4 := by
    have hNreal : (N : ℝ) ≤ (n : ℝ) := hNb
    have hprod : P.outsidec * N * Real.log 2 ≤
        P.outsidec * n * Real.log (min ((n : ℝ) / (a : ℝ)) (k : ℝ)) := by
      have hcalt : P.outsidec * N ≤ P.outsidec * n :=
        mul_le_mul_of_nonneg_left hNreal P.outsidec_pos.le
      have hmul1 : P.outsidec * N * Real.log 2 ≤
          P.outsidec * n * Real.log 2 :=
        mul_le_mul_of_nonneg_right hcalt hlog2.le
      have hmul2 : P.outsidec * n * Real.log 2 ≤
          P.outsidec * n * Real.log (min ((n : ℝ) / (a : ℝ)) (k : ℝ)) := by
        have hcn : 0 ≤ P.outsidec * (n : ℝ) :=
          mul_nonneg P.outsidec_pos.le (Nat.cast_nonneg n)
        exact mul_le_mul_of_nonneg_left hlogMin hcn
      exact hmul1.trans hmul2
    have hexponent : -P.outsidec * n *
        Real.log (min ((n : ℝ) / (a : ℝ)) (k : ℝ)) ≤ -Real.log 4 := by
      have hlog4 : Real.log 4 ≤ P.outsidec * n *
          Real.log (min ((n : ℝ) / (a : ℝ)) (k : ℝ)) := hlog4N.le.trans hprod
      nlinarith
    calc
      Real.exp (-P.outsidec * n * Real.log (min ((n : ℝ) / (a : ℝ))
          (k : ℝ))) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr hexponent
      _ = 1 / 4 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
        norm_num
  have hsrc := P.intersecting k a n hk ha (hthresholdNat.trans hNb)
  have hout : Coupling.probability μ {x | n ≤ outsideCount (vertexBox v k)
      (genuineDomainTrace (stop x) (root x))} ≤ 1 / 4 := by
    apply (Coupling.probability_mono ?_).trans (hsrc.trans hexp)
    intro x hx
    exact hx.trans (hcomp x)
  have hthresholdFinal : P.outsideC * a ≤ (b + 1 : ℝ) := by
    apply hthresholdNat.trans
    simpa only [n, Nat.cast_add, Nat.cast_one] using hNb
  exact ⟨b, N, rfl, hthresholdFinal, by simpa only [n] using hout⟩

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
  obtain ⟨b, C, hbeq, hthreshold, hout⟩ :=
    exists_nativeOutsideConstant_tail_of_exactSource μ height root stop P hk (by omega) hcomp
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
  refine ⟨C, ?_⟩
  rw [← hbeq]
  dsimp [G] at hadd ⊢
  linarith

/-- Exact Proposition 4.1 on an unconditioned uniform interior law. -/
abbrev InteriorExactProposition41Input (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (stop : InteriorExtension γ a 0 → ℕ)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)] :=
  ExactSourceProposition41OnStoppedLaw (interiorUniformLaw γ a 0)
    (fun h => extendedHeight γ h)
    (fun h => interiorRoot γ a 0 h0 h) stop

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
  have hk' : 200 ≤ 2 ^ (s - a) := hk.trans G.largeTest
  have hcomp : ∀ x, outsideCount (vertexBox v (2 ^ (s - a)))
      (genuineDomainTrace (stop x) (interiorRoot G.current a0 0 h0 x)) ≤
    annulusIntersectionCount (vertexBox v (2 ^ (s - a)))
      (vertexBox v (2 ^ (a + 1) * 2 ^ (s - a)))
      (genuineEssentialTrace (stop x) (interiorRoot G.current a0 0 h0 x)) := by
    intro x
    rw [(domainData_annulus_scales G).1]
    exact H x
  obtain ⟨C, hmass⟩ := exists_globalMass_half_of_exactSource
    (interiorUniformLaw G.current a0 0) (fun x => extendedHeight G.current x)
    (fun x => interiorRoot G.current a0 0 h0 x) stop P hk' haInner hkInner
    hscale (sourceDomain_boxDomainHypothesis G a0 h0) hlarge hcomp
  refine ⟨C, ?_⟩
  apply hmass.trans
  apply Coupling.probability_mono
  intro x hx
  exact ⟨stop x, P.stop_stopped x, hx.1, hx.2⟩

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
  obtain ⟨C, hgood⟩ :=
    exists_sourceDomain_completeSourceLoopCountEvent_half_of_exactSource
      G a0 h0 stop P H hk haInner hkInner hscale hlarge
  exact ⟨C,
    probability_sourceDomain_unconditioned_stopped_returnDepth_exactZeroFirstInside_uniform_lower
      G C a0 ha h0 (hgeom C) hgood⟩

end
end SquareIce.RaySpinka.ExactProposition41GlobalMass
