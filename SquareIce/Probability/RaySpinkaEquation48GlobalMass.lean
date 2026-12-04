import SquareIce.Probability.RaySpinkaUnconditionedReturnEmptyFibres
import SquareIce.Probability.RaySpinkaSecondLargeDomainResampling

set_option warningAsError true

/-!
# The global loop-count mass behind Ray--Spinka (4.8)

This file isolates the actual Proposition-4.1 input to Corollary 4.3 and the
subsequent application in equation (4.8). The external input has two different
parts, on one and the same explicitly stopped trace: (4.1), an exponential
upper tail for the outside-loop count with the literal `n ≥ C*a` threshold and
`log (min a k)` factor; and (4.2), an exponential lower tail for the
inside-loop count at a scale `k = 2^a*kInner`, with `kInner ≥ 200` and `a ≥ 1`.

Neither field is the desired `1/2` estimate. We prove that estimate by choosing
the outside-loop constant, using a sufficiently large contained-loop scale,
and taking one union bound. The stopped-fuel assignment is actual data on the
native trace; the accepted `IsStoppedTrace` predicate is retained.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Equation48GlobalMass

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.UnconditionedStoppedReturn
open SquareIce.RaySpinka.UnconditionedReturnEmptyFibres
open SquareIce.RaySpinka.Cor43SourceGeometry
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.Coupling
open LoopGeometry

noncomputable section

local instance equation48PropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- The positive outer-box inclusion used when Proposition 4.1 is applied. -/
def BoxDomainHypothesis (v : ℤ × ℤ) (k : ℕ) {α : Type*}
    {height : α → ℤ × ℤ → ℤ} (root : ∀ x, EssentialLoopDatum (height x) v) : Prop :=
  ∀ x, vertexBox v k ⊆ (root x).certificate.enclosed

/-- The good event on a prescribed stopped native trace. Counts are evaluated
at the actual stopped fuel, not at a fixed survival depth. -/
def StoppedCountGood (B : Finset (ℤ × ℤ)) (b : ℕ) {α : Type*}
    {height : α → ℤ × ℤ → ℤ} (root : ∀ x, EssentialLoopDatum (height x) v)
    (stop : α → ℕ) (x : α) : Prop :=
  2 ≤ insideCount B (genuineDomainTrace (stop x) (root x)) ∧
    outsideCount B (genuineDomainTrace (stop x) (root x)) ≤ b

/-- Exact native hypothesis form of Ray--Spinka Proposition 4.1. The two
probabilistic fields are the cited estimates, not the desired global event.
For `intersecting`, source (4.1) has hypotheses `200 ≤ k`, `1 ≤ a` and
`C*a ≤ n`, and event `N' ≥ n`. For `contained`, source (4.2) is used with
`k = 2^a*kInner`; its outer-box domain inclusion and all scales are explicit. -/
structure Proposition41OnStoppedLaw {α : Type*} [Fintype α]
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
      n ≤ outsideCount (vertexBox v k) (genuineDomainTrace (stop x) (root x))} ≤
      Real.exp (-outsidec * n * Real.log (min a k : ℕ))
  contained : ∀ (k a kInner : ℕ), 1 ≤ a → 200 ≤ kInner →
    k = 2 ^ a * kInner → BoxDomainHypothesis v k root →
    Coupling.probability μ {x |
      (insideCount (vertexBox v k) (genuineDomainTrace (stop x) (root x)) : ℝ) ≤
        insidec * a} ≤ insideC * Real.exp (-insidec * a)

/-- The (4.2) bound once `c*a ≥ 1` and `c*a ≥ log (4*C)`. -/
theorem contained_tail_le_quarter {C c a : ℝ} (hC : 0 < C)
    (hlarge : max 1 (Real.log (4 * C)) ≤ c * a) :
    C * Real.exp (-c * a) ≤ 1 / 4 := by
  have hlog : Real.log (4 * C) ≤ c * a := (le_max_right _ _).trans hlarge
  have hexp : 4 * C ≤ Real.exp (c * a) := by
    rw [← Real.exp_log (by positivity : 0 < 4 * C)]
    exact Real.exp_le_exp.mpr hlog
  rw [show -c * a = -(c * a) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos (c * a))]
  nlinarith

/-- Choose a multiple of `a+1` for which (4.1) applies and its tail is small. -/
theorem exists_outsideConstant_tail {C c : ℝ} (hc : 0 < c)
    {k a : ℕ} (hk : 200 ≤ k) (ha : 1 ≤ a) :
    ∃ b : ℕ, ∃ C' : ℕ, b = C' * (a + 1) ∧
      C * (a + 1) ≤ (b + 1 : ℝ) ∧
      Real.exp (-c * (b + 1) * Real.log (min (a + 1) k : ℕ)) ≤ 1 / 4 := by
  let L : ℕ := min (a + 1) k
  have hL : 2 ≤ L := by
    dsimp [L]
    exact le_min (by omega) (by omega)
  have hlogL : 0 < Real.log (L : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < L by omega)
  let T : ℝ := max (C * (a + 1)) (Real.log 4 / (c * Real.log (L : ℝ)))
  obtain ⟨N, hN⟩ := exists_nat_gt T
  let b : ℕ := N * (a + 1)
  have hNbNat : N ≤ b + 1 := by
    dsimp [b]
    exact Nat.le_trans (Nat.le_mul_of_pos_right N (by omega)) (Nat.le_add_right _ _)
  have hNb : (N : ℝ) ≤ b + 1 := by exact_mod_cast hNbNat
  have hCN : C * (a + 1) ≤ (b + 1 : ℝ) := by
    calc
      C * (a + 1) ≤ T := le_max_left _ _
      _ ≤ (N : ℝ) := hN.le
      _ ≤ b + 1 := hNb
  have hden : 0 < c * Real.log (L : ℝ) := mul_pos hc hlogL
  have hlog4 : Real.log 4 ≤ c * (b + 1) * Real.log (L : ℝ) := by
    have hquot : Real.log 4 / (c * Real.log (L : ℝ)) < (b + 1 : ℝ) :=
      ((le_max_right _ _).trans_lt hN).trans_le hNb
    have hm := (div_lt_iff₀ hden).mp hquot
    nlinarith
  refine ⟨b, N, rfl, hCN, ?_⟩
  have hle : -c * (b + 1) * Real.log (L : ℝ) ≤ -Real.log 4 := by
    nlinarith
  calc
    Real.exp (-c * (b + 1) * Real.log (L : ℝ)) ≤ Real.exp (-Real.log 4) :=
      Real.exp_le_exp.mpr hle
    _ = 1 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      norm_num

/-- One union bound gives the actual global stopped `{N ≥ 2, N' ≤ b}` mass. -/
theorem exists_outsideConstant_globalMass_half {α : Type*} [Fintype α]
    (μ : PMF α) (height : α → ℤ × ℤ → ℤ)
    (root : ∀ x, EssentialLoopDatum (height x) v) (stop : α → ℕ)
    (P : Proposition41OnStoppedLaw μ height root stop)
    {k a aInner kInner : ℕ} (hk : 200 ≤ k) (ha : 1 ≤ a)
    (haInner : 1 ≤ aInner) (hkInner : 200 ≤ kInner)
    (hscale : k = 2 ^ aInner * kInner)
    (hbox : BoxDomainHypothesis v k root)
    (hlarge : max 1 (Real.log (4 * P.insideC)) ≤ P.insidec * aInner) :
    ∃ C : ℕ, 1 / 2 ≤ Coupling.probability μ
      {x | StoppedCountGood (vertexBox v k) (C * (a + 1)) root stop x} := by
  obtain ⟨b, C, hbeq, hthreshold, houtTail⟩ :=
    exists_outsideConstant_tail P.outsidec_pos hk ha
  let G : Set α := {x | StoppedCountGood (vertexBox v k) b root stop x}
  let U : Set α := {x | b + 1 ≤ outsideCount (vertexBox v k)
    (genuineDomainTrace (stop x) (root x))}
  let I : Set α := {x | (insideCount (vertexBox v k)
    (genuineDomainTrace (stop x) (root x)) : ℝ) ≤ P.insidec * aInner}
  have hthreshold' : P.outsideC * ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by
    exact_mod_cast hthreshold
  have hout := P.intersecting k (a + 1) (b + 1) hk (by omega) hthreshold'
  have houtTail' : Real.exp (-P.outsidec * ((b + 1 : ℕ) : ℝ) *
      Real.log (min (a + 1) k : ℕ)) ≤ 1 / 4 := by
    simpa only [Nat.cast_add, Nat.cast_one] using houtTail
  have hout' : Coupling.probability μ U ≤ 1 / 4 := hout.trans houtTail'
  have hin : Coupling.probability μ I ≤ 1 / 4 :=
    (P.contained k aInner kInner haInner hkInner hscale hbox).trans
      (contained_tail_le_quarter P.insideC_pos hlarge)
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
        change (insideCount (vertexBox v k) (genuineDomainTrace (stop x) (root x)) : ℝ) ≤
          P.insidec * aInner
        have hlevel : 1 ≤ P.insidec * aInner := (le_max_left _ _).trans hlarge
        have hnr : (insideCount (vertexBox v k)
          (genuineDomainTrace (stop x) (root x)) : ℝ) ≤ 1 := by exact_mod_cast (by omega)
        exact hnr.trans hlevel)
  have hbad : Coupling.probability μ Gᶜ ≤ 1 / 2 := by
    calc
      Coupling.probability μ Gᶜ ≤ Coupling.probability μ (U ∪ I) :=
        Coupling.probability_mono hcsub
      _ ≤ Coupling.probability μ U + Coupling.probability μ I :=
        SecondLargeDomain.probability_union_le μ U I
      _ ≤ 1 / 2 := by linarith
  have hadd := Coupling.probability_add_compl μ G
  refine ⟨C, ?_⟩
  rw [← hbeq]
  dsimp [G] at hadd ⊢
  linarith

/-- Proposition 4.1 on the actual complete unconditioned uniform interior law. -/
abbrev InteriorProposition41Input (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (stop : InteriorExtension γ a 0 → ℕ)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)] :=
  Proposition41OnStoppedLaw (interiorUniformLaw γ a 0)
    (fun h => extendedHeight γ h)
    (fun h => interiorRoot γ a 0 h0 h) stop

/-- Transport a prescribed good stopped trace to the literal complete event. -/
theorem stoppedCountGood_mem_completeSourceLoopCountEvent
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    (stop : InteriorExtension γ a 0 → ℕ)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    (P : InteriorProposition41Input γ a h0 stop)
    {b : ℕ} {x : InteriorExtension γ a 0}
    (hx : StoppedCountGood B b
      (fun h => interiorRoot γ a 0 h0 h) stop x) :
    CompleteSourceLoopCountEvent B γ a h0 b x := by
  exact ⟨stop x, P.stop_stopped x, hx.1, hx.2⟩

/-- The outer-box inclusion required by source (4.2) is exactly the existing
`DomainData` inclusion. No separate domain hypothesis is introduced. -/
theorem sourceDomain_boxDomainHypothesis {K a s : ℕ} (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0) :
    BoxDomainHypothesis v (2 ^ (s - a))
      (fun x => interiorRoot G.current a0 0 h0 x) := by
  intro x
  change testBox G ⊆ (interiorRoot G.current a0 0 h0 x).certificate.enclosed
  rw [interiorRoot_enclosed]
  exact current_contains_testBox G

/-- Actual global mass on `DomainData`, with `b = loopCountBound G C`. -/
theorem exists_sourceDomain_completeSourceLoopCountEvent_half
    {K a s : ℕ} (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (h0 : (0 : ℤ) % 2 = 0)
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    (stop : InteriorExtension G.current a0 0 → ℕ)
    (P : InteriorProposition41Input G.current a0 h0 stop)
    {aInner kInner : ℕ} (hk : 200 ≤ K) (haInner : 1 ≤ aInner)
    (hkInner : 200 ≤ kInner)
    (hscale : 2 ^ (s - a) = 2 ^ aInner * kInner)
    (hlarge : max 1 (Real.log (4 * P.insideC)) ≤ P.insidec * aInner) :
    ∃ C : ℕ, 1 / 2 ≤ Coupling.probability (interiorUniformLaw G.current a0 0)
      {x | CompleteSourceLoopCountEvent (testBox G) G.current a0 h0
        (loopCountBound G C) x} := by
  obtain ⟨C, hmass⟩ := exists_outsideConstant_globalMass_half
    (interiorUniformLaw G.current a0 0)
    (fun x => extendedHeight G.current x)
    (fun x => interiorRoot G.current a0 0 h0 x) stop P
    (hk.trans G.largeTest) G.one_le_a haInner hkInner hscale
    (sourceDomain_boxDomainHypothesis G a0 h0) hlarge
  refine ⟨C, ?_⟩
  apply hmass.trans
  apply Coupling.probability_mono
  intro x hx
  exact stoppedCountGood_mem_completeSourceLoopCountEvent
    (testBox G) G.current a0 h0 stop P hx

/-- Literal downstream use in the accepted unconditioned-return client. The
old global-mass premise is discharged; only per-return reflection remains. -/
theorem exists_sourceDomain_returnDepth_exactZero_of_proposition41
    {K a s : ℕ} (G : DomainData v K a s)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ)))
    (ha : a0.1 ∈ G.current.circuit) (h0 : (0 : ℤ) % 2 = 0)
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    (stop : InteriorExtension G.current a0 0 → ℕ)
    (P : InteriorProposition41Input G.current a0 h0 stop)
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
  obtain ⟨C, hgood⟩ := exists_sourceDomain_completeSourceLoopCountEvent_half
    G a0 h0 stop P hk haInner hkInner hscale hlarge
  exact ⟨C,
    probability_sourceDomain_unconditioned_stopped_returnDepth_exactZeroFirstInside_uniform_lower
      G C a0 ha h0 (hgeom C) hgood⟩

end
end SquareIce.RaySpinka.Equation48GlobalMass
