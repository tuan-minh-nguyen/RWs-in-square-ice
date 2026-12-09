import SquareIce.Probability.RaySpinkaCor42Unconditioned

set_option warningAsError true
set_option autoImplicit false

/-!
# Exact-zero whole-box protection from the source loop counts

The two estimates of Ray--Spinka, Proposition 4.1 (arXiv:2004.00028),
control the number of loops in the protecting annulus and the number
preceding it. The return on the first protected window then gives a
literal zero circuit with the entire inner box in its strict interior.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.ProtectedExactZeroSource

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open SquareIce.RaySpinka.UnconditionedStoppedReturn
open SquareIce.RaySpinka.Cor43GenuineProbability
open SquareIce.RaySpinka.Equation48GlobalMass
open SquareIce.RaySpinka.ExactProposition41GlobalMass
open SquareIce.RaySpinka.Cor42Unconditioned
open LoopGeometry

noncomputable section

/-- The exact-zero return bound for the complete finite law. The shorter-scale
count is in the annulus around the protected box, and the larger-scale
count controls the number of initial loops outside its cap. -/
theorem probability_protectedExactZero_of_exactProposition41
    {v : ℤ × ℤ} (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (h0 : (0 : ℤ) % 2 = 0)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)]
    (stop : InteriorExtension γ a 0 → ℕ)
    (P : InteriorExactProposition41Input γ a h0 stop)
    {k kInner aInner aOuter B : ℕ} (hk : 200 ≤ k) (hkInner : 200 ≤ kInner)
    (haInner : 1 ≤ aInner) (haOuter : 1 ≤ aOuter)
    (hscale : k = 2 ^ aInner * kInner) (hbox : vertexBox v k ⊆ γ.enclosed)
    (hlarge : max 1 (Real.log (4 * P.insideC)) ≤ P.insidec * aInner)
    (hB : 2 ≤ B) (hBC : P.outsideC ≤ B)
    (hlog : Real.log 4 ≤ P.outsidec * B * Real.log 2)
    (hcomp : ∀ h,
      outsideCount (vertexBox v k) (genuineDomainTrace (stop h) (interiorRoot γ a 0 h0 h)) ≤
        annulusIntersectionCount (vertexBox v k) (vertexBox v (2 ^ aOuter * k))
          (genuineEssentialTrace (stop h) (interiorRoot γ a 0 h0 h)))
    (hgeom : ∀ l ≤ B * aOuter,
      Nonempty (SurvivingExtension γ a 0 h0 (l + 2)) →
      StoppedHistoryGeometry γ a ha 0 h0 (l + 2)) :
    1 / (4 * Real.sqrt ((B * aOuter : ℕ) + 2 : ℝ)) ≤
      Coupling.probability (interiorUniformLaw γ a 0) {h |
        ∃ δ : CertifiedLevelLoop (extendedHeight γ h) v 6,
          DomainProtects (vertexBox v kInner) (vertexBox v k) δ.enclosed ∧
            ∀ z ∈ δ.circuit, extendedHeight γ h z = 0} := by
  classical
  let α := InteriorExtension γ a 0
  let μ := interiorUniformLaw γ a 0
  let b := B * aOuter
  let I := vertexBox v kInner
  let F := vertexBox v k
  let root := interiorRoot γ a 0 h0
  let L (h : α) := genuineEssentialTrace (stop h) (root h)
  let Short : Set α := {h | annulusContainedCount I F (L h) < 2}
  let Long : Set α := {h | b < outsideCount F (essentialDomains (L h))}
  let Good : Set α := {h |
    2 ≤ annulusContainedCount I F (L h) ∧ outsideCount F (essentialDomains (L h)) ≤ b}
  have hShort : Coupling.probability μ Short ≤ 1 / 4 := by
    refine (Coupling.probability_mono ?_).trans
      ((P.contained k aInner kInner haInner hkInner hscale (fun _ => hbox)).trans
        (contained_tail_le_quarter P.insideC_pos hlarge))
    intro h hh
    have hcount : annulusContainedCount I F (L h) ≤ 1 := by
      change annulusContainedCount I F (L h) < 2 at hh
      omega
    exact (by exact_mod_cast hcount : (annulusContainedCount I F (L h) : ℝ) ≤ 1).trans
      ((le_max_left _ _).trans hlarge)
  have hLong : Coupling.probability μ Long ≤ 1 / 4 :=
    outsideCount_tail_le_quarter_of_exactSource μ (extendedHeight γ) root stop
      P hk haOuter hB hBC hlog hcomp
  have hbad : Goodᶜ ⊆ Short ∪ Long := by
    intro h hh
    change ¬ (2 ≤ annulusContainedCount I F (L h) ∧ outsideCount F (essentialDomains (L h)) ≤ b) at hh
    by_cases hc : annulusContainedCount I F (L h) < 2
    · exact Or.inl hc
    · exact Or.inr (lt_of_not_ge fun hle => hh ⟨Nat.le_of_not_gt hc, hle⟩)
  have hbadProb := (Coupling.probability_mono hbad).trans
    (SecondLargeDomain.probability_union_le μ Short Long)
  have hGood : 1 / 2 ≤ Coupling.probability μ Good := by
    have hsum := Coupling.probability_add_compl μ Good
    linarith
  let n := Finset.univ.sup stop
  have htrace (h : α) : genuineEssentialTrace n (root h) = L h :=
    genuineEssentialTrace_eq_of_isStoppedTrace_of_le
      (Finset.le_sup (Finset.mem_univ h)) (P.stop_stopped h)
  have hhit := probability_protectedExactZero_of_boundedCount I F γ a ha h0 n b
    (fun l hl _ => hgeom l hl)
  change (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ {h |
      2 ≤ annulusContainedCount I F (genuineEssentialTrace n (root h)) ∧
      outsideCount F (essentialDomains (genuineEssentialTrace n (root h))) ≤ b} ≤
    Coupling.probability μ {h | ∃ δ ∈ genuineEssentialTrace n (root h),
      DomainProtects I F δ.certificate.enclosed ∧ δ.height = 0} at hhit
  simp_rw [htrace] at hhit
  calc
    _ = (1 / (2 * Real.sqrt (b + 2))) * (1 / 2 : ℝ) := by
      dsimp [b]
      ring
    _ ≤ (1 / (2 * Real.sqrt (b + 2))) * Coupling.probability μ Good :=
      mul_le_mul_of_nonneg_left hGood (by positivity)
    _ ≤ _ := hhit.trans (Coupling.probability_mono fun h hh => by
      obtain ⟨δ, _, hδ, hz⟩ := hh
      refine ⟨essentialZeroModSixCertificate δ hz, hδ, fun z hz' => ?_⟩
      rw [δ.exact_level z hz', hz])

end
end SquareIce.RaySpinka.ProtectedExactZeroSource
