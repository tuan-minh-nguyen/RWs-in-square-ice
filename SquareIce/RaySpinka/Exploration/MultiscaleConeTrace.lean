import SquareIce.RaySpinka.Exploration.GenuineTrace
import SquareIce.RaySpinka.Estimates.RepeatedOuterLoss

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-!
# Arbitrarily long genuine cone traces and their exact scale loss

For a Manhattan cone of radius $2N$, we identify the first $N-1$
children as the diamonds of radii $2N-2, \ldots, 2$. We prove that
the sum of the successive dyadic decrements equals the enclosed dyadic
exponent of the initial diamond.
-/

namespace SquareIce.RaySpinka
open SquareIce LoopGeometry
noncomputable section

/-- If one eligible domain contains all the others, every choice
of a domain of maximal cardinality agrees with it. -/
lemma outermostEssentialGeometry?_enclosed_eq_of_maximum {h : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry 0)} {parent : EssentialLoopDatum h 0}
    {θ γ : LoopGeometry 0}
    (hθ : θ ∈ essentialChildren G parent)
    (hmax : ∀ δ ∈ essentialChildren G parent, δ.enclosed ⊆ θ.enclosed)
    (hγ : outermostEssentialGeometry? G parent = some γ) :
    γ.enclosed = θ.enclosed := by
  unfold outermostEssentialGeometry? at hγ
  split at hγ
  · rename_i hC
    have hspec := Classical.choose_spec ((essentialChildren G parent).exists_max_image
      (fun δ => δ.enclosed.card) hC)
    simp only [Option.some.injEq] at hγ
    subst γ
    exact Finset.eq_of_subset_of_card_le (hmax _ hspec.1) (hspec.2 θ hθ)
  · contradiction

lemma genuineOutermostEssentialGeometry?_enclosed_eq_of_maximum {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h 0} {θ γ : LoopGeometry 0}
    (hθ : EssentialChildGeometry θ parent)
    (hmax : ∀ δ : LoopGeometry 0, EssentialChildGeometry δ parent →
      δ.enclosed ⊆ θ.enclosed)
    (hγ : genuineOutermostEssentialGeometry? parent = some γ) :
    γ.enclosed = θ.enclosed := by
  obtain ⟨ε, hε, hdom⟩ := completeEssentialChildren_domainExhaustive parent θ hθ
  rw [hdom]
  exact outermostEssentialGeometry?_enclosed_eq_of_maximum hε (by
    intro δ hδ
    rw [← hdom]
    exact hmax δ (essentialChildGeometry_of_mem_completeEssentialChildren
      (mem_essentialChildren.mp hδ).1)) hγ

lemma enclosedDyadicExponent_diamond_two :
    enclosedDyadicExponent (diamond 2) 0 = 0 :=
  enclosedDyadicExponent_diamond_of_bounds (k := 0) (by decide) (by decide)

lemma enclosedDyadicExponent_singleton_zero :
    enclosedDyadicExponent ({0} : Finset (ℤ × ℤ)) 0 = 0 := by
  unfold enclosedDyadicExponent
  apply Nat.findGreatest_eq_zero_iff.mpr
  intro n _ _ hsub
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  have h := hsub (show ((1, 0) : ℤ × ℤ) ∈ vertexBox 0 (2 ^ n) by
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc,
      Prod.fst_zero, Prod.snd_zero]
    omega)
  norm_num at h

/-- Agreement with the radius-`R` unit-step cone on its observed diamond. -/
def MultiscaleConeAgreement (R : ℕ) (h : ℤ × ℤ → ℤ) : Prop :=
  ∀ z, z ∈ diamond R → h z = repeatedConeHeight R z

/-- General-radius form of one forced domain-complete outermost selection. -/
theorem multiscale_next_of_agrees {R n : ℕ} (hn : 0 < n) (hsub : n + 2 ≤ R)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement R h)
    {mid : EssentialLoopDatum h 0}
    (hdom : mid.certificate.enclosed = diamond (n + 2))
    (hheight : mid.height = (R : ℤ) - (n : ℤ) - 2)
    (hlevel : ((R : ℤ) - (n : ℤ) - 2) % 2 = 0) :
    ∃ γ : LoopGeometry 0, genuineOutermostEssentialGeometry? mid = some γ ∧
      γ.enclosed = diamond n ∧ circuitHeight γ h = (R : ℤ) - (n : ℤ) := by
  let standard : EssentialLoopDatum (repeatedConeHeight R) 0 := {
    certificate := (repeatedGeometry (n + 2)).recertify (repeatedConeHeight R) (by
      intro z hz
      rw [repeatedConeHeight_on_circuit hz]
      have hval : (R : ℤ) - (((n + 2 : ℕ) : ℤ)) =
          (R : ℤ) - (n : ℤ) - 2 := by
        push_cast
        ring
      rw [hval]
      exact hlevel)
    height := (R : ℤ) - (n : ℤ) - 2
    exact_level := by
      intro z hz
      rw [repeatedConeHeight_on_circuit hz]
      push_cast
      ring }
  have hstdDom : standard.certificate.enclosed = diamond (n + 2) := rfl
  have hstdHeight : standard.height = (R : ℤ) - (n : ℤ) - 2 := rfl
  have hagreeMid : ∀ z ∈ mid.certificate.enclosed, h z = repeatedConeHeight R z := by
    intro z hz
    apply hh
    apply diamond_mono hsub
    rwa [← hdom]
  have hagreeStd : ∀ z ∈ standard.certificate.enclosed,
      repeatedConeHeight R z = h z := by
    intro z hz
    symm
    apply hh
    apply diamond_mono hsub
    exact hz
  have toStandard {δ : LoopGeometry 0} (hδ : EssentialChildGeometry δ mid) :
      EssentialChildGeometry δ standard :=
    essentialChildGeometry_of_localAgreement (p := mid) (q := standard)
      hdom hheight hagreeMid hδ
  have fromStandard {δ : LoopGeometry 0} (hδ : EssentialChildGeometry δ standard) :
      EssentialChildGeometry δ mid :=
    essentialChildGeometry_of_localAgreement (p := standard) (q := mid)
      (hstdDom.trans hdom.symm) hheight.symm hagreeStd hδ
  have hconeStd : ∀ z ∈ standard.certificate.enclosed,
      repeatedConeHeight R z = repeatedConeHeight R z := fun _ _ => rfl
  have hcandidateStd : EssentialChildGeometry (repeatedGeometry n) standard :=
    repeatedGeometry_child hstdDom hstdHeight hconeStd
  have hcandidate : EssentialChildGeometry (repeatedGeometry n) mid :=
    fromStandard hcandidateStd
  cases hnext : genuineOutermostEssentialGeometry? mid with
  | none =>
      have hno := (genuineOutermostEssentialGeometry?_none_iff mid).mp hnext
      exact (hno (repeatedGeometry n) hcandidate).elim
  | some γ =>
      refine ⟨γ, rfl, ?_, ?_⟩
      · exact genuineOutermostEssentialGeometry?_enclosed_eq_of_maximum
          hcandidate (fun δ hδ => repeated_eligible_enclosed_subset hn hstdDom
            hstdHeight hconeStd (toStandard hδ)) hnext
      · have hγ := genuineOutermostEssentialGeometry?_eligible hnext
        have hγstd := toStandard hγ
        have hzhead : (γ.circuit.head γ.circuit_ne) ∈ repeatedCircuit n :=
          repeated_eligible_circuit_mem hstdDom hstdHeight hconeStd hγstd
            (List.head_mem γ.circuit_ne)
        have hzparent : (γ.circuit.head γ.circuit_ne) ∈ mid.certificate.enclosed :=
          hγ.1 (γ.circuit_subset _ (List.head_mem γ.circuit_ne))
        change h (γ.circuit.head γ.circuit_ne) = (R : ℤ) - (n : ℤ)
        rw [hagreeMid _ hzparent]
        exact repeatedConeHeight_on_circuit hzhead

/-- The radius-`R` parent of any height agreeing with the observed cone. -/
noncomputable def multiscaleConeParentOf (R : ℕ) (h : ℤ × ℤ → ℤ)
    (hh : MultiscaleConeAgreement R h) : EssentialLoopDatum h 0 where
  certificate := (repeatedGeometry R).recertify h (by
    intro z hz
    rw [hh _ (repeatedCircuit_subset_diamond hz), repeatedConeHeight_on_own_circuit hz]
    norm_num)
  height := 0
  exact_level := by
    intro z hz
    rw [hh _ (repeatedCircuit_subset_diamond hz)]
    exact repeatedConeHeight_on_own_circuit hz

@[simp] lemma multiscaleConeParentOf_enclosed (R : ℕ) (h : ℤ × ℤ → ℤ)
    (hh : MultiscaleConeAgreement R h) :
    (multiscaleConeParentOf R h hh).certificate.enclosed = diamond R := rfl

@[simp] lemma multiscaleConeParentOf_height (R : ℕ) (h : ℤ × ℤ → ℤ)
    (hh : MultiscaleConeAgreement R h) :
    (multiscaleConeParentOf R h hh).height = 0 := rfl

/-- The successive inward diamonds, decreasing the radius by two at each entry. -/
def inwardDiamonds (r : ℕ) : ℕ → List (Finset (ℤ × ℤ))
  | 0 => []
  | m + 1 => diamond (r - 2) :: inwardDiamonds (r - 2) m

@[simp] lemma inwardDiamonds_zero (r : ℕ) : inwardDiamonds r 0 = [] := rfl
@[simp] lemma inwardDiamonds_succ (r m : ℕ) :
    inwardDiamonds r (m + 1) = diamond (r - 2) :: inwardDiamonds (r - 2) m := rfl

lemma inwardDiamonds_length : ∀ (r m : ℕ), (inwardDiamonds r m).length = m := by
  intro r m
  induction m generalizing r with
  | zero => rfl
  | succ m ih => simp [ih]

/-- Exact domains of the genuine recursive trace, for every sufficiently long
inward cone chain.  The parity premise is the exact-level condition of the
current parent, not an independence or periodic-colour hypothesis. -/
theorem multiscale_genuineDomainTrace {R r m : ℕ}
    (hbound : 2 * m + 2 ≤ r) (hrR : r ≤ R)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement R h)
    {mid : EssentialLoopDatum h 0}
    (hdom : mid.certificate.enclosed = diamond r)
    (hheight : mid.height = (R : ℤ) - (r : ℤ))
    (hlevel : ((R : ℤ) - (r : ℤ)) % 2 = 0) :
    genuineDomainTrace m mid = inwardDiamonds r m := by
  induction m generalizing r mid with
  | zero => rfl
  | succ m ih =>
      have hr2 : r - 2 + 2 = r := by omega
      have hn : 0 < r - 2 := by omega
      have hnR : r - 2 + 2 ≤ R := by omega
      have hmheight : mid.height = (R : ℤ) - ((r - 2 : ℕ) : ℤ) - 2 := by
        rw [hheight]
        have hcast : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by
          rw [Int.ofNat_sub]
          · ring
          · omega
        rw [hcast]
        ring
      have hmlevel : ((R : ℤ) - ((r - 2 : ℕ) : ℤ) - 2) % 2 = 0 := by
        have hcast : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by
          rw [Int.ofNat_sub]
          · ring
          · omega
        rw [hcast]
        have heq : (R : ℤ) - ((r : ℤ) - 2) - 2 = (R : ℤ) - (r : ℤ) := by ring
        rw [heq]
        exact hlevel
      have hmDom : mid.certificate.enclosed = diamond (r - 2 + 2) := by
        rw [hr2]
        exact hdom
      obtain ⟨γ, hγ, hγdom, hγheight⟩ := multiscale_next_of_agrees
        (R := R) hn hnR hh hmDom hmheight hmlevel
      let a := EssentialLoopDatum.ofGeometry γ mid
        (genuineOutermostEssentialGeometry?_eligible hγ)
      have haDom : a.certificate.enclosed = diamond (r - 2) := hγdom
      have haHeight : a.height = (R : ℤ) - ((r - 2 : ℕ) : ℤ) := hγheight
      have haLevel : ((R : ℤ) - ((r - 2 : ℕ) : ℤ)) % 2 = 0 := by
        have hcast : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by
          rw [Int.ofNat_sub]
          · ring
          · omega
        rw [hcast]
        have hrmod : (2 : ℤ) % 2 = 0 := by norm_num
        have hsum := Int.add_emod ((R : ℤ) - (r : ℤ)) 2
        omega
      have hi := ih (r := r - 2) (mid := a) (by omega) (by omega)
        haDom haHeight haLevel
      rw [genuineDomainTrace, genuineEssentialTrace_eq_cons hγ]
      change γ.enclosed :: essentialDomains (genuineEssentialTrace m a) =
        diamond (r - 2) :: inwardDiamonds (r - 2) m
      rw [hγdom]
      congr 1

/-- Sum of the source dyadic losses along a displayed chain of domains. -/
def domainChainLoss (old : Finset (ℤ × ℤ)) : List (Finset (ℤ × ℤ)) → ℕ
  | [] => 0
  | new :: rest => dyadicRadiusDecrement old new 0 + domainChainLoss new rest

@[simp] lemma domainChainLoss_nil (old : Finset (ℤ × ℤ)) :
    domainChainLoss old [] = 0 := rfl

/-- The exact telescoping identity for every inward diamond chain. -/
lemma enclosedExponent_add_domainChainLoss_inwardDiamonds :
    ∀ {r m : ℕ}, 2 * m + 2 ≤ r →
      enclosedDyadicExponent (diamond (r - 2 * m)) 0 +
        domainChainLoss (diamond r) (inwardDiamonds r m) =
      enclosedDyadicExponent (diamond r) 0 := by
  intro r m
  induction m generalizing r with
  | zero => intro _; simp
  | succ m ih =>
      intro hbound
      have hnext : 2 * m + 2 ≤ r - 2 := by omega
      have hi := ih hnext
      have hmono : diamond (r - 2) ⊆ diamond r := diamond_mono (by omega)
      have hdec := add_dyadicRadiusDecrement hmono 0
      have hlast : r - 2 - 2 * m = r - 2 * (m + 1) := by omega
      rw [hlast] at hi
      simp only [inwardDiamonds_succ, domainChainLoss]
      omega

/-- Total source scale loss of the actual fuel-bounded genuine trace. -/
def genuineTraceLoss {h : ℤ × ℤ → ℤ} (fuel : ℕ)
    (parent : EssentialLoopDatum h 0) : ℕ :=
  domainChainLoss parent.certificate.enclosed (genuineDomainTrace fuel parent)

/-- At radius `2*N`, all `N-1` genuine children are forced, and their total
actual scale loss is the parent's full dyadic exponent. -/
theorem multiscale_genuineTrace_specs (N : ℕ) (hN : 0 < N)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h) :
    genuineDomainTrace (N - 1) (multiscaleConeParentOf (2 * N) h hh) =
        inwardDiamonds (2 * N) (N - 1) ∧
      genuineTraceLoss (N - 1) (multiscaleConeParentOf (2 * N) h hh) =
        enclosedDyadicExponent (diamond (2 * N)) 0 := by
  let mid := multiscaleConeParentOf (2 * N) h hh
  have hheight : mid.height = ((2 * N : ℕ) : ℤ) - ((2 * N : ℕ) : ℤ) := by
    simp [mid]
  have hlevel : (((2 * N : ℕ) : ℤ) - ((2 * N : ℕ) : ℤ)) % 2 = 0 := by simp
  have htrace := multiscale_genuineDomainTrace (R := 2 * N) (r := 2 * N)
    (m := N - 1) (by omega) le_rfl hh (by rfl : mid.certificate.enclosed = diamond (2 * N))
    hheight hlevel
  refine ⟨htrace, ?_⟩
  have hloss := enclosedExponent_add_domainChainLoss_inwardDiamonds
    (r := 2 * N) (m := N - 1) (by omega)
  have hlast : 2 * N - 2 * (N - 1) = 2 := by omega
  rw [hlast, enclosedDyadicExponent_diamond_two] at hloss
  change domainChainLoss (diamond (2 * N)) (genuineDomainTrace (N - 1) mid) = _
  rw [htrace]
  simpa using hloss

lemma inwardDiamonds_two_mul_length (N : ℕ) :
    (inwardDiamonds (2 * N) (N - 1)).length = N - 1 :=
  inwardDiamonds_length _ _

end
end SquareIce.RaySpinka
