import SquareIce.Probability.RaySpinkaMultiscaleStoppedLaw
import SquareIce.Probability.RaySpinkaProposition41StoppedApplicability

set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-!
# Genuine termination of the multiscale cone traces

The radius-`2*N` Manhattan cone has `N-1` positive-radius essential children,
then one child enclosed in `diamond 0`, after which there is no eligible child.
Thus its complete genuine recursion is stopped at fuel `N+1`, rather than merely
having the fuel-`N-1` positive prefix exhibited in
`RaySpinkaMultiscaleConeTrace`.

The finite-volume law is the existing stopped successful-fibre law.  No new
independence, conditional orthogonality, infinite-volume law, arm exponent, or
protected `tau < zeta` estimate is introduced here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.MultiscaleTerminatedTrace

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.UnconditionedStoppedReturn
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open FiniteColoringModel LoopGeometry

noncomputable section

local instance multiscaleTerminatedTracePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

private lemma avoidingReach_symm_terminated {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) w z := by
  induction h with
  | refl => exact .refl
  | tail hab hbc ih =>
      exact Relation.ReflTransGen.head
        ⟨coloringAdjacent_symm hbc.1, hbc.2.2, hbc.2.1⟩ ih

private lemma avoidingReach_mono_terminated {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (hc : ∀ x ∈ C, latticeRadius x = 0)
    (h : Relation.ReflTransGen (AvoidingColoringStep (repeatedCircuit 0)) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) z w := by
  induction h with
  | refl => exact .refl
  | tail hab hbc ih =>
      apply ih.tail
      refine ⟨hbc.1, ?_, ?_⟩
      · intro hz
        exact hbc.2.1 (mem_repeatedCircuit_iff.mpr (hc _ hz))
      · intro hw
        exact hbc.2.2 (mem_repeatedCircuit_iff.mpr (hc _ hw))

private lemma eq_zero_of_mem_diamond_zero {z : ℤ × ℤ} (hz : z ∈ diamond 0) : z = 0 := by
  rw [mem_diamond] at hz
  have hx : z.1 = 0 := by omega
  have hy : z.2 = 0 := by omega
  exact Prod.ext hx hy

/-- A certified circuit on the zero-radius boundary cannot enclose any nonzero
point.  The argument uses its literal Jordan separation field and the public
exterior reachability theorem; simplicity of the list is not assumed. -/
theorem enclosed_subset_diamond_zero_of_circuit_radius_zero {δ : LoopGeometry 0}
    (hc : ∀ z ∈ δ.circuit, latticeRadius z = 0) : δ.enclosed ⊆ diamond 0 := by
  have he : δ.exterior ∉ diamond 0 := by
    intro he
    have he0 : δ.exterior = 0 := eq_zero_of_mem_diamond_zero he
    apply δ.exterior_not_mem
    simpa only [he0] using δ.target_mem
  intro z hz
  by_contra hzD
  have hreachRepeated :
      Relation.ReflTransGen (AvoidingColoringStep (repeatedCircuit 0)) z δ.exterior := by
    have hzReach := reach_repeated_exterior_of_not_mem_diamond (n := 0) hzD
    have heReach := reach_repeated_exterior_of_not_mem_diamond (n := 0) he
    exact hzReach.trans (avoidingReach_symm_terminated heReach)
  have hreach : Relation.ReflTransGen (AvoidingColoringStep δ.circuit) z δ.exterior :=
    avoidingReach_mono_terminated hc hreachRepeated
  rcases (δ.separates z).mp hz with hzc | hnreach
  · exact hzD (repeatedCircuit_subset_diamond
      (mem_repeatedCircuit_iff.mpr (hc z hzc)))
  · exact hnreach hreach

/-- At the radius-two cone parent, every eligible competitor is enclosed in the
zero diamond.  This is the genuinely new terminal-domain estimate. -/
theorem eligible_enclosed_subset_diamond_zero {R : ℕ} {h : ℤ × ℤ → ℤ}
    {mid : EssentialLoopDatum h 0}
    (hdom : mid.certificate.enclosed = diamond 2)
    (hheight : mid.height = (R : ℤ) - 2)
    (hcone : ∀ z ∈ mid.certificate.enclosed, h z = repeatedConeHeight R z)
    {δ : LoopGeometry 0} (hδ : EssentialChildGeometry δ mid) :
    δ.enclosed ⊆ diamond 0 := by
  apply enclosed_subset_diamond_zero_of_circuit_radius_zero
  intro z hz
  have hz' : z ∈ repeatedCircuit 0 := by
    apply repeated_eligible_circuit_mem (R := R) (n := 0) (mid := mid) ?_ ?_ hcone hδ hz
    · simpa using hdom
    · simpa using hheight
  exact mem_repeatedCircuit_iff.mp hz'

/-- The radius-zero child really is selected after the radius-two cone parent. -/
theorem multiscale_zero_next {R : ℕ} {h : ℤ × ℤ → ℤ}
    {mid : EssentialLoopDatum h 0}
    (hdom : mid.certificate.enclosed = diamond 2)
    (hheight : mid.height = (R : ℤ) - 2)
    (hcone : ∀ z ∈ mid.certificate.enclosed, h z = repeatedConeHeight R z) :
    ∃ γ : LoopGeometry 0, genuineOutermostEssentialGeometry? mid = some γ ∧
      γ.enclosed = diamond 0 ∧ circuitHeight γ h = (R : ℤ) := by
  have hcandidate : EssentialChildGeometry (repeatedGeometry 0) mid := by
    apply repeatedGeometry_child (R := R) (n := 0) (mid := mid) ?_ ?_ hcone
    · simpa using hdom
    · simpa using hheight
  cases hnext : genuineOutermostEssentialGeometry? mid with
  | none =>
      have hno := (genuineOutermostEssentialGeometry?_none_iff mid).mp hnext
      exact (hno (repeatedGeometry 0) hcandidate).elim
  | some γ =>
      refine ⟨γ, rfl, ?_, ?_⟩
      · exact genuineOutermostEssentialGeometry?_enclosed_eq_of_maximum hcandidate
          (fun δ hδ => eligible_enclosed_subset_diamond_zero hdom hheight hcone hδ) hnext
      · have hγ := genuineOutermostEssentialGeometry?_eligible hnext
        have hzhead : (γ.circuit.head γ.circuit_ne) ∈ repeatedCircuit 0 := by
          apply repeated_eligible_circuit_mem (R := R) (n := 0) (mid := mid) ?_ ?_
            hcone hγ (List.head_mem _)
          · simpa using hdom
          · simpa using hheight
        have hzparent : (γ.circuit.head γ.circuit_ne) ∈ mid.certificate.enclosed :=
          hγ.1 (γ.circuit_subset _ (List.head_mem _))
        change h (γ.circuit.head γ.circuit_ne) = (R : ℤ)
        rw [hcone _ hzparent]
        simpa using repeatedConeHeight_on_circuit (R := R) hzhead

/-- There is no eligible continuation from a zero-diamond parent at its literal
origin height. -/
theorem no_eligible_child_of_zero_parent {h : ℤ × ℤ → ℤ}
    {mid : EssentialLoopDatum h 0}
    (hdom : mid.certificate.enclosed ⊆ diamond 0)
    (hheight : mid.height = h 0) (δ : LoopGeometry 0) :
    ¬ EssentialChildGeometry δ mid := by
  intro hδ
  have hz : (δ.circuit.head δ.circuit_ne) ∈ diamond 0 :=
    hdom (hδ.1 (δ.circuit_subset _ (List.head_mem _)))
  have hz0 : δ.circuit.head δ.circuit_ne = 0 := eq_zero_of_mem_diamond_zero hz
  have hc : circuitHeight δ h = h 0 := by
    simp only [circuitHeight, hz0]
  have htwo := hδ.2.1
  rw [hc, hheight] at htwo
  norm_num at htwo

/-- One recursive stage after a known genuine selection. -/
theorem stageParent_succ_of_next {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h 0} {fuel : ℕ} {γ : LoopGeometry 0}
    (hnext : genuineOutermostEssentialGeometry? parent = some γ) :
    stageParent parent (fuel + 1) =
      stageParent (EssentialLoopDatum.ofGeometry γ parent
        (genuineOutermostEssentialGeometry?_eligible hnext)) fuel := by
  unfold stageParent
  rw [genuineEssentialTrace_eq_cons hnext, List.getLastD_cons]

private lemma getLastD_take_drop_terminated {α : Type*} (L : List α) (a : α) :
    ∀ m : ℕ, (L.drop m).getLastD ((L.take m).getLastD a) = L.getLastD a := by
  induction L generalizing a with
  | nil => intro m; simp
  | cons x L ih =>
      intro m
      cases m with
      | zero => simp
      | succ m =>
          simp only [List.drop_succ_cons, List.take_succ_cons, List.getLastD_cons]
          exact ih x m

/-- Stage composition for the genuine trace, including already-stopped tails. -/
theorem stageParent_add {h : ℤ × ℤ → ℤ} (parent : EssentialLoopDatum h 0) (m n : ℕ) :
    stageParent parent (m + n) = stageParent (stageParent parent m) n := by
  unfold stageParent
  rw [← genuineEssentialTrace_drop_add m n parent]
  have htake := genuineEssentialTrace_take_add m n parent
  rw [← htake]
  exact (getLastD_take_drop_terminated (genuineEssentialTrace (m + n) parent) parent m).symm

/-- The actual stage parent along every positive-radius prefix, including its
level.  The successor is always obtained from the genuine fresh-catalogue
selector, not from a manually appended circuit. -/
theorem multiscale_stageParent_positive_prefix (N : ℕ) (hN : 0 < N)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h) :
    ∀ m ≤ N - 1,
      (stageParent (multiscaleConeParentOf (2 * N) h hh) m).certificate.enclosed =
        diamond (2 * N - 2 * m) ∧
      (stageParent (multiscaleConeParentOf (2 * N) h hh) m).height = (2 * m : ℤ) := by
  intro m
  induction m with
  | zero =>
      intro _hm
      simp [stageParent, multiscaleConeParentOf, repeatedGeometry]
  | succ m ih =>
      intro hm
      have hm' : m ≤ N - 1 := by omega
      have hspec := ih hm'
      let n : ℕ := 2 * N - 2 * (m + 1)
      have hnle : 2 * (m + 1) ≤ 2 * N := by omega
      have hnCast : (n : ℤ) = ((2 * N : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) := by
        dsimp [n]
        rw [Int.ofNat_sub hnle]
        push_cast
        ring
      have hn : 0 < n := by
        dsimp [n]
        omega
      have hnR : n + 2 ≤ 2 * N := by
        dsimp [n]
        omega
      have hdom : (stageParent (multiscaleConeParentOf (2 * N) h hh) m).certificate.enclosed =
          diamond (n + 2) := by
        rw [hspec.1]
        congr 1
        dsimp [n]
        omega
      have hheight : (stageParent (multiscaleConeParentOf (2 * N) h hh) m).height =
          ((2 * N : ℕ) : ℤ) - (n : ℤ) - 2 := by
        rw [hspec.2, hnCast]
        push_cast
        ring
      have hlevel : (((2 * N : ℕ) : ℤ) - (n : ℤ) - 2) % 2 = 0 := by
        rw [← hheight]
        exact (stageParent (multiscaleConeParentOf (2 * N) h hh) m).height_even
      obtain ⟨γ, hγ, hγdom, hγheight⟩ := multiscale_next_of_agrees
        (R := 2 * N) hn hnR hh hdom hheight hlevel
      have hstage : stageParent (multiscaleConeParentOf (2 * N) h hh) (m + 1) =
          stageParent (EssentialLoopDatum.ofGeometry γ
            (stageParent (multiscaleConeParentOf (2 * N) h hh) m)
            (genuineOutermostEssentialGeometry?_eligible hγ)) 0 := by
        have hcompose := stageParent_add (multiscaleConeParentOf (2 * N) h hh) m 1
        exact hcompose.trans (stageParent_succ_of_next (fuel := 0) hγ)
      rw [hstage]
      constructor
      · change γ.enclosed = diamond (2 * N - 2 * (m + 1))
        exact hγdom
      · change circuitHeight γ h = (2 * (m + 1) : ℤ)
        rw [hγheight, hnCast]
        push_cast
        ring

/-- The actual selected final child after the certified positive prefix. -/
theorem multiscale_zero_next_after_positive_prefix (N : ℕ) (hN : 0 < N)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h) :
    ∃ γ : LoopGeometry 0,
      genuineOutermostEssentialGeometry?
        (stageParent (multiscaleConeParentOf (2 * N) h hh) (N - 1)) = some γ ∧
      γ.enclosed = diamond 0 ∧ circuitHeight γ h = (2 * N : ℤ) := by
  let root := multiscaleConeParentOf (2 * N) h hh
  let mid := stageParent root (N - 1)
  have hspec := multiscale_stageParent_positive_prefix N hN hh (N - 1) le_rfl
  have hdom : mid.certificate.enclosed = diamond 2 := by
    change (stageParent root (N - 1)).certificate.enclosed = diamond 2
    rw [hspec.1]
    congr 1
    omega
  have hheight : mid.height = ((2 * N : ℕ) : ℤ) - 2 := by
    change (stageParent root (N - 1)).height = _
    rw [hspec.2]
    have hcast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by
      rw [Int.ofNat_sub (by omega)]
      norm_num
    push_cast
    rw [hcast]
    ring
  have hcone : ∀ z ∈ mid.certificate.enclosed, h z = repeatedConeHeight (2 * N) z := by
    intro z hz
    apply hh
    have hsub := stageParent_enclosed_subset root (N - 1) hz
    exact hsub
  exact multiscale_zero_next hdom hheight hcone

/-- After the positive prefix and one final genuine selection, the stage parent
is enclosed in the zero diamond at the cone's centre height. -/
theorem multiscale_stageParent_terminal (N : ℕ) (hN : 0 < N)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h) :
    (stageParent (multiscaleConeParentOf (2 * N) h hh) N).certificate.enclosed =
        diamond 0 ∧
      (stageParent (multiscaleConeParentOf (2 * N) h hh) N).height = (2 * N : ℤ) := by
  let root := multiscaleConeParentOf (2 * N) h hh
  let mid := stageParent root (N - 1)
  obtain ⟨γ, hγ, hγdom, hγheight⟩ := multiscale_zero_next_after_positive_prefix N hN hh
  have hstage : stageParent root N =
      stageParent (EssentialLoopDatum.ofGeometry γ mid
        (genuineOutermostEssentialGeometry?_eligible hγ)) 0 := by
    have hcompose := stageParent_add root (N - 1) 1
    have hfuel : N - 1 + 1 = N := by omega
    rw [hfuel] at hcompose
    exact hcompose.trans (stageParent_succ_of_next (fuel := 0) hγ)
  rw [hstage]
  exact ⟨hγdom, by simpa using hγheight⟩

/-- The terminal genuine selector fails, proving absence of every eligible
continuation rather than exhaustion of numeric fuel. -/
theorem multiscale_terminal_none (N : ℕ) (hN : 0 < N)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h) :
    genuineOutermostEssentialGeometry?
      (stageParent (multiscaleConeParentOf (2 * N) h hh) N) = none := by
  apply (genuineOutermostEssentialGeometry?_none_iff _).mpr
  intro δ
  apply no_eligible_child_of_zero_parent (h := h) ?_ ?_ δ
  · rw [multiscale_stageParent_terminal N hN hh |>.1]
  · rw [multiscale_stageParent_terminal N hN hh |>.2]
    have hz : (0 : ℤ × ℤ) ∈ diamond (2 * N) := by
      simp [mem_diamond_iff_latticeRadius, latticeRadius]
    simp [hh 0 hz, repeatedConeHeight]

/-- The complete genuine recursion has stopped by fuel `N+1`: increasing fuel
thereafter cannot discover another essential child. -/
theorem multiscale_isStoppedTrace (N : ℕ) (hN : 0 < N)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h) :
    IsStoppedTrace (N + 1) (multiscaleConeParentOf (2 * N) h hh) := by
  let root := multiscaleConeParentOf (2 * N) h hh
  have hnone := multiscale_terminal_none N hN hh
  have hdrop := genuineEssentialTrace_drop_eq N 1 root
  rw [genuineEssentialTrace_eq_nil_of_none hnone] at hdrop
  have htake := genuineEssentialTrace_take_add N 1 root
  have heq : genuineEssentialTrace (N + 1) root = genuineEssentialTrace N root := by
    calc
      genuineEssentialTrace (N + 1) root =
          (genuineEssentialTrace (N + 1) root).take N ++
            (genuineEssentialTrace (N + 1) root).drop N :=
        (List.take_append_drop N _).symm
      _ = genuineEssentialTrace N root ++ [] := by rw [htake, hdrop]
      _ = genuineEssentialTrace N root := List.append_nil _
  rw [IsStoppedTrace, heq]
  exact (genuineEssentialTrace_length_le N root).trans_lt (Nat.lt_succ_self N)

/-- Every cone root genuinely terminates, so the existing canonical least
stopped-fuel interface is applicable without an added termination premise. -/
theorem multiscale_terminates (N : ℕ) (hN : 0 < N)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h) :
    Terminates (multiscaleConeParentOf (2 * N) h hh) :=
  ⟨N + 1, multiscale_isStoppedTrace N hN hh⟩

/-- Once stopped, the entire genuine trace is stable under every larger fuel. -/
theorem multiscale_trace_eq_of_ge (N : ℕ) (hN : 0 < N)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h)
    {n : ℕ} (hn : N + 1 ≤ n) :
    genuineEssentialTrace n (multiscaleConeParentOf (2 * N) h hh) =
      genuineEssentialTrace (N + 1) (multiscaleConeParentOf (2 * N) h hh) :=
  genuineEssentialTrace_eq_of_isStoppedTrace_of_le hn (multiscale_isStoppedTrace N hN hh)

/-- The entire stopped trace is exactly the positive prefix followed by the
selected zero-diamond child. -/
theorem multiscale_complete_essentialTrace (N : ℕ) (hN : 0 < N)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h) :
    ∃ a : EssentialLoopDatum h 0,
      genuineEssentialTrace (N + 1) (multiscaleConeParentOf (2 * N) h hh) =
        genuineEssentialTrace (N - 1) (multiscaleConeParentOf (2 * N) h hh) ++ [a] ∧
      a.certificate.enclosed = diamond 0 ∧ a.height = (2 * N : ℤ) := by
  let root := multiscaleConeParentOf (2 * N) h hh
  let mid := stageParent root (N - 1)
  obtain ⟨γ, hγ, hγdom, hγheight⟩ := multiscale_zero_next_after_positive_prefix N hN hh
  let a := EssentialLoopDatum.ofGeometry γ mid (genuineOutermostEssentialGeometry?_eligible hγ)
  have haSub : a.certificate.enclosed ⊆ diamond 0 := by
    change γ.enclosed ⊆ diamond 0
    rw [hγdom]
  have ha0 : a.height = h 0 := by
    change circuitHeight γ h = h 0
    rw [hγheight]
    have hz : (0 : ℤ × ℤ) ∈ diamond (2 * N) := by
      simp [mem_diamond_iff_latticeRadius, latticeRadius]
    simp [hh 0 hz, repeatedConeHeight]
  have hnoneA : genuineOutermostEssentialGeometry? a = none := by
    apply (genuineOutermostEssentialGeometry?_none_iff a).mpr
    intro δ
    exact no_eligible_child_of_zero_parent haSub ha0 δ
  have hsuffix : genuineEssentialTrace 2 mid = [a] := by
    rw [genuineEssentialTrace_eq_cons hγ, genuineEssentialTrace_eq_nil_of_none hnoneA]
  have hfuel : N - 1 + 2 = N + 1 := by omega
  have hdrop := genuineEssentialTrace_drop_eq (N - 1) 2 root
  rw [hfuel, hsuffix] at hdrop
  have htake := genuineEssentialTrace_take_add (N - 1) 2 root
  rw [hfuel] at htake
  refine ⟨a, ?_, hγdom, hγheight⟩
  calc
    genuineEssentialTrace (N + 1) root =
        (genuineEssentialTrace (N + 1) root).take (N - 1) ++
          (genuineEssentialTrace (N + 1) root).drop (N - 1) :=
      (List.take_append_drop (N - 1) _).symm
    _ = genuineEssentialTrace (N - 1) root ++ [a] := by rw [htake, hdrop]

/-- All `N` domains of the complete stopped history. -/
theorem multiscale_complete_domainTrace (N : ℕ) (hN : 0 < N)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h) :
    genuineDomainTrace (N + 1) (multiscaleConeParentOf (2 * N) h hh) =
      inwardDiamonds (2 * N) (N - 1) ++ [diamond 0] := by
  obtain ⟨a, htrace, haDom, _haHeight⟩ := multiscale_complete_essentialTrace N hN hh
  have hprefix := (multiscale_genuineTrace_specs N hN hh).1
  simp only [genuineDomainTrace, essentialDomains] at hprefix ⊢
  rw [htrace, List.map_append, hprefix]
  simp [haDom]

/-- The complete stopped trace has exactly `N` essential children. -/
theorem multiscale_complete_length (N : ℕ) (hN : 0 < N)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h) :
    (genuineEssentialTrace (N + 1) (multiscaleConeParentOf (2 * N) h hh)).length = N := by
  have hlen := congrArg List.length (multiscale_complete_domainTrace N hN hh)
  simp only [genuineDomainTrace, essentialDomains, List.length_map, List.length_append,
    List.length_singleton, inwardDiamonds_length] at hlen
  omega

private lemma domainChainLoss_append_singleton_terminated (old : Finset (ℤ × ℤ)) :
    ∀ (L : List (Finset (ℤ × ℤ))) (D : Finset (ℤ × ℤ)),
      domainChainLoss old (L ++ [D]) = domainChainLoss old L +
        dyadicRadiusDecrement (L.getLastD old) D 0 := by
  intro L
  induction L generalizing old with
  | nil => intro D; simp [domainChainLoss]
  | cons E L ih =>
      intro D
      simp only [List.cons_append, domainChainLoss, List.getLastD_cons]
      rw [ih]
      omega

private lemma inwardDiamonds_getLastD_terminated :
    ∀ {r m : ℕ}, 2 * m + 2 ≤ r →
      (inwardDiamonds r m).getLastD (diamond r) = diamond (r - 2 * m) := by
  intro r m
  induction m generalizing r with
  | zero => intro _; rfl
  | succ m ih =>
      intro hbound
      have hnext : 2 * m + 2 ≤ r - 2 := by omega
      simp only [inwardDiamonds_succ, List.getLastD_cons]
      rw [ih hnext]
      congr 1
      omega

/-- The final zero-diamond transition adds no further dyadic loss, so the
complete stopped trace retains exactly the parent's full scale loss. -/
theorem multiscale_complete_loss (N : ℕ) (hN : 0 < N)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h) :
    genuineTraceLoss (N + 1) (multiscaleConeParentOf (2 * N) h hh) =
      enclosedDyadicExponent (diamond (2 * N)) 0 := by
  have hdomains := multiscale_complete_domainTrace N hN hh
  have hprefixLoss := (multiscale_genuineTrace_specs N hN hh).2
  have hprefixDomains := (multiscale_genuineTrace_specs N hN hh).1
  unfold genuineTraceLoss at hprefixLoss ⊢
  rw [hdomains, domainChainLoss_append_singleton_terminated]
  rw [hprefixDomains] at hprefixLoss
  simp only [multiscaleConeParentOf_enclosed] at hprefixLoss ⊢
  have hlast := inwardDiamonds_getLastD_terminated (r := 2 * N) (m := N - 1) (by omega)
  have hlastTwo : (inwardDiamonds (2 * N) (N - 1)).getLastD (diamond (2 * N)) =
      diamond 2 := by
    rw [hlast]
    congr 1
    omega
  rw [hlastTwo, hprefixLoss]
  have hdiamondZero : diamond 0 = ({0} : Finset (ℤ × ℤ)) := by
    ext z
    simp only [Finset.mem_singleton]
    exact ⟨eq_zero_of_mem_diamond_zero, fun hz => by
      subst z
      simp [mem_diamond_iff_latticeRadius, latticeRadius]⟩
  rw [hdiamondZero, dyadicRadiusDecrement, enclosedDyadicExponent_diamond_two,
    enclosedDyadicExponent_singleton_zero]
  simp

end
end SquareIce.RaySpinka.MultiscaleTerminatedTrace
