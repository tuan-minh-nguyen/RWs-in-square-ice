import SquareIce.Probability.RaySpinkaMultiscaleTerminatedTraceClient
import SquareIce.Probability.RaySpinkaExactProposition41GlobalMass
import SquareIce.Probability.RaySpinkaProposition41NativeAnnulus

set_option warningAsError true

/-!
# Literal Proposition 4.1 on a complete stopped multiscale trace

The ratio-three upper-count comparison is proved for every loop of the
complete genuinely stopped trace, including its terminal zero-diamond child.
The corresponding finite-law consequences retain the native source probability
estimates as explicit hypotheses.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.StoppedProposition41

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.MultiscaleTerminatedTrace
open SquareIce.RaySpinka.MultiscaleTerminatedTrace.Client
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open SquareIce.RaySpinka.Proposition41AnnulusGeometry
open SquareIce.RaySpinka.Proposition41AnnulusGeometry.Client
open SquareIce.RaySpinka.Proposition41NativeAnnulus
open SquareIce.RaySpinka.ExactProposition41GlobalMass
open SquareIce.RaySpinka.Equation48GlobalMass
open FiniteColoringModel LoopGeometry

noncomputable section

local instance stoppedProposition41PropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Every loop in a forced positive-radius cone prefix has its exact source
coordinates: domain, integer level and complete Manhattan circuit. -/
theorem multiscale_positiveTrace_loop_certificate {R r m : ℕ}
    (hbound : 2 * m + 2 ≤ r) (hrR : r ≤ R)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement R h)
    {mid : EssentialLoopDatum h 0}
    (hdom : mid.certificate.enclosed = diamond r)
    (hheight : mid.height = (R : ℤ) - (r : ℤ))
    (hlevel : ((R : ℤ) - (r : ℤ)) % 2 = 0)
    (hcone : ∀ z ∈ mid.certificate.enclosed, h z = repeatedConeHeight R z) :
    ∀ δ ∈ genuineEssentialTrace m mid, ∃ n : ℕ,
      0 < n ∧ n + 2 ≤ r ∧
      δ.certificate.enclosed = diamond n ∧
      δ.height = (R : ℤ) - (n : ℤ) ∧
      ∀ z ∈ δ.certificate.circuit, z ∈ repeatedCircuit n := by
  induction m generalizing r mid with
  | zero => simp
  | succ m ih =>
      have hr2 : r - 2 + 2 = r := by omega
      have hn : 0 < r - 2 := by omega
      have hnR : r - 2 + 2 ≤ R := by omega
      have hmheight : mid.height = (R : ℤ) - ((r - 2 : ℕ) : ℤ) - 2 := by
        rw [hheight]
        have hcast : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by
          rw [Int.ofNat_sub (by omega)]
          norm_num
        rw [hcast]
        ring
      have hmlevel : ((R : ℤ) - ((r - 2 : ℕ) : ℤ) - 2) % 2 = 0 := by
        have hcast : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by
          rw [Int.ofNat_sub (by omega)]
          norm_num
        rw [hcast]
        have heq : (R : ℤ) - ((r : ℤ) - 2) - 2 = (R : ℤ) - (r : ℤ) := by ring
        rw [heq]
        exact hlevel
      have hmDom : mid.certificate.enclosed = diamond (r - 2 + 2) := by
        rw [hr2]
        exact hdom
      obtain ⟨γ, hnext, hγdom, hγheight⟩ := multiscale_next_of_agrees
        (R := R) hn hnR hh hmDom hmheight hmlevel
      let hγ := genuineOutermostEssentialGeometry?_eligible hnext
      let child := EssentialLoopDatum.ofGeometry γ mid hγ
      have haDom : child.certificate.enclosed = diamond (r - 2) := hγdom
      have haHeight : child.height = (R : ℤ) - ((r - 2 : ℕ) : ℤ) := hγheight
      have haLevel : ((R : ℤ) - ((r - 2 : ℕ) : ℤ)) % 2 = 0 := by
        have hcast : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by
          rw [Int.ofNat_sub (by omega)]
          norm_num
        rw [hcast]
        have hrmod : (2 : ℤ) % 2 = 0 := by norm_num
        have hsum := Int.add_emod ((R : ℤ) - (r : ℤ)) 2
        omega
      have haCone : ∀ z ∈ child.certificate.enclosed,
          h z = repeatedConeHeight R z := by
        intro z hz
        apply hh
        rw [haDom] at hz
        exact diamond_mono (by omega) hz
      have htrace : genuineEssentialTrace (m + 1) mid =
          child :: genuineEssentialTrace m child := by
        simpa [child, hγ] using genuineEssentialTrace_eq_cons (fuel := m) hnext
      intro δ hδ
      rw [htrace] at hδ
      simp only [List.mem_cons] at hδ
      rcases hδ with rfl | hδ
      · refine ⟨r - 2, by omega, by omega, ?_, ?_, ?_⟩
        · change γ.enclosed = diamond (r - 2)
          exact hγdom
        · change circuitHeight γ h = (R : ℤ) - ((r - 2 : ℕ) : ℤ)
          exact hγheight
        · intro z hz
          exact repeated_eligible_circuit_mem hmDom hmheight hcone hγ hz
      · obtain ⟨n, hn, hnr, hd, hl, hc⟩ := ih
          (r := r - 2) (mid := child) (by omega) (by omega) haDom haHeight
          haLevel haCone δ hδ
        exact ⟨n, hn, by omega, hd, hl, hc⟩

/-- The complete stopped trace is the positive prefix followed by a terminal
child whose domain, level and circuit are explicitly retained. -/
theorem multiscale_completeTrace_with_terminal_certificate (N : ℕ) (hN : 0 < N)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h) :
    ∃ a : EssentialLoopDatum h 0,
      genuineEssentialTrace (N + 1) (multiscaleConeParentOf (2 * N) h hh) =
        genuineEssentialTrace (N - 1) (multiscaleConeParentOf (2 * N) h hh) ++ [a] ∧
      a.certificate.enclosed = diamond 0 ∧
      a.height = (2 * N : ℤ) ∧
      ∀ z ∈ a.certificate.circuit, z ∈ repeatedCircuit 0 := by
  let root := multiscaleConeParentOf (2 * N) h hh
  let mid := stageParent root (N - 1)
  obtain ⟨γ, hnext, hγdom, hγheight⟩ :=
    multiscale_zero_next_after_positive_prefix N hN hh
  let hγ := genuineOutermostEssentialGeometry?_eligible hnext
  let a := EssentialLoopDatum.ofGeometry γ mid hγ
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
    rw [genuineEssentialTrace_eq_cons hnext,
      genuineEssentialTrace_eq_nil_of_none hnoneA]
  have hfuel : N - 1 + 2 = N + 1 := by omega
  have hdrop := genuineEssentialTrace_drop_eq (N - 1) 2 root
  rw [hfuel, hsuffix] at hdrop
  have htake := genuineEssentialTrace_take_add (N - 1) 2 root
  rw [hfuel] at htake
  have hspec := multiscale_stageParent_positive_prefix N hN hh (N - 1) le_rfl
  have hmidDom : mid.certificate.enclosed = diamond 2 := by
    change (stageParent root (N - 1)).certificate.enclosed = diamond 2
    rw [hspec.1]
    congr 1
    omega
  have hmidHeight : mid.height = ((2 * N : ℕ) : ℤ) - 2 := by
    change (stageParent root (N - 1)).height = _
    rw [hspec.2]
    have hcast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by
      rw [Int.ofNat_sub (by omega)]
      norm_num
    push_cast
    rw [hcast]
    ring
  have hmidCone : ∀ z ∈ mid.certificate.enclosed,
      h z = repeatedConeHeight (2 * N) z := by
    intro z hz
    apply hh
    exact stageParent_enclosed_subset root (N - 1) hz
  refine ⟨a, ?_, hγdom, hγheight, ?_⟩
  · calc
      genuineEssentialTrace (N + 1) root =
          (genuineEssentialTrace (N + 1) root).take (N - 1) ++
            (genuineEssentialTrace (N + 1) root).drop (N - 1) :=
        (List.take_append_drop (N - 1) _).symm
      _ = genuineEssentialTrace (N - 1) root ++ [a] := by rw [htake, hdrop]
  · intro z hz
    change z ∈ γ.circuit at hz
    apply repeated_eligible_circuit_mem (R := 2 * N) (n := 0) (mid := mid)
      (by simpa using hmidDom) (by simpa using hmidHeight) hmidCone hγ hz

/-- All entries of the complete stopped trace have explicit source loop
coordinates and radius at most the observed parent radius. -/
theorem multiscale_completeTrace_loop_certificate (N : ℕ) (hN : 0 < N)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h) :
    ∀ δ ∈ genuineEssentialTrace (N + 1) (multiscaleConeParentOf (2 * N) h hh),
      ∃ n : ℕ, n ≤ 2 * N ∧
        δ.certificate.enclosed = diamond n ∧
        δ.height = (2 * N : ℤ) - (n : ℤ) ∧
        ∀ z ∈ δ.certificate.circuit, z ∈ repeatedCircuit n := by
  obtain ⟨a, htrace, haDom, haHeight, haCircuit⟩ :=
    multiscale_completeTrace_with_terminal_certificate N hN hh
  intro δ hδ
  rw [htrace] at hδ
  simp only [List.mem_append, List.mem_singleton] at hδ
  rcases hδ with hδ | rfl
  · have hheight : (multiscaleConeParentOf (2 * N) h hh).height =
        ((2 * N : ℕ) : ℤ) - ((2 * N : ℕ) : ℤ) := by simp
    have hlevel : (((2 * N : ℕ) : ℤ) - ((2 * N : ℕ) : ℤ)) % 2 = 0 := by simp
    obtain ⟨n, hn, hnr, hd, hl, hc⟩ := multiscale_positiveTrace_loop_certificate
      (R := 2 * N) (r := 2 * N) (m := N - 1) (by omega) le_rfl hh
      (by rfl) hheight hlevel hh δ hδ
    exact ⟨n, by omega, hd, hl, hc⟩
  · exact ⟨0, by omega, haDom, by simpa using haHeight, haCircuit⟩

/-- Jordan separation at the actual `CertifiedLevelLoop` carrier: once its
circuit is known to lie on a complete diamond boundary and its enclosure is
that diamond, every boundary point is in fact a circuit point. -/
theorem mem_certified_circuit_of_mem_repeatedCircuit {h : ℤ × ℤ → ℤ}
    {n : ℕ} {γ : CertifiedLevelLoop h 0 2}
    (hdom : γ.enclosed = diamond n)
    (hcircuit : ∀ z ∈ γ.circuit, z ∈ repeatedCircuit n)
    {z : ℤ × ℤ} (hz : z ∈ repeatedCircuit n) : z ∈ γ.circuit := by
  by_contra hzc
  have hzD : z ∈ γ.enclosed := by
    rw [hdom]
    exact repeatedCircuit_subset_diamond hz
  obtain ⟨w, hwD, hwz⟩ := exists_adjacent_outside_diamond_of_mem_repeatedCircuit hz
  have hzw : ColoringAdjacent z w := coloringAdjacent_symm hwz
  have hwC : w ∉ γ.circuit := by
    intro hw
    exact hwD (repeatedCircuit_subset_diamond (hcircuit w hw))
  have hwE : w ∉ γ.enclosed := by
    rw [hdom]
    exact hwD
  have hwReach : Relation.ReflTransGen (AvoidingColoringStep γ.circuit) w γ.exterior := by
    by_contra hnreach
    exact hwE ((γ.separates w).mpr (Or.inr hnreach))
  have hzReach : Relation.ReflTransGen (AvoidingColoringStep γ.circuit) z γ.exterior :=
    Relation.ReflTransGen.head ⟨hzw, hzc, hwC⟩ hwReach
  exact (((γ.separates z).mp hzD).resolve_left hzc) hzReach

/-- A Manhattan diamond is contained in the square of the same integer
radius, computed in the source's `natAbs` coordinates. -/
theorem diamond_subset_vertexBox_zero_stopped (n : ℕ) :
    diamond n ⊆ vertexBox 0 n := by
  intro z hz
  rw [mem_vertexBox_zero_iff_natAbs]
  have hr := mem_diamond_iff_latticeRadius.mp hz
  simp only [latticeRadius] at hr
  omega

/-- An outside loop of the complete trace has an actual east circuit vertex
in the ratio-three annulus. -/
theorem multiscale_completeTrace_loopIntersects_ratioThree
    (N k : ℕ) (hNk : N = 2 * k + 2) (hk : 0 < k)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h)
    (δ : EssentialLoopDatum h 0)
    (hδ : δ ∈ genuineEssentialTrace (N + 1) (multiscaleConeParentOf (2 * N) h hh))
    (hout : ¬δ.certificate.enclosed ⊆ vertexBox 0 k) :
    LoopIntersectsAnnulus (vertexBox 0 k) (vertexBox 0 (2 ^ 3 * k)) δ := by
  obtain ⟨n, hn, hdom, _hlevel, hcircuit⟩ :=
    multiscale_completeTrace_loop_certificate N (by omega) hh δ hδ
  have hkn : k < n := by
    by_contra hnot
    apply hout
    rw [hdom]
    exact (diamond_subset_vertexBox_zero_stopped n).trans
      (vertexBox_subset_vertexBox 0 (by omega))
  let e : ℤ × ℤ := ((n : ℤ), 0)
  have heCircuit : e ∈ δ.certificate.circuit := by
    apply mem_certified_circuit_of_mem_repeatedCircuit hdom hcircuit
    exact east_mem_repeatedCircuit n
  refine ⟨e, heCircuit, ?_, east_not_mem_vertexBox_zero hkn⟩
  · apply east_mem_vertexBox_zero
    rw [show 2 ^ 3 * k = 8 * k by ring]
    omega

/-- The literal one-scale count comparison holds on the entire stopped trace. -/
theorem multiscale_completeTrace_outsideCount_le_ratioThree
    (N k : ℕ) (hNk : N = 2 * k + 2) (hk : 0 < k)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h) :
    outsideCount (vertexBox 0 k)
        (genuineDomainTrace (N + 1) (multiscaleConeParentOf (2 * N) h hh)) ≤
      annulusIntersectionCount (vertexBox 0 k) (vertexBox 0 (2 ^ 3 * k))
        (genuineEssentialTrace (N + 1) (multiscaleConeParentOf (2 * N) h hh)) := by
  apply outsideCount_le_annulusIntersectionCount_of_root_not_contains
    (vertexBox 0 k) (vertexBox 0 (2 ^ 3 * k)) (N + 1)
    (multiscaleConeParentOf (2 * N) h hh)
  · rw [multiscaleConeParentOf_enclosed]
    apply not_vertexBox_zero_subset_diamond
    rw [show 2 ^ 3 * k = 8 * k by ring]
    omega
  · intro δ hδ houtside _hnouter
    exact multiscale_completeTrace_loopIntersects_ratioThree N k hNk hk hh δ hδ houtside

/-- The one-scale comparison is an equality: the reverse inequality is the
unconditional annulus-to-outside count comparison. -/
theorem multiscale_completeTrace_counts_eq_ratioThree
    (N k : ℕ) (hNk : N = 2 * k + 2) (hk : 0 < k)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h) :
    outsideCount (vertexBox 0 k)
        (genuineDomainTrace (N + 1) (multiscaleConeParentOf (2 * N) h hh)) =
      annulusIntersectionCount (vertexBox 0 k) (vertexBox 0 (2 ^ 3 * k))
        (genuineEssentialTrace (N + 1) (multiscaleConeParentOf (2 * N) h hh)) := by
  apply Nat.le_antisymm
  · exact multiscale_completeTrace_outsideCount_le_ratioThree N k hNk hk hh
  · exact annulusIntersectionCount_le_outsideCount _ _ _

/-- The even-radius witness used by the concrete stopped finite laws. -/
theorem multiscaleRadius_even (N : ℕ) : Even (2 * N) := ⟨N, by omega⟩

/-- Pointwise ratio-three comparison on the actual normalized successful finite
fibre, at its genuine stopped fuel `N+1`. -/
theorem multiscaleStopUniformLaw_counts_eq_ratioThree
    (N k : ℕ) (hNk : N = 2 * k + 2) (hk : 0 < k)
    (c : {c : Coloring (multiscaleStopModel (2 * N)) //
      MultiscaleStopEvent (2 * N) c}) :
    outsideCount (vertexBox 0 k)
        (genuineDomainTrace (N + 1) (multiscaleConeParentOf (2 * N)
          (multiscaleStopHeight c) (multiscaleStopHeight_agrees c))) =
      annulusIntersectionCount (vertexBox 0 k) (vertexBox 0 (2 ^ 3 * k))
        (genuineEssentialTrace (N + 1) (multiscaleConeParentOf (2 * N)
          (multiscaleStopHeight c) (multiscaleStopHeight_agrees c))) :=
  multiscale_completeTrace_counts_eq_ratioThree N k hNk hk
    (multiscaleStopHeight_agrees c)

/-- Literal source (4.1) applied to the actual retained finite law. The
native statistical input is the only remaining hypothesis; the crossing event
inclusion is computed from the complete stopped trace. -/
theorem probability_multiscaleStopUniformLaw_outsideCount_tail_exactSource
    (N k : ℕ) (hNk : N = 2 * k + 2) (hk : 200 ≤ k)
    (P : ExactSourceProposition41OnStoppedLaw
      (multiscaleStopUniformLaw (multiscaleRadius_even N))
      (fun c => multiscaleStopHeight c)
      (fun c => multiscaleConeParentOf (2 * N)
        (multiscaleStopHeight c) (multiscaleStopHeight_agrees c))
      (fun _ => N + 1))
    {n : ℕ} (hn : P.outsideC * 3 ≤ (n : ℝ)) :
    Coupling.probability (multiscaleStopUniformLaw (multiscaleRadius_even N))
      {c | n ≤ outsideCount (vertexBox 0 k)
        (genuineDomainTrace (N + 1) (multiscaleConeParentOf (2 * N)
          (multiscaleStopHeight c) (multiscaleStopHeight_agrees c)))} ≤
      Real.exp (-P.outsidec * n *
        Real.log (min ((n : ℝ) / (3 : ℝ)) (k : ℝ))) := by
  apply (probability_outsideCount_tail_le_annulusIntersectionCount_tail
    (multiscaleStopUniformLaw (multiscaleRadius_even N))
    (fun c => multiscaleStopHeight c)
    (fun c => multiscaleConeParentOf (2 * N)
      (multiscaleStopHeight c) (multiscaleStopHeight_agrees c))
    (fun _ => N + 1) (vertexBox 0 k) (vertexBox 0 (2 ^ 3 * k)) n
    (fun c => (multiscale_completeTrace_outsideCount_le_ratioThree N k hNk
      (by omega) (multiscaleStopHeight_agrees c)))).trans
  exact P.intersecting k 3 n hk (by omega) hn

/-- The exact native Proposition-4.1 input yields the complete global count
event with mass at least one half on the actual retained finite law. At the
outer ratio-three annulus `a+1=3`, while (4.2) is applied with `aInner=1` and
`kInner=k/2`. No desired good event or mass is assumed. -/
theorem exists_multiscaleStopUniformLaw_globalCount_half_exactSource
    (N k : ℕ) (hNk : N = 2 * k + 2) (hk : 400 ≤ k) (hkEven : Even k)
    (P : ExactSourceProposition41OnStoppedLaw
      (multiscaleStopUniformLaw (multiscaleRadius_even N))
      (fun c => multiscaleStopHeight c)
      (fun c => multiscaleConeParentOf (2 * N)
        (multiscaleStopHeight c) (multiscaleStopHeight_agrees c))
      (fun _ => N + 1))
    (hlarge : max 1 (Real.log (4 * P.insideC)) ≤ P.insidec) :
    ∃ C : ℕ, 1 / 2 ≤
      Coupling.probability (multiscaleStopUniformLaw (multiscaleRadius_even N))
        {c | StoppedCountGood (vertexBox 0 k) (C * 3)
          (fun c => multiscaleConeParentOf (2 * N)
            (multiscaleStopHeight c) (multiscaleStopHeight_agrees c))
          (fun _ => N + 1) c} := by
  have hscale : k = 2 ^ (1 : ℕ) * (k / 2) := by
    rcases hkEven with ⟨r, hr⟩
    simp only [pow_one]
    omega
  have hbox : BoxDomainHypothesis 0 k
      (fun c : {c : Coloring (multiscaleStopModel (2 * N)) //
        MultiscaleStopEvent (2 * N) c} => multiscaleConeParentOf (2 * N)
          (multiscaleStopHeight c) (multiscaleStopHeight_agrees c)) := by
    intro c
    rw [multiscaleConeParentOf_enclosed]
    exact (vertexBox_subset_diamond_iff k (2 * N)).mpr (by omega)
  have hcomp : ∀ c : {c : Coloring (multiscaleStopModel (2 * N)) //
      MultiscaleStopEvent (2 * N) c},
      outsideCount (vertexBox 0 k)
          (genuineDomainTrace (N + 1) (multiscaleConeParentOf (2 * N)
            (multiscaleStopHeight c) (multiscaleStopHeight_agrees c))) ≤
        annulusIntersectionCount (vertexBox 0 k)
          (vertexBox 0 (2 ^ (2 + 1) * k))
          (genuineEssentialTrace (N + 1) (multiscaleConeParentOf (2 * N)
            (multiscaleStopHeight c) (multiscaleStopHeight_agrees c))) := by
    intro c
    simpa only [show 2 + 1 = 3 by omega] using
      multiscale_completeTrace_outsideCount_le_ratioThree N k hNk (by omega)
        (multiscaleStopHeight_agrees c)
  obtain ⟨C, hmass⟩ := exists_globalMass_half_of_exactSource
    (multiscaleStopUniformLaw (multiscaleRadius_even N))
    (fun c => multiscaleStopHeight c)
    (fun c => multiscaleConeParentOf (2 * N)
      (multiscaleStopHeight c) (multiscaleStopHeight_agrees c))
    (fun _ => N + 1) P (k := k) (a := 2) (aInner := 1) (kInner := k / 2)
    (by omega) (by omega) (by omega) hscale hbox (by simpa using hlarge) hcomp
  exact ⟨C, by simpa only [show 2 + 1 = 3 by omega] using hmass⟩

end
end SquareIce.RaySpinka.StoppedProposition41
