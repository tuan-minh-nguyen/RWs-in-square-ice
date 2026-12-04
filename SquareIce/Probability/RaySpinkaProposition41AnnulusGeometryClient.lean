import SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry

set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

/-!
Native clients for the bounded Ray--Spinka annulus geometry package. The
counterexample is on a genuinely selected first child of the radius-six
multiscale cone, not on an arbitrary list constructor.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Proposition41AnnulusGeometry.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open SquareIce.RaySpinka.Proposition41AnnulusGeometry
open LoopGeometry
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.InitialLoopPosterior.Client

noncomputable section

local instance annulusClientPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- A source-aspect-ratio obstruction: the parent radius is `4*k+4` and
its first selected Manhattan circuit has radius `4*k+2`. -/
def sourceScaleObstructionHeight (k : ℕ) : ℤ × ℤ → ℤ :=
  repeatedConeHeight (4 * k + 4)

/-- Self-agreement of the literal cone used in the obstruction. -/
theorem sourceScaleObstructionAgreement (k : ℕ) :
    MultiscaleConeAgreement (4 * k + 4) (sourceScaleObstructionHeight k) :=
  fun _ _ => rfl

/-- The actual parent whose first selected child gives the source-scale
obstruction. -/
noncomputable def sourceScaleObstructionRoot (k : ℕ) :
    EssentialLoopDatum (sourceScaleObstructionHeight k) 0 :=
  multiscaleConeParentOf (4 * k + 4) (sourceScaleObstructionHeight k)
    (sourceScaleObstructionAgreement k)

/-- The genuine first selected loop, its domain, and every point of its
circuit, not merely a domain list or an arbitrarily supplied representative. -/
theorem exists_sourceScaleObstruction_first_loop (k : ℕ) (hk : 0 < k) :
    ∃ (γ : LoopGeometry 0)
      (hElig : EssentialChildGeometry γ (sourceScaleObstructionRoot k)),
      genuineEssentialTrace 1 (sourceScaleObstructionRoot k) =
        [EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k) hElig] ∧
      γ.enclosed = diamond (4 * k + 2) ∧
      ∀ z ∈ γ.circuit, z ∈ repeatedCircuit (4 * k + 2) := by
  have hzero : ((4 * k + 4 : ℕ) : ℤ) - ((4 * k + 2 : ℕ) : ℤ) - 2 = 0 := by
    push_cast
    ring
  obtain ⟨γ, hselect, hdom, _hcircuitHeight⟩ := multiscale_next_of_agrees
    (R := 4 * k + 4) (n := 4 * k + 2) (h := sourceScaleObstructionHeight k)
    (mid := sourceScaleObstructionRoot k) (by omega) (by omega)
    (sourceScaleObstructionAgreement k) (by rfl)
    (by
      change (0 : ℤ) = ((4 * k + 4 : ℕ) : ℤ) - ((4 * k + 2 : ℕ) : ℤ) - 2
      exact hzero.symm)
    (by rw [hzero]; norm_num)
  let hElig := genuineOutermostEssentialGeometry?_eligible hselect
  refine ⟨γ, hElig, ?_, hdom, ?_⟩
  · simpa using genuineEssentialTrace_eq_cons (fuel := 0) hselect
  · intro z hz
    apply repeated_eligible_circuit_mem (R := 4 * k + 4) (n := 4 * k + 2)
      (mid := sourceScaleObstructionRoot k) (by rfl) _ _ hElig hz
    · change (0 : ℤ) = ((4 * k + 4 : ℕ) : ℤ) - ((4 * k + 2 : ℕ) : ℤ) - 2
      exact hzero.symm
    · intro w hw
      exact sourceScaleObstructionAgreement k w hw

/-- Nondegenerate positive obstruction at the exact source outer radius
`2^1*k`. The outer box is contained in the actual selected domain, but every
selected circuit point has Manhattan radius `4*k+2`, too large to meet it. -/
theorem sourceScaleObstruction_positive_outer_containment (k : ℕ) (hk : 0 < k) :
    ∃ (γ : LoopGeometry 0)
      (hElig : EssentialChildGeometry γ (sourceScaleObstructionRoot k)),
      genuineEssentialTrace 1 (sourceScaleObstructionRoot k) =
        [EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k) hElig] ∧
      vertexBox 0 (2 ^ 1 * k) ⊆
        (EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k)
          hElig).certificate.enclosed ∧
      ¬(EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k)
          hElig).certificate.enclosed ⊆ vertexBox 0 k ∧
      outsideCount (vertexBox 0 k)
        (essentialDomains [EssentialLoopDatum.ofGeometry γ
          (sourceScaleObstructionRoot k) hElig]) = 1 ∧
      annulusIntersectionCount (vertexBox 0 k) (vertexBox 0 (2 ^ 1 * k))
        [EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k) hElig] = 0 := by
  obtain ⟨γ, hElig, htrace, hdom, hcircuit⟩ :=
    exists_sourceScaleObstruction_first_loop k hk
  have hcontain : vertexBox 0 (2 ^ 1 * k) ⊆
      (EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k)
        hElig).certificate.enclosed := by
    change vertexBox 0 (2 ^ 1 * k) ⊆ γ.enclosed
    rw [hdom]
    simp only [pow_one]
    exact (vertexBox_subset_diamond_iff (2 * k) (4 * k + 2)).mpr (by omega)
  have hout : ¬(EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k)
      hElig).certificate.enclosed ⊆ vertexBox 0 k := by
    change ¬γ.enclosed ⊆ vertexBox 0 k
    rw [hdom]
    intro hsub
    let z : ℤ × ℤ := (((4 * k + 2 : ℕ) : ℤ), 0)
    have hz : z ∈ diamond (4 * k + 2) := by
      rw [mem_diamond_iff_latticeRadius]
      change (((4 * k + 2 : ℕ) : ℤ).natAbs + (0 : ℤ).natAbs) ≤ 4 * k + 2
      simp only [Int.natAbs_natCast, Int.natAbs_zero, add_zero]
      exact le_rfl
    have hzbox := hsub hz
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc] at hzbox
    norm_num only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hzbox
    have hfst := hzbox.1
    dsimp [z] at hfst
    omega
  have hnointer : ¬LoopIntersectsAnnulus (vertexBox 0 k) (vertexBox 0 (2 ^ 1 * k))
      (EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k) hElig) := by
    rintro ⟨z, hz, hzouter, _hzinner⟩
    have hzrepeated : z ∈ repeatedCircuit (4 * k + 2) := hcircuit z hz
    have hzradius := mem_repeatedCircuit_iff.mp hzrepeated
    simp only [pow_one, vertexBox, Finset.mem_product, Finset.mem_Icc] at hzouter
    norm_num only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hzouter
    push_cast at hzouter
    have hx : z.1.natAbs ≤ 2 * k := by omega
    have hy : z.2.natAbs ≤ 2 * k := by omega
    simp only [latticeRadius] at hzradius
    omega
  refine ⟨γ, hElig, htrace, hcontain, hout, ?_, ?_⟩
  · rw [outsideCount_essentialDomains]
    simp only [List.countP_cons, List.countP_nil, hout]
    norm_num
  · simp only [annulusIntersectionCount, List.countP_cons, List.countP_nil,
      hnointer]
    norm_num

/-- Consequently the exact native source-scale comparison is false on this
actual singleton stopped trace. This is a pointwise obstruction, not a claim
about any statistical source proposition or surviving-fibre law. -/
theorem not_sourceScaleObstruction_outsideCount_le_annulusIntersectionCount
    (k : ℕ) (hk : 0 < k) :
    ¬outsideCount (vertexBox 0 k)
        (genuineDomainTrace 1 (sourceScaleObstructionRoot k)) ≤
      annulusIntersectionCount (vertexBox 0 k) (vertexBox 0 (2 ^ 1 * k))
        (genuineEssentialTrace 1 (sourceScaleObstructionRoot k)) := by
  obtain ⟨γ, hElig, htrace, hcontain, hout, hcount, hinter⟩ :=
    sourceScaleObstruction_positive_outer_containment k hk
  change ¬outsideCount (vertexBox 0 k)
      (essentialDomains (genuineEssentialTrace 1 (sourceScaleObstructionRoot k))) ≤
    annulusIntersectionCount (vertexBox 0 k) (vertexBox 0 (2 ^ 1 * k))
      (genuineEssentialTrace 1 (sourceScaleObstructionRoot k))
  rw [htrace, hcount, hinter]
  omega

/-- For every source-threshold scale, the literal all-scale comparison
structure is false on the one-point carrier carrying this actual root. This
is not a `Proposition41OnStoppedLaw` or statistical-source counterexample:
those structures contain additional hypotheses not asserted here. -/
theorem not_unit_OutsideCountLeAnnulusIntersection (k : ℕ) (hk : 200 ≤ k) :
    ¬OutsideCountLeAnnulusIntersection
      (v := 0) (height := fun _ : Unit => sourceScaleObstructionHeight k)
      (fun _ => sourceScaleObstructionRoot k) (fun _ => 1) := by
  intro H
  exact not_sourceScaleObstruction_outsideCount_le_annulusIntersectionCount
    k (by omega) (H () k 1 hk (by omega))

/-- The literal unit-step cone of observed radius six. -/
def sixConeHeight : ℤ × ℤ → ℤ := repeatedConeHeight 6

/-- It agrees with itself on the observed region. -/
theorem sixConeAgreement : MultiscaleConeAgreement 6 sixConeHeight :=
  fun _ _ => rfl

/-- The genuine root whose first selected child has domain `diamond 4`. -/
noncomputable def sixConeRoot : EssentialLoopDatum sixConeHeight 0 :=
  multiscaleConeParentOf 6 sixConeHeight sixConeAgreement

/-- Exact domain list of the first genuine multiscale-cone trace. -/
theorem sixCone_first_domains :
    genuineDomainTrace 1 sixConeRoot = [diamond 4] := by
  have htrace := multiscale_genuineDomainTrace
    (R := 6) (r := 6) (m := 1) (h := sixConeHeight)
    (mid := sixConeRoot) (by omega) (by omega) sixConeAgreement
    (by rfl) (by rfl) (by norm_num)
  simpa only [inwardDiamonds_succ, inwardDiamonds_zero] using htrace

/-- The actual essential trace is a singleton carrying that selected domain. -/
theorem exists_sixCone_first_loop :
    ∃ γ : EssentialLoopDatum sixConeHeight 0,
      genuineEssentialTrace 1 sixConeRoot = [γ] ∧
        γ.certificate.enclosed = diamond 4 := by
  have hdom := sixCone_first_domains
  unfold genuineDomainTrace at hdom
  generalize hL : genuineEssentialTrace 1 sixConeRoot = L at hdom
  cases L with
  | nil => simp [essentialDomains] at hdom
  | cons γ L =>
      cases L with
      | nil =>
          have hd : γ.certificate.enclosed = diamond 4 := by
            simpa [essentialDomains] using hdom
          exact ⟨γ, rfl, hd⟩
      | cons δ L => simp [essentialDomains] at hdom

/-- A positive obstruction under literal outer-box containment. The first
selected loop is outside `vertexBox 0 2`; nevertheless that outer box is
contained in its domain and the degenerate annulus is empty. -/
theorem sixCone_positive_outer_containment_counterexample :
    ∃ γ : EssentialLoopDatum sixConeHeight 0,
      genuineEssentialTrace 1 sixConeRoot = [γ] ∧
      γ.certificate.enclosed = diamond 4 ∧
      vertexBox 0 2 ⊆ γ.certificate.enclosed ∧
      ¬γ.certificate.enclosed ⊆ vertexBox 0 2 ∧
      outsideCount (vertexBox 0 2) (essentialDomains [γ]) = 1 ∧
      annulusIntersectionCount (vertexBox 0 2) (vertexBox 0 2) [γ] = 0 := by
  obtain ⟨γ, htrace, hdom⟩ := exists_sixCone_first_loop
  have hcontain : vertexBox 0 2 ⊆ γ.certificate.enclosed := by
    rw [hdom]
    exact (vertexBox_subset_diamond_iff 2 4).mpr (by omega)
  have hout : ¬γ.certificate.enclosed ⊆ vertexBox 0 2 := by
    rw [hdom]
    intro hsub
    have hz : ((4, 0) : ℤ × ℤ) ∈ diamond 4 := by
      norm_num [mem_diamond]
    have hzbox := hsub hz
    norm_num [vertexBox] at hzbox
  have hnointer : ¬LoopIntersectsAnnulus (vertexBox 0 2) (vertexBox 0 2) γ := by
    rintro ⟨z, _hz, hzouter, hzinner⟩
    exact hzinner hzouter
  refine ⟨γ, htrace, hdom, hcontain, hout, ?_, ?_⟩
  · rw [outsideCount_essentialDomains]
    simp [hout]
  · simp [annulusIntersectionCount, hnointer]

/-- The same actual selected trace makes `1 ≤ 0` the requested raw comparison. -/
theorem not_sixCone_outsideCount_le_annulusIntersectionCount :
    ¬ outsideCount (vertexBox 0 2) (genuineDomainTrace 1 sixConeRoot) ≤
      annulusIntersectionCount (vertexBox 0 2) (vertexBox 0 2)
        (genuineEssentialTrace 1 sixConeRoot) := by
  obtain ⟨γ, htrace, hdom, _hcontain, hout, hcount, hinter⟩ :=
    sixCone_positive_outer_containment_counterexample
  rw [htrace, sixCone_first_domains]
  simp only [essentialDomains, List.map_cons, List.map_nil, hdom] at hcount
  rw [hcount, hinter]
  omega

/-- Source-simple even diagonal circuits satisfy the arc-connectivity input
natively. This does not supply either box-routing or annulus-buffer field. -/
theorem simpleDiagonalLoop_pathWithin {v : ℤ × ℤ} {γ : LoopGeometry v}
    (hs : SimpleDiagonalLoop γ) {a b : ℤ × ℤ}
    (ha : a ∈ γ.circuit) (hb : b ∈ γ.circuit) :
    Proposition41AnnulusGeometry.PathWithin DiagonalAdjacent
      {z | z ∈ γ.circuit} a b :=
  Proposition41AnnulusGeometry.pathWithin_of_mem_of_isChain
    γ.circuit_ne hs.chain (fun _ _ h => diagonalAdjacent_symm h) ha hb

/-- The arc client on the actual closed radius-four source-simple circuit. -/
theorem closedFour_pathWithin {a b : ℤ × ℤ}
    (ha : a ∈ closedFourGeometry.circuit) (hb : b ∈ closedFourGeometry.circuit) :
    Proposition41AnnulusGeometry.PathWithin DiagonalAdjacent
      {z | z ∈ closedFourGeometry.circuit} a b :=
  simpleDiagonalLoop_pathWithin closedFour_simpleDiagonalLoop ha hb

/-- The unconditional native lower comparison, retained for direction checking. -/
theorem annulusIntersectionCount_le_outsideCount_client {v : ℤ × ℤ}
    {h : ℤ × ℤ → ℤ} (inner outer : Finset (ℤ × ℤ))
    (L : List (EssentialLoopDatum h v)) :
    annulusIntersectionCount inner outer L ≤
      outsideCount inner (essentialDomains L) :=
  annulusIntersectionCount_le_outsideCount inner outer L

end
end SquareIce.RaySpinka.Proposition41AnnulusGeometry.Client
