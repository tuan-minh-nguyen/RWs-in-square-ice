import SquareIce.RaySpinka.Coupling.ExplorationHistory
import SquareIce.RaySpinka.Coupling.InitialLoopPosteriorClient
import SquareIce.RaySpinka.Finite.SourceDiamonds

set_option warningAsError true

/-!
# Coupling the two diamonds in Proposition 3.12

We construct the repeated exploration at the origin in Ray–Spinka, §4.2.
For the single attempt with a zero boundary, we reduce the
probability of disagreement to probabilities for individual height laws.
The intermediate set can be any deterministic subset of the smaller diamond.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.TwoSearchCoupling

open FiniteHeight EvenDomainPadding Coupling SignedExteriorInitiation
open ProtectedIteration.SourceProcess
open NestedSearch (height_nonempty)
open InitialLoopPosterior.Client (diamond_vertexConnected diamond_complement_vertexConnected)

private theorem probability_product {X Y : Type} [Fintype X] [Fintype Y]
    (p : PMF X) (q : PMF Y) (A : Set X) (B : Set Y) :
    probability (p.bind fun x => q.map fun y => (x, y)) (A ×ˢ B) =
      probability p A * probability q B := by
  classical
  have indicator {T : Type} [Fintype T] (μ : PMF T) (U : Set T) :
      probability μ U = expect μ (U.indicator fun _ => 1) := by
    unfold probability expect
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ U <;> simp [h]
  rw [indicator, indicator, indicator, ← expect_product]
  congr 1
  funext x
  by_cases h : x.1 ∈ A <;> by_cases k : x.2 ∈ B <;> simp [Set.indicator, h, k]

/-- If the first domain contains $K$ and a zero boundary in $K$ encloses
$I$, we couple the colours on all of $I$. We need only the two separate
probabilities, since the first domain and the second height are independent. -/
theorem JointLaw.disagreement_le_one_sub_mul {D E : Finset Lattice} {a root : Lattice}
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    {hE : FiniteAlternating.FiniteSimplyConnected E} {ha : a ∉ E}
    (q : JointLaw D E hE ha root) (I K : Finset Lattice) :
    probability q.law {z | ∃ v ∈ I,
      extendColor D (heightToColor D z.1) v ≠ extendColor E (heightToColor E z.2) v} ≤
    1 - probability (PMF.uniformOfFintype (Height01 D))
          {x | ∃ G, firstDomain hE ha root x = some G ∧ K ⊆ G} *
        probability (PMF.uniformOfFintype (Height01 E))
          {y | covers root I (some K, y)} := by
  let A := {x : Height01 D | ∃ G, firstDomain hE ha root x = some G ∧ K ⊆ G}
  let B := {y : Height01 E | covers root I (some K, y)}
  have hsub : {z : Height01 D × Height01 E | ¬covers root I
      (firstDomain hE ha root z.1, z.2)} ⊆ (A ×ˢ B)ᶜ := by
    rintro z h ⟨⟨G,hG,hKG⟩, J,hJ,H,hH,hI⟩
    have hJK : K = J := Option.some.inj hJ
    subst J
    exact h ⟨G, hG, H, ⟨hH.1.trans hKG, hH.2⟩, hI⟩
  refine (q.disagreement_le I).trans ((probability_mono hsub).trans ?_)
  have h := probability_add_compl (independent D E) (A ×ˢ B)
  unfold independent at h
  rw [probability_product] at h
  exact le_of_eq (eq_sub_of_add_eq' h)

private theorem connected (n : ℕ) : FiniteAlternating.FiniteSimplyConnected (diamond n) :=
  ⟨diamond_vertexConnected n, diamond_complement_vertexConnected n⟩

private theorem outside (n : ℕ) : ExteriorConnected (diamond n) := by
  intro x y hx hy
  exact (diamond_complement_vertexConnected n).2 x hx y hy

private theorem small_even (t : ℕ) : EvenBoundary (smallSourceDomain t) := by
  intro v hv
  obtain ⟨w, hw, hadj⟩ := exists_adjacent_outside_of_mem_boundary v hv
  have hr := mem_repeatedCircuit_iff.mp (mem_repeatedCircuit_of_inside_outside
    (n := 2 * (t / 8)) v.2 hw hadj)
  have he : Even (latticeRadius v.1) := by rw [hr]; exact even_two_mul _
  simpa only [latticeRadius, EvenVertex, Nat.even_add, Int.natAbs_even, Int.even_add] using he

/-- The two domains and the origin are the ones used in the local mixing
argument. No exterior independence or continuation law is assumed here. -/
theorem source_diamonds (t n : ℕ) :
    let D := largeSourceDomain t n
    let E := smallSourceDomain t
    let b := (repeatedGeometry (2 * (t + n + 2))).exterior
    let hbD : b ∉ D := (repeatedGeometry (2 * (t + n + 2))).exterior_not_mem
    let hbE : b ∉ E := fun h => hbD ((smallSourceDomain_strictly_inside t n).1 h)
    letI := height01Fintype D b hbD
    letI := height01Fintype E b hbE
    letI := height_nonempty D
    letI := height_nonempty E
    Nonempty (JointLaw D E (connected (2 * (t / 8))) hbE 0) := by
  let b := (repeatedGeometry (2 * (t + n + 2))).exterior
  have hbD : b ∉ largeSourceDomain t n := (repeatedGeometry (2 * (t + n + 2))).exterior_not_mem
  have hbE : b ∉ smallSourceDomain t := fun h => hbD ((smallSourceDomain_strictly_inside t n).1 h)
  let _ := height01Fintype (largeSourceDomain t n) b hbD
  let _ := height01Fintype (smallSourceDomain t) b hbE
  let _ := height_nonempty (largeSourceDomain t n)
  let _ := height_nonempty (smallSourceDomain t)
  dsimp only
  exact nonempty_jointLaw (smallSourceDomain_strictly_inside t n).1
    (outside (2 * (t + n + 2)))
    (connected (2 * (t / 8)))
    (outside (2 * (t / 8))) (small_even t) hbD 0

/-- For two independent uniform heights we first search in the larger
height. Inside the selected domain we search in the smaller height.
We ask that both searches succeed and the second boundary have height zero. -/
noncomputable def firstZeroProbability (t n : ℕ) : ℝ :=
  let b := (repeatedGeometry (2 * (t + n + 2))).exterior
  let hbD : b ∉ largeSourceDomain t n := (repeatedGeometry (2 * (t + n + 2))).exterior_not_mem
  let hbE : b ∉ smallSourceDomain t := fun hv => hbD ((smallSourceDomain_strictly_inside t n).1 hv)
  letI := height01Fintype (largeSourceDomain t n) b hbD
  letI := height01Fintype (smallSourceDomain t) b hbE
  letI := height_nonempty (largeSourceDomain t n)
  letI := height_nonempty (smallSourceDomain t)
  probability (independent (largeSourceDomain t n) (smallSourceDomain t))
    {z | IteratedCoupling.firstZero 0 b (firstDomain (connected (2 * (t / 8))) hbE 0 z.1, z.2)}

/-- We construct the finite exploration on the two diamonds of Proposition
3.12, with its filtration, exterior independence and agreement at every
successful time. The conditional probability estimates are separate. -/
theorem repeated_diamonds (t n : ℕ) :
    ∃ (N : ℕ) (P : ExplorationLaw (largeSourceDomain t n) (smallSourceDomain t) N),
      firstZeroProbability t n ≤ probability P.law {ω | P.success 2 ω} := by
  let b := (repeatedGeometry (2 * (t + n + 2))).exterior
  have hbD : b ∉ largeSourceDomain t n := (repeatedGeometry (2 * (t + n + 2))).exterior_not_mem
  have hED := (smallSourceDomain_strictly_inside t n).1
  let _ := height01Fintype (largeSourceDomain t n) b hbD
  let _ := height01Fintype (smallSourceDomain t) b (fun hv => hbD (hED hv))
  let _ := height_nonempty (largeSourceDomain t n)
  let _ := height_nonempty (smallSourceDomain t)
  obtain ⟨q⟩ := IteratedCoupling.nonempty_repeatedLaw hED
    (outside (2 * (t + n + 2)))
    (connected (2 * (t / 8)))
    (outside (2 * (t / 8))) (small_even t) hbD 0
  exact q.exploration hED

end SquareIce.RaySpinka.TwoSearchCoupling
