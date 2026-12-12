import SquareIce.RaySpinka.Coupling.TwoSearchCoupling
import SquareIce.RaySpinka.Exploration.ActualInitialDomains
import SquareIce.RaySpinka.Finite.SourceDiamonds

set_option warningAsError true

/-!
# Coupling the two diamonds in Proposition 3.12

For one attempt in the exploration of Ray–Spinka, §4.2, we reduce the
probability of disagreement to probabilities for individual height laws.
The intermediate set can be any deterministic subset of the smaller diamond.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.TwoSearchCoupling

open FiniteHeight EvenDomainPadding Coupling SignedExteriorInitiation
open ProtectedIteration.SourceProcess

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

private theorem height_nonempty (D : Finset Lattice) : Nonempty (Height01 D) :=
  ⟨⟨fun v => height01 v.1, fun v w h =>
    (isHeight_iff_adjacent height01).mp height01_isHeight v.1 w.1 h, fun _ _ => rfl⟩⟩

/-- The two domains and the origin are the ones used in the local mixing
argument. No exterior independence or continuation law is assumed here. -/
theorem source_diamonds (t n : ℕ) :
    let D := largeSourceDomain t n
    let E := smallSourceDomain t
    let b := (sourceLargeDiamond t n).exterior
    let hbD : b ∉ D := (sourceLargeDiamond t n).exterior_not_mem
    let hbE : b ∉ E := fun h => hbD ((smallSourceDomain_strictly_inside t n).1 h)
    letI := height01Fintype D b hbD
    letI := height01Fintype E b hbE
    letI := height_nonempty D
    letI := height_nonempty E
    Nonempty (JointLaw D E (sourceDiamond_finiteSimplyConnected (2 * (t / 8))) hbE 0) := by
  let b := (sourceLargeDiamond t n).exterior
  have hbD : b ∉ largeSourceDomain t n := (sourceLargeDiamond t n).exterior_not_mem
  have hbE : b ∉ smallSourceDomain t := fun h => hbD ((smallSourceDomain_strictly_inside t n).1 h)
  let _ := height01Fintype (largeSourceDomain t n) b hbD
  let _ := height01Fintype (smallSourceDomain t) b hbE
  let _ := height_nonempty (largeSourceDomain t n)
  let _ := height_nonempty (smallSourceDomain t)
  dsimp only
  refine nonempty_jointLaw (smallSourceDomain_strictly_inside t n).1
    (sourceDiamond_exteriorConnected (2 * (t + n + 2)))
    (sourceDiamond_finiteSimplyConnected (2 * (t / 8)))
    (sourceDiamond_exteriorConnected (2 * (t / 8))) ?_
    (sourceLargeDiamond t n).exterior_not_mem 0
  have h := sourceDiamond_initialBoundary (show Even (2 * (t / 8)) from ⟨t / 8, by omega⟩)
  intro v hv
  exact h.2 v.1 ((h.1 ⟨v.1,v.2⟩).mpr hv)

end SquareIce.RaySpinka.TwoSearchCoupling
