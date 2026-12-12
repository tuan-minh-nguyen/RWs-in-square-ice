import SquareIce.RaySpinka.Coupling.OrderedInteriorCoupling
import SquareIce.RaySpinka.Coupling.SignedSearchContinuation

set_option warningAsError true

/-!
# A signed exterior followed by an ordered search

We implement one attempt at coupling the interiors in Ray–Spinka, §4.2.
First we find a boundary at a multiple of six in the large height. Inside
this domain we search for a zero boundary of the smaller height. After
the first search we have to retain the signed exterior, since the desired
independence concerns the colours there.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.TwoSearchCoupling

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel EvenDomainPadding
open MaximalDomainSelectionFibre SignedExteriorInitiation SignedSearchContinuation
open Coupling

noncomputable section
variable {D E : Finset Lattice} {a : Lattice}

/-- The first domain is determined by the large height alone. -/
def firstDomain (hE : FiniteSimplyConnected E) (ha : a ∉ E) (root : Lattice)
    (h : Height01 D) : Option (Finset Lattice) :=
  largestActual hE ha root (fun _ => True) (heightGood (fun r => (6 : ℤ) ∣ r) h)

/-- We ask for an even domain containing the root and the entire test set
inside the first domain, with zero boundary height in the second sample. -/
def covers (root : Lattice) (I : Finset Lattice)
    (w : Option (Finset Lattice) × Height01 E) : Prop :=
  ∃ G, w.1 = some G ∧ ∃ H, MaximalEvenDomain.Admissible G root
    (fun v => True ∧ heightGood (fun r => r = 0) w.2 v) H ∧ I ⊆ H

variable [Fintype (Height01 D)] [Nonempty (Height01 D)]
variable [Fintype (Height01 E)] [Nonempty (Height01 E)]

/-- The two uniform heights sampled independently, for comparison with
the coupled law on events determined by the first domain and second height. -/
def independent (D E : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)] : PMF (Height01 D × Height01 E) :=
  (PMF.uniformOfFintype (Height01 D)).bind fun h =>
    (PMF.uniformOfFintype (Height01 E)).map fun k => (h,k)

/-- We record both marginal laws and independence from the signed exterior
after averaging over the first observation. -/
structure ExteriorLaw (D E : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (hE : FiniteSimplyConnected E) (ha : a ∉ E) (root : Lattice) where
  law : PMF (Height01 D × Height01 E)
  large_height : law.map Prod.fst = PMF.uniformOfFintype (Height01 D)
  small_height : law.map Prod.snd = PMF.uniformOfFintype (Height01 E)
  large_colour : law.map (fun z => heightToColor D z.1) =
    squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1)
  small_colour : law.map (fun z => heightToColor E z.2) =
    squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1)
  exterior_independence :
    ∀ (f : (↥((D : Set Lattice) \ ↑E) → ZMod 3) → ℝ)
      (g : Coloring (squareLatticeModel E 0 1) → ℝ),
    expect law (fun z => f (fun v => extendColor D (heightToColor D z.1) v.1) *
        g (heightToColor E z.2)) =
      expect law (fun z => f (fun v => extendColor D (heightToColor D z.1) v.1)) *
        expect law (fun z => g (heightToColor E z.2))
  domain_independence :
    law.map (fun z => (firstDomain hE ha root z.1, z.2)) =
      (independent D E).map (fun z => (firstDomain hE ha root z.1, z.2))

/-- For the single attempt we also have agreement inside a zero boundary. -/
structure JointLaw (D E : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (hE : FiniteSimplyConnected E) (ha : a ∉ E) (root : Lattice)
    extends ExteriorLaw D E hE ha root where
  agree : ∀ z ∈ law.support, ∀ I, covers root I (firstDomain hE ha root z.1, z.2) →
    ∀ v ∈ I, extendColor D (heightToColor D z.1) v = extendColor E (heightToColor E z.2) v

/-- We construct the joint law without a hypothesis on the continuation
after the first exterior observation. -/
theorem nonempty_jointLaw (hED : E ⊆ D) (hD : ExteriorConnected D)
    (hE : FiniteSimplyConnected E) (hExt : ExteriorConnected E) (he : EvenBoundary E)
    (ha : a ∉ D) (root : Lattice) :
    Nonempty (JointLaw D E hE (fun hv => ha (hED hv)) root) := by
  have haE : a ∉ E := fun hv => ha (hED hv)
  obtain ⟨next, h₁, h₂, hagree⟩ := exists_continuation hED (Finset.Subset.refl E)
    hE haE root (fun _ _ _ hGE hg hs haG =>
      OrderedInteriorCoupling.exists_coupling hGE he hg hs a root haG)
  obtain ⟨hl, hr, _⟩ := continuationLaw_marginals hE haE root next h₁ h₂
  obtain ⟨hL, hR, hInd⟩ := continuationLaw_color_marginals hE haE root hD hExt
    a ha haE E (Set.Subset.refl _) next h₁ h₂
  refine ⟨⟨⟨continuationLaw hE haE root next, hl, hr, hL, hR, hInd, ?_⟩, ?_⟩⟩
  · rw [continuationLaw_observation hE haE root next h₁ h₂ (fun ρ => ρ.1.1)
      (firstDomain hE haE root) (recorded_domain hE haE root)]
    simp only [independent, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  · rintro z hz I ⟨G, hG, H, hH, hI⟩ v hv
    have hvE : v ∈ E := (largestActual_some hE haE hG).1.1 (hH.1 (hI hv))
    rw [extendColor, dif_pos (hED hvE), extendColor, dif_pos hvE]
    exact hagree z hz G hG H hH v (hED hvE) hvE (hI hv)

/-- Under independent sampling we can check the probability that the two
nested boundaries enclose the test set. This bounds the probability of any
disagreement under the coupled sampling. -/
theorem JointLaw.disagreement_le {hE : FiniteSimplyConnected E} {ha : a ∉ E}
    {root : Lattice} (q : JointLaw D E hE ha root) (I : Finset Lattice) :
    probability q.law {z | ∃ v ∈ I,
      extendColor D (heightToColor D z.1) v ≠ extendColor E (heightToColor E z.2) v} ≤
    probability (independent D E) {z | ¬covers root I (firstDomain hE ha root z.1, z.2)} := by
  let f := fun z : Height01 D × Height01 E => (firstDomain hE ha root z.1, z.2)
  let B := {w : Option (Finset Lattice) × Height01 E | ¬covers root I w}
  have heq : probability (independent D E) (f ⁻¹' B) = probability q.law (f ⁻¹' B) := by
    rw [probability_eq_toOuterMeasure_toReal, probability_eq_toOuterMeasure_toReal,
      ← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply, ← q.domain_independence]
  refine le_trans ?_ heq.ge
  unfold probability
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : z ∈ q.law.support
  · by_cases h : covers root I (f z)
    · have he : ¬∃ v ∈ I, extendColor D (heightToColor D z.1) v ≠
          extendColor E (heightToColor E z.2) v := by
        rintro ⟨v, hv, hne⟩
        exact hne (q.agree z hz I h v hv)
      simp [Set.indicator, he, B, h]
    · simp only [Set.indicator_of_mem (show z ∈ f ⁻¹' B from h)]
      exact Set.indicator_le_self' (fun _ _ => ENNReal.toReal_nonneg) _
  · have hz' := (q.law.apply_eq_zero_iff z).mpr hz
    simp [Set.indicator, hz']

end
end SquareIce.RaySpinka.TwoSearchCoupling
