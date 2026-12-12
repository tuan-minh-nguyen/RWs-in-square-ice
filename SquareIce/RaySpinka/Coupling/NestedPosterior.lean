import SquareIce.RaySpinka.Coupling.MaximalDomainCommonInteriorClient
import SquareIce.RaySpinka.Coupling.SignedExteriorInitiation

set_option warningAsError true

/-!
# A further search after observing absolute heights

In the second search of Ray–Spinka, §4.2, Step 3, we condition on the
selected domain and the signed exterior. The previously observed absolute
heights are fixed throughout the search. Inside the selected domain we
subtract its boundary level, a multiple of six.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.NestedPosterior

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight EvenDomainPadding SignedExteriorSplice SearchExteriorPosterior
open ExactAbsoluteObservation MaximalEvenDomain MaximalDomainSelectionFibre
open MaximalDomainCommonInteriorClient

variable {D G : Finset Lattice} {a : Lattice}

/-- The conditional signed law on the original domain after the next search. -/
noncomputable def residual (root : Lattice) (hG : FiniteSimplyConnected G) (ha : a ∉ G)
    (S : Set D) (b : D → ℤ) [Fintype (ObservedHeight S b)] [Nonempty (ObservedHeight S b)]
    (x : ObservedHeight S b) : PMF (Height01 D) :=
  let obs := reveal hG ha root (fun _ => True) (fun r => (6 : ℤ) ∣ r) S b
  (uniformPosterior obs (obs x)).map Subtype.val

/-- Averaging over the search, including failure, we recover exactly the
law conditional on the original absolute observations. -/
theorem mixture (root : Lattice) (hG : FiniteSimplyConnected G) (ha : a ∉ G)
    (S : Set D) (b : D → ℤ) [Fintype (ObservedHeight S b)] [Nonempty (ObservedHeight S b)] :
    (PMF.uniformOfFintype (ObservedHeight S b)).bind (residual root hG ha S b) =
      (PMF.uniformOfFintype (ObservedHeight S b)).map Subtype.val := by
  have h := selectionReveal_bind_posterior (root := root) hG ha (fun _ => True)
    (fun r => (6 : ℤ) ∣ r) S b
  rw [PMF.bind_map] at h
  conv_rhs => rw [← h, PMF.map_bind]
  rfl

/-- We retain all the absolute heights observed before this search. -/
theorem support_observed (root : Lattice) (hG : FiniteSimplyConnected G) (ha : a ∉ G)
    (S : Set D) (b : D → ℤ) [Fintype (ObservedHeight S b)] [Nonempty (ObservedHeight S b)]
    (x : ObservedHeight S b) {y : Height01 D} (hy : y ∈ (residual root hG ha S b x).support) :
    ∀ v ∈ S, |y.1 v| = b v := by
  unfold residual at hy
  obtain ⟨z, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  exact z.2

/-- Every completion of the signed exterior selects the same domain.
If the search fails, it fails for every completion. -/
theorem support_selection (root : Lattice) (hG : FiniteSimplyConnected G) (ha : a ∉ G)
    (S : Set D) (b : D → ℤ) [Fintype (ObservedHeight S b)] [Nonempty (ObservedHeight S b)]
    (x : ObservedHeight S b) {y : Height01 D} (hy : y ∈ (residual root hG ha S b x).support) :
    largestActual hG ha root (fun _ => True) (heightGood (fun r => (6 : ℤ) ∣ r) y) =
      largestActual hG ha root (fun _ => True) (heightGood (fun r => (6 : ℤ) ∣ r) x.1) := by
  let p := fun r => (6 : ℤ) ∣ r
  let obs := reveal hG ha root (fun _ => True) p S b
  have first (z : ObservedHeight S b) :
      (obs z).1.1 = largestActual hG ha root (fun _ => True) (heightGood p z.1) := by
    change (selectionRecord hG ha root (fun _ => True) p z.1).1 = _
    unfold selectionRecord
    cases largestActual hG ha root (fun _ => True) (heightGood p z.1) <;> rfl
  change y ∈ ((uniformPosterior obs (obs x)).map Subtype.val).support at hy
  have hx : Nonempty {z // obs z = obs x} := ⟨⟨x, rfl⟩⟩
  rw [uniformPosterior, dif_pos hx, PMF.map_comp] at hy
  obtain ⟨z, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  exact (first z.1).symm.trans ((congrArg (fun r => r.1.1) z.2).trans (first x))

/-- After a successful search we resample a uniform zero-boundary height
on the selected domain, then restore the level and the signed exterior. -/
theorem selected_of_retained (root : Lattice) (hG : FiniteSimplyConnected G) (ha : a ∉ G)
    (hGD : G ⊆ D) (S : Set D) (b : D → ℤ)
    [Fintype (ObservedHeight S b)] [Nonempty (ObservedHeight S b)]
    {H : Finset Lattice} [Fintype (Height01 H)] [Nonempty (Height01 H)]
    (hS : ∀ v ∈ S, Retained (E := H) v) (x : ObservedHeight S b)
    (hsel : largestActual hG ha root (fun _ => True)
      (heightGood (fun r => (6 : ℤ) ∣ r) x.1) = some H) :
    ∃ (hHD : H ⊆ D) (he : EvenBoundary H) (k : ℤ) (hk : LevelOnBoundary hHD x.1 (6 * k)),
      residual root hG ha S b x =
        (PMF.uniformOfFintype (Height01 H)).map (fun z => (splice hHD he x.1 (6 * k) hk z).1) := by
  have adm := (largestActual_some hG ha hsel).1
  have hHD := adm.1.trans hGD
  have hb (v : H) (hv : v ∈ internalBoundary H) :
      EvenVertex v.1 ∧ x.1.1 ⟨v.1, hHD v.2⟩ % 6 = 0 := by
    have hs := adm.2.2.2 v.1 (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    have hd := hs.2.2
    rw [heightGood, dif_pos (hHD v.2)] at hd
    exact ⟨hs.1, Int.emod_eq_zero_of_dvd ((dvd_abs _ _).mp hd)⟩
  have he : EvenBoundary H := fun v hv => (hb v hv).1
  obtain ⟨L, h6, hL⟩ := exists_constant_boundary_height_six adm.2.2.1
    (fun v : H => x.1.1 ⟨v.1, hHD v.2⟩) (fun _ _ hv => x.1.2.1 _ _ hv) hb ⟨root, adm.2.1⟩
  obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h6
  exact ⟨hHD, he, k, hL, selectionPosterior_eq_splice hG ha (fun _ => True)
    (fun r => (6 : ℤ) ∣ r) S b x hHD he (6 * k) hL hsel hS⟩

/-- When the previous observations lie outside the strict interior of
the search domain, they also avoid every selected strict interior. -/
theorem selected (root : Lattice) (hG : FiniteSimplyConnected G) (ha : a ∉ G)
    (hGD : G ⊆ D) (S : Set D) (b : D → ℤ)
    [Fintype (ObservedHeight S b)] [Nonempty (ObservedHeight S b)]
    (hS : ∀ v ∈ S, Retained (E := G) v) (x : ObservedHeight S b)
    {H : Finset Lattice} [Fintype (Height01 H)] [Nonempty (Height01 H)]
    (hsel : largestActual hG ha root (fun _ => True)
      (heightGood (fun r => (6 : ℤ) ∣ r) x.1) = some H) :
    ∃ (hHD : H ⊆ D) (he : EvenBoundary H) (k : ℤ) (hk : LevelOnBoundary hHD x.1 (6 * k)),
      residual root hG ha S b x =
        (PMF.uniformOfFintype (Height01 H)).map (fun z => (splice hHD he x.1 (6 * k) hk z).1) := by
  have hHG := (largestActual_some hG ha hsel).1.1
  refine selected_of_retained root hG ha hGD S b ?_ x hsel
  intro v hv
  by_cases h : v.1 ∈ H
  · obtain ⟨hg, hb⟩ := (hS v hv).resolve_left (not_not.mpr (hHG h))
    exact Or.inr ⟨h, boundary_restrict hHG ⟨v.1, hg⟩ hb h⟩
  · exact Or.inl h

end SquareIce.RaySpinka.NestedPosterior
