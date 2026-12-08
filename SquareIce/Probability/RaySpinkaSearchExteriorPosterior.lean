import SquareIce.Probability.RaySpinkaSignedExteriorSplice
import SquareIce.Probability.RaySpinkaMaximalEvenDomain

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! The signed exterior is a finite observation of the already conditioned
uniform absolute-height fibre. Its charged conditional law is exactly the
uniform normalized interior, provided the previous observations were outside
that strict interior. This explicitly connects the two successive finite
conditional laws used in the exploration. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka.SearchExteriorPosterior
open SquareIce SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.SignedExteriorSplice
open SquareIce.RaySpinka.ExactAbsoluteObservation
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {D E : Finset (ℤ × ℤ)}

abbrev ObservedHeight (S : Set D) (b : D → ℤ) :=
  {h : Height01 D // ∀ v ∈ S, |h.1 v| = b v}

abbrev RetainedVertex (D E : Finset (ℤ × ℤ)) := {v : D // Retained (E := E) v}

def exteriorValues (E : Finset (ℤ × ℤ)) (S : Set D) (b : D → ℤ)
    (h : ObservedHeight S b) : RetainedVertex D E → ℤ := fun v => h.1.1 v.1

/-- The actual finite set of possible signed exterior records. -/
def exteriorRecords (E : Finset (ℤ × ℤ)) (S : Set D) (b : D → ℤ)
    [Fintype (ObservedHeight S b)] : Finset (RetainedVertex D E → ℤ) :=
  Finset.univ.image (exteriorValues E S b)

def revealExterior (E : Finset (ℤ × ℤ)) (S : Set D) (b : D → ℤ)
    [Fintype (ObservedHeight S b)] (h : ObservedHeight S b) : exteriorRecords E S b :=
  ⟨exteriorValues E S b h,Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩⟩

/-- The already observed absolute values impose no additional condition on
an interior after the complete signed exterior has been observed. -/
def observedExteriorEquiv (S : Set D) (b : D → ℤ)
    [Fintype (ObservedHeight S b)] (h : ObservedHeight S b)
    (hS : ∀ v ∈ S, Retained (E := E) v) :
    {g : ObservedHeight S b // revealExterior E S b g = revealExterior E S b h} ≃
      ExteriorFibre (E := E) h.1 where
  toFun g := ⟨g.1.1, by
    intro v hv
    have h := congrArg Subtype.val g.2
    simpa [revealExterior, exteriorValues] using congrFun h ⟨v,hv⟩⟩
  invFun g := ⟨⟨g.1,by
    intro v hv
    rw [g.2 v (hS v hv)]
    exact h.2 v hv⟩,by
      apply Subtype.ext
      funext v
      simpa [revealExterior, exteriorValues] using g.2 v.1 v.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- After revealing the exterior, the two constraints are equivalent to
one literal uniform zero-boundary height law on the new domain. -/
def normalizedObservedExteriorEquiv (hED : E ⊆ D) (hE : EvenBoundary E)
    (S : Set D) (b : D → ℤ) [Fintype (ObservedHeight S b)]
    (h : ObservedHeight S b) (H : ℤ) (hH : LevelOnBoundary hED h.1 H)
    (hS : ∀ v ∈ S, Retained (E := E) v) : Height01 E ≃
      {g : ObservedHeight S b // revealExterior E S b g = revealExterior E S b h} :=
  (exteriorFibreEquiv hED hE h.1 H hH).trans (observedExteriorEquiv S b h hS).symm

/-- This is an identity of actual conditional PMFs, rather than an equality
of the supports of the two probability measures. -/
theorem uniformPosterior_map_eq_splice (hED : E ⊆ D) (hE : EvenBoundary E)
    (S : Set D) (b : D → ℤ) [Fintype (ObservedHeight S b)] [Nonempty (ObservedHeight S b)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (h : ObservedHeight S b) (H : ℤ) (hH : LevelOnBoundary hED h.1 H)
    (hS : ∀ v ∈ S, Retained (E := E) v) :
    (uniformPosterior (revealExterior E S b) (revealExterior E S b h)).map Subtype.val =
      (PMF.uniformOfFintype (Height01 E)).map
        (fun k => (splice hED hE h.1 H hH k).1) := by
  let _ : Fintype {g : ObservedHeight S b //
      revealExterior E S b g = revealExterior E S b h} := inferInstance
  let _ : Nonempty {g : ObservedHeight S b //
      revealExterior E S b g = revealExterior E S b h} := ⟨⟨h,rfl⟩⟩
  let e := normalizedObservedExteriorEquiv hED hE S b h H hH hS
  rw [uniformPosterior,dif_pos (inferInstance : Nonempty {g : ObservedHeight S b //
    revealExterior E S b g = revealExterior E S b h}),PMF.map_comp]
  calc
    _ = ((PMF.uniformOfFintype (Height01 E)).map e).map (fun g => g.1.1) := by
      rw [map_uniform_equiv e]
      simp only [Function.comp_def]
      congr
      exact Subsingleton.elim _ _
    _ = _ := by
      rw [PMF.map_comp]
      rfl

/-- Sampling the exterior and its exact conditional interior reconstructs
precisely the original signed law conditioned on the absolute observations. -/
theorem revealExterior_bind_posterior (E : Finset (ℤ × ℤ))
    (S : Set D) (b : D → ℤ) [Fintype (ObservedHeight S b)] [Nonempty (ObservedHeight S b)] :
    ((PMF.uniformOfFintype (ObservedHeight S b)).map (revealExterior E S b)).bind
      (uniformPosterior (revealExterior E S b)) = PMF.uniformOfFintype (ObservedHeight S b) :=
  bind_uniformPosterior (revealExterior E S b)

/-- Retain the signed exterior of each height and replace the normalized
interior by a fresh uniform height. The output law is the original law
conditioned on the absolute observations. -/
theorem uniformObserved_bind_splice (hED : E ⊆ D) (hE : EvenBoundary E)
    (S : Set D) (b : D → ℤ) [Fintype (ObservedHeight S b)] [Nonempty (ObservedHeight S b)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (H : ObservedHeight S b → ℤ)
    (hH : ∀ h, LevelOnBoundary hED h.1 (H h))
    (hS : ∀ v ∈ S, Retained (E := E) v) :
    (PMF.uniformOfFintype (ObservedHeight S b)).bind
      (fun h => (PMF.uniformOfFintype (Height01 E)).map
        (fun k => (splice hED hE h.1 (H h) (hH h) k).1)) =
      (PMF.uniformOfFintype (ObservedHeight S b)).map Subtype.val := by
  have hsplice (h : ObservedHeight S b) :=
    uniformPosterior_map_eq_splice hED hE S b h (H h) (hH h) hS
  simp_rw [← hsplice]
  have hmix := congrArg (PMF.map (fun h : ObservedHeight S b => h.1))
    (revealExterior_bind_posterior E S b)
  simpa only [PMF.map_bind, PMF.bind_map, Function.comp_def] using hmix

end
end SquareIce.RaySpinka.SearchExteriorPosterior
