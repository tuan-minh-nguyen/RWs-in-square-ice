import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Lattice

set_option warningAsError true

/-! # Disagreement on a finite set of observations -/

namespace SquareIce.RaySpinka.LimitCoupling

/-- The disagreement event at one visible coordinate. -/
def disagreementAt {ι A : Type*} (v : ι) : Set ((ι → A) × (ι → A)) :=
  {ω | ω.1 v ≠ ω.2 v}

end SquareIce.RaySpinka.LimitCoupling

namespace SquareIce.RaySpinka.CovarianceL4

/-- Coordinates on which two full fields differ. -/
def finiteDisagreement {ι α : Type*} (I : Finset ι) :
    Set ((ι → α) × (ι → α)) := ⋃ v ∈ I, LimitCoupling.disagreementAt (A := α) v

end SquareIce.RaySpinka.CovarianceL4

namespace SquareIce.RaySpinka.WholeInteriorLimit

/-- Disagreement somewhere in a finite observation region.  This is literally
`CovarianceL4.finiteDisagreement`, the event consumed by the existing
covariance estimates. -/
def interiorDisagreement {ι A : Type*} (I : Finset ι) :
    Set ((ι → A) × (ι → A)) := CovarianceL4.finiteDisagreement I

@[simp] theorem mem_interiorDisagreement_iff {ι A : Type*} {I : Finset ι}
    {z : (ι → A) × (ι → A)} :
    z ∈ interiorDisagreement I ↔ ∃ v ∈ I, z.1 v ≠ z.2 v := by
  simp [interiorDisagreement, CovarianceL4.finiteDisagreement,
    LimitCoupling.disagreementAt]

end SquareIce.RaySpinka.WholeInteriorLimit
