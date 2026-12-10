import SquareIce.Probability.RaySpinkaProtectedEventCore
import SquareIce.Probability.RaySpinkaCor43SourceGeometry

set_option warningAsError true

namespace SquareIce.RaySpinka.ProtectedIteration

open SquareIce.RaySpinka SquareIce.RaySpinka.Cor43SourceGeometry

variable {v : ℤ × ℤ}

/-- At an existing return-index domain, the optional protected gate is exactly
the existential scale supplied by `ReturnDyadicGate`. -/
lemma dyadicScaleGate_returnDyadicGate {C₀ r : ℕ}
    {B : Finset (ℤ × ℤ)} {j : ℕ} {hist : EssentialHistory B}
    {D : Finset (ℤ × ℤ)}
    (hD : hist.domains[zeroHeightWalkLength j - 1]? = some D)
    (hgate : ReturnDyadicGate v C₀ r j hist) :
    DyadicScaleGate v C₀ r (hist.domains[zeroHeightWalkLength j - 1]?) := by
  rw [hD]
  exact hgate D hD

lemma returnDyadicGate_of_dyadicScaleGate {C₀ r : ℕ}
    {B : Finset (ℤ × ℤ)} {j : ℕ} {hist : EssentialHistory B}
    (hgate : DyadicScaleGate v C₀ r (hist.domains[zeroHeightWalkLength j - 1]?)) :
    ReturnDyadicGate v C₀ r j hist := by
  intro D hD
  rw [hD] at hgate
  exact hgate

end SquareIce.RaySpinka.ProtectedIteration
