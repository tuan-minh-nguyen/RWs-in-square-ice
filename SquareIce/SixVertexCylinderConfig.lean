import SquareIce.SixVertexRowFlux
import SquareIce.SixVertexTransferMatrix

set_option warningAsError true

/-!
# Arrow configurations on the finite cylinder

The rows, horizontal arrows and ice rule are the unchanged definitions
from `SixVertexCylinderSector`. Partition limits are kept in that module.
The cylinder is that of Duminil-Copin, Karrila, Manolescu and Oulamara,
DOI 10.4171/JEMS/1436, Section 4.1.
-/

namespace SquareIce.Environment.Torus.SixVertexRowTrace

/-- The vertical arrow states and the horizontal arrows on the cylinder. -/
abbrev CylinderSectorConfig (N m k : ℕ) :=
  (Fin (m + 1) → RowSector N k) × (Fin m → Fin N → Bool)

/-- The ice rule at every degree-four vertex of the cylinder. -/
def CylinderSectorConfig.IceRule {N m k : ℕ} (ω : CylinderSectorConfig N m k) : Prop :=
  ∀ j : Fin m, Flux (ω.1 j.castSucc).1 (ω.1 j.succ).1 (ω.2 j)

instance {N m k : ℕ} (ω : CylinderSectorConfig N m k) : Decidable ω.IceRule := by
  unfold CylinderSectorConfig.IceRule
  infer_instance

end SquareIce.Environment.Torus.SixVertexRowTrace
