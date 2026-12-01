import SquareIce.Analysis.O2FiniteSpectralDensity
import SquareIce.InfiniteVolume.StreamResolventMultiplier

/-! Exact lattice and torus-frequency identifications, independent of the cutoff law. -/

namespace SquareIce.Analysis.O2CutoffSpectralDensity

open SquareIce SquareIce.InfiniteVolume
open SquareIce.Analysis.O2FiniteSpectralDensity

/-- The lattice identification used only for the torus frequencies. -/
def frequencyLattice (z : Frequency) : Lattice := (z 0, z 1)

def latticeFrequency (z : Lattice) : Frequency := ![z.1, z.2]

@[simp] theorem frequencyLattice_latticeFrequency (z : Lattice) :
    frequencyLattice (latticeFrequency z) = z := by
  rcases z with ⟨a,b⟩
  rfl

@[simp] theorem latticeFrequency_frequencyLattice (z : Frequency) :
    latticeFrequency (frequencyLattice z) = z := by
  funext i
  fin_cases i <;> rfl

theorem latticeFrequency_injective : Function.Injective latticeFrequency := by
  intro a b h
  simpa only [frequencyLattice_latticeFrequency] using congrArg frequencyLattice h

end SquareIce.Analysis.O2CutoffSpectralDensity
