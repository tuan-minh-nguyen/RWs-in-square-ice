import SquareIce.InfiniteVolume.PhaseConditioning

/-! # The conditional spatial mixing bound for square ice -/

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory Set
open SquareIce.InfiniteVolume PhaseAugmented

namespace SquareIce.RaySpinka.NativeCellCovariance

/-- Finite lattice cube of radius `R` about `z`. -/
noncomputable def colorCube (z : Lattice) (R : ℕ) : Finset Lattice :=
  ((Finset.Icc (-(R : ℤ)) (R : ℤ)).product
    (Finset.Icc (-(R : ℤ)) (R : ℤ))).image (· + z)

lemma mem_colorCube {z x : Lattice} {R : ℕ} :
    x ∈ colorCube z R ↔
      |x.1 - z.1| ≤ (R : ℤ) ∧ |x.2 - z.2| ≤ (R : ℤ) := by
  classical
  constructor
  · intro hx
    rw [colorCube, Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' := (Finset.mem_product).1 hy
    have hy₁ := (Finset.mem_Icc).1 hy'.1
    have hy₂ := (Finset.mem_Icc).1 hy'.2
    simp only [Prod.fst_add, Prod.snd_add]
    constructor <;> rw [abs_le] <;> constructor <;> omega
  · rintro ⟨hx₁, hx₂⟩
    rw [colorCube, Finset.mem_image]
    refine ⟨x - z, ?_, by simp⟩
    apply (Finset.mem_product).2
    rw [abs_le] at hx₁ hx₂
    simp only [Prod.fst_sub, Prod.snd_sub]
    constructor <;> apply (Finset.mem_Icc).2 <;> constructor <;> omega

end SquareIce.RaySpinka.NativeCellCovariance

namespace SquareIce.RaySpinka.NativeColoringCoupling

open NativeCellCovariance

/-- Vertices outside the finite lattice cube of radius `R`. -/
def outsideColorCube (a : Lattice) (R : ℕ) : Set Lattice :=
  {x | x ∉ colorCube a R}

end SquareIce.RaySpinka.NativeColoringCoupling

namespace SquareIce.RaySpinka

open NativeCellCovariance NativeColoringCoupling

/-- Arrows at the specified vertices, with the checkerboard phase. -/
def phaseArrowObservation (V : Set Lattice) (ω : PhaseAugmented.Ω) :
    Phase × (↥{j : Axis × Lattice | j.2 ∈ V} → ℤ) :=
  (ω.2, fun j => arrow j.1.1 ω.1 j.1.2)

theorem measurable_phaseArrowObservation (V : Set Lattice) :
    Measurable (phaseArrowObservation V) :=
  measurable_snd.prodMk (measurable_pi_lambda _ fun j =>
    (measurable_arrow j.1.1 j.1.2).comp measurable_fst)

/-- The conditional `L^q` covariance bound of Proposition 3.12. We interpret
each real-radius lattice box using its integer part. -/
def ConditionalLocalMixing (D : StationaryModel) : Prop :=
  let μ := law D
  ∃ α : ℝ, 0 < α ∧ ∀ q : ℝ, 2 < q → ∃ Cq : ℝ, 0 < Cq ∧
    ∀ (a : Lattice) (r t : ℝ), 1 ≤ r → 2 * r ≤ t →
    ∀ (F G : PhaseAugmented.Ω → ℝ),
    Measurable[MeasurableSpace.comap (phaseArrowObservation (colorCube a ⌊r⌋₊)) inferInstance] F →
    Measurable[MeasurableSpace.comap (phaseArrowObservation (outsideColorCube a ⌊t⌋₊))
      inferInstance] G →
    MemLp F (ENNReal.ofReal q) μ → MemLp G (ENNReal.ofReal q) μ →
    ∀ᵐ ω ∂μ,
      |μ[F * G | phaseSigma] ω - μ[F | phaseSigma] ω * μ[G | phaseSigma] ω| ≤
      Cq * (μ[(fun η => |F η| ^ q) | phaseSigma] ω) ^ (1 / q) *
        (μ[(fun η => |G η| ^ q) | phaseSigma] ω) ^ (1 / q) * (r / t) ^ (α * (1 - 2 / q))

end SquareIce.RaySpinka
