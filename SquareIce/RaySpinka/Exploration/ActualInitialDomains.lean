import SquareIce.RaySpinka.Coupling.InitialLoopPosterior
import SquareIce.RaySpinka.Geometry.SimpleDiagonalGeometry
import SquareIce.RaySpinka.Finite.DiamondConnectivity
import SquareIce.TorusLimit.SmallScaleCircuitWitnesses
import SquareIce.RaySpinka.Coupling.ActualFiniteHistoryLaw
import SquareIce.RaySpinka.Estimates.SourceScaleChoice

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! Initial even domains for the finite Ray--Spinka exploration. The complete
ordered boundary is distinct from the unordered repeatedCircuit list. -/

open scoped ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open SquareIce SquareIce.RaySpinka SquareIce.InfiniteVolume
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.DiamondConnectivity
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open LoopGeometry
open SquareIce.TorusLimit.DKKLMAuxiliary.SmallScaleWitnesses
  (diagPoint diagSegment mem_diagSegment diamond_natAbs_sum diamond_forall_even
    diamond_isChain diamond_head_getLast diamond_dropLast_nodup diamond_length)

noncomputable section

abbrev sourceDiamondCircuit (n : ℕ) : List Lattice :=
  SquareIce.TorusLimit.DKKLMAuxiliary.SmallScaleWitnesses.diamond n

/-- Every Manhattan boundary vertex occurs in the ordered diagonal cycle. -/
theorem mem_sourceDiamondCircuit_iff {n : ℕ} {z : Lattice} :
    z ∈ sourceDiamondCircuit n ↔ latticeRadius z = n := by
  constructor
  · exact diamond_natAbs_sum
  · intro hz
    rcases z with ⟨x, y⟩
    change x.natAbs + y.natAbs = n at hz
    have hzZ : (x.natAbs : ℤ) + (y.natAbs : ℤ) = (n : ℤ) := by
      exact_mod_cast hz
    simp only [Int.natCast_natAbs] at hzZ
    change (x,y) ∈ SquareIce.TorusLimit.DKKLMAuxiliary.SmallScaleWitnesses.diamond n
    rw [SquareIce.TorusLimit.DKKLMAuxiliary.SmallScaleWitnesses.mem_diamond]
    by_cases hxp : 0 < x
    · by_cases hyp : 0 ≤ y
      · rw [abs_of_pos hxp, abs_of_nonneg hyp] at hzZ
        apply Or.inl
        apply mem_diagSegment.mpr
        refine ⟨y.natAbs, by omega, ?_⟩
        apply Prod.ext <;>
          simp [diagPoint, abs_of_nonneg hyp] ; omega
      · have hy : y < 0 := by omega
        rw [abs_of_pos hxp, abs_of_neg hy] at hzZ
        apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
        apply mem_diagSegment.mpr
        refine ⟨x.natAbs, by omega, ?_⟩
        apply Prod.ext <;>
          simp [diagPoint, abs_of_pos hxp] ; omega
    · by_cases hyp : 0 < y
      · have hx : x ≤ 0 := by omega
        rw [abs_of_nonpos hx, abs_of_pos hyp] at hzZ
        apply Or.inr; apply Or.inl
        apply mem_diagSegment.mpr
        refine ⟨x.natAbs, by omega, ?_⟩
        apply Prod.ext <;>
          simp [diagPoint, abs_of_nonpos hx] ; omega
      · by_cases hxn : x < 0
        · have hy : y ≤ 0 := by omega
          rw [abs_of_neg hxn, abs_of_nonpos hy] at hzZ
          apply Or.inr; apply Or.inr; apply Or.inl
          apply mem_diagSegment.mpr
          refine ⟨y.natAbs, by omega, ?_⟩
          apply Prod.ext <;>
            simp [diagPoint, abs_of_nonpos hy] ; omega
        · by_cases hyn : y < 0
          · have hx : x = 0 := by omega
            subst x
            rw [abs_of_nonpos (by omega : (0 : ℤ) ≤ 0), abs_of_neg hyn] at hzZ
            apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
            apply mem_diagSegment.mpr
            refine ⟨(0 : ℤ).natAbs, by omega, ?_⟩
            apply Prod.ext
            · simp [diagPoint]
            · simp [diagPoint]; omega
          · right; right; right; right
            apply Prod.ext <;> simp <;> omega

@[simp] theorem mem_sourceDiamondCircuit_iff_repeated {n : ℕ} {z : Lattice} :
    z ∈ sourceDiamondCircuit n ↔ z ∈ repeatedCircuit n := by
  rw [mem_sourceDiamondCircuit_iff, mem_repeatedCircuit_iff]

/-- Replace only the enumeration of the previously certified complete
boundary. Its separating exterior and actual enclosed set are unchanged. -/
def sourceDiamondGeometry (n : ℕ) : LoopGeometry (0 : Lattice) where
  circuit := sourceDiamondCircuit n
  enclosed := diamond n
  exterior := (repeatedGeometry n).exterior
  target_mem := (repeatedGeometry n).target_mem
  circuit_subset := fun z hz => (repeatedGeometry n).circuit_subset z
    (mem_sourceDiamondCircuit_iff_repeated.mp hz)
  exterior_not_mem := (repeatedGeometry n).exterior_not_mem
  exterior_not_circuit := fun hz => (repeatedGeometry n).exterior_not_circuit
    (mem_sourceDiamondCircuit_iff_repeated.mp hz)
  separates z := by
    have hrel : AvoidingColoringStep (sourceDiamondCircuit n) =
        AvoidingColoringStep (repeatedCircuit n) := by
      funext a b
      simp only [AvoidingColoringStep, mem_sourceDiamondCircuit_iff_repeated]
    change z ∈ diamond n ↔ z ∈ sourceDiamondCircuit n ∨
      ¬ Relation.ReflTransGen (AvoidingColoringStep (sourceDiamondCircuit n)) z
        (repeatedGeometry n).exterior
    simp only [mem_sourceDiamondCircuit_iff_repeated, hrel]
    exact (repeatedGeometry n).separates z
  level := by intro z hz; simp
  circuit_ne := by
    apply List.ne_nil_of_mem (a := ((n : ℤ),0))
    rw [mem_sourceDiamondCircuit_iff]
    simp [latticeRadius]

/-- This is the actual closed simple even diagonal boundary, not merely
an unordered list or a separating set. -/
theorem sourceDiamond_simpleDiagonalLoop {n : ℕ} (hn : 0 < n) (he : Even n) :
    SimpleDiagonalLoop (sourceDiamondGeometry n) := by
  refine ⟨?_, ?_, diamond_head_getLast (by omega), diamond_dropLast_nodup n, ?_⟩
  · change (sourceDiamondCircuit n).Forall EvenVertex
    rw [List.forall_iff_forall_mem]
    intro z hz
    have hev := (List.forall_iff_forall_mem.mp (diamond_forall_even he)) z hz
    simpa only [EvenFace, EvenVertex] using hev
  · change (sourceDiamondCircuit n).IsChain DiagonalAdjacent
    exact List.IsChain.imp (fun _ _ h => h.1) (diamond_isChain (by omega : n ≠ 0) he)
  · change 5 ≤ (sourceDiamondCircuit n).length
    rw [diamond_length]
    omega

/-- The full internal boundary of the finite diamond is the circuit. -/
theorem sourceDiamond_initialBoundary {n : ℕ} (he : Even n) :
    InitialBoundaryCircuit (sourceDiamondGeometry n) := by
  constructor
  · intro z
    change z.1 ∈ sourceDiamondCircuit n ↔ z ∈ internalBoundary (diamond n)
    rw [mem_sourceDiamondCircuit_iff_repeated]
    constructor
    · intro hz
      obtain ⟨w, hzw, hrw⟩ := exists_adjacent_fromOrigin z.1
      have hw : w ∉ diamond n := by
        rw [mem_repeatedCircuit_iff] at hz
        rw [mem_diamond_iff_latticeRadius]
        omega
      exact FiniteHeight.boundary_of_adjacent_outside z.2 hw hzw
    · intro hz
      change (⟨z.1, z.2⟩ : diamond n) ∈ internalBoundary (diamond n) at hz
      rw [mem_internalBoundary] at hz
      rcases hz with h | h | h | h
      · exact mem_repeatedCircuit_of_inside_outside z.2 h (Or.inl rfl)
      · exact mem_repeatedCircuit_of_inside_outside z.2 h (Or.inr (Or.inr (Or.inl rfl)))
      · exact mem_repeatedCircuit_of_inside_outside z.2 h
          (Or.inr (Or.inl (by simp [west,east])))
      · exact mem_repeatedCircuit_of_inside_outside z.2 h
          (Or.inr (Or.inr (Or.inr (by simp [south,north]))))
  · intro z hz
    have hev := (List.forall_iff_forall_mem.mp (diamond_forall_even he)) z hz
    simpa only [EvenFace, EvenVertex] using hev

theorem sourceDiamond_finiteSimplyConnected (n : ℕ) :
    FiniteSimplyConnected (sourceDiamondGeometry n).enclosed :=
  ⟨diamond_vertexConnected n, diamond_complement_vertexConnected n⟩

theorem sourceDiamond_exteriorConnected (n : ℕ) :
    FiniteHeight.ExteriorConnected (diamond n) := by
  intro a b ha hb
  exact (diamond_complement_vertexConnected n).2 a (by simpa using ha) b (by simpa using hb)

/-- A closed square with corner radius 2r lies strictly inside the cycle
when 2r<n, and the whole finite domain lies in the square of radius n. -/
theorem sourceDiamond_strict_box {r n : ℕ} (hr : 2*r < n) :
    ∀ z ∈ vertexBox 0 r, z ∈ diamond n ∧ z ∉ sourceDiamondCircuit n := by
  intro z hz
  have hsub := (vertexBox_subset_diamond_iff r n).mpr hr.le
  have hsmall := (vertexBox_subset_diamond_iff r (n-1)).mpr (by omega)
  refine ⟨hsub hz, ?_⟩
  have h := mem_diamond_iff_latticeRadius.mp (hsmall hz)
  rw [mem_sourceDiamondCircuit_iff]
  omega

theorem diamond_subset_vertexBox (n : ℕ) : diamond n ⊆ vertexBox 0 n := by
  intro z hz
  have h := mem_diamond_iff_latticeRadius.mp hz
  simp only [latticeRadius] at h
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
  norm_num only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem strictColoringDomainInclusion_diamond {m n : ℕ} (h : m < n) :
    StrictColoringDomainInclusion (diamond m) (diamond n) := by
  refine ⟨diamond_mono h.le, ?_⟩
  intro z hz w hzw
  rw [mem_diamond_iff_latticeRadius] at hz ⊢
  rcases latticeRadius_adjacent hzw with h' | h' <;> omega

/-- Actual finite domains. The small one is fixed during the limit. -/
def sourceSmallDiamond (t : ℕ) : LoopGeometry (0 : Lattice) :=
  sourceDiamondGeometry (2*(t/8))

def sourceLargeDiamond (t j : ℕ) : LoopGeometry (0 : Lattice) :=
  sourceDiamondGeometry (2*(t+j+2))

theorem sourceSmallDiamond_admissible (t : ℕ) (ht : 16 ≤ t) :
    SimpleDiagonalLoop (sourceSmallDiamond t) ∧
    InitialBoundaryCircuit (sourceSmallDiamond t) ∧
    FiniteSimplyConnected (sourceSmallDiamond t).enclosed ∧
    (∀ z ∈ vertexBox 0 (t/16), z ∈ (sourceSmallDiamond t).enclosed ∧
      z ∉ (sourceSmallDiamond t).circuit) ∧
    (sourceSmallDiamond t).enclosed ⊆ vertexBox 0 (t/2) := by
  have he : Even (2*(t/8)) := ⟨t/8, by omega⟩
  refine ⟨sourceDiamond_simpleDiagonalLoop (by omega) he,
    sourceDiamond_initialBoundary he, sourceDiamond_finiteSimplyConnected _,
    sourceDiamond_strict_box (by omega), ?_⟩
  exact (diamond_subset_vertexBox _).trans
    (vertexBox_subset_vertexBox 0 (by omega))

theorem sourceLargeDiamond_admissible (t j : ℕ) :
    SimpleDiagonalLoop (sourceLargeDiamond t j) ∧
    InitialBoundaryCircuit (sourceLargeDiamond t j) ∧
    FiniteSimplyConnected (sourceLargeDiamond t j).enclosed ∧
    vertexBox 0 t ⊆ (sourceLargeDiamond t j).enclosed ∧
    StrictColoringDomainInclusion (sourceSmallDiamond t).enclosed
      (sourceLargeDiamond t j).enclosed := by
  have he : Even (2*(t+j+2)) := ⟨t+j+2, by omega⟩
  exact ⟨sourceDiamond_simpleDiagonalLoop (by omega) he,
    sourceDiamond_initialBoundary he, sourceDiamond_finiteSimplyConnected _,
    (vertexBox_subset_diamond_iff _ _).mpr (by omega),
    strictColoringDomainInclusion_diamond (by omega)⟩

/-- The actual larger finite source domains exhaust the plane. -/
theorem sourceLargeDiamond_exhausts (t : ℕ) (z : Lattice) :
    ∀ᶠ j in Filter.atTop, z ∈ (sourceLargeDiamond t j).enclosed := by
  apply Filter.eventually_atTop.mpr
  refine ⟨latticeRadius z, ?_⟩
  intro j hj
  change z ∈ diamond (2*(t+j+2))
  rw [mem_diamond_iff_latticeRadius]
  omega

/-- Use the actual dyadic parameters from the preceding batch inside a
strict initial boundary. No fictitious loop-enclosure premise is needed. -/
theorem exists_actualInitialScale (C₀ r t : ℕ) (hC : 1 ≤ C₀)
    (hr : 1 ≤ r) (ht : 128*(C₀*r) ≤ t) :
    ∃ q L : ℕ, C₀*(r+1) ≤ 2^q ∧
      (∀ z ∈ vertexBox 0 (2^(q+L)), z ∈ (sourceSmallDiamond t).enclosed ∧
        z ∉ (sourceSmallDiamond t).circuit) ∧
      t ≤ 128*(C₀*r)*2^L := by
  obtain ⟨q,L,hq,hs,htop⟩ := exists_sourceScaleParameters C₀ r t hC hr ht
  have ha : 1 ≤ C₀*r := by
    simpa using Nat.mul_le_mul hC hr
  have ht' : 16 ≤ t := by omega
  refine ⟨q,L,hq,?_,htop⟩
  intro z hz
  exact (sourceSmallDiamond_admissible t ht').2.2.2.1 z
    (vertexBox_subset_vertexBox 0 hs hz)

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
