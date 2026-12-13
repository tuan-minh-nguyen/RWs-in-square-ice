import SquareIce.SixVertex.Bethe.SpectralLog
import SquareIce.SixVertex.Bethe.Quadratic

set_option autoImplicit false
set_option warningAsError true

/-!
# Finite-width quadratic free-energy comparison at square ice

We compare the dominant row eigenvalue at half filling with every feasible
even sector. The error is explicit and tends to zero as the width increases.
The roots, continuum density, eigenvectors, positivity and eigenvalue
identification are proved in the imported modules; none is assumed.
Source: arXiv:2012.11675v2, (14), (22), and the quadratic comparison (58), (60).
-/

open MeasureTheory Real Set
open SquareIce.Environment.Torus.SixVertexRowTrace

namespace SquareIce.SixVertexBethe
noncomputable section

theorem iceBethe_spectral_freeEnergy_quadratic {N k n : ℕ} (hN : 0 < N)
    (hhalf : 2*k = N) (hkeven : Even k) (hneven : Even n) (hnN : 2*n ≤ N) :
    letI : Nonempty (RowSector N k) := rowSector_nonempty (by omega)
    letI : Nonempty (RowSector N n) := rowSector_nonempty (by omega)
    let d := (Real.log (sectorSpectralRadius N k 1) - Real.log (sectorSpectralRadius N n 1))/(N : ℝ);
    -(2*iceBetheLogIntegralError N) ≤ d ∧
      d ≤ iceBetheQuadraticConstant*(1/2-(n : ℝ)/N)^2 + 2*iceBetheLogIntegralError N := by
  let : Nonempty (RowSector N k) := rowSector_nonempty (by omega)
  let : Nonempty (RowSector N n) := rowSector_nonempty (by omega)
  obtain ⟨y,hy⟩ := exists_iceBetheRoots hN hhalf.le
  obtain ⟨x,s,hx,hshape,hm,hbound⟩ := exists_iceBetheRoots_log_integral hN hnN
  have hbase : |(∑ i,iceBetheLogWeight (y i))/(N : ℝ)-iceBetheContinuumFreeEnergy univ| ≤
      iceBetheLogIntegralError N := by
    simpa only [iceBetheContinuumFreeEnergy,Measure.restrict_univ] using
      iceBetheRoots_log_integral_univ hN hhalf hy
  have hcomp : 0 ≤ iceBetheContinuumFreeEnergy univ-iceBetheContinuumFreeEnergy s ∧
      iceBetheContinuumFreeEnergy univ-iceBetheContinuumFreeEnergy s ≤
        iceBetheQuadraticConstant*(1/2-(n : ℝ)/N)^2 := by
    refine ⟨sub_nonneg.mpr (iceBetheContinuumFreeEnergy_le_univ s),?_⟩
    rcases hshape with rfl | ⟨q,hq,rfl⟩
    · simpa only [sub_self] using mul_nonneg iceBetheQuadraticConstant_pos.le (sq_nonneg (1/2-(n : ℝ)/N))
    · have hh := (iceBethe_continuum_freeEnergy_quadratic_all hq).2
      rwa [hm] at hh
  change -(2*iceBetheLogIntegralError N) ≤ _ ∧ _ ≤ _
  rw [iceBetheRoots_log_spectralRadius hN hhalf.le hkeven hy,
    iceBetheRoots_log_spectralRadius hN hnN hneven hx]
  have heq : ((Real.log 2+∑ i,iceBetheLogWeight (y i))-
      (Real.log 2+∑ i,iceBetheLogWeight (x i)))/(N : ℝ) =
      (∑ i,iceBetheLogWeight (y i))/(N : ℝ)-(∑ i,iceBetheLogWeight (x i))/(N : ℝ) := by ring
  rw [heq]
  change |(∑ i,iceBetheLogWeight (x i))/(N : ℝ)-iceBetheContinuumFreeEnergy s| ≤ _ at hbound
  constructor <;> linarith [(abs_le.mp hbase).1,(abs_le.mp hbase).2,
    (abs_le.mp hbound).1,(abs_le.mp hbound).2,hcomp.1,hcomp.2]

theorem iceBethe_spectral_freeEnergy_quadratic_all {N k n : ℕ} (hN : 0 < N)
    (hhalf : 2*k = N) (hkeven : Even k) (hneven : Even n) (hn : n ≤ N) :
    letI : Nonempty (RowSector N k) := rowSector_nonempty (by omega)
    letI : Nonempty (RowSector N n) := rowSector_nonempty hn
    let d := (Real.log (sectorSpectralRadius N k 1) - Real.log (sectorSpectralRadius N n 1))/(N : ℝ);
    -(2*iceBetheLogIntegralError N) ≤ d ∧
      d ≤ iceBetheQuadraticConstant*(1/2-(n : ℝ)/N)^2 + 2*iceBetheLogIntegralError N := by
  let : Nonempty (RowSector N k) := rowSector_nonempty (by omega)
  let : Nonempty (RowSector N n) := rowSector_nonempty hn
  by_cases hlow : 2*n ≤ N
  · exact iceBethe_spectral_freeEnergy_quadratic hN hhalf hkeven hneven hlow
  · let : Nonempty (RowSector N (N-n)) := rowSector_nonempty (Nat.sub_le N n)
    have hevenN : Even N := ⟨k,by omega⟩
    have heven : Even (N-n) := (Nat.even_sub hn).mpr ⟨fun _ => hneven,fun _ => hevenN⟩
    have hbound := iceBethe_spectral_freeEnergy_quadratic hN hhalf hkeven heven (by omega : 2*(N-n) ≤ N)
    have hsq : (1/2-((N-n : ℕ):ℝ)/N)^2 = (1/2-(n : ℝ)/N)^2 := by
      rw [Nat.cast_sub hn]
      have hNr : (N : ℝ) ≠ 0 := by positivity
      field_simp [hNr]
      ring
    rw [sectorSpectralRadius_one_compl hn,hsq] at hbound
    exact hbound

end
end SquareIce.SixVertexBethe
