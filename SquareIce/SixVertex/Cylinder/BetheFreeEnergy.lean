import SquareIce.SixVertex.Cylinder.RootedLevels
import SquareIce.SixVertex.Bethe.FreeEnergy

set_option autoImplicit false
set_option warningAsError true

/-!
# Cylinder partition and two-level crossing bounds at square ice

We combine the proved quadratic spectral estimate with the cylinder partition
limits and strip-reversal count. The two-level event is exactly
`CylinderHalfEdge.HasSeparatedVerticalLevels`: two vertical height crossings
whose height values differ by `L`. We prove a positive exponential lower bound
for its probability under the uniform balanced cylinder law. Using the proved
rotation bijection, we also bound the probability that the lower crossing
starts at the bottom face in column zero.

Source: Duminil-Copin, Karrila, Manolescu and Oulamara,
DOI 10.4171/JEMS/1436, Section 4.1 and Lemma 4.2.
-/

open Real Filter
open SquareIce.SixVertexBethe
open scoped Topology

namespace SquareIce.Environment.Torus.SixVertexRowTrace
open CylinderHalfEdge
noncomputable section

private theorem cylinder_one_pos {N n : ℕ} (hN : 0 < N)
    [Nonempty (RowSector N n)] (m : ℕ) : 0 < cylinderSectorPartition 1 N m n := by
  have hr : 0 < sectorSpectralRadius N n 1 := lt_of_lt_of_le (by norm_num)
    (sectorPartition_bounds hN 1 zero_le_one 0).1
  exact (mul_pos (div_pos (by norm_num) hr) (pow_pos hr m)).trans_le
    (cylinderSectorPartition_bounds hN 1 zero_le_one m).1

theorem cylinderSectorPartition_bethe_lower {N k n : ℕ} (hN : 0 < N)
    (hhalf : 2*k = N) (hkeven : Even k) (hneven : Even n) (hnN : n ≤ N)
    {ε : ℝ} (hε : 0 < ε) :
    letI : Nonempty (RowSector N k) := rowSector_nonempty (by omega)
    letI : Nonempty (RowSector N n) := rowSector_nonempty (by omega)
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      Real.exp (-(iceBetheQuadraticConstant*(1/2-(n : ℝ)/N)^2+
        2*iceBetheLogIntegralError N+ε)*(N : ℝ)*((m : ℝ)+1)) ≤
      cylinderSectorPartition 1 N m n / cylinderSectorPartition 1 N m k := by
  let : Nonempty (RowSector N k) := rowSector_nonempty (by omega)
  let : Nonempty (RowSector N n) := rowSector_nonempty (by omega)
  let A := iceBetheQuadraticConstant*(1/2-(n : ℝ)/N)^2+2*iceBetheLogIntegralError N
  let d := (Real.log (sectorSpectralRadius N k 1)-Real.log (sectorSpectralRadius N n 1))/(N : ℝ)
  have hlim := tendsto_cylinderSectorPartition_log_ratio (k := k) (j := n) hN 1 zero_le_one
  have hb : d ≤ A := (iceBethe_spectral_freeEnergy_quadratic_all hN hhalf hkeven hneven hnN).2
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const (lt_add_of_pos_right d hε))
  refine ⟨M,fun m hm => ?_⟩
  have hpos : 0 < (N : ℝ)*((m : ℝ)+1) := by positivity
  have hb' : d+ε ≤ A+ε := by linarith only [hb]
  have hlog := (div_le_iff₀ hpos).mp ((hM m hm).le.trans hb')
  rw [Real.log_div (cylinder_one_pos hN m).ne' (cylinder_one_pos hN m).ne'] at hlog
  rw [←Real.exp_log (div_pos (cylinder_one_pos (n := n) hN m) (cylinder_one_pos (n := k) hN m))]
  apply Real.exp_le_exp.mpr
  rw [Real.log_div (cylinder_one_pos hN m).ne' (cylinder_one_pos hN m).ne']
  change -(A+ε)*(N : ℝ)*((m : ℝ)+1) ≤ _
  nlinarith only [hlog]

theorem eventually_cylinder_level_bethe_lower {N L : ℕ} (hwidth : 4 ∣ N+1)
    (hL : 0 < L) (hLeven : Even L) (hLwidth : 2*L ≤ N+1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      Real.exp (-(iceBetheQuadraticConstant*((L : ℝ)/((N+1 : ℕ):ℝ))^2 +
        2*iceBetheLogIntegralError (N+1) + 2*Real.log 2/(L : ℝ) + ε)*
        ((N+1 : ℕ):ℝ)*((m : ℝ)+2)) ≤
      (Nat.card {η : CylinderSectorConfig (N+1) (m+1) ((N+1)/2) //
        η.IceRule ∧ HasSeparatedVerticalLevels η L} : ℝ) /
        cylinderSectorPartition 1 (N+1) (m+1) ((N+1)/2) := by
  have hhalf : 2*((N+1)/2) = N+1 := by obtain ⟨t,ht⟩ := hwidth; omega
  have heven : Even ((N+1)/2) := by
    obtain ⟨t,ht⟩ := hwidth
    exact ⟨t,by omega⟩
  let k := (N+1)/2+L
  have hk : k ≤ N+1 := by dsimp [k]; omega
  have hkeven : Even k := heven.add hLeven
  have hflux : (2*k : ℤ)-(N+1 : ℕ) = 2*L := by dsimp [k]; omega
  let : Nonempty (RowSector (N+1) k) := rowSector_nonempty hk
  let : Nonempty (RowSector (N+1) ((N+1)/2)) := rowSector_nonempty (Nat.div_le_self _ _)
  let A := iceBetheQuadraticConstant*((L : ℝ)/((N+1 : ℕ):ℝ))^2+2*iceBetheLogIntegralError (N+1)
  let d := (Real.log (sectorSpectralRadius (N+1) k 1)-
    Real.log (sectorSpectralRadius (N+1) ((N+1)/2) 1))/((N+1 : ℕ):ℝ)
  let P (m : ℕ) := (Nat.card {η : CylinderSectorConfig (N+1) (m+1) ((N+1)/2) //
    η.IceRule ∧ HasSeparatedVerticalLevels η L} : ℝ) /
      cylinderSectorPartition 1 (N+1) (m+1) ((N+1)/2)
  have hsq : (1/2-(k : ℝ)/((N+1 : ℕ):ℝ))^2 = ((L : ℝ)/((N+1 : ℕ):ℝ))^2 := by
    have hnat : 2*k = N+1+2*L := by dsimp [k]; omega
    have hrel : (2 : ℝ)*k = ((N+1 : ℕ):ℝ)+2*(L : ℝ) := by exact_mod_cast hnat
    have hNr : ((N+1 : ℕ):ℝ) ≠ 0 := by positivity
    have hh : 1/2-(k : ℝ)/((N+1 : ℕ):ℝ) = -((L : ℝ)/((N+1 : ℕ):ℝ)) := by
      field_simp [hNr]
      linarith only [hrel]
    rw [hh,neg_sq]
  have hcost := (iceBethe_spectral_freeEnergy_quadratic_all
    (Nat.succ_pos N) hhalf heven hkeven hk).2
  rw [hsq] at hcost
  have hgap : -A ≤ d := by
    dsimp only [d]
    rw [sub_div] at hcost ⊢
    linarith only [hcost]
  have hP (m : ℕ) : 0 < P m := by
    let B := 2*(m+2)*(N+1)/L
    let mult := (N+1)^2*(B+1)^2*2^B
    have hmult : 0 < (mult : ℝ) := by dsimp [mult]; positivity
    have hzero := cylinder_one_pos (n := (N+1)/2) (Nat.succ_pos N) (m+1)
    have hother := cylinder_one_pos (n := k) (Nat.succ_pos N) (m+1)
    have hh := cylinder_level_probability_lower (N := N) (m := m) hL hflux
    change cylinderSectorPartition 1 (N+1) (m+1) k /
      ((mult : ℝ)*cylinderSectorPartition 1 (N+1) (m+1) ((N+1)/2)) ≤ P m at hh
    exact (div_pos hother (mul_pos hmult hzero)).trans_le hh
  have hprob := eventually_cylinder_level_log_lower (N := N) hL hflux hε
  filter_upwards [hprob] with m hm
  have hlog : -(A+2*Real.log 2/(L : ℝ)+ε) ≤
      Real.log (P m)/(((N+1 : ℕ):ℝ)*((m : ℝ)+2)) := by
    change d-2*Real.log 2/(L : ℝ)-ε ≤ Real.log (P m)/
      (((N+1 : ℕ):ℝ)*((m : ℝ)+2)) at hm
    linarith only [hm,hgap]
  have hden : 0 < ((N+1 : ℕ):ℝ)*((m : ℝ)+2) := by positivity
  have hmul := (le_div_iff₀ hden).mp hlog
  change Real.exp (-(A+2*Real.log 2/(L : ℝ)+ε)*((N+1 : ℕ):ℝ)*((m : ℝ)+2)) ≤ P m
  rw [←Real.exp_log (hP m)]
  apply Real.exp_le_exp.mpr
  nlinarith only [hmul]

theorem eventually_rooted_cylinder_level_bethe_lower {N L : ℕ} (hwidth : 4 ∣ N+1)
    (hL : 0 < L) (hLeven : Even L) (hLwidth : 2*L ≤ N+1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      Real.exp (-(iceBetheQuadraticConstant*((L : ℝ)/((N+1 : ℕ):ℝ))^2 +
        2*iceBetheLogIntegralError (N+1) + 2*Real.log 2/(L : ℝ) + ε)*
        ((N+1 : ℕ):ℝ)*((m : ℝ)+2))/((N+1 : ℕ):ℝ) ≤
      (Nat.card {ω : CylinderSectorConfig (N+1) (m+1) ((N+1)/2) //
        ω.IceRule ∧ HasRootedSeparatedVerticalLevels ω.heightFunction L} : ℝ) /
        cylinderSectorPartition 1 (N+1) (m+1) ((N+1)/2) := by
  have hhalf : 2*((N+1)/2)=N+1 := by obtain ⟨t,ht⟩ := hwidth;omega
  have hW : (0 : ℝ) < ((N+1 : ℕ):ℝ) := by positivity
  have hZ (m : ℕ) : 0 ≤ cylinderSectorPartition 1 (N+1) (m+1) ((N+1)/2) := by
    rw [cylinderSectorPartition_one]
    positivity
  filter_upwards [eventually_cylinder_level_bethe_lower hwidth hL hLeven hLwidth hε] with m hm
  have hc := card_cylinder_rooted_levels_lower (m := m) hhalf L
  have hcr : (Nat.card {ω : CylinderSectorConfig (N+1) (m+1) ((N+1)/2) //
        ω.IceRule ∧ HasSeparatedVerticalLevels ω L} : ℝ) ≤
      ((N+1 : ℕ):ℝ)*(Nat.card {ω : CylinderSectorConfig (N+1) (m+1) ((N+1)/2) //
        ω.IceRule ∧ HasRootedSeparatedVerticalLevels ω.heightFunction L} : ℝ) := by exact_mod_cast hc
  have hd := div_le_div_of_nonneg_right hcr (hZ m)
  have hh := hm.trans hd
  apply (div_le_iff₀ hW).mpr
  convert hh using 1
  ring

end
end SquareIce.Environment.Torus.SixVertexRowTrace
