import SquareIce.SixVertexCylinderBetheFreeEnergy
import SquareIce.SixVertexBetheFreeEnergy
import SquareIce.SixVertexBetheQuadratic
import SquareIce.SixVertexBetheFiniteRoots
import SquareIce.SixVertexBetheLogIntegral

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set
open scoped ENNReal BigOperators
open SquareIce.SixVertexBethe
open SquareIce.Environment.Torus.SixVertexRowTrace
open SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge

example : (∫⁻ x, iceBetheDensity univ x) = ENNReal.ofReal (1 / 2) :=
  lintegral_iceBetheDensity_univ

example (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ x in sᶜ, iceBetheDensity s x).toReal = (2 / 3) * (1 / 2 - iceBetheMass s) :=
  iceBetheDensity_compl_mass_eq hs

example (m : ℝ) (hm : 0 ≤ m) (hm' : m < 1 / 2) :
    ∃! q : ℝ, 0 ≤ q ∧ iceBetheMass (Icc (-q) q) = m :=
  existsUnique_iceBetheMass_Icc_eq hm hm'


example : (∫ x : ℝ, iceBetheWeight x * Real.exp ((3 / 2) * x)) = 1 :=
  integral_iceBetheWeight_mul_exp

example : Integrable (fun x : ℝ => Real.exp ((3 / 2) * |x|) *
    ((1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2))) :=
  integrable_exp_mul_iceBethe_logWeight


example (q : ℝ) (hq : 1 ≤ q) :
    let ℒ (x : ℝ) := (1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2)
    let s := Icc (-q) q
    let δ := 1 / 2 - iceBetheMass s
    let I := ∫ x : ℝ, Real.exp ((3 / 2) * |x|) * ℒ x
    let Δ := (∫ x : ℝ, (iceBetheDensity univ x).toReal * ℒ x) -
      ∫ x in s, (iceBetheDensity s x).toReal * ℒ x
    0 ≤ Δ ∧ Δ ≤ (216 / 7 + (3 / 2) * I) * δ ^ 2 :=
  iceBethe_continuum_freeEnergy_quadratic hq

example {N n : ℕ} (hN : 0 < N) (hnN : 2 * n ≤ N) :
    ∃! x : Fin n → ℝ,
      (∀ i, iceBethePhase (x i) + (∑ j, iceBethePhase (x i - x j)) / (N : ℝ) =
        ((i : ℝ) - ((n : ℝ) - 1) / 2) / (N : ℝ)) ∧
      StrictMono x ∧ ∀ i, x i.rev = -x i :=
  existsUnique_symmetric_strictMono_iceBetheRoots hN hnN

example {N n : ℕ} (hN : 0 < N) (hnN : 2 * n ≤ N) :
    ∃ (x : Fin n → ℝ) (s : Set ℝ),
      (∀ i, iceBethePhase (x i) + (∑ j, iceBethePhase (x i - x j)) / (N : ℝ) =
        ((i : ℝ) - ((n : ℝ) - 1) / 2) / (N : ℝ)) ∧
      (s = univ ∨ ∃ q : ℝ, 0 ≤ q ∧ s = Icc (-q) q) ∧
      iceBetheMass s = (n : ℝ) / N ∧
      ∀ t, |iceBetheEmpiricalCDF N x t -
        (∫ y in s ∩ Iic t, (iceBetheDensity s y).toReal)| ≤ 3 / (4 * (N : ℝ)) := by
  obtain ⟨x,s,hx,hshape,hm,hbound⟩ := exists_iceBetheRoots_quantitative_condensation hN hnN
  have hs : MeasurableSet s := by
    rcases hshape with rfl | ⟨q,_,rfl⟩
    · exact MeasurableSet.univ
    · exact measurableSet_Icc
  refine ⟨x,s,hx,hshape,hm,fun t => ?_⟩
  rw [← iceBetheMeasure_real hs measurableSet_Iic]
  exact hbound t

example {N n : ℕ} (hN : 0 < N) {x : Fin n → ℝ}
    (hx : IceBetheRoots N n x) {i j : Fin n} (hij : i ≤ j) :
    ((j : ℝ) - (i : ℝ)) / ((N : ℝ) + n) ≤ x j - x i :=
  iceBetheRoots_separation hN hx hij

example {N n : ℕ} (hN : 0 < N) {x : Fin n → ℝ}
    (hx : IceBetheRoots N n x) (hn : Even n) (i : Fin n) :
    x i ≠ 0 ∧ 1 / (2 * ((N : ℝ) + n)) ≤ |x i| ∧
      (1 / 2) * Real.log (1 + (3 / 4) / Real.sinh (x i) ^ 2) ≤
        Real.log (2 * ((N : ℝ) + n)) := by
  have hi := iceBetheRoots_ne_zero_of_even hN hx hn i
  exact ⟨hi,iceBetheRoots_abs_ge hN hx i hi,iceBetheRoots_logWeight_le hN hx i⟩

example {N n : ℕ} (hN : 0 < N) (hnN : 2 * n ≤ N) :
    ∃ (x : Fin n → ℝ) (s : Set ℝ),
      (∀ i, iceBethePhase (x i) + (∑ j, iceBethePhase (x i - x j)) / (N : ℝ) =
        ((i : ℝ) - ((n : ℝ) - 1) / 2) / (N : ℝ)) ∧
      (s = univ ∨ ∃ q : ℝ, 0 ≤ q ∧ s = Icc (-q) q) ∧
      iceBetheMass s = (n : ℝ) / N ∧
      |(∑ i, (1 / 2) * Real.log (1 + (3 / 4) / Real.sinh (x i) ^ 2)) / (N : ℝ) -
        (∫ y in s, (iceBetheDensity s y).toReal *
          ((1 / 2) * Real.log (1 + (3 / 4) / Real.sinh y ^ 2)))| ≤
        (3 / 2) * (∫ y in Ioo (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ))),
          (1 / 2) * Real.log (1 + (3 / 4) / Real.sinh y ^ 2)) +
        (5 / (2 * (N : ℝ))) * Real.log (6 * (N : ℝ)) := by
  exact exists_iceBetheRoots_log_integral hN hnN

example {N n : ℕ → ℕ} (hN : ∀ k, 0 < N k) (hnN : ∀ k, 2 * n k ≤ N k)
    (hlim : Filter.Tendsto N Filter.atTop Filter.atTop) :
    ∃ (x : ∀ k, Fin (n k) → ℝ) (s : ℕ → Set ℝ),
      (∀ k, IceBetheRoots (N k) (n k) (x k) ∧
        (s k = univ ∨ ∃ q : ℝ, 0 ≤ q ∧ s k = Icc (-q) q) ∧
        iceBetheMass (s k) = (n k : ℝ) / N k) ∧
      Filter.Tendsto (fun k => (∑ i, iceBetheLogWeight (x k i)) / (N k : ℝ) -
        (∫ y in s k, (iceBetheDensity (s k) y).toReal * iceBetheLogWeight y))
        Filter.atTop (nhds 0) :=
  exists_iceBetheRoots_logarithmic_limit hN hnN hlim

example {N k n : ℕ} (hN : 0 < N) (hhalf : 2*k = N)
    (hkeven : Even k) (hneven : Even n) (hnN : n ≤ N) :
    letI : Nonempty (SquareIce.Environment.Torus.SixVertexRowTrace.RowSector N k) :=
      SquareIce.Environment.Torus.SixVertexRowTrace.rowSector_nonempty (by omega)
    letI : Nonempty (SquareIce.Environment.Torus.SixVertexRowTrace.RowSector N n) :=
      SquareIce.Environment.Torus.SixVertexRowTrace.rowSector_nonempty (by omega)
    let d := (Real.log (SquareIce.Environment.Torus.SixVertexRowTrace.sectorSpectralRadius N k 1) -
      Real.log (SquareIce.Environment.Torus.SixVertexRowTrace.sectorSpectralRadius N n 1))/(N : ℝ);
    -(2*iceBetheLogIntegralError N) ≤ d ∧
      d ≤ iceBetheQuadraticConstant*(1/2-(n : ℝ)/N)^2 + 2*iceBetheLogIntegralError N :=
  iceBethe_spectral_freeEnergy_quadratic_all hN hhalf hkeven hneven hnN

example {N n : ℕ} (hN : 0 < N) (hnN : 2*n ≤ N) (heven : Even n) :
    letI : Nonempty (SquareIce.Environment.Torus.SixVertexRowTrace.RowSector N n) :=
      SquareIce.Environment.Torus.SixVertexRowTrace.rowSector_nonempty (by omega)
    ∃ (x : Fin n → ℝ) (s : Set ℝ),
      (∀ i, iceBethePhase (x i) + (∑ j, iceBethePhase (x i-x j))/(N : ℝ) =
        ((i : ℝ)-((n : ℝ)-1)/2)/(N : ℝ)) ∧
      (s = univ ∨ ∃ q : ℝ, 0 ≤ q ∧ s = Icc (-q) q) ∧
      iceBetheMass s = (n : ℝ)/N ∧
      |Real.log (SquareIce.Environment.Torus.SixVertexRowTrace.sectorSpectralRadius N n 1)/(N : ℝ) -
        Real.log 2/(N : ℝ) -
        (∫ y in s, (iceBetheDensity s y).toReal *
          ((1/2)*Real.log (1+(3/4)/Real.sinh y^2)))| ≤ iceBetheLogIntegralError N :=
  exists_iceBetheRoots_spectral_logIntegral hN hnN heven

example {N k n : ℕ} (hN : 0 < N) (hhalf : 2*k = N)
    (hkeven : Even k) (hneven : Even n) (hnN : n ≤ N) {ε : ℝ} (hε : 0 < ε) :
    letI : Nonempty (RowSector N k) := rowSector_nonempty (by omega)
    letI : Nonempty (RowSector N n) := rowSector_nonempty (by omega)
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      Real.exp (-(iceBetheQuadraticConstant*(1/2-(n : ℝ)/N)^2+
        2*iceBetheLogIntegralError N+ε)*(N : ℝ)*((m : ℝ)+1)) ≤
      cylinderSectorPartition 1 N m n / cylinderSectorPartition 1 N m k :=
  cylinderSectorPartition_bethe_lower hN hhalf hkeven hneven hnN hε

example {N L : ℕ} (hwidth : 4 ∣ N+1) (hL : 0 < L) (hLeven : Even L)
    (hLwidth : 2*L ≤ N+1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      Real.exp (-(iceBetheQuadraticConstant*((L : ℝ)/((N+1 : ℕ):ℝ))^2 +
        2*iceBetheLogIntegralError (N+1) + 2*Real.log 2/(L : ℝ) + ε)*
        ((N+1 : ℕ):ℝ)*((m : ℝ)+2)) ≤
      (Nat.card {η : CylinderSectorConfig (N+1) (m+1) ((N+1)/2) //
        η.IceRule ∧ HasSeparatedVerticalLevels η L} : ℝ) /
        cylinderSectorPartition 1 (N+1) (m+1) ((N+1)/2) :=
  eventually_cylinder_level_bethe_lower hwidth hL hLeven hLwidth hε

example {N L : ℕ} (hwidth : 4 ∣ N+1) (hL : 0 < L) (hLeven : Even L)
    (hLwidth : 2*L ≤ N+1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      Real.exp (-(iceBetheQuadraticConstant*((L : ℝ)/((N+1 : ℕ):ℝ))^2 +
        2*iceBetheLogIntegralError (N+1) + 2*Real.log 2/(L : ℝ) + ε)*
        ((N+1 : ℕ):ℝ)*((m : ℝ)+2))/((N+1 : ℕ):ℝ) ≤
      (Nat.card {ω : CylinderSectorConfig (N+1) (m+1) ((N+1)/2) //
        ω.IceRule ∧ HasRootedSeparatedVerticalLevels ω.heightFunction L} : ℝ) /
        cylinderSectorPartition 1 (N+1) (m+1) ((N+1)/2) :=
  eventually_rooted_cylinder_level_bethe_lower hwidth hL hLeven hLwidth hε

#print axioms SquareIce.SixVertexBethe.iceBetheDrive_le_mul_of_abs_sub_le_one
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_le_mul_of_abs_sub_le_one
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_univ_le_of_mem_compl_Icc
#print axioms SquareIce.SixVertexBethe.convolution_indicator_apply
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_le_add_sdiff
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_univ_le_add_compl
#print axioms SquareIce.SixVertexBethe.integrable_iceBetheWeight_mul_cosh
#print axioms SquareIce.SixVertexBethe.integral_iceBetheWeight_mul_cosh
#print axioms SquareIce.SixVertexBethe.integrable_iceBetheWeight_mul_exp
#print axioms SquareIce.SixVertexBethe.integral_iceBetheWeight_mul_exp
#print axioms SquareIce.SixVertexBethe.iceBetheDrive
#print axioms SquareIce.SixVertexBethe.measurable_iceBetheDrive
#print axioms SquareIce.SixVertexBethe.iceBetheDrive_neg
#print axioms SquareIce.SixVertexBethe.lintegral_iceBetheDrive
#print axioms SquareIce.SixVertexBethe.iceBetheDrive_le_one
#print axioms SquareIce.SixVertexBethe.iceBetheOperator
#print axioms SquareIce.SixVertexBethe.measurable_iceBetheOperator
#print axioms SquareIce.SixVertexBethe.iceBetheOperator_mono
#print axioms SquareIce.SixVertexBethe.iceBetheOperator_univ
#print axioms SquareIce.SixVertexBethe.iceBetheTerm
#print axioms SquareIce.SixVertexBethe.measurable_iceBetheTerm
#print axioms SquareIce.SixVertexBethe.iceBetheDensity
#print axioms SquareIce.SixVertexBethe.measurable_iceBetheDensity
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_eq
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_mono
#print axioms SquareIce.SixVertexBethe.iceBetheDrive_le_density
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_le
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_ne_top
#print axioms SquareIce.SixVertexBethe.lintegral_iceBetheDensity_univ
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_le_of_supersolution
#print axioms SquareIce.SixVertexBethe.lintegral_iceBetheConvolution
#print axioms SquareIce.SixVertexBethe.setLIntegral_iceBetheDensity_ne_top
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_univ_exponential_upper
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_univ_exponential_lower
#print axioms SquareIce.SixVertexBethe.iceBetheWeight_add_bounds
#print axioms SquareIce.SixVertexBethe.integrableOn_iceBethe_exponential_defect
#print axioms SquareIce.SixVertexBethe.integral_iceBethe_exponential_defect
#print axioms SquareIce.SixVertexBethe.iceBetheExponentialDefect
#print axioms SquareIce.SixVertexBethe.integrableOn_iceBetheExponentialDefect
#print axioms SquareIce.SixVertexBethe.iceBetheExponentialDefect_bounds
#print axioms SquareIce.SixVertexBethe.integrable_iceBetheWeight_mul_exp_abs
#print axioms SquareIce.SixVertexBethe.integral_iceBetheWeight_mul_exp_abs
#print axioms SquareIce.SixVertexBethe.intervalIntegrable_iceBethe_logWeight
#print axioms SquareIce.SixVertexBethe.integrable_iceBethe_logWeight
#print axioms SquareIce.SixVertexBethe.integrable_iceBetheDensity_mul_logWeight
#print axioms SquareIce.SixVertexBethe.integrable_exp_mul_iceBethe_logWeight
#print axioms SquareIce.SixVertexBethe.iceBethe_logWeight_le_exp
#print axioms SquareIce.SixVertexBethe.iceBetheMass
#print axioms SquareIce.SixVertexBethe.iceBetheMass_univ
#print axioms SquareIce.SixVertexBethe.iceBetheMass_mono
#print axioms SquareIce.SixVertexBethe.continuous_iceBetheMass_Icc
#print axioms SquareIce.SixVertexBethe.iceBetheMass_Icc_lt_half
#print axioms SquareIce.SixVertexBethe.exists_iceBetheMass_Icc_eq
#print axioms SquareIce.SixVertexBethe.lintegral_iceBetheOperator
#print axioms SquareIce.SixVertexBethe.lintegral_iceBetheDensity
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_compl_mass_eq
#print axioms SquareIce.SixVertexBethe.strictMonoOn_iceBetheMass_Icc
#print axioms SquareIce.SixVertexBethe.existsUnique_iceBetheMass_Icc_eq
#print axioms SquareIce.SixVertexBethe.iceBethe_continuum_freeEnergy_quadratic
#print axioms SquareIce.SixVertexBethe.integrable_iceBetheDensity_toReal
#print axioms SquareIce.SixVertexBethe.integral_iceBetheDensity_toReal
#print axioms SquareIce.SixVertexBethe.iceBetheMass_Icc_deficit_ge_exp
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_univ_le_add_tail_exp
#print axioms SquareIce.SixVertexBethe.iceBetheWeight
#print axioms SquareIce.SixVertexBethe.iceBetheWeight_pos
#print axioms SquareIce.SixVertexBethe.iceBetheWeight_neg
#print axioms SquareIce.SixVertexBethe.continuous_iceBetheWeight
#print axioms SquareIce.SixVertexBethe.integrable_iceBetheWeight
#print axioms SquareIce.SixVertexBethe.integral_iceBetheWeight
#print axioms SquareIce.SixVertexBethe.iceBethePhase
#print axioms SquareIce.SixVertexBethe.hasDerivAt_iceBethePhase
#print axioms SquareIce.SixVertexBethe.tendsto_iceBethePhase_atTop
#print axioms SquareIce.SixVertexBethe.continuous_iceBethePhase
#print axioms SquareIce.SixVertexBethe.iceBethePhase_neg
#print axioms SquareIce.SixVertexBethe.iceBethePhase_zero
#print axioms SquareIce.SixVertexBethe.strictMono_iceBethePhase
#print axioms SquareIce.SixVertexBethe.IceBetheRoots
#print axioms SquareIce.SixVertexBethe.exists_iceBetheRoots
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_unique
#print axioms SquareIce.SixVertexBethe.existsUnique_iceBetheRoots
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_strictMono
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_symmetric
#print axioms SquareIce.SixVertexBethe.existsUnique_symmetric_strictMono_iceBetheRoots
#print axioms SquareIce.SixVertexBethe.iceBetheWeight_le_one
#print axioms SquareIce.SixVertexBethe.iceBethePhase_abs_le
#print axioms SquareIce.SixVertexBethe.integrable_iceBethePhase_sub
#print axioms SquareIce.SixVertexBethe.iceBethePhase_integral_cdf_bound
#print axioms SquareIce.SixVertexBethe.iceBetheCounting
#print axioms SquareIce.SixVertexBethe.iceBetheEmpiricalCDF
#print axioms SquareIce.SixVertexBethe.strictMono_iceBetheCounting
#print axioms SquareIce.SixVertexBethe.iceBetheEmpiricalCDF_bounds
#print axioms SquareIce.SixVertexBethe.iceBetheCounting_empirical_bound
#print axioms SquareIce.SixVertexBethe.iceBetheEmpiricalMeasure
#print axioms SquareIce.SixVertexBethe.instIsFiniteMeasureIceBetheEmpiricalMeasure
#print axioms SquareIce.SixVertexBethe.iceBetheEmpiricalMeasure_mass
#print axioms SquareIce.SixVertexBethe.iceBetheEmpiricalMeasure_integral
#print axioms SquareIce.SixVertexBethe.iceBetheEmpiricalMeasure_Iic
#print axioms SquareIce.SixVertexBethe.iceBetheMeasure
#print axioms SquareIce.SixVertexBethe.instIsFiniteMeasureIceBetheMeasure
#print axioms SquareIce.SixVertexBethe.iceBetheMeasure_mass
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_neg_Icc
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_neg_univ
#print axioms SquareIce.SixVertexBethe.integral_iceBetheMeasure
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_eq_integral
#print axioms SquareIce.SixVertexBethe.iceBetheMeasure_real
#print axioms SquareIce.SixVertexBethe.iceBetheContinuumCounting
#print axioms SquareIce.SixVertexBethe.hasDerivAt_iceBetheContinuumCounting
#print axioms SquareIce.SixVertexBethe.strictMono_iceBetheContinuumCounting
#print axioms SquareIce.SixVertexBethe.iceBetheContinuumCounting_Icc_cdf
#print axioms SquareIce.SixVertexBethe.iceBetheContinuumCounting_univ_cdf
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_cdf_Icc
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_cdf_univ
#print axioms SquareIce.SixVertexBethe.exists_iceBetheRoots_quantitative_condensation
#print axioms SquareIce.SixVertexBethe.hasDerivAt_iceBetheCounting
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_separation
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_abs_sub_ge
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_abs_ge
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_logWeight_le
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_ne_zero_of_even
#print axioms SquareIce.SixVertexBethe.iceBetheLogWeight
#print axioms SquareIce.SixVertexBethe.iceBetheLogDerivative
#print axioms SquareIce.SixVertexBethe.iceBetheLogWeight_nonneg
#print axioms SquareIce.SixVertexBethe.iceBetheLogWeight_neg
#print axioms SquareIce.SixVertexBethe.iceBetheLogWeight_abs
#print axioms SquareIce.SixVertexBethe.iceBetheLogWeight_zero
#print axioms SquareIce.SixVertexBethe.measurable_iceBetheLogWeight
#print axioms SquareIce.SixVertexBethe.iceBetheLogDerivative_pos
#print axioms SquareIce.SixVertexBethe.hasDerivAt_iceBetheLogWeight
#print axioms SquareIce.SixVertexBethe.tendsto_iceBetheLogWeight_atTop
#print axioms SquareIce.SixVertexBethe.integrableOn_iceBetheLogDerivative
#print axioms SquareIce.SixVertexBethe.integral_iceBetheLogDerivative
#print axioms SquareIce.SixVertexBethe.iceBetheCappedLogWeight
#print axioms SquareIce.SixVertexBethe.strictAntiOn_iceBetheLogWeight
#print axioms SquareIce.SixVertexBethe.iceBetheCappedLogWeight_nonneg
#print axioms SquareIce.SixVertexBethe.iceBetheCappedLogWeight_eq
#print axioms SquareIce.SixVertexBethe.iceBetheCappedLogWeight_le
#print axioms SquareIce.SixVertexBethe.iceBetheLogWeight_le_log_inv
#print axioms SquareIce.SixVertexBethe.iceBetheLogWeight_cutoff_le
#print axioms SquareIce.SixVertexBethe.integrable_iceBetheCappedLogWeight
#print axioms SquareIce.SixVertexBethe.iceBetheCappedLogWeight_cdf_bound
#print axioms SquareIce.SixVertexBethe.iceBetheMeasure_le_volume
#print axioms SquareIce.SixVertexBethe.integrable_iceBetheLogWeight_measure
#print axioms SquareIce.SixVertexBethe.iceBetheLogWeight_cap_error
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_log_cap_error
#print axioms SquareIce.SixVertexBethe.iceBetheLogIntegralError
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_log_integral_Icc
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_log_integral_univ
#print axioms SquareIce.SixVertexBethe.tendsto_iceBetheLogWeight_small_integral
#print axioms SquareIce.SixVertexBethe.tendsto_iceBetheLogIntegralError
#print axioms SquareIce.SixVertexBethe.exists_iceBetheRoots_log_integral
#print axioms SquareIce.SixVertexBethe.exists_iceBetheRoots_logarithmic_limit
#print axioms SquareIce.SixVertexBethe.iceBetheEigenvalue
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_positive
#print axioms SquareIce.SixVertexBethe.exists_iceBetheRoots_positive
#print axioms SquareIce.SixVertexBethe.iceRowSectorEquiv
#print axioms SquareIce.SixVertexBethe.sectorMatrix_one_eq
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_sector_positive
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_spectralRadius
#print axioms SquareIce.SixVertexBethe.iceBetheEigenvalue_ge_two
#print axioms SquareIce.SixVertexBethe.exists_iceBetheRoots_spectralRadius
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_log_eigenvalue
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_log_spectralRadius
#print axioms SquareIce.SixVertexBethe.exists_iceBetheRoots_spectral_logIntegral
#print axioms SquareIce.SixVertexBethe.iceBetheContinuumFreeEnergy
#print axioms SquareIce.SixVertexBethe.iceBetheContinuumFreeEnergy_nonneg
#print axioms SquareIce.SixVertexBethe.iceBetheContinuumFreeEnergy_le_univ
#print axioms SquareIce.SixVertexBethe.iceBetheQuadraticConstant
#print axioms SquareIce.SixVertexBethe.iceBetheQuadraticConstant_pos
#print axioms SquareIce.SixVertexBethe.iceBethe_continuum_freeEnergy_quadratic_all
#print axioms SquareIce.SixVertexBethe.cyclicWeight_one_eq_transferMatrix
#print axioms SquareIce.SixVertexBethe.realMomentum_eq_iceBethePhase
#print axioms SquareIce.SixVertexBethe.iceBetheRoots_realEquations
#print axioms SquareIce.SixVertexBethe.iceBethe_spectral_freeEnergy_quadratic
#print axioms ASM.Paper.Bethe.perron_connected
#print axioms ASM.Paper.Bethe.real_roots_exist
#print axioms ASM.Paper.Bethe.real_admissible
#print axioms ASM.Paper.Bethe.roots_eq
#print axioms ASM.Paper.Bethe.free_positive_wave
#print axioms ASM.Paper.Ice.bethe_eigenvector
#print axioms ASM.Paper.Ice.local_interchange
#print axioms ASM.Paper.Perron.continuation
#print axioms ASM.Paper.Perron.positive_of_common_phase

#print axioms SquareIce.SixVertexBethe.interlaced_compl_iff
#print axioms SquareIce.SixVertexBethe.transferMatrix_one_compl
#print axioms SquareIce.SixVertexBethe.rowSectorComplementEquiv
#print axioms SquareIce.SixVertexBethe.sectorTransferMatrix_one_compl
#print axioms SquareIce.SixVertexBethe.sectorSpectralRadius_one_compl
#print axioms SquareIce.SixVertexBethe.iceBethe_spectral_freeEnergy_quadratic_all
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderSectorPartition_bethe_lower
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.eventually_cylinder_level_bethe_lower

#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.eventually_rooted_cylinder_level_bethe_lower
