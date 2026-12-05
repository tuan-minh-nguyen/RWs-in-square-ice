import SquareIce.Components.O1AEPhysicalCountMoments
import SquareIce.Components.NativeNormalizedOmittedL4Tail
import SquareIce.Components.EnclosingCircuitProbability
import SquareIce.TorusLimit.ActualComponentPotentialValues

set_option warningAsError true

/-! Development candidate. Replace the old radius-moment and candidate-box
loss in the actual dyadic increment tail by the coherent physical-count
moments and the single protective circuit probability. This route needs
only a positive arm exponent. The external first-defect probability and
actual radius/count geometry are kept explicit. -/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set
open SquareIce Environment
namespace SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail

open InfiniteVolume Components ComponentBandBridge ComponentNormalized
open TorusLimit
open CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2CoherentBandMoments
open NativeOmittedL4
open SquareIce.ComponentBandBridge.O1O3ProtectiveBatch
open Classical
noncomputable section

local instance smallExponentFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual two-point increment has a uniform even moment whenever
the coherent one-copy physical band has a uniform even moment. There
is no summation over candidate seeds in this estimate. -/
theorem exists_uniform_dyadicIncrement_evenMoment_of_physical_count
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D) (p : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ j x,
      (∫ ω, dyadicIncrement D (actualOddFiniteField D E hradius) j x ω ^
        (2*(p+1)) ∂D.π) ≤ M := by
  obtain ⟨C, hC, hc⟩ := coherent_exists_uniform_originalEvenMoment_allLevels_bound_ae
    D E hradius hcross S (p+1)
  let k : ℕ := 2*(p+1)
  have hk : 0 < k := by dsimp [k]; omega
  refine ⟨(2 : ℝ)^k*C, by positivity, ?_⟩
  intro j x
  let B := AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) j
  let f := fun ω => AEActualBandData.normalizedValue B x ω
  let g := fun ω => AEActualBandData.normalizedValue B 0 ω
  change (∫ ω, (f ω - g ω)^k ∂D.π) ≤ _
  have habs (a : ℝ) : |a|^k = a^k := by
    exact BandMoments.abs_pow_two_mul a (p+1)
  have hf : Integrable (fun ω => (f ω)^k) D.π := by
    have h := integrable_abs_normalizedValue_pow B x (k-1)
    rw [show k-1+1 = k by omega] at h
    simpa only [habs, f] using h
  have hg : Integrable (fun ω => (g ω)^k) D.π := by
    have h := integrable_abs_normalizedValue_pow B (0 : Lattice) (k-1)
    rw [show k-1+1 = k by omega] at h
    simpa only [habs, g] using h
  have hleft : Integrable (fun ω => (f ω-g ω)^k) D.π := by
    apply Integrable.of_bound
      ((measurable_normalizedIncrement B x).pow_const k).aestronglyMeasurable
      ((2*B.sameScaleValueBound)^k)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _) _ _
    have h1 := AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B x ω
    have h2 := AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B 0 ω
    calc
      |f ω - g ω| ≤ |f ω| + |g ω| := abs_sub _ _
      _ ≤ B.sameScaleValueBound + B.sameScaleValueBound := add_le_add h1 h2
      _ = 2 * B.sameScaleValueBound := by ring
  calc
    (∫ ω, (f ω-g ω)^k ∂D.π) ≤
        ∫ ω, (2 : ℝ)^(k-1)*((f ω)^k+(g ω)^k) ∂D.π := by
      apply integral_mono hleft ((hf.add hg).const_mul _)
      intro ω
      change (f ω-g ω)^k ≤ (2 : ℝ)^(k-1)*((f ω)^k+(g ω)^k)
      rw [← habs (f ω-g ω), ← habs (f ω), ← habs (g ω)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) _).trans
        (add_pow_le (abs_nonneg _) (abs_nonneg _) _)
    _ = (2 : ℝ)^(k-1)*((∫ ω, (f ω)^k ∂D.π)+
          ∫ ω, (g ω)^k ∂D.π) := by
      rw [integral_const_mul, integral_add hf hg]
    _ ≤ (2 : ℝ)^(k-1)*(C+C) :=
      mul_le_mul_of_nonneg_left (add_le_add (hc j x).2 (hc j 0).2) (by positivity)
    _ = (2 : ℝ)^k*C := by
      have he : k-1+1 = k := by omega
      calc
        _ = (2 : ℝ)^(k-1+1)*C := by rw [pow_succ]; ring
        _ = _ := by rw [he]

/-- Keep an actual finite rooted nearest-neighbour carrier, rather than
taking a union over all faces of a growing component-candidate box. -/
lemma exists_rootedCarrier_of_facePath {a x : Lattice}
    (p : Relation.ReflTransGen Adjacent a x) :
    ∃ q : ℕ, 4 ≤ q ∧ ∃ S : Set Lattice,
      x ∈ S ∧ (∀ w ∈ S, w ∈ centeredFaceBox a q) ∧
      (∀ w ∈ S, Relation.ReflTransGen
        (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w) := by
  induction p with
  | refl =>
      refine ⟨4, le_rfl, {a}, by simp, ?_, ?_⟩
      · intro w hw
        have : w = a := by simpa using hw
        subst w
        rw [mem_centeredFaceBox]
        simp
      · intro w hw
        have : w = a := by simpa using hw
        subst w
        exact Relation.ReflTransGen.refl
  | @tail y z py hyz ih =>
      obtain ⟨q,hq,S,hy,hbox,hroot⟩ := ih
      let T : Set Lattice := insert z S
      let q' := max q (latticeRadius a z)
      have hin : S ⊆ T := by intro w hw; exact Set.mem_insert_of_mem _ hw
      have hwiden (w : Lattice) (hw : w ∈ S) :
          w ∈ centeredFaceBox a q' := by
        have h := hbox w hw
        have hqle : (q : ℤ) ≤ (q' : ℤ) := by exact_mod_cast le_max_left q (latticeRadius a z)
        rw [mem_centeredFaceBox] at h ⊢
        omega
      have hpath (w : Lattice) (hw : w ∈ S) :
          Relation.ReflTransGen
            (fun u v : Lattice => Adjacent u v ∧ u ∈ T ∧ v ∈ T) a w := by
        have hp := hroot w hw
        induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep hi =>
            exact Relation.ReflTransGen.tail (hi hstep.2.1) ⟨hstep.1, hin hstep.2.1, hin hstep.2.2⟩
      refine ⟨q',hq.trans (le_max_left _ _),T,by simp [T],?_,?_⟩
      · intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact mem_centeredFaceBox_of_latticeRadius_le (le_max_right _ _)
        · exact hwiden w hw
      · intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact Relation.ReflTransGen.tail (hpath y hy) ⟨hyz,hin hy,by simp [T]⟩
        · exact hpath w hw

/-- One enclosing pair controls the actual increment for every shifted
dyadic level. The required first-defect estimate is the orientation-invariant
consequence of DKKLM (334)/(342), not a per-seed radius estimate. -/
theorem exists_geometric_dyadicProtection_tail_of_firstDefect
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (x : Lattice) {β : ℝ} (_hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R/2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊+1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2*(r/R)^β)) :
    ∃ J : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      D.π.real {ω | ShellConstantAt
        (AEActualBandData.dyadicBand D hfinite (n+J)) x ω}ᶜ ≤
        C*((2⁻¹ : ℝ)^β)^n := by
  obtain ⟨q,hq,S,hx,hinner,hroot⟩ := exists_rootedCarrier_of_facePath
    (facePath_to_actual (0 : Lattice) x)
  let K : ℕ := 2*q
  have hK : 2*q ≤ (2 : ℕ)^K := by
    dsimp [K]
    exact Nat.lt_two_pow_self.le
  refine ⟨K+4, 2*((q : ℝ)/(2 : ℝ)^K)^β, by positivity, ?_⟩
  intro n
  let R : ℕ := 2^(n+K)
  let j : ℕ := n+(K+4)
  let B := AEActualBandData.dyadicBand D hfinite j
  have hR : 1 ≤ R := by dsimp [R]; exact Nat.one_le_pow _ _ (by norm_num)
  have hqR : 2*q ≤ R := hK.trans (by
    dsimp [R]
    exact Nat.pow_le_pow_right (by decide) (by omega))
  have hqR' : (q : ℝ) ≤ (R : ℝ)/2 := by
    have hh : (2*q : ℕ) ≤ R := hqR
    have ht : 2*(q : ℝ) ≤ (R : ℝ) := by exact_mod_cast hh
    linarith
  have houter (w : Lattice) (hw : w ∈ S) : w ∈ centeredFaceBox 0 R := by
    have h := hinner w hw
    have hh : (q : ℤ) ≤ (R : ℤ) := by exact_mod_cast (show q ≤ R by omega)
    rw [mem_centeredFaceBox] at h ⊢
    omega
  have hscale : 1+4*(R : ℝ) ≤ B.scale := by
    rw [show B.scale = dyadicScale j by rfl]
    unfold dyadicScale
    have he : j = (n+K)+4 := by dsimp [j]; omega
    rw [he,pow_add]
    norm_num
    have hR' : (1 : ℝ) ≤ (2 : ℝ)^(n+K) := one_le_pow₀ (by norm_num)
    dsimp [R]
    push_cast
    linarith
  have hg := hfirst 0 (q : ℝ) (R : ℝ) (by exact_mod_cast hq) hqR'
  simp only [Nat.floor_natCast] at hg
  have hb := measure_protective_compl_le_of_twoOrientation_failure B S
    hinner (Nat.lt_succ_self q) houter hroot (hroot x hx) hscale hg
  have hset : {ω | ShellConstantBetween B 0 x ω} =
      {ω | ShellConstantAt B x ω} := by
    ext ω
    unfold ShellConstantBetween ShellConstantAt
    constructor <;> intro h i hi
    · exact (h i hi.symm).symm
    · exact (h i hi.symm).symm
  rw [hset] at hb
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  change D.π.real {ω | ShellConstantAt B x ω}ᶜ ≤ _
  apply hr.trans
  have hpow : (R : ℝ) = (2 : ℝ)^K*(2 : ℝ)^n := by
    dsimp [R]
    push_cast
    rw [pow_add,mul_comm]
  have hbase : (q : ℝ)/(R : ℝ) = ((q : ℝ)/(2 : ℝ)^K)*(2⁻¹ : ℝ)^n := by
    rw [hpow, inv_pow]
    field_simp
  rw [hbase, Real.mul_rpow (by positivity) (by positivity)]
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    mul_comm (n : ℝ) β, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    Real.rpow_natCast]
  simp only [mul_assoc,le_refl]

private lemma sqrt_pow_nat_o1 {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    Real.sqrt (r^n) = (Real.sqrt r)^n := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]
  congr 1
  ring

private lemma summable_of_shift_le_sqrt_mul_sqrt
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (J : ℕ) (M C r : ℝ)
    (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ n, f (n+J) ≤ Real.sqrt M*Real.sqrt (C*r^n)) :
    Summable f := by
  have hrs : Real.sqrt r < 1 := by simpa using Real.sqrt_lt_sqrt hr0 hr1
  apply (summable_nat_add_iff J).1
  apply Summable.of_nonneg_of_le (f := fun n =>
    Real.sqrt M*Real.sqrt C*(Real.sqrt r)^n)
    (fun n => hf _) _
    ((summable_geometric_of_lt_one (Real.sqrt_nonneg r) hrs).mul_left _)
  intro n
  calc
    f (n+J) ≤ Real.sqrt M*Real.sqrt (C*r^n) := hbound n
    _ = Real.sqrt M*Real.sqrt C*(Real.sqrt r)^n := by
      rw [Real.sqrt_mul hC,sqrt_pow_nat_o1 hr0,mul_assoc]

private lemma summable_of_shift_pow_four_le
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (J : ℕ) (A r : ℝ)
    (hA : 0 ≤ A) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ n, u (n+J)^4 ≤ A*(Real.sqrt r)^n) :
    Summable u := by
  let t := Real.sqrt (Real.sqrt (Real.sqrt r))
  have hr2 : Real.sqrt r < 1 := by simpa using Real.sqrt_lt_sqrt hr0 hr1
  have hr3 : Real.sqrt (Real.sqrt r) < 1 := by
    simpa using Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) hr2
  have ht : t < 1 := by
    dsimp [t]
    simpa using Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) hr3
  apply (summable_nat_add_iff J).1
  apply Summable.of_nonneg_of_le (f := fun n => Real.sqrt (Real.sqrt A)*t^n)
    (fun n => hu _) _
    ((summable_geometric_of_lt_one (by dsimp [t]; positivity) ht).mul_left _)
  intro n
  have h2 : u (n+J)^2 ≤ Real.sqrt (A*(Real.sqrt r)^n) := by
    have hh := Real.sqrt_le_sqrt (hbound n)
    rw [show u (n+J)^4 = (u (n+J)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg (u (n+J)))] at hh
    exact hh
  calc
    u (n+J) = Real.sqrt (u (n+J)^2) := (Real.sqrt_sq (hu _)).symm
    _ ≤ Real.sqrt (Real.sqrt (A*(Real.sqrt r)^n)) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt (Real.sqrt A)*t^n := by
      rw [Real.sqrt_mul hA,sqrt_pow_nat_o1 (Real.sqrt_nonneg r),
        Real.sqrt_mul (Real.sqrt_nonneg A),
        sqrt_pow_nat_o1 (Real.sqrt_nonneg (Real.sqrt r))]

/-- Actual L2 omitted-increment summability with any positive exponent.
Use only the coherent count moments and the cited first-defect probability. -/
theorem summable_integral_dyadicIncrement_sq_of_small_arm_exponent
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D) (x : Lattice) {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R/2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊+1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2*(r/R)^β)) :
    Summable (fun j => ∫ ω, dyadicIncrement D (actualOddFiniteField D E hradius) j x ω^2 ∂D.π) := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨M,hM,hfour⟩ := exists_uniform_dyadicIncrement_evenMoment_of_physical_count
    D E hradius hcross S 1
  obtain ⟨J,C,hC,hfail⟩ := exists_geometric_dyadicProtection_tail_of_firstDefect
    D hfinite x hβ hfirst
  let r : ℝ := (2⁻¹ : ℝ)^β
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  refine summable_of_shift_le_sqrt_mul_sqrt
    (fun j => ∫ ω, dyadicIncrement D hfinite j x ω^2 ∂D.π)
    (fun _ => integral_nonneg (fun _ => sq_nonneg _)) J M C r hC hr0 hr1 ?_
  intro n
  let B := AEActualBandData.dyadicBand D hfinite (n+J)
  exact integral_normalizedIncrement_sq_le_of_bounds B x
    (measurableSet_shellConstantAt B x) Subset.rfl
    (by simpa [B,dyadicIncrement] using hfour (n+J) x) (hfail n)

/-- Actual absolute L4 summability; the old beta>18 condition is absent.
The bound uses uniform eighth moments and the one-circuit failure event. -/
theorem summable_norm_dyadicIncrementLp4_of_small_arm_exponent
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D) (x : Lattice) {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R/2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊+1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2*(r/R)^β)) :
    Summable (fun j => ‖dyadicIncrementLp4 D (actualOddFiniteField D E hradius) j x‖) := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨M,hM,heighth⟩ := exists_uniform_dyadicIncrement_evenMoment_of_physical_count
    D E hradius hcross S 3
  obtain ⟨J,C,hC,hfail⟩ := exists_geometric_dyadicProtection_tail_of_firstDefect
    D hfinite x hβ hfirst
  let r : ℝ := (2⁻¹ : ℝ)^β
  let A := Real.sqrt M*Real.sqrt C
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine summable_of_shift_pow_four_le
    (fun j => ‖dyadicIncrementLp4 D hfinite j x‖)
    (fun j => norm_nonneg (dyadicIncrementLp4 D hfinite j x)) J A r hA hr0 hr1 ?_
  intro n
  let B := AEActualBandData.dyadicBand D hfinite (n+J)
  calc
    ‖dyadicIncrementLp4 D hfinite (n+J) x‖^4 =
        ∫ ω, dyadicIncrement D hfinite (n+J) x ω^4 ∂D.π := by
      rw [norm_dyadicIncrementLp4_pow_four]
    _ ≤ Real.sqrt M*Real.sqrt (C*r^n) :=
      integral_normalizedIncrement_four_le_of_eighth_and_failure_bounds B x
        (measurableSet_shellConstantAt B x) Subset.rfl
        (by simpa [B,dyadicIncrement] using heighth (n+J) x) (hfail n)
    _ = A*(Real.sqrt r)^n := by
      rw [Real.sqrt_mul hC,sqrt_pow_nat_o1 hr0]
      dsimp [A]
      rw [mul_assoc]

end
end SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
