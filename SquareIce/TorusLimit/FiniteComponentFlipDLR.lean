/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import SquareIce.Components.NativeBoundedComponentDLR
import SquareIce.Components.ActualSingletonBandSign
import SquareIce.Components.ComponentTranslation
import SquareIce.TorusLimit.FlatFamilyComponentSigns
import SquareIce.TorusLimit.ZeroWindingBandOpenSupport

/-!
# Conditional finite component flips and the periodic-lift obstruction

The finite periodized reversal on the flat-family sector is an involution of a
nonempty finite subtype, hence preserves its normalized uniform law. This is
an equimeasure theorem for every observable, not merely a sign-fibre count.
Its conditioning denominator is proved positive from nonemptiness.

The full-plane native operation `boundedComponentFlip` is different: it flips
one translate, not the whole period residue class. At a flat star we compute
it exactly as negation at that star and the identity elsewhere. Consequently,
on the genuine flat-odd zero-winding torus, its output cannot be the lift of
any zero-winding configuration on the same nontrivial torus. Thus the finite
periodized equimeasure theorem is not a proof of the per-seed full-plane
`MeasurePreserving` premise used by `NativeJointComponentDLR`.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.FiniteComponentFlipDLR

open InfiniteVolume EnvironmentCompact TorusLimit FlatStar
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR

noncomputable section

/-! ### Positive normalized uniform measures on finite subtypes -/

/-- A normalized finite uniform measure charges every nonempty measurable
set, with both numerator and denominator proved positive. -/
theorem uniformPmfMeasure_real_pos_of_nonempty
    {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {s : Set α} (hs : MeasurableSet s) (hne : s.Nonempty) :
    0 < (PMF.uniformOfFintype α).toMeasure.real s := by
  classical
  let _ : Fintype s := Fintype.ofFinite s
  rw [Measure.real_def, PMF.toMeasure_uniformOfFintype_apply _ hs]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  have hnumNat : 0 < Fintype.card s :=
    Fintype.card_pos_iff.mpr (Set.nonempty_coe_sort.mpr hne)
  have hnum : (0 : ℝ) < Fintype.card s := by exact_mod_cast hnumNat
  have hdenNat : 0 < Fintype.card α := Fintype.card_pos
  have hden : (0 : ℝ) < Fintype.card α := by exact_mod_cast hdenNat
  exact div_pos hnum hden

/-- The actual conditioning denominator of a nonempty flat-family sector is
strictly positive under the uniform zero-winding torus law. -/
theorem zeroWindingMeasure_flatFamily_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (seeds : ι → Lattice) [Nonempty (FlatFamilyEnvironment n seeds)] :
    0 < (zeroWindingMeasure n).real
      {ω | FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds} := by
  apply uniformPmfMeasure_real_pos_of_nonempty (by trivial)
  obtain ⟨ω⟩ := (inferInstance : Nonempty (FlatFamilyEnvironment n seeds))
  exact ⟨ω.1, ω.2⟩

/-! ### Exact periodized conditional equimeasure -/

/-- The already constructed period-residue reversal, packaged as an
involutive equivalence of the actual flat-family subtype. -/
noncomputable def flatFamilyFlipEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) [NeZero n] (seeds : ι → Lattice) (i : ι) :
    FlatFamilyEnvironment n seeds ≃ FlatFamilyEnvironment n seeds :=
  ⟨flipFamily n seeds i, flipFamily n seeds i,
    flipFamily_involutive n seeds i, flipFamily_involutive n seeds i⟩

/-- **Conditional finite Gibbs equimeasure.** The periodized component flip
preserves the normalized uniform law on the actual zero-winding flat-family
sector. No sign observable or independence hypothesis is retained. -/
theorem measurePreserving_flatFamilyFlip
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) [NeZero n] (seeds : ι → Lattice) (i : ι)
    [Nonempty (FlatFamilyEnvironment n seeds)] :
    MeasurePreserving (flatFamilyFlipEquiv n seeds i)
      (PMF.uniformOfFintype (FlatFamilyEnvironment n seeds)).toMeasure
      (PMF.uniformOfFintype (FlatFamilyEnvironment n seeds)).toMeasure := by
  exact ⟨Measurable.of_discrete,
    uniformPmfMeasure_map_equiv (flatFamilyFlipEquiv n seeds i)⟩

/-- The same statement after pushing the conditioned finite law forward to
full-plane periodic environments. -/
theorem map_periodicLift_flatFamilyFlip
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) [NeZero n] (seeds : ι → Lattice) (i : ι)
    [Nonempty (FlatFamilyEnvironment n seeds)] :
    Measure.map
        (fun ω : FlatFamilyEnvironment n seeds =>
          periodicLift (flipFamily n seeds i ω).1.1)
        (PMF.uniformOfFintype (FlatFamilyEnvironment n seeds)).toMeasure =
      Measure.map (fun ω : FlatFamilyEnvironment n seeds => periodicLift ω.1.1)
        (PMF.uniformOfFintype (FlatFamilyEnvironment n seeds)).toMeasure := by
  let μ := (PMF.uniformOfFintype (FlatFamilyEnvironment n seeds)).toMeasure
  let L : FlatFamilyEnvironment n seeds → Environment :=
    fun ω => periodicLift ω.1.1
  have hL : Measurable L := (measurable_periodicLift n).comp Measurable.of_discrete
  have hf : Measurable (flatFamilyFlipEquiv n seeds i) := Measurable.of_discrete
  calc
    Measure.map (fun ω => periodicLift (flipFamily n seeds i ω).1.1) μ =
        Measure.map L (Measure.map (flatFamilyFlipEquiv n seeds i) μ) := by
      rw [Measure.map_map hL hf]
      rfl
    _ = Measure.map L μ := by rw [(measurePreserving_flatFamilyFlip n seeds i).map_eq]

/-! ### The single native flip at a flat star -/

/-- At a flat star the full-plane native bounded-component flip negates the
height at the marked face and changes no other height. -/
theorem normalizedHeight_boundedComponentFlip_flatStar_apply
    {ω : Environment} {seed : Lattice} (hseed : OddFace seed)
    (hs : FlatStarAt (normalizedHeight ω) seed) (z : Lattice) :
    normalizedHeight (boundedComponentFlip seed hseed ω) z =
      if z = seed then -normalizedHeight ω z else normalizedHeight ω z := by
  let h := normalizedHeight ω
  let hC : FiniteComponentAt seed ω := flatStar_finiteComponent hs
  have hcomp : complementComponent h seed = {seed} :=
    complementComponent_eq_singleton_of_flatStar hs
  have hzero : (0 : Lattice) ≠ seed := by
    intro heq
    subst seed
    exact not_evenFace_of_oddFace hseed (by simp [EvenFace])
  have hp0 : componentPotential h seed hC 0 = 0 :=
    componentPotential_eq_zero_of_ne_of_singleton hseed hC hcomp hzero
  rw [boundedComponentFlip, dif_pos hC,
    normalizedHeight_environmentComponentFlip]
  by_cases hz : z = seed
  · subst z
    rw [if_pos rfl]
    have hp := oddSpin_mul_componentPotential_seed_eq_heightEdge_of_singleton
      h (normalizedHeight_zero ω) (normalizedHeight_oneLipschitz ω)
      hseed hC hcomp
    have heast : h (eastFace seed) = 0 := hs.add_x
    rw [heast, sub_zero] at hp
    change componentFlip h seed hC seed = -h seed
    dsimp only [componentFlip]
    rw [hp0]
    linear_combination -2 * hp
  · rw [if_neg hz]
    have hpz : componentPotential h seed hC z = 0 :=
      componentPotential_eq_zero_of_ne_of_singleton hseed hC hcomp hz
    change componentFlip h seed hC z = h z
    simp [componentFlip, hpz, hp0]

/-! ### A genuine zero-winding periodic witness -/

/-- The flat-odd configuration on the actual both-zero-winding even torus. -/
noncomputable def flatOddSample (m : ℕ) [NeZero (2 * m)] :
    ZeroWindingEnvironment (2 * m) :=
  zeroWindingEnvironmentOfHeight (2 * m) (flatOddTorusHeight m)

lemma normalizedHeight_flatOddSample (m : ℕ) [NeZero (2 * m)] :
    normalizedHeight (periodicLift (flatOddSample m).1) = flatOddHeight := by
  unfold flatOddSample
  rw [normalizedHeight_periodicLift_eq_zeroWindingHeight,
    zeroWindingHeight_environmentOfHeight]
  rfl

lemma boundedComponentFlip_flatOddSample_apply
    (m : ℕ) [NeZero (2 * m)] {seed : Lattice} (hseed : OddFace seed)
    (z : Lattice) :
    normalizedHeight
        (boundedComponentFlip seed hseed (periodicLift (flatOddSample m).1)) z =
      if z = seed then -flatOddHeight z else flatOddHeight z := by
  have hs : FlatStarAt
      (normalizedHeight (periodicLift (flatOddSample m).1)) seed := by
    rw [normalizedHeight_flatOddSample]
    exact flatStarAt_flatOddHeight hseed
  rw [normalizedHeight_boundedComponentFlip_flatStar_apply hseed hs,
    normalizedHeight_flatOddSample]

/-- **Periodic-support obstruction.** A single native flip of the genuine
flat-odd zero-winding torus lift is not the lift of any zero-winding state on
that same torus. The two displayed heights lie in one period residue class. -/
theorem boundedComponentFlip_flatOddSample_ne_periodicLift
    (m : ℕ) [NeZero (2 * m)] {seed : Lattice} (hseed : OddFace seed)
    (η : ZeroWindingEnvironment (2 * m)) :
    boundedComponentFlip seed hseed (periodicLift (flatOddSample m).1) ≠
      periodicLift η.1 := by
  let other : Lattice := seed + (((2 * m : ℕ) : ℤ), 0)
  have hdisplacementEven : EvenFace ((((2 * m : ℕ) : ℤ), 0) : Lattice) := by
    simp [EvenFace]
  have hotherOdd : OddFace other :=
    (ComponentTranslation.oddFace_add_iff hdisplacementEven).2 hseed
  have hn : (2 * m : ℕ) ≠ 0 := NeZero.ne _
  have hnz : (((2 * m : ℕ) : ℤ)) ≠ 0 := by exact_mod_cast hn
  have hother : other ≠ seed := by
    intro heq
    have hx := congrArg Prod.fst heq
    dsimp [other] at hx
    omega
  intro heq
  have hper : normalizedHeight (periodicLift η.1) other =
      normalizedHeight (periodicLift η.1) seed :=
    (normalizedHeight_periodic_of_zeroWinding η.1 η.2 seed).1
  have hseedValue : normalizedHeight (periodicLift η.1) seed = -1 := by
    rw [← heq, boundedComponentFlip_flatOddSample_apply m hseed,
      if_pos rfl, flatOddHeight_apply,
      if_neg (not_evenFace_of_oddFace hseed)]
  have hotherValue : normalizedHeight (periodicLift η.1) other = 1 := by
    rw [← heq, boundedComponentFlip_flatOddSample_apply m hseed,
      if_neg hother, flatOddHeight_apply,
      if_neg (not_evenFace_of_oddFace hotherOdd)]
  rw [hseedValue] at hper
  norm_num [hotherValue] at hper

/-- **No finite-volume native-flip invariance on the flat-odd sector.**
The actual normalized zero-winding lift law is not preserved by a single
native bounded-component flip. This is a proved counterexample, not an absent
measurability or positivity premise. -/
theorem not_measurePreserving_boundedComponentFlip_zeroWindingMeasure
    (m : ℕ) [NeZero (2 * m)] [Nonempty (ZeroWindingEnvironment (2 * m))]
    {seed : Lattice} (hseed : OddFace seed) :
    ¬ MeasurePreserving (boundedComponentFlip seed hseed)
      (zeroWindingFiniteVolumeMeasure (2 * m))
      (zeroWindingFiniteVolumeMeasure (2 * m)) := by
  let L : ZeroWindingEnvironment (2 * m) → Environment :=
    fun ω => periodicLift ω.1
  let R : Set Environment := Set.range L
  let T : Environment → Environment := boundedComponentFlip seed hseed
  let μ : Measure Environment := zeroWindingFiniteVolumeMeasure (2 * m)
  let sample : Environment := periodicLift (flatOddSample m).1
  have hRmeas : MeasurableSet R := (Set.finite_range L).measurableSet
  have hR : μ R = 1 := by
    rw [show μ R = zeroWindingFiniteVolumeMeasure (2 * m) R from rfl,
      zeroWindingFiniteVolumeMeasure,
      Measure.map_apply (measurable_zeroWindingLift (2 * m)) hRmeas]
    have hpre : L ⁻¹' R = Set.univ := by
      ext ω
      simp [L, R]
    rw [hpre, measure_univ]
  intro hflip
  have hpreOne : μ (T ⁻¹' R) = 1 := by
    rw [← Measure.map_apply hflip.measurable hRmeas]
    change Measure.map T μ R = 1
    rw [show Measure.map T μ = μ from hflip.map_eq, hR]
  have hcompZero : μ (T ⁻¹' R)ᶜ = 0 := by
    rw [measure_compl (hRmeas.preimage hflip.measurable) (measure_ne_top _ _),
      hpreOne, measure_univ, tsub_self]
  have hsampleNot : sample ∈ (T ⁻¹' R)ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_preimage]
    change T sample ∉ Set.range L
    rintro ⟨η, hη⟩
    exact boundedComponentFlip_flatOddSample_ne_periodicLift m hseed η hη.symm
  have hsingletonPos : 0 < μ {sample} := by
    apply zeroWindingFiniteVolumeMeasure_pos_of_periodicLift_mem (2 * m)
      (measurableSet_singleton sample)
    exact Set.mem_singleton sample
  have hsub : {sample} ⊆ (T ⁻¹' R)ᶜ :=
    Set.singleton_subset_iff.mpr hsampleNot
  have hpos : 0 < μ (T ⁻¹' R)ᶜ := hsingletonPos.trans_le (measure_mono hsub)
  rw [hcompZero] at hpos
  exact (lt_irrefl 0 hpos)

end

end SquareIce.TorusLimit.FiniteComponentFlipDLR
