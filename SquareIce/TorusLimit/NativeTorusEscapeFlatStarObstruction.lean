import SquareIce.TorusLimit.NativeTorusFlipDefect

/-!
# Flat-star obstruction to vanishing native torus escape

A single native bounded-component flip at a flat star changes the centre and
fixes every other face.  On a periodic zero-winding lift, it therefore cannot
land in the same periodic range: the centre and a nonzero period translate
have equal heights before the flip and different heights afterwards.  This
file upgrades that elementary observation to the actual normalized torus
measure and to the common limit.

The conclusion is an obstruction, not a vanishing-escape theorem.  If escape
tends to zero, the limiting one-seed flat-star event has measure zero.  In
particular, the escape hypothesis in `NativeTorusFlipDefect` cannot be used on
a common limit where that local sector has positive mass.  No positivity of
the sector, radius estimate, periodized flip invariance, or restricted-DLR
input is proved here.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeTorusEscapeFlatStarObstruction

open InfiniteVolume EnvironmentCompact TorusLimit FlatStar
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentLocality
open SquareIce.TorusLimit.FiniteComponentFlipDLR
open SquareIce.TorusLimit.NativeTorusFlipDefect
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy

/-- A flat star at the flipped seed forces escape from the same periodic
zero-winding range.  This statement is about the actual full-plane native
flip, not the distinct period-residue flip. -/
theorem periodicLift_mem_nativeTorusEscapeSet_of_flatStar
    {n : ℕ} [NeZero n] {seed : Lattice} (hseed : OddFace seed)
    (ω : ZeroWindingEnvironment n)
    (hflat : FlatStarAt (normalizedHeight (periodicLift ω.1)) seed) :
    periodicLift ω.1 ∈ nativeTorusEscapeSet n seed hseed := by
  let other : Lattice := seed + ((n : ℤ), 0)
  have hnz : (n : ℤ) ≠ 0 := by
    exact_mod_cast (NeZero.ne n)
  have hother : other ≠ seed := by
    intro heq
    have hx := congrArg Prod.fst heq
    dsimp [other] at hx
    omega
  change boundedComponentFlip seed hseed (periodicLift ω.1) ∉
    Set.range (fun η : ZeroWindingEnvironment n => periodicLift η.1)
  rintro ⟨η, hη⟩
  have heq : boundedComponentFlip seed hseed (periodicLift ω.1) = periodicLift η.1 :=
    hη.symm
  have hper : normalizedHeight (periodicLift η.1) other =
      normalizedHeight (periodicLift η.1) seed :=
    (normalizedHeight_periodic_of_zeroWinding η.1 η.2 seed).1
  have horig : normalizedHeight (periodicLift ω.1) other =
      normalizedHeight (periodicLift ω.1) seed :=
    (normalizedHeight_periodic_of_zeroWinding ω.1 ω.2 seed).1
  have hseedValue : normalizedHeight (periodicLift η.1) seed =
      -normalizedHeight (periodicLift ω.1) seed := by
    rw [← heq, normalizedHeight_boundedComponentFlip_flatStar_apply hseed hflat,
      if_pos rfl]
  have hotherValue : normalizedHeight (periodicLift η.1) other =
      normalizedHeight (periodicLift ω.1) other := by
    rw [← heq, normalizedHeight_boundedComponentFlip_flatStar_apply hseed hflat,
      if_neg hother]
  rw [hotherValue, hseedValue, horig] at hper
  have hzero : normalizedHeight (periodicLift ω.1) seed = 0 := by
    linarith
  rcases hflat.1 with hone | hone <;> norm_num [hone] at hzero

/-- Normalized both-zero-winding mass of the one-seed flat-star sector is a
lower bound for the native escape probability on the same torus. -/
theorem measureReal_flatFamily_le_nativeTorusEscape
    {n : ℕ} [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (seed : Lattice) (hseed : OddFace seed) :
    (zeroWindingFiniteVolumeMeasure n).real
        (FlatFamilyEvent (fun _ : Unit => seed)) ≤
      (zeroWindingFiniteVolumeMeasure n).real (nativeTorusEscapeSet n seed hseed) := by
  let L : ZeroWindingEnvironment n → Environment := fun ω => periodicLift ω.1
  have hEsc : MeasurableSet (nativeTorusEscapeSet n seed hseed) := by
    have hR : MeasurableSet (Set.range L) := (Set.finite_range L).measurableSet
    exact (hR.preimage (measurable_boundedComponentFlip seed hseed)).compl
  rw [measureReal_zeroWinding_eq_average
      (isClopen_flatFamilyEvent (fun _ : Unit => seed)).1.measurableSet,
    measureReal_zeroWinding_eq_average hEsc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro ω _hω
  by_cases hflat : periodicLift ω.1 ∈ FlatFamilyEvent (fun _ : Unit => seed)
  · have hesc : periodicLift ω.1 ∈ nativeTorusEscapeSet n seed hseed :=
      periodicLift_mem_nativeTorusEscapeSet_of_flatStar hseed ω (hflat ())
    simp [hflat, hesc]
  · simp only [hflat, if_false]
    split <;> norm_num

/-- Vanishing native escape forces every one-seed flat-star sector to have
zero mass in the actual common zero-winding limit. -/
theorem commonLimit_flatFamily_real_eq_zero_of_nativeEscape_tendsto_zero
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (seed : Lattice) (hseed : OddFace seed)
    (hEscape : Tendsto (fun k => (zeroWindingProbability k : Measure Environment).real
      (nativeTorusEscapeSet (2 * (k + 1)) seed hseed)) atTop (𝓝 0)) :
    (H.law : Measure Environment).real (FlatFamilyEvent (fun _ : Unit => seed)) = 0 := by
  let S : Set Environment := FlatFamilyEvent (fun _ : Unit => seed)
  have hstar : Tendsto (fun k => (zeroWindingProbability k : Measure Environment).real S)
      atTop (𝓝 ((H.law : Measure Environment).real S)) :=
    FlatStar.tendsto_measureReal_of_isClopen (zeroWindingProbability_tendsto H U)
      (isClopen_flatFamilyEvent (fun _ : Unit => seed))
  have hle : (fun k => (zeroWindingProbability k : Measure Environment).real S) ≤ᶠ[atTop]
      (fun k => (zeroWindingProbability k : Measure Environment).real
        (nativeTorusEscapeSet (2 * (k + 1)) seed hseed)) := by
    filter_upwards [] with k
    simpa only [S, zeroWindingProbability, ProbabilityMeasure.coe_mk] using
      measureReal_flatFamily_le_nativeTorusEscape (n := 2 * (k + 1)) seed hseed
  have hnonpos : (H.law : Measure Environment).real S ≤ 0 :=
    le_of_tendsto_of_tendsto hstar hEscape hle
  exact le_antisymm hnonpos ENNReal.toReal_nonneg

/-- The vanishing-escape route is incompatible with a common limit giving
positive mass to the one-seed flat-star sector. -/
theorem not_tendsto_nativeEscape_zero_of_commonLimit_flatFamily_pos
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (seed : Lattice) (hseed : OddFace seed)
    (hpos : 0 < (H.law : Measure Environment).real
      (FlatFamilyEvent (fun _ : Unit => seed))) :
    ¬ Tendsto (fun k => (zeroWindingProbability k : Measure Environment).real
      (nativeTorusEscapeSet (2 * (k + 1)) seed hseed)) atTop (𝓝 0) := by
  intro hEscape
  have hzero := commonLimit_flatFamily_real_eq_zero_of_nativeEscape_tendsto_zero
    H U seed hseed hEscape
  linarith

end SquareIce.TorusLimit.NativeTorusEscapeFlatStarObstruction
