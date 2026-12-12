import SquareIce.RaySpinka.Exploration.MultiscaleConeTrace

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-!
# An unbounded family of actual stopped cone laws and exact exponential loss

For every even radius `R`, the positive radius-`R` cone is spliced to the
frozen alternating proper three-colouring outside its diamond.  The finite
model lives on `diamond (R+2)`.  Its adaptive rule reveals the whole volume at
a zero-centre fallback and otherwise reveals exactly `diamond R`.

On the saturated successful fibre, every sample has its own full-plane height
agreeing with the cone.  `RaySpinkaMultiscaleConeTrace` therefore gives the
actual `N-1` successive genuine outermost children at radius `R=2*N`, and the
sum of their dyadic losses is exactly the parent exponent.  The expectation
of `exp (t * loss)` is computed under the actual stopped extension-fibre
resampling law on the original finite colourings, not merely on an abstract
index or on the two previously formalized radii.

These are finite-volume conditional laws.  The result does not construct a
joint full-plane Gibbs law, prove independence between scales, or give a
polynomial arm-probability estimate.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka
open FiniteColoringModel SquareIce LoopGeometry
noncomputable section

local instance multiscaleStopPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Two lattice sites of buffer outside the radius-`R` observation. -/
abbrev MultiscaleStopDomain (R : ℕ) := diamond (R + 2)

/-- The literal finite square-lattice model at each radius. -/
noncomputable def multiscaleStopModel (R : ℕ) :
    FiniteColoringModel (MultiscaleStopDomain R) :=
  squareLatticeModel (diamond (R + 2)) 0 1

noncomputable instance multiscaleStopModelNonempty (R : ℕ) :
    Nonempty (Coloring (multiscaleStopModel R)) :=
  squareLatticeColoringNonempty (diamond (R + 2)) (by decide : (0 : ZMod 3) ≠ 1)

/-- The centre selects the full-volume fallback. -/
def multiscaleStopOrigin (R : ℕ) : MultiscaleStopDomain R :=
  ⟨(0, 0), by
    rw [mem_diamond]
    norm_num
    positivity⟩

lemma multiscaleStop_subset_buffer {R : ℕ} {z : ℤ × ℤ} (hz : z ∈ diamond R) :
    z ∈ diamond (R + 2) := diamond_mono (by omega) hz

def multiscaleStopVertex (R : ℕ) (z : ℤ × ℤ) (hz : z ∈ diamond R) :
    MultiscaleStopDomain R := ⟨z, multiscaleStop_subset_buffer hz⟩

@[simp] lemma multiscaleStopVertex_val (R : ℕ) (z : ℤ × ℤ) (hz : z ∈ diamond R) :
    (multiscaleStopVertex R z hz : ℤ × ℤ) = z := rfl

lemma multiscaleStopOrigin_mem {R : ℕ} :
    (multiscaleStopOrigin R : ℤ × ℤ) ∈ diamond R := by
  rw [mem_diamond]
  norm_num [multiscaleStopOrigin]

/-- `true` reveals the whole finite volume; `false` reveals the parent. -/
def multiscaleStopBranch (R : ℕ) (c : Coloring (multiscaleStopModel R)) : Bool :=
  decide (c.1 (multiscaleStopOrigin R) = 0)

/-- The adaptive observation embedding at radius `R`. -/
def multiscaleStopObservation (R : ℕ) (b : Bool)
    (v : MultiscaleStopDomain R) : MultiscaleStopDomain R :=
  if b then v else if v.1 ∈ diamond R then v else multiscaleStopOrigin R

lemma multiscaleStopObservation_of_mem {R : ℕ} {v : MultiscaleStopDomain R}
    (hv : v.1 ∈ diamond R) : multiscaleStopObservation R false v = v := by
  simp [multiscaleStopObservation, hv]

lemma multiscaleStopObservation_origin (R : ℕ) (b : Bool) :
    multiscaleStopObservation R b (multiscaleStopOrigin R) = multiscaleStopOrigin R := by
  cases b <;> simp [multiscaleStopObservation, multiscaleStopOrigin_mem]

/-- The centre/fallback branch is a genuine adaptive observation rule. -/
theorem multiscaleStopBranch_adaptive (R : ℕ) :
    AdaptiveObservationRule (multiscaleStopObservation R) (multiscaleStopBranch R) := by
  intro c d hcd
  by_cases hc : c.1 (multiscaleStopOrigin R) = 0
  · have hfull : c.1 = d.1 := by
      funext v
      have hv := congrFun hcd v
      simpa [multiscaleStopBranch, hc, restrict,
        multiscaleStopObservation, Function.comp_def] using hv
    have h : c = d := Subtype.ext hfull
    rw [h]
  · have hv := congrFun hcd (multiscaleStopOrigin R)
    have horigin : c.1 (multiscaleStopOrigin R) = d.1 (multiscaleStopOrigin R) := by
      simpa [multiscaleStopBranch, hc, restrict,
        multiscaleStopObservation, multiscaleStopOrigin_mem,
        Function.comp_def] using hv
    have hd : d.1 (multiscaleStopOrigin R) ≠ 0 := by
      rw [← horigin]
      exact hc
    simp [multiscaleStopBranch, hc, hd]

/-- Unconditional stopped resampling preserves the original finite uniform law. -/
theorem multiscaleStopResampling_unconditional (R : ℕ) :
    adaptiveExplorationResamplingLaw (multiscaleStopModel R)
        (multiscaleStopObservation R) (multiscaleStopBranch R) =
      PMF.uniformOfFintype (Coloring (multiscaleStopModel R)) := by
  exact adaptiveExplorationResamplingLaw_eq_uniform (multiscaleStopModel R)
    (multiscaleStopObservation R) (multiscaleStopBranch R)
    (multiscaleStopBranch_adaptive R)

/-- Complete diamond circuits of even radius have even checkerboard parity. -/
lemma evenVertex_of_mem_repeatedCircuit_even {R : ℕ} (hR : Even R)
    {z : ℤ × ℤ} (hz : z ∈ repeatedCircuit R) : EvenVertex z := by
  rw [mem_repeatedCircuit_iff] at hz
  rcases z with ⟨x, y⟩
  change x.natAbs + y.natAbs = R at hz
  have hsum : Even (x.natAbs + y.natAbs) := by rw [hz]; exact hR
  simpa only [EvenVertex, Nat.even_add, Int.natAbs_even, Int.even_add] using hsum

lemma alternatingColor_zero_of_mem_repeatedCircuit_even {R : ℕ} (hR : Even R)
    {z : ℤ × ℤ} (hz : z ∈ repeatedCircuit R) : alternatingColor 0 1 z = 0 := by
  simp [alternatingColor, evenVertex_of_mem_repeatedCircuit_even hR hz]

lemma alternatingColor_one_of_adjacent_repeatedCircuit_even {R : ℕ} (hR : Even R)
    {z w : ℤ × ℤ} (hz : z ∈ repeatedCircuit R) (hzw : ColoringAdjacent z w) :
    alternatingColor 0 1 w = 1 := by
  have hp := (evenVertex_iff_not_of_adjacent hzw).mp
    (evenVertex_of_mem_repeatedCircuit_even hR hz)
  simp [alternatingColor, hp]

/-- The observed positive cone spliced to the actual frozen colouring outside. -/
noncomputable def multiscaleStopGlobalColor (R : ℕ) : ℤ × ℤ → ZMod 3 := fun z =>
  if z ∈ diamond R then (repeatedConeHeight R z : ZMod 3) else alternatingColor 0 1 z

lemma multiscaleStopGlobalColor_proper {R : ℕ} (hR : Even R) :
    IsProperColoring (multiscaleStopGlobalColor R) := by
  rw [isProperColoring_iff_adjacent]
  intro z w hzw
  by_cases hz : z ∈ diamond R
  · by_cases hw : w ∈ diamond R
    · simpa only [multiscaleStopGlobalColor, if_pos hz, if_pos hw] using
        (isProperColoring_iff_adjacent _).mp
          (height_isProperColoring _ (repeatedConeHeight_isHeight R)) z w hzw
    · have hc : z ∈ repeatedCircuit R :=
        mem_repeatedCircuit_of_inside_outside hz hw hzw
      have hz0 : repeatedConeHeight R z = 0 := repeatedConeHeight_on_own_circuit hc
      simp only [multiscaleStopGlobalColor, if_pos hz, if_neg hw]
      rw [hz0, alternatingColor_one_of_adjacent_repeatedCircuit_even hR hc hzw]
      decide
  · by_cases hw : w ∈ diamond R
    · have hc : w ∈ repeatedCircuit R :=
        mem_repeatedCircuit_of_inside_outside hw hz (coloringAdjacent_symm hzw)
      have hw0 : repeatedConeHeight R w = 0 := repeatedConeHeight_on_own_circuit hc
      simp only [multiscaleStopGlobalColor, if_neg hz, if_pos hw]
      rw [hw0, alternatingColor_one_of_adjacent_repeatedCircuit_even hR hc
        (coloringAdjacent_symm hzw)]
      decide
    · simpa only [multiscaleStopGlobalColor, if_neg hz, if_neg hw] using
        alternatingColor_ne_of_adjacent (by decide : (0 : ZMod 3) ≠ 1) hzw

lemma multiscaleStopGlobalColor_of_mem {R : ℕ} {z : ℤ × ℤ} (hz : z ∈ diamond R) :
    multiscaleStopGlobalColor R z = (repeatedConeHeight R z : ZMod 3) := by
  simp [multiscaleStopGlobalColor, hz]

/-- An explicit successful-fibre representative at every even radius. -/
noncomputable def multiscaleStopBaseColoring {R : ℕ} (hR : Even R) :
    Coloring (multiscaleStopModel R) where
  val v := multiscaleStopGlobalColor R v.1
  property := by
    constructor
    · intro v w hvw
      exact proper_on_squareLattice_of_fullPlane (multiscaleStopGlobalColor_proper hR)
        v w hvw
    · intro v hv
      change v ∈ internalBoundary (diamond (R + 2)) at hv
      have hnot : v.1 ∉ diamond R := by
        intro hmem
        rw [mem_internalBoundary] at hv
        rw [mem_diamond] at hmem
        rcases hv with he | hn | hw | hs
        · apply he
          simp only [east, mem_diamond]
          omega
        · apply hn
          simp only [north, mem_diamond]
          omega
        · apply hw
          simp only [west, mem_diamond]
          omega
        · apply hs
          simp only [south, mem_diamond]
          omega
      simp [multiscaleStopGlobalColor, hnot]
      rfl

/-- The successful saturated event: each sample carries its own global height. -/
def MultiscaleStopEvent (R : ℕ) (c : Coloring (multiscaleStopModel R)) : Prop :=
  ∃ h : ℤ × ℤ → ℤ, IsHeight h ∧
    ∀ z (hz : z ∈ diamond R), h z = repeatedConeHeight R z ∧
      ((h z : ℤ) : ZMod 3) = c.1 (multiscaleStopVertex R z hz)

/-- The explicit spliced representative belongs to the successful event. -/
noncomputable def multiscaleStopFiberWitness {R : ℕ} (hR : Even R) :
    {c : Coloring (multiscaleStopModel R) // MultiscaleStopEvent R c} :=
  ⟨multiscaleStopBaseColoring hR, repeatedConeHeight R, repeatedConeHeight_isHeight R, by
    intro z hz
    refine ⟨rfl, ?_⟩
    exact (multiscaleStopGlobalColor_of_mem hz).symm⟩

noncomputable instance multiscaleStopFiberFintype (R : ℕ) :
    Fintype {c : Coloring (multiscaleStopModel R) // MultiscaleStopEvent R c} := by
  classical
  exact Subtype.fintype _

theorem multiscaleStopFiberNonempty {R : ℕ} (hR : Even R) :
    Nonempty {c : Coloring (multiscaleStopModel R) // MultiscaleStopEvent R c} :=
  ⟨multiscaleStopFiberWitness hR⟩

lemma multiscaleStopEvent_origin_ne_zero {R : ℕ}
    (hR : (R : ZMod 3) ≠ 0) {c : Coloring (multiscaleStopModel R)}
    (hc : MultiscaleStopEvent R c) : c.1 (multiscaleStopOrigin R) ≠ 0 := by
  obtain ⟨h, _hh, hspec⟩ := hc
  have hp := (hspec 0 multiscaleStopOrigin_mem).2
  rw [(hspec 0 multiscaleStopOrigin_mem).1] at hp
  have hv : multiscaleStopVertex R 0 multiscaleStopOrigin_mem = multiscaleStopOrigin R := rfl
  rw [hv] at hp
  rw [← hp]
  simpa [repeatedConeHeight] using hR

lemma multiscaleStop_eq_on_parent {R : ℕ} (hR : (R : ZMod 3) ≠ 0)
    {c d : Coloring (multiscaleStopModel R)} (hc : MultiscaleStopEvent R c)
    (hcd : restrict (multiscaleStopObservation R (multiscaleStopBranch R c)) c.1 =
      restrict (multiscaleStopObservation R (multiscaleStopBranch R c)) d.1)
    {z : ℤ × ℤ} (hz : z ∈ diamond R) :
    c.1 (multiscaleStopVertex R z hz) = d.1 (multiscaleStopVertex R z hz) := by
  have hn := multiscaleStopEvent_origin_ne_zero hR hc
  have h := congrFun hcd (multiscaleStopVertex R z hz)
  simpa [multiscaleStopBranch, hn, restrict,
    multiscaleStopObservation, hz, Function.comp_def] using h

/-- Success is stable on every selected stopped extension fibre. -/
theorem multiscaleStopEvent_saturated {R : ℕ} (hR : (R : ZMod 3) ≠ 0) :
    SaturatedAdaptiveEvent (multiscaleStopObservation R)
      (multiscaleStopBranch R) (MultiscaleStopEvent R) := by
  rintro c ⟨h, hh, hspec⟩ d hcd
  refine ⟨h, hh, ?_⟩
  intro z hz
  refine ⟨(hspec z hz).1, ?_⟩
  rw [(hspec z hz).2]
  exact multiscaleStop_eq_on_parent hR ⟨h, hh, hspec⟩ hcd hz

/-- The actual stopped extension-fibre law on the original finite colourings. -/
noncomputable def multiscaleStopLaw {R : ℕ} (hEven : Even R) :
    PMF (Coloring (multiscaleStopModel R)) := by
  let _ : Nonempty {c : Coloring (multiscaleStopModel R) // MultiscaleStopEvent R c} :=
    multiscaleStopFiberNonempty hEven
  exact saturatedAdaptiveResamplingLaw (multiscaleStopObservation R)
    (multiscaleStopBranch R) (MultiscaleStopEvent R)

/-- The normalized uniform law on the successful finite fibre. -/
noncomputable def multiscaleStopUniformLaw {R : ℕ} (hR : Even R) :
    PMF {c : Coloring (multiscaleStopModel R) // MultiscaleStopEvent R c} := by
  let _ : Nonempty {c : Coloring (multiscaleStopModel R) // MultiscaleStopEvent R c} :=
    multiscaleStopFiberNonempty hR
  exact PMF.uniformOfFintype _

/-- Exact disintegration of the actual stopped law at every admissible radius. -/
theorem multiscaleStopLaw_eq_map {R : ℕ} (hEven : Even R) (hR : (R : ZMod 3) ≠ 0) :
    multiscaleStopLaw hEven =
      (multiscaleStopUniformLaw hEven).map (fun c => c.1) := by
  let _ : Nonempty {c : Coloring (multiscaleStopModel R) // MultiscaleStopEvent R c} :=
    multiscaleStopFiberNonempty hEven
  simpa only [multiscaleStopLaw, multiscaleStopUniformLaw] using
    saturatedAdaptiveResamplingLaw_eq_map (multiscaleStopObservation R)
    (multiscaleStopBranch R) (MultiscaleStopEvent R)
    (multiscaleStopBranch_adaptive R) (multiscaleStopEvent_saturated hR)

/-- The literal stopped domain in the original finite volume. -/
def multiscaleStoppedDomain (R : ℕ) (c : Coloring (multiscaleStopModel R)) :
    Finset (ℤ × ℤ) :=
  if multiscaleStopBranch R c then diamond (R + 2) else diamond R

/-- On every successful sample the stopped history reveals exactly the parent. -/
@[simp] theorem multiscaleStoppedDomain_of_event {R : ℕ} (hR : (R : ZMod 3) ≠ 0)
    (c : {c : Coloring (multiscaleStopModel R) // MultiscaleStopEvent R c}) :
    multiscaleStoppedDomain R c.1 = diamond R := by
  simp [multiscaleStoppedDomain, multiscaleStopBranch,
    multiscaleStopEvent_origin_ne_zero hR c.2]

/-- The successful event has positive mass before conditioning.  This is a
 finite-volume positivity assertion only; no scale-uniform lower bound follows. -/
theorem multiscaleStop_event_mass_pos {R : ℕ} (hEven : Even R) :
    0 < (squareLatticeUniformLaw (diamond (R + 2))
      (by decide : (0 : ZMod 3) ≠ 1)).toOuterMeasure {c | MultiscaleStopEvent R c} := by
  let μ := squareLatticeUniformLaw (diamond (R + 2)) (by decide : (0 : ZMod 3) ≠ 1)
  have hpoint : 0 < μ (multiscaleStopBaseColoring hEven) := by
    change 0 < (PMF.uniformOfFintype (Coloring (multiscaleStopModel R)))
      (multiscaleStopBaseColoring hEven)
    rw [PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hsingle : μ (multiscaleStopBaseColoring hEven) = μ.toOuterMeasure
      {multiscaleStopBaseColoring hEven} :=
    (PMF.toOuterMeasure_apply_singleton _ _).symm
  have hle : μ.toOuterMeasure {multiscaleStopBaseColoring hEven} ≤
      μ.toOuterMeasure {c | MultiscaleStopEvent R c} :=
    μ.toOuterMeasure.mono (Set.singleton_subset_iff.mpr (multiscaleStopFiberWitness hEven).2)
  rw [← hsingle] at hle
  exact hpoint.trans_le hle

/-- Chosen full-plane height witness of each successful sample. -/
noncomputable def multiscaleStopHeight {R : ℕ}
    (c : {c : Coloring (multiscaleStopModel R) // MultiscaleStopEvent R c}) :
    ℤ × ℤ → ℤ := Classical.choose c.2

lemma multiscaleStopHeight_isHeight {R : ℕ}
    (c : {c : Coloring (multiscaleStopModel R) // MultiscaleStopEvent R c}) :
    IsHeight (multiscaleStopHeight c) := (Classical.choose_spec c.2).1

lemma multiscaleStopHeight_spec {R : ℕ}
    (c : {c : Coloring (multiscaleStopModel R) // MultiscaleStopEvent R c})
    (z : ℤ × ℤ) (hz : z ∈ diamond R) :
    multiscaleStopHeight c z = repeatedConeHeight R z ∧
      ((multiscaleStopHeight c z : ℤ) : ZMod 3) =
        c.1.1 (multiscaleStopVertex R z hz) :=
  (Classical.choose_spec c.2).2 z hz

lemma multiscaleStopHeight_agrees {R : ℕ}
    (c : {c : Coloring (multiscaleStopModel R) // MultiscaleStopEvent R c}) :
    MultiscaleConeAgreement R (multiscaleStopHeight c) := by
  intro z hz
  exact (multiscaleStopHeight_spec c z hz).1

/-- The total loss of the sample's own genuine full `N-1` child trace. -/
noncomputable def multiscaleFiberLoss (N : ℕ)
    (c : {c : Coloring (multiscaleStopModel (2 * N)) //
      MultiscaleStopEvent (2 * N) c}) : ℕ :=
  genuineTraceLoss (N - 1) (multiscaleConeParentOf (2 * N)
    (multiscaleStopHeight c) (multiscaleStopHeight_agrees c))

/-- Every successful sample has exactly the parent exponent as its full trace loss. -/
theorem multiscaleFiberLoss_eq (N : ℕ) (hN : 0 < N)
    (c : {c : Coloring (multiscaleStopModel (2 * N)) //
      MultiscaleStopEvent (2 * N) c}) :
    multiscaleFiberLoss N c = enclosedDyadicExponent (diamond (2 * N)) 0 := by
  exact (multiscale_genuineTrace_specs N hN (multiscaleStopHeight_agrees c)).2

/-- Every successful sample's own genuine domain trace is the full inward chain. -/
theorem multiscaleFiber_domainTrace (N : ℕ) (hN : 0 < N)
    (c : {c : Coloring (multiscaleStopModel (2 * N)) //
      MultiscaleStopEvent (2 * N) c}) :
    genuineDomainTrace (N - 1) (multiscaleConeParentOf (2 * N)
      (multiscaleStopHeight c) (multiscaleStopHeight_agrees c)) =
        inwardDiamonds (2 * N) (N - 1) := by
  exact (multiscale_genuineTrace_specs N hN (multiscaleStopHeight_agrees c)).1

/-- Extension of the trace loss to all original finite colourings. -/
noncomputable def multiscaleResampledLoss (N : ℕ)
    (c : Coloring (multiscaleStopModel (2 * N))) : ℕ :=
  if hc : MultiscaleStopEvent (2 * N) c then multiscaleFiberLoss N ⟨c, hc⟩ else 0

@[simp] theorem multiscaleResampledLoss_of_event {N : ℕ}
    {c : Coloring (multiscaleStopModel (2 * N))} (hc : MultiscaleStopEvent (2 * N) c)
    (hN : 0 < N) : multiscaleResampledLoss N c =
      enclosedDyadicExponent (diamond (2 * N)) 0 := by
  simp only [multiscaleResampledLoss, dif_pos hc]
  exact multiscaleFiberLoss_eq N hN ⟨c, hc⟩

@[simp] theorem multiscaleResampledLoss_on_fiber {N : ℕ}
    (c : {c : Coloring (multiscaleStopModel (2 * N)) //
      MultiscaleStopEvent (2 * N) c}) :
    multiscaleResampledLoss N c.1 = multiscaleFiberLoss N c := by
  simp [multiscaleResampledLoss, c.2]

/-- Exact exponential moment on the normalized successful fibre. -/
theorem multiscaleStopUniformLaw_exp_moment {N : ℕ} (hN : 0 < N)
    (hEven : Even (2 * N)) (t : ℝ) :
    Coupling.expect (multiscaleStopUniformLaw hEven)
      (fun c => Real.exp (t * (multiscaleFiberLoss N c : ℝ))) =
        Real.exp (t * (enclosedDyadicExponent (diamond (2 * N)) 0 : ℝ)) := by
  let _ : Nonempty {c : Coloring (multiscaleStopModel (2 * N)) //
      MultiscaleStopEvent (2 * N) c} := multiscaleStopFiberNonempty hEven
  rw [multiscaleStopUniformLaw, expect_uniformOfFintype]
  simp [multiscaleFiberLoss_eq N hN]

/-- **Exact exponential moment under the actual stopped original-colouring law.**
The statistic is the sum of dyadic decrements of all `N-1` genuine children. -/
theorem multiscaleStopLaw_exp_moment {N : ℕ} (hN : 0 < N)
    (hEven : Even (2 * N)) (hR : ((2 * N : ℕ) : ZMod 3) ≠ 0) (t : ℝ) :
    Coupling.expect (multiscaleStopLaw hEven)
      (fun c => Real.exp (t * (multiscaleResampledLoss N c : ℝ))) =
        Real.exp (t * (enclosedDyadicExponent (diamond (2 * N)) 0 : ℝ)) := by
  let _ : Nonempty {c : Coloring (multiscaleStopModel (2 * N)) //
      MultiscaleStopEvent (2 * N) c} := multiscaleStopFiberNonempty hEven
  have hcomp := Coupling.expect_comp_of_map
    (multiscaleStopUniformLaw hEven) (multiscaleStopLaw hEven)
    (fun c => c.1) (multiscaleStopLaw_eq_map hEven hR).symm
    (fun c => Real.exp (t * (multiscaleResampledLoss N c : ℝ)))
  rw [← hcomp]
  simp only [multiscaleResampledLoss_on_fiber]
  exact multiscaleStopUniformLaw_exp_moment hN hEven t

/-- An explicit unbounded subfamily: radius `6*k+4`, with nonzero centre colour. -/
def amplifiedRadius (k : ℕ) : ℕ := 6 * k + 4

lemma amplifiedRadius_eq (k : ℕ) : amplifiedRadius k = 2 * (3 * k + 2) := by
  unfold amplifiedRadius
  omega

lemma amplifiedRadius_even (k : ℕ) : Even (amplifiedRadius k) := by
  refine ⟨3 * k + 2, ?_⟩
  unfold amplifiedRadius
  omega

lemma amplifiedRadius_two_mul_even (k : ℕ) : Even (2 * (3 * k + 2)) := by
  rw [← amplifiedRadius_eq]
  exact amplifiedRadius_even k

lemma amplifiedRadius_color_ne_zero (k : ℕ) : (amplifiedRadius k : ZMod 3) ≠ 0 := by
  have hmod : amplifiedRadius k % 3 = 1 := by
    unfold amplifiedRadius
    omega
  have hval : (amplifiedRadius k : ZMod 3) = 1 := by
    calc
      (amplifiedRadius k : ZMod 3) = ((amplifiedRadius k % 3 : ℕ) : ZMod 3) :=
        (ZMod.natCast_mod (amplifiedRadius k) 3).symm
      _ = 1 := by rw [hmod]; rfl
  rw [hval]
  decide

lemma amplifiedRadius_two_mul_color_ne_zero (k : ℕ) :
    ((2 * (3 * k + 2) : ℕ) : ZMod 3) ≠ 0 := by
  rw [← amplifiedRadius_eq]
  exact amplifiedRadius_color_ne_zero k

/-- The actual stopped law of the explicit scale-indexed family. -/
noncomputable def amplifiedStoppedLaw (k : ℕ) :
    PMF (Coloring (multiscaleStopModel (2 * (3 * k + 2)))) :=
  multiscaleStopLaw (amplifiedRadius_two_mul_even k)

/-- The full chain has `3*k+1` genuine inward children at scale `k`. -/
theorem amplified_domainTrace_length (k : ℕ)
    (c : {c : Coloring (multiscaleStopModel (2 * (3 * k + 2))) //
      MultiscaleStopEvent (2 * (3 * k + 2)) c}) :
    (genuineDomainTrace (3 * k + 1) (multiscaleConeParentOf (2 * (3 * k + 2))
      (multiscaleStopHeight c) (multiscaleStopHeight_agrees c))).length = 3 * k + 1 := by
  have hfuel : 3 * k + 1 = 3 * k + 2 - 1 := by omega
  rw [hfuel, multiscaleFiber_domainTrace (3 * k + 2) (by omega) c]
  exact inwardDiamonds_length _ _

/-- Exact scale-indexed stopped exponential moment; no fixed-radius restriction. -/
theorem amplifiedStoppedLaw_exp_moment (k : ℕ) (t : ℝ) :
    Coupling.expect (amplifiedStoppedLaw k)
      (fun c => Real.exp (t * (multiscaleResampledLoss (3 * k + 2) c : ℝ))) =
        Real.exp (t * (enclosedDyadicExponent
          (diamond (2 * (3 * k + 2))) 0 : ℝ)) := by
  exact multiscaleStopLaw_exp_moment (N := 3 * k + 2) (by omega)
    (amplifiedRadius_two_mul_even k) (amplifiedRadius_two_mul_color_ne_zero k) t

/-- The amplified subfamily has arbitrarily large exact loss exponents. -/
theorem le_amplified_exponent (j : ℕ) :
    j ≤ enclosedDyadicExponent (diamond (2 * (3 * 2 ^ j + 2))) 0 := by
  apply le_enclosedDyadicExponent
  apply (vertexBox_subset_diamond_iff (2 ^ j) (2 * (3 * 2 ^ j + 2))).mpr
  have hp : 0 < 2 ^ j := Nat.pow_pos (by omega)
  omega

/-- A directly computable scale-uniform exponential-moment lower bound on the
unbounded subfamily.  Only the law at one scale occurs; no independence or
product of conditional probabilities is used. -/
theorem amplifiedStoppedLaw_exp_moment_lower (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t * (j : ℝ)) ≤ Coupling.expect (amplifiedStoppedLaw (2 ^ j))
      (fun c => Real.exp (t * (multiscaleResampledLoss (3 * 2 ^ j + 2) c : ℝ))) := by
  rw [amplifiedStoppedLaw_exp_moment]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ht
  exact_mod_cast le_amplified_exponent j

end
end SquareIce.RaySpinka
