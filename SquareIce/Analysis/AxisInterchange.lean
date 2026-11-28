import SquareIce.Analysis.ReversibleHeightIdentity
import SquareIce.TorusLimit.BalancedPlaneE1

/-!
# Square-axis interchange on the actual full-plane `L²` carrier

Transposition is treated only through an explicitly supplied measure-preserving
hypothesis. Its composition operator is an involutory linear-isometry
equivalence, intertwines spatial translations and the literal generator, and
sends the raw drift component `phi i` to `phi (axisSwap i)`. In particular no
sign is inserted into the raw drift identity. The signed normalized-height
identity is a separate fact and is not used to transport these operators.

Reversible resolvents are transported by uniqueness for `lambda I - S`; the
full nonreversible resolvent is treated separately by uniqueness for
`lambda I - G`. No weighted norm, stopping-time estimate, or small-mass
statement is assumed.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.Analysis.AxisInterchange

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Analysis.DissipativeSkewPair

noncomputable section

/-- Swapping the two lattice coordinates is an involution. -/
@[simp] lemma swapPoint_swapPoint (x : Lattice) : swapPoint (swapPoint x) = x := rfl

/-- Transposition sends a coordinate step to the step on the swapped axis. -/
@[simp] lemma swapPoint_step (i : Axis) : swapPoint (step i) = step (axisSwap i) := by
  fin_cases i <;> rfl

@[simp] lemma swapPoint_neg (x : Lattice) : swapPoint (-x) = -swapPoint x := rfl

/-- Environment translation and transposition commute after swapping the
translation vector. -/
lemma transpose_translate (z : Lattice) (ω : Environment) :
    transposeEnvironment (translate z ω) =
      translate (swapPoint z) (transposeEnvironment ω) := by
  apply Environment.ext <;> funext x <;> rcases x with ⟨x, y⟩ <;> rfl

/-- The equivalent covariance form used for composition on observables. -/
lemma translate_transpose (z : Lattice) (ω : Environment) :
    translate z (transposeEnvironment ω) =
      transposeEnvironment (translate (swapPoint z) ω) := by
  symm
  simpa only [swapPoint_swapPoint] using transpose_translate (swapPoint z) ω

/-- Raw oriented arrows simply switch axes, with no orientation sign. -/
@[simp] lemma arrow_transpose (i : Axis) (ω : Environment) (x : Lattice) :
    arrow i (transposeEnvironment ω) x = arrow (axisSwap i) ω (swapPoint x) := by
  fin_cases i <;> rfl

/-- The original physical drift switches axes without acquiring a sign. -/
lemma drift_transpose (i : Axis) (ω : Environment) :
    drift i (transposeEnvironment ω) = drift (axisSwap i) ω := by
  fin_cases i <;> rfl

/-- The literal forward rate switches axes without acquiring a sign. -/
lemma forwardRate_transpose (i : Axis) (ω : Environment) :
    forwardRate i (transposeEnvironment ω) = forwardRate (axisSwap i) ω := by
  fin_cases i <;> rfl

/-- The literal backward rate switches axes, including its backward arrow. -/
lemma backwardRate_transpose (i : Axis) (ω : Environment) :
    backwardRate i (transposeEnvironment ω) = backwardRate (axisSwap i) ω := by
  fin_cases i <;> rfl

/-- Composition with transposition on the genuine complex `L²` space. -/
noncomputable def transposeL (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π) : D.H →L[ℂ] D.H :=
  (Lp.compMeasurePreservingₗᵢ ℂ transposeEnvironment hT).toContinuousLinearMap

lemma coeFn_transposeL (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π) (v : D.H) :
    transposeL D hT v =ᵐ[D.π] fun ω => v (transposeEnvironment ω) := by
  exact Lp.coeFn_compMeasurePreserving v hT

@[simp] lemma norm_transposeL (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π) (v : D.H) :
    ‖transposeL D hT v‖ = ‖v‖ :=
  Lp.norm_compMeasurePreserving v hT

/-- Pull an almost-everywhere property back through transposition. -/
lemma ae_transpose (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π)
    {P : Environment → Prop} (h : ∀ᵐ ω ∂D.π, P ω) :
    ∀ᵐ ω ∂D.π, P (transposeEnvironment ω) :=
  hT.quasiMeasurePreserving.tendsto_ae.eventually h

/-- The `L²` composition operator is involutive. -/
@[simp] lemma transposeL_transposeL (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π) (v : D.H) :
    transposeL D hT (transposeL D hT v) = v := by
  apply Lp.ext
  filter_upwards [coeFn_transposeL D hT (transposeL D hT v),
    ae_transpose D hT (coeFn_transposeL D hT v)] with ω houter hinner
  rw [houter, hinner, transposeEnvironment_transposeEnvironment]

/-- Transposition as a surjective linear isometry, hence a unitary equivalence
on the actual Hilbert space. -/
noncomputable def transposeUnitary (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π) : D.H ≃ₗᵢ[ℂ] D.H :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ transposeEnvironment hT)
    (fun v => ⟨transposeL D hT v, transposeL_transposeL D hT v⟩)

@[simp] lemma transposeUnitary_apply (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π) (v : D.H) :
    transposeUnitary D hT v = transposeL D hT v := rfl

@[simp] lemma transposeUnitary_symm_apply (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π) (v : D.H) :
    (transposeUnitary D hT).symm v = transposeL D hT v := by
  apply (transposeUnitary D hT).injective
  rw [(transposeUnitary D hT).apply_symm_apply]
  exact (transposeL_transposeL D hT v).symm

/-- The composition operator preserves the complex inner product. -/
lemma inner_transposeL (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π) (v w : D.H) :
    ⟪transposeL D hT v, transposeL D hT w⟫_ℂ = ⟪v, w⟫_ℂ := by
  exact (transposeUnitary D hT).inner_map_map v w

/-- Translation covariance of the actual `L²` transposition operator. -/
lemma transposeL_translateL (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π)
    (z : Lattice) (v : D.H) :
    transposeL D hT (D.translateL z v) =
      D.translateL (swapPoint z) (transposeL D hT v) := by
  apply Lp.ext
  filter_upwards [coeFn_transposeL D hT (D.translateL z v),
    ae_transpose D hT (D.coeFn_translateL z v),
    D.coeFn_translateL (swapPoint z) (transposeL D hT v),
    D.ae_translate (swapPoint z) (coeFn_transposeL D hT v)]
    with ω hleft hleftTrans hright hrightTrans
  rw [hleft, hleftTrans, hright, hrightTrans, ← translate_transpose]

/-- The raw `L²` drift switches axes with no inserted sign. -/
lemma transposeL_phi (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π) (i : Axis) :
    transposeL D hT (D.phi i) = D.phi (axisSwap i) := by
  apply Lp.ext
  filter_upwards [coeFn_transposeL D hT (D.phi i),
    ae_transpose D hT (D.coeFn_phi i), D.coeFn_phi (axisSwap i)]
    with ω hleft hdrift hright
  rw [hleft, hdrift, hright]
  exact drift_transpose i ω

/-- Transposition intertwines forward-rate multiplication after swapping the
axis, for every vector in `D.H`. -/
lemma transposeL_forwardMultiplier (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π) (i : Axis) (v : D.H) :
    transposeL D hT (D.mulL (D.forwardMultiplier i) v) =
      D.mulL (D.forwardMultiplier (axisSwap i)) (transposeL D hT v) := by
  apply Lp.ext
  filter_upwards [coeFn_transposeL D hT (D.mulL (D.forwardMultiplier i) v),
    ae_transpose D hT (D.coeFn_forwardMultiplier i v),
    D.coeFn_forwardMultiplier (axisSwap i) (transposeL D hT v),
    coeFn_transposeL D hT v] with ω hleft hmul hright htranspose
  rw [hleft, hmul, hright, htranspose, forwardRate_transpose]

/-- The same multiplier covariance for the literal backward rate. -/
lemma transposeL_backwardMultiplier (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π) (i : Axis) (v : D.H) :
    transposeL D hT (D.mulL (D.backwardMultiplier i) v) =
      D.mulL (D.backwardMultiplier (axisSwap i)) (transposeL D hT v) := by
  apply Lp.ext
  filter_upwards [coeFn_transposeL D hT (D.mulL (D.backwardMultiplier i) v),
    ae_transpose D hT (D.coeFn_backwardMultiplier i v),
    D.coeFn_backwardMultiplier (axisSwap i) (transposeL D hT v),
    coeFn_transposeL D hT v] with ω hleft hmul hright htranspose
  rw [hleft, hmul, hright, htranspose, backwardRate_transpose]

/-- The actual positive jump operator, including its rate, switches axes. -/
lemma transposeL_B (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π) (i : Axis) (v : D.H) :
    transposeL D hT (D.B i v) = D.B (axisSwap i) (transposeL D hT v) := by
  apply Lp.ext
  filter_upwards [coeFn_transposeL D hT (D.B i v),
    ae_transpose D hT (D.coeFn_B i v),
    D.coeFn_B (axisSwap i) (transposeL D hT v),
    D.ae_translate (step (axisSwap i)) (coeFn_transposeL D hT v)]
    with ω hleft hB hright htranspose
  rw [hleft, hB, hright, htranspose, forwardRate_transpose,
    translate_transpose, swapPoint_step]

/-- The actual backward jump operator, including its backward shift, switches
axes with no extra sign. -/
lemma transposeL_C (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π) (i : Axis) (v : D.H) :
    transposeL D hT (D.C i v) = D.C (axisSwap i) (transposeL D hT v) := by
  apply Lp.ext
  filter_upwards [coeFn_transposeL D hT (D.C i v),
    ae_transpose D hT (D.coeFn_C i v),
    D.coeFn_C (axisSwap i) (transposeL D hT v),
    D.ae_translate (-step (axisSwap i)) (coeFn_transposeL D hT v)]
    with ω hleft hC hright htranspose
  rw [hleft, hC, hright, htranspose, backwardRate_transpose,
    translate_transpose, swapPoint_neg, swapPoint_step]

/-- The complete physical environment generator commutes with transposition.
The two coordinate terms are exchanged; no reversible approximation is used. -/
lemma transposeL_G (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π) (v : D.H) :
    transposeL D hT (D.G v) = D.G (transposeL D hT v) := by
  unfold G
  simp only [add_apply, sub_apply, map_add, map_sub, Fin.sum_univ_two,
    transposeL_B, transposeL_C, transposeL_forwardMultiplier,
    transposeL_backwardMultiplier, show axisSwap 0 = 1 from rfl,
    show axisSwap 1 = 0 from rfl]
  abel

/-- The exact symmetric part commutes with transposition.  This is proved from
its canonical explicit nearest-neighbor form, independently of the raw-drift
sign convention. -/
lemma symmetricPart_transpose (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π) (v : D.H) :
    D.symmetricPart (transposeL D hT v) =
      transposeL D hT (D.symmetricPart v) := by
  rw [D.symmetricPart_eq_explicit, D.symmetricPart_eq_explicit]
  unfold explicitSymmetric
  simp only [smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, map_smul, map_add, map_sub,
    transposeL_translateL, Fin.sum_univ_two, swapPoint_neg, swapPoint_step,
    show axisSwap 0 = 1 from rfl, show axisSwap 1 = 0 from rfl]
  module

/-- Uniqueness of the positive-mass reversible resolvent, applied to the
transposed source. -/
lemma hInverse_transpose (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π)
    {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    (D.dissipativeSkewPair.hEquiv hlambda).symm (transposeL D hT f) =
      transposeL D hT ((D.dissipativeSkewPair.hEquiv hlambda).symm f) := by
  let P := D.dissipativeSkewPair
  apply (P.H_bijective hlambda).1
  change P.H lambda ((P.hEquiv hlambda).symm (transposeL D hT f)) =
    P.H lambda (transposeL D hT ((P.hEquiv hlambda).symm f))
  rw [P.H_apply_inverse hlambda]
  change transposeL D hT f =
    (lambda : ℂ) • transposeL D hT ((P.hEquiv hlambda).symm f) -
      D.symmetricPart (transposeL D hT ((P.hEquiv hlambda).symm f))
  rw [symmetricPart_transpose, ← map_smul, ← map_sub]
  change _ = transposeL D hT (P.H lambda ((P.hEquiv hlambda).symm f))
  rw [P.H_apply_inverse hlambda]

/-- Reversible dual energy is invariant under the actual transpose unitary. -/
lemma hMinusEnergy_transpose (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π)
    {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    D.dissipativeSkewPair.hMinusEnergy hlambda (transposeL D hT f) =
      D.dissipativeSkewPair.hMinusEnergy hlambda f := by
  rw [DissipativeSkewPair.hMinusEnergy, DissipativeSkewPair.hMinusEnergy,
    hInverse_transpose]
  exact congrArg re (inner_transposeL D hT f
    ((D.dissipativeSkewPair.hEquiv hlambda).symm f))

/-- The mass-function form of the same reversible energy transport. -/
lemma dualEnergyAtMass_transpose (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π)
    {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    D.dissipativeSkewPair.dualEnergyAtMass (transposeL D hT f) lambda =
      D.dissipativeSkewPair.dualEnergyAtMass f lambda := by
  let P := D.dissipativeSkewPair
  rw [P.dualEnergyAtMass_eq_hMinusEnergy hlambda,
    P.dualEnergyAtMass_eq_hMinusEnergy hlambda]
  exact hMinusEnergy_transpose D hT hlambda f

/-- Raw drift reversible energies switch exactly to the swapped axis. -/
lemma hMinusEnergy_phi_axisSwap (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π)
    {lambda : ℝ} (hlambda : 0 < lambda) (i : Axis) :
    D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi (axisSwap i)) =
      D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) := by
  simpa only [transposeL_phi] using hMinusEnergy_transpose D hT hlambda (D.phi i)

/-- The same axis interchange for `dualEnergyAtMass`. -/
lemma dualEnergyAtMass_phi_axisSwap (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π)
    {lambda : ℝ} (hlambda : 0 < lambda) (i : Axis) :
    D.dissipativeSkewPair.dualEnergyAtMass (D.phi (axisSwap i)) lambda =
      D.dissipativeSkewPair.dualEnergyAtMass (D.phi i) lambda := by
  simpa only [transposeL_phi] using dualEnergyAtMass_transpose D hT hlambda (D.phi i)

/-- The ideal real-energy wrapper of one original drift component switches
axes at every positive mass. -/
lemma reversibleEnergy_axisSwap (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π)
    {lambda : ℝ} (hlambda : 0 < lambda) (i : Axis) :
    ReversibleHeightIdentity.reversibleEnergy D (axisSwap i) lambda =
      ReversibleHeightIdentity.reversibleEnergy D i lambda := by
  exact dualEnergyAtMass_phi_axisSwap D hT hlambda i

/-- Uniqueness of the full dissipative-skew resolvent also transports the
nonreversible resolvent, separately from the symmetric-resolvent theorem. -/
lemma resolventEquiv_transpose (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π)
    {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    D.resolventEquiv hlambda (transposeL D hT f) =
      transposeL D hT (D.resolventEquiv hlambda f) := by
  apply (D.lambda_sub_G_bijective hlambda).1
  rw [D.resolventEquiv_spec]
  change transposeL D hT f =
    (lambda : ℂ) • transposeL D hT (D.resolventEquiv hlambda f) -
      D.G (transposeL D hT (D.resolventEquiv hlambda f))
  rw [← transposeL_G, ← map_smul, ← map_sub]
  change _ = transposeL D hT
    (((lambda : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G)
      (D.resolventEquiv hlambda f))
  rw [D.resolventEquiv_spec]

/-- The original full (nonreversible) massive response is also transported.
This is a fixed-positive-mass equality, not a small-mass asymptotic. -/
lemma massiveResponse_transpose (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π)
    {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    D.massiveResponse hlambda (transposeL D hT f) =
      D.massiveResponse hlambda f := by
  rw [D.massiveResponse_eq_two_re_inner hlambda,
    D.massiveResponse_eq_two_re_inner hlambda, resolventEquiv_transpose]
  exact congrArg (fun z : ℂ => 2 * re z)
    (inner_transposeL D hT f (D.resolventEquiv hlambda f))

/-- Fixed-mass full responses of the two raw drift components coincide. -/
lemma massiveResponse_phi_axisSwap (D : StationaryModel)
    (hT : MeasurePreserving transposeEnvironment D.π D.π)
    {lambda : ℝ} (hlambda : 0 < lambda) (i : Axis) :
    D.massiveResponse hlambda (D.phi (axisSwap i)) =
      D.massiveResponse hlambda (D.phi i) := by
  simpa only [transposeL_phi] using massiveResponse_transpose D hT hlambda (D.phi i)

end

end SquareIce.Analysis.AxisInterchange
