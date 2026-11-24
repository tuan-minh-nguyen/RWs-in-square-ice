import SquareIce.TorusLimit.FlatStarComponentSigns
import SquareIce.TorusLimit.HeightCylinderIdentification

/-!
# Remote finite-height cylinders on the actual flat-star sector

The periodized flat-star flip changes one whole residue class.  It therefore
must not be treated as a finite-support flip in the plane.  Nevertheless, for
a fixed finite set `I` of height coordinates and a fixed centre `x`, all large
torus periods satisfy `vertexMod n z ≠ vertexMod n x` for `z ∈ I`, provided
`x ∉ I`.  The flip then fixes every event determined by the heights on `I`.

On the actual two-flat-star, zero-winding torus sector both residue flips thus
preserve such a remote event.  The four physical sign fibres over its
intersection with the flat-pair sector are equinumerous.  Fixed-clopen weak
convergence transports the resulting exact quarter law to every actual
zero-winding weak cluster point.

This is a sector-restricted expected-law statement.  It is not the
Ray--Spinka separated-region coupling, a quenched independence theorem, or a
proof of flat-sector positivity.  No radius, external-cone or loop estimate is
used; the required geometric input is only avoidance of the two centres by
the finite cylinder support and eventual residue separation.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.FlatStar

open InfiniteVolume EnvironmentCompact

noncomputable section

open Classical

set_option maxHeartbeats 300000

/-! ## Invariant fibres of a finite Boolean action -/

namespace FiniteSignAction

open SquareIce.FiniteSignAction

variable {Ω : Type*}

/-- A predicate invariant under every individual flip is invariant under the
whole finite-sign transformation, including its auxiliary list ordering. -/
lemma invariant_transform
    (D : SquareIce.FiniteSignAction.Data Bool Ω) (Q : Ω → Prop)
    (hQ : ∀ i ω, Q (D.flip i ω) ↔ Q ω) (b : Bool → Bool)
    (l : List Bool) (ω : Ω) : Q (D.transform b l ω) ↔ Q ω := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      change Q ((if b a then D.flip a else Equiv.refl Ω)
        (D.transform b l ω)) ↔ Q ω
      cases hba : b a
      · simpa [hba] using ih
      · simpa [hba] using (hQ a (D.transform b l ω)).trans ih

lemma invariant_flipBetween
    (D : SquareIce.FiniteSignAction.Data Bool Ω) (Q : Ω → Prop)
    (hQ : ∀ i ω, Q (D.flip i ω) ↔ Q ω) (s t : Bool → Bool) (ω : Ω) :
    Q (D.flipBetween s t ω) ↔ Q ω :=
  invariant_transform D Q hQ _ Finset.univ.toList ω

/-- The ordinary flip-between equivalence descends to any invariant remote
predicate, without changing its physical sign computation. -/
noncomputable def invariantSignFiberEquiv
    (D : SquareIce.FiniteSignAction.Data Bool Ω) (Q : Ω → Prop)
    (hQ : ∀ i ω, Q (D.flip i ω) ↔ Q ω) (s t : Bool → Bool) :
    {ω : {ω // Q ω} // D.sign ω.1 = s} ≃
      {ω : {ω // Q ω} // D.sign ω.1 = t} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter Q (fun ω => D.sign ω = s)).trans
    ((Equiv.subtypeEquiv (D.flipBetween s t) (fun ω =>
      (and_congr (invariant_flipBetween D Q hQ s t ω)
        (D.sign_flipBetween s t ω)).symm)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter Q (fun ω => D.sign ω = t)).symm)

lemma card_invariantSignFiber_eq [Fintype Ω]
    (D : SquareIce.FiniteSignAction.Data Bool Ω) (Q : Ω → Prop)
    (hQ : ∀ i ω, Q (D.flip i ω) ↔ Q ω) (s t : Bool → Bool) :
    Fintype.card {ω : {ω // Q ω} // D.sign ω.1 = s} =
      Fintype.card {ω : {ω // Q ω} // D.sign ω.1 = t} :=
  Fintype.card_congr (invariantSignFiberEquiv D Q hQ s t)

lemma card_invariant_signFiber_decomposition [Fintype Ω]
    (D : SquareIce.FiniteSignAction.Data Bool Ω) (Q : Ω → Prop) :
    Fintype.card {ω // Q ω} =
      ∑ s : Bool → Bool,
        Fintype.card {ω : {ω // Q ω} // D.sign ω.1 = s} := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset {ω // Q ω}))
    (t := (Finset.univ : Finset (Bool → Bool)))
    (f := fun ω : {ω // Q ω} => D.sign ω.1) (by simp [Set.MapsTo])
  simpa only [Finset.card_univ, ← Fintype.card_subtype] using h

/-- Four equally large physical sign fibres persist after intersecting with
any flip-invariant remote predicate.  Empty predicates are allowed. -/
theorem card_invariant_eq_four_mul_signFiber [Fintype Ω]
    (D : SquareIce.FiniteSignAction.Data Bool Ω) (Q : Ω → Prop)
    (hQ : ∀ i ω, Q (D.flip i ω) ↔ Q ω) (s : Bool → Bool) :
    Fintype.card {ω // Q ω} =
      4 * Fintype.card {ω : {ω // Q ω} // D.sign ω.1 = s} := by
  rw [card_invariant_signFiber_decomposition D Q]
  calc
    (∑ t : Bool → Bool,
        Fintype.card {ω : {ω // Q ω} // D.sign ω.1 = t}) =
        ∑ _t : Bool → Bool,
          Fintype.card {ω : {ω // Q ω} // D.sign ω.1 = s} := by
      apply Finset.sum_congr rfl
      intro t ht
      exact card_invariantSignFiber_eq D Q hQ t s
    _ = _ := by
      simp [Fintype.card_bool]

end FiniteSignAction

/-! ## Eventual remoteness of a fixed finite height support -/

/-- On every cofinal torus sequence, all coordinates of one fixed finite set
avoid the residue class of a centre outside that set. -/
theorem eventually_residueAvoidance
    (I : Finset Lattice) (x : Lattice) (hx : x ∉ I)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ∀ᶠ k : ℕ in atTop, ∀ z ∈ I,
      vertexMod (2 * (φ k + 1)) z ≠ vertexMod (2 * (φ k + 1)) x := by
  apply (I.eventually_all).2
  intro z hz
  have hzx : z ≠ x := by
    intro hzx
    subst z
    exact hx hz
  exact hφ.eventually (eventually_vertexMod_ne z x hzx)

/-- A periodized first-centre flip fixes all heights on a support avoiding
that centre's residue class. -/
lemma normalizedHeight_periodicLift_flipFirst_eqOn
    (n : ℕ) [NeZero n] {I : Finset Lattice} {x y : Lattice}
    (hsep : ∀ z ∈ I, vertexMod n z ≠ vertexMod n x)
    (ω : TwoFlatStarEnvironment n x y) :
    ∀ z ∈ I, normalizedHeight (periodicLift (flipFirst n ω).1.1) z =
      normalizedHeight (periodicLift ω.1.1) z := by
  intro z hz
  rw [normalizedHeight_periodicLift_eq_zeroWindingHeight,
    normalizedHeight_periodicLift_eq_zeroWindingHeight,
    zeroWindingHeight_flipFirst, negateAtOfFlatStar_apply]
  exact if_neg (hsep z hz)

/-- The same statement for the second physical flip. -/
lemma normalizedHeight_periodicLift_flipSecond_eqOn
    (n : ℕ) [NeZero n] {I : Finset Lattice} {x y : Lattice}
    (hsep : ∀ z ∈ I, vertexMod n z ≠ vertexMod n y)
    (ω : TwoFlatStarEnvironment n x y) :
    ∀ z ∈ I, normalizedHeight (periodicLift (flipSecond n ω).1.1) z =
      normalizedHeight (periodicLift ω.1.1) z := by
  intro z hz
  rw [normalizedHeight_periodicLift_eq_zeroWindingHeight,
    normalizedHeight_periodicLift_eq_zeroWindingHeight,
    zeroWindingHeight_flipSecond, negateAtOfFlatStar_apply]
  exact if_neg (hsep z hz)

/-- Any height-local event with a support avoiding the first residue class is
fixed by the first actual component flip. -/
lemma mem_flipFirst_remote_iff
    (n : ℕ) [NeZero n] (I : Finset Lattice) (C : Set Environment)
    (hlocal : ∀ ω η, (∀ z ∈ I,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    {x y : Lattice}
    (hsep : ∀ z ∈ I, vertexMod n z ≠ vertexMod n x)
    (ω : TwoFlatStarEnvironment n x y) :
    periodicLift (flipFirst n ω).1.1 ∈ C ↔ periodicLift ω.1.1 ∈ C :=
  hlocal _ _ (normalizedHeight_periodicLift_flipFirst_eqOn n hsep ω)

/-- The corresponding invariance for the second flip. -/
lemma mem_flipSecond_remote_iff
    (n : ℕ) [NeZero n] (I : Finset Lattice) (C : Set Environment)
    (hlocal : ∀ ω η, (∀ z ∈ I,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    {x y : Lattice}
    (hsep : ∀ z ∈ I, vertexMod n z ≠ vertexMod n y)
    (ω : TwoFlatStarEnvironment n x y) :
    periodicLift (flipSecond n ω).1.1 ∈ C ↔ periodicLift ω.1.1 ∈ C :=
  hlocal _ _ (normalizedHeight_periodicLift_flipSecond_eqOn n hsep ω)

/-! ## The finite-volume remote four-state law -/

/-- The sign field is definitionally the already established physical sign;
exposing this projection avoids unfolding the flip fields in later proofs. -/
@[simp] lemma twoFlatStarSignData_sign_apply
    (n : ℕ) [NeZero n] (x y : Lattice)
    (ω : TwoFlatStarEnvironment n x y) :
    (twoFlatStarSignData n x y).sign ω = physicalSign n ω := rfl

@[simp] lemma physicalSign_eq_PhysicalSignsAt
    (n : ℕ) [NeZero n] (x y : Lattice)
    (ω : TwoFlatStarEnvironment n x y) :
    physicalSign n ω = PhysicalSignsAt (zeroWindingHeight ω.1).1.1 x y := by
  funext i
  cases i <;> rfl

/- The generic four-fibre theorem is applied directly to
`twoFlatStarSignData` below. -/
private noncomputable def signedRemoteFiberEquiv
    (n : ℕ) [NeZero n] (x y : Lattice)
    (Q : ZeroWindingEnvironment n → Prop) (s : Bool → Bool) :
    {ω : ZeroWindingEnvironment n //
      FlatSignedCertificateAt n (zeroWindingHeight ω).1.1 x y s ∧ Q ω} ≃
      {a : {ω : TwoFlatStarEnvironment n x y // Q ω.1} //
        (twoFlatStarSignData n x y).sign a.1 = s} where
  toFun ω := ⟨⟨⟨ω.1, ω.2.1.1⟩, ω.2.2⟩, by
    simpa only [twoFlatStarSignData_sign_apply, physicalSign_eq_PhysicalSignsAt] using
      ω.2.1.2⟩
  invFun a := ⟨a.1.1.1, ⟨⟨a.1.1.2, by
    simpa only [twoFlatStarSignData_sign_apply, physicalSign_eq_PhysicalSignsAt] using
      a.2⟩, a.1.2⟩⟩
  left_inv ω := rfl
  right_inv a := rfl

/-- Exact finite sums on the original zero-winding state space, with the
remote predicate still written as actual periodic-lift membership. -/
theorem sum_zeroWinding_flatSigned_remote_eq_quarter_flatPair_remote
    (n : ℕ) [NeZero n] (I : Finset Lattice) (C : Set Environment)
    (hlocal : ∀ ω η, (∀ z ∈ I,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    (x y : Lattice)
    (hsepX : ∀ z ∈ I, vertexMod n z ≠ vertexMod n x)
    (hsepY : ∀ z ∈ I, vertexMod n z ≠ vertexMod n y)
    (s : Bool → Bool) :
    (∑ ω : ZeroWindingEnvironment n,
      if FlatSignedCertificateAt n (zeroWindingHeight ω).1.1 x y s ∧
          periodicLift ω.1 ∈ C then (1 : ℝ) else 0) =
      (1 / 4 : ℝ) * ∑ ω : ZeroWindingEnvironment n,
        if FlatPairCertificateAt n (zeroWindingHeight ω).1.1 x y ∧
          periodicLift ω.1 ∈ C then (1 : ℝ) else 0 := by
  let Q : ZeroWindingEnvironment n → Prop := fun ω => periodicLift ω.1 ∈ C
  let Q' : TwoFlatStarEnvironment n x y → Prop := fun ω => Q ω.1
  have hQ : ∀ i (ω : TwoFlatStarEnvironment n x y),
      Q' ((twoFlatStarSignData n x y).flip i ω) ↔ Q' ω := by
    intro i ω
    cases i
    · exact mem_flipSecond_remote_iff n I C hlocal hsepY ω
    · exact mem_flipFirst_remote_iff n I C hlocal hsepX ω
  have hc : Fintype.card {ω : TwoFlatStarEnvironment n x y // Q' ω} =
      4 * Fintype.card {ω : {ω : TwoFlatStarEnvironment n x y // Q' ω} //
        (twoFlatStarSignData n x y).sign ω.1 = s} :=
    FiniteSignAction.card_invariant_eq_four_mul_signFiber
      (twoFlatStarSignData n x y) Q' hQ s
  have hcS : Fintype.card {ω : ZeroWindingEnvironment n //
      FlatSignedCertificateAt n (zeroWindingHeight ω).1.1 x y s ∧ Q ω} =
      Fintype.card {a : {ω : TwoFlatStarEnvironment n x y // Q ω.1} //
        (twoFlatStarSignData n x y).sign a.1 = s} :=
    Fintype.card_congr (signedRemoteFiberEquiv n x y Q s)
  have hcP : Fintype.card {ω : TwoFlatStarEnvironment n x y // Q ω.1} =
      Fintype.card {ω : ZeroWindingEnvironment n //
        FlatPairCertificateAt n (zeroWindingHeight ω).1.1 x y ∧ Q ω} :=
    Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun ω : ZeroWindingEnvironment n =>
        FlatPairCertificateAt n (zeroWindingHeight ω).1.1 x y) Q)
  rw [sum_ite_one_eq_card_subtype, sum_ite_one_eq_card_subtype]
  change ((Fintype.card {ω : ZeroWindingEnvironment n //
    FlatSignedCertificateAt n (zeroWindingHeight ω).1.1 x y s ∧ Q ω} : ℝ)) = _
  have hcS' : (Fintype.card {ω : ZeroWindingEnvironment n //
      FlatSignedCertificateAt n (zeroWindingHeight ω).1.1 x y s ∧ Q ω} : ℝ) =
      (Fintype.card {a : {ω : TwoFlatStarEnvironment n x y // Q ω.1} //
        (twoFlatStarSignData n x y).sign a.1 = s} : ℝ) := by exact_mod_cast hcS
  have hcP' : (Fintype.card {ω : TwoFlatStarEnvironment n x y // Q ω.1} : ℝ) =
      (Fintype.card {ω : ZeroWindingEnvironment n //
        FlatPairCertificateAt n (zeroWindingHeight ω).1.1 x y ∧ Q ω} : ℝ) := by
    exact_mod_cast hcP
  have hc' : (Fintype.card {ω : TwoFlatStarEnvironment n x y // Q ω.1} : ℝ) =
      4 * (Fintype.card {a : {ω : TwoFlatStarEnvironment n x y // Q ω.1} //
        (twoFlatStarSignData n x y).sign a.1 = s} : ℝ) := by exact_mod_cast hc
  change _ = (1 / 4 : ℝ) * (Fintype.card {ω : ZeroWindingEnvironment n //
    FlatPairCertificateAt n (zeroWindingHeight ω).1.1 x y ∧ Q ω} : ℝ)
  rw [← hcP', hcS']
  linarith

/-! ## Measure form and zero-winding cluster transport -/

/-- The finite signed event intersected with a remote height-local event. -/
def FiniteFlatSignedRemoteEvent (C : Set Environment) (n : ℕ)
    (x y : Lattice) (s : Bool → Bool) : Set Environment :=
  FiniteFlatSignedEvent n x y s ∩ C

/-- The finite flat-pair event intersected with the same remote event. -/
def FiniteFlatPairRemoteEvent (C : Set Environment) (n : ℕ)
    (x y : Lattice) : Set Environment :=
  FiniteFlatPairEvent n x y ∩ C

lemma isClopen_finiteFlatSignedRemoteEvent {C : Set Environment}
    (hC : IsClopen C) (n : ℕ) (x y : Lattice) (s : Bool → Bool) :
    IsClopen (FiniteFlatSignedRemoteEvent C n x y s) :=
  (isClopen_finiteFlatSignedEvent n x y s).inter hC

lemma isClopen_finiteFlatPairRemoteEvent {C : Set Environment}
    (hC : IsClopen C) (n : ℕ) (x y : Lattice) :
    IsClopen (FiniteFlatPairRemoteEvent C n x y) :=
  (isClopen_finiteFlatPairEvent n x y).inter hC

noncomputable def finiteFlatSignedRemoteObservable {C : Set Environment}
    (hC : IsClopen C) (n : ℕ) (x y : Lattice) (s : Bool → Bool) :
    Environment →ᵇ ℝ :=
  BoundedContinuousFunction.indicator _
    (isClopen_finiteFlatSignedRemoteEvent hC n x y s)

noncomputable def finiteFlatPairRemoteObservable {C : Set Environment}
    (hC : IsClopen C) (n : ℕ) (x y : Lattice) : Environment →ᵇ ℝ :=
  BoundedContinuousFunction.indicator _
    (isClopen_finiteFlatPairRemoteEvent hC n x y)

lemma finiteFlatSignedRemoteObservable_lift {C : Set Environment}
    (hC : IsClopen C) (n : ℕ) [NeZero n] (x y : Lattice)
    (s : Bool → Bool) (ω : ZeroWindingEnvironment n) :
    finiteFlatSignedRemoteObservable hC n x y s (periodicLift ω.1) =
      if FlatSignedCertificateAt n (zeroWindingHeight ω).1.1 x y s ∧
        periodicLift ω.1 ∈ C then 1 else 0 := by
  by_cases hP : periodicLift ω.1 ∈
    FiniteFlatSignedRemoteEvent C n x y s
  · have hc : FlatSignedCertificateAt n (zeroWindingHeight ω).1.1 x y s ∧
        periodicLift ω.1 ∈ C :=
      ⟨(periodicLift_mem_finiteFlatSignedEvent_iff n x y s ω).mp hP.1, hP.2⟩
    simp [finiteFlatSignedRemoteObservable, hP, hc]
  · have hc : ¬ (FlatSignedCertificateAt n (zeroWindingHeight ω).1.1 x y s ∧
        periodicLift ω.1 ∈ C) := by
      intro hc
      exact hP ⟨(periodicLift_mem_finiteFlatSignedEvent_iff n x y s ω).mpr hc.1,
        hc.2⟩
    simp [finiteFlatSignedRemoteObservable, hP, hc]

lemma finiteFlatPairRemoteObservable_lift {C : Set Environment}
    (hC : IsClopen C) (n : ℕ) [NeZero n] (x y : Lattice)
    (ω : ZeroWindingEnvironment n) :
    finiteFlatPairRemoteObservable hC n x y (periodicLift ω.1) =
      if FlatPairCertificateAt n (zeroWindingHeight ω).1.1 x y ∧
        periodicLift ω.1 ∈ C then 1 else 0 := by
  by_cases hP : periodicLift ω.1 ∈ FiniteFlatPairRemoteEvent C n x y
  · have hc : FlatPairCertificateAt n (zeroWindingHeight ω).1.1 x y ∧
        periodicLift ω.1 ∈ C :=
      ⟨(periodicLift_mem_finiteFlatPairEvent_iff n x y ω).mp hP.1, hP.2⟩
    simp [finiteFlatPairRemoteObservable, hP, hc]
  · have hc : ¬ (FlatPairCertificateAt n (zeroWindingHeight ω).1.1 x y ∧
        periodicLift ω.1 ∈ C) := by
      intro hc
      exact hP ⟨(periodicLift_mem_finiteFlatPairEvent_iff n x y ω).mpr hc.1,
        hc.2⟩
    simp [finiteFlatPairRemoteObservable, hP, hc]

/-- The exact remote quarter law under every actual uniform zero-winding
torus measure.  No nonemptiness of the remote intersection is required. -/
theorem measureReal_zeroWinding_finiteFlatSignedRemote_eq_quarter_flatPairRemote
    {C : Set Environment} (hC : IsClopen C)
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (I : Finset Lattice)
    (hlocal : ∀ ω η, (∀ z ∈ I,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    (x y : Lattice)
    (hsepX : ∀ z ∈ I, vertexMod n z ≠ vertexMod n x)
    (hsepY : ∀ z ∈ I, vertexMod n z ≠ vertexMod n y)
    (s : Bool → Bool) :
    (zeroWindingFiniteVolumeMeasure n).real
        (FiniteFlatSignedRemoteEvent C n x y s) =
      (1 / 4 : ℝ) * (zeroWindingFiniteVolumeMeasure n).real
        (FiniteFlatPairRemoteEvent C n x y) := by
  have hi : (∫ ω, finiteFlatSignedRemoteObservable hC n x y s ω
      ∂zeroWindingFiniteVolumeMeasure n) =
      (1 / 4 : ℝ) * ∫ ω, finiteFlatPairRemoteObservable hC n x y ω
        ∂zeroWindingFiniteVolumeMeasure n := by
    rw [integral_zeroWindingFiniteVolumeMeasure_eq_average n _
      (finiteFlatSignedRemoteObservable hC n x y s).continuous.measurable,
      integral_zeroWindingFiniteVolumeMeasure_eq_average n _
      (finiteFlatPairRemoteObservable hC n x y).continuous.measurable]
    simp_rw [finiteFlatSignedRemoteObservable_lift,
      finiteFlatPairRemoteObservable_lift]
    rw [sum_zeroWinding_flatSigned_remote_eq_quarter_flatPair_remote
      n I C hlocal x y hsepX hsepY s]
    ring
  simpa only [finiteFlatSignedRemoteObservable, finiteFlatPairRemoteObservable,
    BoundedContinuousFunction.indicator_apply, Pi.one_apply,
    integral_indicator_one
      (isClopen_finiteFlatSignedRemoteEvent hC n x y s).1.measurableSet,
    integral_indicator_one
      (isClopen_finiteFlatPairRemoteEvent hC n x y).1.measurableSet] using hi

/-- Weak convergence identifies the real measure of every fixed clopen
cylinder, including its intersections with a fixed remote event. -/
theorem tendsto_measureReal_of_isClopen
    {μ : ℕ → ProbabilityMeasure Environment} {π : ProbabilityMeasure Environment}
    (hlim : Tendsto μ atTop (𝓝 π)) {C : Set Environment} (hC : IsClopen C) :
    Tendsto (fun k => (μ k : Measure Environment).real C) atTop
      (𝓝 ((π : Measure Environment).real C)) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    (BoundedContinuousFunction.indicator C hC)
  simpa only [BoundedContinuousFunction.indicator_apply, Pi.one_apply,
    integral_indicator_one hC.1.measurableSet] using h

/-- **Remote conditional sign factorization at an actual cluster law.**
For every fixed height-local `C` whose support avoids both marked centres,
the physical two-sign event and `C` factor exactly on the two-flat-star
sector.  This is an expected-law statement under `π`, not quenched mixing. -/
theorem measureReal_flatSigned_inter_remote_eq_quarter_flatPair_inter_remote
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (I : Finset Lattice) {C : Set Environment} (hC : IsClopen C)
    (hlocal : ∀ ω η, (∀ z ∈ I,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    {x y : Lattice} (hxy : x ≠ y) (hxI : x ∉ I) (hyI : y ∉ I)
    (s : Bool → Bool) :
    (π : Measure Environment).real (FlatSignedEvent x y s ∩ C) =
      (1 / 4 : ℝ) * (π : Measure Environment).real
        (FlatPairEvent x y ∩ C) := by
  have hS : Tendsto (fun k => ((zeroWindingProbability (φ k) :
      ProbabilityMeasure Environment) : Measure Environment).real
      (FlatSignedEvent x y s ∩ C)) atTop
      (𝓝 ((π : Measure Environment).real (FlatSignedEvent x y s ∩ C))) := by
    simpa only [Function.comp_def] using
      tendsto_measureReal_of_isClopen hlim
        ((isClopen_flatSignedEvent x y s).inter hC)
  have hP : Tendsto (fun k => ((zeroWindingProbability (φ k) :
      ProbabilityMeasure Environment) : Measure Environment).real
      (FlatPairEvent x y ∩ C)) atTop
      (𝓝 ((π : Measure Environment).real (FlatPairEvent x y ∩ C))) := by
    simpa only [Function.comp_def] using
      tendsto_measureReal_of_isClopen hlim
        ((isClopen_flatPairEvent x y).inter hC)
  have hne : ∀ᶠ k : ℕ in atTop,
      vertexMod (2 * (φ k + 1)) x ≠ vertexMod (2 * (φ k + 1)) y :=
    hφ.eventually (eventually_vertexMod_ne x y hxy)
  have hsepX := eventually_residueAvoidance I x hxI hφ
  have hsepY := eventually_residueAvoidance I y hyI hφ
  have hfour : (fun k => ((zeroWindingProbability (φ k) :
      ProbabilityMeasure Environment) : Measure Environment).real
      (FlatSignedEvent x y s ∩ C)) =ᶠ[atTop]
      (fun k => (1 / 4 : ℝ) * ((zeroWindingProbability (φ k) :
        ProbabilityMeasure Environment) : Measure Environment).real
        (FlatPairEvent x y ∩ C)) := by
    filter_upwards [hne, hsepX, hsepY] with k hk hx hy
    let n := 2 * (φ k + 1)
    have hk' : vertexMod n x ≠ vertexMod n y := hk
    have heS : FiniteFlatSignedRemoteEvent C n x y s =
        FlatSignedEvent x y s ∩ C := by
      ext ω
      simp [FiniteFlatSignedRemoteEvent, FiniteFlatSignedEvent,
        FlatSignedEvent, FlatSignedAtHeight, FlatPairAtHeight, hk']
    have heP : FiniteFlatPairRemoteEvent C n x y =
        FlatPairEvent x y ∩ C := by
      ext ω
      simp [FiniteFlatPairRemoteEvent, FiniteFlatPairEvent,
        FlatPairEvent, FlatPairAtHeight, hk']
    change (zeroWindingFiniteVolumeMeasure n).real
      (FlatSignedEvent x y s ∩ C) = _
    rw [← heS, ← heP]
    exact measureReal_zeroWinding_finiteFlatSignedRemote_eq_quarter_flatPairRemote
      hC n I hlocal x y hx hy s
  have hscaled := hP.const_mul (1 / 4 : ℝ)
  exact tendsto_nhds_unique (hS.congr' hfour) hscaled

/-- Conditional on a positive flat-pair sector, the sign event and the remote
cylinder have the exact product law under the actual full-plane cluster
measure.  Positivity is used only to divide, not to derive the quarter law. -/
theorem measureReal_flatSigned_remote_conditional_independence
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (I : Finset Lattice) {C : Set Environment} (hC : IsClopen C)
    (hlocal : ∀ ω η, (∀ z ∈ I,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    {x y : Lattice} (hxy : x ≠ y) (hxI : x ∉ I) (hyI : y ∉ I)
    (s : Bool → Bool)
    (hpos : 0 < (π : Measure Environment).real (FlatPairEvent x y)) :
    (π : Measure Environment).real (FlatSignedEvent x y s ∩ C) /
        (π : Measure Environment).real (FlatPairEvent x y) =
      ((π : Measure Environment).real (FlatSignedEvent x y s) /
        (π : Measure Environment).real (FlatPairEvent x y)) *
      ((π : Measure Environment).real (FlatPairEvent x y ∩ C) /
        (π : Measure Environment).real (FlatPairEvent x y)) := by
  have hr := measureReal_flatSigned_inter_remote_eq_quarter_flatPair_inter_remote
    hφ hlim I hC hlocal hxy hxI hyI s
  have hs := measureReal_flatSigned_eq_quarter_flatPair_of_zeroWinding_cluster
    hφ hlim hxy s
  have hp : (π : Measure Environment).real (FlatPairEvent x y) ≠ 0 := ne_of_gt hpos
  rw [hr, hs]
  field_simp

/-! ## Concrete finite normalized-height cylinders -/
/-- A finite cylinder of the actual normalized full-plane height field. -/
def normalizedHeightCylinder (I : Finset Lattice) (S : Set (I → ℤ)) :
    Set Environment := normalizedHeightField ⁻¹' cylinder I S

lemma normalizedHeightCylinder_mem_finiteHeightCylinders
    (I : Finset Lattice) (S : Set (I → ℤ)) :
    normalizedHeightCylinder I S ∈ finiteHeightCylinders := by
  refine ⟨cylinder I S, ?_, rfl⟩
  exact cylinder_mem_measurableCylinders (α := fun _ : Lattice => ℤ) I S
    MeasurableSet.of_discrete

lemma isClopen_normalizedHeightCylinder
    (I : Finset Lattice) (S : Set (I → ℤ)) :
    IsClopen (normalizedHeightCylinder I S) :=
  isClopen_of_mem_finiteHeightCylinders
    (normalizedHeightCylinder_mem_finiteHeightCylinders I S)

lemma mem_normalizedHeightCylinder_iff_of_eqOn
    (I : Finset Lattice) (S : Set (I → ℤ)) (ω η : Environment)
    (h : ∀ z ∈ I, normalizedHeight η z = normalizedHeight ω z) :
    η ∈ normalizedHeightCylinder I S ↔ ω ∈ normalizedHeightCylinder I S := by
  have heq : I.restrict (normalizedHeightField η) =
      I.restrict (normalizedHeightField ω) := by
    funext z
    exact h z.1 z.2
  change I.restrict (normalizedHeightField η) ∈ S ↔
    I.restrict (normalizedHeightField ω) ∈ S
  rw [heq]

/-- The cluster theorem specialized to every concrete finite normalized-height
cylinder whose support excludes both physical sign centres. -/
theorem measureReal_flatSigned_inter_normalizedHeightCylinder
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (I : Finset Lattice) (S : Set (I → ℤ))
    {x y : Lattice} (hxy : x ≠ y) (hxI : x ∉ I) (hyI : y ∉ I)
    (s : Bool → Bool) :
    (π : Measure Environment).real
        (FlatSignedEvent x y s ∩ normalizedHeightCylinder I S) =
      (1 / 4 : ℝ) * (π : Measure Environment).real
        (FlatPairEvent x y ∩ normalizedHeightCylinder I S) :=
  measureReal_flatSigned_inter_remote_eq_quarter_flatPair_inter_remote
    hφ hlim I (isClopen_normalizedHeightCylinder I S)
    (mem_normalizedHeightCylinder_iff_of_eqOn I S) hxy hxI hyI s

/-- Balanced-cluster form through the already proved winding positivity and
fixed-cylinder mixing gate; those inputs remain entirely explicit. -/
theorem measureReal_flatSigned_inter_normalizedHeightCylinder_of_balanced_mixing
    {π : ProbabilityMeasure Environment}
    (hbal : Tendsto balancedProbability atTop (𝓝 π))
    {p : ℝ} (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 p))
    (hp0 : p ≠ 0)
    (hmix : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => balancedHorizontalPeriodIntersectionProbability k C -
        (balancedProbability k : Measure Environment).real C *
          balancedHorizontalPeriodProbability k) atTop (𝓝 0))
    (I : Finset Lattice) (S : Set (I → ℤ))
    {x y : Lattice} (hxy : x ≠ y) (hxI : x ∉ I) (hyI : y ∉ I)
    (s : Bool → Bool) :
    (π : Measure Environment).real
        (FlatSignedEvent x y s ∩ normalizedHeightCylinder I S) =
      (1 / 4 : ℝ) * (π : Measure Environment).real
        (FlatPairEvent x y ∩ normalizedHeightCylinder I S) := by
  have hz := zeroWinding_tendsto_of_balanced_mixing π hbal hp hp0 hmix
  have hz' : Tendsto (zeroWindingProbability ∘ id) atTop (𝓝 π) := by
    simpa only [Function.comp_id] using hz
  exact measureReal_flatSigned_inter_normalizedHeightCylinder
    tendsto_id hz' I S hxy hxI hyI s

end

end SquareIce.TorusLimit.FlatStar
