import SquareIce.Components.O1ExactCrossingSourceTransfer
import SquareIce.TorusLimit.FiniteComponentFlipDLR

set_option autoImplicit false
set_option warningAsError true

/-!
# The DKKLM arm source is not automatic on a flat stationary orbit

The uniform translation orbit of the actual zero-winding flat-odd
configuration is a stationary full-plane square-ice law. Every selected spin
is positive on this orbit. There are no negative signed agreement paths, no
positive-length alternating continuous arm family, and no oppositely signed
nested circuit.

The real-radius source counter `continuousSignedK` is nevertheless exactly
one: its first-defect convention contributes one in the absence of the
oppositely signed nested circuit. Thus `UnpinnedDKKLM.SourceInput.arm_plus`
fails at `m = 1`, `r = 4`, and `R = 8` for every positive exponent. This is a
countermodel to deriving that source package from stationarity and flat
rectangle calculations alone, not a counterexample to Theorem 19.7 on its
intended full-plane spin law.
-/

open scoped ENNReal ProbabilityTheory
open MeasureTheory Set Classical
namespace SquareIce.FlatOrbitSourceObstruction

open Components InfiniteVolume ComponentBandBridge TorusLimit Environment Environment.Torus
open SquareIce.OrderedRectangleCrossings

noncomputable section

/-- The actual both-zero-winding period-two flat sample. -/
noncomputable def flatBase : Environment :=
  periodicLift (FiniteComponentFlipDLR.flatOddSample 1).1

@[simp] lemma normalizedHeight_flatBase : normalizedHeight flatBase = flatOddHeight :=
  FiniteComponentFlipDLR.normalizedHeight_flatOddSample 1

/-- A point of the literal two-torus translation orbit. -/
noncomputable def sampleEnv (z : Vertex 2) : Environment :=
  periodicLift (z +ᵥ (FiniteComponentFlipDLR.flatOddSample 1).1)

lemma sampleEnv_eq_translate (z : Vertex 2) :
    sampleEnv z = translate (planeRepresentative z) flatBase := by
  rw [sampleEnv, flatBase, ← periodicLift_translate]
  simp

/-- The normalized height after reanchoring at the chosen torus translate. -/
noncomputable def sampleHeight (z : Vertex 2) : Lattice → ℤ :=
  ComponentTranslation.translatedHeight flatOddHeight (planeRepresentative z)

lemma normalizedHeight_sampleEnv (z : Vertex 2) :
    normalizedHeight (sampleEnv z) = sampleHeight z := by
  rw [sampleEnv_eq_translate, ComponentTranslation.normalizedHeight_translate_as_translatedHeight,
    normalizedHeight_flatBase]
  rfl

lemma evenFace_add_iff_right {u z : Lattice} (hu : EvenFace u) :
    EvenFace (u + z) ↔ EvenFace z := by
  rcases hu with ⟨a, ha⟩
  constructor <;> intro h
  · rcases h with ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    dsimp only [Prod.fst_add, Prod.snd_add] at ha hb ⊢
    omega
  · rcases h with ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    dsimp only [Prod.fst_add, Prod.snd_add] at ha hb ⊢
    omega

/-- Reanchoring the flat profile at an arbitrary phase preserves zero at
all even faces. -/
lemma sampleHeight_eq_zero_of_even (z : Vertex 2) {u : Lattice} (hu : EvenFace u) :
    sampleHeight z u = 0 := by
  have hsame := evenFace_add_iff_right (u := u) (z := planeRepresentative z) hu
  simp [sampleHeight, ComponentTranslation.translatedHeight, flatOddHeight_apply,
    hsame]

lemma evenSpin_sampleHeight_of_even (z : Vertex 2) {u : Lattice} (hu : EvenFace u) :
    evenSpin (sampleHeight z) u = 1 := by
  rw [evenSpin, sampleHeight_eq_zero_of_even z hu]
  simp [signPow]

/-- No nonempty negative agreement path occurs at any orbit phase. -/
lemma not_negative_signedAgreementPath_sampleHeight (z : Vertex 2)
    {γ : List Lattice} (hγ : γ ≠ []) :
    ¬ SignedAgreementPath (sampleHeight z) (-1) γ := by
  intro hp
  have hu : γ.head hγ ∈ γ := List.head_mem hγ
  have he := evenFace_mem_signedAgreementPath hp hu
  have hs := evenSpin_mem_signedAgreementPath hp hu
  rw [evenSpin_sampleHeight_of_even z he] at hs
  norm_num at hs

/-- No oppositely signed nested pair occurs at any orbit phase. -/
lemma not_continuousNestedCircuit_sampleHeight (z : Vertex 2)
    (x : ℝ × ℝ) (r R : ℝ) (outerSign innerSign : ℤ)
    (hsign : outerSign = -1 ∨ innerSign = -1) :
    ¬ continuousNestedCircuit (sampleHeight z) x r R outerSign innerSign := by
  rintro ⟨γ, δ, hγ, hδ, ho, hi, houter, hinner, hd, hx, hn⟩
  rcases hsign with hsign | hsign
  · subst outerSign
    apply not_negative_signedAgreementPath_sampleHeight z (γ := γ) ?_ ho.path
    intro hnil
    subst γ
    simp at hγ
  · subst innerSign
    apply not_negative_signedAgreementPath_sampleHeight z (γ := δ) ?_ hi.path
    intro hnil
    subst δ
    simp at hδ

/-- The negative continuous agreement edge set is empty at every phase. -/
lemma signedContinuousAgreementEdges_sampleHeight_neg (z : Vertex 2) :
    signedContinuousAgreementEdges (sampleHeight z) (-1) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hs := he.2
  rw [evenSpin_sampleHeight_of_even z he.1.2.1] at hs
  norm_num at hs

/-- An alternating continuous arm pair requires a point in the negative
trace, hence cannot occur on the all-positive orbit. -/
lemma not_continuousAgreementArmEvent_one_sampleHeight (z : Vertex 2)
    (x : ℝ × ℝ) (r R : ℝ) :
    ¬ continuousAgreementArmEvent (sampleHeight z) x r R 1 := by
  rintro ⟨s, e, γ, first, horder, hdisjoint, hγ⟩
  have h0 := (hγ 0).2.2.2 (show s (0 : Fin 2) ∈ Set.range (γ 0) from
    ⟨0, (γ 0).source⟩)
  have h1 := (hγ 1).2.2.2 (show s (1 : Fin 2) ∈ Set.range (γ 1) from
    ⟨0, (γ 1).source⟩)
  rw [signedContinuousAgreementEdges_sampleHeight_neg z] at h0 h1
  cases first <;> simp [latticeEdgeTrace] at h0 h1

lemma continuousAgreementArmPairCount_sampleHeight_eq_zero (z : Vertex 2)
    (x : ℝ × ℝ) {r R : ℝ} (hrR : r ≤ R) :
    continuousAgreementArmPairCount (sampleHeight z) x r R hrR = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  exact not_continuousAgreementArmEvent_one_sampleHeight z x r R
    ((continuousAgreementArmEvent_iff_le (sampleHeight z) x hrR 1).mpr hp)

/-- **The exact real-radius counter at every flat-orbit phase.** The first
term is one, while the continuous alternating-pair count is zero. -/
theorem continuousSignedK_sampleHeight (z : Vertex 2)
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1) (s t : ℤ)
    (hsign : s = -1 ∨ t = -1) :
    continuousSignedK (sampleHeight z) x r R hshift s t = 1 := by
  have hnested := not_continuousNestedCircuit_sampleHeight z x r R s t hsign
  have hp := continuousAgreementArmPairCount_sampleHeight_eq_zero z x
    (r := r + 1) (R := R - 1) (by linarith)
  unfold continuousSignedK
  rw [if_neg hnested]
  have hp' : continuousAgreementArmPairCount (sampleHeight z) x
      (r + 1) (R - 1) hshift = 0 := by
    convert hp using 1
  rw [hp']
  norm_num

/-- The corresponding native actual counter is also exactly one. -/
lemma actualContinuousK_sampleEnv (z : Vertex 2) (x : ℝ × ℝ)
    {r R : ℝ} (hshift : r + 1 ≤ R - 1) :
    actualContinuousK (sampleEnv z) x r R hshift = 1 := by
  have hsign : (∀ u, evenSpin (normalizedHeight (sampleEnv z)) u =
      evenSpin (sampleHeight z) u) := by
    intro u
    rw [normalizedHeight_sampleEnv]
  have h := actualContinuousK_eq_source_orientation (sampleEnv z)
    (sampleHeight z) (Or.inl hsign) x hshift
  rcases h with h | h
  · rw [h, continuousSignedK_sampleHeight z x hshift 1 (-1) (Or.inr rfl)]
  · rw [h, continuousSignedK_sampleHeight z x hshift (-1) 1 (Or.inl rfl)]

/-- Every positive-length two-sided ordered crossing has a nonempty negative
path, so it is absent on the flat orbit in either initial orientation. -/
lemma not_hasOrderedCrossings_two_mul_sampleHeight (z : Vertex 2)
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (m : ℕ)
    (hsign : sign = 1 ∨ sign = -1) (hm : 0 < m) :
    ¬ HasOrderedCrossings (sampleHeight z) x n d sign (2 * m) := by
  rintro ⟨starts, horder, hpaths⟩
  let i0 : Fin (2 * m) := ⟨0, by omega⟩
  let i1 : Fin (2 * m) := ⟨1, by omega⟩
  rcases hsign with rfl | rfl
  · obtain ⟨path, w, hhead, hlast, hstart, hend, hsupp, hp⟩ := hpaths i1
    have hne : path ≠ [] := by
      intro hnil
      subst path
      simp at hhead
    exact not_negative_signedAgreementPath_sampleHeight z hne (by simpa [i1] using hp)
  · obtain ⟨path, w, hhead, hlast, hstart, hend, hsupp, hp⟩ := hpaths i0
    have hne : path ≠ [] := by
      intro hnil
      subst path
      simp at hhead
    exact not_negative_signedAgreementPath_sampleHeight z hne (by simpa [i0] using hp)

/-- The same rectangle exclusion for the literal normalized-height map. -/
lemma not_hasOrderedCrossings_two_mul_sampleEnv (z : Vertex 2)
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (m : ℕ)
    (hsign : sign = 1 ∨ sign = -1) (hm : 0 < m) :
    ¬ HasOrderedCrossings (normalizedHeight (sampleEnv z)) x n d sign (2 * m) := by
  rw [normalizedHeight_sampleEnv]
  exact not_hasOrderedCrossings_two_mul_sampleHeight z x n d sign m hsign hm

/-- The uniform law on the four literal torus translation indices. -/
noncomputable def orbitUniform : Measure (Vertex 2) :=
  (PMF.uniformOfFintype _).toMeasure

instance orbitUniform_isProbability : IsProbabilityMeasure orbitUniform := by
  unfold orbitUniform
  infer_instance

lemma measurable_sampleEnv : Measurable sampleEnv :=
  (measurable_periodicLift 2).comp Measurable.of_discrete

/-- The actual pushforward law of the flat period-two orbit. -/
noncomputable def orbitMeasure : Measure Environment :=
  Measure.map sampleEnv orbitUniform

instance orbitMeasure_isProbability : IsProbabilityMeasure orbitMeasure :=
  Measure.isProbabilityMeasure_map measurable_sampleEnv.aemeasurable

lemma orbitMeasure_map_translate (w : Lattice) :
    Measure.map (translate w) orbitMeasure = orbitMeasure := by
  have hpoint (z : Vertex 2) :
      translate w (sampleEnv z) = sampleEnv (vertexMod 2 w + z) := by
    simpa only [sampleEnv, add_vadd] using
      (periodicLift_translate 2 (z +ᵥ (FiniteComponentFlipDLR.flatOddSample 1).1) w).symm
  unfold orbitMeasure
  rw [Measure.map_map (InfiniteVolume.measurable_translate w) measurable_sampleEnv]
  simp only [Function.comp_def, hpoint]
  calc
    Measure.map (fun z => sampleEnv (vertexMod 2 w + z)) orbitUniform =
        Measure.map sampleEnv
          (Measure.map (fun z => vertexMod 2 w + z) orbitUniform) := by
      rw [Measure.map_map measurable_sampleEnv Measurable.of_discrete]
      rfl
    _ = Measure.map sampleEnv orbitUniform := by
      let e : Vertex 2 ≃ Vertex 2 :=
        { toFun := fun z => vertexMod 2 w + z
          invFun := fun z => -(vertexMod 2 w) + z
          left_inv := by intro z; dsimp; simp
          right_inv := by intro z; dsimp; simp }
      exact congrArg (Measure.map sampleEnv) (uniformPmfMeasure_map_equiv e)

/-- A concrete stationary full-plane square-ice model, with no external
Gibbs-law assumption. -/
noncomputable def model : StationaryModel where
  π := orbitMeasure
  probability := orbitMeasure_isProbability
  stationary w := ⟨InfiniteVolume.measurable_translate w, orbitMeasure_map_translate w⟩

@[simp] lemma model_pi : model.π = orbitMeasure := rfl

/-- At radius four inside radius eight, the arm threshold is almost surely
present. -/
lemma ae_one_le_actualContinuousK :
    ∀ᵐ ω ∂model.π, 1 ≤ actualContinuousK ω (0 : ℝ × ℝ) 4 8 (by norm_num) := by
  rw [model_pi, orbitMeasure, ae_map_iff measurable_sampleEnv.aemeasurable
    (measurableSet_le measurable_const (measurable_actualContinuousK (0 : ℝ × ℝ) (by norm_num)))]
  exact ae_of_all _ (fun z => by rw [actualContinuousK_sampleEnv z (0 : ℝ × ℝ) (by norm_num)])

/-- **No common unpinned DKKLM source exists on the flat orbit.** Specializing
its positive-orientation arm estimate to `m = 1`, `r = 4`, `R = 8` would give
`1 ≤ (1/2)^β`, contradicting `β > 0`. -/
theorem unpinnedSourceInput_absurd
    (S : UnpinnedDKKLM.SourceInput model model.π id normalizedHeight) : False := by
  have hb := S.arm_plus (0 : ℝ × ℝ) 8 4 1 (by norm_num) (by norm_num) (by norm_num)
  have hK (ω : Environment) :
      continuousSignedK (normalizedHeight ω) (0 : ℝ × ℝ) 4 8 (by norm_num) 1 (-1) =
        actualContinuousK ω (0 : ℝ × ℝ) 4 8 (by norm_num) := by
    have hs : (∀ z, evenSpin (normalizedHeight ω) z = evenSpin (normalizedHeight ω) z) :=
      fun _ => rfl
    have ha : actualContinuousArmCount ω (0 : ℝ × ℝ) (4 + 1 : ℝ) (8 - 1 : ℝ) (by norm_num) =
        2 * continuousAgreementArmPairCount (normalizedHeight ω) (0 : ℝ × ℝ)
          (4 + 1 : ℝ) (8 - 1 : ℝ) (by norm_num) := by
      change 2 * continuousAgreementArmPairCount (normalizedHeight ω) (0 : ℝ × ℝ)
        (4 + 1 : ℝ) (8 - 1 : ℝ) (by norm_num) = _
      rw [continuousAgreementArmPairCount_of_globalSign (Or.inl hs) (0 : ℝ × ℝ) (by norm_num)]
    have hc : actualContinuousNestedCircuit ω (0 : ℝ × ℝ) 4 8 1 (-1) ↔
        continuousNestedCircuit (normalizedHeight ω) (0 : ℝ × ℝ) 4 8 1 (-1) := Iff.rfl
    unfold actualContinuousK continuousSignedK
    rw [ha, hc]
  simp_rw [hK] at hb
  have hmeasure : model.π {ω | 1 ≤ actualContinuousK ω (0 : ℝ × ℝ) 4 8 (by norm_num)} = 1 := by
    rw [← mem_ae_iff_prob_eq_one
      (measurableSet_le measurable_const (measurable_actualContinuousK (0 : ℝ × ℝ) (by norm_num)))]
    exact ae_one_le_actualContinuousK
  rw [hmeasure] at hb
  have hreal : (1 : ℝ) ≤ Real.rpow (4 / 8) (S.beta * ((1 : ℕ) : ℝ) ^ 2) :=
    ENNReal.one_le_ofReal.mp hb
  have hlt : Real.rpow (4 / 8 : ℝ) (S.beta * ((1 : ℕ) : ℝ) ^ 2) < 1 := by
    apply Real.rpow_lt_one (by norm_num) (by norm_num)
    simpa using S.beta_pos
  linarith

end

end SquareIce.FlatOrbitSourceObstruction
