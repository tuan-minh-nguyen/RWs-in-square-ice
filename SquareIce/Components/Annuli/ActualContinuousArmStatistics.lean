import SquareIce.Components.Annuli.ContinuousArmLocalSupport
import SquareIce.Components.Heights.HeightCylinderMeasurability
import SquareIce.Components.Geometry.AgreementComponents

set_option warningAsError true
open MeasureTheory Classical
namespace SquareIce
open ComponentBandBridge InfiniteVolume
noncomputable section

def signedContinuousAgreementEdges (h : ℤ × ℤ → ℤ) (s : ℤ) :
    Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
  {e | AgreementDiagonal h e.1 e.2 ∧ evenSpin h e.1 = s}

private theorem signedContinuousAgreementEdges_step
    (h : ℤ × ℤ → ℤ) (s : ℤ) {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ signedContinuousAgreementEdges h s) :
    |e.2.1 - e.1.1| = 1 ∧ |e.2.2 - e.1.2| = 1 := by
  have hd := he.1.1
  rcases hd with hd | hd | hd | hd <;>
    rw [hd] <;> simp

def armObservationFaces (x : ℝ × ℝ) (R : ℝ) : Finset (ℤ × ℤ) :=
  let N : ℕ := ⌈R + 1 + dist x (0 : ℝ × ℝ)⌉₊
  (Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)

theorem mem_armObservationFaces (x : ℝ × ℝ) (R : ℝ)
    (z : ℤ × ℤ)
    (hz : squareDistance x ((z.1 : ℝ), (z.2 : ℝ)) ≤ R + 1) :
    z ∈ armObservationFaces x R := by
  let N : ℕ := ⌈R + 1 + dist x (0 : ℝ × ℝ)⌉₊
  rw [squareDistance_eq_dist] at hz
  have ht : dist ((z.1 : ℝ), (z.2 : ℝ)) 0 ≤ R + 1 + dist x 0 :=
    (dist_triangle _ x _).trans (add_le_add hz le_rfl)
  have hn : dist ((z.1 : ℝ), (z.2 : ℝ)) 0 ≤ (N : ℝ) :=
    ht.trans (Nat.le_ceil _)
  have hm : max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ (N : ℝ) := by
    simpa only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero,
      sub_zero] using hn
  have h1 : |z.1| ≤ (N : ℤ) := by exact_mod_cast (max_le_iff.mp hm).1
  have h2 : |z.2| ≤ (N : ℤ) := by exact_mod_cast (max_le_iff.mp hm).2
  change z ∈ (Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)
  exact Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (abs_le.mp h1), Finset.mem_Icc.mpr (abs_le.mp h2)⟩

theorem signedContinuousAgreementTrace_congr
    {h g : ℤ × ℤ → ℤ} (s : ℤ) (x : ℝ × ℝ) (R : ℝ)
    (hagree : ∀ z ∈ armObservationFaces x R, h z = g z)
    (z : ℝ × ℝ) (hz : squareDistance x z ≤ R) :
    z ∈ latticeEdgeTrace (signedContinuousAgreementEdges h s) ↔
      z ∈ latticeEdgeTrace (signedContinuousAgreementEdges g s) := by
  have transfer (f k : ℤ × ℤ → ℤ)
      (hk : ∀ a ∈ armObservationFaces x R, f a = k a) :
      z ∈ latticeEdgeTrace (signedContinuousAgreementEdges f s) →
        z ∈ latticeEdgeTrace (signedContinuousAgreementEdges k s) := by
    rintro ⟨e, he, hseg⟩
    let u : ℝ × ℝ := (e.1.1, e.1.2)
    let v : ℝ × ℝ := (e.2.1, e.2.2)
    change z ∈ segment ℝ u v at hseg
    have hstep := signedContinuousAgreementEdges_step f s he
    have h1 : |(e.2.1 : ℝ) - (e.1.1 : ℝ)| = 1 := by
      exact_mod_cast hstep.1
    have h2 : |(e.2.2 : ℝ) - (e.1.2 : ℝ)| = 1 := by
      exact_mod_cast hstep.2
    have hd : squareDistance u v ≤ 1 := by
      change max |(e.2.1 : ℝ) - (e.1.1 : ℝ)|
        |(e.2.2 : ℝ) - (e.1.2 : ℝ)| ≤ 1
      rw [h1, h2, max_self]
    obtain ⟨hu, hv⟩ := segment_endpoints_mem_enlarged_square hseg hz hd
    have hfu := hk e.1 (mem_armObservationFaces x R e.1 hu)
    have hfv := hk e.2 (mem_armObservationFaces x R e.2 hv)
    have hsu : evenSpin f e.1 = evenSpin k e.1 := by simp [evenSpin, hfu]
    have hsv : evenSpin f e.2 = evenSpin k e.2 := by simp [evenSpin, hfv]
    refine ⟨e, ?_, hseg⟩
    exact ⟨⟨he.1.1, he.1.2.1,
      hsu.symm.trans (he.1.2.2.trans hsv)⟩, hsu.symm.trans he.2⟩
  exact ⟨transfer h g hagree, transfer g h (fun a ha => (hagree a ha).symm)⟩

def continuousAgreementArmEvent (h : ℤ × ℤ → ℤ) (x : ℝ × ℝ)
    (r R : ℝ) (m : ℕ) : Prop :=
  HasContinuousAlternatingArms
    (latticeEdgeTrace (signedContinuousAgreementEdges h 1))
    (latticeEdgeTrace (signedContinuousAgreementEdges h (-1))) x r R m

def actualContinuousArmEvent (ω : Environment) (x : ℝ × ℝ)
    (r R : ℝ) (m : ℕ) : Prop :=
  continuousAgreementArmEvent (normalizedHeight ω) x r R m

theorem measurableSet_actualContinuousArmEvent (x : ℝ × ℝ) {r R : ℝ}
    (hrR : r ≤ R) (m : ℕ) :
    MeasurableSet {ω : Environment | actualContinuousArmEvent ω x r R m} := by
  apply measurableSet_of_heightLocallyPersistent
  intro ω hω
  refine ⟨armObservationFaces x R, fun η hη => ?_⟩
  apply (hasContinuousAlternatingArms_congr_outerSquare hrR
    (signedContinuousAgreementTrace_congr 1 x R hη)
    (signedContinuousAgreementTrace_congr (-1) x R hη)).mpr
  exact hω

theorem exists_continuousAgreementArmPairCount (h : ℤ × ℤ → ℤ)
    (x : ℝ × ℝ) {r R : ℝ} (hrR : r ≤ R) :
    ∃ n, ∀ m, continuousAgreementArmEvent h x r R m ↔ m ≤ n := by
  unfold continuousAgreementArmEvent
  apply exists_lattice_continuousArmPairCount x hrR
  intro e he
  rcases he with he | he
  · exact signedContinuousAgreementEdges_step h 1 he
  · exact signedContinuousAgreementEdges_step h (-1) he

def continuousAgreementArmPairCount (h : ℤ × ℤ → ℤ) (x : ℝ × ℝ)
    (r R : ℝ) (hrR : r ≤ R) : ℕ :=
  Classical.choose (exists_continuousAgreementArmPairCount h x hrR)

theorem continuousAgreementArmEvent_iff_le (h : ℤ × ℤ → ℤ) (x : ℝ × ℝ)
    {r R : ℝ} (hrR : r ≤ R) (m : ℕ) :
    continuousAgreementArmEvent h x r R m ↔
      m ≤ continuousAgreementArmPairCount h x r R hrR :=
  Classical.choose_spec (exists_continuousAgreementArmPairCount h x hrR) m

def actualContinuousArmPairCount (ω : Environment) (x : ℝ × ℝ)
    (r R : ℝ) (hrR : r ≤ R) : ℕ :=
  continuousAgreementArmPairCount (normalizedHeight ω) x r R hrR

theorem actualContinuousArmEvent_iff_le (ω : Environment) (x : ℝ × ℝ)
    {r R : ℝ} (hrR : r ≤ R) (m : ℕ) :
    actualContinuousArmEvent ω x r R m ↔
      m ≤ actualContinuousArmPairCount ω x r R hrR :=
  continuousAgreementArmEvent_iff_le (normalizedHeight ω) x hrR m

theorem measurable_actualContinuousArmPairCount (x : ℝ × ℝ)
    {r R : ℝ} (hrR : r ≤ R) :
    Measurable (fun ω : Environment => actualContinuousArmPairCount ω x r R hrR) := by
  apply measurable_of_heightPersistent
  intro ω
  refine ⟨armObservationFaces x R, fun η hη => ?_⟩
  have hEvent (m : ℕ) : actualContinuousArmEvent η x r R m ↔
      actualContinuousArmEvent ω x r R m :=
    hasContinuousAlternatingArms_congr_outerSquare hrR
      (signedContinuousAgreementTrace_congr 1 x R hη)
      (signedContinuousAgreementTrace_congr (-1) x R hη)
  apply Nat.le_antisymm
  · apply (actualContinuousArmEvent_iff_le ω x hrR _).mp
    apply (hEvent _).mp
    exact (actualContinuousArmEvent_iff_le η x hrR _).mpr le_rfl
  · apply (actualContinuousArmEvent_iff_le η x hrR _).mp
    apply (hEvent _).mpr
    exact (actualContinuousArmEvent_iff_le ω x hrR _).mpr le_rfl

def actualContinuousArmCount (ω : Environment) (x : ℝ × ℝ)
    (r R : ℝ) (hrR : r ≤ R) : ℕ :=
  2 * actualContinuousArmPairCount ω x r R hrR

theorem measurable_actualContinuousArmCount (x : ℝ × ℝ)
    {r R : ℝ} (hrR : r ≤ R) :
    Measurable (fun ω : Environment => actualContinuousArmCount ω x r R hrR) := by
  exact (measurable_of_countable (fun n : ℕ => 2 * n)).comp
    (measurable_actualContinuousArmPairCount x hrR)

theorem actualContinuousArmEvent_iff_two_mul_le (ω : Environment) (x : ℝ × ℝ)
    {r R : ℝ} (hrR : r ≤ R) (m : ℕ) :
    actualContinuousArmEvent ω x r R m ↔
      2 * m ≤ actualContinuousArmCount ω x r R hrR := by
  rw [actualContinuousArmEvent_iff_le ω x hrR, actualContinuousArmCount]
  omega

end
end SquareIce
