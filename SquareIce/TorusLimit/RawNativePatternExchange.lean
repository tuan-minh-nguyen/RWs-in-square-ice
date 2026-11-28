import SquareIce.TorusLimit.FinitePatternExchange
import SquareIce.TorusLimit.Bridge.CommonFinitePatternExchange
import SquareIce.Components.NativeBoundedComponentLocality
import SquareIce.TorusLimit.FlatStarComponentSigns

/-!
# Raw-torus exchange of embedded finite native-flip patterns

Finite full-plane arrow patterns are embedded on large even square tori.  The
finite patterns are exchanged directly by the raw finite-pattern involution;
the full-plane native flip is not required to preserve any periodic-lift range.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.RawNativePatternExchange

open InfiniteVolume EnvironmentCompact TorusLimit FlatStar
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentLocality
open SquareIce.TorusLimit.FinitePatternExchange
open SquareIce.TorusLimit.CommonLimit.FinitePatternExchange

noncomputable section

/-- Both arrow coordinates at every vertex of the coordinate box. -/
def arrowBox (R : ℕ) : Finset (Axis × Lattice) :=
  Finset.univ ×ˢ boxFaces R

@[simp] lemma mem_arrowBox {R : ℕ} {i : Axis} {x : Lattice} :
    (i, x) ∈ arrowBox R ↔ x ∈ boxFaces R := by
  simp [arrowBox]

lemma mem_boxFaces_iff_abs {R : ℕ} {x : Lattice} :
    x ∈ boxFaces R ↔ |x.1| ≤ (R : ℤ) ∧ |x.2| ≤ (R : ℤ) := by
  simp only [boxFaces, Finset.mem_product, Finset.mem_Icc, abs_le]

/-- Embed a plane arrow coordinate at its torus residue. -/
def torusEdge (n : ℕ) (q : Axis × Lattice) : Vertex n × Fin 2 :=
  (vertexMod n q.2, q.1)

/-- Values of a full-plane environment on a finite plane support, embedded by
choice on the torus and assigned a fixed default outside the support image.
The evaluation lemmas below use injectivity on the support only. -/
noncomputable def embeddedPattern (n : ℕ) (S : Finset (Axis × Lattice))
    (ω : Environment) (v : Vertex n) (i : Fin 2) : Arrow :=
  if h : ∃ x : Lattice, (i, x) ∈ S ∧ vertexMod n x = v then
    arrowOfInteger (arrow i ω h.choose)
  else Arrow.forward

lemma embeddedPattern_apply_of_mem {n : ℕ} {S : Finset (Axis × Lattice)}
    (hinj : Set.InjOn (torusEdge n) S) (ω : Environment)
    {i : Axis} {x : Lattice} (hx : (i, x) ∈ S) :
    embeddedPattern n S ω (vertexMod n x) i = arrowOfInteger (arrow i ω x) := by
  classical
  unfold embeddedPattern
  split_ifs with h
  · have hspec := h.choose_spec
    have heq : (i, h.choose) = (i, x) := by
      apply hinj hspec.1 hx
      exact Prod.ext hspec.2 rfl
    have hxy : h.choose = x := congrArg (fun q : Axis × Lattice => q.2) heq
    rw [hxy]
  · exact False.elim (h ⟨x, hx, rfl⟩)

lemma embeddedPatterns_eq_of_not_mem {n : ℕ} {S : Finset (Axis × Lattice)}
    (ω η : Environment) {v : Vertex n} {i : Fin 2}
    (hvi : (v, i) ∉ S.image (torusEdge n)) :
    embeddedPattern n S ω v i = embeddedPattern n S η v i := by
  have h : ¬ ∃ x : Lattice, (i, x) ∈ S ∧ vertexMod n x = v := by
    rintro ⟨x, hx, hxv⟩
    exact hvi (Finset.mem_image.mpr ⟨(i, x), hx, Prod.ext hxv rfl⟩)
  simp [embeddedPattern, h]


/-- A finite signed sum depends only on the values in its coordinate range. -/
lemma intSum_congr_on_abs {f g : ℤ → ℤ} {m : ℤ} {R : ℕ}
    (hm : |m| ≤ (R : ℤ)) (h : ∀ k, |k| ≤ (R : ℤ) → f k = g k) :
    intSum f m = intSum g m := by
  cases m with
  | ofNat m =>
      simp only [intSum_ofNat]
      apply Finset.sum_congr rfl
      intro k hk
      apply h k
      simp only [Finset.mem_range] at hk
      have hm' : |(m : ℤ)| ≤ (R : ℤ) := by simpa using hm
      rw [Int.abs_natCast] at hm'
      rw [Int.abs_natCast]
      omega
  | negSucc m =>
      have hm' : |Int.negSucc m| ≤ (R : ℤ) := hm
      rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m : ℤ) + 1)] at hm'
      simp only [intSum_negSucc]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      apply h (-(k + 1 : ℤ))
      simp only [Finset.mem_range] at hk
      rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (k : ℤ) + 1)]
      omega

/-- Arrows on the one-layer enlarged box determine normalized heights on the
inner box, by the literal axial potential formula. -/
lemma normalizedHeight_eq_of_arrowBox {R : ℕ} {ω η : Environment}
    (h : ∀ i x, (i, x) ∈ arrowBox (R + 1) → arrow i ω x = arrow i η x)
    {x : Lattice} (hx : x ∈ boxFaces R) :
    normalizedHeight ω x = normalizedHeight η x := by
  rcases x with ⟨m, n⟩
  simp only [boxFaces, Finset.mem_product, Finset.mem_Icc] at hx
  have hm : |m| ≤ (R : ℤ) := (abs_le).mpr ⟨hx.1.1, hx.1.2⟩
  have hn : |n| ≤ (R : ℤ) := (abs_le).mpr ⟨hx.2.1, hx.2.2⟩
  change intSum (fun j => verticalForm ω (0, j)) n +
      intSum (fun j => horizontalForm ω (j, n)) m =
    intSum (fun j => verticalForm η (0, j)) n +
      intSum (fun j => horizontalForm η (j, n)) m
  congr 1
  · apply intSum_congr_on_abs hn
    intro j hj
    have hcoord : ((0 : ℤ), j + 1) ∈ boxFaces (R + 1) := by
      rw [mem_boxFaces_iff_abs]
      constructor
      · simp only [abs_zero]
        positivity
      · dsimp
        have hb := abs_le.mp hj
        rw [abs_le]
        omega
    simpa only [verticalForm, Prod.mk_add_mk, add_zero, arrow_zero] using
      h 0 (0, j + 1) (mem_arrowBox.mpr hcoord)
  · apply intSum_congr_on_abs hm
    intro j hj
    have hcoord : ((j, n) + (1, 0)) ∈ boxFaces (R + 1) := by
      rw [mem_boxFaces_iff_abs]
      constructor
      · dsimp
        have hb := abs_le.mp hj
        rw [abs_le]
        omega
      · simp only [Prod.snd_add, add_zero]
        exact hn.trans (by exact_mod_cast Nat.le_add_right R 1)
    have heq := congrArg (fun z : ℤ => -z)
      (h 1 ((j, n) + (1, 0)) (mem_arrowBox.mpr hcoord))
    simpa only [horizontalForm, Prod.mk_add_mk, add_zero, arrow_one] using heq


lemma boxFaces_mono {R S : ℕ} (hRS : R ≤ S) {x : Lattice}
    (hx : x ∈ boxFaces R) : x ∈ boxFaces S := by
  rw [mem_boxFaces_iff_abs] at hx ⊢
  exact ⟨hx.1.trans (by exact_mod_cast hRS), hx.2.trans (by exact_mod_cast hRS)⟩

lemma add_step_mem_boxFaces_succ {R : ℕ} {z : Lattice} (i : Axis)
    (hz : z ∈ boxFaces R) : z + InfiniteVolume.step i ∈ boxFaces (R + 1) := by
  rw [mem_boxFaces_iff_abs] at hz ⊢
  fin_cases i <;> simp [InfiniteVolume.step] at hz ⊢ <;>
    rw [abs_le, abs_le] at hz ⊢ <;> omega

lemma sub_step_mem_boxFaces_succ {R : ℕ} {z : Lattice} (i : Axis)
    (hz : z ∈ boxFaces R) : z - InfiniteVolume.step i ∈ boxFaces (R + 1) := by
  rw [mem_boxFaces_iff_abs] at hz ⊢
  fin_cases i <;> simp [InfiniteVolume.step] at hz ⊢ <;>
    rw [abs_le, abs_le] at hz ⊢ <;> omega

/-- The integer arrow value of an embedded plane pattern at a support point. -/
lemma arrowIntValue_embeddedPattern_of_mem {n : ℕ} {S : Finset (Axis × Lattice)}
    (hinj : Set.InjOn (torusEdge n) S) (ω : Environment)
    {i : Axis} {x : Lattice} (hx : (i, x) ∈ S) :
    arrowIntValue (embeddedPattern n S ω (vertexMod n x) i) = arrow i ω x := by
  rw [embeddedPattern_apply_of_mem hinj ω hx]
  exact arrowIntValue_arrowOfInteger (arrow_pm i ω x)

/-- The real signed increment at an embedded plane edge. -/
lemma changedSignedValue_embeddedPattern {n : ℕ} {S : Finset (Axis × Lattice)}
    (hinj : Set.InjOn (torusEdge n) S) (ω η : Environment)
    {i : Axis} {x : Lattice} (hx : (i, x) ∈ S) :
    changedSignedValue (S.image (torusEdge n))
      (embeddedPattern n S ω) (embeddedPattern n S η) (vertexMod n x) i =
        (arrow i η x : ℝ) - (arrow i ω x : ℝ) := by
  have himage : (vertexMod n x, i) ∈ S.image (torusEdge n) :=
    Finset.mem_image.mpr ⟨(i, x), hx, rfl⟩
  simp only [changedSignedValue, himage, if_pos,
    embeddedPattern_apply_of_mem hinj ω hx, embeddedPattern_apply_of_mem hinj η hx,
    ← coe_arrowIntValue, arrowIntValue_arrowOfInteger (arrow_pm i ω x),
    arrowIntValue_arrowOfInteger (arrow_pm i η x)]

/-- Signed outflow of a full-plane environment. -/
def planeSignedOutflow (ω : Environment) (z : Lattice) : ℝ :=
  ∑ i, ((arrow i ω z : ℝ) - (arrow i ω (z - InfiniteVolume.step i) : ℝ))

lemma planeSignedOutflow_eq_zero (ω : Environment) (z : Lattice) :
    planeSignedOutflow ω z = 0 := by
  simp only [planeSignedOutflow, Fin.sum_univ_two, InfiniteVolume.step_zero,
    InfiniteVolume.step_one, arrow_zero, arrow_one]
  exact_mod_cast ω.ice z

/-- On a full embedded vertex star, the torus outflow difference is the
difference of the two full-plane outflows. -/
lemma signedOutflowDifference_embeddedPattern_of_star
    {n : ℕ} {S : Finset (Axis × Lattice)}
    (hinj : Set.InjOn (torusEdge n) S) (ω η : Environment)
    {v : Vertex n} {z : Lattice} (hzv : vertexMod n z = v)
    (hz : ∀ i, (i, z) ∈ S) (hzprev : ∀ i, (i, z - InfiniteVolume.step i) ∈ S) :
    signedOutflowDifference (S.image (torusEdge n))
      (embeddedPattern n S ω) (embeddedPattern n S η) v =
        planeSignedOutflow η z - planeSignedOutflow ω z := by
  unfold signedOutflowDifference planeSignedOutflow
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [← hzv]
  have hprev : vertexMod n (z - InfiniteVolume.step i) = vertexMod n z - step n i := by
    rw [vertexMod_sub, vertexMod_step]
  rw [← hprev, changedSignedValue_embeddedPattern hinj ω η (hz i),
    changedSignedValue_embeddedPattern hinj ω η (hzprev i)]
  ring


/-- A sharper signed-sum congruence which also controls the successor
coordinate used by the two shifted arrow forms. -/
lemma intSum_congr_on_abs_succ {f g : ℤ → ℤ} {m : ℤ} {R : ℕ}
    (hm : |m| ≤ (R : ℤ))
    (h : ∀ k, |k| ≤ (R : ℤ) → |k + 1| ≤ (R : ℤ) → f k = g k) :
    intSum f m = intSum g m := by
  cases m with
  | ofNat m =>
      have hm' : |(m : ℤ)| ≤ (R : ℤ) := by simpa using hm
      rw [Int.abs_natCast] at hm'
      simp only [intSum_ofNat]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_range] at hk
      apply h k
      · rw [Int.abs_natCast]
        omega
      · rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ (k : ℤ) + 1)]
        omega
  | negSucc m =>
      have hm' : |Int.negSucc m| ≤ (R : ℤ) := hm
      rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m : ℤ) + 1)] at hm'
      simp only [intSum_negSucc]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_range] at hk
      apply h (-(k + 1 : ℤ))
      · rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (k : ℤ) + 1)]
        omega
      · have heq : -(k + 1 : ℤ) + 1 = -(k : ℤ) := by ring
        rw [heq, abs_neg, Int.abs_natCast]
        omega

/-- The sharp arrow/height box dictionary: all arrows in a coordinate box
determine all normalized heights in the same box. -/
lemma normalizedHeight_eq_of_arrowBox_same {R : ℕ} {ω η : Environment}
    (h : ∀ i x, (i, x) ∈ arrowBox R → arrow i ω x = arrow i η x)
    {x : Lattice} (hx : x ∈ boxFaces R) :
    normalizedHeight ω x = normalizedHeight η x := by
  rcases x with ⟨m, n⟩
  simp only [boxFaces, Finset.mem_product, Finset.mem_Icc] at hx
  have hm : |m| ≤ (R : ℤ) := (abs_le).mpr ⟨hx.1.1, hx.1.2⟩
  have hn : |n| ≤ (R : ℤ) := (abs_le).mpr ⟨hx.2.1, hx.2.2⟩
  change intSum (fun j => verticalForm ω (0, j)) n +
      intSum (fun j => horizontalForm ω (j, n)) m =
    intSum (fun j => verticalForm η (0, j)) n +
      intSum (fun j => horizontalForm η (j, n)) m
  congr 1
  · apply intSum_congr_on_abs_succ hn
    intro j hj hj1
    have hcoord : ((0 : ℤ), j + 1) ∈ boxFaces R := by
      rw [mem_boxFaces_iff_abs]
      exact ⟨by simp only [abs_zero]; positivity, hj1⟩
    simpa only [verticalForm, Prod.mk_add_mk, add_zero, arrow_zero] using
      h 0 (0, j + 1) (mem_arrowBox.mpr hcoord)
  · apply intSum_congr_on_abs_succ hm
    intro j hj hj1
    have hcoord : ((j, n) + (1, 0)) ∈ boxFaces R := by
      rw [mem_boxFaces_iff_abs]
      exact ⟨hj1, by simpa only [Prod.snd_add, add_zero] using hn⟩
    have heq := congrArg (fun z : ℤ => -z)
      (h 1 ((j, n) + (1, 0)) (mem_arrowBox.mpr hcoord))
    simpa only [horizontalForm, Prod.mk_add_mk, add_zero, arrow_one] using heq

/-- Embedding two ice environments whose differences lie in `boxFaces R`
gives zero signed-outflow difference everywhere on the two-layer halo box. -/
theorem signedOutflowDifference_embedded_arrowBox_eq_zero
    {n R : ℕ} (hinj : Set.InjOn (torusEdge n) (arrowBox (R + 2)))
    (ω η : Environment)
    (hdiff : ∀ i x, x ∉ boxFaces R → arrow i ω x = arrow i η x)
    (v : Vertex n) :
    signedOutflowDifference ((arrowBox (R + 2)).image (torusEdge n))
      (embeddedPattern n (arrowBox (R + 2)) ω)
      (embeddedPattern n (arrowBox (R + 2)) η) v = 0 := by
  by_cases hv : ∃ z : Lattice, vertexMod n z = v ∧ z ∈ boxFaces (R + 1)
  · obtain ⟨z, hzv, hz⟩ := hv
    have hout : ∀ i, (i, z) ∈ arrowBox (R + 2) := by
      intro i
      exact mem_arrowBox.mpr (boxFaces_mono (by omega) hz)
    have hprev : ∀ i, (i, z - InfiniteVolume.step i) ∈ arrowBox (R + 2) := by
      intro i
      apply mem_arrowBox.mpr
      simpa only [show R + 1 + 1 = R + 2 by omega] using
        sub_step_mem_boxFaces_succ i hz
    rw [signedOutflowDifference_embeddedPattern_of_star hinj ω η hzv hout hprev,
      planeSignedOutflow_eq_zero, planeSignedOutflow_eq_zero, sub_self]
  · have hout (i : Fin 2) :
        changedSignedValue ((arrowBox (R + 2)).image (torusEdge n))
          (embeddedPattern n (arrowBox (R + 2)) ω)
          (embeddedPattern n (arrowBox (R + 2)) η) v i = 0 := by
      by_cases hmem : (v, i) ∈ (arrowBox (R + 2)).image (torusEdge n)
      · obtain ⟨⟨j, x⟩, hx, heq⟩ := Finset.mem_image.mp hmem
        have hji : j = i := congrArg Prod.snd heq
        subst j
        have hxv : vertexMod n x = v := congrArg Prod.fst heq
        have hxR : x ∉ boxFaces R := by
          intro hxR
          exact hv ⟨x, hxv, boxFaces_mono (Nat.le_add_right R 1) hxR⟩
        rw [← hxv, changedSignedValue_embeddedPattern hinj ω η hx,
          hdiff i x hxR, sub_self]
      · simp [changedSignedValue, hmem]
    have hprev (i : Fin 2) :
        changedSignedValue ((arrowBox (R + 2)).image (torusEdge n))
          (embeddedPattern n (arrowBox (R + 2)) ω)
          (embeddedPattern n (arrowBox (R + 2)) η) (v - step n i) i = 0 := by
      by_cases hmem : (v - step n i, i) ∈ (arrowBox (R + 2)).image (torusEdge n)
      · obtain ⟨⟨j, x⟩, hx, heq⟩ := Finset.mem_image.mp hmem
        have hji : j = i := congrArg Prod.snd heq
        subst j
        have hxv : vertexMod n x = v - step n i := congrArg Prod.fst heq
        have hxR : x ∉ boxFaces R := by
          intro hxR
          apply hv
          refine ⟨x + InfiniteVolume.step i, ?_,
            add_step_mem_boxFaces_succ i hxR⟩
          calc
            vertexMod n (x + InfiniteVolume.step i) =
                vertexMod n x + step n i := by rw [vertexMod_add, vertexMod_step]
            _ = (v - step n i) + step n i := by rw [hxv]
            _ = v := sub_add_cancel v (step n i)
        rw [← hxv, changedSignedValue_embeddedPattern hinj ω η hx,
          hdiff i x hxR, sub_self]
      · simp [changedSignedValue, hmem]
    unfold signedOutflowDifference
    apply Finset.sum_eq_zero
    intro i _hi
    rw [hout i, hprev i, sub_self]


/-- The prescribed full-plane values on a finite arrow support. -/
def planePattern (S : Finset (Axis × Lattice)) (ω : Environment) : S → ℤ :=
  fun q => arrow q.1.1 ω q.1.2

/-- The full-plane pattern pulled back through `periodicLift` is exactly the
embedded torus pattern fibre. -/
lemma periodicLift_mem_planePattern_iff_matches
    {n : ℕ} {S : Finset (Axis × Lattice)}
    (hinj : Set.InjOn (torusEdge n) S) (ω : Environment)
    (c : IceEnvironment n) :
    periodicLift c ∈ finiteArrowPattern S (planePattern S ω) ↔
      Matches (S.image (torusEdge n)) (embeddedPattern n S ω) c.1 := by
  constructor
  · intro h e he
    obtain ⟨⟨j, x⟩, hx, rfl⟩ := Finset.mem_image.mp he
    apply arrowIntValue_injective
    calc
      arrowIntValue (c.1.arrow (vertexMod n x) j) =
          arrow j (periodicLift c) x := (periodicLift_arrow n c j x).symm
      _ = arrow j ω x := h ⟨(j, x), hx⟩
      _ = arrowIntValue (embeddedPattern n S ω (vertexMod n x) j) :=
        (arrowIntValue_embeddedPattern_of_mem hinj ω hx).symm
  · intro h q
    have hm := h (torusEdge n q.1) (Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩)
    calc
      arrow q.1.1 (periodicLift c) q.1.2 =
          arrowIntValue (c.1.arrow (vertexMod n q.1.2) q.1.1) :=
        periodicLift_arrow n c q.1.1 q.1.2
      _ = arrowIntValue (embeddedPattern n S ω (vertexMod n q.1.2) q.1.1) :=
        congrArg arrowIntValue hm
      _ = arrow q.1.1 ω q.1.2 :=
        arrowIntValue_embeddedPattern_of_mem hinj ω q.2

/-- Exact raw uniform masses of any two locally exchangeable torus patterns. -/
theorem uniformMeasure_real_matches_eq {n : ℕ} [NeZero n]
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (hflow : ∀ x, signedOutflowDifference E p q x = 0) :
    (uniformMeasure n).real {c | Matches E p c.1} =
      (uniformMeasure n).real {c | Matches E q c.1} := by
  let e := iceExchangeEquiv E p q hflow
  let Q : Set (IceEnvironment n) := {c | Matches E q c.1}
  have hpre : e ⁻¹' Q = {c | Matches E p c.1} := by
    ext c
    change Matches E q (exchangeConfiguration E p q c.1) ↔ Matches E p c.1
    exact matches_exchangeConfiguration_right_iff E p q c.1
  have hm := measurePreserving_iceExchangeEquiv E p q hflow
  have heval := congrArg (fun μ : Measure (IceEnvironment n) => μ Q) hm.map_eq
  rw [Measure.map_apply hm.measurable (by trivial), hpre] at heval
  exact congrArg ENNReal.toReal heval

/-- Exact raw full-plane cylinder masses induced by a finite torus. -/
theorem finiteVolumeMeasure_real_embeddedPattern_eq {n R : ℕ} [NeZero n]
    (hinj : Set.InjOn (torusEdge n) (arrowBox (R + 2)))
    (ω η : Environment)
    (hdiff : ∀ i x, x ∉ boxFaces R → arrow i ω x = arrow i η x) :
    (finiteVolumeMeasure n).real
        (finiteArrowPattern (arrowBox (R + 2)) (planePattern (arrowBox (R + 2)) ω)) =
      (finiteVolumeMeasure n).real
        (finiteArrowPattern (arrowBox (R + 2)) (planePattern (arrowBox (R + 2)) η)) := by
  let S := arrowBox (R + 2)
  let E := S.image (torusEdge n)
  let p := embeddedPattern n S ω
  let q := embeddedPattern n S η
  have hflow : ∀ x, signedOutflowDifference E p q x = 0 :=
    signedOutflowDifference_embedded_arrowBox_eq_zero hinj ω η hdiff
  have hm := uniformMeasure_real_matches_eq E p q hflow
  change (Measure.map periodicLift (uniformMeasure n)).real
      (finiteArrowPattern S (planePattern S ω)) =
    (Measure.map periodicLift (uniformMeasure n)).real
      (finiteArrowPattern S (planePattern S η))
  have hpreω : periodicLift ⁻¹' finiteArrowPattern S (planePattern S ω) =
      {c | Matches E p c.1} := by
    ext c
    exact periodicLift_mem_planePattern_iff_matches hinj ω c
  have hpreη : periodicLift ⁻¹' finiteArrowPattern S (planePattern S η) =
      {c | Matches E q c.1} := by
    ext c
    exact periodicLift_mem_planePattern_iff_matches hinj η c
  simp only [Measure.real_def, Measure.map_apply (measurable_periodicLift n)
    (isClopen_finiteArrowPattern S _).1.measurableSet, hpreω, hpreη]
  exact hm

/-- Along large even periods, restriction to a fixed finite support is
single-valued on every specified coordinate set. -/
theorem eventually_injOn_torusEdge (S : Finset (Axis × Lattice)) :
    ∀ᶠ k : ℕ in atTop, Set.InjOn (torusEdge (2 * (k + 1))) S := by
  have hev : ∀ᶠ k : ℕ in atTop, ∀ q ∈ S, ∀ r ∈ S,
      vertexMod (2 * (k + 1)) q.2 = vertexMod (2 * (k + 1)) r.2 → q.2 = r.2 := by
    apply (S.eventually_all).2
    intro q hq
    apply (S.eventually_all).2
    intro r hr
    by_cases hqr : q.2 = r.2
    · filter_upwards [] with k
      intro _heq
      exact hqr
    · filter_upwards [eventually_vertexMod_ne q.2 r.2 hqr] with k hk heq
      exact (hk heq).elim
  filter_upwards [hev] with k hk q hq r hr heq
  apply Prod.ext
  · exact congrArg Prod.snd heq
  · exact hk q hq r hr (congrArg Prod.fst heq)

/-- Eventual exact swap of two embedded full-plane patterns on raw even tori. -/
theorem eventually_torusMeasureReal_embeddedPattern_eq
    (ω η : Environment) {R : ℕ}
    (hdiff : ∀ i x, x ∉ boxFaces R → arrow i ω x = arrow i η x) :
    ∀ᶠ k : ℕ in atTop,
      (torusProbability (2 * k + 1) : Measure Environment).real
          (finiteArrowPattern (arrowBox (R + 2)) (planePattern (arrowBox (R + 2)) ω)) =
        (torusProbability (2 * k + 1) : Measure Environment).real
          (finiteArrowPattern (arrowBox (R + 2)) (planePattern (arrowBox (R + 2)) η)) := by
  filter_upwards [eventually_injOn_torusEdge (arrowBox (R + 2))] with k hinj
  simpa only [torusProbability_toMeasure, show 2 * k + 1 + 1 = 2 * (k + 1) by omega] using
    finiteVolumeMeasure_real_embeddedPattern_eq hinj ω η hdiff

/-- The raw rectangular limit inherits equality of the two embedded pattern
masses, with no winding condition. -/
theorem rectangularLimit_measureReal_embeddedPattern_eq
    (H : RectangularTorusLimitInput) (ω η : Environment) {R : ℕ}
    (hdiff : ∀ i x, x ∉ boxFaces R → arrow i ω x = arrow i η x) :
    (H.law : Measure Environment).real
        (finiteArrowPattern (arrowBox (R + 2)) (planePattern (arrowBox (R + 2)) ω)) =
      (H.law : Measure Environment).real
        (finiteArrowPattern (arrowBox (R + 2)) (planePattern (arrowBox (R + 2)) η)) := by
  exact measureReal_eq_of_tendsto_of_eventually_eq H.torus_evenSquare_tendsto
    (isClopen_finiteArrowPattern _ _) (isClopen_finiteArrowPattern _ _)
    (eventually_torusMeasureReal_embeddedPattern_eq ω η hdiff)


/-- Faces used to reconstruct the arrows on `arrowBox R` from heights. -/
def heightArrowBox (R : ℕ) : Finset Lattice :=
  boxFaces R ∪ ((boxFaces R).image (fun x => x - (1, 0)) ∪
    (boxFaces R).image (fun x => x - (0, 1)))

lemma boxFaces_subset_heightArrowBox (R : ℕ) :
    boxFaces R ⊆ heightArrowBox R := by
  intro x hx
  exact Finset.mem_union_left _ hx

lemma pred_horizontal_mem_heightArrowBox {R : ℕ} {x : Lattice}
    (hx : x ∈ boxFaces R) : x - (1, 0) ∈ heightArrowBox R := by
  apply Finset.mem_union_right _
  apply Finset.mem_union_left _
  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

lemma pred_vertical_mem_heightArrowBox {R : ℕ} {x : Lattice}
    (hx : x ∈ boxFaces R) : x - (0, 1) ∈ heightArrowBox R := by
  apply Finset.mem_union_right _
  apply Finset.mem_union_right _
  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

/-- Exact dictionary between a prescribed arrow box and a finite normalized
height cylinder on that box together with its predecessor layers. -/
theorem finiteArrowPattern_arrowBox_eq_heightCylinder
    (R : ℕ) (ω : Environment) :
    finiteArrowPattern (arrowBox R) (planePattern (arrowBox R) ω) =
      ComponentBandBridge.heightCylinder (heightArrowBox R)
        (fun x => normalizedHeight ω x.1) := by
  ext η
  constructor
  · intro h x hx
    rcases Finset.mem_union.mp hx with hxK | hxpred
    · apply normalizedHeight_eq_of_arrowBox_same (R := R) (ω := η) (η := ω) _ hxK
      intro i z hz
      exact h ⟨(i, z), hz⟩
    · rcases Finset.mem_union.mp hxpred with hxh | hxv
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hxh
        have hbase : normalizedHeight η z = normalizedHeight ω z :=
          normalizedHeight_eq_of_arrowBox_same (R := R) (ω := η) (η := ω)
            (fun i y hy => h ⟨(i, y), hy⟩) hz
        have harrow : arrow 1 η z = arrow 1 ω z := h ⟨(1, z), mem_arrowBox.mpr hz⟩
        have hη := (normalizedHeight_rep η z).2
        have hω := (normalizedHeight_rep ω z).2
        change normalizedHeight η (z - (1, 0)) = normalizedHeight ω (z - (1, 0))
        simp only [arrow_one] at harrow
        linarith
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hxv
        have hbase : normalizedHeight η z = normalizedHeight ω z :=
          normalizedHeight_eq_of_arrowBox_same (R := R) (ω := η) (η := ω)
            (fun i y hy => h ⟨(i, y), hy⟩) hz
        have harrow : arrow 0 η z = arrow 0 ω z := h ⟨(0, z), mem_arrowBox.mpr hz⟩
        have hη := (normalizedHeight_rep η z).1
        have hω := (normalizedHeight_rep ω z).1
        change normalizedHeight η (z - (0, 1)) = normalizedHeight ω (z - (0, 1))
        simp only [arrow_zero] at harrow
        linarith
  · intro h q
    rcases q with ⟨⟨i, x⟩, hx⟩
    change arrow i η x = arrow i ω x
    have hxK : x ∈ boxFaces R := mem_arrowBox.mp hx
    have hbase := h x (boxFaces_subset_heightArrowBox R hxK)
    fin_cases i
    · have hpred := h (x - (0, 1)) (pred_vertical_mem_heightArrowBox hxK)
      change normalizedHeight η x = normalizedHeight ω x at hbase
      change normalizedHeight η (x - (0, 1)) = normalizedHeight ω (x - (0, 1)) at hpred
      have hη := (normalizedHeight_rep η x).1
      rw [hbase, hpred] at hη
      exact hη.trans (normalizedHeight_rep ω x).1.symm
    · have hpred := h (x - (1, 0)) (pred_horizontal_mem_heightArrowBox hxK)
      change normalizedHeight η x = normalizedHeight ω x at hbase
      change normalizedHeight η (x - (1, 0)) = normalizedHeight ω (x - (1, 0)) at hpred
      have hη := (normalizedHeight_rep η x).2
      rw [hbase, hpred] at hη
      exact hη.trans (normalizedHeight_rep ω x).2.symm

lemma not_mem_boxFaces_of_not_mem_succ {R : ℕ} {x : Lattice}
    (hx : x ∉ boxFaces (R + 1)) : x ∉ boxFaces R := by
  intro h
  exact hx (boxFaces_mono (Nat.le_add_right R 1) h)

lemma not_mem_boxFaces_succ_pred_horizontal {R : ℕ} {x : Lattice}
    (hx : x ∉ boxFaces (R + 1)) : x - (1, 0) ∉ boxFaces R := by
  intro hp
  apply hx
  rw [mem_boxFaces_iff_abs] at hp ⊢
  rcases x with ⟨a, b⟩
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at hp
  rw [abs_le, abs_le] at hp ⊢
  omega

lemma not_mem_boxFaces_succ_pred_vertical {R : ℕ} {x : Lattice}
    (hx : x ∉ boxFaces (R + 1)) : x - (0, 1) ∉ boxFaces R := by
  intro hp
  apply hx
  rw [mem_boxFaces_iff_abs] at hp ⊢
  rcases x with ⟨a, b⟩
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at hp
  rw [abs_le, abs_le] at hp ⊢
  omega

/-- The native bounded flip changes arrows only in the one-layer enlargement
of its canonical finite component box. -/
theorem arrow_boundedComponentFlip_eq_outside
    {seed : Lattice} (hseed : OddFace seed) {ω : Environment}
    (hC : FiniteComponentAt seed ω) {R : ℕ}
    (hR : finiteCoordinateBound hC ≤ R) :
    ∀ i x, x ∉ boxFaces (R + 1) →
      arrow i ω x = arrow i (boundedComponentFlip seed hseed ω) x := by
  intro i x hx
  have hxc : OutsideBox (finiteCoordinateBound hC) x := by
    apply outsideBox_of_not_mem
    intro hmem
    exact (not_mem_boxFaces_of_not_mem_succ hx)
      (boxFaces_mono hR hmem)
  have hx1 : OutsideBox (finiteCoordinateBound hC) (x - (1, 0)) := by
    apply outsideBox_of_not_mem
    intro hmem
    exact (not_mem_boxFaces_succ_pred_horizontal hx) (boxFaces_mono hR hmem)
  have hx2 : OutsideBox (finiteCoordinateBound hC) (x - (0, 1)) := by
    apply outsideBox_of_not_mem
    intro hmem
    exact (not_mem_boxFaces_succ_pred_vertical hx) (boxFaces_mono hR hmem)
  have heq := environmentComponentFlip_eq_of_outside ω hseed hC x hxc hx1 hx2
  rw [boundedComponentFlip, dif_pos hC]
  fin_cases i
  · exact heq.1.symm
  · exact heq.2.symm

/-- Raw rectangular-limit equality of any native finite-pattern pair.  This
uses the two separate local fields, not a native flip of a periodic lift. -/
theorem rectangularLimit_measureReal_nativePattern_eq
    (H : RectangularTorusLimitInput) {seed : Lattice} (hseed : OddFace seed)
    {ω : Environment} (hC : FiniteComponentAt seed ω) {R : ℕ}
    (hR : finiteCoordinateBound hC ≤ R) :
    (H.law : Measure Environment).real
        (finiteArrowPattern (arrowBox (R + 3))
          (planePattern (arrowBox (R + 3)) ω)) =
      (H.law : Measure Environment).real
        (finiteArrowPattern (arrowBox (R + 3))
          (planePattern (arrowBox (R + 3)) (boundedComponentFlip seed hseed ω))) := by
  apply rectangularLimit_measureReal_embeddedPattern_eq H ω
    (boundedComponentFlip seed hseed ω)
  intro i x hx
  exact arrow_boundedComponentFlip_eq_outside hseed hC hR i x hx

end

end SquareIce.TorusLimit.RawNativePatternExchange
