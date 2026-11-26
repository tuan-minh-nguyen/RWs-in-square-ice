import SquareIce.TorusLimit.AdaptedRawSupportedAllPairs

/-!
# Stationary ordered couplings for adapted absolute-height laws

The point-mass CBC proof in `AdaptedRawSupportedAllPairs` retains its entire
joint trajectory. This file passes that trajectory through a compactness
limit, rather than inferring a coupling from an expectation inequality.
It also constructs the ordered initialization from the two admissible
supports, so no ordered pair of profiles is assumed.

All statements concern the literal finite-torus `Bpos`/`Bsym` model with its
`2 ^ k` profile weights. They are not asserted for arbitrary planar domains.
-/

open scoped BigOperators Topology
open Filter
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.RaySpinkaM2

open SquareIce.TorusLimit
open InfiniteVolume PositiveFiniteLaw

noncomputable section

set_option maxHeartbeats 800000

local instance propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Ordered adapted supports form a cross-lattice on the source side: the
pointwise minimum of a source and a target profile is again a source profile. -/
theorem absoluteAdaptedCondition_inf_of_nonnegativeOrder
    {n : ℕ} [NeZero n] {D D' : AdaptedBoundaryData n}
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    {ξ η : NonnegativeTorusHeight n}
    (hξ : AbsoluteAdaptedCondition D ξ)
    (hη : AbsoluteAdaptedCondition D' η) :
    AbsoluteAdaptedCondition D (ξ ⊓ η) := by
  intro v hv
  have hv' : v ∈ D'.boundary := by
    rw [← horder.same_boundary]
    exact hv
  have hξκ := hξ v hv
  have hηκ := hη v hv'
  have hξ0 : 0 ≤ torusHeightAt ξ.1 v := ξ.2 (planeRepresentative v)
  have hη0 : 0 ≤ torusHeightAt η.1 v := η.2 (planeRepresentative v)
  have hξe := (nonneg_mem_κ_iff_endpoints D hv
    ⟨torusHeightAt ξ.1 v, hξκ⟩ hξ0).mp hξκ
  have hηe := (nonneg_mem_κ_iff_endpoints D' hv'
    ⟨torusHeightAt η.1 v, hηκ⟩ hη0).mp hηκ
  rw [torusHeightAt_inf_nonneg]
  apply (nonneg_mem_κ_iff_endpoints D hv
    ⟨torusHeightAt ξ.1 v, hξκ⟩ (le_min hξ0 hη0)).mpr
  exact ⟨le_min hξe.1 ((horder.lower_le v hv).trans hηe.1),
    (WithBotTop.coe_strictMono.monotone (min_le_left _ _)).trans hξe.2⟩

/-- Ordered adapted supports form a cross-lattice on the target side: the
pointwise maximum of a source and a target profile is again a target profile. -/
theorem absoluteAdaptedCondition_sup_of_nonnegativeOrder
    {n : ℕ} [NeZero n] {D D' : AdaptedBoundaryData n}
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    {ξ η : NonnegativeTorusHeight n}
    (hξ : AbsoluteAdaptedCondition D ξ)
    (hη : AbsoluteAdaptedCondition D' η) :
    AbsoluteAdaptedCondition D' (ξ ⊔ η) := by
  intro v hv'
  have hv : v ∈ D.boundary := by
    rw [horder.same_boundary]
    exact hv'
  have hξκ := hξ v hv
  have hηκ := hη v hv'
  have hξ0 : 0 ≤ torusHeightAt ξ.1 v := ξ.2 (planeRepresentative v)
  have hη0 : 0 ≤ torusHeightAt η.1 v := η.2 (planeRepresentative v)
  have hξe := (nonneg_mem_κ_iff_endpoints D hv
    ⟨torusHeightAt ξ.1 v, hξκ⟩ hξ0).mp hξκ
  have hηe := (nonneg_mem_κ_iff_endpoints D' hv'
    ⟨torusHeightAt η.1 v, hηκ⟩ hη0).mp hηκ
  rw [torusHeightAt_sup_nonneg]
  apply (nonneg_mem_κ_iff_endpoints D' hv'
    ⟨torusHeightAt η.1 v, hηκ⟩ (le_max_iff.mpr (Or.inr hη0))).mpr
  rcases le_total (torusHeightAt ξ.1 v) (torusHeightAt η.1 v) with hle | hle
  · rw [max_eq_right hle]
    exact hηe
  · rw [max_eq_left hle]
    exact ⟨hηe.1.trans (WithBotTop.coe_strictMono.monotone hle),
      hξe.2.trans (horder.upper_le v hv)⟩

/-- The componentwise minimum of the finite nonempty adapted source support. -/
def adaptedProfileMinimum {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] : AdaptedProfile n D :=
  Finset.inf' Finset.univ Finset.univ_nonempty id

/-- The componentwise maximum of the finite nonempty adapted target support. -/
def adaptedProfileMaximum {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] : AdaptedProfile n D :=
  Finset.sup' Finset.univ Finset.univ_nonempty id

lemma adaptedProfileMinimum_le {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] (ξ : AdaptedProfile n D) :
    adaptedProfileMinimum D ≤ ξ := by
  exact Finset.inf'_le id (Finset.mem_univ ξ)

lemma adaptedProfile_le_maximum {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] (ξ : AdaptedProfile n D) :
    ξ ≤ adaptedProfileMaximum D := by
  exact Finset.le_sup' id (Finset.mem_univ ξ)

/-- Ordered adapted supports always contain an ordered pair. The source
minimum and target maximum are explicit; no comparable pair is postulated. -/
theorem adaptedProfileMinimum_le_maximum_of_nonnegativeOrder
    {n : ℕ} [NeZero n] (D D' : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] [Nonempty (AdaptedProfile n D')]
    (horder : AdaptedBoundaryNonnegativeOrder D D') :
    (adaptedProfileMinimum D).1 ≤ (adaptedProfileMaximum D').1 := by
  have hs : AbsoluteAdaptedCondition D'
      ((adaptedProfileMinimum D).1 ⊔ (adaptedProfileMaximum D').1) :=
    absoluteAdaptedCondition_sup_of_nonnegativeOrder horder
      (adaptedProfileMinimum D).2 (adaptedProfileMaximum D').2
  let ζ : AdaptedProfile n D' :=
    ⟨(adaptedProfileMinimum D).1 ⊔ (adaptedProfileMaximum D').1, hs⟩
  have hζ : ζ ≤ adaptedProfileMaximum D' := adaptedProfile_le_maximum D' ζ
  calc
    (adaptedProfileMinimum D).1 ≤
        (adaptedProfileMinimum D).1 ⊔ (adaptedProfileMaximum D').1 := le_sup_left
    _ = ζ.1 := rfl
    _ ≤ (adaptedProfileMaximum D').1 := hζ

/-- A genuine normalized probability mass on the product space, with the two
prescribed raw marginal laws and ordered support. -/
structure NormalizedOrderedCoupling {Ω : Type*} [Fintype Ω] [LE Ω]
    (μ ν : SupportedFiniteLaw Ω) where
  weight : Ω × Ω → ℝ
  nonneg : ∀ p, 0 ≤ weight p
  sum_weight : ∑ p, weight p = 1
  fst_margin : ∀ x, (∑ y, weight (x, y)) = μ.weight x / ∑ z, μ.weight z
  snd_margin : ∀ y, (∑ x, weight (x, y)) = ν.weight y / ∑ z, ν.weight z
  ordered : ∀ p, weight p ≠ 0 → p.1 ≤ p.2

/-- The same product law as a genuine probability mass function. -/
def NormalizedOrderedCoupling.toPMF {Ω : Type*} [Fintype Ω] [LE Ω]
    {μ ν : SupportedFiniteLaw Ω} (C : NormalizedOrderedCoupling μ ν) : PMF (Ω × Ω) :=
  PMF.ofFintype (fun p => ENNReal.ofReal (C.weight p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => C.nonneg p), C.sum_weight,
      ENNReal.ofReal_one])

@[simp] theorem NormalizedOrderedCoupling.toPMF_apply
    {Ω : Type*} [Fintype Ω] [LE Ω] {μ ν : SupportedFiniteLaw Ω}
    (C : NormalizedOrderedCoupling μ ν) (p : Ω × Ω) :
    C.toPMF p = ENNReal.ofReal (C.weight p) := rfl

/-- Ordered support in the standard PMF interface. -/
theorem NormalizedOrderedCoupling.ordered_of_mem_support
    {Ω : Type*} [Fintype Ω] [LE Ω] {μ ν : SupportedFiniteLaw Ω}
    (C : NormalizedOrderedCoupling μ ν) {p : Ω × Ω}
    (hp : p ∈ C.toPMF.support) : p.1 ≤ p.2 := by
  apply C.ordered p
  intro hw
  apply hp
  simp [hw]

private lemma coupledStep_total {ι Ω : Type*} [Fintype Ω] [LE Ω]
    {μ ν : SupportedFiniteLaw Ω} {outside : ι → Ω → Ω → Prop} {v : ι}
    (C : SupportedFiniteLaw.RawOrderedCoupledUpdate μ ν (outside v))
    (ρ : Ω × Ω → ℝ)
    (hsupport : ∀ p, ρ p ≠ 0 → SupportedFiniteLaw.SupportedPair μ ν p)
    (hsum : ∑ p, ρ p = 1) :
    ∑ q, SupportedFiniteLaw.coupledStep C ρ q = 1 := by
  simp only [SupportedFiniteLaw.coupledStep]
  rw [Finset.sum_comm]
  calc
    (∑ p, ∑ q, ρ p * C.weight p q) =
        ∑ p, ρ p * ∑ q, C.weight p q := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
    _ = ∑ p, ρ p := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : SupportedFiniteLaw.SupportedPair μ ν p
      · rw [C.sum_weight p hp, mul_one]
      · have hz : ρ p = 0 := by
          by_contra hz
          exact hp (hsupport p hz)
        simp [hz]
    _ = 1 := hsum

private lemma coupledRun_total {ι Ω : Type*} [Fintype ι] [Fintype Ω] [LE Ω]
    {μ ν : SupportedFiniteLaw Ω} {outside : ι → Ω → Ω → Prop}
    (C : ∀ v, SupportedFiniteLaw.RawOrderedCoupledUpdate μ ν (outside v))
    (schedule : ℕ → ι) (ρ : Ω × Ω → ℝ)
    (hsupport : SupportedFiniteLaw.SupportedOrderedSupport μ ν ρ)
    (hsum : ∑ p, ρ p = 1) (n : ℕ) :
    ∑ p, SupportedFiniteLaw.coupledRun C schedule ρ n p = 1 := by
  induction n with
  | zero => exact hsum
  | succ n ih =>
      apply coupledStep_total (C (schedule n))
      · intro p hp
        exact (SupportedFiniteLaw.coupledRun_orderedSupport C schedule hsupport n p hp).1
      · exact ih

private lemma pointJoint_total {Ω : Type*} [Fintype Ω]
    (x y : Ω) : ∑ p, pointJoint x y p = 1 := by
  classical
  simp [pointJoint, pointMass, Fintype.sum_prod_type]

private lemma normalized_raw_sum_one {Ω : Type*} [Fintype Ω]
    (μ : SupportedFiniteLaw Ω) [Nonempty (SupportedFiniteLaw.State μ)] :
    (∑ x, μ.weight x / ∑ z, μ.weight z) = 1 := by
  rw [← Finset.sum_div]
  apply div_self
  rw [← SupportedFiniteLaw.normalization_eq_ambient_sum]
  exact ne_of_gt (SupportedFiniteLaw.normalization_pos μ)

/-- The normalized raw supported law as a genuine PMF on the common ambient
profile type. Off-support probabilities are zero because the raw weight is. -/
def normalizedSupportedPMF {Ω : Type*} [Fintype Ω]
    (μ : SupportedFiniteLaw Ω) [Nonempty (SupportedFiniteLaw.State μ)] : PMF Ω :=
  PMF.ofFintype (fun x => ENNReal.ofReal (μ.weight x / ∑ z, μ.weight z)) (by
    have hden : 0 < ∑ z, μ.weight z := by
      rw [← SupportedFiniteLaw.normalization_eq_ambient_sum]
      exact SupportedFiniteLaw.normalization_pos μ
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun x _ => div_nonneg (μ.weight_nonneg x) hden.le),
      normalized_raw_sum_one μ, ENNReal.ofReal_one])

@[simp] theorem normalizedSupportedPMF_apply {Ω : Type*} [Fintype Ω]
    (μ : SupportedFiniteLaw Ω) [Nonempty (SupportedFiniteLaw.State μ)] (x : Ω) :
    normalizedSupportedPMF μ x = ENNReal.ofReal (μ.weight x / ∑ z, μ.weight z) := rfl

/-- The first coordinate of the product PMF is exactly the normalized raw PMF. -/
theorem NormalizedOrderedCoupling.map_fst {Ω : Type*} [Fintype Ω] [LE Ω]
    {μ ν : SupportedFiniteLaw Ω} [Nonempty (SupportedFiniteLaw.State μ)]
    (C : NormalizedOrderedCoupling μ ν) :
    C.toPMF.map Prod.fst = normalizedSupportedPMF μ := by
  classical
  ext x
  simp only [PMF.map_apply, tsum_fintype, NormalizedOrderedCoupling.toPMF_apply,
    normalizedSupportedPMF_apply]
  rw [Fintype.sum_prod_type]
  calc
    (∑ a, ∑ b, if x = a then ENNReal.ofReal (C.weight (a, b)) else 0) =
        ∑ b, ENNReal.ofReal (C.weight (x, b)) := by
      have hs := Finset.sum_eq_single (s := (Finset.univ : Finset Ω))
        (f := fun a : Ω => ∑ b, if x = a then ENNReal.ofReal (C.weight (a, b)) else 0)
        x (by
          intro a _ ha
          simp [Ne.symm ha]) (by simp)
      exact hs.trans (by simp)
    _ = ENNReal.ofReal (∑ b, C.weight (x, b)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun y _ => C.nonneg (x, y))).symm
    _ = _ := by rw [C.fst_margin]

/-- The second coordinate of the product PMF is exactly the normalized raw PMF. -/
theorem NormalizedOrderedCoupling.map_snd {Ω : Type*} [Fintype Ω] [LE Ω]
    {μ ν : SupportedFiniteLaw Ω} [Nonempty (SupportedFiniteLaw.State ν)]
    (C : NormalizedOrderedCoupling μ ν) :
    C.toPMF.map Prod.snd = normalizedSupportedPMF ν := by
  classical
  ext y
  simp only [PMF.map_apply, tsum_fintype, NormalizedOrderedCoupling.toPMF_apply,
    normalizedSupportedPMF_apply]
  rw [Fintype.sum_prod_type]
  calc
    (∑ a, ∑ b, if y = b then ENNReal.ofReal (C.weight (a, b)) else 0) =
        ∑ a, ENNReal.ofReal (C.weight (a, y)) := by
      apply Finset.sum_congr rfl
      intro a _
      have hs := Finset.sum_eq_single (s := (Finset.univ : Finset Ω))
        (f := fun b : Ω => if y = b then ENNReal.ofReal (C.weight (a, b)) else 0)
        y (by
          intro b _ hb
          simp [Ne.symm hb]) (by simp)
      exact hs.trans (by simp)
    _ = ENNReal.ofReal (∑ a, C.weight (a, y)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun x _ => C.nonneg (x, y))).symm
    _ = _ := by rw [C.snd_margin]

/-- Compact joint-limit construction of a stationary ordered coupling. The
assumptions are pointwise marginal convergence of the two actual heat-bath
runs, not an inequality between their stationary expectations. -/
theorem exists_normalizedOrderedCoupling_of_coupledRun
    {ι Ω : Type*} [Fintype ι] [Fintype Ω] [LE Ω]
    (μ ν : SupportedFiniteLaw Ω)
    [Nonempty (SupportedFiniteLaw.State μ)] [Nonempty (SupportedFiniteLaw.State ν)]
    (outside : ι → Ω → Ω → Prop) (hrefl : ∀ v x, outside v x x)
    (C : ∀ v, ∀ p : Ω × Ω, SupportedFiniteLaw.SupportedPair μ ν p → p.1 ≤ p.2 →
      LocalOrderedFiberCoupling μ.weight ν.weight
        (outside v) (outside v) p.1 p.2)
    (schedule : ℕ → ι) (x : SupportedFiniteLaw.State μ)
    (y : SupportedFiniteLaw.State ν) (hxy : x.1 ≤ y.1)
    (hμlim : ∀ z, Tendsto (fun n =>
      iterateUpdates μ.weight outside schedule (pointMass x.1) n z)
      atTop (𝓝 (μ.weight z / ∑ w, μ.weight w)))
    (hνlim : ∀ z, Tendsto (fun n =>
      iterateUpdates ν.weight outside schedule (pointMass y.1) n z)
      atTop (𝓝 (ν.weight z / ∑ w, ν.weight w))) :
    Nonempty (NormalizedOrderedCoupling μ ν) := by
  let U : ∀ v, SupportedFiniteLaw.RawOrderedCoupledUpdate μ ν (outside v) :=
    fun v => SupportedFiniteLaw.RawOrderedCoupledUpdate.of_local
      μ ν (outside v) (hrefl v) (C v)
  let ρ : ℕ → (Ω × Ω → ℝ) :=
    SupportedFiniteLaw.coupledRun U schedule (pointJoint x.1 y.1)
  have hpoint : SupportedFiniteLaw.SupportedOrderedSupport μ ν (pointJoint x.1 y.1) :=
    SupportedFiniteLaw.pointJoint_supportedOrderedSupport x y hxy
  have hρnonneg : ∀ n p, 0 ≤ ρ n p :=
    SupportedFiniteLaw.coupledRun_nonneg U schedule (pointJoint_nonneg x.1 y.1)
  have hρordered : ∀ n, SupportedFiniteLaw.SupportedOrderedSupport μ ν (ρ n) :=
    fun n => SupportedFiniteLaw.coupledRun_orderedSupport U schedule hpoint n
  have hρsum : ∀ n, ∑ p, ρ n p = 1 := by
    intro n
    exact coupledRun_total U schedule (pointJoint x.1 y.1) hpoint
      (pointJoint_total x.1 y.1) n
  have hρle : ∀ n p, ρ n p ≤ 1 := by
    intro n p
    calc
      ρ n p ≤ ∑ q, ρ n q :=
        Finset.single_le_sum (fun q _ => hρnonneg n q) (Finset.mem_univ p)
      _ = 1 := hρsum n
  let K : Set ((Ω × Ω) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hρK : ∀ n, ρ n ∈ K := by
    intro n p _
    exact ⟨hρnonneg n p, hρle n p⟩
  obtain ⟨w, hwK, φ, hφ, hw⟩ := hK.tendsto_subseq hρK
  have hw0 : ∀ p, 0 ≤ w p := fun p => (hwK p (Set.mem_univ p)).1
  have hwpoint : ∀ p, Tendsto (fun n => (ρ ∘ φ) n p) atTop (𝓝 (w p)) :=
    fun p => (tendsto_pi_nhds.mp hw) p
  have hρfst : ∀ n a, (∑ b, ρ n (a, b)) =
      iterateUpdates μ.weight outside schedule (pointMass x.1) n a := by
    intro n a
    exact SupportedFiniteLaw.fst_coupledRun U schedule hpoint
      (fst_pointJoint x.1 y.1) n a
  have hρsnd : ∀ n b, (∑ a, ρ n (a, b)) =
      iterateUpdates ν.weight outside schedule (pointMass y.1) n b := by
    intro n b
    exact SupportedFiniteLaw.snd_coupledRun U schedule hpoint
      (snd_pointJoint x.1 y.1) n b
  have hwfst : ∀ a, (∑ b, w (a, b)) = μ.weight a / ∑ z, μ.weight z := by
    intro a
    apply tendsto_nhds_unique (l := (atTop : Filter ℕ))
    · apply tendsto_finsetSum
      intro b _
      exact hwpoint (a, b)
    · have heq : (fun n => ∑ b, (ρ ∘ φ) n (a, b)) =
          (fun n => iterateUpdates μ.weight outside schedule (pointMass x.1) (φ n) a) := by
        funext n
        exact hρfst (φ n) a
      rw [heq]
      exact (hμlim a).comp hφ.tendsto_atTop
  have hwsnd : ∀ b, (∑ a, w (a, b)) = ν.weight b / ∑ z, ν.weight z := by
    intro b
    have : NeBot (atTop : Filter ℕ) := inferInstance
    apply tendsto_nhds_unique (l := (atTop : Filter ℕ))
    · apply tendsto_finsetSum
      intro a _
      exact hwpoint (a, b)
    · have heq : (fun n => ∑ a, (ρ ∘ φ) n (a, b)) =
          (fun n => iterateUpdates ν.weight outside schedule (pointMass y.1) (φ n) b) := by
        funext n
        exact hρsnd (φ n) b
      rw [heq]
      exact (hνlim b).comp hφ.tendsto_atTop
  have hwordered : ∀ p, w p ≠ 0 → p.1 ≤ p.2 := by
    intro p hp
    by_contra hnot
    have hz : ∀ n, (ρ ∘ φ) n p = 0 := by
      intro n
      by_contra hn
      exact hnot (hρordered (φ n) p hn).2
    have hfun : (fun n => (ρ ∘ φ) n p) = (fun _ => (0 : ℝ)) := funext hz
    have hzero : Tendsto (fun n => (ρ ∘ φ) n p) atTop (𝓝 0) := by
      rw [hfun]
      exact tendsto_const_nhds
    exact hp (tendsto_nhds_unique (hwpoint p) hzero)
  refine ⟨{
    weight := w
    nonneg := hw0
    sum_weight := ?_
    fst_margin := hwfst
    snd_margin := hwsnd
    ordered := hwordered }⟩
  calc
    (∑ p, w p) = ∑ a, ∑ b, w (a, b) := Fintype.sum_prod_type w
    _ = ∑ a, μ.weight a / ∑ z, μ.weight z := by
      apply Finset.sum_congr rfl
      intro a _
      exact hwfst a
    _ = 1 := normalized_raw_sum_one μ

/-- Pointwise marginal convergence of the literal adapted raw run, obtained
by testing the already proved expectation convergence at one profile. -/
theorem tendsto_adaptedRaw_pointMass_vertexRoundRobin_apply
    {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] (x : AdaptedProfile n D)
    (z : NonnegativeTorusHeight n) :
    Tendsto (fun k =>
      iterateUpdates (adaptedRawWeight D) (fun v => AdaptedSameOutside v)
        (vertexRoundRobin n) (pointMass x.1) k z)
      atTop (𝓝 (adaptedRawWeight D z / ∑ ξ, adaptedRawWeight D ξ)) := by
  let F : NonnegativeTorusHeight n → ℝ := fun ξ => if ξ = z then 1 else 0
  simpa [F] using tendsto_adaptedRaw_pointMass_sum_mul_vertexRoundRobin D x F

/-- The ordered product probability mass for every ordered pair of nonempty
adapted supports. Its construction uses the actual local couplings and their
joint round-robin run, initialized at the explicit source minimum and target
maximum, followed by a compact product-space subsequence. -/
def adaptedRawNormalizedOrderedCoupling
    {n : ℕ} [NeZero n] (D D' : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] [Nonempty (AdaptedProfile n D')]
    (horder : AdaptedBoundaryNonnegativeOrder D D') :
    NormalizedOrderedCoupling (adaptedRawSupportedFiniteLaw D)
      (adaptedRawSupportedFiniteLaw D') :=
  Classical.choice (exists_normalizedOrderedCoupling_of_coupledRun
    (adaptedRawSupportedFiniteLaw D) (adaptedRawSupportedFiniteLaw D')
    (fun v => AdaptedSameOutside v)
    (fun v ξ => AdaptedSameOutside.refl v ξ)
    (fun v p hp hxy =>
      (supportedAdaptedLocalCBC_of_nonnegativeOrder D D' horder).coupling
        v p.1 p.2 hp.1 hp.2 hxy)
    (vertexRoundRobin n) (adaptedProfileMinimum D) (adaptedProfileMaximum D')
    (adaptedProfileMinimum_le_maximum_of_nonnegativeOrder D D' horder)
    (fun z => by
      change Tendsto (fun k =>
        iterateUpdates (adaptedRawWeight D) (fun v => AdaptedSameOutside v)
          (vertexRoundRobin n) (pointMass (adaptedProfileMinimum D).1) k z)
        atTop (𝓝 (adaptedRawWeight D z / ∑ w, adaptedRawWeight D w))
      exact tendsto_adaptedRaw_pointMass_vertexRoundRobin_apply
        D (adaptedProfileMinimum D) z)
    (fun z => by
      change Tendsto (fun k =>
        iterateUpdates (adaptedRawWeight D') (fun v => AdaptedSameOutside v)
          (vertexRoundRobin n) (pointMass (adaptedProfileMaximum D').1) k z)
        atTop (𝓝 (adaptedRawWeight D' z / ∑ w, adaptedRawWeight D' w))
      exact tendsto_adaptedRaw_pointMass_vertexRoundRobin_apply
        D' (adaptedProfileMaximum D') z))

/-- The adapted ordered product law in Mathlib's standard PMF interface. -/
def adaptedRawNormalizedOrderedPMF
    {n : ℕ} [NeZero n] (D D' : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] [Nonempty (AdaptedProfile n D')]
    (horder : AdaptedBoundaryNonnegativeOrder D D') :
    PMF (NonnegativeTorusHeight n × NonnegativeTorusHeight n) :=
  (adaptedRawNormalizedOrderedCoupling D D' horder).toPMF

/-- A normalized product coupling gives CBC directly for every increasing
observable, through its ordered support and its two exact margins. -/
theorem NormalizedOrderedCoupling.normalized_sum_mul_le
    {Ω : Type*} [Fintype Ω] [LE Ω] {μ ν : SupportedFiniteLaw Ω}
    (C : NormalizedOrderedCoupling μ ν) {F : Ω → ℝ}
    (hF : ∀ {a b}, a ≤ b → F a ≤ F b) :
    (∑ x, μ.weight x * F x) / (∑ z, μ.weight z) ≤
      (∑ y, ν.weight y * F y) / ∑ z, ν.weight z := by
  simp_rw [Finset.sum_div, ← div_mul_eq_mul_div]
  calc
    (∑ x, μ.weight x / (∑ z, μ.weight z) * F x) =
        ∑ x, (∑ y, C.weight (x, y)) * F x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [C.fst_margin]
    _ = ∑ p, C.weight p * F p.1 := (sum_joint_fst F).symm
    _ ≤ ∑ p, C.weight p * F p.2 :=
      sum_mul_fst_le_sum_mul_snd hF C.nonneg C.ordered
    _ = ∑ y, (∑ x, C.weight (x, y)) * F y := sum_joint_snd F
    _ = ∑ y, ν.weight y / (∑ z, ν.weight z) * F y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [C.snd_margin]

/-- Finite-torus absolute-height CBC without an ordered-profile-pair premise.
The relative boundary order and nonemptiness/admissibility are the only
hypotheses. -/
theorem adaptedRaw_normalized_sum_mul_le_of_orderedCoupling
    {n : ℕ} [NeZero n] (D D' : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] [Nonempty (AdaptedProfile n D')]
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    {F : NonnegativeTorusHeight n → ℝ}
    (hF : ∀ {a b}, a ≤ b → F a ≤ F b) :
    (∑ ξ, adaptedRawWeight D ξ * F ξ) / (∑ ξ, adaptedRawWeight D ξ) ≤
      (∑ ξ, adaptedRawWeight D' ξ * F ξ) / ∑ ξ, adaptedRawWeight D' ξ :=
  (adaptedRawNormalizedOrderedCoupling D D' horder).normalized_sum_mul_le hF

end
end SquareIce.TorusLimit.RaySpinkaM2

#check @SquareIce.TorusLimit.RaySpinkaM2.absoluteAdaptedCondition_inf_of_nonnegativeOrder
#check @SquareIce.TorusLimit.RaySpinkaM2.absoluteAdaptedCondition_sup_of_nonnegativeOrder
#check @SquareIce.TorusLimit.RaySpinkaM2.adaptedProfileMinimum
#check @SquareIce.TorusLimit.RaySpinkaM2.adaptedProfileMaximum
#check @SquareIce.TorusLimit.RaySpinkaM2.adaptedProfileMinimum_le
#check @SquareIce.TorusLimit.RaySpinkaM2.adaptedProfile_le_maximum
#check @SquareIce.TorusLimit.RaySpinkaM2.adaptedProfileMinimum_le_maximum_of_nonnegativeOrder
#print axioms SquareIce.TorusLimit.RaySpinkaM2.absoluteAdaptedCondition_inf_of_nonnegativeOrder
#print axioms SquareIce.TorusLimit.RaySpinkaM2.absoluteAdaptedCondition_sup_of_nonnegativeOrder
#print axioms SquareIce.TorusLimit.RaySpinkaM2.adaptedProfileMinimum
#print axioms SquareIce.TorusLimit.RaySpinkaM2.adaptedProfileMaximum
#print axioms SquareIce.TorusLimit.RaySpinkaM2.adaptedProfileMinimum_le
#print axioms SquareIce.TorusLimit.RaySpinkaM2.adaptedProfile_le_maximum
#print axioms SquareIce.TorusLimit.RaySpinkaM2.adaptedProfileMinimum_le_maximum_of_nonnegativeOrder

#check @SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling
#check @SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.weight
#check @SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.nonneg
#check @SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.sum_weight
#check @SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.fst_margin
#check @SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.snd_margin
#check @SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.ordered
#check @SquareIce.TorusLimit.RaySpinkaM2.exists_normalizedOrderedCoupling_of_coupledRun
#check @SquareIce.TorusLimit.RaySpinkaM2.tendsto_adaptedRaw_pointMass_vertexRoundRobin_apply
#check @SquareIce.TorusLimit.RaySpinkaM2.adaptedRawNormalizedOrderedCoupling
#check @SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.normalized_sum_mul_le
#check @SquareIce.TorusLimit.RaySpinkaM2.adaptedRaw_normalized_sum_mul_le_of_orderedCoupling
#print axioms SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling
#print axioms SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.weight
#print axioms SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.nonneg
#print axioms SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.sum_weight
#print axioms SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.fst_margin
#print axioms SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.snd_margin
#print axioms SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.ordered
#print axioms SquareIce.TorusLimit.RaySpinkaM2.exists_normalizedOrderedCoupling_of_coupledRun
#print axioms SquareIce.TorusLimit.RaySpinkaM2.tendsto_adaptedRaw_pointMass_vertexRoundRobin_apply
#print axioms SquareIce.TorusLimit.RaySpinkaM2.adaptedRawNormalizedOrderedCoupling
#print axioms SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.normalized_sum_mul_le
#print axioms SquareIce.TorusLimit.RaySpinkaM2.adaptedRaw_normalized_sum_mul_le_of_orderedCoupling

#check @SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.toPMF
#check @SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.toPMF_apply
#check @SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.ordered_of_mem_support
#check @SquareIce.TorusLimit.RaySpinkaM2.adaptedRawNormalizedOrderedPMF
#print axioms SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.toPMF
#print axioms SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.toPMF_apply
#print axioms SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.ordered_of_mem_support
#print axioms SquareIce.TorusLimit.RaySpinkaM2.adaptedRawNormalizedOrderedPMF

#check @SquareIce.TorusLimit.RaySpinkaM2.normalizedSupportedPMF
#check @SquareIce.TorusLimit.RaySpinkaM2.normalizedSupportedPMF_apply
#check @SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.map_fst
#check @SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.map_snd
#print axioms SquareIce.TorusLimit.RaySpinkaM2.normalizedSupportedPMF
#print axioms SquareIce.TorusLimit.RaySpinkaM2.normalizedSupportedPMF_apply
#print axioms SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.map_fst
#print axioms SquareIce.TorusLimit.RaySpinkaM2.NormalizedOrderedCoupling.map_snd
