import SquareIce.Probability.RaySpinkaPlanarFKG

open scoped BigOperators ENNReal
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka

namespace SquareIce.RaySpinkaPlanarFKG.Client

open SquareIce.RaySpinkaPlanarFKG

noncomputable section

/-- One isolated odd square-lattice vertex. -/
def oddPoint : Set Lattice := {(0, 1)}

/-- Its unique inhabitant as an element of the domain subtype. -/
def odd : oddPoint := ⟨(0, 1), rfl⟩

noncomputable instance oddPointFintype : Fintype oddPoint := by
  classical
  unfold oddPoint
  infer_instance

private lemma odd_ext (v : oddPoint) : v = odd := by
  apply Subtype.ext
  simpa [oddPoint, odd] using v.2

private lemma no_odd_adjacent {u v : oddPoint} : ¬ ColoringAdjacent u.1 v.1 := by
  intro huv
  have heq : u = v := (odd_ext u).trans (odd_ext v).symm
  subst v
  exact (SimpleGraph.Adj.ne (G := RaySpinkaGeneralHeight.latticeGraph) huv) rfl

private lemma odd_not_even (v : oddPoint) : ¬ EvenVertex v.1 := by
  rw [odd_ext v]
  norm_num [odd, EvenVertex]

/-- A constant source height on the isolated odd vertex. -/
def height (z : ℤ) : PlanarHeight oddPoint where
  val := fun _ => z
  property := by
    constructor
    · intro u v huv
      exact False.elim (no_odd_adjacent huv)
    · intro v hv
      exact False.elim (odd_not_even v hv)

/-- The symmetric three-value boundary condition `[-2,2]`. -/
def source : PlanarBoundaryData oddPoint where
  Bpos := ∅
  Bsym := Set.univ
  lower := fun _ => ((-2 : ℤ) : EInt)
  upper := fun _ => ((2 : ℤ) : EInt)
  ordered := by
    intro v
    exact WithBotTop.coe_le_coe.mpr (by norm_num)
  disjoint := by simp
  positive := by simp
  symmetric := by
    intro v hv
    simpa only [IntegerInterval, TorusLimit.boundaryInterval] using
      (TorusLimit.boundaryInterval_neg_finite 2)

/-- The strictly positive singleton boundary condition `{2}`. -/
def target : PlanarBoundaryData oddPoint where
  Bpos := Set.univ
  Bsym := ∅
  lower := fun _ => ((2 : ℤ) : EInt)
  upper := fun _ => ((2 : ℤ) : EInt)
  ordered := by
    intro v
    exact WithBotTop.coe_le_coe.mpr (by norm_num)
  disjoint := by simp
  positive := by
    intro v hv z hz
    change ((2 : ℤ) : EInt) ≤ (z : EInt) ∧ (z : EInt) ≤ 2 at hz
    change 1 ≤ z
    have hz' : 2 ≤ z := WithBotTop.coe_le_coe.mp hz.1
    omega
  symmetric := by simp

/-- The actual ordered boundary comparison used in the client. -/
theorem source_le_target : BoundaryOrder source target where
  boundary_eq := by simp [PlanarBoundaryData.boundary, source, target]
  Bpos_subset := by simp [source]
  lower_le := by
    intro v
    exact WithBotTop.coe_le_coe.mpr (by norm_num [source, target])
  upper_le := by
    intro v
    exact WithBotTop.coe_le_coe.mpr (by norm_num [source, target])

/-- Every source configuration has one of the three permitted values. -/
lemma source_value_interval (h : SignedHom source) :
    h.1.1 odd ∈ IntegerInterval ((-2 : ℤ) : EInt) (2) := by
  exact h.2 odd (Or.inr (Set.mem_univ odd))

/-- Every target configuration is identically two. -/
lemma target_value_eq_two (h : SignedHom target) : h.1.1 odd = 2 := by
  have hz := h.2 odd (Or.inl (Set.mem_univ odd))
  change ((2 : ℤ) : EInt) ≤ (h.1.1 odd : EInt) ∧ (h.1.1 odd : EInt) ≤ 2 at hz
  exact le_antisymm (WithBotTop.coe_le_coe.mp hz.2) (WithBotTop.coe_le_coe.mp hz.1)

/-- A small integer code used to prove finiteness without assuming a global
finite type for unconstrained heights. -/
def code (z : ℤ) : Fin 5 :=
  if z = -2 then 0 else if z = -1 then 1 else if z = 0 then 2 else
    if z = 1 then 3 else 4

private lemma finite_signedHom_of_interval {C : PlanarBoundaryData oddPoint}
    (hC : ∀ h : SignedHom C, h.1.1 odd ∈ IntegerInterval ((-2 : ℤ) : EInt) (2)) :
    Finite (SignedHom C) := by
  let f : SignedHom C → Fin 5 := fun h => code (h.1.1 odd)
  apply Finite.of_injective f
  intro h k heq
  have hh := hC h
  have hk := hC k
  change (((-2 : ℤ) : EInt) ≤ (h.1.1 odd : EInt) ∧ (h.1.1 odd : EInt) ≤ 2) at hh
  change (((-2 : ℤ) : EInt) ≤ (k.1.1 odd : EInt) ∧ (k.1.1 odd : EInt) ≤ 2) at hk
  have hh' : -2 ≤ h.1.1 odd ∧ h.1.1 odd ≤ 2 :=
    ⟨WithBotTop.coe_le_coe.mp hh.1, WithBotTop.coe_le_coe.mp hh.2⟩
  have hk' : -2 ≤ k.1.1 odd ∧ k.1.1 odd ≤ 2 :=
    ⟨WithBotTop.coe_le_coe.mp hk.1, WithBotTop.coe_le_coe.mp hk.2⟩
  have hval : h.1.1 odd = k.1.1 odd := by
    dsimp [f] at heq
    have heq' := congrArg Fin.val heq
    dsimp [code] at heq'
    split_ifs at heq' <;> norm_num at heq' <;> omega
  apply Subtype.ext
  apply Subtype.ext
  funext v
  rw [odd_ext v, hval]

/-- Finite normalized source admissibility, proved directly from its signed
configuration space. -/
instance sourceAdmissible : Admissible source where
  finite := finite_signedHom_of_interval source_value_interval
  nonempty := by
    let h : PlanarHeight oddPoint := height 0
    refine ⟨⟨h, ?_⟩⟩
    intro v hv
    rw [odd_ext v]
    change ((-2 : ℤ) : EInt) ≤ (h.1 odd : EInt) ∧ (h.1 odd : EInt) ≤ 2
    exact ⟨WithBotTop.coe_le_coe.mpr (by simp [h, height]),
      WithBotTop.coe_le_coe.mpr (by norm_num [h, height])⟩

/-- Finite normalized target admissibility, with its actual wired singleton
configuration as the nonemptiness witness. -/
instance targetAdmissible : Admissible target where
  finite := finite_signedHom_of_interval (fun h => by
    have htwo := target_value_eq_two h
    change ((-2 : ℤ) : EInt) ≤ (h.1.1 odd : EInt) ∧
      (h.1.1 odd : EInt) ≤ ((2 : ℤ) : EInt)
    rw [htwo]
    exact ⟨WithBotTop.coe_le_coe.mpr (by norm_num), le_rfl⟩)
  nonempty := by
    let h : PlanarHeight oddPoint := height 2
    refine ⟨⟨h, ?_⟩⟩
    intro v hv
    rw [odd_ext v]
    change ((2 : ℤ) : EInt) ≤ (h.1 odd : EInt) ∧ (h.1 odd : EInt) ≤ 2
    exact ⟨WithBotTop.coe_le_coe.mpr (by simp [h, height]),
      WithBotTop.coe_le_coe.mpr (by norm_num [h, height])⟩

/-- The zero exterior profile, with one empty positive-support cluster set. -/
def zeroProfile : AbsoluteHom source :=
  ⟨⟨fun _ => 0, ⟨(height 0).2, by simp [height]⟩⟩, by
    intro v hv
    rw [odd_ext v]
    change ((-2 : ℤ) : EInt) ≤ (height 0).1 odd ∧ ((height 0).1 odd : EInt) ≤ 2
    exact ⟨WithBotTop.coe_le_coe.mpr (by norm_num [height]),
      WithBotTop.coe_le_coe.mpr (by norm_num [height])⟩⟩

/-- The positive exterior profile, with one free sign-component and hence
weight `2^1 = 2`. -/
def twoProfile : AbsoluteHom source :=
  ⟨⟨fun _ => 2, ⟨(height 2).2, by simp [height]⟩⟩, by
    intro v hv
    rw [odd_ext v]
    change ((-2 : ℤ) : EInt) ≤ (height 2).1 odd ∧ ((height 2).1 odd : EInt) ≤ 2
    exact ⟨WithBotTop.coe_le_coe.mpr (by norm_num [height]),
      WithBotTop.coe_le_coe.mpr (by norm_num [height])⟩⟩

/-- Strict comparison of the actual normalized expectations attached to the
client's nonconstant ordered boundary conditions. -/
theorem actual_absolute_cbc :
    (∑ x : AbsoluteHom source, profileWeight source x * (x.1.1 odd : ℝ)) /
        (∑ x : AbsoluteHom source, profileWeight source x) ≤
      (∑ x : AbsoluteHom target, profileWeight target x * (x.1.1 odd : ℝ)) /
        (∑ x : AbsoluteHom target, profileWeight target x) := by
  let F : PlanarProfile oddPoint → ℝ := fun x => (x.1 odd : ℝ)
  have hmono : Monotone F := by
    intro a b hab
    change (a.1 odd : ℝ) ≤ (b.1 odd : ℝ)
    exact_mod_cast hab odd
  exact absoluteHom_cbc source target source_le_target F hmono

/-- Positive association for a nonconstant signed observable on the actual
source law. -/
theorem actual_signed_fkg :
    ((∑ h : SignedHom source, (h.1.1 odd : ℝ)) /
        (Fintype.card (SignedHom source) : ℝ)) *
      ((∑ h : SignedHom source, (h.1.1 odd : ℝ)) /
        (Fintype.card (SignedHom source) : ℝ)) ≤
    (∑ h : SignedHom source, (h.1.1 odd : ℝ) * (h.1.1 odd : ℝ)) /
      (Fintype.card (SignedHom source) : ℝ) := by
  let F : SignedHom source → ℝ := fun h => (h.1.1 odd : ℝ)
  have hmono : Monotone F := by
    intro a b hab
    change (a.1.1 odd : ℝ) ≤ (b.1.1 odd : ℝ)
    exact_mod_cast hab odd
  exact signedHom_fkg source F F hmono hmono

/-- Exact first marginal of the ordered law attached to these boundary data. -/
theorem actual_coupling_fst :
    (planarAbsoluteOrderedPMF source target source_le_target).map Prod.fst =
      TorusLimit.RaySpinkaM2.normalizedSupportedPMF (crossLeftLaw source target) := by
  exact planarAbsoluteOrderedPMF_map_fst source target source_le_target

/-- Exact second marginal of that law. -/
theorem actual_coupling_snd :
    (planarAbsoluteOrderedPMF source target source_le_target).map Prod.snd =
      TorusLimit.RaySpinkaM2.normalizedSupportedPMF (crossRightLaw source target) := by
  exact planarAbsoluteOrderedPMF_map_snd source target source_le_target

/-- Positive-mass pairs in the client's genuine product law are ordered. -/
theorem actual_coupling_ordered
    {p : CrossProfiles source target × CrossProfiles source target}
    (hp : p ∈ (planarAbsoluteOrderedPMF source target source_le_target).support) :
    p.1 ≤ p.2 := by
  exact planarAbsoluteOrderedPMF_ordered source target source_le_target hp

end
end SquareIce.RaySpinkaPlanarFKG.Client
