import SquareIce.RaySpinka.Coupling.TerminalCommonInterior
import SquareIce.RaySpinka.Exploration.FirstSearchProtection

set_option warningAsError true

/-! We restrict the padded height of the ordered search to its original
domain. Each height on the smaller domain has the same number of extensions,
one for each choice of the exterior signs. -/

open scoped ENNReal
open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.UnpadMarginal
open FiniteHeight EvenDomainPadding ExactAbsoluteObservation

noncomputable section

private theorem uniform_fst (X Y : Type) [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    (PMF.uniformOfFintype (X × Y)).map Prod.fst = PMF.uniformOfFintype X := by
  classical
  apply PMF.ext
  intro x
  let e : {z : X × Y // z.1 = x} ≃ Y :=
    ⟨fun z => z.1.2, fun y => ⟨(x, y), rfl⟩, fun z => Subtype.ext (Prod.ext z.2.symm rfl),
      fun _ => rfl⟩
  rw [uniformObservation_mass, Fintype.card_congr e, Fintype.card_prod,
    PMF.uniformOfFintype_apply, Nat.cast_mul, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), mul_comm _ (Fintype.card Y : ℝ≥0∞)⁻¹,
    ENNReal.mul_inv_cancel_left (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card Y ≠ 0))
      (ENNReal.natCast_ne_top _)]

variable {D E : Finset Lattice} [Nonempty (Height01 E)]

/-- We extend restriction arbitrarily off the padded fibre. -/
def project (hED : E ⊆ D) (hE : EvenBoundary E) : Height01 D → Height01 E :=
  Function.extend Subtype.val (restrict hED hE) (fun _ => Classical.arbitrary _)

variable [Fintype (PaddedHeight D E)] [Nonempty (PaddedHeight D E)]

theorem project_apply (hED : E ⊆ D) (hE : EvenBoundary E) {h : Height01 D}
    (hh : h ∈ ((PMF.uniformOfFintype (PaddedHeight D E)).map Subtype.val).support)
    (v : E) : (project hED hE h).1 v = h.1 ⟨v.1,hED v.2⟩ := by
  obtain ⟨g, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
  erw [project, Subtype.val_injective.extend_apply]
  rfl

theorem project_uniform [Fintype (Height01 E)] (hED : E ⊆ D)
    (hD : EvenBoundary D) (hE : EvenBoundary E) :
    ((PMF.uniformOfFintype (PaddedHeight D E)).map Subtype.val).map (project hED hE) =
      PMF.uniformOfFintype (Height01 E) := by
  erw [← uniform_padding_map hED hD hE, PMF.map_comp, PMF.map_comp]
  have h : project hED hE ∘ (Subtype.val ∘ paddingEquiv hED hD hE) = Prod.fst := by
    funext z
    erw [Function.comp_apply, Function.comp_apply, project, Subtype.val_injective.extend_apply]
    exact congrArg Prod.fst ((paddingEquiv hED hD hE).symm_apply_apply z)
  erw [h, uniform_fst]

end
end SquareIce.RaySpinka.UnpadMarginal

/-!
# Coupling after the ordered search

We couple the heights on nested domains by the ordered absolute-value
exploration of Ray–Spinka, §4.2, Steps 2 and 3. We average any coupling
of the conditional laws over the terminal observations. In the case of a
zero boundary we sample the common interior before averaging.
-/

namespace SquareIce.RaySpinka.OrderedInteriorCoupling

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight EvenDomainPadding ExactAbsoluteObservation ActualOrderedInitialState
open CommonDomainObservation OrderedMaximalSearch AdaptiveTerminalClient FirstSearchProtection
open MaximalDomainSelectionFibre UnpadMarginal
open SquareIce.RaySpinkaPlanarFKG

variable {D E : Finset Lattice} {M : ℕ}
variable [Fintype (Height01 D)] [Nonempty (Height01 D)]

omit [Fintype (Height01 D)] in
private theorem recover_height (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    {p q : PMF (Height01 D)} (heq : p.map (toAmbient hM) = q.map (toAmbient hM)) : p = q := by
  have hi : Function.Injective (toAmbient hM) := by
    intro f g h
    exact Subtype.ext (congrArg (fun z => z.1.1) h)
  have h := congrArg (PMF.map (Function.invFun (toAmbient hM))) heq
  simpa only [PMF.map_comp, (Function.leftInverse_invFun hi).comp_eq_id, PMF.map_id] using h

omit [Fintype (Height01 D)] [Nonempty (Height01 D)] in
/-- We read the same absolute height before and after embedding in the bounded space. -/
theorem completionGood_toAmbient (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (p : ℤ → Prop) (y : Height01 D) :
    completionGood p (toAmbient hM y) = heightGood p y := by
  funext u
  by_cases hu : u ∈ D
  · rw [completionGood, dif_pos (show u ∈ (D : Set Lattice) from hu),
      heightGood, dif_pos hu]
    rfl
  · rw [completionGood, dif_neg (show u ∉ (D : Set Lattice) from hu),
      heightGood, dif_neg hu]

/-- We sample the terminal observation and then a coupling of the two conditional
height laws. We retain every relation satisfied on the support of each coupling. -/
theorem assemble (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    [Fintype (PaddedHeight D E)] [Nonempty (PaddedHeight D E)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (k : Height01 E) (hF : FiniteSimplyConnected E) (a root : Lattice) (ha : a ∉ E)
    (p : ℤ → Prop) (R : Height01 D → Height01 D → Prop)
    (K : PMF (Height01 D × Height01 D) → Prop)
    (avg : ∀ (q : OrderedObservationState (D : Set Lattice) M → PMF (Height01 D × Height01 D)),
      let μ := firstSearch hM hED hD hE k E hED hF a root ha (fun _ => True) p
      (∀ s ∈ μ.support, K (q s)) → K (μ.bind q))
    (finish : ∀ s ∈ (firstSearch hM hED hD hE k E hED hF a root ha (fun _ => True) p).support,
      ∃ q : PMF (Height01 D × Height01 D),
        q.map (fun z => toAmbient hM z.1) = s.lowLaw ∧
        q.map (fun z => toAmbient hM z.2) = s.highLaw ∧
        (∀ z ∈ q.support, R z.1 z.2) ∧ K q) :
    ∃ q : PMF (Height01 D × Height01 D),
      q.map Prod.fst = (PMF.uniformOfFintype (PaddedHeight D E)).map Subtype.val ∧
      q.map Prod.snd = PMF.uniformOfFintype (Height01 D) ∧
      (∀ z ∈ q.support, R z.1 z.2) ∧ K q := by
  classical
  let μ := firstSearch hM hED hD hE k E hED hF a root ha (fun _ => True) p
  let : Nonempty (PMF (Height01 D × Height01 D)) := ⟨PMF.pure (Classical.arbitrary _)⟩
  choose! q hq using finish
  have hm := firstSearch_marginals hM hED hD hE k E hED hF a root ha (fun _ => True) p
  refine ⟨μ.bind q, recover_height hM ?_, recover_height hM ?_, ?_, avg q (fun s hs => (hq s hs).2.2.2)⟩
  · erw [PMF.map_comp, PMF.map_bind, PMF.map_comp]
    exact (bind_congr_support μ _ _ (fun s hs => (hq s hs).1)).trans hm.1
  · rw [PMF.map_comp, PMF.map_bind]
    exact (bind_congr_support μ _ _ (fun s hs => (hq s hs).2.1)).trans hm.2
  · intro z hz
    obtain ⟨s, hs, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    exact (hq s hs).2.2.1 z hz

/-- We discard the exterior signs of the smaller height. The relation on
the two original domains need only depend on the restriction of that height. -/
theorem unpad [Fintype (Height01 E)] [Nonempty (Height01 E)]
    [Fintype (PaddedHeight D E)] [Nonempty (PaddedHeight D E)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (R : Height01 D → Height01 D → Prop) (T : Height01 E → Height01 D → Prop)
    (hRT : ∀ (x y : Height01 D) (w : Height01 E),
      (∀ v : E, w.1 v = x.1 ⟨v.1,hED v.2⟩) → R x y → T w y)
    (K : PMF (Height01 D × Height01 D) → Prop)
    (J : PMF (Height01 E × Height01 D) → Prop)
    (keep : ∀ q : PMF (Height01 D × Height01 D),
      q.map Prod.fst = (PMF.uniformOfFintype (PaddedHeight D E)).map Subtype.val →
      K q → J (q.map (fun z => (project hED hE z.1, z.2))))
    (padded : ∃ q : PMF (Height01 D × Height01 D),
      q.map Prod.fst = (PMF.uniformOfFintype (PaddedHeight D E)).map Subtype.val ∧
      q.map Prod.snd = PMF.uniformOfFintype (Height01 D) ∧
      (∀ z ∈ q.support, R z.1 z.2) ∧ K q) :
    ∃ q : PMF (Height01 E × Height01 D),
      q.map Prod.fst = PMF.uniformOfFintype (Height01 E) ∧
      q.map Prod.snd = PMF.uniformOfFintype (Height01 D) ∧
      (∀ z ∈ q.support, T z.1 z.2) ∧ J q := by
  obtain ⟨q, hl, hr, hagree, hk⟩ := padded
  refine ⟨q.map (fun z => (project hED hE z.1, z.2)), ?_, ?_, ?_, keep q hl hk⟩
  · rw [PMF.map_comp]
    change q.map (project hED hE ∘ Prod.fst) = _
    rw [← PMF.map_comp, hl]
    exact project_uniform hED hD hE
  · rw [PMF.map_comp]
    exact hr
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have hu : w.1 ∈ (q.map Prod.fst).support := (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
    rw [hl] at hu
    exact hRT w.1 w.2 _ (project_apply hED hE hu) (hagree w hw)

/-- We remove the auxiliary height bound and the exterior signs. On every
zero-boundary domain of the larger height inside the smaller domain and
containing the root, the two colourings agree. -/
theorem exists_coupling [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteSimplyConnected E) (a root : Lattice) (ha : a ∉ E) :
    ∃ q : PMF (Height01 E × Height01 D),
      q.map Prod.fst = PMF.uniformOfFintype (Height01 E) ∧
      q.map Prod.snd = PMF.uniformOfFintype (Height01 D) ∧
      ∀ z ∈ q.support, ∀ H, MaximalEvenDomain.Admissible E root
        (fun v => True ∧ heightGood (fun r => r = 0) z.2 v) H →
        ∀ v : E, v.1 ∈ H → (z.1.1 v : ZMod 3) = (z.2.1 ⟨v.1, hED v.2⟩ : ZMod 3) := by
  classical
  obtain ⟨M, hM⟩ := exists_height_bound (D := D)
  let h : Height01 D := Classical.arbitrary _
  let := boundedSigned_admissible M (planarOfHeight01 h) (fun v => hM h ⟨v.1,v.2⟩)
  let := Fintype.ofEquiv _ (paddingEquiv hED hD hE)
  let k : Height01 E := Classical.arbitrary _
  let : Nonempty (PaddedHeight D E) := ⟨pad hED hD hE k (fun _ => false)⟩
  let P : Lattice → Prop := fun _ => True
  let p : ℤ → Prop := fun r => r = 0
  let admissible (y : Height01 D) := MaximalEvenDomain.Admissible E root
    (fun v => True ∧ heightGood p y v)
  let R (x y : Height01 D) := ∀ H, admissible y H →
    ∀ v : D, v.1 ∈ H → (x.1 v : ZMod 3) = (y.1 v : ZMod 3)
  let T (x : Height01 E) (y : Height01 D) := ∀ H, admissible y H →
    ∀ v : E, v.1 ∈ H → (x.1 v : ZMod 3) = (y.1 ⟨v.1, hED v.2⟩ : ZMod 3)
  suffices ∃ q : PMF (Height01 E × Height01 D),
      q.map Prod.fst = PMF.uniformOfFintype (Height01 E) ∧
      q.map Prod.snd = PMF.uniformOfFintype (Height01 D) ∧
      (∀ z ∈ q.support, T z.1 z.2) ∧ True by
    obtain ⟨q, hl, hr, hs, _⟩ := this
    exact ⟨q, hl, hr, hs⟩
  refine unpad hED hD hE R T ?_ (fun _ => True) (fun _ => True) (fun _ _ _ => trivial)
    (assemble hM hED hD hE k hF a root ha p R (fun _ => True) (fun _ _ => trivial) ?_)
  · intro x y w hw h H hH v hv
    rw [hw]
    exact h H hH ⟨v.1, hED v.2⟩ hv
  intro s hs
  let sel := possible E hF a root ha P p s
  have hb := firstSearch_outer_boundary hM hED hD hE k E hED hF a root ha P hs
  have hg : ∀ G, sel = some G → TerminalCommonInterior.Good s G := by
    intro G hG
    obtain ⟨hGE, he, hr⟩ := firstSearch_protection hM hED hD hE k E hED hF a root ha
      P (Finset.Subset.refl E) hs hG
    refine ⟨hGE.trans hED, he, hr, ?_⟩
    intro x hx y hy
    exact firstSearch_common_zero_boundary hM hED hD hE k E hED hF a root ha P hs hG hx hy
  obtain ⟨q, hl, hr, hagree⟩ := TerminalCommonInterior.exists_law hM hD s hb sel hg
  refine ⟨q, hl, hr, ?_, trivial⟩
  intro z hz H hH v hv
  have hy : toAmbient hM z.2 ∈ s.highLaw.support := by
    rw [← hr]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩
  have stop := firstSearch_stopped hM hED hD hE k E hED hF a root ha P p hs
  have correct := terminal_correct (fun _ hv => hED hv) hF a root ha P p s
    (completionGood p (toAmbient hM z.2)) stop (highGood_of_completion p s hy)
  rw [completionGood_toAmbient] at correct
  cases he : possible E hF a root ha P p s with
  | none =>
    rw [he] at correct
    exact (correct ⟨H, hH⟩).elim
  | some G =>
    rw [he] at correct
    exact hagree G he z hz v (correct.2.2 H hH hv)

end SquareIce.RaySpinka.OrderedInteriorCoupling
