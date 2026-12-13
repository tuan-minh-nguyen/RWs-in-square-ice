import SquareIce.TorusLimit.Bridge.RectangularLimitEntropy
import SquareIce.TorusLimit.Entropy.RectangularCounting

/-!
# Weak limit of the unrestricted rectangular torus laws

We bound the entropy of a finite sample by the sum of entropies of translated
square restrictions. Using the rectangular counting bound, we show that every
weak limit has maximal colouring entropy. We then use the uniqueness result
cited by Ray and Spinka (arXiv:2004.00028, Section 1).
-/

set_option autoImplicit false

open scoped BigOperators ENNReal ProbabilityTheory Topology
open Filter MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact Entropy FiniteEntropy M7 CommonLimit.Bridge
open RaySpinkaGeneralHeight RaySpinkaFiniteRectangles

noncomputable section

private abbrev RectSample (m l : ℕ) :=
  RectIceEnvironment (m + 1) (l + 1) × ZMod 3

private abbrev rectColor {m l : ℕ} (p : RectSample m l) : ProperColoring :=
  shiftedIceColoring (rectPeriodicLift p.1, p.2)

private abbrev RectBoxIndex (m l b : ℕ) :=
  Fin ((m + 1) / (b + 1) + 1) × Fin ((l + 1) / (b + 1) + 1)

private def rectBoxShift {m l b : ℕ} (a : RectBoxIndex m l b) : Lattice :=
  (((a.1.val * (b + 1) : ℕ) : ℤ) - 1, ((a.2.val * (b + 1) : ℕ) : ℤ) - 1)

private def rectObservation {m l : ℕ} (b : ℕ) (a : RectBoxIndex m l b)
    (p : RectSample m l) : BoxColoring b :=
  boxRestriction b (nativeColorTranslate (rectBoxShift a) (rectColor p))

/-- A proper colouring determines a nearest-neighbour height difference. -/
private theorem rectColor_diff {m l : ℕ} {p q : RectSample m l}
    {x y : Lattice} (hp : |normalizedHeight (rectPeriodicLift p.1) x -
      normalizedHeight (rectPeriodicLift p.1) y| = 1)
    (hq : |normalizedHeight (rectPeriodicLift q.1) x -
      normalizedHeight (rectPeriodicLift q.1) y| = 1)
    (hx : (rectColor p).1 x = (rectColor q).1 x)
    (hy : (rectColor p).1 y = (rectColor q).1 y) :
    normalizedHeight (rectPeriodicLift p.1) x - normalizedHeight (rectPeriodicLift p.1) y =
      normalizedHeight (rectPeriodicLift q.1) x - normalizedHeight (rectPeriodicLift q.1) y := by
  apply eq_of_abs_one_of_cast_eq hp hq
  change ((normalizedHeight (rectPeriodicLift p.1) x : ℤ) : ZMod 3) + p.2 =
    ((normalizedHeight (rectPeriodicLift q.1) x : ℤ) : ZMod 3) + q.2 at hx
  change ((normalizedHeight (rectPeriodicLift p.1) y : ℤ) : ZMod 3) + p.2 =
    ((normalizedHeight (rectPeriodicLift q.1) y : ℤ) : ZMod 3) + q.2 at hy
  rw [Int.cast_sub, Int.cast_sub]
  calc
    _ = (((normalizedHeight (rectPeriodicLift p.1) x : ℤ) : ZMod 3) + p.2) -
        (((normalizedHeight (rectPeriodicLift p.1) y : ℤ) : ZMod 3) + p.2) :=
      (add_sub_add_right_eq_sub _ _ _).symm
    _ = _ := by rw [hx, hy, add_sub_add_right_eq_sub]

/-- The union of the observed squares contains both endpoints of every
height difference used in recovering the rectangular arrows. -/
private theorem rectObservation_joint_injective (m l b : ℕ) :
    Function.Injective (fun p : RectSample m l => fun a => rectObservation b a p) := by
  intro p q h
  have cover (x y : ℕ) (hx : x ≤ m + 1) (hy : y ≤ l + 1) :
      (rectColor p).1 ((x : ℤ) - 1, (y : ℤ) - 1) =
        (rectColor q).1 ((x : ℤ) - 1, (y : ℤ) - 1) := by
    let a : RectBoxIndex m l b :=
      (⟨x / (b + 1), Nat.lt_succ_of_le (Nat.div_le_div_right hx)⟩,
        ⟨y / (b + 1), Nat.lt_succ_of_le (Nat.div_le_div_right hy)⟩)
    have hmod (t : ℕ) : ((t % (b + 1) : ℕ) : ℤ) ≤ (b : ℤ) := by
      exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt t (Nat.succ_pos b))
    let v : Rectangle (b : ℤ) (b : ℤ) :=
      ⟨(((x % (b + 1) : ℕ) : ℤ), ((y % (b + 1) : ℕ) : ℤ)),
        ⟨⟨by positivity, by positivity⟩, hmod x, hmod y⟩⟩
    have harg (t : ℕ) :
        ((t % (b + 1) : ℕ) : ℤ) + (((t / (b + 1) * (b + 1) : ℕ) : ℤ) - 1) =
          (t : ℤ) - 1 := by
      rw [← add_sub_assoc]
      congr 1
      exact_mod_cast (show t % (b + 1) + t / (b + 1) * (b + 1) = t by
        rw [Nat.mul_comm (t / (b + 1)), Nat.mod_add_div])
    have hv := congrArg (fun c : BoxColoring b => c.1 v) (congrFun h a)
    change (rectColor p).1
        (((x % (b + 1) : ℕ) : ℤ) + (((x / (b + 1) * (b + 1) : ℕ) : ℤ) - 1),
          ((y % (b + 1) : ℕ) : ℤ) + (((y / (b + 1) * (b + 1) : ℕ) : ℤ) - 1)) =
      (rectColor q).1
        (((x % (b + 1) : ℕ) : ℤ) + (((x / (b + 1) * (b + 1) : ℕ) : ℤ) - 1),
          ((y % (b + 1) : ℕ) : ℤ) + (((y / (b + 1) * (b + 1) : ℕ) : ℤ) - 1)) at hv
    simpa only [harg] using hv
  apply Prod.ext
  · apply Subtype.ext
    apply RectConfiguration.ext
    funext v i
    let z : Lattice := ((v.1.val : ℤ), (v.2.val : ℤ))
    have hz : rectVertexMod (m + 1) (l + 1) z = v := by
      apply Prod.ext <;> simp [z, rectVertexMod]
    have hx := ZMod.val_lt v.1
    have hy := ZMod.val_lt v.2
    have h0 : (rectColor p).1 z = (rectColor q).1 z := by
      simpa only [z, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
        cover (v.1.val + 1) (v.2.val + 1) hx hy
    apply arrowIntValue_injective
    have hp := rectPeriodicLift_arrow (m + 1) (l + 1) p.1 i z
    have hq := rectPeriodicLift_arrow (m + 1) (l + 1) q.1 i z
    rw [hz] at hp hq
    rw [← hp, ← hq]
    fin_cases i
    · change (rectPeriodicLift p.1).omega1 z = (rectPeriodicLift q.1).omega1 z
      rw [(normalizedHeight_rep (rectPeriodicLift p.1) z).1,
        (normalizedHeight_rep (rectPeriodicLift q.1) z).1]
      apply rectColor_diff
      · rw [← (normalizedHeight_rep (rectPeriodicLift p.1) z).1]
        rcases (rectPeriodicLift p.1).omega1_pm z with e | e <;> simp [e]
      · rw [← (normalizedHeight_rep (rectPeriodicLift q.1) z).1]
        rcases (rectPeriodicLift q.1).omega1_pm z with e | e <;> simp [e]
      · exact h0
      · simpa only [z, Prod.mk_sub_mk, sub_zero, Nat.cast_add, Nat.cast_one,
          add_sub_cancel_right] using cover (v.1.val + 1) v.2.val hx hy.le
    · change (rectPeriodicLift p.1).omega2 z = (rectPeriodicLift q.1).omega2 z
      rw [(normalizedHeight_rep (rectPeriodicLift p.1) z).2,
        (normalizedHeight_rep (rectPeriodicLift q.1) z).2]
      apply rectColor_diff
      · rw [← (normalizedHeight_rep (rectPeriodicLift p.1) z).2]
        rcases (rectPeriodicLift p.1).omega2_pm z with e | e <;> simp [e]
      · rw [← (normalizedHeight_rep (rectPeriodicLift q.1) z).2]
        rcases (rectPeriodicLift q.1).omega2_pm z with e | e <;> simp [e]
      · simpa only [z, Prod.mk_sub_mk, sub_zero, Nat.cast_add, Nat.cast_one,
          add_sub_cancel_right] using cover v.1.val (v.2.val + 1) hx.le hy
      · exact h0
  · have h0 : (rectColor p).1 (0 : Lattice) = (rectColor q).1 0 := by
      simpa only [Nat.cast_one, sub_self, Prod.zero_eq_mk] using cover 1 1 (by omega) (by omega)
    change (normalizedHeight (rectPeriodicLift p.1) 0 : ZMod 3) + p.2 =
      (normalizedHeight (rectPeriodicLift q.1) 0 : ZMod 3) + q.2 at h0
    simpa only [normalizedHeight_zero, Int.cast_zero, zero_add] using h0

/-- Apply the cover to the actual independent uniform finite sample. -/
private theorem log_card_rect_le_boxEntropy (m l b : ℕ) :
    Real.log (Fintype.card (RectIceEnvironment (m + 1) (l + 1))) ≤
      (((m + 1) / (b + 1) + 1) * ((l + 1) / (b + 1) + 1) : ℕ) *
        probabilityEntropy (boxLaw (shiftedColoringLaw (rectProbability m l)) b) := by
  let P : ProbabilityMeasure (RectSample m l) :=
    ⟨(rectUniformMeasure (m + 1) (l + 1)).prod uniformShiftMeasure, inferInstance⟩
  have hP : Real.log (Fintype.card (RectIceEnvironment (m + 1) (l + 1))) ≤
      probabilityEntropy P := by
    have h := neg_log_le_probabilityEntropy_of_le P
      (δ := 1 / (Fintype.card (RectIceEnvironment (m + 1) (l + 1)) : ℝ)) (by
        rintro ⟨ω,t⟩
        change (((rectUniformMeasure (m + 1) (l + 1)).prod uniformShiftMeasure)
          { (ω,t) }).toReal ≤ _
        rw [← Set.singleton_prod_singleton, Measure.prod_prod, rectUniformMeasure_singleton,
          ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
        exact mul_le_of_le_one_right (by positivity) (measureMass_le_one uniformShiftProbability t))
    have hpos : (Fintype.card (RectIceEnvironment (m + 1) (l + 1)) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos.ne' : Fintype.card (RectIceEnvironment (m + 1) (l + 1)) ≠ 0)
    simpa only [Real.log_div one_ne_zero hpos, Real.log_one, zero_sub, neg_neg] using h
  have hmarg (a : RectBoxIndex m l b) :
      marginal P (rectObservation b a) = boxLaw (shiftedColoringLaw (rectProbability m l)) b := by
    let f : RectIceEnvironment (m + 1) (l + 1) → Environment := rectPeriodicLift
    have hf : Measurable f := measurable_rectPeriodicLift _ _
    have hp : Measure.map (Prod.map f id) (P : Measure (RectSample m l)) =
        (rectProbability m l : Measure Environment).prod uniformShiftMeasure := by
      change Measure.map (Prod.map f id)
        ((rectUniformMeasure (m + 1) (l + 1)).prod uniformShiftMeasure) = _
      rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
      rfl
    have hmap : Measure.map (rectColor (m := m) (l := l)) (P : Measure (RectSample m l)) =
        (shiftedColoringLaw (rectProbability m l) : Measure ProperColoring) := by
      change Measure.map (shiftedIceColoring ∘ Prod.map f id) (P : Measure (RectSample m l)) = _
      rw [← Measure.map_map measurable_shiftedIceColoring (hf.prodMap measurable_id), hp]
      rfl
    let z := rectBoxShift a
    have hz : MeasurePreserving (translate z) (rectProbability m l : Measure Environment)
        (rectProbability m l : Measure Environment) :=
      ⟨InfiniteVolume.measurable_translate z, rectFiniteVolumeMeasure_translate _ _ z⟩
    calc
      marginal P (rectObservation b a) =
          translatedBoxLaw (shiftedColoringLaw (rectProbability m l)) b z := by
        apply ProbabilityMeasure.toMeasure_injective
        change Measure.map ((boxRestriction b ∘ nativeColorTranslate z) ∘ rectColor)
          (P : Measure (RectSample m l)) = _
        rw [← Measure.map_map ((measurable_boxRestriction b).comp (measurable_nativeColorTranslate z))
          Measurable.of_discrete, hmap, translatedBoxLaw_toMeasure]
      _ = _ := translatedBoxLaw_eq_boxLaw_shiftedColoringLaw _ z hz b
  classical
  apply hP.trans
  have h := probabilityEntropy_le_sum_probabilityEntropy_marginal P
    (rectObservation b) (rectObservation_joint_injective m l b)
  simpa only [hmarg, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul] using h

private theorem isMaxEntropyColoringLaw_of_rectangular_tendsto
    {m l : ℕ → ℕ} {ρ : ProbabilityMeasure Environment}
    (hm : Tendsto m atTop atTop) (hl : Tendsto l atTop atTop)
    (hρ : Tendsto (fun k => rectProbability (m k) (l k)) atTop (𝓝 ρ)) :
    IsMaxEntropyColoringLaw boxTopologicalEntropy (shiftedColoringLaw ρ) := by
  have hlim := tendsto_shiftedColoringLaw _ _ hρ
  refine ⟨?_, ?_⟩
  · intro z
    apply measurePreserving_nativeColorTranslate_of_cluster (φ := id)
      (by simpa only [Function.comp_id] using hlim) z
    intro k w
    exact measurePreserving_nativeColorTranslate_shiftedColoringLaw _ w
      ⟨InfiniteVolume.measurable_translate w, rectFiniteVolumeMeasure_translate _ _ w⟩
  intro b
  let M := fun k => m k + 1
  let L := fun k => l k + 1
  have hM : Tendsto (fun k => (M k : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop.comp hm)
    simp [M]
  have hL : Tendsto (fun k => (L k : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop.comp hl)
    simp [L]
  have quotient (s : ℕ → ℕ) (hs : ∀ k, 0 < s k)
      (ht : Tendsto (fun k => (s k : ℝ)) atTop atTop) :
      Tendsto (fun k => ((s k / (b + 1) + 1 : ℕ) : ℝ) / (s k : ℝ))
        atTop (𝓝 (1 / ((b + 1 : ℕ) : ℝ))) := by
    have h := (tendsto_natDiv_div_side (b + 1) (Nat.succ_pos b) s hs ht).add
      (tendsto_const_nhds.div_atTop ht : Tendsto (fun k => (1 : ℝ) / (s k : ℝ)) atTop (𝓝 0))
    simpa only [← add_div, Nat.cast_add, Nat.cast_one, add_zero] using h
  have hupper := ((quotient M (fun _ => Nat.succ_pos _) hM).mul
    (quotient L (fun _ => Nat.succ_pos _) hL)).mul (tendsto_probabilityEntropy_boxLaw hlim b)
  have hbound (j : ℕ) : iceEntropyLower j / (evenTorusSide j : ℝ) ^ 2 ≤
      probabilityEntropy (boxLaw (shiftedColoringLaw ρ) b) / ((b + 1 : ℕ) : ℝ) ^ 2 := by
    have hlow := ((tendsto_natDiv_div_side (evenTorusSide j) (evenTorusSide_pos j) M
      (fun _ => Nat.succ_pos _) hM).mul
      (tendsto_natDiv_div_side (evenTorusSide j) (evenTorusSide_pos j) L
        (fun _ => Nat.succ_pos _) hL)).mul (tendsto_const_nhds (x := iceEntropyLower j))
    have h := le_of_tendsto_of_tendsto hlow hupper (Eventually.of_forall fun k => by
      dsimp only
      rw [div_mul_div_comm, div_mul_eq_mul_div, div_mul_div_comm, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hc := rect_log_count_lower (M := m k + 1) (L := l k + 1) (b := evenTorusSide j)
      rw [Fintype.card_congr (squareIceEnvironmentEquiv (evenTorusSide j))] at hc
      have he := log_card_rect_le_boxEntropy (m k) (l k) b
      unfold iceEntropyLower
      push_cast at hc he ⊢
      exact hc.trans he)
    calc
      _ = (1 / (evenTorusSide j : ℝ) * (1 / (evenTorusSide j : ℝ))) * iceEntropyLower j := by
        ring
      _ ≤ _ := h
      _ = _ := by ring
  exact le_of_tendsto (by simpa only [evenBoxIndex_add_one] using tendsto_iceEntropyLower_div)
    (Eventually.of_forall hbound)

/-- The uniform arrow laws converge as both side lengths tend independently
to infinity. The hypothesis is uniqueness of the stationary proper
three-colouring law of maximal entropy, as cited in Ray–Spinka, Section 1. -/
theorem nonempty_rectangularTorusLimitInput
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    Nonempty RectangularTorusLimitInput := by
  let F : Filter (ℕ × ℕ) := atTop ×ˢ atTop
  let P : ℕ × ℕ → ProbabilityMeasure Environment := fun z => rectProbability z.1 z.2
  have : F.IsCountablyGenerated := by
    dsimp only [F]
    rw [prod_atTop_atTop_eq]
    infer_instance
  have : F.NeBot := by dsimp only [F]; infer_instance
  have hmax (ρ : ProbabilityMeasure Environment) (hρ : MapClusterPt ρ F P) :
      IsMaxEntropyColoringLaw boxTopologicalEntropy (shiftedColoringLaw ρ) := by
    obtain ⟨s, hs, hs'⟩ := hρ.exists_seq_tendsto
    exact isMaxEntropyColoringLaw_of_rectangular_tendsto
      (tendsto_fst.comp hs') (tendsto_snd.comp hs') hs
  obtain ⟨π, -, hπ⟩ := isCompact_univ.exists_mapClusterPt (f := F) (u := P) (by simp)
  refine ⟨⟨π, tendsto_nhds_of_unique_mapClusterPt ?_⟩⟩
  intro ρ hρ
  exact shiftedColoringLaw_injective (U.eq_of_isMaxEntropyColoringLaw (hmax ρ hρ) (hmax π hπ))

/-- Construct the weak rectangular limit from the cited colouring uniqueness. -/
def RectangularTorusLimitInput.of_maxEntropyColoringUniqueness
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    RectangularTorusLimitInput :=
  Classical.choice (nonempty_rectangularTorusLimitInput U)

end
end SquareIce.TorusLimit
