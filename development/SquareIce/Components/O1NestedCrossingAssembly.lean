import SquareIce.Components.O1PhysicalOrderedFamily
import SquareIce.Components.O1FirstDefect

set_option warningAsError true
set_option maxHeartbeats 2000000

/-! Development candidate. Assemble the actual finite physical family using
the existing interval enumeration and sign alternation. Earliest clean
crossings can be chosen independently on each circuit; the winding extension
then proves the required strict ordering. The final probability interface
requires only the actual first-defect and crossing tails, not an additional
assumption about ordered crossings. -/

open scoped BigOperators ENNReal ProbabilityTheory
open Set Classical MeasureTheory Filter
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.TorusLimit
open SquareIce.TorusLimit.O1PhysicalNesting
open SquareIce.Analysis.O2NativeCelwideTwoCircuit
open SquareIce.OrderedRectangleCrossings SquareIce.O1CrossingWinding
open ComponentBandBridge.CompatibleO1.CoherentConsumer
open ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4

namespace SquareIce.TorusLimit.O1PhysicalNesting

noncomputable section

lemma alternating_fin_signs {k : ℕ} (s : Fin (k+1)→ℤ)
    (hs : ∀ i : Fin k,s i.succ = -s i.castSucc) :
    ∀ i : Fin (k+1),s i=if (i : ℕ)%2=0 then s 0 else -s 0 := by
  have H : ∀ j : ℕ, ∀ hj : j<k+1,
      s ⟨j,hj⟩=if j%2=0 then s 0 else -s 0 := by
    intro j
    induction j with
    | zero => intro hj; simp
    | succ j ih =>
        intro hj
        let i : Fin k := ⟨j,by omega⟩
        have he : s ⟨j+1,hj⟩ = -s ⟨j,by omega⟩ := hs i
        rw [he,ih]
        by_cases h : j%2=0
        · have h' : (j+1)%2≠0 := by omega
          simp [h,h']
        · have h' : (j+1)%2=0 := by omega
          simp [h,h']
  intro i
  exact H i.val i.isLt

/-- Count the distinct actual components in the specified finite family.
All the circuits, the radius interval, signs, and nesting order are the
physical ones, not an assumed list of rectangle paths. -/
theorem physical_sameScaleCount_le_crossings
    {ω : Environment} (E : ∀ C : Comp (normalizedHeight ω),NativeExteriorEnclosure C)
    (N : DKKLMInput (physicalGeometry E)) (x : Lattice) {t : ℝ} (ht : 32≤t)
    (s : Finset (Comp (normalizedHeight ω)))
    (hs : (physicalGeometry E).FiniteActiveAt s x)
    (hinterval : (physicalGeometry E).IntervalClosedAt s x)
    (hscale : ∀ C∈s,t<(physicalGeometry E).radius C ∧
      (physicalGeometry E).radius C≤2*t) :
    s.card≤2+∑ d, actualOrderedCrossingZ ω x t d := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨d,hrect⟩ := physical_common_rectangle E N x ht s hne hs hscale
    have hn : 0<crossingN t := by
      have hf := Nat.lt_floor_add_one (t/8)
      change t/8 < (crossingN t : ℝ)+1 at hf
      by_contra hno
      have hz : crossingN t=0 := by omega
      rw [hz] at hf
      norm_num at hf
      linarith
    let G := physicalGeometry E
    let := G.intervalLinearOrder N x s hs
    have hcard : 0<Fintype.card s := by
      rw [Fintype.card_coe]
      exact Finset.card_pos.mpr hne
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcard)
    let idx (i : Fin (k+1)) : Fin (Fintype.card s) := ⟨k-i.val,by omega⟩
    let e (i : Fin (k+1)) : s := G.intervalEnumeration N x s hs (idx i)
    let sign (i : Fin (k+1)) : ℤ := G.boundarySign (e i).1
    have hidx (i : Fin k) : (idx i.castSucc).val=(idx i.succ).val+1 := by
      simp only [idx,Fin.val_succ,Fin.val_castSucc]
      omega
    have hprec (i : Fin k) : G.Prec (e i.succ).1 (e i.castSucc).1 := by
      apply G.intervalEnumeration_prec N x s hs
      change (idx i.succ).val<(idx i.castSucc).val
      rw [hidx]
      omega
    have hsign (i : Fin k) : sign i.succ = -sign i.castSucc := by
      have hlt : (idx i.succ).val+1<Fintype.card s := by
        rw [← hidx]
        exact (idx i.castSucc).isLt
      have hh := G.intervalEnumeration_boundarySign_succ N x s hs hinterval
        (idx i.succ).val hlt
      have he1 : (⟨(idx i.succ).val+1,hlt⟩ : Fin (Fintype.card s))=idx i.castSucc :=
        Fin.ext (hidx i).symm
      have he2 : (⟨(idx i.succ).val,by omega⟩ : Fin (Fintype.card s))=idx i.succ :=
        Fin.ext rfl
      rw [he1,he2] at hh
      change sign i.castSucc = -sign i.succ at hh
      omega
    have hpaths (i : Fin (k+1)) :
        Nonempty (CleanCrossing (normalizedHeight ω) x (crossingN t) d
          (sign i) (E (e i).1).walk.support) := by
      have hh := hrect (e i).1 (e i).2
      exact exists_cleanCrossing_of_extremes (E (e i).1).signedCircuit.path hn
        hh.1 hh.2.1 hh.2.2
    let A (i : Fin (k+1)) : CleanCrossing (normalizedHeight ω) x (crossingN t) d
        (sign i) (E (e i).1).walk.support :=
      Classical.choose (exists_minimal_cleanCrossing (hpaths i))
    have hmin (i : Fin (k+1)) (B : CleanCrossing (normalizedHeight ω) x
        (crossingN t) d (sign i) (E (e i).1).walk.support) :
        crossingOrder d ((A i).first-x)≤crossingOrder d (B.first-x) :=
      Classical.choose_spec (exists_minimal_cleanCrossing (hpaths i)) B
    have hordered : StrictMono (fun i : Fin (k+1) => crossingOrder d ((A i).first-x)) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have hneSign : sign i.castSucc≠sign i.succ := by
        have hh := hsign i
        rcases G.boundarySign_values (e i.castSucc).1 with hpos|hneg
        · change sign i.castSucc=1 at hpos
          omega
        · change sign i.castSucc= -1 at hneg
          omega
      have hmem := (A i.succ).onVertices _ (List.mem_of_head? (A i.succ).head_eq)
      have hpot : (e i.castSucc).1.potential (A i.succ).first≠0 :=
        (active_at_exterior_iff E (hs (e i.succ)) hmem).mpr
          ⟨hs (e i.castSucc),hprec i⟩
      have hins := (E (e i.castSucc).1).mem_interior_of_potential_ne_zero hpot
      obtain ⟨B,hB⟩ := exists_outer_cleanCrossing (E (e i.castSucc).1).signedCircuit
        (A i.succ) hn hneSign hins (hrect (e i.castSucc).1 (e i.castSucc).2).2.2
      exact (hmin i.castSucc B).trans_lt hB
    have hpar := alternating_fin_signs sign hsign
    have hcross : HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d
        (sign 0) (k+1) := by
      refine ⟨fun i => (A i).first,hordered,?_⟩
      intro i
      rw [← hpar i]
      exact (A i).toCrossesFrom
    have hh := le_two_add_orderedCrossingCount (G.boundarySign_values (e 0).1) hcross
    have hkcard : s.card=k+1 := by
      simpa only [Fintype.card_coe] using hk
    have hsingle : actualOrderedCrossingZ ω x t d ≤ ∑ d',actualOrderedCrossingZ ω x t d' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
    rw [hkcard]
    exact hh.trans (Nat.add_le_add_left hsingle 2)
  · have hempty : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty]

/-- The actual count inequality on the common probability-one finite-component
event. The earlier physical nesting construction and the actual saturated
band are used at every root and scale. -/
theorem ae_sourceSameScaleCount_le_crossings (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex,∀ᵐ ω ∂D.π,FiniteComponentAt i.1 ω)
    (x : Lattice) (t : ℝ) (ht : 32≤t) :
    ∀ᵐ ω ∂D.π,sourceSameScaleCount (normalizedHeight ω) x t≤
      2+∑ d,actualOrderedCrossingZ ω x t d := by
  classical
  let B := AEActualBandData.saturated D t hfinite
  have hcomplete : B.SeedComplete :=
    AEActualBandData.seedComplete_of_isSeedSaturated B
      (AEActualBandData.saturated_isSeedSaturated D t hfinite)
  filter_upwards [B.ae_allFiniteAt,ae_exists_physicalGeometry_dkklm D hfinite] with ω hf hg
  obtain ⟨E,N,_⟩ := hg
  let s := B.physicalBand hf x
  have hs : (physicalGeometry E).FiniteActiveAt s x :=
    B.physicalBand_finiteActive hf hcomplete E x
  have hint : (physicalGeometry E).IntervalClosedAt s x :=
    B.physicalBand_intervalClosed hf hcomplete E N x
  have hscale : ∀ C∈s,t<(physicalGeometry E).radius C ∧
      (physicalGeometry E).radius C≤2*t := by
    intro C hC
    exact ((B.physicalBand_mem_iff hf hcomplete E x C).mp hC).2
  have hcount := physical_sameScaleCount_le_crossings E N x ht s hs hint hscale
  have heq := B.physicalBand_card_eq_source hf hcomplete x
  change s.card=sourceSameScaleCount (normalizedHeight ω) x t at heq
  rwa [← heq]

/-- The previous AE count interface now follows from the actual count proof.
No separate ordered-path or rectangle-geometry input is retained. -/
theorem actual_AECountInterface (D : StationaryModel)
    (T : CrossingArmTails Environment Lattice Lattice D.π)
    (hfinite : ∀ i : OddFaceIndex,∀ᵐ ω ∂D.π,FiniteComponentAt i.1 ω)
    (hZ : ∀ ω x t d,T.Z ω x t d=actualOrderedCrossingZ ω x t d) :
    O1AECount.AEInterface D T := by
  intro x t ht
  filter_upwards [ae_sourceSameScaleCount_le_crossings D hfinite x t ht] with ω hw
  simpa only [hZ] using hw

/-- The same first-defect data furnish both the a.e. physical component
finiteness and the rectangle count interface, via the actual geometry. -/
theorem firstDefect_actual_AECountInterface (D : StationaryModel)
    (T : O1FirstDefect.Inputs D) :
    O1AECount.AEInterface D T.toAuxiliaryTails :=
  actual_AECountInterface D T.toAuxiliaryTails
    (actualOddFiniteField D T.toAuxiliaryTails T.radiusInterface) (fun _ _ _ _ => rfl)

/-- Literal uniform moments of the duplicate-free component count, using
only the two cited probability bounds on the actual arrow law. -/
theorem firstDefect_uniform_actual_count_moments (D : StationaryModel)
    (T : O1FirstDefect.Inputs D) (p : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (x : Lattice) (t : ℝ),1≤t →
      (∫ ω,(sourceSameScaleCount (normalizedHeight ω) x t : ℝ)^p ∂D.π)≤C :=
  T.countMoments (firstDefect_actual_AECountInterface D T) p

end
end SquareIce.TorusLimit.O1PhysicalNesting
