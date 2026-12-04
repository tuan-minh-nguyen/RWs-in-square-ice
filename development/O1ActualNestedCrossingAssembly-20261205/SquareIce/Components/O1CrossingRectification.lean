import SquareIce.Components.O1CleanCircuitCrossing
import SquareIce.Components.O1CrossingReturnArc
import SquareIce.TorusLimit.PolarGeometry

set_option warningAsError true

/-! Development candidate: the two linear isometries required by the
published rectangle orientations and the connected portion of a clean
crossing after the first edge midpoint. No change to the actual lattice
height or the crossing order is made. -/

open Set Classical
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.RaySpinka.PlanarDuality SquareIce.PartialCircuitBlocking
open SquareIce.OrderedRectangleCrossings Pick Pick.LatticePolygon

namespace SquareIce.O1CrossingWinding

noncomputable section

def orient (d : Fin 4) (z : Lattice) : Lattice :=
  if d=0 ∨ d=2 then (z.2,z.1) else (-z.1,-z.2)

def orientReal (d : Fin 4) (z : ℝ × ℝ) : ℝ × ℝ :=
  if d=0 ∨ d=2 then (z.2,z.1) else (-z.1,-z.2)

lemma orient_involutive (d : Fin 4) (z : Lattice) :
    orient d (orient d z)=z := by
  fin_cases d <;> simp [orient]

lemma orientReal_involutive (d : Fin 4) (z : ℝ × ℝ) :
    orientReal d (orientReal d z)=z := by
  fin_cases d <;> simp [orientReal]

lemma orient_injective (d : Fin 4) : Function.Injective (orient d) := by
  intro a b hab
  simpa only [orient_involutive] using congrArg (orient d) hab

lemma orientReal_injective (d : Fin 4) : Function.Injective (orientReal d) := by
  intro a b hab
  simpa only [orientReal_involutive] using congrArg (orientReal d) hab

lemma orient_toReal (d : Fin 4) (z : Lattice) :
    Pick.toReal (orient d z)=orientReal d (Pick.toReal z) := by
  fin_cases d <;> simp [orient,orientReal,Pick.toReal]

lemma orient_even (d : Fin 4) {z : Lattice} (hz : EvenFace z) :
    EvenFace (orient d z) := by
  obtain ⟨k,hk⟩ := hz
  fin_cases d
  · exact ⟨k,by simp [orient] <;> omega⟩
  · exact ⟨-k,by simp [orient] <;> omega⟩
  · exact ⟨k,by simp [orient] <;> omega⟩
  · exact ⟨-k,by simp [orient] <;> omega⟩

lemma orient_diagonal (d : Fin 4) {u v : Lattice} (h : DiagonalAdjacent u v) :
    DiagonalAdjacent (orient d u) (orient d v) := by
  rw [diagonalAdjacent_iff_coords] at h ⊢
  fin_cases d <;> simp [orient] <;>
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> omega

lemma orient_progress (d : Fin 4) (z x : Lattice) :
    (orient d z).2-(orient d x).2=crossingProgress d (z-x) := by
  fin_cases d <;> simp [orient,crossingProgress] <;> ring

lemma orient_order (d : Fin 4) (z x : Lattice) :
    (orient d x).1-(orient d z).1=crossingOrder d (z-x) := by
  fin_cases d <;> simp [orient,crossingOrder] <;> ring

lemma orientReal_norm (d : Fin 4) (z : ℝ × ℝ) :
    ‖orientReal d z‖=‖z‖ := by
  fin_cases d <;> simp [orientReal,Prod.norm_def,max_comm]

def orientLin (d : Fin 4) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun := orientReal d
  map_add' a b := by fin_cases d <;> ext <;> simp [orientReal] <;> ring
  map_smul' c a := by fin_cases d <;> ext <;> simp [orientReal] <;> ring

lemma orientReal_continuous (d : Fin 4) : Continuous (orientReal d) := by
  fin_cases d <;> simp [orientReal] <;> fun_prop

theorem orient_segment_image (d : Fin 4) (a b : ℝ × ℝ) :
    orientReal d '' segment ℝ a b=segment ℝ (orientReal d a) (orientReal d b) := by
  have h := image_segment ℝ (orientLin d).toAffineMap a b
  simpa only [LinearMap.coe_toAffineMap] using h

def orientedPolygon (P : Pick.LatticePolygon) (d : Fin 4) : Pick.LatticePolygon :=
  ⟨P.n,P.pos,fun i => orient d (P.vert i)⟩

lemma orientedPolygon_edge (P : Pick.LatticePolygon) (d : Fin 4) (i : ZMod P.n) :
    (orientedPolygon P d).edgeSeg i=orientReal d '' P.edgeSeg i := by
  change segment ℝ (Pick.toReal (orient d (P.vert i)))
    (Pick.toReal (orient d (P.vert (i+1))))=_
  rw [orient_toReal,orient_toReal,← orient_segment_image]

lemma orientedPolygon_boundary (P : Pick.LatticePolygon) (d : Fin 4) :
    (orientedPolygon P d).boundary=orientReal d '' P.boundary := by
  rw [Pick.LatticePolygon.boundary,Pick.LatticePolygon.boundary,Set.image_iUnion]
  simp only [orientedPolygon_edge]

lemma orientedPolygon_simple (P : Pick.LatticePolygon) (d : Fin 4)
    (h : P.IsSimple) : (orientedPolygon P d).IsSimple := by
  refine ⟨?_,?_,?_⟩
  · intro i he
    exact h.1 i (orient_injective d he)
  · intro i j hij hnext hprev
    rw [orientedPolygon_edge,orientedPolygon_edge]
    exact Set.disjoint_image_of_injective (orientReal_injective d) (h.2.1 i j hij hnext hprev)
  · intro i
    rw [orientedPolygon_edge,orientedPolygon_edge,← Set.image_inter (orientReal_injective d),
      h.2.2 i,Set.image_singleton]
    change {orientReal d (Pick.toReal (P.vert (i+1)))} =
      {Pick.toReal (orient d (P.vert (i+1)))}
    rw [orient_toReal]

/-- The bounded complementary component is preserved under the actual
isometry, including when it reverses orientation. -/
theorem orientedPolygon_inside (P : Pick.LatticePolygon) (d : Fin 4) {z : ℝ × ℝ}
    (hz : z∈boundedComplementInterior P) :
    orientReal d z∈boundedComplementInterior (orientedPolygon P d) := by
  have hz' : orientReal d z∉(orientedPolygon P d).boundary := by
    rw [orientedPolygon_boundary]
    rintro ⟨w,hw,he⟩
    exact hz.1 (orientReal_injective d he ▸ hw)
  refine ⟨hz',?_⟩
  let S := connectedComponentIn (orientedPolygon P d).boundaryᶜ (orientReal d z)
  have hpre : IsPreconnected (orientReal d '' S) :=
    isPreconnected_connectedComponentIn.image _ (orientReal_continuous d).continuousOn
  have hsub : orientReal d '' S⊆P.boundaryᶜ := by
    rintro q ⟨w,hw,rfl⟩ hwB
    have hn : w∉(orientedPolygon P d).boundary := connectedComponentIn_subset _ _ hw
    apply hn
    rw [orientedPolygon_boundary]
    exact ⟨orientReal d w,hwB,orientReal_involutive d w⟩
  have hzS : z∈orientReal d '' S :=
    ⟨orientReal d z,mem_connectedComponentIn hz',orientReal_involutive d z⟩
  have hinc := hpre.subset_connectedComponentIn hzS hsub
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hz.2
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ⟨R,?_⟩
  intro q hq
  have hh := hR (hinc ⟨q,hq,rfl⟩)
  rw [Metric.mem_closedBall,dist_zero_right] at hh ⊢
  rwa [orientReal_norm] at hh

/-- Every actual path segment is mapped to the corresponding segment.
The singleton trace convention is preserved. -/
lemma orient_pathTrace (d : Fin 4) (γ : List Lattice) :
    PathTrace (γ.map (orient d))=orientReal d '' PathTrace γ := by
  induction γ with
  | nil => simp
  | cons a tail ih =>
      cases tail with
      | nil => simp
      | cons b cs =>
          change PathTrace (orient d a :: orient d b :: cs.map (orient d)) =
            orientReal d '' PathTrace (a::b::cs)
          rw [pathTrace_cons_cons,pathTrace_cons_cons,Set.image_union]
          change segment ℝ (Pick.toReal (orient d a)) (Pick.toReal (orient d b)) ∪
              PathTrace ((b::cs).map (orient d)) = _
          rw [orient_toReal,orient_toReal,orient_segment_image,ih]

lemma progress_gt_of_mem_segment {l : ℝ} {a b z : ℝ × ℝ}
    (ha : l<a.2) (hb : l<b.2) (hz : z∈segment ℝ a b) : l<z.2 := by
  rw [segment_eq_image] at hz
  obtain ⟨t,ht,he⟩ := hz
  have he2 := congrArg Prod.snd he
  simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul] at he2
  have hmin : l<min a.2 b.2 := lt_min ha hb
  have h1 := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (min_le_left a.2 b.2))
  have h2 := mul_nonneg ht.1 (sub_nonneg.mpr (min_le_right a.2 b.2))
  have hm : min a.2 b.2≤z.2 := by nlinarith
  exact hmin.trans_le hm

/-- A clean path in the oriented lattice has a connected trace from the
midpoint of the first edge to the far-side endpoint, strictly in p>l. -/
theorem exists_innerTrace (L : List Lattice) (a w : Lattice) (l : ℤ)
    (hlen : 2≤L.length) (hhead : L.head?=some a) (hlast : L.getLast?=some w)
    (ha : a.2=l) (hchain : L.IsChain DiagonalAdjacent)
    (hstrict : ∀ k (hk : k<L.length),0<k → l<(L[k]'hk).2) :
    ∃ δ : ℝ, ∃ S : Set (ℝ × ℝ), -(1/2 : ℝ)≤δ ∧ δ≤1/2 ∧
      IsPreconnected S ∧ S⊆PathTrace L ∧
      (∀ z∈S,(l : ℝ)<z.2) ∧
      ((a.1 : ℝ)+δ,(l : ℝ)+1/2)∈S ∧ Pick.toReal w∈S := by
  cases L with
  | nil => simp at hlen
  | cons a' tail =>
      have hea : a'=a := by simpa using hhead
      subst a'
      cases tail with
      | nil => simp at hlen
      | cons b cs =>
          have hab := (List.isChain_cons_cons.mp hchain).1
          have hbgt : l<b.2 := hstrict 1 (by simp) (by decide)
          have hb : b.2=l+1 := by
            rcases (diagonal_step_bounds hab).1 with hh|hh <;> omega
          let δ : ℝ := ((b.1 : ℝ)-a.1)/2
          have hδ : -(1/2 : ℝ)≤δ ∧ δ≤1/2 := by
            have hh := (diagonal_step_bounds hab).2
            have h1 : -(1 : ℝ)≤(b.1 : ℝ)-a.1 := by exact_mod_cast hh.1
            have h2 : (b.1 : ℝ)-a.1≤1 := by exact_mod_cast hh.2
            dsimp [δ]
            constructor <;> linarith
          let m : ℝ × ℝ := ((a.1 : ℝ)+δ,(l : ℝ)+1/2)
          have hm : m∈segment ℝ (Pick.toReal a) (Pick.toReal b) := by
            rw [segment_eq_image]
            refine ⟨1/2,by norm_num,?_⟩
            have ha' : (a.2 : ℝ)=l := by exact_mod_cast ha
            have hb' : (b.2 : ℝ)=(l : ℝ)+1 := by exact_mod_cast hb
            ext <;> simp [m,δ,ha',hb'] <;> ring
          have htail : ∀ v∈b::cs,l<v.2 := by
            intro v hv
            obtain ⟨k,hk,hkv⟩ := List.mem_iff_getElem.mp hv
            have hh := hstrict (k+1) (by simp <;> omega) (by omega)
            simpa only [List.getElem_cons_succ,hkv] using hh
          let S := segment ℝ m (Pick.toReal b) ∪ PathTrace (b::cs)
          refine ⟨δ,S,hδ.1,hδ.2,?_,?_,?_,Or.inl (left_mem_segment ℝ _ _),?_⟩
          · cases cs with
            | nil => simpa [S] using (convex_segment m (Pick.toReal b)).isPreconnected
            | cons c rest =>
                apply IsPreconnected.union'
                  (s := segment ℝ m (Pick.toReal b)) (t := PathTrace (b::c::rest)) ?_
                  (convex_segment m (Pick.toReal b)).isPreconnected
                  (isPreconnected_pathTrace _)
                exact ⟨Pick.toReal b,right_mem_segment ℝ _ _,
                  (mem_pathTrace_of_consecutive (γ:=b::c::rest) (u:=b) (v:=c)
                    ⟨[],rest,rfl⟩).1⟩
          · rw [pathTrace_cons_cons]
            exact Set.union_subset_union
              ((convex_segment _ _).segment_subset hm (right_mem_segment ℝ _ _))
              Set.Subset.rfl
          · intro z hz
            rcases hz with hz|hz
            · exact progress_gt_of_mem_segment (by dsimp [m]; linarith)
                (by exact_mod_cast hbgt) hz
            · obtain ⟨u,v,huv,hseg⟩ := hz
              exact progress_gt_of_mem_segment
                (by exact_mod_cast htail u (Consecutive.left_mem huv))
                (by exact_mod_cast htail v (Consecutive.right_mem huv)) hseg
          · have hlast' : (b::cs).getLast?=some w := by
              simpa only [List.getLast?_cons_cons] using hlast
            cases cs with
            | nil =>
                have hbw : b=w := by simpa using hlast'
                rw [← hbw]
                exact Or.inl (right_mem_segment ℝ _ _)
            | cons c rest =>
                right
                let M := b::c::rest
                have hM : 2≤M.length := by simp [M]
                have hk : M.length-2+1<M.length := by omega
                have hkl : M.length-2+1=M.length-1 := by omega
                have hget : M[M.length-1]'(by omega)=w := by
                  change M.getLast?=some w at hlast'
                  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at hlast'
                  exact Option.some.inj hlast'
                have hmem := (mem_pathTrace_of_consecutive (consecutive_getElem (γ:=M) hk)).2
                rwa [hkl,hget] at hmem

end
end SquareIce.O1CrossingWinding
