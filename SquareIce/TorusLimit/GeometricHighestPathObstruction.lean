import SquareIce.TorusLimit.ScarFreeHomogeneousPolar
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.List
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Max
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Max

open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMPolarExplored

open Components InfiniteVolume DKKLMAuxiliary OrderedRectangleCrossings AdaptiveStartSideBlocking

/-- Repeated alternation between two vertices, padded to any even length. -/
def backtrackPadded (u v : Lattice) : ℕ → List Lattice
  | 0 => [u, v]
  | k + 1 => u :: v :: backtrackPadded u v k

@[simp] lemma length_backtrackPadded (u v : Lattice) (k : ℕ) :
    (backtrackPadded u v k).length = 2 * k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [backtrackPadded, List.length_cons, ih]; omega

@[simp] lemma head?_backtrackPadded (u v : Lattice) (k : ℕ) :
    (backtrackPadded u v k).head? = some u := by
  cases k <;> rfl

@[simp] lemma getLast?_backtrackPadded (u v : Lattice) (k : ℕ) :
    (backtrackPadded u v k).getLast? = some v := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [backtrackPadded, List.getLast?_cons_cons,
        List.getLast?_cons_of_ne_nil (by cases k <;> simp [backtrackPadded])]
      exact ih

lemma mem_backtrackPadded {u v z : Lattice} {k : ℕ}
    (hz : z ∈ backtrackPadded u v k) : z = u ∨ z = v := by
  induction k with
  | zero => simpa [backtrackPadded] using hz
  | succ k ih =>
      simp only [backtrackPadded, List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact ih hz

lemma mem_backtrackPadded_left (u v : Lattice) (k : ℕ) :
    u ∈ backtrackPadded u v k := by
  cases k <;> simp [backtrackPadded]

lemma not_nodup_backtrackPadded_succ (u v : Lattice) (k : ℕ) :
    ¬ (backtrackPadded u v (k + 1)).Nodup := by
  intro hn
  have hz : u ∉ v :: backtrackPadded u v k := (List.nodup_cons.mp hn).1
  exact hz (List.mem_cons_of_mem _ (mem_backtrackPadded_left u v k))

lemma signedAgreementPath_backtrackPadded {h : Lattice → ℤ} {sign : ℤ} {u v : Lattice}
    (hp : SignedAgreementPath h sign [u, v]) (k : ℕ) :
    SignedAgreementPath h sign (backtrackPadded u v k) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
      have huv : AgreementDiagonal h u v := (List.isChain_cons_cons.mp hp.2).1
      refine ⟨?_, ?_⟩
      · simp only [backtrackPadded, List.forall_cons]
        exact ⟨List.forall_iff_forall_mem.mp hp.1 u (by simp),
          List.forall_iff_forall_mem.mp hp.1 v (by simp), ih.1⟩
      · rw [backtrackPadded]
        apply List.isChain_cons_cons.mpr
        refine ⟨huv, ?_⟩
        cases k with
        | zero =>
            apply List.isChain_cons_cons.mpr
            exact ⟨agreementDiagonal_symm huv, hp.2⟩
        | succ k =>
            rw [backtrackPadded]
            apply List.isChain_cons_cons.mpr
            exact ⟨agreementDiagonal_symm huv, ih.2⟩

/-- The undirected graph of agreement diagonals of a height function. -/
def agreementGraph (h : Lattice → ℤ) : SimpleGraph Lattice where
  Adj u v := AgreementDiagonal h u v
  symm := ⟨fun _ _ huv => agreementDiagonal_symm huv⟩
  loopless := ⟨fun u hu => by
    rcases hu.1 with h | h | h | h <;>
      have h' := congrArg Prod.fst h <;> norm_num at h' <;> omega⟩

/-- Every crossing walk has a self-avoiding representative with the same start,
end, signs, and rectangle support.  Thus imposing `Nodup` does not change the
underlying crossing event, only its path-valued observation. -/
theorem exists_selfAvoiding_crossesFromOnPath {h : Lattice → ℤ} {x z : Lattice}
    {n : ℕ} {d : Fin 4} {sign : ℤ} {path : List Lattice}
    (hp : CrossesFromOnPath h x n d sign z path) :
    ∃ q : List Lattice, CrossesFromOnPath h x n d sign z q ∧ q.Nodup ∧ q ⊆ path := by
  classical
  obtain ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩ := hp
  have hne : path ≠ [] := by
    intro hnil
    subst path
    simp at hhead
  have hhead' : path.head hne = z := by
    rw [List.head?_eq_some_head hne] at hhead
    exact Option.some.inj hhead
  have hlast' : path.getLast hne = w := by
    rw [List.getLast?_eq_some_getLast hne] at hlast
    exact Option.some.inj hlast
  let walk0 : (agreementGraph h).Walk (path.head hne) (path.getLast hne) :=
    SimpleGraph.Walk.ofSupport path hne hsigned.2
  let walk : (agreementGraph h).Walk z w := walk0.copy hhead' hlast'
  let q : List Lattice := (walk.toPath : (agreementGraph h).Walk z w).support
  have hqwalk : walk.support = path := by
    dsimp only [walk]
    rw [SimpleGraph.Walk.support_copy]
    exact SimpleGraph.Walk.support_ofSupport hne hsigned.2
  have hsub : q ⊆ path := by
    intro v hv
    rw [← hqwalk]
    exact SimpleGraph.Walk.support_toPath_subset_support walk hv
  have hqne : q ≠ [] := SimpleGraph.Walk.support_ne_nil _
  have hqhead : q.head hqne = z :=
    SimpleGraph.Walk.head_support (walk.toPath : (agreementGraph h).Walk z w)
  have hqLast : q.getLast hqne = w :=
    SimpleGraph.Walk.getLast_support (walk.toPath : (agreementGraph h).Walk z w)
  refine ⟨q, ?_, ?_, hsub⟩
  · refine ⟨w, ?_, ?_, hstart, hend, ?_, ?_⟩
    · rw [List.head?_eq_some_head hqne, hqhead]
    · rw [List.getLast?_eq_some_getLast hqne, hqLast]
    · intro v hv
      exact hsupp v (hsub hv)
    · refine ⟨List.forall_iff_forall_mem.mpr ?_, ?_⟩
      · intro v hv
        exact List.forall_iff_forall_mem.mp hsigned.1 v (hsub hv)
      · exact SimpleGraph.Walk.isChain_adj_support
          (walk.toPath : (agreementGraph h).Walk z w)
  · exact (SimpleGraph.Walk.isPath_def _).mp (walk.toPath).property

/-- Exact fixed-path data together with self-avoidance. -/
def SelfAvoidingPathCrossingAtStartIndex (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) (i : ℕ) (path : List Lattice) : Prop :=
  HasPathCrossingAtStartIndex h x n d sign i path ∧ path.Nodup

/-- Restricting path representatives to self-avoiding ones leaves each actual
start-index crossing event unchanged. -/
theorem hasCrossingAtStartIndex_iff_exists_selfAvoidingPath
    (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (i : ℕ) :
    HasCrossingAtStartIndex h x n d sign i ↔
      ∃ path : List Lattice, SelfAvoidingPathCrossingAtStartIndex h x n d sign i path := by
  constructor
  · rintro ⟨z, hcross, hi⟩
    obtain ⟨path, hp⟩ := (crossesFrom_iff_exists_onPath h x z n d sign).mp hcross
    obtain ⟨q, hq, hnodup, _hsub⟩ := exists_selfAvoiding_crossesFromOnPath hp
    exact ⟨q, ⟨z, hq, hi⟩, hnodup⟩
  · rintro ⟨path, ⟨z, hcross, hi⟩, _hnodup⟩
    exact ⟨z, (crossesFrom_iff_exists_onPath h x z n d sign).mpr ⟨path, hcross⟩, hi⟩

/-- A complete start-index history with a self-avoiding geometric path at
each entry. -/
def HighestStartSelfAvoidingPathObservation (h : Lattice → ℤ) (x : Lattice)
    (n : ℕ) (d : Fin 4) (sign : ℤ) (l : List ℕ)
    (paths : Fin l.length → List Lattice) : Prop :=
  highestStartObservation h x n d sign = l ∧ ∀ i : Fin l.length,
    SelfAvoidingPathCrossingAtStartIndex h x n d
      (if (i : ℕ) % 2 = 0 then sign else -sign) (l.get i) (paths i)

/-- Self-avoiding path observations exist without changing the underlying
highest-start history. -/
theorem exists_highestStartSelfAvoidingPathObservation (h : Lattice → ℤ)
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) :
    ∃ l : List ℕ, ∃ paths : Fin l.length → List Lattice,
      HighestStartSelfAvoidingPathObservation h x n d sign l paths := by
  let l := highestStartObservation h x n d sign
  have hp : ∀ i : Fin l.length, HasCrossingAtStartIndex h x n d
      (if (i : ℕ) % 2 = 0 then sign else -sign) (l.get i) := by
    exact hasCrossingAtStartIndex_get_of_highestStartPrefixFrom
      (highestStartObservation_spec h x n d sign).2.1
  have hpath : ∀ i : Fin l.length, ∃ path : List Lattice,
      SelfAvoidingPathCrossingAtStartIndex h x n d
        (if (i : ℕ) % 2 = 0 then sign else -sign) (l.get i) path := by
    intro i
    exact (hasCrossingAtStartIndex_iff_exists_selfAvoidingPath h x n d _ _).mp (hp i)
  exact ⟨l, fun i => Classical.choose (hpath i), rfl,
    fun i => Classical.choose_spec (hpath i)⟩

/-- Self-avoiding path observations remain rectangle-local. -/
theorem highestStartSelfAvoidingPathObservation_congr {h g : Lattice → ℤ}
    {x : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ} {l : List ℕ}
    {paths : Fin l.length → List Lattice}
    (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n d → h v = g v) :
    HighestStartSelfAvoidingPathObservation h x n d sign l paths ↔
      HighestStartSelfAvoidingPathObservation g x n d sign l paths := by
  simp only [HighestStartSelfAvoidingPathObservation,
    SelfAvoidingPathCrossingAtStartIndex, highestStartObservation_congr heq,
    hasPathCrossingAtStartIndex_congr heq]

/-- Equality to a self-avoiding full-path exploration history. -/
def highestStartSelfAvoidingPathObservationEvent (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (l : List ℕ) (paths : Fin l.length → List Lattice) : Set Environment :=
  {ω | HighestStartSelfAvoidingPathObservation (normalizedHeight ω) x n d sign l paths}

/-- Every self-avoiding full-path observation cell is clopen on actual
square-ice environments.  This is rectangle measurability, not adaptive
exterior stability. -/
theorem isClopen_highestStartSelfAvoidingPathObservationEvent
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (l : List ℕ)
    (paths : Fin l.length → List Lattice) :
    IsClopen (highestStartSelfAvoidingPathObservationEvent x n d sign l paths) := by
  let box := centeredFaceBox x (24 * n)
  let extend (a : box → ℤ) (v : Lattice) := if hv : v ∈ box then a ⟨v, hv⟩ else 0
  let histories : Set (box → ℤ) :=
    {a | HighestStartSelfAvoidingPathObservation (extend a) x n d sign l paths}
  have hrestrict : Continuous (fun ω : Environment =>
      fun v : box => normalizedHeight ω v) :=
    continuous_pi (fun v => TorusLimit.continuous_normalizedHeight_int v)
  have heq : highestStartSelfAvoidingPathObservationEvent x n d sign l paths =
      (fun ω : Environment => fun v : box => normalizedHeight ω v) ⁻¹' histories := by
    ext ω
    change (HighestStartSelfAvoidingPathObservation (normalizedHeight ω) x n d sign l paths ↔
      HighestStartSelfAvoidingPathObservation (extend (fun v : box => normalizedHeight ω v))
        x n d sign l paths)
    rw [highestStartSelfAvoidingPathObservation_congr
      (h := normalizedHeight ω)
      (g := extend (fun v : box => normalizedHeight ω v)) (sign := sign)]
    intro v hv
    have hb : v ∈ box := mem_centeredFaceBox_of_mem_crossingRectangle hv
    simp only [extend, dif_pos hb]
  rw [heq]
  exact (isClopen_discrete histories).preimage hrestrict

/-- The oriented coordinate code of one vertex.  At horizontal direction zero,
smaller codes prefer larger `y`, which is the paper's upwards direction. -/
def crossingVertexCode (x : Lattice) (d : Fin 4) (z : Lattice) : ℤ ×ₗ ℤ :=
  toLex (crossingProgress d (z - x), crossingOrder d (z - x))

lemma crossingVertexCode_injective (x : Lattice) (d : Fin 4) :
    Function.Injective (crossingVertexCode x d) := by
  intro u v huv
  have huv' : (crossingProgress d (u - x), crossingOrder d (u - x)) =
      (crossingProgress d (v - x), crossingOrder d (v - x)) := toLex_inj.mp huv
  have hp := congrArg Prod.fst huv'
  have ho := congrArg Prod.snd huv'
  apply Prod.ext <;>
    fin_cases d <;> simp [crossingProgress, crossingOrder] at hp ho ⊢ <;> omega

/-- Full oriented lexicographic code of a finite path. -/
def crossingPathCode (x : Lattice) (d : Fin 4) (path : List Lattice) : List (ℤ ×ₗ ℤ) :=
  path.map (crossingVertexCode x d)

lemma crossingPathCode_injective (x : Lattice) (d : Fin 4) :
    Function.Injective (crossingPathCode x d) :=
  List.map_injective_iff.mpr (crossingVertexCode_injective x d)

/-- One explicit list-linear-order instance, kept separate from the two
versions of the list order exported by different library layers. -/
@[instance_reducible] def pathCodeLinearOrder : LinearOrder (List (ℤ ×ₗ ℤ)) :=
  let _ : IsStrictTotalOrder (List (ℤ ×ₗ ℤ)) (List.Lex (· < ·)) :=
    { isStrictWeakOrder_of_isOrderConnected with }
  linearOrderOfSTO (List.Lex (· < ·))

def PathCodeLE (p q : List (ℤ ×ₗ ℤ)) : Prop :=
  @LE.le _ pathCodeLinearOrder.toLE p q

def PathCodeLT (p q : List (ℤ ×ₗ ℤ)) : Prop :=
  @LT.lt _ pathCodeLinearOrder.toLT p q

lemma pathCodeLE_rfl {p : List (ℤ ×ₗ ℤ)} : PathCodeLE p p :=
  @le_rfl _ pathCodeLinearOrder.toPartialOrder.toPreorder p

lemma pathCodeLE_antisymm {p q : List (ℤ ×ₗ ℤ)}
    (hpq : PathCodeLE p q) (hqp : PathCodeLE q p) : p = q :=
  @le_antisymm _ pathCodeLinearOrder.toPartialOrder p q hpq hqp

lemma pathCodeLE_of_lt {p q : List (ℤ ×ₗ ℤ)} (hpq : PathCodeLT p q) :
    PathCodeLE p q :=
  @le_of_lt _ pathCodeLinearOrder.toPartialOrder.toPreorder p q hpq

lemma pathCodeLE_cons_of_head_lt {a b : ℤ ×ₗ ℤ} {l₁ l₂ : List (ℤ ×ₗ ℤ)}
    (hab : a < b) : PathCodeLE (a :: l₁) (b :: l₂) := by
  apply pathCodeLE_of_lt
  exact List.Lex.rel hab

lemma pathCodeLE_cons_of_tail_le {a : ℤ ×ₗ ℤ} {l₁ l₂ : List (ℤ ×ₗ ℤ)}
    (h : PathCodeLE l₁ l₂) : PathCodeLE (a :: l₁) (a :: l₂) := by
  rcases @eq_or_lt_of_le _ pathCodeLinearOrder.toPartialOrder _ _ h with heq | hlt
  · subst l₂
    exact pathCodeLE_rfl
  · apply pathCodeLE_of_lt
    exact List.Lex.cons hlt

/-- Package a nodup list whose vertices belong to a finite box as a list of
box-subtype vertices. -/
def toCrossingBoxPath {s : Finset Lattice} (path : List Lattice)
    (hbox : ∀ v ∈ path, v ∈ s) (hnodup : path.Nodup) : {l : List s // l.Nodup} :=
  ⟨path.pmap (fun v hv => ⟨v, hv⟩) hbox,
    hnodup.pmap (fun _a _ha _b _hb hab => congrArg Subtype.val hab)⟩

/-- Forget the box membership proofs. -/
def crossingBoxPathList {s : Finset Lattice} (p : {l : List s // l.Nodup}) : List Lattice :=
  p.1.map Subtype.val

@[simp] lemma crossingBoxPathList_toCrossingBoxPath {s : Finset Lattice}
    (path : List Lattice) (hbox : ∀ v ∈ path, v ∈ s) (hnodup : path.Nodup) :
    crossingBoxPathList (toCrossingBoxPath path hbox hnodup) = path := by
  change (path.pmap (fun v hv => ⟨v, hv⟩) hbox).map Subtype.val = path
  rw [List.map_pmap]
  exact List.pmap_eq_self.mpr (fun _a _ha => rfl)

lemma crossingBoxPathList_nodup {s : Finset Lattice} (p : {l : List s // l.Nodup}) :
    (crossingBoxPathList p).Nodup :=
  p.2.map Subtype.val_injective

/-- The finite set of self-avoiding path presentations at one actual start
index, already restricted to the canonical rectangle box. -/
noncomputable def eligibleSelfAvoidingBoxPaths (h : Lattice → ℤ) (x : Lattice)
    (n : ℕ) (d : Fin 4) (sign : ℤ) (i : ℕ) :
    Finset {l : List (↥(centeredFaceBox x (24 * n))) // l.Nodup} := by
  classical
  exact Finset.univ.filter fun p =>
    SelfAvoidingPathCrossingAtStartIndex h x n d sign i (crossingBoxPathList p)

/-- Every self-avoiding representative supplies an element of the finite box
catalogue; no nonemptiness premise is needed for the catalogue construction. -/
theorem eligibleSelfAvoidingBoxPaths_nonempty {h : Lattice → ℤ} {x : Lattice}
    {n : ℕ} {d : Fin 4} {sign : ℤ} {i : ℕ} {path : List Lattice}
    (hp : SelfAvoidingPathCrossingAtStartIndex h x n d sign i path) :
    (eligibleSelfAvoidingBoxPaths h x n d sign i).Nonempty := by
  classical
  obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hi⟩ := hp.1
  have hbox : ∀ v ∈ path, v ∈ centeredFaceBox x (24 * n) := by
    intro v hv
    exact mem_centeredFaceBox_of_mem_crossingRectangle (hsupp v hv)
  let p := toCrossingBoxPath path hbox hp.2
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩⟩
  rw [crossingBoxPathList_toCrossingBoxPath]
  exact ⟨⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hi⟩, hp.2⟩

/-- The minimum oriented-code representative in the finite self-avoiding
catalogue. -/
noncomputable def canonicalSelfAvoidingBoxPath (h : Lattice → ℤ) (x : Lattice)
    (n : ℕ) (d : Fin 4) (sign : ℤ) (i : ℕ)
    (hne : (eligibleSelfAvoidingBoxPaths h x n d sign i).Nonempty) :
    {l : List (↥(centeredFaceBox x (24 * n))) // l.Nodup} := by
  letI := pathCodeLinearOrder
  exact Classical.choose (Finset.exists_min_image
    (eligibleSelfAvoidingBoxPaths h x n d sign i)
    (fun p => crossingPathCode x d (crossingBoxPathList p)) hne)

/-- The corresponding actual lattice path. -/
noncomputable def canonicalSelfAvoidingPathAtStartIndex (h : Lattice → ℤ)
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (i : ℕ)
    (hne : (eligibleSelfAvoidingBoxPaths h x n d sign i).Nonempty) : List Lattice :=
  crossingBoxPathList (canonicalSelfAvoidingBoxPath h x n d sign i hne)

lemma canonicalSelfAvoidingBoxPath_mem (h : Lattice → ℤ) (x : Lattice)
    (n : ℕ) (d : Fin 4) (sign : ℤ) (i : ℕ)
    (hne : (eligibleSelfAvoidingBoxPaths h x n d sign i).Nonempty) :
    canonicalSelfAvoidingBoxPath h x n d sign i hne ∈
      eligibleSelfAvoidingBoxPaths h x n d sign i := by
  classical
  exact (Classical.choose_spec (Finset.exists_min_image
    (eligibleSelfAvoidingBoxPaths h x n d sign i)
    (fun p => crossingPathCode x d (crossingBoxPathList p)) hne)).1

lemma canonicalSelfAvoidingBoxPath_min (h : Lattice → ℤ) (x : Lattice)
    (n : ℕ) (d : Fin 4) (sign : ℤ) (i : ℕ)
    (hne : (eligibleSelfAvoidingBoxPaths h x n d sign i).Nonempty)
    {p : {l : List (↥(centeredFaceBox x (24 * n))) // l.Nodup}}
    (hp : p ∈ eligibleSelfAvoidingBoxPaths h x n d sign i) :
    PathCodeLE (crossingPathCode x d
      (canonicalSelfAvoidingPathAtStartIndex h x n d sign i hne))
      (crossingPathCode x d (crossingBoxPathList p)) := by
  let _ := pathCodeLinearOrder
  exact (Classical.choose_spec (Finset.exists_min_image
    (eligibleSelfAvoidingBoxPaths h x n d sign i)
    (fun p => crossingPathCode x d (crossingBoxPathList p)) hne)).2 p hp

/-- The selected lattice path is an actual self-avoiding crossing at the
prescribed highest-start index. -/
theorem canonicalSelfAvoidingPathAtStartIndex_spec (h : Lattice → ℤ) (x : Lattice)
    (n : ℕ) (d : Fin 4) (sign : ℤ) (i : ℕ)
    (hne : (eligibleSelfAvoidingBoxPaths h x n d sign i).Nonempty) :
    SelfAvoidingPathCrossingAtStartIndex h x n d sign i
      (canonicalSelfAvoidingPathAtStartIndex h x n d sign i hne) := by
  classical
  exact (Finset.mem_filter.mp (canonicalSelfAvoidingBoxPath_mem h x n d sign i hne)).2

/-- The packaged path belongs to the finite eligible catalogue. -/
theorem toCrossingBoxPath_mem_eligibleSelfAvoidingBoxPaths {h : Lattice → ℤ}
    {x : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ} {i : ℕ} {path : List Lattice}
    (hbox : ∀ v ∈ path, v ∈ centeredFaceBox x (24 * n))
    (hp : SelfAvoidingPathCrossingAtStartIndex h x n d sign i path) :
    toCrossingBoxPath path hbox hp.2 ∈ eligibleSelfAvoidingBoxPaths h x n d sign i := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [crossingBoxPathList_toCrossingBoxPath]
  exact hp

/-- Minimum-code comparison against every actual self-avoiding representative,
not only against paths already packaged as box lists. -/
theorem canonicalSelfAvoidingPathAtStartIndex_min {h : Lattice → ℤ} {x : Lattice}
    {n : ℕ} {d : Fin 4} {sign : ℤ} {i : ℕ}
    (hne : (eligibleSelfAvoidingBoxPaths h x n d sign i).Nonempty)
    {path : List Lattice} (hp : SelfAvoidingPathCrossingAtStartIndex h x n d sign i path) :
    PathCodeLE (crossingPathCode x d
      (canonicalSelfAvoidingPathAtStartIndex h x n d sign i hne))
      (crossingPathCode x d path) := by
  obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hi⟩ := hp.1
  have hbox : ∀ v ∈ path, v ∈ centeredFaceBox x (24 * n) := by
    intro v hv
    exact mem_centeredFaceBox_of_mem_crossingRectangle (hsupp v hv)
  have hmin := canonicalSelfAvoidingBoxPath_min h x n d sign i hne
    (toCrossingBoxPath_mem_eligibleSelfAvoidingBoxPaths hbox hp)
  rw [crossingBoxPathList_toCrossingBoxPath] at hmin
  exact hmin

/-- The oriented lexicographic representative is unique among all minimal
self-avoiding paths, independently of the choice used to construct it. -/
theorem canonicalSelfAvoidingPathAtStartIndex_unique {h : Lattice → ℤ} {x : Lattice}
    {n : ℕ} {d : Fin 4} {sign : ℤ} {i : ℕ}
    (hne : (eligibleSelfAvoidingBoxPaths h x n d sign i).Nonempty)
    {path : List Lattice} (hp : SelfAvoidingPathCrossingAtStartIndex h x n d sign i path)
    (hmin : ∀ q : List Lattice, SelfAvoidingPathCrossingAtStartIndex h x n d sign i q →
      PathCodeLE (crossingPathCode x d path) (crossingPathCode x d q)) :
    path = canonicalSelfAvoidingPathAtStartIndex h x n d sign i hne := by
  have hle := canonicalSelfAvoidingPathAtStartIndex_min hne hp
  have hge := hmin _ (canonicalSelfAvoidingPathAtStartIndex_spec h x n d sign i hne)
  exact crossingPathCode_injective x d (pathCodeLE_antisymm hge hle)

/-- In the accepted two-path example, the oriented geometric code ranks the
upper path strictly before the lower one. -/
theorem flatOddTopPath_code_lt_lowPath :
    PathCodeLT (crossingPathCode 0 0 flatOddTopPath)
      (crossingPathCode 0 0 flatOddTopLowPath) := by
  apply List.Lex.cons
  apply List.Lex.rel
  decide

lemma flatOddTopPath_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex flatOddHeight 0 1 0 1 1 flatOddTopPath := by
  exact ⟨flatOddTopPath_hasPathCrossingAtStartIndex, by decide⟩

lemma flatOddTopLowPath_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex flatOddHeight 0 1 0 1 1 flatOddTopLowPath := by
  exact ⟨flatOddTopLowPath_hasPathCrossingAtStartIndex, by decide⟩

/-- Rectangle-local path predicates give equality of the canonical oriented
representatives, despite the use of choice in the finite minimum construction. -/
theorem canonicalSelfAvoidingPathAtStartIndex_congr {h g : Lattice → ℤ}
    {x : Lattice} {n : ℕ} {d : Fin 4} (heq : ∀ v,
      integerToPlane v ∈ crossingRectangle x n d → h v = g v)
    (sign : ℤ) (i : ℕ)
    (hneh : (eligibleSelfAvoidingBoxPaths h x n d sign i).Nonempty)
    (hneg : (eligibleSelfAvoidingBoxPaths g x n d sign i).Nonempty) :
    canonicalSelfAvoidingPathAtStartIndex h x n d sign i hneh =
      canonicalSelfAvoidingPathAtStartIndex g x n d sign i hneg := by
  have hph := canonicalSelfAvoidingPathAtStartIndex_spec h x n d sign i hneh
  have hpg := canonicalSelfAvoidingPathAtStartIndex_spec g x n d sign i hneg
  have hpg' : SelfAvoidingPathCrossingAtStartIndex h x n d sign i
      (canonicalSelfAvoidingPathAtStartIndex g x n d sign i hneg) := by
    exact ⟨(hasPathCrossingAtStartIndex_congr heq sign i _).mpr hpg.1, hpg.2⟩
  have hph' : SelfAvoidingPathCrossingAtStartIndex g x n d sign i
      (canonicalSelfAvoidingPathAtStartIndex h x n d sign i hneh) := by
    exact ⟨(hasPathCrossingAtStartIndex_congr
      (fun v hv => (heq v hv).symm) sign i _).mpr hph.1, hph.2⟩
  have hle := canonicalSelfAvoidingPathAtStartIndex_min hneh hpg'
  have hge := canonicalSelfAvoidingPathAtStartIndex_min hneg hph'
  exact crossingPathCode_injective x d (pathCodeLE_antisymm hle hge)

lemma eligibleSelfAvoidingBoxPaths_nonempty_of_hasCrossingAtStartIndex
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ} {i : ℕ}
    (hc : HasCrossingAtStartIndex h x n d sign i) :
    (eligibleSelfAvoidingBoxPaths h x n d sign i).Nonempty := by
  obtain ⟨path, hp⟩ := (hasCrossingAtStartIndex_iff_exists_selfAvoidingPath
    h x n d sign i).mp hc
  exact eligibleSelfAvoidingBoxPaths_nonempty hp

lemma eligibleSelfAvoidingBoxPaths_nonempty_of_highestStartObservation
    (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ)
    {l : List ℕ} (hl : highestStartObservation h x n d sign = l)
    (i : Fin l.length) : (eligibleSelfAvoidingBoxPaths h x n d
      (if (i : ℕ) % 2 = 0 then sign else -sign) (l.get i)).Nonempty := by
  subst l
  apply eligibleSelfAvoidingBoxPaths_nonempty_of_hasCrossingAtStartIndex
  exact hasCrossingAtStartIndex_get_of_highestStartPrefixFrom
    (highestStartObservation_spec h x n d sign).2.1 i

/-- A canonical full self-avoiding path at every entry of the actual
highest-start observation. -/
noncomputable def canonicalSelfAvoidingPathsOfHighestStartObservation
    (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ)
    {l : List ℕ} (hl : highestStartObservation h x n d sign = l) :
    Fin l.length → List Lattice := fun i =>
  canonicalSelfAvoidingPathAtStartIndex h x n d
    (if (i : ℕ) % 2 = 0 then sign else -sign) (l.get i)
    (eligibleSelfAvoidingBoxPaths_nonempty_of_highestStartObservation h x n d sign hl i)

/-- The canonical path family is a genuine observation of the existing
highest-start history, including every alternating sign and start index. -/
theorem canonicalSelfAvoidingPathsOfHighestStartObservation_spec
    (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ)
    {l : List ℕ} (hl : highestStartObservation h x n d sign = l) :
    HighestStartSelfAvoidingPathObservation h x n d sign l
      (canonicalSelfAvoidingPathsOfHighestStartObservation h x n d sign hl) := by
  refine ⟨hl, fun i => ?_⟩
  exact canonicalSelfAvoidingPathAtStartIndex_spec h x n d _ _
    (eligibleSelfAvoidingBoxPaths_nonempty_of_highestStartObservation h x n d sign hl i)

/-- The complete canonical path observation is rectangle-local. -/
theorem canonicalSelfAvoidingPathsOfHighestStartObservation_congr
    {h g : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ}
    {l : List ℕ} (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n d → h v = g v)
    (hlh : highestStartObservation h x n d sign = l)
    (hlg : highestStartObservation g x n d sign = l) :
    canonicalSelfAvoidingPathsOfHighestStartObservation h x n d sign hlh =
      canonicalSelfAvoidingPathsOfHighestStartObservation g x n d sign hlg := by
  funext i
  exact canonicalSelfAvoidingPathAtStartIndex_congr heq _ _
    (eligibleSelfAvoidingBoxPaths_nonempty_of_highestStartObservation h x n d sign hlh i)
    (eligibleSelfAvoidingBoxPaths_nonempty_of_highestStartObservation g x n d sign hlg i)

/-- Every actual path at the accepted flat start has at least two vertices,
and its second vertex is one of the two displayed alternatives. -/
theorem exists_cons_cons_of_selfAvoiding_flatOdd_start {path : List Lattice}
    (hp : SelfAvoidingPathCrossingAtStartIndex flatOddHeight 0 1 0 1 1 path) :
    ∃ a b rest, path = a :: b :: rest ∧ a = (1, 23) ∧
      (b = (2, 24) ∨ b = (2, 22)) := by
  obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hi⟩ := hp.1
  have hcross : CrossesFrom (SignedAgreementPath flatOddHeight) 0 1 0 1 z :=
    ⟨path, w, hhead, hlast, hstart, hend, hsupp, hsigned⟩
  have hz : z = (1, 23) := by
    have hz' := eq_rectangleStartVertex_of_crossesFrom hcross hi
    norm_num [rectangleStartVertex] at hz'
    exact hz'
  cases path with
  | nil => simp at hhead
  | cons a tail =>
      have haz : a = z := by simpa using hhead
      subst a
      cases tail with
      | nil =>
          have hwz : w = z := by simpa using hlast.symm
          subst w
          simp [crossingProgress, crossingStart] at hstart hend
          omega
      | cons b rest =>
          refine ⟨z, b, rest, rfl, hz, ?_⟩
          have hadj := (List.isChain_cons_cons.mp hsigned.2).1.1
          rw [hz] at hadj
          rcases hadj with h | h | h | h
          · left
            norm_num at h ⊢
            exact h
          · exfalso
            have hb := hsupp b (by simp)
            rw [h] at hb
            norm_num [mem_crossingRectangle_iff, crossingProgress,
              crossingOrder, crossingStart] at hb
          · right
            norm_num at h ⊢
            exact h
          · exfalso
            have hb := hsupp b (by simp)
            rw [h] at hb
            norm_num [mem_crossingRectangle_iff, crossingProgress,
              crossingOrder, crossingStart] at hb

/-- The direct upper path is code-minimal among all self-avoiding paths at the
accepted start, including arbitrarily long detours. -/
theorem flatOddTopPath_min_selfAvoiding {path : List Lattice}
    (hp : SelfAvoidingPathCrossingAtStartIndex flatOddHeight 0 1 0 1 1 path) :
    PathCodeLE (crossingPathCode 0 0 flatOddTopPath) (crossingPathCode 0 0 path) := by
  obtain ⟨a, b, rest, rfl, rfl, hb⟩ := exists_cons_cons_of_selfAvoiding_flatOdd_start hp
  simp only [crossingPathCode, crossingVertexCode, flatOddTopPath,
    crossingProgress, crossingOrder, List.map_cons, List.map_nil]
  rcases hb with rfl | rfl
  · cases rest with
    | nil => exact pathCodeLE_rfl
    | cons c rest =>
        apply pathCodeLE_cons_of_tail_le
        apply pathCodeLE_cons_of_tail_le
        exact pathCodeLE_of_lt List.Lex.nil
  · apply pathCodeLE_cons_of_tail_le
    apply pathCodeLE_cons_of_head_lt
    decide

lemma flatOddEligibleSelfAvoiding_nonempty :
    (eligibleSelfAvoidingBoxPaths flatOddHeight 0 1 0 1 1).Nonempty :=
  eligibleSelfAvoidingBoxPaths_nonempty flatOddTopPath_selfAvoiding

/-- The canonical full-path rule resolves the accepted ambiguity in favour of
the actual upper geometric path, not merely of an arbitrary shortest list. -/
theorem flatOddTopPath_eq_canonical :
    flatOddTopPath = canonicalSelfAvoidingPathAtStartIndex flatOddHeight 0 1 0 1 1
      flatOddEligibleSelfAvoiding_nonempty := by
  apply canonicalSelfAvoidingPathAtStartIndex_unique
  exact flatOddTopPath_selfAvoiding
  intro q hq
  exact flatOddTopPath_min_selfAvoiding hq

/-- Backtracking preserves every fixed two-vertex crossing datum, including
its prescribed start and end coordinates. -/
theorem crossesFromOnPath_backtrackPadded {h : Lattice → ℤ} {x z u v : Lattice}
    {n : ℕ} {d : Fin 4} {sign : ℤ}
    (hp : CrossesFromOnPath h x n d sign z [u, v]) (k : ℕ) :
    CrossesFromOnPath h x n d sign z (backtrackPadded u v k) := by
  obtain ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩ := hp
  have hzu : z = u := by simpa using hhead.symm
  have hwv : w = v := by simpa using hlast.symm
  subst z
  subst w
  refine ⟨v, head?_backtrackPadded u v k, getLast?_backtrackPadded u v k,
    hstart, hend, ?_, signedAgreementPath_backtrackPadded hsigned k⟩
  intro q hq
  apply hsupp q
  rcases mem_backtrackPadded hq with rfl | rfl <;> simp

/-- Arbitrarily long path presentations of the accepted upper flat crossing. -/
def flatOddTopPadded (k : ℕ) : List Lattice :=
  backtrackPadded (1, 23) (2, 24) k

theorem flatOddTopPadded_crossesFromOnPath (k : ℕ) :
    CrossesFromOnPath flatOddHeight 0 1 0 1 (1, 23) (flatOddTopPadded k) := by
  simpa only [flatOddTopPadded, flatOddTopPath] using
    crossesFromOnPath_backtrackPadded flatOddTopPath_crossesFromOnPath k

theorem flatOddTopPadded_hasPathCrossingAtStartIndex (k : ℕ) :
    HasPathCrossingAtStartIndex flatOddHeight 0 1 0 1 1 (flatOddTopPadded k) := by
  exact ⟨(1, 23), flatOddTopPadded_crossesFromOnPath k, by norm_num [crossingOrder]⟩

theorem not_nodup_flatOddTopPadded_succ (k : ℕ) :
    ¬ (flatOddTopPadded (k + 1)).Nodup :=
  not_nodup_backtrackPadded_succ (1, 23) (2, 24) k

theorem flatOddTopPadded_injective : Function.Injective flatOddTopPadded := by
  intro a b hab
  have hl := congrArg List.length hab
  change (backtrackPadded (1, 23) (2, 24) a).length =
    (backtrackPadded (1, 23) (2, 24) b).length at hl
  simp only [length_backtrackPadded] at hl
  omega

/-- The current unrestricted path-valued observation has infinitely many
representatives at one and the same highest-start index. -/
theorem infinite_range_flatOddTopPadded :
    (Set.range flatOddTopPadded).Infinite :=
  Set.infinite_range_of_injective flatOddTopPadded_injective

/-- The padding also occurs on the actual positive-mass period-eight
both-zero-winding representative, not merely on an abstract height. -/
theorem flatOddTopPadded_crossesFromOnPath_scarFreeAuxState (k : ℕ) :
    CrossesFromOnPath (twoGaugeHeight scarFreeAuxState.1) 0 1 0 1 (1, 23)
      (flatOddTopPadded k) := by
  rw [twoGaugeHeight_scarFreeAuxState]
  exact flatOddTopPadded_crossesFromOnPath k

/-- Nonvanishing mass of that representative together with its whole infinite
family of path presentations at start index one. -/
theorem scarFreeAuxState_positive_and_padded_paths :
    0 < zeroWindingPMF 8 1 le_rfl scarFreeAuxState ∧
      ∀ k : ℕ, HasPathCrossingAtStartIndex
        (twoGaugeHeight scarFreeAuxState.1) 0 1 0 1 1 (flatOddTopPadded k) := by
  refine ⟨lt_of_le_of_ne bot_le (Ne.symm scarFreeAuxState_pmf_one_ne_zero), ?_⟩
  intro k
  exact ⟨(1, 23), flatOddTopPadded_crossesFromOnPath_scarFreeAuxState k,
    by norm_num [crossingOrder]⟩

end SquareIce.TorusLimit.DKKLMPolarExplored