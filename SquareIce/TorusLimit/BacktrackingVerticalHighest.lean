import SquareIce.TorusLimit.BacktrackingUpperDetourSurgery

set_option warningAsError true

/-!
# A global vertical-area rank for backtracking upper detours

A finite rectangle gives a uniform exponential vertical weight.  If its base is
larger than the number of rectangle vertices, one strictly lower vertex costs
more than every vertex which can occur in an upper detour arc.  Consequently
`UpperContactDetour.replacement` strictly decreases the associated natural
number rank.  This is a geometric termination measure, not a path-code order.

The minimum over the finite catalogue of all self-avoiding crossings at one
literal start index is therefore terminal for every separated upper-contact
detour.  No progress monotonicity or lexicographic path minimality is assumed.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope

open Components InfiniteVolume OrderedRectangleCrossings

noncomputable section

/-- One more than the number of vertices in the crossing box. -/
def verticalRankBase (x : Lattice) (n : ℕ) : ℕ :=
  (centeredFaceBox x (24 * n)).card + 1

/-- A ceiling for every vertical coordinate in the crossing box. -/
def verticalRankCeiling (x : Lattice) (n : ℕ) : ℤ :=
  x.2 + 24 * (n : ℤ)

/-- Exponential cost of a vertex; lower vertices have larger cost. -/
def verticalVertexWeight (x : Lattice) (n : ℕ) (v : Lattice) : ℕ :=
  verticalRankBase x n ^ (verticalRankCeiling x n - v.2).toNat

/-- The finite vertical-area profile of a path. -/
def verticalAreaRank (x : Lattice) (n : ℕ) (path : List Lattice) : ℕ :=
  (path.map (verticalVertexWeight x n)).sum

@[simp] theorem verticalAreaRank_nil (x : Lattice) (n : ℕ) :
    verticalAreaRank x n [] = 0 := rfl

@[simp] theorem verticalAreaRank_cons (x : Lattice) (n : ℕ) (v : Lattice)
    (path : List Lattice) :
    verticalAreaRank x n (v :: path) = verticalVertexWeight x n v + verticalAreaRank x n path := rfl

@[simp] theorem verticalAreaRank_append (x : Lattice) (n : ℕ) (p q : List Lattice) :
    verticalAreaRank x n (p ++ q) = verticalAreaRank x n p + verticalAreaRank x n q := by
  simp [verticalAreaRank, List.map_append, List.sum_append]

lemma verticalRankBase_pos (x : Lattice) (n : ℕ) : 0 < verticalRankBase x n := by
  simp [verticalRankBase]

lemma vertex_le_verticalRankCeiling {x v : Lattice} {n : ℕ} {d : Fin 4}
    (hv : integerToPlane v ∈ crossingRectangle x n d) :
    v.2 ≤ verticalRankCeiling x n := by
  have hb := mem_centeredFaceBox.mp (mem_centeredFaceBox_of_mem_crossingRectangle hv)
  dsimp only [verticalRankCeiling]
  omega

lemma vertices_le_verticalRankCeiling {h : Lattice → ℤ} {x z : Lattice}
    {n : ℕ} {d : Fin 4} {sign : ℤ} {path : List Lattice}
    (hp : CrossesFromOnPath h x n d sign z path) :
    ∀ v ∈ path, v.2 ≤ verticalRankCeiling x n := by
  obtain ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩ := hp
  exact fun v hv => vertex_le_verticalRankCeiling (hsupp v hv)

lemma length_lt_verticalRankBase_of_crossing {h : Lattice → ℤ} {x z : Lattice}
    {n : ℕ} {d : Fin 4} {sign : ℤ} {path : List Lattice}
    (hp : CrossesFromOnPath h x n d sign z path) (hn : path.Nodup) :
    path.length < verticalRankBase x n := by
  classical
  obtain ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩ := hp
  have hsub : path.toFinset ⊆ centeredFaceBox x (24 * n) := by
    intro v hv
    rw [List.mem_toFinset] at hv
    exact mem_centeredFaceBox_of_mem_crossingRectangle (hsupp v hv)
  have hcard : path.length ≤ (centeredFaceBox x (24 * n)).card := by
    rw [← List.toFinset_card_of_nodup hn]
    exact Finset.card_le_card hsub
  exact Nat.lt_succ_of_le hcard

/-- The elementary domination which makes the vertical profile terminate.
Only one strictly lower vertex is needed; all other lower-arc vertices may be
arbitrary and the two arcs may have unrelated lengths. -/
theorem verticalAreaRank_lt_of_separated_lists
    {x : Lattice} {n : ℕ} {y : ℤ} {upper lower : List Lattice}
    (hyM : y ≤ verticalRankCeiling x n)
    (hupper : ∀ v ∈ upper, y ≤ v.2)
    (hlower : ∀ v ∈ lower, v.2 ≤ y)
    (hstrict : ∃ v ∈ lower, v.2 < y)
    (hlength : upper.length < verticalRankBase x n) :
    verticalAreaRank x n upper < verticalAreaRank x n lower := by
  let B := verticalRankBase x n
  let K := B ^ (verticalRankCeiling x n - y).toNat
  have hB : 0 < B := verticalRankBase_pos x n
  have hK : 0 < K := Nat.pow_pos hB
  have hu (v : Lattice) (hv : v ∈ upper) : verticalVertexWeight x n v ≤ K := by
    apply Nat.pow_le_pow_right hB
    apply Int.toNat_le_toNat
    exact sub_le_sub_left (hupper v hv) _
  have husum : verticalAreaRank x n upper ≤ upper.length * K := by
    calc
      verticalAreaRank x n upper ≤ (upper.map (fun _ => K)).sum :=
        List.sum_le_sum hu
      _ = upper.length * K := by simp
  obtain ⟨v, hvlower, hvy⟩ := hstrict
  have hvM : v.2 ≤ verticalRankCeiling x n := (hlower v hvlower).trans hyM
  have hexp : (verticalRankCeiling x n - y).toNat + 1 ≤
      (verticalRankCeiling x n - v.2).toNat := by
    have hc := Int.toNat_of_nonneg (show 0 ≤ verticalRankCeiling x n - y by omega)
    have hc' := Int.toNat_of_nonneg (show 0 ≤ verticalRankCeiling x n - v.2 by omega)
    omega
  have hvweight : B * K ≤ verticalVertexWeight x n v := by
    calc
      B * K = K * B := Nat.mul_comm _ _
      _ = B ^ ((verticalRankCeiling x n - y).toNat + 1) := (pow_succ B _).symm
      _ ≤ B ^ (verticalRankCeiling x n - v.2).toNat := Nat.pow_le_pow_right hB hexp
      _ = verticalVertexWeight x n v := rfl
  have hvsum : verticalVertexWeight x n v ≤ verticalAreaRank x n lower := by
    apply List.single_le_sum (fun a ha => Nat.zero_le a)
    exact List.mem_map_of_mem (f := verticalVertexWeight x n) hvlower
  have hBK : B * K ≤ verticalAreaRank x n lower := hvweight.trans hvsum
  have hulen : upper.length * K < B * K := (Nat.mul_lt_mul_right hK).mpr hlength
  exact husum.trans_lt (hulen.trans_le hBK)

namespace UpperContactDetour

variable {upper lower : List Lattice}

lemma mem_upper_of_mem_upperPrefix (d : UpperContactDetour upper lower)
    {v : Lattice} (hv : v ∈ d.upperPrefix) : v ∈ upper := by
  rw [d.upper_eq]
  simp only [List.mem_append, List.mem_cons]
  exact Or.inr (Or.inr (Or.inl hv))

lemma mem_lower_of_mem_lowerPrefix (d : UpperContactDetour upper lower)
    {v : Lattice} (hv : v ∈ d.lowerPrefix) : v ∈ lower := by
  rw [d.lower_eq]
  simp only [List.mem_append, List.mem_cons]
  exact Or.inr (Or.inr (Or.inl hv))

lemma mem_upper_left (d : UpperContactDetour upper lower) : d.left ∈ upper := by
  have hsub : d.commonPrefix ++
      d.left :: (d.upperPrefix ++ d.right :: d.upperSuffix) ⊆ upper := by
    intro v hv
    rw [d.upper_eq]
    exact hv
  exact hsub (by simp)

lemma upperPrefix_nodup (d : UpperContactDetour upper lower) (hu : upper.Nodup) :
    d.upperPrefix.Nodup := by
  rw [d.upper_eq] at hu
  have hu' := (List.nodup_append.mp hu).2
  have hu'' := (List.nodup_cons.mp hu'.1).2
  exact (List.nodup_append.mp hu'').1

/-- Every separated upper-contact replacement strictly decreases the global
vertical-area rank on the literal rectangle crossing predicate. -/
theorem verticalAreaRank_replacement_lt (d : UpperContactDetour upper lower)
    {h : Lattice → ℤ} {x z : Lattice} {n : ℕ} {dir : Fin 4} {sign : ℤ} {y : ℤ}
    (hp : CrossesFromOnPath h x n dir sign z upper)
    (hpnodup : upper.Nodup) (hs : d.SeparatedBelow y) :
    verticalAreaRank x n d.replacement < verticalAreaRank x n lower := by
  have hup : ∀ v ∈ d.upperPrefix, y ≤ v.2 := by
    intro v hv
    exact List.forall_iff_forall_mem.mp hs.1 v (by simp [hv])
  have hlo : ∀ v ∈ d.lowerPrefix, v.2 ≤ y :=
    fun v hv => List.forall_iff_forall_mem.mp hs.2.1 v hv
  have hyM : y ≤ verticalRankCeiling x n := by
    have hyl : y ≤ d.left.2 := List.forall_iff_forall_mem.mp hs.1 d.left (by simp)
    exact hyl.trans (vertices_le_verticalRankCeiling hp d.left d.mem_upper_left)
  have hlen : d.upperPrefix.length < verticalRankBase x n := by
    have hle : d.upperPrefix.length ≤ upper.length := by
      calc
        d.upperPrefix.length = d.upperPrefix.toFinset.card :=
          (List.toFinset_card_of_nodup (d.upperPrefix_nodup hpnodup)).symm
        _ ≤ upper.toFinset.card := by
          apply Finset.card_le_card
          intro v hv
          rw [List.mem_toFinset] at hv ⊢
          exact d.mem_upper_of_mem_upperPrefix hv
        _ = upper.length := List.toFinset_card_of_nodup hpnodup
    exact hle.trans_lt (length_lt_verticalRankBase_of_crossing hp hpnodup)
  have hlt : verticalAreaRank x n d.upperPrefix < verticalAreaRank x n d.lowerPrefix :=
    verticalAreaRank_lt_of_separated_lists hyM hup hlo hs.2.2.1 hlen
  simp only [replacement, d.lower_eq, verticalAreaRank_append, verticalAreaRank_cons]
  omega

/-- Fixed-start form of the strict global-rank decrease. -/
theorem verticalAreaRank_replacement_lt_of_startIndex (d : UpperContactDetour upper lower)
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {dir : Fin 4} {sign : ℤ} {i : ℕ} {y : ℤ}
    (hp : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i upper)
    (hq : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i lower)
    (hs : d.SeparatedBelow y) :
    verticalAreaRank x n d.replacement < verticalAreaRank x n lower := by
  obtain ⟨zp, hpCross, hi⟩ := hp.1
  obtain ⟨zq, hqCross, _⟩ := hq.1
  obtain ⟨wp, hphead, hplast, hpstart, hpend, hpsupp, hpsigned⟩ := hpCross
  obtain ⟨wq, hqhead, hqlast, hqstart, hqend, hqsupp, hqsigned⟩ := hqCross
  have hz : zq = zp := by
    apply Option.some.inj
    calc
      some zq = lower.head? := hqhead.symm
      _ = upper.head? := d.head?_replacement.2.symm
      _ = some zp := hphead
  subst zq
  exact verticalAreaRank_replacement_lt d
    ⟨wp, hphead, hplast, hpstart, hpend, hpsupp, hpsigned⟩ hp.2 hs

end UpperContactDetour

/-- One-step global improvement by an actual signed, self-avoiding,
horizontally separated upper detour. -/
def SeparatedUpperDetour (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (dir : Fin 4)
    (sign : ℤ) (i : ℕ) (lower raised : List Lattice) : Prop :=
  ∃ (upper : List Lattice) (d : UpperContactDetour upper lower) (y : ℤ),
    d.replacement = raised ∧ d.SeparatedBelow y ∧
      SelfAvoidingPathCrossingAtStartIndex h x n dir sign i upper

/-- Every one-step upper-detour improvement lowers the natural rank. -/
theorem verticalAreaRank_lt_of_separatedUpperDetour
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {dir : Fin 4} {sign : ℤ} {i : ℕ}
    {lower raised : List Lattice}
    (hr : SeparatedUpperDetour h x n dir sign i lower raised)
    (hq : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i lower) :
    verticalAreaRank x n raised < verticalAreaRank x n lower := by
  obtain ⟨upper, d, y, rfl, hs, hp⟩ := hr
  exact d.verticalAreaRank_replacement_lt_of_startIndex hp hq hs

/-- A minimum-vertical-area representative in the existing finite catalogue of
all self-avoiding paths at the fixed start. -/
def verticalUpperBoxPath (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (dir : Fin 4)
    (sign : ℤ) (i : ℕ) (hne : (eligibleSelfAvoidingBoxPaths h x n dir sign i).Nonempty) :
    {l : List (↥(centeredFaceBox x (24 * n))) // l.Nodup} := by
  classical
  exact Classical.choose (Finset.exists_min_image (eligibleSelfAvoidingBoxPaths h x n dir sign i)
    (fun p => verticalAreaRank x n (crossingBoxPathList p)) hne)

lemma verticalUpperBoxPath_spec (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (dir : Fin 4)
    (sign : ℤ) (i : ℕ) (hne : (eligibleSelfAvoidingBoxPaths h x n dir sign i).Nonempty) :
    verticalUpperBoxPath h x n dir sign i hne ∈ eligibleSelfAvoidingBoxPaths h x n dir sign i ∧
      ∀ p ∈ eligibleSelfAvoidingBoxPaths h x n dir sign i,
        verticalAreaRank x n (crossingBoxPathList (verticalUpperBoxPath h x n dir sign i hne)) ≤
          verticalAreaRank x n (crossingBoxPathList p) := by
  exact Classical.choose_spec (Finset.exists_min_image
    (eligibleSelfAvoidingBoxPaths h x n dir sign i)
    (fun p => verticalAreaRank x n (crossingBoxPathList p)) hne)

/-- The global vertical-area-minimal backtracking crossing. -/
def verticalHighestCrossing (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (dir : Fin 4)
    (sign : ℤ) (i : ℕ) (hne : (eligibleSelfAvoidingBoxPaths h x n dir sign i).Nonempty) :
    List Lattice :=
  crossingBoxPathList (verticalUpperBoxPath h x n dir sign i hne)

/-- The selected path is a genuine crossing, not an empty default. -/
theorem verticalHighestCrossing_spec (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (dir : Fin 4)
    (sign : ℤ) (i : ℕ) (hne : (eligibleSelfAvoidingBoxPaths h x n dir sign i).Nonempty) :
    SelfAvoidingPathCrossingAtStartIndex h x n dir sign i
      (verticalHighestCrossing h x n dir sign i hne) := by
  classical
  have hm := (verticalUpperBoxPath_spec h x n dir sign i hne).1
  exact Finset.mem_filter.mp hm |>.2

/-- The selector depends only on the height function; the nonempty-catalogue
proof is irrelevant. -/
theorem verticalHighestCrossing_congr {h g : Lattice → ℤ} (x : Lattice) (n : ℕ)
    (dir : Fin 4) (sign : ℤ) (i : ℕ) (heq : h = g)
    (hneh : (eligibleSelfAvoidingBoxPaths h x n dir sign i).Nonempty)
    (hneg : (eligibleSelfAvoidingBoxPaths g x n dir sign i).Nonempty) :
    verticalHighestCrossing h x n dir sign i hneh =
      verticalHighestCrossing g x n dir sign i hneg := by
  subst g
  rfl

/-- The global minimum compares with every actual path, not just with paths
already packaged into the finite box subtype. -/
theorem verticalHighestCrossing_min (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (dir : Fin 4)
    (sign : ℤ) (i : ℕ) (hne : (eligibleSelfAvoidingBoxPaths h x n dir sign i).Nonempty)
    {path : List Lattice}
    (hp : SelfAvoidingPathCrossingAtStartIndex h x n dir sign i path) :
    verticalAreaRank x n (verticalHighestCrossing h x n dir sign i hne) ≤
      verticalAreaRank x n path := by
  classical
  obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hi⟩ := hp.1
  have hbox : ∀ v ∈ path, v ∈ centeredFaceBox x (24 * n) := by
    intro v hv
    exact mem_centeredFaceBox_of_mem_crossingRectangle (hsupp v hv)
  have hm := (verticalUpperBoxPath_spec h x n dir sign i hne).2
    (toCrossingBoxPath path hbox hp.2)
    (toCrossingBoxPath_mem_eligibleSelfAvoidingBoxPaths hbox hp)
  simpa only [verticalHighestCrossing, crossingBoxPathList_toCrossingBoxPath] using hm

/-- The global minimizer admits no separated upper-contact improvement by any
actual self-avoiding crossing. -/
theorem not_separatedUpperDetour_verticalHighestCrossing
    (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (dir : Fin 4) (sign : ℤ) (i : ℕ)
    (hne : (eligibleSelfAvoidingBoxPaths h x n dir sign i).Nonempty) {raised : List Lattice}
    (hr : SeparatedUpperDetour h x n dir sign i
      (verticalHighestCrossing h x n dir sign i hne) raised) : False := by
  obtain ⟨upper, d, y, rfl, hs, hp⟩ := hr
  have hspec := verticalHighestCrossing_spec h x n dir sign i hne
  have hlt := d.verticalAreaRank_replacement_lt_of_startIndex hp hspec hs
  have hmin := verticalHighestCrossing_min h x n dir sign i hne
    (d.selfAvoidingPathCrossingAtStartIndex_replacement hp hspec)
  omega

end

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope
