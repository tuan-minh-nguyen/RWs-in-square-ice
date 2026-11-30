import SquareIce.TorusLimit.E8PlanarConditionalTransport

set_option warningAsError true

/-!
# Uniform small-scale annular witnesses

This module constructs the fixed finite circuit family used at bounded scales.
It proves geometry only; finite-energy probabilities are treated separately.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SmallScaleWitnesses

open InfiniteVolume DKKLMPolarExplored
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit
open SquareIce.PartialCircuitBlocking

/-- One integral multiple of a diagonal direction, based at `a`. -/
def diagPoint (a d : Lattice) (i : ℕ) : Lattice :=
  a + ((i : ℤ) * d.1, (i : ℤ) * d.2)

/-- The first `n` points of a unit diagonal ray; join vertices are omitted. -/
def diagSegment (a d : Lattice) (n : ℕ) : List Lattice :=
  (List.range n).map (diagPoint a d)

/-- Four diagonal rays forming the diamond `|x| + |y| = n`. -/
def diamond (n : ℕ) : List Lattice :=
  diagSegment ((n : ℤ), 0) (-1, 1) n ++ diagSegment (0, (n : ℤ)) (-1, -1) n ++
    diagSegment ((-n : ℤ), 0) (1, -1) n ++ diagSegment (0, (-n : ℤ)) (1, 1) n ++
      [((n : ℤ), 0)]

/-- Translation of the diamond to centre `seed`. -/
def centredDiamond (seed : Lattice) (n : ℕ) : List Lattice :=
  (diamond n).map (seed + ·)

/-- The four admissible diagonal steps. -/
def IsUnitDiagonal (d : Lattice) : Prop :=
  d = (1, 1) ∨ d = (1, -1) ∨ d = (-1, 1) ∨ d = (-1, -1)

lemma IsUnitDiagonal.evenFace {d : Lattice} (hd : IsUnitDiagonal d) : EvenFace d := by
  rcases hd with rfl | rfl | rfl | rfl <;> norm_num [EvenFace, Int.even_iff]

lemma diagonalAdjacent_add_unit (z d : Lattice) (hd : IsUnitDiagonal d) :
    DiagonalAdjacent z (z + d) := by
  rcases hd with rfl | rfl | rfl | rfl
  · exact Or.inl (by ext <;> simp)
  · exact Or.inr (Or.inr (Or.inl (by ext <;> simp)))
  · exact Or.inr (Or.inr (Or.inr (by ext <;> simp [sub_eq_add_neg])))
  · exact Or.inr (Or.inl (by ext <;> simp [sub_eq_add_neg]))

@[simp] lemma diagPoint_zero (a d : Lattice) : diagPoint a d 0 = a := by
  simp [diagPoint]

lemma diagPoint_succ (a d : Lattice) (i : ℕ) :
    diagPoint a d (i + 1) = diagPoint a d i + d := by
  ext <;> simp [diagPoint] <;> ring

lemma evenFace_diagPoint {a d : Lattice} (ha : EvenFace a) (hd : EvenFace d) (i : ℕ) :
    EvenFace (diagPoint a d i) := by
  rcases ha with ⟨k, hk⟩
  rcases hd with ⟨l, hl⟩
  refine ⟨k + (i : ℤ) * l, ?_⟩
  simp only [diagPoint, Prod.fst_add, Prod.snd_add]
  calc
    a.1 + (i : ℤ) * d.1 + (a.2 + (i : ℤ) * d.2) =
        (a.1 + a.2) + (i : ℤ) * (d.1 + d.2) := by ring
    _ = (k + (i : ℤ) * l) + (k + (i : ℤ) * l) := by rw [hk, hl]; ring

lemma diagSegment_isChain {a d : Lattice} (ha : EvenFace a)
    (hd : IsUnitDiagonal d) (n : ℕ) :
    (diagSegment a d n).IsChain (fun u v => DiagonalAdjacent u v ∧ EvenFace u) := by
  rw [diagSegment, List.isChain_map, List.isChain_range]
  intro m hm
  constructor
  · rw [diagPoint_succ]
    exact diagonalAdjacent_add_unit _ _ hd
  · exact evenFace_diagPoint ha hd.evenFace m

lemma diagSegment_nodup {a d : Lattice} (hd : d.1 ≠ 0) (n : ℕ) :
    (diagSegment a d n).Nodup := by
  apply List.Nodup.map _ List.nodup_range
  intro i j hij
  have hfst := congrArg Prod.fst hij
  have hmul : (i : ℤ) * d.1 = (j : ℤ) * d.1 := by
    exact add_left_cancel hfst
  have hcast : (i : ℤ) = (j : ℤ) := mul_right_cancel₀ hd hmul
  exact_mod_cast hcast

lemma diagSegment_ne_nil {a d : Lattice} {n : ℕ} (hn : n ≠ 0) :
    diagSegment a d n ≠ [] := by
  simp [diagSegment, hn]

@[simp] lemma diagSegment_length (a d : Lattice) (n : ℕ) :
    (diagSegment a d n).length = n := by simp [diagSegment]

lemma head?_diagSegment {a d : Lattice} {n : ℕ} (hn : n ≠ 0) :
    (diagSegment a d n).head? = some a := by
  simp [diagSegment, List.head?_map, List.head?_range, hn]

lemma getLast?_diagSegment {a d : Lattice} {n : ℕ} (hn : n ≠ 0) :
    (diagSegment a d n).getLast? = some (diagPoint a d (n - 1)) := by
  simp [diagSegment, List.getLast?_map, List.getLast?_range, hn]

lemma mem_diagSegment {a d z : Lattice} {n : ℕ} :
    z ∈ diagSegment a d n ↔ ∃ i < n, diagPoint a d i = z := by
  simp [diagSegment]

lemma diamond_dropLast (n : ℕ) :
    (diamond n).dropLast =
      diagSegment ((n : ℤ), 0) (-1, 1) n ++ diagSegment (0, (n : ℤ)) (-1, -1) n ++
        diagSegment ((-n : ℤ), 0) (1, -1) n ++ diagSegment (0, (-n : ℤ)) (1, 1) n := by
  simp [diamond, List.dropLast_append_of_ne_nil]

@[simp] lemma diamond_length (n : ℕ) : (diamond n).length = 4 * n + 1 := by
  simp [diamond]; omega

lemma centredDiamond_length (seed : Lattice) (n : ℕ) :
    (centredDiamond seed n).length = 4 * n + 1 := by
  simp [centredDiamond]

lemma diamond_isChain {n : ℕ} (hn : n ≠ 0) (hneven : Even n) :
    (diamond n).IsChain (fun u v => DiagonalAdjacent u v ∧ EvenFace u) := by
  have hnZ : Even (n : ℤ) := by exact_mod_cast hneven
  have he (a b : ℤ) (hab : a + b = (n : ℤ)) : EvenFace (a, b) := by
    rw [EvenFace, hab]
    exact hnZ
  have heE : EvenFace ((n : ℤ), 0) := he _ _ (by simp)
  have heN : EvenFace (0, (n : ℤ)) := he _ _ (by simp)
  have heW : EvenFace ((-n : ℤ), 0) := by
    rw [EvenFace]
    simpa using hnZ.neg
  have heS : EvenFace (0, (-n : ℤ)) := by
    rw [EvenFace]
    simpa using hnZ.neg
  have hdNE : IsUnitDiagonal (-1, 1) := by norm_num [IsUnitDiagonal]
  have hdNW : IsUnitDiagonal (-1, -1) := by norm_num [IsUnitDiagonal]
  have hdSW : IsUnitDiagonal (1, -1) := by norm_num [IsUnitDiagonal]
  have hdSE : IsUnitDiagonal (1, 1) := by norm_num [IsUnitDiagonal]
  have hNE := diagSegment_isChain heE hdNE n
  have hNW := diagSegment_isChain heN hdNW n
  have hSW := diagSegment_isChain heW hdSW n
  have hSE := diagSegment_isChain heS hdSE n
  have linkNE :
      diagPoint ((n : ℤ), 0) (-1, 1) (n - 1) + (-1, 1) = (0, (n : ℤ)) := by
    calc
      diagPoint ((n : ℤ), 0) (-1, 1) (n - 1) + (-1, 1) =
          diagPoint ((n : ℤ), 0) (-1, 1) (n - 1 + 1) :=
        (diagPoint_succ _ _ _).symm
      _ = diagPoint ((n : ℤ), 0) (-1, 1) n := by congr 2; omega
      _ = (0, (n : ℤ)) := by ext <;> simp [diagPoint]
  have linkNW :
      diagPoint (0, (n : ℤ)) (-1, -1) (n - 1) + (-1, -1) = ((-n : ℤ), 0) := by
    calc
      diagPoint (0, (n : ℤ)) (-1, -1) (n - 1) + (-1, -1) =
          diagPoint (0, (n : ℤ)) (-1, -1) (n - 1 + 1) :=
        (diagPoint_succ _ _ _).symm
      _ = diagPoint (0, (n : ℤ)) (-1, -1) n := by congr 2; omega
      _ = ((-n : ℤ), 0) := by ext <;> simp [diagPoint]
  have linkSW :
      diagPoint ((-n : ℤ), 0) (1, -1) (n - 1) + (1, -1) = (0, (-n : ℤ)) := by
    calc
      diagPoint ((-n : ℤ), 0) (1, -1) (n - 1) + (1, -1) =
          diagPoint ((-n : ℤ), 0) (1, -1) (n - 1 + 1) :=
        (diagPoint_succ _ _ _).symm
      _ = diagPoint ((-n : ℤ), 0) (1, -1) n := by congr 2; omega
      _ = (0, (-n : ℤ)) := by ext <;> simp [diagPoint]
  have linkSE :
      diagPoint (0, (-n : ℤ)) (1, 1) (n - 1) + (1, 1) = ((n : ℤ), 0) := by
    calc
      diagPoint (0, (-n : ℤ)) (1, 1) (n - 1) + (1, 1) =
          diagPoint (0, (-n : ℤ)) (1, 1) (n - 1 + 1) :=
        (diagPoint_succ _ _ _).symm
      _ = diagPoint (0, (-n : ℤ)) (1, 1) n := by congr 2; omega
      _ = ((n : ℤ), 0) := by ext <;> simp [diagPoint]
  have h12 := hNE.append hNW (by
    intro x hx y hy
    rw [getLast?_diagSegment hn] at hx
    rw [head?_diagSegment hn] at hy
    simp only [Option.mem_some_iff] at hx hy
    subst x; subst y
    rw [← linkNE]
    exact ⟨diagonalAdjacent_add_unit _ _ hdNE, evenFace_diagPoint heE hdNE.evenFace _⟩)
  have h123 := h12.append hSW (by
    intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ (diagSegment_ne_nil hn),
      getLast?_diagSegment hn] at hx
    rw [head?_diagSegment hn] at hy
    simp only [Option.mem_some_iff] at hx hy
    subst x; subst y
    rw [← linkNW]
    exact ⟨diagonalAdjacent_add_unit _ _ hdNW, evenFace_diagPoint heN hdNW.evenFace _⟩)
  have h1234 := h123.append hSE (by
    intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ (diagSegment_ne_nil hn),
      getLast?_diagSegment hn] at hx
    rw [head?_diagSegment hn] at hy
    simp only [Option.mem_some_iff] at hx hy
    subst x; subst y
    rw [← linkSW]
    exact ⟨diagonalAdjacent_add_unit _ _ hdSW, evenFace_diagPoint heW hdSW.evenFace _⟩)
  exact h1234.append (List.IsChain.singleton _) (by
    intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ (diagSegment_ne_nil hn),
      getLast?_diagSegment hn] at hx
    simp only [List.head?_singleton, Option.mem_some_iff] at hx hy
    subst x; subst y
    rw [← linkSE]
    exact ⟨diagonalAdjacent_add_unit _ _ hdSE, evenFace_diagPoint heS hdSE.evenFace _⟩)

lemma diamond_head_getLast {n : ℕ} (hn : n ≠ 0) :
    (diamond n).head? = (diamond n).getLast? := by
  rw [diamond]
  have hhead : (diagSegment ((n : ℤ), 0) (-1, 1) n ++
      diagSegment (0, (n : ℤ)) (-1, -1) n ++ diagSegment ((-n : ℤ), 0) (1, -1) n ++
        diagSegment (0, (-n : ℤ)) (1, 1) n ++ [((n : ℤ), 0)]).head? = some ((n : ℤ), 0) := by
    simp [List.head?_append, head?_diagSegment hn]
  rw [hhead]
  simp

lemma mem_diamond {n : ℕ} {z : Lattice} :
    z ∈ diamond n ↔
      z ∈ diagSegment ((n : ℤ), 0) (-1, 1) n ∨
      z ∈ diagSegment (0, (n : ℤ)) (-1, -1) n ∨
      z ∈ diagSegment ((-n : ℤ), 0) (1, -1) n ∨
      z ∈ diagSegment (0, (-n : ℤ)) (1, 1) n ∨ z = ((n : ℤ), 0) := by
  simp only [diamond, List.mem_append, List.mem_singleton]
  tauto

lemma diamond_forall_even {n : ℕ} (hn : Even n) :
    (diamond n).Forall EvenFace := by
  have hnZ : Even (n : ℤ) := by exact_mod_cast hn
  have heE : EvenFace ((n : ℤ), 0) := by simpa [EvenFace] using hnZ
  have heN : EvenFace (0, (n : ℤ)) := by simpa [EvenFace] using hnZ
  have heW : EvenFace ((-n : ℤ), 0) := by rw [EvenFace]; simpa using hnZ.neg
  have heS : EvenFace (0, (-n : ℤ)) := by rw [EvenFace]; simpa using hnZ.neg
  rw [List.forall_iff_forall_mem]
  intro z hz
  rcases mem_diamond.mp hz with hz | hz | hz | hz | rfl
  · obtain ⟨i, hi, rfl⟩ := mem_diagSegment.mp hz
    exact evenFace_diagPoint heE (by norm_num [IsUnitDiagonal] : IsUnitDiagonal (-1, 1)).evenFace i
  · obtain ⟨i, hi, rfl⟩ := mem_diagSegment.mp hz
    exact evenFace_diagPoint heN (by norm_num [IsUnitDiagonal] : IsUnitDiagonal (-1, -1)).evenFace i
  · obtain ⟨i, hi, rfl⟩ := mem_diagSegment.mp hz
    exact evenFace_diagPoint heW (by norm_num [IsUnitDiagonal] : IsUnitDiagonal (1, -1)).evenFace i
  · obtain ⟨i, hi, rfl⟩ := mem_diagSegment.mp hz
    exact evenFace_diagPoint heS (by norm_num [IsUnitDiagonal] : IsUnitDiagonal (1, 1)).evenFace i
  · exact heE

lemma mem_NE_coordinates {n : ℕ} {z : Lattice}
    (hz : z ∈ diagSegment ((n : ℤ), 0) (-1, 1) n) :
    ∃ i < n, z = ((n : ℤ) - (i : ℤ), (i : ℤ)) := by
  obtain ⟨i, hi, rfl⟩ := mem_diagSegment.mp hz
  exact ⟨i, hi, by ext <;> simp [diagPoint, sub_eq_add_neg]⟩

lemma mem_NW_coordinates {n : ℕ} {z : Lattice}
    (hz : z ∈ diagSegment (0, (n : ℤ)) (-1, -1) n) :
    ∃ i < n, z = (-(i : ℤ), (n : ℤ) - (i : ℤ)) := by
  obtain ⟨i, hi, rfl⟩ := mem_diagSegment.mp hz
  exact ⟨i, hi, by ext <;> simp [diagPoint, sub_eq_add_neg]⟩

lemma mem_SW_coordinates {n : ℕ} {z : Lattice}
    (hz : z ∈ diagSegment ((-n : ℤ), 0) (1, -1) n) :
    ∃ i < n, z = (-((n : ℤ) - (i : ℤ)), -(i : ℤ)) := by
  obtain ⟨i, hi, rfl⟩ := mem_diagSegment.mp hz
  refine ⟨i, hi, Prod.ext ?_ ?_⟩
  · simp [diagPoint, sub_eq_add_neg]
    ring
  · simp [diagPoint]

lemma mem_SE_coordinates {n : ℕ} {z : Lattice}
    (hz : z ∈ diagSegment (0, (-n : ℤ)) (1, 1) n) :
    ∃ i < n, z = ((i : ℤ), -((n : ℤ) - (i : ℤ))) := by
  obtain ⟨i, hi, rfl⟩ := mem_diagSegment.mp hz
  refine ⟨i, hi, Prod.ext (by simp [diagPoint]) ?_⟩
  simp [diagPoint, sub_eq_add_neg]
  ring

lemma disjoint_NE_NW (n : ℕ) :
    (diagSegment ((n : ℤ), 0) (-1, 1) n).Disjoint
      (diagSegment (0, (n : ℤ)) (-1, -1) n) := by
  rw [List.disjoint_left]
  intro z hz hz'
  obtain ⟨i, hi, rfl⟩ := mem_NE_coordinates hz
  obtain ⟨j, hj, heq⟩ := mem_NW_coordinates hz'
  have h := congrArg Prod.fst heq
  simp only at h
  omega

lemma disjoint_NE_SW (n : ℕ) :
    (diagSegment ((n : ℤ), 0) (-1, 1) n).Disjoint
      (diagSegment ((-n : ℤ), 0) (1, -1) n) := by
  rw [List.disjoint_left]
  intro z hz hz'
  obtain ⟨i, hi, rfl⟩ := mem_NE_coordinates hz
  obtain ⟨j, hj, heq⟩ := mem_SW_coordinates hz'
  have h := congrArg Prod.fst heq
  simp only at h
  omega

lemma disjoint_NE_SE (n : ℕ) :
    (diagSegment ((n : ℤ), 0) (-1, 1) n).Disjoint
      (diagSegment (0, (-n : ℤ)) (1, 1) n) := by
  rw [List.disjoint_left]
  intro z hz hz'
  obtain ⟨i, hi, rfl⟩ := mem_NE_coordinates hz
  obtain ⟨j, hj, heq⟩ := mem_SE_coordinates hz'
  have h := congrArg Prod.snd heq
  simp only at h
  omega

lemma disjoint_NW_SW (n : ℕ) :
    (diagSegment (0, (n : ℤ)) (-1, -1) n).Disjoint
      (diagSegment ((-n : ℤ), 0) (1, -1) n) := by
  rw [List.disjoint_left]
  intro z hz hz'
  obtain ⟨i, hi, rfl⟩ := mem_NW_coordinates hz
  obtain ⟨j, hj, heq⟩ := mem_SW_coordinates hz'
  have h := congrArg Prod.snd heq
  simp only at h
  omega

lemma disjoint_NW_SE (n : ℕ) :
    (diagSegment (0, (n : ℤ)) (-1, -1) n).Disjoint
      (diagSegment (0, (-n : ℤ)) (1, 1) n) := by
  rw [List.disjoint_left]
  intro z hz hz'
  obtain ⟨i, hi, rfl⟩ := mem_NW_coordinates hz
  obtain ⟨j, hj, heq⟩ := mem_SE_coordinates hz'
  have h := congrArg Prod.snd heq
  simp only at h
  omega

lemma disjoint_SW_SE (n : ℕ) :
    (diagSegment ((-n : ℤ), 0) (1, -1) n).Disjoint
      (diagSegment (0, (-n : ℤ)) (1, 1) n) := by
  rw [List.disjoint_left]
  intro z hz hz'
  obtain ⟨i, hi, rfl⟩ := mem_SW_coordinates hz
  obtain ⟨j, hj, heq⟩ := mem_SE_coordinates hz'
  have h := congrArg Prod.fst heq
  simp only at h
  omega

lemma diamond_dropLast_nodup (n : ℕ) : (diamond n).dropLast.Nodup := by
  rw [diamond_dropLast]
  have hNE : (diagSegment ((n : ℤ), 0) (-1, 1) n).Nodup :=
    diagSegment_nodup (by norm_num) n
  have hNW : (diagSegment (0, (n : ℤ)) (-1, -1) n).Nodup :=
    diagSegment_nodup (by norm_num) n
  have hSW : (diagSegment ((-n : ℤ), 0) (1, -1) n).Nodup :=
    diagSegment_nodup (by norm_num) n
  have hSE : (diagSegment (0, (-n : ℤ)) (1, 1) n).Nodup :=
    diagSegment_nodup (by norm_num) n
  have h12 := hNE.append hNW (disjoint_NE_NW n)
  have h123 := h12.append hSW (by
    rw [List.disjoint_left]
    intro z hz hz'
    rw [List.mem_append] at hz
    exact hz.elim (fun h => (List.disjoint_left.mp (disjoint_NE_SW n)) h hz')
      (fun h => (List.disjoint_left.mp (disjoint_NW_SW n)) h hz'))
  exact h123.append hSE (by
    rw [List.disjoint_left]
    intro z hz hz'
    simp only [List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · exact (List.disjoint_left.mp (disjoint_NE_SE n)) hz hz'
    · exact (List.disjoint_left.mp (disjoint_NW_SE n)) hz hz'
    · exact (List.disjoint_left.mp (disjoint_SW_SE n)) hz hz')

lemma diamond_natAbs_sum {n : ℕ} {z : Lattice} (hz : z ∈ diamond n) :
    z.1.natAbs + z.2.natAbs = n := by
  rcases mem_diamond.mp hz with hz | hz | hz | hz | rfl
  · obtain ⟨i, hi, rfl⟩ := mem_NE_coordinates hz
    have hxi := Int.natAbs_of_nonneg (show 0 ≤ (n : ℤ) - (i : ℤ) by omega)
    have hyi := Int.natAbs_natCast i
    simp only
    omega
  · obtain ⟨i, hi, rfl⟩ := mem_NW_coordinates hz
    have hxi := Int.natAbs_neg (i : ℤ)
    have hyi := Int.natAbs_of_nonneg (show 0 ≤ (n : ℤ) - (i : ℤ) by omega)
    have hi' := Int.natAbs_natCast i
    simp only
    omega
  · obtain ⟨i, hi, rfl⟩ := mem_SW_coordinates hz
    have hxi := Int.natAbs_neg ((n : ℤ) - (i : ℤ))
    have hyi := Int.natAbs_neg (i : ℤ)
    have hnni := Int.natAbs_of_nonneg (show 0 ≤ (n : ℤ) - (i : ℤ) by omega)
    have hi' := Int.natAbs_natCast i
    simp only
    omega
  · obtain ⟨i, hi, rfl⟩ := mem_SE_coordinates hz
    have hxi := Int.natAbs_natCast i
    have hyi := Int.natAbs_neg ((n : ℤ) - (i : ℤ))
    have hnni := Int.natAbs_of_nonneg (show 0 ≤ (n : ℤ) - (i : ℤ) by omega)
    simp only
    omega
  · simp

lemma mem_zero_latticeRadius {z : Lattice} :
    latticeRadius 0 z = max z.1.natAbs z.2.natAbs := by simp [latticeRadius]

lemma two_mul_latticeRadius_ge {n : ℕ} {z : Lattice} (hz : z ∈ diamond n) :
    n ≤ 2 * latticeRadius 0 z := by
  have h := diamond_natAbs_sum hz
  rw [mem_zero_latticeRadius]
  omega

lemma latticeRadius_le {n : ℕ} {z : Lattice} (hz : z ∈ diamond n) :
    latticeRadius 0 z ≤ n := by
  have h := diamond_natAbs_sum hz
  rw [mem_zero_latticeRadius]
  omega

lemma diamond_observationShape {n : ℕ} (hn : n ≠ 0) (hneven : Even n) :
    ObservationCircuitShape (diamond n) := by
  refine ⟨diamond_forall_even hneven, diamond_isChain hn hneven,
    diamond_head_getLast hn, diamond_dropLast_nodup n, ?_⟩
  rw [diamond_length]
  omega

/-- The subdivision point at a global index, used for direct winding calculations. -/
def diamondVertex (n k : ℕ) : Lattice :=
  if k < n then diagPoint ((n : ℤ), 0) (-1, 1) k
  else if k < 2 * n then diagPoint (0, (n : ℤ)) (-1, -1) (k - n)
  else if k < 3 * n then diagPoint ((-n : ℤ), 0) (1, -1) (k - 2 * n)
  else diagPoint (0, (-n : ℤ)) (1, 1) (k - 3 * n)

lemma diamondVertex_NE {n i : ℕ} (hi : i < n) :
    diamondVertex n i = diagPoint ((n : ℤ), 0) (-1, 1) i := by
  simp [diamondVertex, hi]

lemma diamondVertex_NW {n i : ℕ} (hi : i < n) :
    diamondVertex n (n + i) = diagPoint (0, (n : ℤ)) (-1, -1) i := by
  simp only [diamondVertex, if_neg (by omega : ¬ n + i < n),
    if_pos (by omega : n + i < 2 * n)]
  congr 2
  omega

lemma diamondVertex_SW {n i : ℕ} (hi : i < n) :
    diamondVertex n (2 * n + i) = diagPoint ((-n : ℤ), 0) (1, -1) i := by
  simp only [diamondVertex, if_neg (by omega : ¬ 2 * n + i < n),
    if_neg (by omega : ¬ 2 * n + i < 2 * n), if_pos (by omega : 2 * n + i < 3 * n)]
  congr 2
  omega

lemma diamondVertex_SE {n i : ℕ} (_hi : i < n) :
    diamondVertex n (3 * n + i) = diagPoint (0, (-n : ℤ)) (1, 1) i := by
  simp only [diamondVertex, if_neg (by omega : ¬ 3 * n + i < n),
    if_neg (by omega : ¬ 3 * n + i < 2 * n), if_neg (by omega : ¬ 3 * n + i < 3 * n)]
  congr 2
  omega

lemma diamondVertex_next_NE {n i : ℕ} (hi : i < n) :
    diamondVertex n (i + 1) = diagPoint ((n : ℤ), 0) (-1, 1) (i + 1) := by
  by_cases h : i + 1 < n
  · exact diamondVertex_NE h
  · have his : i + 1 = n := by omega
    calc
      diamondVertex n (i + 1) = diamondVertex n n := by rw [his]
      _ = diagPoint (0, (n : ℤ)) (-1, -1) 0 := by
        simpa using (diamondVertex_NW (n := n) (i := 0) (by omega))
      _ = diagPoint ((n : ℤ), 0) (-1, 1) (i + 1) := by
        rw [his]
        ext <;> simp [diagPoint]

lemma diamondVertex_next_NW {n i : ℕ} (hi : i < n) :
    diamondVertex n (n + i + 1) = diagPoint (0, (n : ℤ)) (-1, -1) (i + 1) := by
  by_cases h : i + 1 < n
  · rw [show n + i + 1 = n + (i + 1) by omega, diamondVertex_NW h]
  · have his : i + 1 = n := by omega
    calc
      diamondVertex n (n + i + 1) = diagPoint ((-n : ℤ), 0) (1, -1) 0 := by
        rw [show n + i + 1 = 2 * n + 0 by omega]
        exact diamondVertex_SW (n := n) (i := 0) (by omega)
      _ = diagPoint (0, (n : ℤ)) (-1, -1) (i + 1) := by
        rw [his]
        ext <;> simp [diagPoint]

lemma diamondVertex_next_SW {n i : ℕ} (hi : i < n) :
    diamondVertex n (2 * n + i + 1) = diagPoint ((-n : ℤ), 0) (1, -1) (i + 1) := by
  by_cases h : i + 1 < n
  · rw [show 2 * n + i + 1 = 2 * n + (i + 1) by omega, diamondVertex_SW h]
  · have his : i + 1 = n := by omega
    calc
      diamondVertex n (2 * n + i + 1) = diagPoint (0, (-n : ℤ)) (1, 1) 0 := by
        rw [show 2 * n + i + 1 = 3 * n + 0 by omega]
        exact diamondVertex_SE (n := n) (i := 0) (by omega)
      _ = diagPoint ((-n : ℤ), 0) (1, -1) (i + 1) := by
        rw [his]
        ext <;> simp [diagPoint]

lemma diamondVertex_next_SE {n i : ℕ} (_hi : i < n) :
    diamondVertex n (3 * n + i + 1) = diagPoint (0, (-n : ℤ)) (1, 1) (i + 1) := by
  simp only [diamondVertex, if_neg (by omega : ¬ 3 * n + i + 1 < n),
    if_neg (by omega : ¬ 3 * n + i + 1 < 2 * n),
    if_neg (by omega : ¬ 3 * n + i + 1 < 3 * n)]
  congr 2
  omega

lemma crossZ_diagPoint_NE (n i : ℕ) :
    Pick.crossZ (diagPoint ((n : ℤ), 0) (-1, 1) i)
      (diagPoint ((n : ℤ), 0) (-1, 1) (i + 1)) = (n : ℤ) := by
  simp [Pick.crossZ, diagPoint]
  ring

lemma crossZ_diagPoint_NW (n i : ℕ) :
    Pick.crossZ (diagPoint (0, (n : ℤ)) (-1, -1) i)
      (diagPoint (0, (n : ℤ)) (-1, -1) (i + 1)) = (n : ℤ) := by
  simp [Pick.crossZ, diagPoint]
  ring

lemma crossZ_diagPoint_SW (n i : ℕ) :
    Pick.crossZ (diagPoint ((-n : ℤ), 0) (1, -1) i)
      (diagPoint ((-n : ℤ), 0) (1, -1) (i + 1)) = (n : ℤ) := by
  simp [Pick.crossZ, diagPoint]
  ring

lemma crossZ_diagPoint_SE (n i : ℕ) :
    Pick.crossZ (diagPoint (0, (-n : ℤ)) (1, 1) i)
      (diagPoint (0, (-n : ℤ)) (1, 1) (i + 1)) = (n : ℤ) := by
  simp [Pick.crossZ, diagPoint]
  ring

/-- A cyclic polygon using the same four-n subdivision points. -/
def diamondPolygon (n : ℕ) (hn : n ≠ 0) : Pick.LatticePolygon where
  n := (diamond n).dropLast.length
  pos := by rw [List.length_dropLast, diamond_length]; omega
  vert := fun i => diamondVertex n i.val

lemma diamondPolygon_cardinal (n : ℕ) (hn : n ≠ 0) :
    (diamondPolygon n hn).n = 4 * n := by simp [diamondPolygon, diamond_length]

@[simp] lemma diamondPolygon_vert {n : ℕ} {hn : n ≠ 0} (i : ZMod (diamondPolygon n hn).n) :
    (diamondPolygon n hn).vert i = diamondVertex n i.val := rfl

lemma diamondPolygon_succ {n : ℕ} {hn : n ≠ 0} (j : ZMod (diamondPolygon n hn).n) :
    (diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) =
      diamondVertex n (if j.val + 1 < (diamondPolygon n hn).n then j.val + 1 else 0) := by
  have hcard := diamondPolygon_cardinal n hn
  let _ : Fact (1 < (diamondPolygon n hn).n) := ⟨by omega⟩
  let _ : NeZero ((diamondPolygon n hn).n) := ⟨by omega⟩
  have hone : (1 : ZMod (diamondPolygon n hn).n).val = 1 := ZMod.val_one _
  by_cases h : j.val + 1 < (diamondPolygon n hn).n
  · change diamondVertex n ((j + 1 : ZMod (diamondPolygon n hn).n)).val = _
    rw [ZMod.val_add_of_lt (by rw [hone]; exact h), hone]
    simp [h]
  · have hj : j.val + 1 = (diamondPolygon n hn).n := by have := j.val_lt; omega
    change diamondVertex n ((j + 1 : ZMod (diamondPolygon n hn).n)).val = _
    rw [ZMod.val_add, hone]
    simp [hj]

lemma diamondPolygon_edge_data {n : ℕ} {hn : n ≠ 0} (j : ZMod (diamondPolygon n hn).n) :
    (∃ i < n, j.val = i ∧
      (diamondPolygon n hn).vert j = diagPoint ((n : ℤ), 0) (-1, 1) i ∧
      (diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) = diagPoint ((n : ℤ), 0) (-1, 1) (i + 1)) ∨
    (∃ i < n, j.val = n + i ∧
      (diamondPolygon n hn).vert j = diagPoint (0, (n : ℤ)) (-1, -1) i ∧
      (diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) = diagPoint (0, (n : ℤ)) (-1, -1) (i + 1)) ∨
    (∃ i < n, j.val = 2 * n + i ∧
      (diamondPolygon n hn).vert j = diagPoint ((-n : ℤ), 0) (1, -1) i ∧
      (diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) = diagPoint ((-n : ℤ), 0) (1, -1) (i + 1)) ∨
    (∃ i < n, j.val = 3 * n + i ∧
      (diamondPolygon n hn).vert j = diagPoint (0, (-n : ℤ)) (1, 1) i ∧
      (diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) = diagPoint (0, (-n : ℤ)) (1, 1) (i + 1)) := by
  have hcard := diamondPolygon_cardinal n hn
  let _ : NeZero ((diamondPolygon n hn).n) := ⟨by omega⟩
  by_cases hNE : j.val < n
  · left
    refine ⟨j.val, hNE, rfl, diamondVertex_NE hNE, ?_⟩
    rw [diamondPolygon_succ, if_pos (by omega)]
    exact diamondVertex_next_NE (n := n) (i := j.val) hNE
  by_cases hNW : j.val < 2 * n
  · right; left
    refine ⟨j.val - n, by omega, by omega, ?_, ?_⟩
    · calc
        (diamondPolygon n hn).vert j = diamondVertex n (n + (j.val - n)) := by
          change diamondVertex n j.val = _
          congr 1
          omega
        _ = diagPoint (0, (n : ℤ)) (-1, -1) (j.val - n) :=
          diamondVertex_NW (n := n) (i := j.val - n) (by omega)
    · rw [diamondPolygon_succ, if_pos (by omega),
        show j.val + 1 = n + (j.val - n) + 1 by omega]
      exact diamondVertex_next_NW (n := n) (i := j.val - n) (by omega)
  by_cases hSW : j.val < 3 * n
  · right; right; left
    refine ⟨j.val - 2 * n, by omega, by omega, ?_, ?_⟩
    · calc
        (diamondPolygon n hn).vert j = diamondVertex n (2 * n + (j.val - 2 * n)) := by
          change diamondVertex n j.val = _
          congr 1
          omega
        _ = diagPoint ((-n : ℤ), 0) (1, -1) (j.val - 2 * n) :=
          diamondVertex_SW (n := n) (i := j.val - 2 * n) (by omega)
    · rw [diamondPolygon_succ, if_pos (by omega),
        show j.val + 1 = 2 * n + (j.val - 2 * n) + 1 by omega]
      exact diamondVertex_next_SW (n := n) (i := j.val - 2 * n) (by omega)
  · right; right; right
    have hi : j.val - 3 * n < n := by have := j.val_lt; omega
    refine ⟨j.val - 3 * n, hi, by omega, ?_, ?_⟩
    · calc
        (diamondPolygon n hn).vert j = diamondVertex n (3 * n + (j.val - 3 * n)) := by
          change diamondVertex n j.val = _
          congr 1
          omega
        _ = diagPoint (0, (-n : ℤ)) (1, 1) (j.val - 3 * n) :=
          diamondVertex_SE (n := n) (i := j.val - 3 * n) hi
    · rw [diamondPolygon_succ]
      by_cases hlast : j.val + 1 < (diamondPolygon n hn).n
      · rw [if_pos hlast, show j.val + 1 = 3 * n + (j.val - 3 * n) + 1 by omega]
        exact diamondVertex_next_SE (n := n) (i := j.val - 3 * n) (by omega)
      · rw [if_neg hlast]
        have hi : j.val - 3 * n + 1 = n := by have := j.val_lt; omega
        rw [hi]
        simp [diamondVertex, hn, diagPoint]

lemma getElem_diamond_dropLast {n k : ℕ} (hk : k < 4 * n) :
    (diamond n).dropLast[k]'(by simp [diamond_length]; omega) = diamondVertex n k := by
  rw [List.getElem_dropLast]
  by_cases hNE : k < n
  · simp [diamond, diamondVertex, diagSegment, hNE]
  by_cases hNW : k < 2 * n
  · have hNW' : k - n < n := by omega
    simp [diamond, diamondVertex, diagSegment, List.getElem_append, hNE, hNW, hNW']
  by_cases hSW : k < 3 * n
  · have hNW' : ¬ k - n < n := by omega
    have hidx : k - n - n = k - 2 * n := by omega
    simp [diamond, diamondVertex, diagSegment, List.getElem_append, hNE, hNW, hSW,
      hNW', hidx]
    all_goals omega
  · have hNW' : ¬ k - n < n := by omega
    have hSW' : ¬ k - n - n < n := by omega
    have hidx : k - n - n - n = k - 3 * n := by omega
    simp [diamond, diamondVertex, diagSegment, List.getElem_append, hNE, hNW, hSW,
      hNW', hSW', hidx]
    all_goals omega

lemma signedAgreementCircuit_diamond_zeroEven {n : ℕ} (hn : n ≠ 0) (hneven : Even n) :
    SignedAgreementCircuit (zeroEvenHeight 0 true) 1 (diamond n) := by
  have hshape := diamond_observationShape hn hneven
  refine ⟨?_, hshape.2.2.1, hshape.2.2.2.1, hshape.2.2.2.2⟩
  refine ⟨?_, ?_⟩
  · rw [List.forall_iff_forall_mem]
    intro z hz
    have he := List.forall_iff_forall_mem.mp hshape.1 z hz
    exact ⟨he, evenSpin_zeroEvenHeight_of_even true he⟩
  · exact hshape.2.1.imp (fun u v huv =>
      ⟨huv.1, huv.2, (evenSpin_zeroEvenHeight_of_even true huv.2).trans
        (evenSpin_zeroEvenHeight_of_even true (evenFace_of_diagonal huv.1 huv.2)).symm⟩)

lemma diamondPolygon_eq_signedCircuitPolygon {n : ℕ} (hn : n ≠ 0)
    (hlen : 5 ≤ (diamond n).length) :
    diamondPolygon n hn = signedCircuitPolygon (diamond n) hlen := by
  have hdrop : (diamond n).dropLast.length = 4 * n := by
    rw [List.length_dropLast, diamond_length]
    omega
  unfold diamondPolygon signedCircuitPolygon closedListPolygon
  let _ : NeZero ((diamond n).dropLast.length) := ⟨by omega⟩
  congr 1
  funext i
  exact (getElem_diamond_dropLast (hdrop ▸ i.val_lt)).symm

lemma diamondPolygon_cross_pos {n : ℕ} {hn : n ≠ 0}
    (j : ZMod (diamondPolygon n hn).n) :
    0 < Pick.crossZ ((diamondPolygon n hn).vert j - 0)
      ((diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) - 0) := by
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rcases diamondPolygon_edge_data j with h | h | h | h
  · obtain ⟨i, hi, hidx, hc, hs⟩ := h
    rw [hc, hs]
    simp only [sub_zero, crossZ_diagPoint_NE]
    exact hnZ
  · obtain ⟨i, hi, hidx, hc, hs⟩ := h
    rw [hc, hs]
    simp only [sub_zero, crossZ_diagPoint_NW]
    exact hnZ
  · obtain ⟨i, hi, hidx, hc, hs⟩ := h
    rw [hc, hs]
    simp only [sub_zero, crossZ_diagPoint_SW]
    exact hnZ
  · obtain ⟨i, hi, hidx, hc, hs⟩ := h
    rw [hc, hs]
    simp only [sub_zero, crossZ_diagPoint_SE]
    exact hnZ

lemma diamondPolygon_upward_eq_zero_of_ne_zero {n : ℕ} {hn : n ≠ 0}
    {j : ZMod (diamondPolygon n hn).n} (hj : j ≠ 0) :
    (if ((diamondPolygon n hn).vert j).2 ≤ (0 : Lattice).2 ∧
        (0 : Lattice).2 < ((diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n))).2 then (1 : ℤ) else 0) = 0 := by
  rcases diamondPolygon_edge_data j with h | h | h | h
  · obtain ⟨i, hi, hidx, hc, hs⟩ := h
    have hi0 : i ≠ 0 := by
      intro hi0
      apply hj
      apply (ZMod.val_eq_zero j).mp
      omega
    have hypos : (0 : ℤ) < (diagPoint ((n : ℤ), 0) (-1, 1) i).2 := by
      simp [diagPoint]
      exact_mod_cast Nat.pos_of_ne_zero hi0
    rw [hc, hs]
    simp only [Prod.snd_zero]
    split_ifs with h₁
    · exact ((not_le_of_gt hypos) h₁.1).elim
    · rfl
  · obtain ⟨i, hi, hidx, hc, hs⟩ := h
    have hypos : (0 : ℤ) < (diagPoint (0, (n : ℤ)) (-1, -1) i).2 := by
      simp [diagPoint]
      omega
    rw [hc, hs]
    simp only [Prod.snd_zero]
    split_ifs with h₁
    · exact ((not_le_of_gt hypos) h₁.1).elim
    · rfl
  · obtain ⟨i, hi, hidx, hc, hs⟩ := h
    have hnext : (diagPoint ((-n : ℤ), 0) (1, -1) (i + 1)).2 ≤ 0 := by
      simp [diagPoint]
    rw [hc, hs]
    simp only [Prod.snd_zero]
    split_ifs with h₁
    · exact ((not_lt_of_ge hnext) h₁.2).elim
    · rfl
  · obtain ⟨i, hi, hidx, hc, hs⟩ := h
    have hnext : (diagPoint (0, (-n : ℤ)) (1, 1) (i + 1)).2 ≤ 0 := by
      simp [diagPoint]
      omega
    rw [hc, hs]
    simp only [Prod.snd_zero]
    split_ifs with h₁
    · exact ((not_lt_of_ge hnext) h₁.2).elim
    · rfl

lemma diamondPolygon_upward_at_zero {n : ℕ} {hn : n ≠ 0} :
    (if ((diamondPolygon n hn).vert 0).2 ≤ (0 : Lattice).2 ∧
        (0 : Lattice).2 < ((diamondPolygon n hn).vert (0 + 1)).2 then (1 : ℤ) else 0) = 1 := by
  have hne : (0 : ZMod (diamondPolygon n hn).n).val + 1 <
      (diamondPolygon n hn).n := by
    have hcard := diamondPolygon_cardinal n hn
    simp only [ZMod.val_zero, zero_add]
    omega
  have hc : (diamondPolygon n hn).vert 0 = diagPoint ((n : ℤ), 0) (-1, 1) 0 := by
    change diamondVertex n (0 : ZMod (diamondPolygon n hn).n).val = _
    rw [ZMod.val_zero]
    exact diamondVertex_NE (n := n) (i := 0) (by omega)
  have hs : (diamondPolygon n hn).vert (0 + 1) =
      diagPoint ((n : ℤ), 0) (-1, 1) (0 + 1) := by
    rw [diamondPolygon_succ, if_pos hne]
    simpa using diamondVertex_next_NE (n := n) (i := 0) (by omega)
  rw [hc, hs]
  simp only [Prod.snd_zero]
  apply if_pos
  refine ⟨by simp [diagPoint], ?_⟩
  simp [diagPoint]

lemma diamondPolygon_winding_zero {n : ℕ} (hn : n ≠ 0) :
    (diamondPolygon n hn).winding (Pick.toReal (0 : Lattice)) = 1 := by
  classical
  rw [Pick.winding_of_crossZ_pos _ _ diamondPolygon_cross_pos]
  rw [Finset.sum_eq_single 0]
  · exact diamondPolygon_upward_at_zero
  · intro j _ hj
    exact diamondPolygon_upward_eq_zero_of_ne_zero hj
  · simp

lemma zero_not_mem_diamondPolygon_boundary {n : ℕ} (hn : n ≠ 0) :
    Pick.toReal (0 : Lattice) ∉ (diamondPolygon n hn).boundary :=
  Pick.not_mem_boundary_of_crossZ_ne _ _ (fun j => (diamondPolygon_cross_pos j).ne')

lemma zero_mem_boundedComplementInterior_diamond {n : ℕ} (hn : n ≠ 0) (hneven : Even n) :
    Pick.toReal (0 : Lattice) ∈ boundedComplementInterior
      (signedCircuitPolygon (diamond n) (by rw [diamond_length]; omega)) := by
  let hlen : 5 ≤ (diamond n).length := by rw [diamond_length]; omega
  have hC := signedAgreementCircuit_diamond_zeroEven hn hneven
  have hS : (signedCircuitPolygon (diamond n) hlen).IsSimple :=
    agreementCircuitPolygon_isSimple hC
  apply (mem_boundedComplementInterior_iff_winding _ hS _).mpr
  rw [← diamondPolygon_eq_signedCircuitPolygon hn hlen]
  exact ⟨zero_not_mem_diamondPolygon_boundary hn, by
    rw [diamondPolygon_winding_zero]
    norm_num⟩

lemma evenFace_add {a b : Lattice} (ha : EvenFace a) (hb : EvenFace b) :
    EvenFace (a + b) := by
  rcases ha with ⟨k, hk⟩
  rcases hb with ⟨l, hl⟩
  refine ⟨k + l, ?_⟩
  simp only [Prod.fst_add, Prod.snd_add]
  calc
    a.1 + b.1 + (a.2 + b.2) = (a.1 + a.2) + (b.1 + b.2) := by ring
    _ = k + l + (k + l) := by rw [hk, hl]; ring

lemma map_dropLast {α β : Type*} (f : α → β) (γ : List α) :
    (γ.map f).dropLast = γ.dropLast.map f := by
  induction γ with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      exact congrArg (List.cons (f x)) ih

lemma map_dropLast_nodup {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {γ : List α} (hγ : γ.dropLast.Nodup) : (γ.map f).dropLast.Nodup := by
  rw [map_dropLast]
  exact hγ.map hf

lemma diagonalAdjacent_add_left (a : Lattice) {u v : Lattice}
    (huv : DiagonalAdjacent u v) : DiagonalAdjacent (a + u) (a + v) := by
  rcases huv with h | h | h | h
  · exact Or.inl (by rw [h]; abel)
  · exact Or.inr (Or.inl (by rw [h]; abel))
  · exact Or.inr (Or.inr (Or.inl (by rw [h]; abel)))
  · exact Or.inr (Or.inr (Or.inr (by rw [h]; abel)))

lemma observationCircuitShape_translate {a : Lattice} (ha : EvenFace a)
    {γ : List Lattice} (hγ : ObservationCircuitShape γ) :
    ObservationCircuitShape (γ.map (a + ·)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.forall_iff_forall_mem]
    intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact evenFace_add ha (List.forall_iff_forall_mem.mp hγ.1 w hw)
  · rw [List.isChain_map]
    exact hγ.2.1.imp (fun u v huv =>
      ⟨diagonalAdjacent_add_left a huv.1, evenFace_add ha huv.2⟩)
  · rw [List.head?_map, List.getLast?_map, hγ.2.2.1]
  · apply map_dropLast_nodup _ hγ.2.2.2.1
    intro x y hxy
    exact add_left_cancel hxy
  · simpa using hγ.2.2.2.2

lemma latticeRadius_add_left (a z : Lattice) :
    latticeRadius a (a + z) = latticeRadius 0 z := by
  simp [latticeRadius]

lemma centredDiamond_circuitInAnnulus (seed : Lattice) (r : ℕ) :
    CircuitInAnnulus seed r (2 * r) (centredDiamond seed (2 * r)) := by
  rw [CircuitInAnnulus, List.forall_iff_forall_mem]
  intro z hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  have hu : latticeRadius seed (seed + w) ≤ 2 * r := by
    rw [latticeRadius_add_left]
    exact latticeRadius_le hw
  refine ⟨mem_centeredFaceBox_of_latticeRadius_le hu, ?_⟩
  rw [latticeRadius_add_left]
  have hl := two_mul_latticeRadius_ge hw
  omega

lemma centredDiamond_observationShape {seed : Lattice} (hseed : EvenFace seed)
    {n : ℕ} (hn : n ≠ 0) (hneven : Even n) :
    ObservationCircuitShape (centredDiamond seed n) :=
  observationCircuitShape_translate hseed (diamond_observationShape hn hneven)

/-- The direct translated polygon, with the same cyclic index type as the relative one. -/
abbrev centredDiamondPolygon (seed : Lattice) (n : ℕ) (hn : n ≠ 0) : Pick.LatticePolygon where
  n := (diamondPolygon n hn).n
  pos := (diamondPolygon n hn).pos
  vert := fun i => seed + (diamondPolygon n hn).vert i

lemma centredDiamondPolygon_vert {seed : Lattice} {n : ℕ} {hn : n ≠ 0}
    (j : ZMod (diamondPolygon n hn).n) :
    (centredDiamondPolygon seed n hn).vert j = seed + (diamondPolygon n hn).vert j := rfl

lemma crossZ_diagPoint_NE_sub (n i : ℕ) (q : Lattice) :
    Pick.crossZ (diagPoint ((n : ℤ), 0) (-1, 1) i - q)
      (diagPoint ((n : ℤ), 0) (-1, 1) (i + 1) - q) =
      (n : ℤ) - q.1 - q.2 := by
  simp [Pick.crossZ, diagPoint]
  ring

lemma crossZ_diagPoint_NW_sub (n i : ℕ) (q : Lattice) :
    Pick.crossZ (diagPoint (0, (n : ℤ)) (-1, -1) i - q)
      (diagPoint (0, (n : ℤ)) (-1, -1) (i + 1) - q) =
      (n : ℤ) + q.1 - q.2 := by
  simp [Pick.crossZ, diagPoint]
  ring

lemma crossZ_diagPoint_SW_sub (n i : ℕ) (q : Lattice) :
    Pick.crossZ (diagPoint ((-n : ℤ), 0) (1, -1) i - q)
      (diagPoint ((-n : ℤ), 0) (1, -1) (i + 1) - q) =
      (n : ℤ) + q.1 + q.2 := by
  simp [Pick.crossZ, diagPoint]
  ring

lemma crossZ_diagPoint_SE_sub (n i : ℕ) (q : Lattice) :
    Pick.crossZ (diagPoint (0, (-n : ℤ)) (1, 1) i - q)
      (diagPoint (0, (-n : ℤ)) (1, 1) (i + 1) - q) =
      (n : ℤ) - q.1 + q.2 := by
  simp [Pick.crossZ, diagPoint]
  ring

lemma diamondPolygon_cross_pos_at {n : ℕ} {hn : n ≠ 0} {q : Lattice}
    (hq : |q.1| + |q.2| < (n : ℤ)) (j : ZMod (diamondPolygon n hn).n) :
    0 < Pick.crossZ ((diamondPolygon n hn).vert j - q)
      ((diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) - q) := by
  simp only [abs_eq_max_neg] at hq
  rcases diamondPolygon_edge_data j with h | h | h | h
  · obtain ⟨i, hi, hidx, hc, hs⟩ := h
    rw [hc, hs, crossZ_diagPoint_NE_sub]
    omega
  · obtain ⟨i, hi, hidx, hc, hs⟩ := h
    rw [hc, hs, crossZ_diagPoint_NW_sub]
    omega
  · obtain ⟨i, hi, hidx, hc, hs⟩ := h
    rw [hc, hs, crossZ_diagPoint_SW_sub]
    omega
  · obtain ⟨i, hi, hidx, hc, hs⟩ := h
    rw [hc, hs, crossZ_diagPoint_SE_sub]
    omega

lemma diamondPolygon_winding_at {n : ℕ} {hn : n ≠ 0} {q : Lattice}
    (hq0 : q.2 = 0) (hq : |q.1| + |q.2| < (n : ℤ)) :
    (diamondPolygon n hn).winding (Pick.toReal q) = 1 := by
  classical
  rw [Pick.winding_of_crossZ_pos _ _ (diamondPolygon_cross_pos_at hq)]
  rw [Finset.sum_eq_single 0]
  · rw [hq0]
    exact diamondPolygon_upward_at_zero
  · intro j _ hj
    rw [hq0]
    exact diamondPolygon_upward_eq_zero_of_ne_zero hj
  · simp

lemma not_mem_diamondPolygon_boundary_at {n : ℕ} {hn : n ≠ 0} {q : Lattice}
    (hq : |q.1| + |q.2| < (n : ℤ)) :
    Pick.toReal q ∉ (diamondPolygon n hn).boundary :=
  Pick.not_mem_boundary_of_crossZ_ne _ _ (fun j => (diamondPolygon_cross_pos_at hq j).ne')

lemma centredDiamondPolygon_winding_seed (seed : Lattice) {n : ℕ} (hn : n ≠ 0) :
    (centredDiamondPolygon seed n hn).winding (Pick.toReal seed) =
      (diamondPolygon n hn).winding (Pick.toReal (0 : Lattice)) := by
  rw [Pick.winding_toReal_eq, Pick.winding_toReal_eq]
  apply Finset.sum_congr rfl
  intro j _
  have hsub (z : Lattice) : seed + z - seed = z := by abel
  have hup :
      (((centredDiamondPolygon seed n hn).vert j).2 ≤ seed.2 ∧
        seed.2 < ((centredDiamondPolygon seed n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n))).2 ∧
        0 < Pick.crossZ ((centredDiamondPolygon seed n hn).vert j - seed)
          ((centredDiamondPolygon seed n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) - seed)) ↔
      (((diamondPolygon n hn).vert j).2 ≤ (0 : Lattice).2 ∧
        (0 : Lattice).2 < ((diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n))).2 ∧
        0 < Pick.crossZ ((diamondPolygon n hn).vert j - 0)
          ((diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) - 0)) := by
    change (((seed + (diamondPolygon n hn).vert j).2 ≤ seed.2 ∧
      seed.2 < (seed + (diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n))).2 ∧
      0 < Pick.crossZ (seed + (diamondPolygon n hn).vert j - seed)
        (seed + (diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) - seed)) ↔ _)
    simp only [hsub, Prod.snd_add, Prod.snd_zero, sub_zero]
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by omega, by omega, h₃⟩
  have hdown :
      (((centredDiamondPolygon seed n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n))).2 ≤ seed.2 ∧
        seed.2 < ((centredDiamondPolygon seed n hn).vert j).2 ∧
        Pick.crossZ ((centredDiamondPolygon seed n hn).vert j - seed)
          ((centredDiamondPolygon seed n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) - seed) < 0) ↔
      (((diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n))).2 ≤ (0 : Lattice).2 ∧
        (0 : Lattice).2 < ((diamondPolygon n hn).vert j).2 ∧
        Pick.crossZ ((diamondPolygon n hn).vert j - 0)
          ((diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) - 0) < 0) := by
    change (((seed + (diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n))).2 ≤ seed.2 ∧
      seed.2 < (seed + (diamondPolygon n hn).vert j).2 ∧
      Pick.crossZ (seed + (diamondPolygon n hn).vert j - seed)
        (seed + (diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) - seed) < 0) ↔ _)
    simp only [hsub, Prod.snd_add, Prod.snd_zero, sub_zero]
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by omega, by omega, h₃⟩
  simp only [hup, hdown]

lemma centredDiamondPolygon_winding_add (seed q : Lattice) {n : ℕ} (hn : n ≠ 0) :
    (centredDiamondPolygon seed n hn).winding (Pick.toReal (seed + q)) =
      (diamondPolygon n hn).winding (Pick.toReal q) := by
  rw [Pick.winding_toReal_eq, Pick.winding_toReal_eq]
  apply Finset.sum_congr rfl
  intro j _
  have hsub (z : Lattice) : seed + z - (seed + q) = z - q := by abel
  have hup :
      (((centredDiamondPolygon seed n hn).vert j).2 ≤ (seed + q).2 ∧
        (seed + q).2 < ((centredDiamondPolygon seed n hn).vert
          ((j + 1 : ZMod (diamondPolygon n hn).n))).2 ∧
        0 < Pick.crossZ ((centredDiamondPolygon seed n hn).vert j - (seed + q))
          ((centredDiamondPolygon seed n hn).vert
            ((j + 1 : ZMod (diamondPolygon n hn).n)) - (seed + q))) ↔
      (((diamondPolygon n hn).vert j).2 ≤ q.2 ∧
        q.2 < ((diamondPolygon n hn).vert
          ((j + 1 : ZMod (diamondPolygon n hn).n))).2 ∧
        0 < Pick.crossZ ((diamondPolygon n hn).vert j - q)
          ((diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) - q)) := by
    change (((seed + (diamondPolygon n hn).vert j).2 ≤ (seed + q).2 ∧
      (seed + q).2 < (seed + (diamondPolygon n hn).vert
        ((j + 1 : ZMod (diamondPolygon n hn).n))).2 ∧
      0 < Pick.crossZ (seed + (diamondPolygon n hn).vert j - (seed + q))
        (seed + (diamondPolygon n hn).vert
          ((j + 1 : ZMod (diamondPolygon n hn).n)) - (seed + q))) ↔ _)
    simp only [hsub, Prod.snd_add]
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by omega, by omega, h₃⟩
  have hdown :
      (((centredDiamondPolygon seed n hn).vert
          ((j + 1 : ZMod (diamondPolygon n hn).n))).2 ≤ (seed + q).2 ∧
        (seed + q).2 < ((centredDiamondPolygon seed n hn).vert j).2 ∧
        Pick.crossZ ((centredDiamondPolygon seed n hn).vert j - (seed + q))
          ((centredDiamondPolygon seed n hn).vert
            ((j + 1 : ZMod (diamondPolygon n hn).n)) - (seed + q)) < 0) ↔
      (((diamondPolygon n hn).vert
          ((j + 1 : ZMod (diamondPolygon n hn).n))).2 ≤ q.2 ∧
        q.2 < ((diamondPolygon n hn).vert j).2 ∧
        Pick.crossZ ((diamondPolygon n hn).vert j - q)
          ((diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) - q) < 0) := by
    change (((seed + (diamondPolygon n hn).vert
        ((j + 1 : ZMod (diamondPolygon n hn).n))).2 ≤ (seed + q).2 ∧
      (seed + q).2 < (seed + (diamondPolygon n hn).vert j).2 ∧
      Pick.crossZ (seed + (diamondPolygon n hn).vert j - (seed + q))
        (seed + (diamondPolygon n hn).vert
          ((j + 1 : ZMod (diamondPolygon n hn).n)) - (seed + q)) < 0) ↔ _)
    simp only [hsub, Prod.snd_add]
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by omega, by omega, h₃⟩
  simp only [hup, hdown]

lemma centredDiamondPolygon_cross_pos_at {seed q : Lattice} {n : ℕ} {hn : n ≠ 0}
    (hq : |q.1| + |q.2| < (n : ℤ)) (j : ZMod (diamondPolygon n hn).n) :
    0 < Pick.crossZ ((centredDiamondPolygon seed n hn).vert j - (seed + q))
      ((centredDiamondPolygon seed n hn).vert
        ((j + 1 : ZMod (diamondPolygon n hn).n)) - (seed + q)) := by
  change 0 < Pick.crossZ (seed + (diamondPolygon n hn).vert j - (seed + q))
    (seed + (diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) - (seed + q))
  have hsub (z : Lattice) : seed + z - (seed + q) = z - q := by abel
  simp only [hsub]
  exact diamondPolygon_cross_pos_at hq j

lemma centredDiamondPolygon_cross_pos {seed : Lattice} {n : ℕ} {hn : n ≠ 0}
    (j : ZMod (diamondPolygon n hn).n) :
    0 < Pick.crossZ ((centredDiamondPolygon seed n hn).vert j - seed)
      ((centredDiamondPolygon seed n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) - seed) := by
  change 0 < Pick.crossZ (seed + (diamondPolygon n hn).vert j - seed)
    (seed + (diamondPolygon n hn).vert ((j + 1 : ZMod (diamondPolygon n hn).n)) - seed)
  have hsub (z : Lattice) : seed + z - seed = z := by abel
  simp only [hsub]
  simpa only [sub_zero] using diamondPolygon_cross_pos j

lemma seed_not_mem_centredDiamondPolygon_boundary {seed : Lattice} {n : ℕ} {hn : n ≠ 0} :
    Pick.toReal seed ∉ (centredDiamondPolygon seed n hn).boundary :=
  Pick.not_mem_boundary_of_crossZ_ne _ _ (fun j => (centredDiamondPolygon_cross_pos j).ne')

lemma centredDiamondPolygon_eq_signedCircuitPolygon (seed : Lattice) {n : ℕ}
    (hn : n ≠ 0) (hlen : 5 ≤ (centredDiamond seed n).length) :
    centredDiamondPolygon seed n hn = signedCircuitPolygon (centredDiamond seed n) hlen := by
  have hdrop : (diamond n).dropLast.length = 4 * n := by
    rw [List.length_dropLast, diamond_length]
    omega
  have hN : (diamond n).dropLast.length = (centredDiamond seed n).dropLast.length := by
    unfold centredDiamond
    rw [map_dropLast, List.length_map]
  unfold centredDiamondPolygon diamondPolygon signedCircuitPolygon closedListPolygon
  generalize_proofs
  let _ : NeZero ((diamond n).dropLast.length) := ⟨by omega⟩
  congr 1
  · exact proof_irrel_heq _ _
  · apply Function.hfunext (congrArg ZMod hN)
    intro i i' hii
    apply heq_of_eq
    have hval : i.val = i'.val := by
      let hsig : (⟨(diamond n).dropLast.length, i⟩ : Σ k, ZMod k) =
          ⟨(centredDiamond seed n).dropLast.length, i'⟩ :=
        Sigma.ext hN hii
      exact congrArg (fun p : Σ k, ZMod k => p.2.val) hsig
    let _ : NeZero ((centredDiamond seed n).dropLast.length) := ⟨by rw [← hN]; omega⟩
    have hb : i'.val < 4 * n := by
      have hlt := i'.val_lt
      change i'.val < (centredDiamond seed n).dropLast.length at hlt
      omega
    have hd : (diamond n)[i'.val]'(by rw [diamond_length]; omega) = diamondVertex n i'.val := by
      rw [← List.getElem_dropLast]
      exact getElem_diamond_dropLast hb
    change seed + diamondVertex n i.val = _
    rw [List.get_eq_getElem]
    simp only [List.getElem_dropLast, centredDiamond, List.getElem_map]
    calc
      seed + diamondVertex n i.val = seed + diamondVertex n i'.val :=
        congrArg (seed + ·) (congrArg (diamondVertex n) hval)
      _ = seed + (diamond n)[i'.val]'(by rw [diamond_length]; omega) :=
        congrArg (seed + ·) hd.symm


lemma signedAgreementCircuit_of_observationShape_zeroEven {γ : List Lattice}
    (hshape : ObservationCircuitShape γ) :
    SignedAgreementCircuit (zeroEvenHeight 0 true) 1 γ := by
  refine ⟨?_, hshape.2.2.1, hshape.2.2.2.1, hshape.2.2.2.2⟩
  refine ⟨?_, ?_⟩
  · rw [List.forall_iff_forall_mem]
    intro z hz
    have he := List.forall_iff_forall_mem.mp hshape.1 z hz
    exact ⟨he, evenSpin_zeroEvenHeight_of_even true he⟩
  · exact hshape.2.1.imp (fun u v huv =>
      ⟨huv.1, huv.2, (evenSpin_zeroEvenHeight_of_even true huv.2).trans
        (evenSpin_zeroEvenHeight_of_even true (evenFace_of_diagonal huv.1 huv.2)).symm⟩)

lemma seed_add_mem_boundedComplementInterior (seed q : Lattice)
    (hseed : EvenFace seed) {n : ℕ} (hn : n ≠ 0) (hneven : Even n)
    (hq0 : q.2 = 0) (hq : |q.1| + |q.2| < (n : ℤ)) :
    Pick.toReal (seed + q) ∈ boundedComplementInterior
      (signedCircuitPolygon (centredDiamond seed n) (by
        rw [centredDiamond_length]
        omega)) := by
  let hlen : 5 ≤ (centredDiamond seed n).length := by rw [centredDiamond_length]; omega
  have hC := signedAgreementCircuit_of_observationShape_zeroEven
    (centredDiamond_observationShape hseed hn hneven)
  have hS : (signedCircuitPolygon (centredDiamond seed n) hlen).IsSimple :=
    agreementCircuitPolygon_isSimple hC
  apply (mem_boundedComplementInterior_iff_winding _ hS _).mpr
  rw [← centredDiamondPolygon_eq_signedCircuitPolygon seed hn hlen]
  refine ⟨?_, ?_⟩
  · exact Pick.not_mem_boundary_of_crossZ_ne _ _
      (fun j => (centredDiamondPolygon_cross_pos_at hq j).ne')
  · rw [centredDiamondPolygon_winding_add, diamondPolygon_winding_at hq0 hq]
    norm_num

lemma centredDiamond_mem_boundedComplementInterior (seed : Lattice)
    (hseed : EvenFace seed) {n : ℕ} (hn : n ≠ 0) (hneven : Even n) :
    Pick.toReal seed ∈ boundedComplementInterior
      (signedCircuitPolygon (centredDiamond seed n) (by
        rw [centredDiamond_length]
        omega)) := by
  let hlen : 5 ≤ (centredDiamond seed n).length := by rw [centredDiamond_length]; omega
  have hC := signedAgreementCircuit_of_observationShape_zeroEven
    (centredDiamond_observationShape hseed hn hneven)
  have hS : (signedCircuitPolygon (centredDiamond seed n) hlen).IsSimple :=
    agreementCircuitPolygon_isSimple hC
  apply (mem_boundedComplementInterior_iff_winding _ hS _).mpr
  rw [← centredDiamondPolygon_eq_signedCircuitPolygon seed hn hlen]
  refine ⟨?_, ?_⟩
  · exact seed_not_mem_centredDiamondPolygon_boundary
  · rw [centredDiamondPolygon_winding_seed, diamondPolygon_winding_zero]
    norm_num

lemma fixed_centredDiamond_mem_negativeCircuitPreimage {L : ℕ} [NeZero L]
    {D : PolarDomain L} {seed : Lattice} {r : ℕ} {a : ZeroWindingState L}
    (hseed : EvenFace seed) (hr : 4 ≤ r)
    (hsupp : ∀ w ∈ centredDiamond seed (2 * r), D.Inside w)
    (hopen : OpenObservationCircuit (signedObservation a).1.1 (signedObservation a).2.2
      false (centredDiamond seed (2 * r))) :
    a ∈ negativeCircuitPreimage D seed r (2 * r) := by
  have hn : 2 * r ≠ 0 := by omega
  have he : Even (2 * r) := ⟨r, by omega⟩
  have hlen : 5 ≤ (centredDiamond seed (2 * r)).length := by
    rw [centredDiamond_length]
    omega
  change signedObservation a ∈ negativeOpenSurroundingCircuitEvent D seed r (2 * r)
  refine ⟨centredDiamond seed (2 * r), hlen, hopen,
    centredDiamond_circuitInAnnulus seed r, ?_, ?_⟩
  · exact centredDiamond_mem_boundedComplementInterior seed hseed hn he
  · exact GeometricPartialCircuit.interiorObservationCircuitSupport_iff_inside.mpr hsupp

/-- A scale-only bound on the number of non-closing vertices. -/
def smallScaleBudget (N : ℕ) : ℕ := 8 * N

lemma centredDiamond_length_sub_one_le_smallScaleBudget {seed : Lattice} {r N : ℕ}
    (hr : r ≤ N) :
    (centredDiamond seed (2 * r)).length - 1 ≤ smallScaleBudget N := by
  simp only [smallScaleBudget, centredDiamond_length]
  omega

lemma latticeRadius_add_le (a b : Lattice) :
    latticeRadius 0 (a + b) ≤ latticeRadius 0 a + latticeRadius 0 b := by
  simp only [mem_zero_latticeRadius, Prod.fst_add, Prod.snd_add]
  apply max_le
  · exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))

lemma latticeRadius_sub_le_add (a b : Lattice) :
    latticeRadius 0 (a - b) ≤ latticeRadius 0 a + latticeRadius 0 b := by
  simpa [sub_eq_add_neg, latticeRadius, Int.natAbs_neg] using latticeRadius_add_le a (-b)

lemma latticeRadius_shift (c q w : Lattice) :
    latticeRadius (c + q) (c + w) = latticeRadius 0 (w - q) := by
  simp only [latticeRadius, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub]
  rw [show c.1 + w.1 - (c.1 + q.1) = w.1 - q.1 by abel,
    show c.2 + w.2 - (c.2 + q.2) = w.2 - q.2 by abel]
  simp

noncomputable local instance smallScalePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- The closest even centre on the horizontal line through `seed`. -/
noncomputable def nearbyEvenCentre (seed : Lattice) : Lattice :=
  if EvenFace seed then seed else seed + (1, 0)

/-- The displacement from that centre back to the original seed. -/
noncomputable def nearbyOffset (seed : Lattice) : Lattice :=
  if EvenFace seed then 0 else (-1, 0)

lemma nearbyEvenCentre_add_offset (seed : Lattice) :
    nearbyEvenCentre seed + nearbyOffset seed = seed := by
  by_cases h : EvenFace seed
  · simp [nearbyEvenCentre, nearbyOffset, h]
  · simp [nearbyEvenCentre, nearbyOffset, h]
    abel

lemma evenFace_nearbyEvenCentre (seed : Lattice) : EvenFace (nearbyEvenCentre seed) := by
  by_cases h : EvenFace seed
  · rw [nearbyEvenCentre, if_pos h]
    exact h
  · have hodd : OddFace seed := by
      rcases evenFace_or_oddFace seed with he | ho
      · exact (h he).elim
      · exact ho
    rw [nearbyEvenCentre, if_neg h]
    rcases hodd with ⟨k, hk⟩
    exact ⟨k + 1, by dsimp [OddFace]; omega⟩

lemma nearbyOffset_zero_second (seed : Lattice) : (nearbyOffset seed).2 = 0 := by
  by_cases h : EvenFace seed <;> simp [nearbyOffset, h]

lemma nearbyOffset_radius_le_one (seed : Lattice) : latticeRadius 0 (nearbyOffset seed) ≤ 1 := by
  by_cases h : EvenFace seed <;> simp [nearbyOffset, h, latticeRadius]

/-- The scale of the uniform witness, enlarged once near odd centres. -/
def smallScaleRadius (r : ℕ) : ℕ := 2 * (r + 1)

/-- Its uniform outer annulus radius. -/
def smallScaleOuter (r : ℕ) : ℕ := 2 * r + 3

/-- The canonical centre-surrounding witness at every lattice centre. -/
noncomputable def smallScaleCircuit (seed : Lattice) (r : ℕ) : List Lattice :=
  centredDiamond (nearbyEvenCentre seed) (smallScaleRadius r)

lemma smallScaleCircuit_observationShape (seed : Lattice) {r : ℕ} (_hr : 4 ≤ r) :
    ObservationCircuitShape (smallScaleCircuit seed r) := by
  apply centredDiamond_observationShape (evenFace_nearbyEvenCentre seed)
  · simp [smallScaleRadius]
  · exact ⟨r + 1, by simp [smallScaleRadius]; omega⟩

lemma smallScaleCircuit_mem_boundedComplementInterior (seed : Lattice) {r : ℕ} (hr : 4 ≤ r) :
    Pick.toReal seed ∈ boundedComplementInterior
      (signedCircuitPolygon (smallScaleCircuit seed r) (by
        rw [smallScaleCircuit, centredDiamond_length]
        simp only [smallScaleRadius]
        omega)) := by
  have hn : smallScaleRadius r ≠ 0 := by simp [smallScaleRadius]
  have he : Even (smallScaleRadius r) := ⟨r + 1, by simp [smallScaleRadius]; omega⟩
  have hq : |(nearbyOffset seed).1| + |(nearbyOffset seed).2| <
      (smallScaleRadius r : ℤ) := by
    rw [nearbyOffset_zero_second]
    by_cases h : EvenFace seed
    · simp [nearbyOffset, h, smallScaleRadius]
    · simp [nearbyOffset, h, smallScaleRadius]
      omega
  have H := seed_add_mem_boundedComplementInterior (nearbyEvenCentre seed) (nearbyOffset seed)
    (evenFace_nearbyEvenCentre seed) hn he (nearbyOffset_zero_second seed) hq
  rw [nearbyEvenCentre_add_offset] at H
  exact H

lemma smallScaleCircuit_circuitInAnnulus (seed : Lattice) {r : ℕ} (_hr : 4 ≤ r) :
    CircuitInAnnulus seed r (smallScaleOuter r) (smallScaleCircuit seed r) := by
  let c := nearbyEvenCentre seed
  let q := nearbyOffset seed
  have hcq : c + q = seed := nearbyEvenCentre_add_offset seed
  rw [CircuitInAnnulus, List.forall_iff_forall_mem]
  intro z hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  change (c + w ∈ centeredFaceBox seed (smallScaleOuter r)) ∧ r ≤ latticeRadius seed (c + w)
  rw [← hcq, latticeRadius_shift]
  have hupw := latticeRadius_le hw
  have hloww := two_mul_latticeRadius_ge hw
  have hup := latticeRadius_sub_le_add w q
  have hlow := latticeRadius_add_le (w - q) q
  rw [sub_add_cancel] at hlow
  have hq : latticeRadius 0 q ≤ 1 := nearbyOffset_radius_le_one seed
  have houter : latticeRadius 0 (w - q) ≤ smallScaleOuter r := by
    simp only [smallScaleOuter, smallScaleRadius] at hupw ⊢
    omega
  have houter' : latticeRadius (c + q) (c + w) ≤ smallScaleOuter r := by
    rw [latticeRadius_shift]
    exact houter
  refine ⟨mem_centeredFaceBox_of_latticeRadius_le houter', ?_⟩
  simp only [smallScaleRadius] at hloww
  omega

lemma smallScaleCircuit_length_sub_one_le {seed : Lattice} {r N : ℕ} (hr : r ≤ N) :
    (smallScaleCircuit seed r).length - 1 ≤ 8 * (N + 1) := by
  simp only [smallScaleCircuit, centredDiamond_length, smallScaleRadius]
  omega

lemma fixed_smallScaleCircuit_mem_negativeCircuitPreimage {L : ℕ} [NeZero L]
    {D : PolarDomain L} {seed : Lattice} {r : ℕ} {a : ZeroWindingState L}
    (hr : 4 ≤ r) (hsupp : ∀ w ∈ smallScaleCircuit seed r, D.Inside w)
    (hopen : OpenObservationCircuit (signedObservation a).1.1 (signedObservation a).2.2
      false (smallScaleCircuit seed r)) :
    a ∈ negativeCircuitPreimage D seed r (smallScaleOuter r) := by
  have hlen : 5 ≤ (smallScaleCircuit seed r).length := by
    rw [smallScaleCircuit, centredDiamond_length]
    simp only [smallScaleRadius]
    omega
  change signedObservation a ∈ negativeOpenSurroundingCircuitEvent D seed r (smallScaleOuter r)
  refine ⟨smallScaleCircuit seed r, hlen, hopen,
    smallScaleCircuit_circuitInAnnulus seed hr, ?_, ?_⟩
  · exact smallScaleCircuit_mem_boundedComplementInterior seed hr
  · exact GeometricPartialCircuit.interiorObservationCircuitSupport_iff_inside.mpr hsupp

end SquareIce.TorusLimit.DKKLMAuxiliary.SmallScaleWitnesses
