import SquareIce.Probability.RaySpinkaRepeatedOuterLoss
import SquareIce.Probability.RaySpinkaSimpleDiagonalGeometry
import SquareIce.Probability.RaySpinkaRawSimpleCover

set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# A raw eligible child need not have a source-simple cover

Ray--Spinka uses simple `×`-loops for the essential children
(`3color_bernoulli.tex`, Section 4.1, lines 530 and 556--565).  The raw
`LoopGeometry` interface records only graph separation and exact constant
height.  This module proves the precise discrepancy, rather than repairing it
by a stipulated canonicalization.

The countermodel is a full-plane unit-step height with a source-simple
radius-ten zero parent and two disconnected level-two radius-two islands at
centres `0` and `(6,0)`.  `nearGeometry` is a source-simple eligible child.
The disconnected union is a raw eligible child whose fill contains the remote
centre.  No source-simple eligible child covers that raw fill: nonnegativity
excludes level `-2`, the exact level-set computation forces every simple
candidate onto one island, and the two cardinal-separation fill bounds give
respectively a contradiction at the remote centre or at the target `0`.

All separation arguments use the repository's nearest-neighbour paths and are
re-elaborated here.  DCHLRR 1911.00092v2, printed pages 7--8, was reviewed for
consistency; no arc-completion or RSW assertion is used or made.
-/

open scoped BigOperators
namespace SquareIce.RaySpinka.RawSimpleCoverObstruction
open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.RawSimpleCover
open SquareIce.RaySpinka.InitialLoopPosterior
open LoopGeometry
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private lemma abs_eq_one_of_bounds_of_odd {d : ℤ}
    (hb : |d| ≤ 1) (ho : d % 2 = 1) : |d| = 1 := by
  have h := (abs_le).mp hb
  have hd : d = 1 ∨ d = -1 := by omega
  rcases hd with rfl | rfl <;> norm_num

private lemma minmax_abs_eq_one {op : ℤ → ℤ → ℤ}
    (hop : op = min ∨ op = max)
    {f g : ℤ × ℤ → ℤ}
    (hf : IsHeight f) (hg : IsHeight g)
    (hmf : ∀ z, f z % 2 = height01 z % 2)
    (hmg : ∀ z, g z % 2 = height01 z % 2)
    {z w : ℤ × ℤ} (hzw : ColoringAdjacent z w) :
    |op (f z) (g z) - op (f w) (g w)| = 1 := by
  have hf' := (isHeight_iff_adjacent f).mp hf z w hzw
  have hg' := (isHeight_iff_adjacent g).mp hg z w hzw
  have hfp := hmf z
  have hfq := hmf w
  have hgp := hmg z
  have hgq := hmg w
  have hp := evenVertex_iff_not_of_adjacent hzw
  have hpo : ∀ a b : ℤ, a % 2 = height01 z % 2 →
      b % 2 = height01 w % 2 → (a - b) % 2 = 1 := by
    intro a b ha hb
    by_cases hz : EvenVertex z
    · have hw : ¬ EvenVertex w := hp.mp hz
      simp [height01, hz, hw] at ha hb
      omega
    · have hw : EvenVertex w := by
        by_contra hn
        exact hz (hp.mpr hn)
      simp [height01, hz, hw] at ha hb
      omega
  have hfl := (abs_le).mp hf'.le
  have hgl := (abs_le).mp hg'.le
  have hfl' := (abs_le).mp hf'.le
  have hgl' := (abs_le).mp hg'.le
  rcases hop with rfl | rfl <;>
    simp only [min_def, max_def] <;>
    split <;> split <;>
    apply abs_eq_one_of_bounds_of_odd <;>
    first
      | exact hf'.le
      | exact hg'.le
      | (rw [abs_le]; constructor <;> omega)
      | exact hpo _ _ (by assumption) (by assumption)

private lemma isHeight_min_of_modEq {f g : ℤ × ℤ → ℤ}
    (hf : IsHeight f) (hg : IsHeight g)
    (hmf : ∀ z, f z % 2 = height01 z % 2)
    (hmg : ∀ z, g z % 2 = height01 z % 2) :
    IsHeight (fun z => min (f z) (g z)) := by
  rw [isHeight_iff_adjacent]
  intro z w hzw
  exact minmax_abs_eq_one (Or.inl rfl) hf hg hmf hmg hzw

private lemma isHeight_max_of_modEq {f g : ℤ × ℤ → ℤ}
    (hf : IsHeight f) (hg : IsHeight g)
    (hmf : ∀ z, f z % 2 = height01 z % 2)
    (hmg : ∀ z, g z % 2 = height01 z % 2) :
    IsHeight (fun z => max (f z) (g z)) := by
  rw [isHeight_iff_adjacent]
  intro z w hzw
  exact minmax_abs_eq_one (Or.inr rfl) hf hg hmf hmg hzw

private lemma min_modEq {f g : ℤ × ℤ → ℤ}
    (hmf : ∀ z, f z % 2 = height01 z % 2)
    (hmg : ∀ z, g z % 2 = height01 z % 2) (z) :
    min (f z) (g z) % 2 = height01 z % 2 := by
  simp only [min_def]
  split
  · exact hmf z
  · exact hmg z

private lemma max_modEq {f g : ℤ × ℤ → ℤ}
    (hmf : ∀ z, f z % 2 = height01 z % 2)
    (hmg : ∀ z, g z % 2 = height01 z % 2) (z) :
    max (f z) (g z) % 2 = height01 z % 2 := by
  simp only [max_def]
  split
  · exact hmg z
  · exact hmf z

private lemma height01_modEq (z : ℤ × ℤ) : height01 z % 2 = height01 z % 2 := rfl

private lemma natAbs_modEq (x : ℤ) : (x.natAbs : ℤ) % 2 = x % 2 := by
  by_cases hx : 0 ≤ x
  · rw [Int.natAbs_of_nonneg hx]
  · have hx' : 0 ≤ -x := by omega
    have hn : ((-x).natAbs : ℤ) = -x := Int.natAbs_of_nonneg hx'
    rw [← Int.natAbs_neg x]
    change ((-x).natAbs : ℤ) % 2 = x % 2
    rw [hn]
    omega

private lemma repeatedCone_modEq {R : ℕ} (hR : (R : ℤ) % 2 = 0) (z) :
    repeatedConeHeight R z % 2 = height01 z % 2 := by
  rw [repeatedConeHeight]
  have hx := natAbs_modEq z.1
  have hy := natAbs_modEq z.2
  by_cases hz : EvenVertex z
  · simp only [height01, if_pos hz]
    rcases hz with ⟨r, hr⟩
    simp at *
    omega
  · have he : ¬ Even (z.1 + z.2) := hz
    simp only [height01, if_neg hz]
    have hr : (z.1 + z.2) % 2 = 1 := by
      rw [Int.not_even_iff_odd] at he
      exact Int.odd_iff.mp he
    omega

def shiftedCone (R : ℕ) (c z : ℤ × ℤ) : ℤ :=
  repeatedConeHeight R (z - c)

lemma shiftedCone_isHeight (R : ℕ) (c : ℤ × ℤ) : IsHeight (shiftedCone R c) := by
  intro z
  constructor
  · simp only [shiftedCone, repeatedConeHeight, east, Int.natCast_natAbs]
    change |(R : ℤ) - |z.1 + 1 - c.1| - |z.2 - c.2| -
      ((R : ℤ) - |z.1 - c.1| - |z.2 - c.2|)| = 1
    have heq : (R : ℤ) - |z.1 + 1 - c.1| - |z.2 - c.2| -
        ((R : ℤ) - |z.1 - c.1| - |z.2 - c.2|) =
        -(|z.1 - c.1 + 1| - |z.1 - c.1|) := by ring_nf
    rw [heq, abs_neg]
    exact abs_abs_add_one_sub (z.1 - c.1)
  · simp only [shiftedCone, repeatedConeHeight, north, Int.natCast_natAbs]
    change |(R : ℤ) - |z.1 - c.1| - |z.2 + 1 - c.2| -
      ((R : ℤ) - |z.1 - c.1| - |z.2 - c.2|)| = 1
    have heq : (R : ℤ) - |z.1 - c.1| - |z.2 + 1 - c.2| -
        ((R : ℤ) - |z.1 - c.1| - |z.2 - c.2|) =
        -(|z.2 - c.2 + 1| - |z.2 - c.2|) := by ring_nf
    rw [heq, abs_neg]
    exact abs_abs_add_one_sub (z.2 - c.2)

private lemma evenVertex_sub_iff {z c : ℤ × ℤ} (hc : EvenVertex c) :
    EvenVertex (z - c) ↔ EvenVertex z := by
  change Even (c.1 + c.2) at hc
  constructor
  · intro h
    change Even (z.1 - c.1 + (z.2 - c.2)) at h
    change Even (z.1 + z.2)
    rw [show z.1 - c.1 + (z.2 - c.2) =
      (z.1 + z.2) - (c.1 + c.2) by omega] at h
    simpa only [sub_add_cancel] using h.add hc
  · intro h
    change Even (z.1 - c.1 + (z.2 - c.2))
    change Even (z.1 + z.2) at h
    rw [show z.1 - c.1 + (z.2 - c.2) =
      (z.1 + z.2) - (c.1 + c.2) by omega]
    exact h.sub hc

lemma shiftedCone_modEq {R : ℕ} (hR : (R : ℤ) % 2 = 0) {c : ℤ × ℤ}
    (hc : EvenVertex c) (z) : shiftedCone R c z % 2 = height01 z % 2 := by
  have h := repeatedCone_modEq hR (z - c)
  have hp : height01 (z - c) = height01 z := by
    simp only [height01, (evenVertex_sub_iff hc)]
  exact h.trans (congrArg (· % 2) hp)


/-- The center of the remote island; its parity is even. -/
def remoteCenter : ℤ × ℤ := (6, 0)

lemma evenVertex_remoteCenter : EvenVertex remoteCenter := by norm_num [remoteCenter, EvenVertex, Int.even_iff]

/-- A zero/one clipping of the broad radius-ten cone. -/
def islandBase (z : ℤ × ℤ) : ℤ :=
  min (repeatedConeHeight 10 z) (height01 z)

/-- The full-plane unit-step height used below: a flat zero plateau with two
radius-four cones, centered at zero and `(6,0)`. -/
def twoIslandHeight (z : ℤ × ℤ) : ℤ :=
  max (islandBase z) (max (shiftedCone 4 0 z) (shiftedCone 4 remoteCenter z))

lemma islandBase_isHeight : IsHeight islandBase := by
  exact isHeight_min_of_modEq (repeatedConeHeight_isHeight 10) height01_isHeight
    (repeatedCone_modEq (by norm_num)) height01_modEq

lemma islandBase_modEq (z) : islandBase z % 2 = height01 z % 2 :=
  min_modEq (repeatedCone_modEq (by norm_num)) height01_modEq z

lemma twoIslandHeight_isHeight : IsHeight twoIslandHeight := by
  apply isHeight_max_of_modEq islandBase_isHeight
  · apply isHeight_max_of_modEq (shiftedCone_isHeight 4 0)
      (shiftedCone_isHeight 4 remoteCenter)
    · exact shiftedCone_modEq (by norm_num) (by norm_num [EvenVertex, Int.even_iff])
    · exact shiftedCone_modEq (by norm_num) evenVertex_remoteCenter
  · exact islandBase_modEq
  · apply max_modEq (shiftedCone_modEq (by norm_num) (by norm_num [EvenVertex, Int.even_iff]))
      (shiftedCone_modEq (by norm_num) evenVertex_remoteCenter)

lemma islandBase_le_one (z) : islandBase z ≤ 1 := by
  unfold islandBase
  exact (min_le_right _ _).trans (by simp [height01]; split <;> norm_num)

lemma zero_le_twoIslandHeight_of_mem_diamond {z : ℤ × ℤ}
    (hz : z ∈ diamond 10) : 0 ≤ twoIslandHeight z := by
  have hr := mem_diamond_iff_latticeRadius.mp hz
  have hc : 0 ≤ repeatedConeHeight 10 z := by
    rw [repeatedConeHeight_eq]
    omega
  have hp : 0 ≤ height01 z := by simp [height01]; split <;> norm_num
  have hb : 0 ≤ islandBase z := le_min hc hp
  exact hb.trans (le_max_left _ _)


lemma latticeRadius_add_le (a b : ℤ × ℤ) :
    latticeRadius (a + b) ≤ latticeRadius a + latticeRadius b := by
  have hx := Int.natAbs_add_le a.1 b.1
  have hy := Int.natAbs_add_le a.2 b.2
  simp only [latticeRadius, Prod.fst_add, Prod.snd_add]
  omega

lemma latticeRadius_neg (a : ℤ × ℤ) : latticeRadius (-a) = latticeRadius a := by
  change (-a.1).natAbs + (-a.2).natAbs = a.1.natAbs + a.2.natAbs
  rw [Int.natAbs_neg, Int.natAbs_neg]

lemma latticeRadius_le_sub_add (z c : ℤ × ℤ) :
    latticeRadius z ≤ latticeRadius (z - c) + latticeRadius c := by
  have h := latticeRadius_add_le (z - c) c
  rw [show z - c + c = z by abel] at h
  exact h

lemma latticeRadius_center_le (z c : ℤ × ℤ) :
    latticeRadius c ≤ latticeRadius (z - c) + latticeRadius z := by
  have h := latticeRadius_add_le (c - z) z
  rw [show c - z + z = c by abel] at h
  have hn : latticeRadius (c - z) = latticeRadius (z - c) := by
    rw [show c - z = -(z - c) by abel, latticeRadius_neg]
  omega

lemma latticeRadius_remoteCenter : latticeRadius remoteCenter = 6 := by
  norm_num [remoteCenter, latticeRadius]

lemma shiftedCone_eq (R : ℕ) (c z : ℤ × ℤ) :
    shiftedCone R c z = (R : ℤ) - (latticeRadius (z - c) : ℤ) := by
  exact repeatedConeHeight_eq R (z - c)

lemma twoIslandHeight_eq_zero_of_radius_ten {z : ℤ × ℤ}
    (hr : latticeRadius z = 10) : twoIslandHeight z = 0 := by
  have he : EvenVertex z := by
    rw [EvenVertex, Int.even_iff]
    have hx := natAbs_modEq z.1
    have hy := natAbs_modEq z.2
    have hrZ : (z.1.natAbs : ℤ) + (z.2.natAbs : ℤ) = 10 := by exact_mod_cast hr
    omega
  have hc : repeatedConeHeight 10 z = 0 := by
    rw [repeatedConeHeight_eq, hr]
    norm_num
  have hp : height01 z = 0 := by simp [height01, he]
  have hb : islandBase z = 0 := by simp [islandBase, hc, hp]
  have hn : shiftedCone 4 0 z = -6 := by
    rw [shiftedCone_eq]
    simp only [sub_zero, hr]
    norm_num
  have hr4 : 4 ≤ latticeRadius (z - remoteCenter) := by
    have ht := latticeRadius_le_sub_add z remoteCenter
    rw [hr, latticeRadius_remoteCenter] at ht
    omega
  have hf : shiftedCone 4 remoteCenter z ≤ 0 := by
    rw [shiftedCone_eq]
    have : (4 : ℤ) ≤ (latticeRadius (z - remoteCenter) : ℤ) := by exact_mod_cast hr4
    omega
  have hm : max (-6 : ℤ) (shiftedCone 4 remoteCenter z) ≤ 0 := max_le (by norm_num) hf
  rw [twoIslandHeight, hb, hn, max_eq_left hm]


lemma evenVertex_of_latticeRadius_ten {z : ℤ × ℤ}
    (hr : latticeRadius z = 10) : EvenVertex z := by
  rw [EvenVertex, Int.even_iff]
  have hx := natAbs_modEq z.1
  have hy := natAbs_modEq z.2
  have hrZ : (z.1.natAbs : ℤ) + (z.2.natAbs : ℤ) = 10 := by exact_mod_cast hr
  omega

/-- The exact translated radius-two boundary at the remote center. -/
def remoteCircuit : List (ℤ × ℤ) :=
  diamondCircuit.map (fun z => z + remoteCenter)

lemma mem_remoteCircuit_iff {z : ℤ × ℤ} :
    z ∈ remoteCircuit ↔ latticeRadius (z - remoteCenter) = 2 := by
  constructor
  · intro hz
    rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
    have he : a + remoteCenter - remoteCenter = a := by abel
    rw [he]
    exact mem_diamondCircuit_iff_latticeRadius.mp ha
  · intro hz
    apply List.mem_map.mpr
    refine ⟨z - remoteCenter, mem_diamondCircuit_iff_latticeRadius.mpr hz, ?_⟩
    abel

lemma twoIslandHeight_eq_two_of_mem_diamondCircuit {z : ℤ × ℤ}
    (hz : z ∈ diamondCircuit) : twoIslandHeight z = 2 := by
  have hr := mem_diamondCircuit_iff_latticeRadius.mp hz
  have hn : shiftedCone 4 0 z = 2 := by rw [shiftedCone_eq]; simp [hr]
  have hr4 : 4 ≤ latticeRadius (z - remoteCenter) := by
    have ht := latticeRadius_center_le z remoteCenter
    rw [latticeRadius_remoteCenter, hr] at ht
    omega
  have hf : shiftedCone 4 remoteCenter z ≤ 0 := by
    rw [shiftedCone_eq]
    have : (4 : ℤ) ≤ (latticeRadius (z - remoteCenter) : ℤ) := by exact_mod_cast hr4
    omega
  have hb := islandBase_le_one z
  have hm : max (2 : ℤ) (shiftedCone 4 remoteCenter z) = 2 := max_eq_left (by omega)
  rw [twoIslandHeight, hn, hm, max_eq_right (by omega : islandBase z ≤ 2)]

lemma twoIslandHeight_eq_two_of_mem_remoteCircuit {z : ℤ × ℤ}
    (hz : z ∈ remoteCircuit) : twoIslandHeight z = 2 := by
  have hr := mem_remoteCircuit_iff.mp hz
  have hf : shiftedCone 4 remoteCenter z = 2 := by rw [shiftedCone_eq, hr]; norm_num
  have hr4 : 4 ≤ latticeRadius z := by
    have ht := latticeRadius_center_le z remoteCenter
    rw [latticeRadius_remoteCenter, hr] at ht
    omega
  have hn : shiftedCone 4 0 z ≤ 0 := by
    rw [shiftedCone_eq]
    simp only [sub_zero]
    have : (4 : ℤ) ≤ (latticeRadius z : ℤ) := by exact_mod_cast hr4
    omega
  have hb := islandBase_le_one z
  have hm : max (shiftedCone 4 0 z) (2 : ℤ) = 2 := max_eq_right (by omega)
  rw [twoIslandHeight, hf, hm, max_eq_right (by omega : islandBase z ≤ 2)]

lemma mem_islands_of_twoIslandHeight_eq_two {z : ℤ × ℤ}
    (hz : twoIslandHeight z = 2) : z ∈ diamondCircuit ∨ z ∈ remoteCircuit := by
  have hb := islandBase_le_one z
  unfold twoIslandHeight at hz
  by_cases hsplit : islandBase z ≤ max (shiftedCone 4 0 z) (shiftedCone 4 remoteCenter z)
  · rw [max_eq_right hsplit] at hz
    by_cases hn : shiftedCone 4 0 z ≤ shiftedCone 4 remoteCenter z
    · rw [max_eq_right hn] at hz
      right
      rw [mem_remoteCircuit_iff, shiftedCone_eq] at *
      have hr : (4 : ℤ) - (latticeRadius (z - remoteCenter) : ℤ) = 2 := hz
      have hr' : latticeRadius (z - remoteCenter) = 2 := by exact_mod_cast (by omega :
        (latticeRadius (z - remoteCenter) : ℤ) = 2)
      exact hr'
    · rw [max_eq_left (le_of_not_ge hn)] at hz
      left
      rw [shiftedCone_eq] at hz
      simp only [sub_zero] at hz
      rw [mem_diamondCircuit_iff_latticeRadius]
      have : (latticeRadius z : ℤ) = 2 := by omega
      exact_mod_cast this
  · rw [max_eq_left (le_of_not_ge hsplit)] at hz
    omega


lemma not_diagonalAdjacent_of_mem_diamondCircuit_remoteCircuit {z w : ℤ × ℤ}
    (hz : z ∈ diamondCircuit) (hw : w ∈ remoteCircuit) :
    ¬ DiagonalAdjacent z w := by
  simp only [diamondCircuit, List.mem_cons, List.not_mem_nil, or_false] at hz
  change w ∈ [(6, -2), (7, -1), (8, 0), (7, 1), (6, 2),
    (5, 1), (4, 0), (5, -1)] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [DiagonalAdjacent, Prod.ext_iff]

lemma not_diagonalAdjacent_of_mem_remoteCircuit_diamondCircuit {z w : ℤ × ℤ}
    (hz : z ∈ remoteCircuit) (hw : w ∈ diamondCircuit) :
    ¬ DiagonalAdjacent z w := by
  intro h
  apply not_diagonalAdjacent_of_mem_diamondCircuit_remoteCircuit hw hz
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl (by rw [h]; abel))
  · exact Or.inl (by rw [h]; abel)
  · exact Or.inr (Or.inr (Or.inr (by rw [h]; abel)))
  · exact Or.inr (Or.inr (Or.inl (by rw [h]; abel)))

private lemma all_diamond_of_chain {a : ℤ × ℤ} {t : List (ℤ × ℤ)}
    (hchain : (a :: t).IsChain DiagonalAdjacent) (ha : a ∈ diamondCircuit)
    (hmem : ∀ z ∈ a :: t, z ∈ diamondCircuit ∨ z ∈ remoteCircuit) :
    ∀ z ∈ a :: t, z ∈ diamondCircuit := by
  induction t generalizing a with
  | nil =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ha
      · simp at hz
  | cons b t ih =>
      have hc := List.isChain_cons_cons.mp hchain
      have hbmem := hmem b (by simp)
      have hb : b ∈ diamondCircuit := by
        rcases hbmem with hb | hb
        · exact hb
        · exact (not_diagonalAdjacent_of_mem_diamondCircuit_remoteCircuit ha hb hc.1).elim
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ha
      · exact ih hc.2 hb (fun w hw => hmem w (List.mem_cons_of_mem a hw)) z hz

private lemma all_remote_of_chain {a : ℤ × ℤ} {t : List (ℤ × ℤ)}
    (hchain : (a :: t).IsChain DiagonalAdjacent) (ha : a ∈ remoteCircuit)
    (hmem : ∀ z ∈ a :: t, z ∈ diamondCircuit ∨ z ∈ remoteCircuit) :
    ∀ z ∈ a :: t, z ∈ remoteCircuit := by
  induction t generalizing a with
  | nil =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ha
      · simp at hz
  | cons b t ih =>
      have hc := List.isChain_cons_cons.mp hchain
      have hbmem := hmem b (by simp)
      have hb : b ∈ remoteCircuit := by
        rcases hbmem with hb | hb
        · exact (not_diagonalAdjacent_of_mem_remoteCircuit_diamondCircuit ha hb hc.1).elim
        · exact hb
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ha
      · exact ih hc.2 hb (fun w hw => hmem w (List.mem_cons_of_mem a hw)) z hz

private lemma chain_subset_one_island {l : List (ℤ × ℤ)}
    (hchain : l.IsChain DiagonalAdjacent) (hne : l ≠ [])
    (hmem : ∀ z ∈ l, z ∈ diamondCircuit ∨ z ∈ remoteCircuit) :
    (∀ z ∈ l, z ∈ diamondCircuit) ∨ (∀ z ∈ l, z ∈ remoteCircuit) := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons a t =>
      have ha := hmem a (by simp)
      rcases ha with ha | ha
      · exact Or.inl (all_diamond_of_chain hchain ha hmem)
      · exact Or.inr (all_remote_of_chain hchain ha hmem)


private lemma avoidingReach_symmetric {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (p : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) w z := by
  induction p with
  | refl => exact .refl
  | tail hzw hxy ih =>
      apply Relation.ReflTransGen.head _ ih
      refine ⟨?_, hxy.2.2, hxy.2.1⟩
      rcases hxy.1 with h | h | h | h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (Or.inr h.symm))
      · exact Or.inr (Or.inr (Or.inl h.symm))

private lemma avoidingReach_of_subcircuit {C D : List (ℤ × ℤ)}
    (hDC : ∀ z ∈ C, z ∈ D) {z w : ℤ × ℤ}
    (p : Relation.ReflTransGen (AvoidingColoringStep D) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) z w := by
  induction p with
  | refl => exact .refl
  | tail hab hbc ih =>
      exact ih.tail ⟨hbc.1, fun hz => hbc.2.1 (hDC _ hz),
        fun hw => hbc.2.2 (hDC _ hw)⟩

/-- A fill bound using only cardinal separation.  An actually enclosed point
`t` in the interior controls the candidate's arbitrary exterior anchor. -/
private lemma enclosed_subset_of_boundary_control {δ : LoopGeometry 0}
    {C : List (ℤ × ℤ)} {D : Finset (ℤ × ℤ)} {t e : ℤ × ℤ}
    (ht : t ∈ δ.enclosed) (htC : t ∉ C)
    (hc : ∀ z ∈ δ.circuit, z ∈ C)
    (hCD : ∀ z ∈ C, z ∈ D)
    (hin : ∀ z, z ∈ D → z ∉ C →
      Relation.ReflTransGen (AvoidingColoringStep C) z t)
    (hout : ∀ z, z ∉ D →
      Relation.ReflTransGen (AvoidingColoringStep C) z e)
    (hexit : ∀ z ∈ C, ∃ w, w ∉ D ∧ ColoringAdjacent w z) :
    δ.enclosed ⊆ D := by
  have hno_interior_exterior : δ.exterior ∉ D ∨ δ.exterior ∈ C := by
    by_cases hec : δ.exterior ∈ C
    · exact Or.inr hec
    · apply Or.inl
      intro he
      have hp := avoidingReach_symmetric
        (avoidingReach_of_subcircuit hc (hin _ he hec))
      have htarget := (δ.separates t).mp ht
      exact (htarget.resolve_left (fun h => htC (hc _ h))) hp
  have hreach (z : ℤ × ℤ) (hzD : z ∉ D) :
      Relation.ReflTransGen (AvoidingColoringStep δ.circuit) z δ.exterior := by
    have h₁ := avoidingReach_of_subcircuit hc (hout z hzD)
    by_cases he : δ.exterior ∉ D
    · have h₂ := avoidingReach_symmetric (avoidingReach_of_subcircuit hc (hout _ he))
      exact h₁.trans h₂
    · have heD' : δ.exterior ∈ D := by simpa using he
      have hec : δ.exterior ∈ C := hno_interior_exterior.resolve_left he
      obtain ⟨w, hwD, hwadj⟩ := hexit _ hec
      have h₂ := avoidingReach_symmetric (avoidingReach_of_subcircuit hc (hout w hwD))
      have hstep : AvoidingColoringStep δ.circuit w δ.exterior := by
        refine ⟨hwadj, ?_, δ.exterior_not_circuit⟩
        intro hw
        exact hwD (hCD _ (hc w hw))
      exact (h₁.trans h₂).tail hstep
  intro z hz
  by_contra hzD
  have hn := ((δ.separates z).mp hz).resolve_left (by
    intro hzc
    exact hzD (hCD _ (hc z hzc)))
  exact hn (hreach z hzD)

private def remoteShift : ℤ × ℤ ↪ ℤ × ℤ where
  toFun z := z + remoteCenter
  inj' := by intro a b h; exact add_right_cancel h

/-- The radius-two diamond translated to the remote island. -/
def remoteDiamond : Finset (ℤ × ℤ) := (diamond 2).map remoteShift

lemma mem_remoteDiamond_iff {z : ℤ × ℤ} :
    z ∈ remoteDiamond ↔ z - remoteCenter ∈ diamond 2 := by
  constructor
  · intro hz
    rcases Finset.mem_map.mp hz with ⟨a, ha, haz⟩
    have he : a = z - remoteCenter := by
      change a + remoteCenter = z at haz
      rw [← haz]
      abel
    rwa [← he]
  · intro hz
    apply Finset.mem_map.mpr
    refine ⟨z - remoteCenter, hz, ?_⟩
    change z - remoteCenter + remoteCenter = z
    abel

lemma mem_remoteCircuit_sub_iff {z : ℤ × ℤ} :
    z ∈ remoteCircuit ↔ z - remoteCenter ∈ diamondCircuit := by
  rw [mem_remoteCircuit_iff, mem_diamondCircuit_iff_latticeRadius]

private lemma coloringAdjacent_add {z w : ℤ × ℤ}
    (h : ColoringAdjacent z w) (c : ℤ × ℤ) : ColoringAdjacent (z + c) (w + c) := by
  rcases h with h | h | h | h
  · subst w
    exact Or.inl (by apply Prod.ext <;> simp [east, add_comm, add_left_comm, add_assoc])
  · subst z
    exact Or.inr (Or.inl (by apply Prod.ext <;> simp [east, add_comm, add_left_comm, add_assoc]))
  · subst w
    exact Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [north, add_comm, add_left_comm, add_assoc])))
  · subst z
    exact Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [north, add_comm, add_left_comm, add_assoc])))

private lemma coloringAdjacent_sub {z w : ℤ × ℤ}
    (h : ColoringAdjacent z w) (c : ℤ × ℤ) : ColoringAdjacent (z - c) (w - c) := by
  have h' := coloringAdjacent_add h (-c)
  have hz : z + -c = z - c := by abel
  have hw : w + -c = w - c := by abel
  rwa [hz, hw] at h'

private lemma avoidingReach_add {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (p : Relation.ReflTransGen (AvoidingColoringStep C) z w) (c : ℤ × ℤ) :
    Relation.ReflTransGen (AvoidingColoringStep (C.map (fun x => x + c))) (z + c) (w + c) := by
  induction p with
  | refl => exact .refl
  | tail hab hbc ih =>
      apply ih.tail
      refine ⟨coloringAdjacent_add hbc.1 c, ?_, ?_⟩
      · intro hm
        rcases List.mem_map.mp hm with ⟨a, ha, he⟩
        apply hbc.2.1
        have : a = _ := add_right_cancel he
        rwa [← this]
      · intro hm
        rcases List.mem_map.mp hm with ⟨a, ha, he⟩
        apply hbc.2.2
        have : a = _ := add_right_cancel he
        rwa [← this]

private lemma avoidingReach_sub_remote {z w : ℤ × ℤ}
    (p : Relation.ReflTransGen (AvoidingColoringStep remoteCircuit) z w) :
    Relation.ReflTransGen (AvoidingColoringStep diamondCircuit)
      (z - remoteCenter) (w - remoteCenter) := by
  induction p with
  | refl => exact .refl
  | tail hab hbc ih =>
      apply ih.tail
      refine ⟨coloringAdjacent_sub hbc.1 remoteCenter, ?_, ?_⟩
      · intro hm
        exact hbc.2.1 (mem_remoteCircuit_sub_iff.mpr hm)
      · intro hm
        exact hbc.2.2 (mem_remoteCircuit_sub_iff.mpr hm)

private lemma remoteDiamond_inv {z w : ℤ × ℤ} (hz : z ∈ remoteDiamond)
    (p : Relation.ReflTransGen (AvoidingColoringStep remoteCircuit) z w) :
    w ∈ remoteDiamond := by
  apply mem_remoteDiamond_iff.mpr
  apply mem_diamond_two_of_reach_of_mem (mem_remoteDiamond_iff.mp hz)
  exact avoidingReach_sub_remote p

private lemma remote_outside_reach {z : ℤ × ℤ} (hz : z ∉ remoteDiamond) :
    Relation.ReflTransGen (AvoidingColoringStep remoteCircuit) z
      ((4, 4) + remoteCenter) := by
  have hp := reach_exterior_of_not_mem_diamond_two
    (fun h => hz (mem_remoteDiamond_iff.mpr h))
  have hp' := avoidingReach_add hp remoteCenter
  have he : z - remoteCenter + remoteCenter = z := by abel
  rw [he] at hp'
  exact hp'

private lemma remote_exit {z : ℤ × ℤ} (hz : z ∈ remoteCircuit) :
    ∃ w, w ∉ remoteDiamond ∧ ColoringAdjacent w z := by
  obtain ⟨w, hwD, hwadj⟩ := exists_adjacent_outside_diamond_two_of_mem_circuit
    (mem_remoteCircuit_sub_iff.mp hz)
  have hadj : ColoringAdjacent (w + remoteCenter) z := by
    have ha := coloringAdjacent_add hwadj remoteCenter
    have he : z - remoteCenter + remoteCenter = z := by abel
    rwa [he] at ha
  refine ⟨w + remoteCenter, ?_, hadj⟩
  · intro hm
    have hwmem : w + remoteCenter - remoteCenter ∈ diamond 2 := mem_remoteDiamond_iff.mp hm
    have he : w + remoteCenter - remoteCenter = w := by abel
    rw [he] at hwmem
    exact hwD hwmem

private lemma remote_inside_reach {z : ℤ × ℤ}
    (hz : z ∈ remoteDiamond) (hzc : z ∉ remoteCircuit) :
    Relation.ReflTransGen (AvoidingColoringStep remoteCircuit) z remoteCenter := by
  have hp := reach_origin_of_mem_diamond_two_not_circuit
    (mem_remoteDiamond_iff.mp hz) (fun hc => hzc (mem_remoteCircuit_sub_iff.mpr hc))
  have hp' := avoidingReach_add hp remoteCenter
  have he : z - remoteCenter + remoteCenter = z := by abel
  rw [he] at hp'
  simpa only [remoteCircuit, zero_add] using hp'

private lemma enclosed_subset_diamond_of_target {δ : LoopGeometry 0} :
    (∀ z ∈ δ.circuit, z ∈ diamondCircuit) → δ.enclosed ⊆ diamond 2 := by
  intro hc
  exact enclosed_subset_of_boundary_control
    (t := (0 : ℤ × ℤ)) (e := (4, 4))
    δ.target_mem (by norm_num [diamondCircuit, Prod.ext_iff]) hc
    (fun z hz => mem_circuit_of_mem_unitCross_add hz)
    (fun z hz hzc => reach_origin_of_mem_diamond_two_not_circuit hz hzc)
    (fun z hz => reach_exterior_of_not_mem_diamond_two hz)
    (fun z hz => exists_adjacent_outside_diamond_two_of_mem_circuit hz)

private lemma enclosed_subset_remoteDiamond_of_center {δ : LoopGeometry 0}
    (ht : remoteCenter ∈ δ.enclosed) :
    (∀ z ∈ δ.circuit, z ∈ remoteCircuit) → δ.enclosed ⊆ remoteDiamond := by
  intro hc
  exact enclosed_subset_of_boundary_control
    (t := remoteCenter) (e := (4, 4) + remoteCenter)
    ht (by rw [mem_remoteCircuit_sub_iff]; simp [remoteCenter, diamondCircuit, Prod.ext_iff]) hc
    (fun z hz => mem_remoteDiamond_iff.mpr
      (mem_circuit_of_mem_unitCross_add (mem_remoteCircuit_sub_iff.mp hz)))
    (fun z hz hzc => remote_inside_reach hz hzc)
    (fun z hz => remote_outside_reach hz)
    (fun z hz => remote_exit hz)


/-- The positively oriented radius-ten diamond, in closed-list convention. -/
def tenCircuit : List (ℤ × ℤ) :=
  [(0, -10), (1, -9), (2, -8), (3, -7), (4, -6), (5, -5), (6, -4), (7, -3), (8, -2), (9, -1), (10, 0), (9, 1), (8, 2), (7, 3), (6, 4), (5, 5), (4, 6), (3, 7), (2, 8), (1, 9), (0, 10), (-1, 9), (-2, 8), (-3, 7), (-4, 6), (-5, 5), (-6, 4), (-7, 3), (-8, 2), (-9, 1), (-10, 0), (-9, -1), (-8, -2), (-7, -3), (-6, -4), (-5, -5), (-4, -6), (-3, -7), (-2, -8), (-1, -9)]

def closedTenCircuit : List (ℤ × ℤ) := tenCircuit ++ [(0, -10)]

lemma mem_tenCircuit_iff {z : ℤ × ℤ} : z ∈ tenCircuit ↔ latticeRadius z = 10 := by
  constructor
  · intro hz
    simp only [tenCircuit, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [latticeRadius]
  · intro hr
    rcases z with ⟨x, y⟩
    change x.natAbs + y.natAbs = 10 at hr
    have hxl : -10 ≤ x := by omega
    have hxu : x ≤ 10 := by omega
    have hyl : -10 ≤ y := by omega
    have hyu : y ≤ 10 := by omega
    interval_cases x <;> interval_cases y <;> norm_num [tenCircuit] at *

lemma mem_closedTenCircuit_iff {z : ℤ × ℤ} :
    z ∈ closedTenCircuit ↔ latticeRadius z = 10 := by
  simp only [closedTenCircuit, List.mem_append, List.mem_singleton]
  constructor
  · rintro (hz | rfl)
    · exact mem_tenCircuit_iff.mp hz
    · norm_num [latticeRadius]
  · intro hz
    exact Or.inl (mem_tenCircuit_iff.mpr hz)

lemma mem_closedTenCircuit {z : ℤ × ℤ} :
    z ∈ closedTenCircuit ↔ z ∈ repeatedCircuit 10 := by
  rw [mem_closedTenCircuit_iff, mem_repeatedCircuit_iff]

/-- A source-simple closed radius-ten separating geometry. -/
def closedTenGeometry : LoopGeometry 0 where
  circuit := closedTenCircuit
  enclosed := diamond 10
  exterior := (11, 11)
  target_mem := (repeatedGeometry 10).target_mem
  circuit_subset := by
    intro z hz
    exact repeatedCircuit_subset_diamond (mem_closedTenCircuit.mp hz)
  exterior_not_mem := (repeatedGeometry 10).exterior_not_mem
  exterior_not_circuit := by
    rw [mem_closedTenCircuit_iff]
    norm_num [latticeRadius]
  separates := by
    intro z
    have hs := (repeatedGeometry 10).separates z
    change z ∈ diamond 10 ↔ z ∈ repeatedCircuit 10 ∨
      ¬ Relation.ReflTransGen (AvoidingColoringStep (repeatedCircuit 10)) z (11, 11) at hs
    have hrel : AvoidingColoringStep closedTenCircuit =
        AvoidingColoringStep (repeatedCircuit 10) := by
      funext x y
      simp only [AvoidingColoringStep, mem_closedTenCircuit]
    simp only [mem_closedTenCircuit, hrel]
    exact hs
  level := by intro z hz; simp
  circuit_ne := by simp [closedTenCircuit, tenCircuit]

theorem closedTen_simpleDiagonalLoop : SimpleDiagonalLoop closedTenGeometry := by
  refine { even := ?_, chain := ?_, closed := ?_, simple := ?_, nontrivial := ?_ }
  · norm_num [closedTenGeometry, closedTenCircuit, tenCircuit,
      EvenVertex, Int.even_iff]
  · norm_num [closedTenGeometry, closedTenCircuit, tenCircuit,
      DiagonalAdjacent, List.isChain_cons_cons]
  · decide
  · decide
  · decide

/-- The actual parent at zero on the complete radius-ten circuit. -/
def twoIslandParent : EssentialLoopDatum twoIslandHeight 0 where
  certificate := closedTenGeometry.recertify twoIslandHeight (by
    intro z hz
    rw [twoIslandHeight_eq_zero_of_radius_ten (mem_closedTenCircuit_iff.mp hz)]
    norm_num)
  height := 0
  exact_level := by
    intro z hz
    exact twoIslandHeight_eq_zero_of_radius_ten (mem_closedTenCircuit_iff.mp hz)

/-- The closed radius-two circuit around the target. -/
def nearCircuit : List (ℤ × ℤ) := diamondCircuit ++ [(0, -2)]

lemma mem_nearCircuit {z : ℤ × ℤ} : z ∈ nearCircuit ↔ z ∈ diamondCircuit := by
  simp only [nearCircuit, List.mem_append, List.mem_singleton]
  constructor
  · rintro (hz | rfl)
    · exact hz
    · simp [diamondCircuit]
  · exact fun hz => Or.inl hz

def nearGeometry : LoopGeometry 0 where
  circuit := nearCircuit
  enclosed := diamond 2
  exterior := (4, 4)
  target_mem := diamondParentGeometry.target_mem
  circuit_subset := by
    intro z hz
    exact mem_circuit_of_mem_unitCross_add (mem_nearCircuit.mp hz)
  exterior_not_mem := diamondParentGeometry.exterior_not_mem
  exterior_not_circuit := by norm_num [nearCircuit, diamondCircuit, Prod.ext_iff]
  separates := by
    intro z
    have hs := diamondParentGeometry.separates z
    change z ∈ diamond 2 ↔ z ∈ diamondCircuit ∨
      ¬ Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) z (4, 4) at hs
    have hrel : AvoidingColoringStep nearCircuit = AvoidingColoringStep diamondCircuit := by
      funext x y
      simp only [AvoidingColoringStep, mem_nearCircuit]
    simp only [mem_nearCircuit, hrel]
    exact hs
  level := by intro z hz; simp
  circuit_ne := by simp [nearCircuit, diamondCircuit]

theorem near_simpleDiagonalLoop : SimpleDiagonalLoop nearGeometry := by
  refine { even := ?_, chain := ?_, closed := ?_, simple := ?_, nontrivial := ?_ }
  · norm_num [nearGeometry, nearCircuit, diamondCircuit, EvenVertex, Int.even_iff]
  · norm_num [nearGeometry, nearCircuit, diamondCircuit,
      DiagonalAdjacent, List.isChain_cons_cons]
  · decide
  · decide
  · decide

lemma near_circuitHeight : circuitHeight nearGeometry twoIslandHeight = 2 := by
  apply twoIslandHeight_eq_two_of_mem_diamondCircuit
  exact mem_nearCircuit.mp (List.head_mem nearGeometry.circuit_ne)

theorem near_sourceSimpleChild : SimpleDiagonalChildGeometry nearGeometry twoIslandParent := by
  refine ⟨⟨?_, ?_, ?_⟩, near_simpleDiagonalLoop⟩
  · change diamond 2 ⊆ diamond 10
    exact diamond_mono (by omega)
  · change |circuitHeight nearGeometry twoIslandHeight - 0| = 2
    rw [near_circuitHeight]
    norm_num
  · intro z hz
    rw [near_circuitHeight]
    exact twoIslandHeight_eq_two_of_mem_diamondCircuit (mem_nearCircuit.mp hz)


/-- The disconnected raw circuit: a closed near loop followed by the remote
boundary.  Its list order is immaterial to raw eligibility. -/
def rawCircuit : List (ℤ × ℤ) := nearGeometry.circuit ++ remoteCircuit

lemma rawCircuit_subset {z : ℤ × ℤ} (hz : z ∈ rawCircuit) : z ∈ diamond 10 := by
  rcases List.mem_append.mp hz with hz | hz
  · exact diamond_mono (by omega) (nearGeometry.circuit_subset z hz)
  · rw [mem_diamond_iff_latticeRadius]
    have ht := latticeRadius_le_sub_add z remoteCenter
    rw [mem_remoteCircuit_iff.mp hz, latticeRadius_remoteCenter] at ht
    omega

private lemma avoidingReach_raw_of_closedTen {z w : ℤ × ℤ} (hz : z ∉ diamond 10)
    (p : Relation.ReflTransGen (AvoidingColoringStep closedTenCircuit) z w) :
    Relation.ReflTransGen (AvoidingColoringStep rawCircuit) z w := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head x y hxy hyw ih =>
      have hy : y ∉ diamond 10 := by
        intro hyD
        have hmem := mem_circuit_of_adjacent_not_mem (γ := closedTenGeometry) hyD hz
          (coloringAdjacent_symm hxy.1)
        exact hxy.2.2 hmem
      apply Relation.ReflTransGen.head
        ⟨hxy.1, fun hx => hz (rawCircuit_subset hx), fun hyC => hy (rawCircuit_subset hyC)⟩
      exact ih hy

/-- Canonical raw fill inside the actual radius-ten parent. -/
def rawFill : Finset (ℤ × ℤ) :=
  (diamond 10).filter fun z => z ∈ rawCircuit ∨
    ¬ Relation.ReflTransGen (AvoidingColoringStep rawCircuit) z (11, 11)

lemma mem_rawFill_iff {z : ℤ × ℤ} : z ∈ rawFill ↔ z ∈ rawCircuit ∨
    ¬ Relation.ReflTransGen (AvoidingColoringStep rawCircuit) z (11, 11) := by
  simp only [rawFill, Finset.mem_filter]
  constructor
  · exact fun hz => hz.2
  · intro hz
    have hzP : z ∈ diamond 10 := by
      rcases hz with hzc | hn
      · exact rawCircuit_subset hzc
      · by_contra hzP
        apply hn
        have hp : Relation.ReflTransGen (AvoidingColoringStep closedTenCircuit) z (11, 11) := by
          by_contra hnp
          exact hzP ((closedTenGeometry.separates z).mpr (Or.inr hnp))
        exact avoidingReach_raw_of_closedTen hzP hp
    exact ⟨hzP, hz⟩

lemma origin_notReach_rawCircuit :
    ¬ Relation.ReflTransGen (AvoidingColoringStep rawCircuit) 0 (11, 11) := by
  intro hp
  have hp' : Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) 0 (11, 11) :=
    avoidingReach_of_subcircuit (C := diamondCircuit) (D := rawCircuit)
      (fun z hz => List.mem_append_left _ (mem_nearCircuit.mpr hz)) hp
  have hmem := mem_diamond_two_of_reach_of_mem
    (show (0 : ℤ × ℤ) ∈ diamond 2 by norm_num [mem_diamond]) hp'
  norm_num [mem_diamond] at hmem

lemma remoteCenter_notReach_rawCircuit :
    ¬ Relation.ReflTransGen (AvoidingColoringStep rawCircuit) remoteCenter (11, 11) := by
  intro hp
  have hp' : Relation.ReflTransGen (AvoidingColoringStep remoteCircuit) remoteCenter (11, 11) :=
    avoidingReach_of_subcircuit (C := remoteCircuit) (D := rawCircuit)
      (fun z hz => List.mem_append_right _ hz) hp
  have hc : remoteCenter ∈ remoteDiamond := by
    rw [mem_remoteDiamond_iff]
    norm_num [mem_diamond]
  have hmem := remoteDiamond_inv hc hp'
  have hmem' := mem_remoteDiamond_iff.mp hmem
  norm_num [remoteCenter, mem_diamond] at hmem'

/-- The actual raw eligible geometry combining both islands. -/
def rawGeometry : LoopGeometry 0 where
  circuit := rawCircuit
  enclosed := rawFill
  exterior := (11, 11)
  target_mem := mem_rawFill_iff.mpr (Or.inr origin_notReach_rawCircuit)
  circuit_subset := by
    intro z hz
    exact mem_rawFill_iff.mpr (Or.inl hz)
  exterior_not_mem := by
    intro hz
    have hz10 := (Finset.mem_filter.mp hz).1
    norm_num [mem_diamond, latticeRadius] at hz10
  exterior_not_circuit := by
    intro hz
    have hz10 := rawCircuit_subset hz
    norm_num [mem_diamond, latticeRadius] at hz10
  separates := fun z => mem_rawFill_iff
  level := by intro z hz; simp
  circuit_ne := by simp [rawCircuit, nearGeometry, nearCircuit, diamondCircuit]

lemma raw_circuitHeight : circuitHeight rawGeometry twoIslandHeight = 2 := by
  change twoIslandHeight (0, -2) = 2
  apply twoIslandHeight_eq_two_of_mem_diamondCircuit
  simp [diamondCircuit]

theorem rawGeometry_eligible : EssentialChildGeometry rawGeometry twoIslandParent := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact (Finset.mem_filter.mp hz).1
  · change |circuitHeight rawGeometry twoIslandHeight - 0| = 2
    rw [raw_circuitHeight]
    norm_num
  · intro z hz
    rw [raw_circuitHeight]
    change z ∈ nearGeometry.circuit ++ remoteCircuit at hz
    rcases List.mem_append.mp hz with hz | hz
    · exact twoIslandHeight_eq_two_of_mem_diamondCircuit (mem_nearCircuit.mp hz)
    · exact twoIslandHeight_eq_two_of_mem_remoteCircuit hz

lemma remoteCenter_mem_rawGeometry : remoteCenter ∈ rawGeometry.enclosed :=
  mem_rawFill_iff.mpr (Or.inr remoteCenter_notReach_rawCircuit)

/-- **The raw/source-simple cover property is false on this actual unit-step
parent.**  The same parent has the source-simple eligible `nearGeometry`; hence
this is a nonvacuous obstruction, not an empty-child stopping example. -/
theorem not_rawSourceSimpleCover_twoIslandParent :
    ¬ RawSourceSimpleCover twoIslandParent := by
  intro hcover
  obtain ⟨δ, hδ, hsub⟩ := hcover rawGeometry rawGeometry_eligible
  have hnonneg : 0 ≤ circuitHeight δ twoIslandHeight := by
    rw [← hδ.1.2.2 (δ.circuit.head δ.circuit_ne) (List.head_mem δ.circuit_ne)]
    apply zero_le_twoIslandHeight_of_mem_diamond
    exact hδ.1.1 (δ.circuit_subset _ (List.head_mem δ.circuit_ne))
  have hcH : circuitHeight δ twoIslandHeight = 2 := by
    have ha := hδ.1.2.1
    change |circuitHeight δ twoIslandHeight - 0| = 2 at ha
    rw [sub_zero, abs_of_nonneg hnonneg] at ha
    exact ha
  have hmem : ∀ z ∈ δ.circuit, z ∈ diamondCircuit ∨ z ∈ remoteCircuit := by
    intro z hz
    apply mem_islands_of_twoIslandHeight_eq_two
    rw [hδ.1.2.2 z hz, hcH]
  rcases chain_subset_one_island hδ.2.chain δ.circuit_ne hmem with hnear | hremote
  · have hdom := enclosed_subset_diamond_of_target hnear
    have hr := hdom (hsub remoteCenter_mem_rawGeometry)
    norm_num [remoteCenter, mem_diamond] at hr
  · have hdom := enclosed_subset_remoteDiamond_of_center
      (hsub remoteCenter_mem_rawGeometry) hremote
    have hz := hdom δ.target_mem
    have hz' := mem_remoteDiamond_iff.mp hz
    norm_num [remoteCenter, mem_diamond] at hz'

/-- Consequently the positive bridge's simple raw-outermost hypothesis cannot
be satisfied by this genuinely nonterminal unit-step parent. -/
theorem no_simple_rawOutermost_twoIslandParent :
    ¬ ∃ θ : LoopGeometry 0,
      SourceOutermostChild θ twoIslandParent ∧ SimpleDiagonalLoop θ := by
  rintro ⟨θ, houter, hs⟩
  exact not_rawSourceSimpleCover_twoIslandParent
    (raw_and_sourceSimple_selection_of_simple_rawOutermost houter hs).1

end
end SquareIce.RaySpinka.RawSimpleCoverObstruction
