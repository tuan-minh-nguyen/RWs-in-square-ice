import SquareIce.Probability.RaySpinkaRawSimpleCoverObstruction
import SquareIce.Probability.RaySpinkaRawChildUniqueness

set_option warningAsError true

/-!
# A unit-step countermodel to the unqualified raw child envelope

The raw `LoopGeometry` catalogue contains disconnected lists. This module
constructs a full-plane unit-step height and an actual radius-sixteen zero
parent with two opposite-signed eligible children. Each child combines a
loop around the origin with a remote loop. Their enclosed domains have no
common eligible raw envelope. This is an obstruction to the unqualified
`EssentialChildEnvelope`, not to Ray--Spinka's source-simple loops.
-/

open scoped BigOperators
namespace SquareIce.RaySpinka.RawEnvelopeObstruction

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.RawSimpleCoverObstruction
open SquareIce.RaySpinka.GenuineExplorationLawM2
open LoopGeometry

noncomputable section
local instance rawEnvelopeObstructionPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

private lemma abs_eq_one_of_bounds_of_odd {d : ℤ}
    (hb : |d| ≤ 1) (ho : d % 2 = 1) : |d| = 1 := by
  have h := (abs_le).mp hb
  have hd : d = 1 ∨ d = -1 := by omega
  rcases hd with rfl | rfl <;> norm_num

private lemma minmax_abs_eq_one {op : ℤ → ℤ → ℤ}
    (hop : op = min ∨ op = max)
    {f g : ℤ × ℤ → ℤ}
    (hf : IsHeight f) (hg : IsHeight g)
    (hmf : ∀ z, f z % 2 = FiniteHeight.height01 z % 2)
    (hmg : ∀ z, g z % 2 = FiniteHeight.height01 z % 2)
    {z w : ℤ × ℤ} (hzw : ColoringAdjacent z w) :
    |op (f z) (g z) - op (f w) (g w)| = 1 := by
  have hf' := (isHeight_iff_adjacent f).mp hf z w hzw
  have hg' := (isHeight_iff_adjacent g).mp hg z w hzw
  have hfp := hmf z
  have hfq := hmf w
  have hgp := hmg z
  have hgq := hmg w
  have hp := evenVertex_iff_not_of_adjacent hzw
  have hpo : ∀ a b : ℤ, a % 2 = FiniteHeight.height01 z % 2 →
      b % 2 = FiniteHeight.height01 w % 2 → (a - b) % 2 = 1 := by
    intro a b ha hb
    by_cases hz : EvenVertex z
    · have hw : ¬ EvenVertex w := hp.mp hz
      simp [FiniteHeight.height01, hz, hw] at ha hb
      omega
    · have hw : EvenVertex w := by
        by_contra hn
        exact hz (hp.mpr hn)
      simp [FiniteHeight.height01, hz, hw] at ha hb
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
    (hmf : ∀ z, f z % 2 = FiniteHeight.height01 z % 2)
    (hmg : ∀ z, g z % 2 = FiniteHeight.height01 z % 2) :
    IsHeight (fun z => min (f z) (g z)) := by
  rw [isHeight_iff_adjacent]
  intro z w hzw
  exact minmax_abs_eq_one (Or.inl rfl) hf hg hmf hmg hzw

private lemma isHeight_max_of_modEq {f g : ℤ × ℤ → ℤ}
    (hf : IsHeight f) (hg : IsHeight g)
    (hmf : ∀ z, f z % 2 = FiniteHeight.height01 z % 2)
    (hmg : ∀ z, g z % 2 = FiniteHeight.height01 z % 2) :
    IsHeight (fun z => max (f z) (g z)) := by
  rw [isHeight_iff_adjacent]
  intro z w hzw
  exact minmax_abs_eq_one (Or.inr rfl) hf hg hmf hmg hzw

private lemma min_modEq {f g : ℤ × ℤ → ℤ}
    (hmf : ∀ z, f z % 2 = FiniteHeight.height01 z % 2)
    (hmg : ∀ z, g z % 2 = FiniteHeight.height01 z % 2) (z) :
    min (f z) (g z) % 2 = FiniteHeight.height01 z % 2 := by
  simp only [min_def]
  split
  · exact hmf z
  · exact hmg z

private lemma max_modEq {f g : ℤ × ℤ → ℤ}
    (hmf : ∀ z, f z % 2 = FiniteHeight.height01 z % 2)
    (hmg : ∀ z, g z % 2 = FiniteHeight.height01 z % 2) (z) :
    max (f z) (g z) % 2 = FiniteHeight.height01 z % 2 := by
  simp only [max_def]
  split
  · exact hmg z
  · exact hmf z

private lemma isHeight_neg {f : ℤ × ℤ → ℤ} (hf : IsHeight f) :
    IsHeight (fun z => -f z) := by
  intro z
  have he := (hf z).1
  have hn := (hf z).2
  constructor
  · rw [show -f (east z) - -f z = -(f (east z) - f z) by ring, abs_neg]
    exact he
  · rw [show -f (north z) - -f z = -(f (north z) - f z) by ring, abs_neg]
    exact hn

private lemma neg_modEq {f : ℤ × ℤ → ℤ}
    (hmf : ∀ z, f z % 2 = FiniteHeight.height01 z % 2) (z) :
    (-f z) % 2 = FiniteHeight.height01 z % 2 := by
  have h := hmf z
  omega

/-- The centres of the two remote islands. -/
def envelopePositiveCenter : ℤ × ℤ := (12, 0)
def envelopeNegativeCenter : ℤ × ℤ := (-12, 0)

lemma envelopePositiveCenter_radius : latticeRadius envelopePositiveCenter = 12 := by
  norm_num [envelopePositiveCenter, latticeRadius]

lemma envelopeNegativeCenter_radius : latticeRadius envelopeNegativeCenter = 12 := by
  norm_num [envelopeNegativeCenter, latticeRadius]

/-- A central profile with height `+2` on radius two, `-2` on radius six,
and zero on the radius-sixteen parent boundary. -/
def envelopeCentralHeight (z : ℤ × ℤ) : ℤ :=
  max (shiftedCone 4 0 z) (-shiftedCone 16 0 z)

/-- Positive lifts at both remote centres. -/
def envelopeLiftedHeight (z : ℤ × ℤ) : ℤ :=
  max (max (envelopeCentralHeight z)
    (shiftedCone 4 envelopePositiveCenter z))
    (shiftedCone 4 envelopeNegativeCenter z)

/-- Clamp the negative remote cone. The preceding lift is essential: it
keeps its radius-two level exactly at `-2` without changing the central
radius-six level. -/
def envelopeHeight (z : ℤ × ℤ) : ℤ :=
  min (envelopeLiftedHeight z) (-shiftedCone 4 envelopeNegativeCenter z)

private lemma evenVertex_zero : EvenVertex (0 : ℤ × ℤ) := by
  norm_num [EvenVertex, Int.even_iff]

private lemma evenVertex_positiveCenter : EvenVertex envelopePositiveCenter := by
  norm_num [envelopePositiveCenter, EvenVertex, Int.even_iff]

private lemma evenVertex_negativeCenter : EvenVertex envelopeNegativeCenter := by
  norm_num [envelopeNegativeCenter, EvenVertex, Int.even_iff]

lemma envelopeCentralHeight_isHeight : IsHeight envelopeCentralHeight := by
  apply isHeight_max_of_modEq (shiftedCone_isHeight 4 0)
    (isHeight_neg (shiftedCone_isHeight 16 0))
  · exact shiftedCone_modEq (by norm_num) evenVertex_zero
  · exact neg_modEq (shiftedCone_modEq (by norm_num) evenVertex_zero)

lemma envelopeLiftedHeight_isHeight : IsHeight envelopeLiftedHeight := by
  apply isHeight_max_of_modEq
  · apply isHeight_max_of_modEq envelopeCentralHeight_isHeight
      (shiftedCone_isHeight 4 envelopePositiveCenter)
    · exact fun z => by
        apply max_modEq
        · exact shiftedCone_modEq (by norm_num) evenVertex_zero
        · exact neg_modEq (shiftedCone_modEq (by norm_num) evenVertex_zero)
    · exact shiftedCone_modEq (by norm_num) evenVertex_positiveCenter
  · exact shiftedCone_isHeight 4 envelopeNegativeCenter
  · apply max_modEq
    · apply max_modEq
      · exact shiftedCone_modEq (by norm_num) evenVertex_zero
      · exact neg_modEq (shiftedCone_modEq (by norm_num) evenVertex_zero)
    · exact shiftedCone_modEq (by norm_num) evenVertex_positiveCenter
  · exact shiftedCone_modEq (by norm_num) evenVertex_negativeCenter

/-- The countermodel is a genuine full-plane unit-step height. -/
theorem envelopeHeight_isHeight : IsHeight envelopeHeight := by
  apply isHeight_min_of_modEq envelopeLiftedHeight_isHeight
    (isHeight_neg (shiftedCone_isHeight 4 envelopeNegativeCenter))
  · intro z
    apply max_modEq
    · apply max_modEq
      · apply max_modEq
        · exact shiftedCone_modEq (by norm_num) evenVertex_zero
        · exact neg_modEq (shiftedCone_modEq (by norm_num) evenVertex_zero)
      · exact shiftedCone_modEq (by norm_num) evenVertex_positiveCenter
    · exact shiftedCone_modEq (by norm_num) evenVertex_negativeCenter
  · exact neg_modEq (shiftedCone_modEq (by norm_num) evenVertex_negativeCenter)

lemma envelopeCentralHeight_eq (z : ℤ × ℤ) :
    envelopeCentralHeight z = max (4 - (latticeRadius z : ℤ))
      ((latticeRadius z : ℤ) - 16) := by
  simp only [envelopeCentralHeight, shiftedCone_eq, sub_zero]
  ring_nf

lemma envelopeHeight_eq (z : ℤ × ℤ) :
    envelopeHeight z =
      min (max (max (4 - (latticeRadius z : ℤ)) ((latticeRadius z : ℤ) - 16))
        (max (4 - (latticeRadius (z - envelopePositiveCenter) : ℤ))
          (4 - (latticeRadius (z - envelopeNegativeCenter) : ℤ))))
        ((latticeRadius (z - envelopeNegativeCenter) : ℤ) - 4) := by
  simp only [envelopeHeight, envelopeLiftedHeight, envelopeCentralHeight_eq,
    shiftedCone_eq]
  ring_nf
  rw [max_assoc]

lemma envelopeHeight_eq_two_of_radius_two {z : ℤ × ℤ}
    (hr : latticeRadius z = 2) : envelopeHeight z = 2 := by
  have ht := latticeRadius_center_le z envelopePositiveCenter
  rw [envelopePositiveCenter_radius, hr] at ht
  have hdpN : 10 ≤ latticeRadius (z - envelopePositiveCenter) := by omega
  have hdp : (10 : ℤ) ≤ (latticeRadius (z - envelopePositiveCenter) : ℤ) := by
    exact_mod_cast hdpN
  have ht' := latticeRadius_center_le z envelopeNegativeCenter
  rw [envelopeNegativeCenter_radius, hr] at ht'
  have hdnN : 10 ≤ latticeRadius (z - envelopeNegativeCenter) := by omega
  have hdn : (10 : ℤ) ≤ (latticeRadius (z - envelopeNegativeCenter) : ℤ) := by
    exact_mod_cast hdnN
  rw [envelopeHeight_eq, hr]
  norm_num only [Nat.cast_ofNat]
  rw [max_eq_left (by omega : (-14 : ℤ) ≤ 2)]
  rw [max_eq_left (max_le (by omega) (by omega))]
  exact min_eq_left (by omega)

lemma envelopeHeight_eq_neg_two_of_radius_six {z : ℤ × ℤ}
    (hr : latticeRadius z = 6) : envelopeHeight z = -2 := by
  have ht := latticeRadius_center_le z envelopePositiveCenter
  rw [envelopePositiveCenter_radius, hr] at ht
  have hdpN : 6 ≤ latticeRadius (z - envelopePositiveCenter) := by omega
  have hdp : (6 : ℤ) ≤ (latticeRadius (z - envelopePositiveCenter) : ℤ) := by
    exact_mod_cast hdpN
  have ht' := latticeRadius_center_le z envelopeNegativeCenter
  rw [envelopeNegativeCenter_radius, hr] at ht'
  have hdnN : 6 ≤ latticeRadius (z - envelopeNegativeCenter) := by omega
  have hdn : (6 : ℤ) ≤ (latticeRadius (z - envelopeNegativeCenter) : ℤ) := by
    exact_mod_cast hdnN
  rw [envelopeHeight_eq, hr]
  norm_num only [Nat.cast_ofNat]
  rw [max_eq_left (by omega : (-10 : ℤ) ≤ -2)]
  rw [max_eq_left (max_le (by omega) (by omega))]
  exact min_eq_left (by omega)

lemma envelopeHeight_eq_zero_of_radius_sixteen {z : ℤ × ℤ}
    (hr : latticeRadius z = 16) : envelopeHeight z = 0 := by
  have ht := latticeRadius_le_sub_add z envelopePositiveCenter
  rw [envelopePositiveCenter_radius, hr] at ht
  have htZ : (16 : ℤ) ≤ (latticeRadius (z - envelopePositiveCenter) : ℤ) + 12 := by
    exact_mod_cast ht
  have hdp : (4 : ℤ) ≤ (latticeRadius (z - envelopePositiveCenter) : ℤ) := by omega
  have ht' := latticeRadius_le_sub_add z envelopeNegativeCenter
  rw [envelopeNegativeCenter_radius, hr] at ht'
  have htZ' : (16 : ℤ) ≤ (latticeRadius (z - envelopeNegativeCenter) : ℤ) + 12 := by
    exact_mod_cast ht'
  have hdn : (4 : ℤ) ≤ (latticeRadius (z - envelopeNegativeCenter) : ℤ) := by omega
  rw [envelopeHeight_eq, hr]
  norm_num only [Nat.cast_ofNat]
  rw [max_eq_right (by omega : (-12 : ℤ) ≤ 0)]
  rw [max_eq_left (max_le (by omega) (by omega))]
  exact min_eq_left (by omega)

private lemma envelope_radius_add_separation (z a b : ℤ × ℤ) :
    latticeRadius (a - b) ≤ latticeRadius (z - a) + latticeRadius (z - b) := by
  have ht := latticeRadius_add_le (a - z) (z - b)
  have hsum : (a - z) + (z - b) = a - b := by abel
  rw [hsum] at ht
  have hneg : latticeRadius (a - z) = latticeRadius (z - a) := by
    rw [show a - z = -(z - a) by abel, latticeRadius_neg]
  rwa [hneg] at ht

lemma envelopeHeight_eq_two_of_positive_remote {z : ℤ × ℤ}
    (hr : latticeRadius (z - envelopePositiveCenter) = 2) : envelopeHeight z = 2 := by
  have ht := latticeRadius_center_le z envelopePositiveCenter
  rw [envelopePositiveCenter_radius, hr] at ht
  have hrloN : 10 ≤ latticeRadius z := by omega
  have hrlo : (10 : ℤ) ≤ (latticeRadius z : ℤ) := by exact_mod_cast hrloN
  have ht' := latticeRadius_le_sub_add z envelopePositiveCenter
  rw [envelopePositiveCenter_radius, hr] at ht'
  have hrhiN : latticeRadius z ≤ 14 := by omega
  have hrhi : (latticeRadius z : ℤ) ≤ 14 := by exact_mod_cast hrhiN
  have hd := envelope_radius_add_separation z envelopePositiveCenter envelopeNegativeCenter
  rw [hr] at hd
  have hcenter : latticeRadius (envelopePositiveCenter - envelopeNegativeCenter) = 24 := by
    norm_num [envelopePositiveCenter, envelopeNegativeCenter, latticeRadius]
  rw [hcenter] at hd
  have hdnN : 22 ≤ latticeRadius (z - envelopeNegativeCenter) := by omega
  have hdn : (22 : ℤ) ≤ (latticeRadius (z - envelopeNegativeCenter) : ℤ) := by
    exact_mod_cast hdnN
  rw [envelopeHeight_eq, hr]
  norm_num only [Nat.cast_ofNat]
  have hbase : max (4 - (latticeRadius z : ℤ)) ((latticeRadius z : ℤ) - 16) ≤ -2 :=
    max_le (by omega) (by omega)
  rw [max_eq_left (by omega :
    4 - (latticeRadius (z - envelopeNegativeCenter) : ℤ) ≤ 2)]
  rw [max_eq_right (by omega)]
  exact min_eq_left (by omega)

lemma envelopeHeight_eq_neg_two_of_negative_remote {z : ℤ × ℤ}
    (hr : latticeRadius (z - envelopeNegativeCenter) = 2) : envelopeHeight z = -2 := by
  have ht := latticeRadius_center_le z envelopeNegativeCenter
  rw [envelopeNegativeCenter_radius, hr] at ht
  have hrloN : 10 ≤ latticeRadius z := by omega
  have hrlo : (10 : ℤ) ≤ (latticeRadius z : ℤ) := by exact_mod_cast hrloN
  have ht' := latticeRadius_le_sub_add z envelopeNegativeCenter
  rw [envelopeNegativeCenter_radius, hr] at ht'
  have hrhiN : latticeRadius z ≤ 14 := by omega
  have hrhi : (latticeRadius z : ℤ) ≤ 14 := by exact_mod_cast hrhiN
  have hd := envelope_radius_add_separation z envelopeNegativeCenter envelopePositiveCenter
  rw [hr] at hd
  have hcenter : latticeRadius (envelopeNegativeCenter - envelopePositiveCenter) = 24 := by
    norm_num [envelopePositiveCenter, envelopeNegativeCenter, latticeRadius]
  rw [hcenter] at hd
  have hdpN : 22 ≤ latticeRadius (z - envelopePositiveCenter) := by omega
  have hdp : (22 : ℤ) ≤ (latticeRadius (z - envelopePositiveCenter) : ℤ) := by
    exact_mod_cast hdpN
  rw [envelopeHeight_eq, hr]
  norm_num only [Nat.cast_ofNat]
  have hbase : max (4 - (latticeRadius z : ℤ)) ((latticeRadius z : ℤ) - 16) ≤ -2 :=
    max_le (by omega) (by omega)
  rw [max_eq_right (by omega :
    4 - (latticeRadius (z - envelopePositiveCenter) : ℤ) ≤ 2)]
  rw [max_eq_right (by omega)]
  exact min_eq_right (by omega)

/-- The translated radius-two boundaries of the remote islands. -/
def envelopePositiveRemoteCircuit : List (ℤ × ℤ) :=
  diamondCircuit.map (fun z => z + envelopePositiveCenter)

def envelopeNegativeRemoteCircuit : List (ℤ × ℤ) :=
  diamondCircuit.map (fun z => z + envelopeNegativeCenter)

lemma mem_envelopePositiveRemoteCircuit_iff {z : ℤ × ℤ} :
    z ∈ envelopePositiveRemoteCircuit ↔
      latticeRadius (z - envelopePositiveCenter) = 2 := by
  constructor
  · intro hz
    rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
    have he : a + envelopePositiveCenter - envelopePositiveCenter = a := by abel
    rw [he]
    exact mem_diamondCircuit_iff_latticeRadius.mp ha
  · intro hz
    apply List.mem_map.mpr
    exact ⟨z - envelopePositiveCenter,
      mem_diamondCircuit_iff_latticeRadius.mpr hz, by abel⟩

lemma mem_envelopeNegativeRemoteCircuit_iff {z : ℤ × ℤ} :
    z ∈ envelopeNegativeRemoteCircuit ↔
      latticeRadius (z - envelopeNegativeCenter) = 2 := by
  constructor
  · intro hz
    rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
    have he : a + envelopeNegativeCenter - envelopeNegativeCenter = a := by abel
    rw [he]
    exact mem_diamondCircuit_iff_latticeRadius.mp ha
  · intro hz
    apply List.mem_map.mpr
    exact ⟨z - envelopeNegativeCenter,
      mem_diamondCircuit_iff_latticeRadius.mpr hz, by abel⟩

/-- The actual radius-sixteen zero parent. -/
def envelopeParent : EssentialLoopDatum envelopeHeight 0 where
  certificate := (repeatedGeometry 16).recertify envelopeHeight (by
    intro z hz
    rw [envelopeHeight_eq_zero_of_radius_sixteen (mem_repeatedCircuit_iff.mp hz)]
    norm_num)
  height := 0
  exact_level := by
    intro z hz
    exact envelopeHeight_eq_zero_of_radius_sixteen (mem_repeatedCircuit_iff.mp hz)

/-- The two disconnected circuits: an inner loop and a remote loop. -/
def envelopePositiveCircuit : List (ℤ × ℤ) :=
  nearGeometry.circuit ++ envelopePositiveRemoteCircuit

def envelopeNegativeCircuit : List (ℤ × ℤ) :=
  repeatedCircuit 6 ++ envelopeNegativeRemoteCircuit

private lemma envelope_positiveCircuit_subset {z : ℤ × ℤ}
    (hz : z ∈ envelopePositiveCircuit) : z ∈ diamond 16 := by
  rcases List.mem_append.mp hz with hz | hz
  · exact diamond_mono (by omega) (nearGeometry.circuit_subset z hz)
  · rw [mem_diamond_iff_latticeRadius]
    rw [mem_envelopePositiveRemoteCircuit_iff] at hz
    have ht := latticeRadius_le_sub_add z envelopePositiveCenter
    rw [envelopePositiveCenter_radius, hz] at ht
    omega

private lemma envelope_negativeCircuit_subset {z : ℤ × ℤ}
    (hz : z ∈ envelopeNegativeCircuit) : z ∈ diamond 16 := by
  rcases List.mem_append.mp hz with hz | hz
  · exact diamond_mono (by omega) (repeatedCircuit_subset_diamond hz)
  · rw [mem_diamond_iff_latticeRadius]
    rw [mem_envelopeNegativeRemoteCircuit_iff] at hz
    have ht := latticeRadius_le_sub_add z envelopeNegativeCenter
    rw [envelopeNegativeCenter_radius, hz] at ht
    omega

private lemma avoidingReach_of_subcircuit {C D : List (ℤ × ℤ)}
    (hDC : ∀ z ∈ C, z ∈ D) {z w : ℤ × ℤ}
    (p : Relation.ReflTransGen (AvoidingColoringStep D) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) z w := by
  induction p with
  | refl => exact .refl
  | tail hab hbc ih =>
      exact ih.tail ⟨hbc.1, fun hz => hbc.2.1 (hDC _ hz),
        fun hw => hbc.2.2 (hDC _ hw)⟩

private lemma mem_enclosed_of_avoiding_reach {v : ℤ × ℤ}
    (γ : LoopGeometry v) {z w : ℤ × ℤ}
    (hz : z ∈ γ.enclosed) (hzc : z ∉ γ.circuit)
    (p : Relation.ReflTransGen (AvoidingColoringStep γ.circuit) z w) :
    w ∈ γ.enclosed := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact hz
  | @head a b hab hbw ih =>
      apply ih
      · by_contra hb
        exact hab.2.1 (mem_circuit_of_adjacent_not_mem hz hb hab.1)
      · exact hab.2.2

private lemma origin_notReach_envelopePositiveCircuit :
    ¬ Relation.ReflTransGen (AvoidingColoringStep envelopePositiveCircuit)
      0 (17, 17) := by
  intro hp
  have hp' : Relation.ReflTransGen (AvoidingColoringStep nearGeometry.circuit)
      0 (17, 17) := avoidingReach_of_subcircuit
    (fun z hz => List.mem_append_left _ hz) hp
  have hmem := mem_enclosed_of_avoiding_reach nearGeometry
    (show (0 : ℤ × ℤ) ∈ nearGeometry.enclosed by
      change (0 : ℤ × ℤ) ∈ diamond 2
      norm_num [mem_diamond])
    (by change (0 : ℤ × ℤ) ∉ nearCircuit
        norm_num [nearCircuit, diamondCircuit, Prod.ext_iff]) hp'
  change (17, 17) ∈ diamond 2 at hmem
  norm_num [mem_diamond, latticeRadius] at hmem

private lemma origin_notReach_envelopeNegativeCircuit :
    ¬ Relation.ReflTransGen (AvoidingColoringStep envelopeNegativeCircuit)
      0 (17, 17) := by
  intro hp
  have hp' : Relation.ReflTransGen (AvoidingColoringStep (repeatedCircuit 6))
      0 (17, 17) := avoidingReach_of_subcircuit
    (fun z hz => List.mem_append_left _ hz) hp
  have hmem := mem_enclosed_of_avoiding_reach (repeatedGeometry 6)
    (show (0 : ℤ × ℤ) ∈ (repeatedGeometry 6).enclosed by
      change (0 : ℤ × ℤ) ∈ diamond 6
      norm_num [mem_diamond])
    (by change (0 : ℤ × ℤ) ∉ repeatedCircuit 6
        rw [mem_repeatedCircuit_iff]
        norm_num [latticeRadius]) hp'
  change (17, 17) ∈ diamond 6 at hmem
  norm_num [mem_diamond, latticeRadius] at hmem

/-- Canonical raw fill of any circuit contained in the actual parent. -/
def envelopeRawFill (C : List (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (diamond 16).filter fun z => z ∈ C ∨
    ¬ Relation.ReflTransGen (AvoidingColoringStep C) z (17, 17)

private lemma avoidingReach_envelopeRaw_of_parent {C : List (ℤ × ℤ)}
    (hC : ∀ z ∈ C, z ∈ diamond 16) {z w : ℤ × ℤ}
    (hz : z ∉ diamond 16)
    (p : Relation.ReflTransGen (AvoidingColoringStep (repeatedCircuit 16)) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) z w := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head x y hxy hyw ih =>
      have hy : y ∉ diamond 16 := by
        intro hyD
        have hmem := mem_circuit_of_adjacent_not_mem (γ := repeatedGeometry 16)
          hyD hz (coloringAdjacent_symm hxy.1)
        exact hxy.2.2 hmem
      apply Relation.ReflTransGen.head
        ⟨hxy.1, fun hx => hz (hC x hx), fun hyC => hy (hC y hyC)⟩
      exact ih hy

private lemma mem_envelopeRawFill_iff {C : List (ℤ × ℤ)}
    (hC : ∀ z ∈ C, z ∈ diamond 16) (z : ℤ × ℤ) :
    z ∈ envelopeRawFill C ↔ z ∈ C ∨
      ¬ Relation.ReflTransGen (AvoidingColoringStep C) z (17, 17) := by
  simp only [envelopeRawFill, Finset.mem_filter]
  constructor
  · exact fun hz => hz.2
  · intro hz
    have hzP : z ∈ diamond 16 := by
      rcases hz with hzc | hn
      · exact hC z hzc
      · by_contra hzP
        apply hn
        have hp : Relation.ReflTransGen
            (AvoidingColoringStep (repeatedCircuit 16)) z (17, 17) := by
          by_contra hnp
          have hs := ((repeatedGeometry 16).separates z).mpr (Or.inr hnp)
          exact hzP hs
        exact avoidingReach_envelopeRaw_of_parent hC hzP hp
    exact ⟨hzP, hz⟩

/-- A certified raw geometry from a prescribed circuit and its canonical fill. -/
def envelopeRawGeometry (C : List (ℤ × ℤ))
    (hC : ∀ z ∈ C, z ∈ diamond 16) (hne : C ≠ [])
    (htarget : 0 ∈ C ∨
      ¬ Relation.ReflTransGen (AvoidingColoringStep C) 0 (17, 17)) :
    LoopGeometry 0 where
  circuit := C
  enclosed := envelopeRawFill C
  exterior := (17, 17)
  target_mem := (mem_envelopeRawFill_iff hC 0).mpr htarget
  circuit_subset := by
    intro z hz
    exact (mem_envelopeRawFill_iff hC z).mpr (Or.inl hz)
  exterior_not_mem := by
    intro hz
    have hzP := (Finset.mem_filter.mp hz).1
    norm_num [mem_diamond, latticeRadius] at hzP
  exterior_not_circuit := by
    intro hz
    have hzP := hC (17, 17) hz
    norm_num [mem_diamond, latticeRadius] at hzP
  separates := fun z => mem_envelopeRawFill_iff hC z
  level := by intro z hz; simp
  circuit_ne := hne

/-- The actual opposite-signed raw geometries. -/
def envelopePositiveGeometry : LoopGeometry 0 :=
  envelopeRawGeometry envelopePositiveCircuit (fun _ hz => envelope_positiveCircuit_subset hz)
    (by simp [envelopePositiveCircuit, nearGeometry, nearCircuit, diamondCircuit])
    (Or.inr origin_notReach_envelopePositiveCircuit)

def envelopeNegativeGeometry : LoopGeometry 0 :=
  envelopeRawGeometry envelopeNegativeCircuit (fun _ hz => envelope_negativeCircuit_subset hz)
    (by
      apply List.ne_nil_of_mem (a := ((6 : ℤ), 0))
      exact List.mem_append_left _ (mem_repeatedCircuit_iff.mpr (by
        norm_num [latticeRadius])))
    (Or.inr origin_notReach_envelopeNegativeCircuit)

private lemma circuitHeight_eq_of_constant {v : ℤ × ℤ} {h : ℤ × ℤ → ℤ}
    {q : ℤ} (γ : LoopGeometry v) (hq : ∀ z ∈ γ.circuit, h z = q) :
    circuitHeight γ h = q :=
  hq _ (List.head_mem γ.circuit_ne)

lemma envelopePositiveGeometry_values :
    ∀ z ∈ envelopePositiveGeometry.circuit, envelopeHeight z = 2 := by
  intro z hz
  change z ∈ envelopePositiveCircuit at hz
  rcases List.mem_append.mp hz with hz | hz
  · exact envelopeHeight_eq_two_of_radius_two
      (mem_diamondCircuit_iff_latticeRadius.mp (mem_nearCircuit.mp hz))
  · exact envelopeHeight_eq_two_of_positive_remote
      (mem_envelopePositiveRemoteCircuit_iff.mp hz)

lemma envelopeNegativeGeometry_values :
    ∀ z ∈ envelopeNegativeGeometry.circuit, envelopeHeight z = -2 := by
  intro z hz
  change z ∈ envelopeNegativeCircuit at hz
  rcases List.mem_append.mp hz with hz | hz
  · exact envelopeHeight_eq_neg_two_of_radius_six (mem_repeatedCircuit_iff.mp hz)
  · exact envelopeHeight_eq_neg_two_of_negative_remote
      (mem_envelopeNegativeRemoteCircuit_iff.mp hz)

/-- Both disconnected raw geometries are genuinely eligible children. -/
theorem envelopePositiveGeometry_eligible :
    EssentialChildGeometry envelopePositiveGeometry envelopeParent := by
  have hc : circuitHeight envelopePositiveGeometry envelopeHeight = 2 :=
    circuitHeight_eq_of_constant _ envelopePositiveGeometry_values
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    change z ∈ envelopeRawFill envelopePositiveCircuit at hz
    exact (Finset.mem_filter.mp hz).1
  · change |circuitHeight envelopePositiveGeometry envelopeHeight - 0| = 2
    rw [hc]
    norm_num
  · intro z hz
    exact (envelopePositiveGeometry_values z hz).trans hc.symm

theorem envelopeNegativeGeometry_eligible :
    EssentialChildGeometry envelopeNegativeGeometry envelopeParent := by
  have hc : circuitHeight envelopeNegativeGeometry envelopeHeight = -2 :=
    circuitHeight_eq_of_constant _ envelopeNegativeGeometry_values
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    change z ∈ envelopeRawFill envelopeNegativeCircuit at hz
    exact (Finset.mem_filter.mp hz).1
  · change |circuitHeight envelopeNegativeGeometry envelopeHeight - 0| = 2
    rw [hc]
    norm_num
  · intro z hz
    exact (envelopeNegativeGeometry_values z hz).trans hc.symm

private lemma envelopeEastReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (n : ℕ)
    (h : ∀ k : ℕ, k ≤ n → (z.1 + (k : ℤ), z.2) ∉ C) :
    Relation.ReflTransGen (AvoidingColoringStep C) z
      (z.1 + (n : ℤ), z.2) := by
  induction n with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ n ih =>
      have p := ih fun k hk => h k (hk.trans (Nat.le_succ n))
      have hz : (z.1 + (n : ℤ), z.2) ∉ C := h n (Nat.le_succ n)
      have hw : (z.1 + ((n + 1 : ℕ) : ℤ), z.2) ∉ C := h (n + 1) le_rfl
      have hstep : AvoidingColoringStep C (z.1 + (n : ℤ), z.2)
          (z.1 + ((n + 1 : ℕ) : ℤ), z.2) := by
        refine ⟨?_, hz, hw⟩
        exact Or.inl (by simp [east, Nat.cast_add, Nat.cast_one, add_assoc])
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using p.tail hstep

private lemma envelopeNorthReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (n : ℕ)
    (h : ∀ k : ℕ, k ≤ n → (z.1, z.2 + (k : ℤ)) ∉ C) :
    Relation.ReflTransGen (AvoidingColoringStep C) z
      (z.1, z.2 + (n : ℤ)) := by
  induction n with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ n ih =>
      have p := ih fun k hk => h k (hk.trans (Nat.le_succ n))
      have hz : (z.1, z.2 + (n : ℤ)) ∉ C := h n (Nat.le_succ n)
      have hw : (z.1, z.2 + ((n + 1 : ℕ) : ℤ)) ∉ C := h (n + 1) le_rfl
      have hstep : AvoidingColoringStep C (z.1, z.2 + (n : ℤ))
          (z.1, z.2 + ((n + 1 : ℕ) : ℤ)) := by
        refine ⟨?_, hz, hw⟩
        exact Or.inr (Or.inr (Or.inl
          (by simp [north, Nat.cast_add, Nat.cast_one, add_assoc])))
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using p.tail hstep

private lemma envelopeAvoidingReach_symm {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (p : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) w z := by
  induction p with
  | refl => exact .refl
  | tail hab hbc ih =>
      exact Relation.ReflTransGen.head
        ⟨coloringAdjacent_symm hbc.1, hbc.2.2, hbc.2.1⟩ ih

private lemma envelopeHorizontalReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (x : ℤ)
    (h : ∀ y : ℤ, min z.1 x ≤ y → y ≤ max z.1 x → (y, z.2) ∉ C) :
    Relation.ReflTransGen (AvoidingColoringStep C) z (x, z.2) := by
  by_cases hx : z.1 ≤ x
  · let n := (x - z.1).toNat
    have hn : z.1 + (n : ℤ) = x := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have p := envelopeEastReach (C := C) z n (by
      intro k hk
      apply h
      · simp only [min_eq_left hx]
        omega
      · simp only [max_eq_right hx]
        have hkn : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
        dsimp [n] at hkn ⊢
        omega)
    rw [hn] at p
    exact p
  · have hxz : x ≤ z.1 := by omega
    let n := (z.1 - x).toNat
    have hn : x + (n : ℤ) = z.1 := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have p := envelopeEastReach (C := C) (x, z.2) n (by
      intro k hk
      apply h
      · simp only [min_eq_right hxz]
        omega
      · simp only [max_eq_left hxz]
        have hkn : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
        dsimp [n] at hkn ⊢
        omega)
    simp only [hn] at p
    exact envelopeAvoidingReach_symm p

private lemma envelopeVerticalReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (y : ℤ)
    (h : ∀ x : ℤ, min z.2 y ≤ x → x ≤ max z.2 y → (z.1, x) ∉ C) :
    Relation.ReflTransGen (AvoidingColoringStep C) z (z.1, y) := by
  by_cases hy : z.2 ≤ y
  · let n := (y - z.2).toNat
    have hn : z.2 + (n : ℤ) = y := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have p := envelopeNorthReach (C := C) z n (by
      intro k hk
      apply h
      · simp only [min_eq_left hy]
        omega
      · simp only [max_eq_right hy]
        have hkn : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
        dsimp [n] at hkn ⊢
        omega)
    rw [hn] at p
    exact p
  · have hyz : y ≤ z.2 := by omega
    let n := (z.2 - y).toNat
    have hn : y + (n : ℤ) = z.2 := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have p := envelopeNorthReach (C := C) (z.1, y) n (by
      intro k hk
      apply h
      · simp only [min_eq_right hyz]
        omega
      · simp only [max_eq_left hyz]
        have hkn : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
        dsimp [n] at hkn ⊢
        omega)
    simp only [hn] at p
    exact envelopeAvoidingReach_symm p

private lemma envelope_circuit_mem_parent {ε : LoopGeometry 0}
    (hε : EssentialChildGeometry ε envelopeParent) {z : ℤ × ℤ}
    (hz : z ∈ ε.circuit) : z ∈ diamond 16 := by
  exact hε.1 (ε.circuit_subset z hz)

private lemma envelope_parent_exterior_reach {ε : LoopGeometry 0}
    (hε : EssentialChildGeometry ε envelopeParent) :
    Relation.ReflTransGen (AvoidingColoringStep ε.circuit) (17, 17) ε.exterior := by
  have he : (17, 17) ∉ ε.enclosed := by
    intro he
    have hp : (17, 17) ∈ diamond 16 := hε.1 he
    norm_num [mem_diamond, latticeRadius] at hp
  by_contra hn
  exact he ((ε.separates (17, 17)).mpr (Or.inr hn))

private lemma envelope_central_escape {ε : LoopGeometry 0}
    (hε : EssentialChildGeometry ε envelopeParent)
    (hq : circuitHeight ε envelopeHeight = 2) :
    Relation.ReflTransGen (AvoidingColoringStep ε.circuit) (6, 0) ε.exterior := by
  have p₁ : Relation.ReflTransGen (AvoidingColoringStep ε.circuit)
      ((6, 0) : ℤ × ℤ) (6, 4) := by
    apply envelopeVerticalReach
    intro y hylo hyhi
    norm_num at hylo hyhi ⊢
    intro hc
    have hv := hε.2.2 (6, y) hc
    rw [hq] at hv
    interval_cases y <;>
      norm_num [envelopeHeight, envelopeLiftedHeight, envelopeCentralHeight,
        shiftedCone, repeatedConeHeight, latticeRadius, envelopePositiveCenter,
        envelopeNegativeCenter] at hv
  have p₂ : Relation.ReflTransGen (AvoidingColoringStep ε.circuit)
      ((6, 4) : ℤ × ℤ) (17, 4) := by
    apply envelopeHorizontalReach
    intro x hxlo hxhi
    norm_num at hxlo hxhi ⊢
    intro hc
    have hp : (x, 4) ∈ diamond 16 := envelope_circuit_mem_parent hε hc
    have hx0 : 0 ≤ x := by omega
    have hxle : x ≤ 12 := by
      rw [mem_diamond_iff_latticeRadius] at hp
      have hpZ : (x.natAbs : ℤ) + 4 ≤ 16 := by
        exact_mod_cast hp
      rw [Int.natAbs_of_nonneg hx0] at hpZ
      omega
    have hv := hε.2.2 (x, 4) hc
    rw [hq] at hv
    interval_cases x <;>
      norm_num [envelopeHeight, envelopeLiftedHeight, envelopeCentralHeight,
        shiftedCone, repeatedConeHeight, latticeRadius, envelopePositiveCenter,
        envelopeNegativeCenter] at hv
  have p₃ : Relation.ReflTransGen (AvoidingColoringStep ε.circuit)
      ((17, 4) : ℤ × ℤ) (17, 17) := by
    apply envelopeVerticalReach
    intro y hylo hyhi
    norm_num at hylo hyhi ⊢
    intro hc
    have hp : (17, y) ∈ diamond 16 := envelope_circuit_mem_parent hε hc
    rw [mem_diamond_iff_latticeRadius] at hp
    norm_num [latticeRadius] at hp
    omega
  exact (p₁.trans (p₂.trans p₃)).trans (envelope_parent_exterior_reach hε)

private lemma envelope_remote_escape {ε : LoopGeometry 0}
    (hε : EssentialChildGeometry ε envelopeParent)
    (hq : circuitHeight ε envelopeHeight = -2) :
    Relation.ReflTransGen (AvoidingColoringStep ε.circuit) (10, 0) ε.exterior := by
  have p₁ : Relation.ReflTransGen (AvoidingColoringStep ε.circuit)
      ((10, 0) : ℤ × ℤ) (17, 0) := by
    apply envelopeHorizontalReach
    intro x hxlo hxhi
    norm_num at hxlo hxhi ⊢
    intro hc
    have hp : (x, 0) ∈ diamond 16 := envelope_circuit_mem_parent hε hc
    have hx0 : 0 ≤ x := by omega
    have hxle : x ≤ 16 := by
      rw [mem_diamond_iff_latticeRadius] at hp
      have hpZ : (x.natAbs : ℤ) ≤ 16 := by
        exact_mod_cast hp
      rw [Int.natAbs_of_nonneg hx0] at hpZ
      exact hpZ
    have hv := hε.2.2 (x, 0) hc
    rw [hq] at hv
    interval_cases x <;>
      norm_num [envelopeHeight, envelopeLiftedHeight, envelopeCentralHeight,
        shiftedCone, repeatedConeHeight, latticeRadius, envelopePositiveCenter,
        envelopeNegativeCenter] at hv
  have p₂ : Relation.ReflTransGen (AvoidingColoringStep ε.circuit)
      ((17, 0) : ℤ × ℤ) (17, 17) := by
    apply envelopeVerticalReach
    intro y hylo hyhi
    norm_num at hylo hyhi ⊢
    intro hc
    have hp : (17, y) ∈ diamond 16 := envelope_circuit_mem_parent hε hc
    rw [mem_diamond_iff_latticeRadius] at hp
    norm_num [latticeRadius] at hp
    omega
  exact (p₁.trans p₂).trans (envelope_parent_exterior_reach hε)

/-- **The unqualified raw envelope property is false on a genuine unit-step
height.**  A positive-height candidate cannot enclose the central negative
circuit; a negative-height candidate cannot enclose the positive remote
circuit. -/
theorem not_essentialChildEnvelope_envelopeParent :
    ¬ EssentialChildEnvelope envelopeParent := by
  intro henv
  obtain ⟨ε, hε, hsub⟩ := henv envelopePositiveGeometry envelopeNegativeGeometry
    envelopePositiveGeometry_eligible envelopeNegativeGeometry_eligible
  have hraw := hε.2.1
  change |circuitHeight ε envelopeHeight - 0| = 2 at hraw
  have habs : |circuitHeight ε envelopeHeight| = 2 := by
    simpa using hraw
  rcases (abs_eq (by omega : (0 : ℤ) ≤ 2)).mp habs with hq | hq
  · have hzδ : (6, 0) ∈ envelopeNegativeGeometry.enclosed := by
      apply envelopeNegativeGeometry.circuit_subset
      change (6, 0) ∈ envelopeNegativeCircuit
      exact List.mem_append_left _ (mem_repeatedCircuit_iff.mpr (by
        norm_num [latticeRadius]))
    have hzε : (6, 0) ∈ ε.enclosed := hsub (Finset.mem_union.mpr (Or.inr hzδ))
    rcases (ε.separates (6, 0)).mp hzε with hc | hn
    · have hv := hε.2.2 (6, 0) hc
      rw [hq, envelopeHeight_eq_neg_two_of_radius_six (by
        norm_num [latticeRadius])] at hv
      norm_num at hv
    · exact hn (envelope_central_escape hε hq)
  · have hzγ : (10, 0) ∈ envelopePositiveGeometry.enclosed := by
      apply envelopePositiveGeometry.circuit_subset
      change (10, 0) ∈ envelopePositiveCircuit
      apply List.mem_append_right
      exact mem_envelopePositiveRemoteCircuit_iff.mpr (by
        norm_num [latticeRadius, envelopePositiveCenter])
    have hzε : (10, 0) ∈ ε.enclosed := hsub (Finset.mem_union.mpr (Or.inl hzγ))
    rcases (ε.separates (10, 0)).mp hzε with hc | hn
    · have hv := hε.2.2 (10, 0) hc
      rw [hq, envelopeHeight_eq_two_of_positive_remote (by
        norm_num [latticeRadius, envelopePositiveCenter])] at hv
      norm_num at hv
    · exact hn (envelope_remote_escape hε hq)

/-- The recursive one-descendant requirement already fails at its envelope
conjunct. This says nothing about descendants restricted to source-simple
children. -/
theorem not_essentialDescendantGeometry_one_envelopeParent :
    ¬ GenuineExplorationHistory.EssentialDescendantGeometry 1 envelopeParent := by
  intro hg
  exact not_essentialChildEnvelope_envelopeParent
    (GenuineExplorationHistory.essentialDescendantGeometry_succ hg).1

/-- The same raw parent retains the already-proved complete-catalogue height
uniqueness.  Envelope failure, not height ambiguity, is the obstruction. -/
theorem envelopeParent_heightUnique : EssentialChildHeightUnique envelopeParent :=
  RawChildUniqueness.essentialChildHeightUnique_raw envelopeParent

end
end SquareIce.RaySpinka.RawEnvelopeObstruction
