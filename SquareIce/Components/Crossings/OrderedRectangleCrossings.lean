import SquareIce.Components.Geometry.CircuitGeometry

/-!
# Ordered alternating crossings of the four rectangles

We use the side order of Duminil-Copin, Kozlowski, Lammers and Manolescu,
Definition 16.3 (arXiv:2603.06268v1). A horizontal crossing starts on the
left side, read from top to bottom. A vertical crossing starts on the top
side, read from left to right. We require the first sign to be positive
for the published count. We also define the odd prefix events needed in
the successive-pair argument.
-/

namespace SquareIce.OrderedRectangleCrossings

open Components

/-- Reversal preserves signed agreement paths. -/
theorem signedAgreementPath_reverse {h : ℤ × ℤ → ℤ} {sign : ℤ} {p : List (ℤ × ℤ)}
    (hp : SignedAgreementPath h sign p) : SignedAgreementPath h sign p.reverse := by
  constructor
  · apply List.forall_iff_forall_mem.mpr
    intro v hv
    exact List.forall_iff_forall_mem.mp hp.1 v (List.mem_reverse.mp hv)
  · rw [List.isChain_reverse]
    exact hp.2.imp fun _ _ huv => agreementDiagonal_symm huv

/-- Horizontal displacement for horizontal crossings and downward
displacement for vertical crossings. -/
def crossingProgress (d : Fin 4) (z : (ℤ × ℤ)) : ℤ :=
  if d = 0 ∨ d = 2 then z.1 else -z.2

/-- The order on the starting side is the order of these integers. -/
def crossingOrder (d : Fin 4) (z : (ℤ × ℤ)) : ℤ :=
  if d = 0 ∨ d = 2 then -z.2 else z.1

/-- The progress value of the starting side, relative to the centre. -/
def crossingStart (n : ℕ) (d : Fin 4) : ℤ :=
  if d = 0 ∨ d = 3 then (n : ℤ) else -(2 * (n : ℤ))

/-- The two strip inequalities are exactly membership in the existing
four rectangles. -/
lemma mem_crossingRectangle_iff {x z : (ℤ × ℤ)} {n : ℕ} (d : Fin 4) :
    integerToPlane z ∈ crossingRectangle x n d ↔
      (crossingStart n d ≤ crossingProgress d (z - x) ∧
        crossingProgress d (z - x) ≤ crossingStart n d + (n : ℤ)) ∧
      (-(24 * (n : ℤ)) ≤ crossingOrder d (z - x) ∧
        crossingOrder d (z - x) ≤ 24 * (n : ℤ)) := by
  fin_cases d <;>
    simp [crossingRectangle, crossingRectangleE, mem_translatedRectangle,
      integerToPlane, crossingProgress, crossingOrder, crossingStart] <;>
    norm_cast <;> omega

/-- A crossing from a specified vertex of the starting side, with the
allowed signed paths supplied by `allowed`. -/
def CrossesFrom (allowed : ℤ → List (ℤ × ℤ) → Prop) (x : ℤ × ℤ) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (z : (ℤ × ℤ)) : Prop :=
  ∃ (path : List (ℤ × ℤ)) (w : (ℤ × ℤ)),
    path.head? = some z ∧ path.getLast? = some w ∧
    crossingProgress d (z - x) = crossingStart n d ∧
    crossingProgress d (w - x) = crossingStart n d + (n : ℤ) ∧
    (∀ v ∈ path, integerToPlane v ∈ crossingRectangle x n d) ∧
    allowed sign path

/-- Ordered starts with the prescribed signs, for a given path predicate. -/
def HasOrderedCrossingsOn (allowed : ℤ → List (ℤ × ℤ) → Prop) (x : ℤ × ℤ) (n : ℕ)
    (d : Fin 4) (sign : ℤ) (m : ℕ) : Prop :=
  ∃ z : Fin m → ℤ × ℤ,
    StrictMono (fun i => crossingOrder d (z i - x)) ∧
    ∀ i : Fin m, CrossesFrom allowed x n d (if (i : ℕ) % 2 = 0 then sign else -sign) (z i)

lemma hasOrderedCrossingsOn_congr {p q : ℤ → List (ℤ × ℤ) → Prop} {x : ℤ × ℤ}
    {n m : ℕ} {d : Fin 4} {sign : ℤ}
    (heq : ∀ s path, (∀ v ∈ path, integerToPlane v ∈ crossingRectangle x n d) →
      (p s path ↔ q s path)) :
    HasOrderedCrossingsOn p x n d sign m ↔ HasOrderedCrossingsOn q x n d sign m := by
  have transfer {a b : ℤ → List (ℤ × ℤ) → Prop}
      (hab : ∀ s path, (∀ v ∈ path, integerToPlane v ∈ crossingRectangle x n d) →
        a s path → b s path)
      (hs : HasOrderedCrossingsOn a x n d sign m) : HasOrderedCrossingsOn b x n d sign m := by
    obtain ⟨z, hz, hpaths⟩ := hs
    refine ⟨z, hz, fun i => ?_⟩
    obtain ⟨path, w, hhead, hlast, hstart, hend, hsupp, hp⟩ := hpaths i
    exact ⟨path, w, hhead, hlast, hstart, hend, hsupp, hab _ _ hsupp hp⟩
  exact ⟨transfer (fun s path hsupp => (heq s path hsupp).mp),
    transfer (fun s path hsupp => (heq s path hsupp).mpr)⟩

/-- The exact side-ordered crossing event. With initial sign `1` and
length `2 * m`, this is the alternating event of Definition 16.3 for the
signed agreement graphs. Each start is tested for its own signed path to
the other side. -/
def HasOrderedCrossings (h : (ℤ × ℤ) → ℤ) (x : ℤ × ℤ) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (m : ℕ) : Prop :=
  HasOrderedCrossingsOn (SignedAgreementPath h) x n d sign m

lemma HasOrderedCrossings.prefix {h : (ℤ × ℤ) → ℤ} {x : (ℤ × ℤ)} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {a b : ℕ} (hab : a ≤ b) (hb : HasOrderedCrossings h x n d sign b) :
    HasOrderedCrossings h x n d sign a := by
  obtain ⟨z, hz, hpaths⟩ := hb
  exact ⟨z ∘ Fin.castLE hab, hz.comp (Fin.strictMono_castLE hab),
    fun i => hpaths (Fin.castLE hab i)⟩

lemma HasOrderedCrossings.dropFirst {h : (ℤ × ℤ) → ℤ} {x : ℤ × ℤ} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {m : ℕ} (hm : HasOrderedCrossings h x n d sign (m + 1)) :
    HasOrderedCrossings h x n d (-sign) m := by
  obtain ⟨z, hz, hpaths⟩ := hm
  refine ⟨z ∘ Fin.succ, hz.comp (fun _ _ hij => Fin.succ_lt_succ_iff.mpr hij), fun i => ?_⟩
  have hsign : (if (i.succ : ℕ) % 2 = 0 then sign else -sign) =
      (if (i : ℕ) % 2 = 0 then -sign else -(-sign)) := by
    rw [Fin.val_succ]
    split <;> split <;> omega
  simpa only [Function.comp_apply, hsign] using hpaths i.succ

lemma HasOrderedCrossings.length_le {h : (ℤ × ℤ) → ℤ} {x : (ℤ × ℤ)} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {m : ℕ} (hm : HasOrderedCrossings h x n d sign m) : m ≤ 48 * n + 1 := by
  obtain ⟨z, hz, hpaths⟩ := hm
  have hmem : ∀ i, crossingOrder d (z i - x) ∈ Finset.Icc (-(24 * (n : ℤ))) (24 * (n : ℤ)) := by
    intro i
    obtain ⟨path, w, hhead, hlast, hstart, hend, hsupport, hsigned⟩ := hpaths i
    have hzmem : z i ∈ path := List.mem_of_head? hhead
    exact Finset.mem_Icc.mpr ((mem_crossingRectangle_iff d).mp (hsupport _ hzmem)).2
  let starts : Fin m ↪ ↥(Finset.Icc (-(24 * (n : ℤ))) (24 * (n : ℤ))) :=
    ⟨fun i => ⟨crossingOrder d (z i - x), hmem i⟩,
      fun _ _ heq => hz.injective (congrArg Subtype.val heq)⟩
  have hcard := Fintype.card_le_of_injective starts starts.injective
  simp only [Fintype.card_fin, Fintype.card_coe, Int.card_Icc] at hcard
  omega

/-- The largest even length of an ordered crossing family starting with the
positive sign. -/
noncomputable def orderedCrossingCount (h : (ℤ × ℤ) → ℤ) (x : (ℤ × ℤ)) (n : ℕ)
    (d : Fin 4) : ℕ := by
  classical
  exact 2 * Nat.findGreatest (fun j => HasOrderedCrossings h x n d 1 (2 * j)) (24 * n)

theorem le_orderedCrossingCount_iff (h : (ℤ × ℤ) → ℤ) (x : (ℤ × ℤ)) (n : ℕ)
    (d : Fin 4) (j : ℕ) :
    2 * j ≤ orderedCrossingCount h x n d ↔ HasOrderedCrossings h x n d 1 (2 * j) := by
  classical
  constructor
  · intro hj
    let p := fun k => HasOrderedCrossings h x n d 1 (2 * k)
    have h0 : p 0 := ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    have hp : p (Nat.findGreatest p (24 * n)) := Nat.findGreatest_spec (Nat.zero_le _) h0
    exact HasOrderedCrossings.prefix hj hp
  · intro hj
    have hjn := hj.length_le
    have hle : j ≤ 24 * n := by omega
    exact Nat.mul_le_mul_left 2 (Nat.le_findGreatest hle hj)

/-- Starting with either sign costs at most two crossings when we pass to
the published count. We delete the first crossing if its sign is negative,
then take the longest even prefix. -/
theorem le_two_add_orderedCrossingCount {h : (ℤ × ℤ) → ℤ} {x : ℤ × ℤ} {n m : ℕ}
    {d : Fin 4} {sign : ℤ} (hsign : sign = 1 ∨ sign = -1)
    (hm : HasOrderedCrossings h x n d sign m) : m ≤ 2 + orderedCrossingCount h x n d := by
  have bound {a : ℕ} (ha : HasOrderedCrossings h x n d 1 a) :
      a ≤ 1 + orderedCrossingCount h x n d := by
    have ha' := ha.prefix (show 2 * (a / 2) ≤ a by omega)
    have hb := (le_orderedCrossingCount_iff h x n d (a / 2)).mpr ha'
    omega
  rcases hsign with rfl | rfl
  · have hb := bound hm
    omega
  · cases m with
    | zero => omega
    | succ a =>
        have hp : HasOrderedCrossings h x n d 1 a := by
          simpa only [neg_neg] using hm.dropFirst
        have hb := bound hp
        omega

/-- The rectangle count at the scale used in the manuscript. -/
noncomputable def actualOrderedCrossingZ (ω : Environment) (x : (ℤ × ℤ)) (t : ℝ)
    (d : Fin 4) : ℕ :=
  orderedCrossingCount (normalizedHeight ω) x (crossingN t) d

theorem le_actualOrderedCrossingZ_iff (ω : Environment) (x : (ℤ × ℤ)) (t : ℝ)
    (d : Fin 4) (j : ℕ) :
    2 * j ≤ actualOrderedCrossingZ ω x t d ↔
      HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d 1 (2 * j) :=
  le_orderedCrossingCount_iff _ _ _ _ _

/-- Ordered crossings in a real rectangle of width `w` in the crossing
direction and length `ℓ` along the starting side. The starting side is at
progress `a` and starts are read in increasing order from `b`. -/
def HasOrderedCrossingsInRectangle (h : (ℤ × ℤ) → ℤ) (d : Fin 4)
    (a b w ℓ : ℝ) (sign : ℤ) (m : ℕ) : Prop :=
  ∃ z : Fin m → ℤ × ℤ, StrictMono (fun i => crossingOrder d (z i)) ∧
    ∀ i, ∃ (path : List (ℤ × ℤ)) (v : ℤ × ℤ),
      path.head? = some (z i) ∧ path.getLast? = some v ∧
      (crossingProgress d (z i) : ℝ) = a ∧ (crossingProgress d v : ℝ) = a + w ∧
      (∀ u ∈ path, (crossingProgress d u : ℝ) ∈ Set.Icc a (a + w) ∧
        (crossingOrder d u : ℝ) ∈ Set.Icc b (b + ℓ)) ∧
      SignedAgreementPath h (if (i : ℕ) % 2 = 0 then sign else -sign) path

/-- The four lattice rectangles used to count nested interfaces have width
`n` and starting-side length `48 * n` in the real-rectangle convention. -/
theorem HasOrderedCrossings.in_realRectangle {h : (ℤ × ℤ) → ℤ} {x : ℤ × ℤ}
    {n : ℕ} {d : Fin 4} {sign : ℤ} {m : ℕ} (H : HasOrderedCrossings h x n d sign m) :
    HasOrderedCrossingsInRectangle h d (↑(crossingProgress d x + crossingStart n d) : ℝ)
      (↑(crossingOrder d x - 24 * (n : ℤ)) : ℝ) n (48 * (n : ℝ)) sign m := by
  obtain ⟨z, hz, hpaths⟩ := H
  have hp (u : ℤ × ℤ) : crossingProgress d (u - x) =
      crossingProgress d u - crossingProgress d x := by
    unfold crossingProgress
    split <;> simp
    omega
  have ho (u : ℤ × ℤ) : crossingOrder d (u - x) =
      crossingOrder d u - crossingOrder d x := by
    unfold crossingOrder
    split <;> simp
    omega
  refine ⟨z, fun i j hij => ?_, fun i => ?_⟩
  · have hij' := hz hij
    change crossingOrder d (z i - x) < crossingOrder d (z j - x) at hij'
    simpa only [ho, sub_lt_sub_iff_right] using hij'
  · obtain ⟨path, w, hhead, hlast, hstart, hend, hsupp, hpath⟩ := hpaths i
    refine ⟨path, w, hhead, hlast, ?_, ?_, ?_, hpath⟩
    · have hi : crossingProgress d (z i) = crossingProgress d x + crossingStart n d := by
        rw [hp] at hstart
        omega
      exact_mod_cast hi
    · have he : crossingProgress d w = crossingProgress d x + crossingStart n d + (n : ℤ) := by
        rw [hp] at hend
        omega
      exact_mod_cast he
    · intro u hu
      have hm := (mem_crossingRectangle_iff d).mp (hsupp u hu)
      rw [hp, ho] at hm
      have hm' :
          (crossingProgress d x + crossingStart n d ≤ crossingProgress d u ∧
            crossingProgress d u ≤ crossingProgress d x + crossingStart n d + (n : ℤ)) ∧
          (crossingOrder d x - 24 * (n : ℤ) ≤ crossingOrder d u ∧
            crossingOrder d u ≤ crossingOrder d x - 24 * (n : ℤ) + 48 * (n : ℤ)) := by
        omega
      simp only [Set.mem_Icc]
      exact_mod_cast hm'

/-- Centre of an aspect-48 rectangle containing all the lattice paths of
the real rectangle of width `w` and aspect ratio at most 48. -/
noncomputable def rectangleComparisonCenter (d : Fin 4) (a b w : ℝ) : ℤ × ℤ :=
  let p := ⌊a⌋ - crossingStart ⌊w⌋₊ d
  let q := ⌈b⌉ + 24 * (⌊w⌋₊ : ℤ)
  if d = 0 ∨ d = 2 then (p, -q) else (q, -p)

/-- A nonempty crossing family forces the progress endpoints to be integral.
Rounding the transverse lower endpoint up retains all lattice vertices, so
the same family crosses one of the aspect-48 rectangles. -/
theorem hasOrderedCrossings_of_realRectangle {h : (ℤ × ℤ) → ℤ} {d : Fin 4}
    {a b w ℓ : ℝ} (hw : 0 ≤ w) (hℓ : ℓ ≤ 48 * w) {sign : ℤ} {m : ℕ}
    (hm : HasOrderedCrossingsInRectangle h d a b w ℓ sign m) :
    HasOrderedCrossings h (rectangleComparisonCenter d a b w) ⌊w⌋₊ d sign m := by
  by_cases hm0 : m = 0
  · subst m
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  obtain ⟨z, hz, hpaths⟩ := hm
  let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
  obtain ⟨_, v, _, _, hza, hvw, _, _⟩ := hpaths i₀
  let Δ := crossingProgress d v - crossingProgress d (z i₀)
  have hΔ : (Δ : ℝ) = w := by
    simp only [Δ, Int.cast_sub, hza, hvw, add_sub_cancel_left]
  have hΔ0 : 0 ≤ Δ := by exact_mod_cast (hΔ.symm ▸ hw)
  have hΔcast : (Δ.toNat : ℝ) = (Δ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hΔ0
  let n := ⌊w⌋₊
  have hn : (n : ℝ) = w := by
    change (⌊w⌋₊ : ℝ) = w
    rw [← hΔ, ← hΔcast, Nat.floor_natCast]
  have ha : (⌊a⌋ : ℝ) = a := by rw [← hza, Int.floor_intCast]
  let x := rectangleComparisonCenter d a b w
  have haxes : crossingProgress d x = ⌊a⌋ - crossingStart n d ∧
      crossingOrder d x = ⌈b⌉ + 24 * (n : ℤ) := by
    by_cases hd : d = 0 ∨ d = 2 <;>
      simp [x, n, rectangleComparisonCenter, crossingProgress, crossingOrder, hd]
  have hprogress (u : ℤ × ℤ) :
      crossingProgress d (u - x) = crossingProgress d u - crossingProgress d x := by
    by_cases hd : d = 0 ∨ d = 2
    · simp [crossingProgress, hd]
    · simp [crossingProgress, hd]
      omega
  have horder (u : ℤ × ℤ) :
      crossingOrder d (u - x) = crossingOrder d u - crossingOrder d x := by
    by_cases hd : d = 0 ∨ d = 2
    · simp [crossingOrder, hd]
      omega
    · simp [crossingOrder, hd]
  change HasOrderedCrossings h x n d sign m
  refine ⟨z, fun i j hij => ?_, fun i => ?_⟩
  · change crossingOrder d (z i - x) < crossingOrder d (z j - x)
    simpa only [horder, sub_lt_sub_iff_right] using hz hij
  · obtain ⟨path, e, hhead, hlast, hstart, hend, hsupp, hp⟩ := hpaths i
    have hstart' : crossingProgress d (z i) = ⌊a⌋ := by exact_mod_cast hstart.trans ha.symm
    have hendCast : (crossingProgress d e : ℝ) = (⌊a⌋ : ℝ) + (n : ℝ) := by rwa [ha, hn]
    have hend' : crossingProgress d e = ⌊a⌋ + (n : ℤ) := by exact_mod_cast hendCast
    refine ⟨path, e, hhead, hlast, ?_, ?_, ?_, hp⟩
    · rw [hprogress, hstart', haxes.1]
      omega
    · rw [hprogress, hend', haxes.1]
      omega
    · intro u hu
      obtain ⟨⟨hup, huq⟩, ⟨hul, hur⟩⟩ := hsupp u hu
      have ha' : ⌊a⌋ ≤ crossingProgress d u := by exact_mod_cast (ha.trans_le hup)
      have hb' : crossingProgress d u ≤ ⌊a⌋ + (n : ℤ) := by
        exact_mod_cast (show (crossingProgress d u : ℝ) ≤ (⌊a⌋ : ℝ) + (n : ℝ) by rwa [ha, hn])
      have hl' : ⌈b⌉ ≤ crossingOrder d u := Int.ceil_le.mpr hul
      have hr' : crossingOrder d u ≤ ⌈b⌉ + 48 * (n : ℤ) := by
        exact_mod_cast (show (crossingOrder d u : ℝ) ≤ (⌈b⌉ : ℝ) + 48 * (n : ℝ) by
          rw [hn]
          linarith [Int.le_ceil b])
      rw [mem_crossingRectangle_iff d, hprogress, horder, haxes.1, haxes.2]
      omega

/-- Maximum even length of a positive-first crossing family in the real
rectangle. -/
noncomputable def realOrderedCrossingCount (h : (ℤ × ℤ) → ℤ) (d : Fin 4)
    (a b w ℓ : ℝ) : ℕ := by
  classical
  exact 2 * Nat.findGreatest (fun m => HasOrderedCrossingsInRectangle h d a b w ℓ 1 (2 * m))
    (24 * ⌊w⌋₊)

theorem le_realOrderedCrossingCount_iff (h : (ℤ × ℤ) → ℤ) (d : Fin 4)
    {a b w ℓ : ℝ} (hw : 0 ≤ w) (hℓ : ℓ ≤ 48 * w) (m : ℕ) :
    2 * m ≤ realOrderedCrossingCount h d a b w ℓ ↔
      HasOrderedCrossingsInRectangle h d a b w ℓ 1 (2 * m) := by
  classical
  let p := fun j => HasOrderedCrossingsInRectangle h d a b w ℓ 1 (2 * j)
  have h0 : p 0 := ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hp : p (Nat.findGreatest p (24 * ⌊w⌋₊)) := Nat.findGreatest_spec (Nat.zero_le _) h0
  constructor
  · intro hm
    obtain ⟨z, hz, hpaths⟩ := hp
    change 2 * m ≤ 2 * Nat.findGreatest p (24 * ⌊w⌋₊) at hm
    refine ⟨z ∘ Fin.castLE hm, hz.comp (Fin.strictMono_castLE hm), fun i => ?_⟩
    exact hpaths (Fin.castLE hm i)
  · intro hm
    have hlength := (hasOrderedCrossings_of_realRectangle hw hℓ hm).length_le
    have hbound : m ≤ 24 * ⌊w⌋₊ := by omega
    exact Nat.mul_le_mul_left 2 (Nat.le_findGreatest hbound hm)

/-- Every vertex of any of the four rectangles is in this finite box. -/
lemma mem_centeredFaceBox_of_mem_crossingRectangle {x z : (ℤ × ℤ)} {n : ℕ}
    {d : Fin 4} (hz : integerToPlane z ∈ crossingRectangle x n d) :
    z ∈ centeredFaceBox x (24 * n) := by
  have h := abs_coordinate_sub_le_of_mem_crossingRectangle hz
  simp only [integerToPlane, abs_le] at h
  rw [mem_centeredFaceBox]
  push_cast
  exact_mod_cast h

private lemma signedAgreementPath_congr {h g : (ℤ × ℤ) → ℤ} {sign : ℤ} {p : List (ℤ × ℤ)}
    (heq : ∀ v ∈ p, h v = g v) (hp : SignedAgreementPath h sign p) :
    SignedAgreementPath g sign p := by
  constructor
  · rw [List.forall_iff_forall_mem]
    intro v hv
    have hs := List.forall_iff_forall_mem.mp hp.1 v hv
    simpa only [evenSpin, heq v hv] using hs
  · apply List.IsChain.imp_of_mem_imp _ hp.2
    intro u v hu hv hadj
    simpa only [AgreementDiagonal, evenSpin, heq u hu, heq v hv] using hadj

/-- The vertices of one witnessing family determine that its ordered
crossings persist under changes elsewhere. -/
theorem HasOrderedCrossingsInRectangle.exists_finite_witness
    {h : (ℤ × ℤ) → ℤ} {d : Fin 4} {a b w ℓ : ℝ} {sign : ℤ} {m : ℕ}
    (hm : HasOrderedCrossingsInRectangle h d a b w ℓ sign m) :
    ∃ s : Finset (ℤ × ℤ), ∀ g : (ℤ × ℤ) → ℤ, (∀ v ∈ s, h v = g v) →
      HasOrderedCrossingsInRectangle g d a b w ℓ sign m := by
  classical
  obtain ⟨z, hz, hpaths⟩ := hm
  choose path endpt hhead hlast hstart hend hsupp hsign using hpaths
  refine ⟨Finset.univ.biUnion (fun i => (path i).toFinset), fun g hg => ⟨z, hz, fun i => ?_⟩⟩
  refine ⟨path i, endpt i, hhead i, hlast i, hstart i, hend i, hsupp i, ?_⟩
  apply signedAgreementPath_congr _ (hsign i)
  intro v hv
  exact hg v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr hv⟩)

/-- The ordered events depend only on the heights in the rectangle. -/
theorem hasOrderedCrossings_congr {h g : (ℤ × ℤ) → ℤ} {x : (ℤ × ℤ)} {n m : ℕ}
    {d : Fin 4} {sign : ℤ}
    (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n d → h v = g v) :
    HasOrderedCrossings h x n d sign m ↔ HasOrderedCrossings g x n d sign m := by
  apply hasOrderedCrossingsOn_congr
  intro s path hsupp
  exact ⟨signedAgreementPath_congr (fun v hv => heq v (hsupp v hv)),
    signedAgreementPath_congr (fun v hv => (heq v (hsupp v hv)).symm)⟩

private lemma evenSpin_height_add_two (h : (ℤ × ℤ) → ℤ) (z : ℤ × ℤ) :
    evenSpin (fun v => h v + 2) z = -evenSpin h z := by
  unfold evenSpin
  rw [show (h z + 2) / 2 = h z / 2 + 1 by omega, signPow_succ]

private lemma signedAgreementPath_height_add_two (h : (ℤ × ℤ) → ℤ) (s : ℤ)
    (path : List (ℤ × ℤ)) :
    SignedAgreementPath (fun z => h z + 2) s path ↔ SignedAgreementPath h (-s) path := by
  have hdiag : AgreementDiagonal (fun z => h z + 2) = AgreementDiagonal h := by
    funext u v
    simp only [AgreementDiagonal, evenSpin_height_add_two, neg_inj]
  simp only [SignedAgreementPath, hdiag, evenSpin_height_add_two, neg_eq_iff_eq_neg]

/-- Adding two to the entire height reverses the starting sign of the
ordered event and preserves its order and all path witnesses. -/
theorem hasOrderedCrossings_height_add_two_iff (h : (ℤ × ℤ) → ℤ) (x : ℤ × ℤ)
    (n : ℕ) (d : Fin 4) (sign : ℤ) (m : ℕ) :
    HasOrderedCrossings (fun z => h z + 2) x n d sign m ↔
      HasOrderedCrossings h x n d (-sign) m := by
  have hchange : SignedAgreementPath (fun z => h z + 2) =
      (fun s path => SignedAgreementPath h (-s) path) := by
    funext s path
    exact propext (signedAgreementPath_height_add_two h s path)
  simp only [HasOrderedCrossings, hchange, HasOrderedCrossingsOn, CrossesFrom, apply_ite Neg.neg]

end SquareIce.OrderedRectangleCrossings
