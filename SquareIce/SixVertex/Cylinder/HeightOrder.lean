import SquareIce.SixVertex.Cylinder.Height
import Mathlib.Combinatorics.SetFamily.FourFunctions

set_option autoImplicit false
set_option warningAsError true

/-!
# Conditioned height comparison on the finite square-ice cylinder

The width is `N + 1`, and `m` is the number of vertex rows. Faces are
indexed by `Fin (N + 1) × Fin (m + 1)`. We establish the exact correspondence
between unit-jump heights with a prescribed value at the bottom face in
column zero and the existing balanced arrow configurations.

`cylinderHeightFinset N m k a` consists of the heights of those actual ice
configurations, shifted to have value `a` at that face.
`conditionedCylinderHeights` fixes the height outside the face set `D`.
We compare its normalized sums from ordered values on outside faces
adjacent to `D`, and prove the height-reflection inequality.

Source: Duminil-Copin, Karrila, Manolescu and Oulamara,
DOI 10.4171/JEMS/1436, Section 4.1, proof of Proposition 4.1.
The finite comparison uses Mathlib's `four_functions_theorem`,
`Mathlib/Combinatorics/SetFamily/FourFunctions.lean`, at the project's
pinned Mathlib revision.
-/

open Finset
open SquareIce.Environment.Torus.SixVertexBridge
open scoped BigOperators FinsetFamily

namespace SquareIce.Environment.Torus.SixVertexRowTrace
noncomputable section

variable {N m k : ℕ}

private theorem height_next (ω : CylinderSectorConfig (N+1) m k) (hhalf : 2*k=N+1)
    (i : Fin (N+1)) (j : Fin (m+1)) :
    ω.height (nxt i).val j = ω.height ((i.val : ℤ)+1) j := by
  by_cases hi : i = Fin.last N
  · subst i
    have h := ω.height_period 0 j
    simp only [zero_add] at h
    simp only [nxt,finRotate_last,Fin.val_zero,Fin.val_last,Nat.cast_zero]
    have hc : ((N : ℤ)+1) = ((N+1 : ℕ):ℤ) := by omega
    rw [hc]
    omega
  · have hc : ((nxt i).val : ℤ) = (i.val : ℤ)+1 := by
      exact_mod_cast (coe_finRotate_of_ne_last hi)
    rw [hc]

def CylinderSectorConfig.heightFunction (ω : CylinderSectorConfig (N+1) m k) :
    Fin (N+1) → Fin (m+1) → ℤ := fun i j => ω.height i.val j

theorem CylinderSectorConfig.heightFunction_east (ω : CylinderSectorConfig (N+1) m k)
    (hhalf : 2*k=N+1) (i : Fin (N+1)) (j : Fin (m+1)) :
    ω.heightFunction (nxt i) j - ω.heightFunction i j =
      1-2*toInt (decide (i ∈ (ω.1 j).1)) := by
  dsimp only [CylinderSectorConfig.heightFunction]
  rw [height_next ω hhalf,ω.height_east]
  simp only [CylinderSectorConfig.east,cylinderColumn_cast]

theorem CylinderSectorConfig.heightFunction_north {ω : CylinderSectorConfig (N+1) m k}
    (hω : ω.IceRule) (i : Fin (N+1)) (j : Fin m) :
    ω.heightFunction i j.succ - ω.heightFunction i j.castSucc =
      2*toInt (ω.2 j (prv i))-1 := by
  dsimp only [CylinderSectorConfig.heightFunction]
  rw [CylinderSectorConfig.height_north hω]
  simp only [CylinderSectorConfig.north,cylinderColumn_cast]

def IsCylinderHeight (f : Fin (N+1) → Fin (m+1) → ℤ) : Prop :=
  (∀ i j, |f (nxt i) j-f i j|=1) ∧
    ∀ i (j : Fin m), |f i j.succ-f i j.castSucc|=1

theorem CylinderSectorConfig.isCylinderHeight {ω : CylinderSectorConfig (N+1) m k}
    (hω : ω.IceRule) (hhalf : 2*k=N+1) : IsCylinderHeight ω.heightFunction := by
  constructor
  · intro i j
    rw [ω.heightFunction_east hhalf]
    cases decide (i ∈ (ω.1 j).1) <;> norm_num [toInt]
  · intro i j
    rw [CylinderSectorConfig.heightFunction_north hω]
    cases ω.2 j (prv i) <;> norm_num [toInt]

private def heightRow (f : Fin (N+1) → Fin (m+1) → ℤ) (j : Fin (m+1)) : Finset (Fin (N+1)) :=
  univ.filter fun i => f (nxt i) j-f i j = -1

private theorem heightRow_step {f : Fin (N+1) → Fin (m+1) → ℤ}
    (hf : IsCylinderHeight f) (i : Fin (N+1)) (j : Fin (m+1)) :
    f (nxt i) j-f i j = 1-2*toInt (decide (i ∈ heightRow f j)) := by
  have h := (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp (hf.1 i j)
  simp only [heightRow,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases h with h | h <;> rw [h] <;> norm_num [toInt]

private theorem heightRow_card {f : Fin (N+1) → Fin (m+1) → ℤ}
    (hf : IsCylinderHeight f) (hhalf : 2*k=N+1) (j : Fin (m+1)) :
    (heightRow f j).card = k := by
  have hsum : (∑ i : Fin (N+1), (f (nxt i) j-f i j))=0 := by
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (finRotate (N+1)) (fun i => f i j))
  simp_rw [heightRow_step hf] at hsum
  have hcount : (∑ i : Fin (N+1), toInt (decide (i ∈ heightRow f j))) =
      ((heightRow f j).card : ℤ) := by
    simp only [toInt_decide_mem,←Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,hcount] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  omega

private theorem heightNorth_step {f : Fin (N+1) → Fin (m+1) → ℤ}
    (hf : IsCylinderHeight f) (i : Fin (N+1)) (j : Fin m) :
    2*toInt (decide (f i j.succ-f i j.castSucc=1))-1 = f i j.succ-f i j.castSucc := by
  rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp (hf.2 i j) with h | h
  <;> rw [h] <;> norm_num [toInt]

private def configOfHeight {f : Fin (N+1) → Fin (m+1) → ℤ}
    (hf : IsCylinderHeight f) (hhalf : 2*k=N+1) : CylinderSectorConfig (N+1) m k :=
  (fun j => ⟨heightRow f j,heightRow_card hf hhalf j⟩,
    fun j i => decide (f (nxt i) j.succ-f (nxt i) j.castSucc=1))

private theorem configOfHeight_iceRule {f : Fin (N+1) → Fin (m+1) → ℤ}
    (hf : IsCylinderHeight f) (hhalf : 2*k=N+1) : (configOfHeight hf hhalf).IceRule := by
  intro j i
  have hprv : nxt (prv i) = i := (finRotate (N+1)).apply_symm_apply i
  have hleft := heightNorth_step hf i j
  have hright := heightNorth_step hf (nxt i) j
  have hbelow := heightRow_step hf i j.castSucc
  have habove := heightRow_step hf i j.succ
  change toInt (decide (f (nxt i) j.succ-f (nxt i) j.castSucc=1)) =
    toInt (decide (f (nxt (prv i)) j.succ-f (nxt (prv i)) j.castSucc=1)) +
      toInt (decide (i ∈ heightRow f j.castSucc)) - toInt (decide (i ∈ heightRow f j.succ))
  rw [hprv]
  omega

private theorem configOfHeight_height {f : Fin (N+1) → Fin (m+1) → ℤ}
    (hf : IsCylinderHeight f) (hhalf : 2*k=N+1) :
    (configOfHeight hf hhalf).heightFunction = fun i j => f i j-f 0 0 := by
  let ω := configOfHeight hf hhalf
  let g (i : ℤ) (j : Fin (m+1)) := f (cylinderColumn (N+1) i) j-f 0 0
  have h0 : g 0 0=0 := by simp only [g,←show ((0 : Fin (N+1)).val : ℤ)=0 from rfl,cylinderColumn_cast,sub_self]
  have he (i : ℤ) (j : Fin (m+1)) : g (i+1) j-g i j=ω.east i j := by
    dsimp only [g]
    rw [cylinderColumn_succ]
    change _ = 1-2*toInt (decide (cylinderColumn (N+1) i ∈ heightRow f j))
    have h := heightRow_step hf (cylinderColumn (N+1) i) j
    omega
  have hn (i : ℤ) (j : Fin m) : g i j.succ-g i j.castSucc=ω.north i j := by
    have hprv : nxt (prv (cylinderColumn (N+1) i)) = cylinderColumn (N+1) i :=
      (finRotate (N+1)).apply_symm_apply _
    change _ = 2*toInt (decide (f (nxt (prv (cylinderColumn (N+1) i))) j.succ-
      f (nxt (prv (cylinderColumn (N+1) i))) j.castSucc=1))-1
    rw [hprv]
    have h := heightNorth_step hf (cylinderColumn (N+1) i) j
    dsimp only [g]
    omega
  have h := ω.height_unique (configOfHeight_iceRule hf hhalf) h0 he hn
  funext i j
  have hi := congrFun (congrFun h (i.val : ℤ)) j
  simpa only [g,cylinderColumn_cast,CylinderSectorConfig.heightFunction] using hi.symm

theorem CylinderSectorConfig.heightFunction_injective (hhalf : 2*k=N+1)
    {ω ξ : CylinderSectorConfig (N+1) m k} (hω : ω.IceRule) (hξ : ξ.IceRule)
    (heq : ω.heightFunction=ξ.heightFunction) : ω=ξ := by
  apply Prod.ext
  · funext j
    apply Subtype.ext
    ext i
    have h1 := ω.heightFunction_east hhalf i j
    have h2 := ξ.heightFunction_east hhalf i j
    rw [heq] at h1
    by_cases ha : i ∈ (ω.1 j).1 <;> by_cases hb : i ∈ (ξ.1 j).1
    <;> simp [ha,hb,toInt] at * <;> omega
  · funext j i
    have h1 := CylinderSectorConfig.heightFunction_north hω (nxt i) j
    have h2 := CylinderSectorConfig.heightFunction_north hξ (nxt i) j
    have hprv : prv (nxt i)=i := (finRotate (N+1)).symm_apply_apply i
    rw [hprv,heq] at h1
    rw [hprv] at h2
    cases hωi : ω.2 j i <;> cases hξi : ξ.2 j i <;> simp [hωi,hξi,toInt] at * <;> omega

def cylinderHeightFinset (N m k : ℕ) (a : ℤ) :
    Finset (Fin (N+1) → Fin (m+1) → ℤ) := by
  classical
  exact (univ : Finset {ω : CylinderSectorConfig (N+1) m k // ω.IceRule}).image
    (fun ω i j => a+ω.1.heightFunction i j)

theorem mem_cylinderHeightFinset_iff (hhalf : 2*k=N+1) (a : ℤ)
    {f : Fin (N+1) → Fin (m+1) → ℤ} :
    f ∈ cylinderHeightFinset N m k a ↔ f 0 0=a ∧ IsCylinderHeight f := by
  classical
  constructor
  · intro hf
    obtain ⟨ω,_,rfl⟩ := Finset.mem_image.mp hf
    constructor
    · simp [CylinderSectorConfig.heightFunction]
    · have h := CylinderSectorConfig.isCylinderHeight ω.2 hhalf
      constructor
      · intro i j
        simpa only [add_sub_add_left_eq_sub] using h.1 i j
      · intro i j
        simpa only [add_sub_add_left_eq_sub] using h.2 i j
  · rintro ⟨h0,hf⟩
    apply Finset.mem_image.mpr
    refine ⟨⟨configOfHeight hf hhalf,configOfHeight_iceRule hf hhalf⟩,Finset.mem_univ _,?_⟩
    funext i j
    rw [configOfHeight_height hf hhalf]
    change a+(f i j-f 0 0)=f i j
    omega

theorem cylinderHeightFinset_card (hhalf : 2*k=N+1) (a : ℤ) :
    (cylinderHeightFinset N m k a).card =
      Nat.card {ω : CylinderSectorConfig (N+1) m k // ω.IceRule} := by
  classical
  rw [Nat.card_eq_fintype_card]
  change (Finset.image _ univ).card = _
  rw [Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro ω ξ heq
    apply Subtype.ext
    apply CylinderSectorConfig.heightFunction_injective hhalf ω.2 ξ.2
    funext i j
    have h := congrFun (congrFun heq i) j
    dsimp only at h
    omega


/-- The exact height correspondence on the actual balanced ice ensemble. -/
def cylinderHeightEquiv (hhalf : 2*k=N+1) (a : ℤ) :
    {ω : CylinderSectorConfig (N+1) m k // ω.IceRule} ≃ cylinderHeightFinset N m k a := by
  classical
  refine Equiv.ofBijective (fun ω =>
    ⟨fun i j => a+ω.1.heightFunction i j,Finset.mem_image.mpr ⟨ω,Finset.mem_univ _,rfl⟩⟩) ⟨?_,?_⟩
  · intro ω ξ heq
    apply Subtype.ext
    apply CylinderSectorConfig.heightFunction_injective hhalf ω.2 ξ.2
    funext i j
    have h := congrFun (congrFun (congrArg Subtype.val heq) i) j
    dsimp only at h
    omega
  · intro f
    obtain ⟨ω,_,hω⟩ := Finset.mem_image.mp f.2
    exact ⟨ω,Subtype.ext hω⟩

@[simp] theorem cylinderHeightEquiv_apply (hhalf : 2*k=N+1) (a : ℤ)
    (ω : {ω : CylinderSectorConfig (N+1) m k // ω.IceRule})
    (i : Fin (N+1)) (j : Fin (m+1)) :
    (cylinderHeightEquiv hhalf a ω).1 i j=a+ω.1.heightFunction i j := rfl


/-- Unit height increments determine the parity from the value at the anchor. -/
theorem unit_height_parity {f : Fin (N+1) → Fin (m+1) → ℤ}
    (hf : IsCylinderHeight f) (i : Fin (N+1)) (j : Fin (m+1)) :
    f i j ≡ f 0 0+(i.val : ℤ)+(j.val : ℤ) [ZMOD 2] := by
  have hb (j : Fin (m+1)) : f 0 j ≡ f 0 0+(j.val : ℤ) [ZMOD 2] := by
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp (hf.2 0 j) with h | h
      <;> simp only [Int.ModEq] at ih ⊢
      <;> simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at *
      <;> omega
  induction i using Fin.induction with
  | zero => simpa using hb j
  | succ i ih =>
    have hnxt : nxt i.castSucc=i.succ := by simp [nxt]
    have hs := hf.1 i.castSucc j
    rw [hnxt] at hs
    rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hs with h | h
    <;> simp only [Int.ModEq] at ih ⊢
    <;> simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at *
    <;> omega

private theorem abs_max_min_unit {a b c d : ℤ}
    (hac : a ≡ c [ZMOD 2]) (hbd : b ≡ d [ZMOD 2])
    (hab : |a-b|=1) (hcd : |c-d|=1) :
    |max a c-max b d|=1 ∧ |min a c-min b d|=1 := by
  have hac' : a%2=c%2 := hac
  have hbd' : b%2=d%2 := hbd
  rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hab with hab | hab
  <;> rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hcd with hcd | hcd
  <;> rcases le_total a c with h | h <;> rcases le_total b d with k | k
  <;> simp [h,k,abs_eq (by omega : (0 : ℤ) ≤ 1)]
  all_goals omega

private theorem finite_uniform_holley {α : Type*} [DistribLattice α]
    (s t : Finset α) (hs : s.Nonempty) (ht : t.Nonempty)
    (hst : ∀ a ∈ s, ∀ b ∈ t, a ⊓ b ∈ s ∧ a ⊔ b ∈ t)
    (F : α → ℝ) (hF0 : 0 ≤ F) (hF : Monotone F) :
    (∑ a ∈ s,F a)/(s.card : ℝ) ≤ (∑ a ∈ t,F a)/(t.card : ℝ) := by
  classical
  let f1 : α → ℝ := fun x => if x ∈ t then 1 else 0
  let f2 : α → ℝ := fun x => if x ∈ s then F x else 0
  let f3 : α → ℝ := fun x => if x ∈ s then 1 else 0
  let f4 : α → ℝ := fun x => if x ∈ t then F x else 0
  have hf1 : 0 ≤ f1 := by intro x; dsimp [f1]; split <;> norm_num
  have hf2 : 0 ≤ f2 := by
    intro x; dsimp [f2]; split
    · exact hF0 x
    · exact le_rfl
  have hf3 : 0 ≤ f3 := by intro x; dsimp [f3]; split <;> norm_num
  have hf4 : 0 ≤ f4 := by
    intro x; dsimp [f4]; split
    · exact hF0 x
    · exact le_rfl
  have hprod (a b : α) : f1 a*f2 b ≤ f3 (a ⊓ b)*f4 (a ⊔ b) := by
    by_cases ha : a ∈ t
    · by_cases hb : b ∈ s
      · obtain ⟨hmin,hmax⟩ := hst b hb a ha
        rw [inf_comm] at hmin
        rw [sup_comm] at hmax
        simp only [f1,f2,f3,f4,if_pos ha,if_pos hb,if_pos hmin,if_pos hmax,one_mul]
        exact hF le_sup_right
      · simp only [f1,f2,if_neg hb,mul_zero]
        exact mul_nonneg (hf3 _) (hf4 _)
    · simp only [f1,if_neg ha,zero_mul]
      exact mul_nonneg (hf3 _) (hf4 _)
  have hh := four_functions_theorem f1 f2 f3 f4 hf1 hf2 hf3 hf4 hprod t s
  have hmins : t ⊼ s ⊆ s := by
    rintro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_infs.mp hx
    simpa only [inf_comm] using (hst b hb a ha).1
  have hmaxs : t ⊻ s ⊆ t := by
    rintro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sups.mp hx
    simpa only [sup_comm] using (hst b hb a ha).2
  have hm : (∑ a ∈ t ⊼ s,f3 a) ≤ (s.card : ℝ) := by
    calc
      _ ≤ ∑ a ∈ s,f3 a := Finset.sum_le_sum_of_subset_of_nonneg hmins (fun a _ _ => hf3 a)
      _ = _ := by simp [f3]
  have hM : (∑ a ∈ t ⊻ s,f4 a) ≤ ∑ a ∈ t,F a := by
    calc
      _ ≤ ∑ a ∈ t,f4 a := Finset.sum_le_sum_of_subset_of_nonneg hmaxs (fun a _ _ => hf4 a)
      _ = _ := by simp [f4]
  have hsum : (t.card : ℝ)*(∑ a ∈ s,F a) ≤ (s.card : ℝ)*(∑ a ∈ t,F a) := by
    calc
      _ = (∑ a ∈ t,f1 a)*(∑ a ∈ s,f2 a) := by simp [f1,f2]
      _ ≤ _ := hh
      _ ≤ _ := mul_le_mul hm hM (Finset.sum_nonneg (fun a _ => hf4 a)) (by positivity)
  have hs0 : (0 : ℝ)<s.card := by exact_mod_cast hs.card_pos
  have ht0 : (0 : ℝ)<t.card := by exact_mod_cast ht.card_pos
  apply (div_le_div_iff₀ hs0 ht0).mpr
  nlinarith only [hsum]

/-- Nearest-neighbor faces, with horizontal periodicity. -/
def CylinderFaceAdjacent (u v : Fin (N+1) × Fin (m+1)) : Prop :=
  (u.2=v.2 ∧ (u.1=nxt v.1 ∨ v.1=nxt u.1)) ∨
    (u.1=v.1 ∧ (u.2.val+1=v.2.val ∨ v.2.val+1=u.2.val))

theorem cylinderFaceAdjacent_symm {u v : Fin (N+1) × Fin (m+1)}
    (h : CylinderFaceAdjacent u v) : CylinderFaceAdjacent v u := by
  rcases h with ⟨hrow,hcol⟩ | ⟨hcol,hrow⟩
  · exact Or.inl ⟨hrow.symm,hcol.symm⟩
  · exact Or.inr ⟨hcol.symm,hrow.symm⟩

private def lowerHeight (D : Finset (Fin (N+1) × Fin (m+1)))
    (f g : Fin (N+1) → Fin (m+1) → ℤ) : Fin (N+1) → Fin (m+1) → ℤ :=
  fun i j => if (i,j) ∈ D then min (f i j) (g i j) else f i j

private def upperHeight (D : Finset (Fin (N+1) × Fin (m+1)))
    (f g : Fin (N+1) → Fin (m+1) → ℤ) : Fin (N+1) → Fin (m+1) → ℤ :=
  fun i j => if (i,j) ∈ D then max (f i j) (g i j) else g i j

private theorem isCylinderHeight_lower_upper
    {f g : Fin (N+1) → Fin (m+1) → ℤ} (hf : IsCylinderHeight f) (hg : IsCylinderHeight g)
    (hpar : f 0 0 ≡ g 0 0 [ZMOD 2]) (D : Finset (Fin (N+1) × Fin (m+1)))
    (horder : ∀ u v, u ∉ D → v ∈ D → CylinderFaceAdjacent u v → f u.1 u.2 ≤ g u.1 u.2) :
    IsCylinderHeight (lowerHeight D f g) ∧ IsCylinderHeight (upperHeight D f g) := by
  have hp (i : Fin (N+1)) (j : Fin (m+1)) : f i j ≡ g i j [ZMOD 2] := by
    have hfpar := unit_height_parity hf i j
    have hgpar := unit_height_parity hg i j
    simp only [Int.ModEq] at hpar hfpar hgpar ⊢
    omega
  have hs (u v : Fin (N+1) × Fin (m+1)) (hAdj : CylinderFaceAdjacent u v)
      (hfstep : |f u.1 u.2-f v.1 v.2|=1) (hgstep : |g u.1 u.2-g v.1 v.2|=1) :
      |lowerHeight D f g u.1 u.2-lowerHeight D f g v.1 v.2|=1 ∧
      |upperHeight D f g u.1 u.2-upperHeight D f g v.1 v.2|=1 := by
    have hmm := abs_max_min_unit (hp u.1 u.2) (hp v.1 v.2) hfstep hgstep
    by_cases hu : u ∈ D
    · by_cases hv : v ∈ D
      · simpa only [lowerHeight,upperHeight,if_pos hu,if_pos hv] using hmm.symm
      · have hvorder := horder v u hv hu (cylinderFaceAdjacent_symm hAdj)
        rw [min_eq_left hvorder,max_eq_right hvorder] at hmm
        simpa only [lowerHeight,upperHeight,if_pos hu,if_neg hv] using hmm.symm
    · by_cases hv : v ∈ D
      · have huorder := horder u v hu hv hAdj
        rw [min_eq_left huorder,max_eq_right huorder] at hmm
        simpa only [lowerHeight,upperHeight,if_neg hu,if_pos hv] using hmm.symm
      · simpa only [lowerHeight,upperHeight,if_neg hu,if_neg hv] using And.intro hfstep hgstep
  have he (i : Fin (N+1)) (j : Fin (m+1)) :=
    hs (nxt i,j) (i,j) (Or.inl ⟨rfl,Or.inl rfl⟩) (hf.1 i j) (hg.1 i j)
  have hn (i : Fin (N+1)) (j : Fin m) := hs (i,j.succ) (i,j.castSucc)
    (Or.inr ⟨rfl,Or.inr (by simp only [Fin.val_succ,Fin.val_castSucc])⟩) (hf.2 i j) (hg.2 i j)
  exact ⟨⟨fun i j => (he i j).1,fun i j => (hn i j).1⟩,
    ⟨fun i j => (he i j).2,fun i j => (hn i j).2⟩⟩

def conditionedCylinderHeights (N m k : ℕ) (a : ℤ)
    (D : Finset (Fin (N+1) × Fin (m+1))) (ξ : Fin (N+1) → Fin (m+1) → ℤ) :
    Finset (Fin (N+1) → Fin (m+1) → ℤ) := by
  classical
  exact (cylinderHeightFinset N m k a).filter fun f => ∀ v, v ∉ D → f v.1 v.2=ξ v.1 v.2

private def restrictCylinderHeight (D : Finset (Fin (N+1) × Fin (m+1)))
    (f : Fin (N+1) → Fin (m+1) → ℤ) : D → ℤ := fun v => f v.1.1 v.1.2

private theorem restrictCylinderHeight_injOn (a : ℤ)
    (D : Finset (Fin (N+1) × Fin (m+1))) (ξ : Fin (N+1) → Fin (m+1) → ℤ) :
    Set.InjOn (restrictCylinderHeight D) (conditionedCylinderHeights N m k a D ξ : Set _) := by
  classical
  intro f hf g hg hfg
  have hfout := (Finset.mem_filter.mp hf).2
  have hgout := (Finset.mem_filter.mp hg).2
  funext i j
  by_cases hv : (i,j) ∈ D
  · exact congrFun hfg ⟨(i,j),hv⟩
  · exact (hfout (i,j) hv).trans (hgout (i,j) hv).symm

private theorem conditionedCylinderHeights_nonempty (a : ℤ)
    (D : Finset (Fin (N+1) × Fin (m+1))) {ξ : Fin (N+1) → Fin (m+1) → ℤ}
    (hξ : ξ ∈ cylinderHeightFinset N m k a) :
    (conditionedCylinderHeights N m k a D ξ).Nonempty := by
  classical
  exact ⟨ξ,Finset.mem_filter.mpr ⟨hξ,fun _ _ => rfl⟩⟩

private theorem conditionedCylinderHeights_inf_sup_mem (hhalf : 2 * k = N + 1) (a : ℤ)
    (D : Finset (Fin (N + 1) × Fin (m + 1))) (ξ : Fin (N + 1) → Fin (m + 1) → ℤ)
    {f g : Fin (N + 1) → Fin (m + 1) → ℤ}
    (hf : f ∈ conditionedCylinderHeights N m k a D ξ)
    (hg : g ∈ conditionedCylinderHeights N m k a D ξ) :
    f ⊓ g ∈ conditionedCylinderHeights N m k a D ξ ∧
      f ⊔ g ∈ conditionedCylinderHeights N m k a D ξ := by
  obtain ⟨hf, hfo⟩ := Finset.mem_filter.mp hf
  obtain ⟨hg, hgo⟩ := Finset.mem_filter.mp hg
  obtain ⟨hfroot, hfstep⟩ := (mem_cylinderHeightFinset_iff hhalf a).mp hf
  obtain ⟨hgroot, hgstep⟩ := (mem_cylinderHeightFinset_iff hhalf a).mp hg
  have heq (x : Fin (N + 1) × Fin (m + 1)) (hx : x ∉ D) : f x.1 x.2 = g x.1 x.2 :=
    (hfo x hx).trans (hgo x hx).symm
  have hmin : lowerHeight D f g = f ⊓ g := by
    funext i j
    change lowerHeight D f g i j = min (f i j) (g i j)
    by_cases h : (i, j) ∈ D
    · simp only [lowerHeight, if_pos h]
    · simp only [lowerHeight, if_neg h, heq (i, j) h, min_self]
  have hmax : upperHeight D f g = f ⊔ g := by
    funext i j
    change upperHeight D f g i j = max (f i j) (g i j)
    by_cases h : (i, j) ∈ D
    · simp only [upperHeight, if_pos h]
    · simp only [upperHeight, if_neg h, heq (i, j) h, max_self]
  have hunit := isCylinderHeight_lower_upper hfstep hgstep (by rw [hfroot, hgroot]) D
    (fun u _ hu _ _ => (heq u hu).le)
  rw [hmin, hmax] at hunit
  refine ⟨Finset.mem_filter.mpr ⟨(mem_cylinderHeightFinset_iff hhalf a).mpr ⟨?_, hunit.1⟩, ?_⟩,
    Finset.mem_filter.mpr ⟨(mem_cylinderHeightFinset_iff hhalf a).mpr ⟨?_, hunit.2⟩, ?_⟩⟩
  · simp only [Pi.inf_apply, hfroot, hgroot, inf_idem]
  · intro x hx
    simp only [Pi.inf_apply, hfo x hx, hgo x hx, inf_idem]
  · simp only [Pi.sup_apply, hfroot, hgroot, sup_idem]
  · intro x hx
    simp only [Pi.sup_apply, hfo x hx, hgo x hx, sup_idem]

open scoped Classical in
/-- Positive association for decreasing events on the cylinder with a
fixed exterior, in the form of an inequality of finite counts. -/
theorem conditionedCylinderHeights_antitone_inter (hhalf : 2 * k = N + 1) (a : ℤ)
    (D : Finset (Fin (N + 1) × Fin (m + 1))) (ξ : Fin (N + 1) → Fin (m + 1) → ℤ)
    (P Q : (Fin (N + 1) → Fin (m + 1) → ℤ) → Prop) (hP : Antitone P) (hQ : Antitone Q) :
    let E := conditionedCylinderHeights N m k a D ξ
    (E.filter P).card * (E.filter Q).card ≤ (E.filter (fun f => P f ∧ Q f)).card * E.card := by
  classical
  intro E
  let A := E.filter P
  let B := E.filter Q
  have hinf : A ⊼ B ⊆ E.filter (fun f => P f ∧ Q f) := by
    intro f hf
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_infs.mp hf
    obtain ⟨hxE, hPx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyE, hQy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨(conditionedCylinderHeights_inf_sup_mem hhalf a D ξ hxE hyE).1,
      hP inf_le_left hPx, hQ inf_le_right hQy⟩
  have hsup : A ⊻ B ⊆ E := by
    intro f hf
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sups.mp hf
    exact (conditionedCylinderHeights_inf_sup_mem hhalf a D ξ (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hy).1).2
  exact (Finset.le_card_infs_mul_card_sups A B).trans
    (Nat.mul_le_mul (Finset.card_le_card hinf) (Finset.card_le_card hsup))

open scoped Classical in
/-- A common lower bound for the individual decreasing events gives a
power lower bound for their intersection with the exterior fixed. -/
theorem conditionedCylinderHeights_antitone_card_lower {ι : Type*} (hhalf : 2 * k = N + 1) (a : ℤ)
    (D : Finset (Fin (N + 1) × Fin (m + 1))) {ξ : Fin (N + 1) → Fin (m + 1) → ℤ}
    (hξ : ξ ∈ cylinderHeightFinset N m k a) (J : Finset ι)
    (P : ι → (Fin (N + 1) → Fin (m + 1) → ℤ) → Prop) (hP : ∀ j, Antitone (P j))
    {q : ℝ} (hq : 0 ≤ q) :
    let E := conditionedCylinderHeights N m k a D ξ
    (∀ j ∈ J, q * (E.card : ℝ) ≤ ((E.filter (P j)).card : ℝ)) →
      q ^ J.card * (E.card : ℝ) ≤ ((E.filter (fun f => ∀ j ∈ J, P j f)).card : ℝ) := by
  classical
  intro E hlocal
  have hE : 0 < (E.card : ℝ) := by
    exact_mod_cast (conditionedCylinderHeights_nonempty a D hξ).card_pos
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    let Q (f : Fin (N + 1) → Fin (m + 1) → ℤ) := ∀ i ∈ J, P i f
    have hQ : Antitone Q := fun _ _ h hf i hi => hP i h (hf i hi)
    have hjmass := hlocal j (Finset.mem_insert_self j J)
    have hJmass := ih (fun i hi => hlocal i (Finset.mem_insert_of_mem hi))
    have hcount : ((E.filter (P j)).card : ℝ) * ((E.filter Q).card : ℝ) ≤
        ((E.filter (fun f => P j f ∧ Q f)).card : ℝ) * (E.card : ℝ) := by
      norm_cast
      convert conditionedCylinderHeights_antitone_inter hhalf a D ξ (P j) Q (hP j) hQ using 4
    have hfilter : E.filter (fun f => ∀ i ∈ insert j J, P i f) =
        E.filter (fun f => P j f ∧ Q f) := by
      ext f
      simp [Q]
    rw [hfilter, Finset.card_insert_of_notMem hj, pow_succ]
    apply le_of_mul_le_mul_right _ hE
    calc
      _ = (q * (E.card : ℝ)) * (q ^ J.card * (E.card : ℝ)) := by ring
      _ ≤ ((E.filter (P j)).card : ℝ) * ((E.filter Q).card : ℝ) :=
        mul_le_mul hjmass hJmass (by positivity) (by positivity)
      _ ≤ _ := hcount

theorem cylinderHeight_realizedBoundary_holley (hhalf : 2*k=N+1)
    {a b : ℤ} (hab : a ≤ b) (hpar : a ≡ b [ZMOD 2])
    (D : Finset (Fin (N+1) × Fin (m+1)))
    {ξ η : Fin (N+1) → Fin (m+1) → ℤ}
    (hξ : ξ ∈ cylinderHeightFinset N m k a) (hη : η ∈ cylinderHeightFinset N m k b)
    (horder : ∀ u v, u ∉ D → v ∈ D → CylinderFaceAdjacent u v → ξ u.1 u.2 ≤ η u.1 u.2)
    (F : (D → ℤ) → ℝ) (hF0 : 0 ≤ F) (hF : Monotone F) :
    (∑ f ∈ conditionedCylinderHeights N m k a D ξ,F (fun v : D => f v.1.1 v.1.2)) /
        (conditionedCylinderHeights N m k a D ξ).card ≤
      (∑ f ∈ conditionedCylinderHeights N m k b D η,F (fun v : D => f v.1.1 v.1.2)) /
        (conditionedCylinderHeights N m k b D η).card := by
  classical
  let S := conditionedCylinderHeights N m k a D ξ
  let T := conditionedCylinderHeights N m k b D η
  let r := restrictCylinderHeight D
  have hS : S.Nonempty := conditionedCylinderHeights_nonempty a D hξ
  have hT : T.Nonempty := conditionedCylinderHeights_nonempty b D hη
  have hclosed : ∀ f ∈ S.image r, ∀ g ∈ T.image r, f ⊓ g ∈ S.image r ∧ f ⊔ g ∈ T.image r := by
    intro f hf g hg
    obtain ⟨f0,hf0,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨g0,hg0,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hfroot,hfunit⟩ := (mem_cylinderHeightFinset_iff hhalf a).mp (Finset.mem_filter.mp hf0).1
    obtain ⟨hgroot,hgunit⟩ := (mem_cylinderHeightFinset_iff hhalf b).mp (Finset.mem_filter.mp hg0).1
    have hfout := (Finset.mem_filter.mp hf0).2
    have hgout := (Finset.mem_filter.mp hg0).2
    have hpar0 : f0 0 0 ≡ g0 0 0 [ZMOD 2] := by rwa [hfroot,hgroot]
    have horder0 : ∀ u v, u ∉ D → v ∈ D → CylinderFaceAdjacent u v → f0 u.1 u.2 ≤ g0 u.1 u.2 := by
      intro u v hu hv huv
      rw [hfout u hu,hgout u hu]
      exact horder u v hu hv huv
    have hunit := isCylinderHeight_lower_upper hfunit hgunit hpar0 D horder0
    have hlo : lowerHeight D f0 g0 ∈ S := by
      refine Finset.mem_filter.mpr ⟨(mem_cylinderHeightFinset_iff hhalf a).mpr ⟨?_,hunit.1⟩,?_⟩
      · dsimp only [lowerHeight]
        split_ifs <;> simp only [hfroot,hgroot,min_eq_left hab]
      · intro v hv
        simpa only [lowerHeight,if_neg hv] using hfout v hv
    have hup : upperHeight D f0 g0 ∈ T := by
      refine Finset.mem_filter.mpr ⟨(mem_cylinderHeightFinset_iff hhalf b).mpr ⟨?_,hunit.2⟩,?_⟩
      · dsimp only [upperHeight]
        split_ifs <;> simp only [hfroot,hgroot,max_eq_right hab]
      · intro v hv
        simpa only [upperHeight,if_neg hv] using hgout v hv
    constructor
    · refine Finset.mem_image.mpr ⟨lowerHeight D f0 g0,hlo,?_⟩
      funext v
      simp only [r,restrictCylinderHeight,lowerHeight,if_pos v.2,Pi.inf_apply]
    · refine Finset.mem_image.mpr ⟨upperHeight D f0 g0,hup,?_⟩
      funext v
      simp only [r,restrictCylinderHeight,upperHeight,if_pos v.2,Pi.sup_apply]
  have hh := finite_uniform_holley (S.image r) (T.image r) (hS.image r) (hT.image r) hclosed F hF0 hF
  have hSinj := restrictCylinderHeight_injOn (k := k) a D ξ
  have hTinj := restrictCylinderHeight_injOn (k := k) b D η
  have hScard : (S.image r).card=S.card := Finset.card_image_of_injOn hSinj
  have hTcard : (T.image r).card=T.card := Finset.card_image_of_injOn hTinj
  have hSsum : (∑ f ∈ S.image r,F f)=∑ f ∈ S,F (r f) := Finset.sum_image hSinj
  have hTsum : (∑ f ∈ T.image r,F f)=∑ f ∈ T,F (r f) := Finset.sum_image hTinj
  rw [hScard,hTcard,hSsum,hTsum] at hh
  exact hh

private theorem isCylinderHeight_reflect {f : Fin (N+1) → Fin (m+1) → ℤ}
    (hf : IsCylinderHeight f) (q : ℤ) : IsCylinderHeight (fun i j => 2*q-f i j) := by
  constructor
  · intro i j
    have he : (2*q-f (nxt i) j)-(2*q-f i j) = -(f (nxt i) j-f i j) := by ring
    rw [he,abs_neg]
    exact hf.1 i j
  · intro i j
    have he : (2*q-f i j.succ)-(2*q-f i j.castSucc) = -(f i j.succ-f i j.castSucc) := by ring
    rw [he,abs_neg]
    exact hf.2 i j

theorem cylinderHeight_conditional_reflection (hhalf : 2*k=N+1) (q : ℤ) (hq : 0 ≤ q)
    (D : Finset (Fin (N+1) × Fin (m+1)))
    {ξ : Fin (N+1) → Fin (m+1) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N m k 0)
    (hboundary : ∀ u v, u ∉ D → v ∈ D → CylinderFaceAdjacent u v → ξ u.1 u.2 ≤ q)
    (F : (D → ℤ) → ℝ) (hF0 : 0 ≤ F) (hF : Monotone F) :
    (∑ f ∈ conditionedCylinderHeights N m k 0 D ξ,F (fun v : D => f v.1.1 v.1.2)) /
        (conditionedCylinderHeights N m k 0 D ξ).card ≤
      (∑ f ∈ conditionedCylinderHeights N m k 0 D ξ,F (fun v : D => 2*q-f v.1.1 v.1.2)) /
        (conditionedCylinderHeights N m k 0 D ξ).card := by
  classical
  let R (f : Fin (N+1) → Fin (m+1) → ℤ) := fun i j => 2*q-f i j
  have hR : Function.Involutive R := by intro f; funext i j; dsimp [R]; omega
  let η := R ξ
  have hξ0 := (mem_cylinderHeightFinset_iff hhalf 0).mp hξ
  have hη : η ∈ cylinderHeightFinset N m k (2*q) := by
    apply (mem_cylinderHeightFinset_iff hhalf (2*q)).mpr
    exact ⟨by dsimp [η,R]; rw [hξ0.1]; omega,isCylinderHeight_reflect hξ0.2 q⟩
  let S := conditionedCylinderHeights N m k 0 D ξ
  let T := conditionedCylinderHeights N m k (2*q) D η
  have himage : S.image R = T := by
    ext f
    constructor
    · intro hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨hg0,hgout⟩ := Finset.mem_filter.mp hg
      obtain ⟨hgroot,hgunit⟩ := (mem_cylinderHeightFinset_iff hhalf 0).mp hg0
      apply Finset.mem_filter.mpr
      constructor
      · exact (mem_cylinderHeightFinset_iff hhalf (2*q)).mpr
          ⟨by dsimp [R]; rw [hgroot]; omega,isCylinderHeight_reflect hgunit q⟩
      · intro v hv
        dsimp [R,η]
        rw [hgout v hv]
    · intro hf
      obtain ⟨hf0,hfout⟩ := Finset.mem_filter.mp hf
      obtain ⟨hfroot,hfunit⟩ := (mem_cylinderHeightFinset_iff hhalf (2*q)).mp hf0
      apply Finset.mem_image.mpr
      refine ⟨R f,Finset.mem_filter.mpr ⟨?_,?_⟩,hR f⟩
      · exact (mem_cylinderHeightFinset_iff hhalf 0).mpr
          ⟨by dsimp [R]; rw [hfroot]; omega,isCylinderHeight_reflect hfunit q⟩
      · intro v hv
        have hvout := hfout v hv
        dsimp only [η,R] at hvout ⊢
        omega
  have hTcard : T.card=S.card := by
    rw [←himage]
    exact Finset.card_image_of_injective S hR.injective
  have hTsum : (∑ f ∈ T,F (fun v : D => f v.1.1 v.1.2)) =
      ∑ f ∈ S,F (fun v : D => 2*q-f v.1.1 v.1.2) := by
    rw [←himage,Finset.sum_image hR.injective.injOn]
  have hpar : (0 : ℤ) ≡ 2*q [ZMOD 2] := by change 0%2=(2*q)%2; omega
  have hord : ∀ u v, u ∉ D → v ∈ D → CylinderFaceAdjacent u v → ξ u.1 u.2 ≤ η u.1 u.2 := by
    intro u v hu hv huv
    have h := hboundary u v hu hv huv
    dsimp [η,R]
    omega
  have hh := cylinderHeight_realizedBoundary_holley hhalf (by omega : (0 : ℤ) ≤ 2*q)
    hpar D hξ hη hord F hF0 hF
  change (∑ f ∈ S,F (fun v : D => f v.1.1 v.1.2))/(S.card : ℝ) ≤
    (∑ f ∈ T,F (fun v : D => f v.1.1 v.1.2))/(T.card : ℝ) at hh
  rw [hTcard,hTsum] at hh
  exact hh

end
end SquareIce.Environment.Torus.SixVertexRowTrace
