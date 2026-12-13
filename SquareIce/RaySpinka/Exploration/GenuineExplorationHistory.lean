import Mathlib.Data.List.GetD
import SquareIce.RaySpinka.Exploration.GenuineExplorationLawM2
import SquareIce.RaySpinka.Estimates.Cor43SignReturn

/-!
# Genuine finite-depth essential exploration histories

This module extends the source reflection argument to finite histories.  The
reflection is always the literal `h ↦ 2H-h` inside a certified essential
loop.  `EssentialDescendantGeometry` records the source diagonal-loop facts
needed to compare fresh domain-complete catalogues after reflection; no
probability or sign law is included in that predicate.

The later history law is conditioned on the genuine fuel-bounded exploration
having the requested number of transitions.  Stopping is therefore retained,
not replaced by a default sign.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.GenuineExplorationHistory

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationLawM2
open LoopGeometry

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- The source simple-diagonal-loop geometry required at every eligible
 descendant to a specified finite depth.  This is deliberately a predicate on
 all actual eligible descendants, not on a fixed catalogue of representatives. -/
def EssentialDescendantGeometry {h : ℤ × ℤ → ℤ} :
    ℕ → EssentialLoopDatum h v → Prop
  | 0, _ => True
  | _n + 1, parent =>
      EssentialChildEnvelope parent ∧ EssentialChildHeightUnique parent ∧
        ∀ γ : LoopGeometry v, ∀ hγ : EssentialChildGeometry γ parent,
          EssentialDescendantGeometry _n (EssentialLoopDatum.ofGeometry γ parent hγ)

lemma essentialDescendantGeometry_zero {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) : EssentialDescendantGeometry 0 parent := trivial

lemma essentialDescendantGeometry_succ {h : ℤ × ℤ → ℤ} {n : ℕ}
    {parent : EssentialLoopDatum h v}
    (hg : EssentialDescendantGeometry (n + 1) parent) :
    EssentialChildEnvelope parent ∧ EssentialChildHeightUnique parent ∧
      ∀ γ : LoopGeometry v, ∀ hγ : EssentialChildGeometry γ parent,
        EssentialDescendantGeometry n (EssentialLoopDatum.ofGeometry γ parent hγ) := hg

lemma essentialChildEnvelope_reflected {h h' : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    {R : Finset (ℤ × ℤ)} {a : ℤ}
    (hR : ∀ z ∈ R, h' z = 2 * a - h z)
    (hPR : parent.certificate.enclosed ⊆ R)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = 2 * a - parent.height)
    (henvelope : EssentialChildEnvelope parent) : EssentialChildEnvelope parent' := by
  have hreflect (η : LoopGeometry v) :
      EssentialChildGeometry η parent' ↔ EssentialChildGeometry η parent :=
    essentialChildGeometry_reflected_iff hR hPR hdomains hheight
  intro γ δ hγ hδ
  obtain ⟨ε, hε, hsub⟩ := henvelope γ δ (hreflect γ |>.mp hγ) (hreflect δ |>.mp hδ)
  exact ⟨ε, (hreflect ε).mpr hε, hsub⟩

lemma essentialChildHeightUnique_reflected {h h' : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    {R : Finset (ℤ × ℤ)} {a : ℤ}
    (hR : ∀ z ∈ R, h' z = 2 * a - h z)
    (hPR : parent.certificate.enclosed ⊆ R)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = 2 * a - parent.height)
    (hunique : EssentialChildHeightUnique parent) : EssentialChildHeightUnique parent' := by
  have hreflect (η : LoopGeometry v) :
      EssentialChildGeometry η parent' ↔ EssentialChildGeometry η parent :=
    essentialChildGeometry_reflected_iff hR hPR hdomains hheight
  intro γ δ hγ hδ hgd
  have hγ' : EssentialChildGeometry γ parent := (hreflect γ).mp hγ
  have hδ' : EssentialChildGeometry δ parent := (hreflect δ).mp hδ
  have hcγ : circuitHeight γ h' = 2 * a - circuitHeight γ h :=
    circuitHeight_reflected (hγ'.1.trans hPR) hR
  have hcδ : circuitHeight δ h' = 2 * a - circuitHeight δ h :=
    circuitHeight_reflected (hδ'.1.trans hPR) hR
  rw [hcγ, hcδ, hunique γ δ hγ' hδ' hgd]

/-- Covariance of the complete fresh-catalogue trace at arbitrary finite fuel.
 The two traces may choose different representatives, but their literal
 enclosed domains agree and every integer height is reflected. -/
theorem genuineEssentialTrace_reflect_covariance {h h' : ℤ × ℤ → ℤ}
    {R : Finset (ℤ × ℤ)} {a : ℤ}
    (hR : ∀ z ∈ R, h' z = 2 * a - h z)
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    (hPR : parent.certificate.enclosed ⊆ R)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = 2 * a - parent.height) (fuel : ℕ)
    (hgeom : EssentialDescendantGeometry fuel parent) :
    (genuineEssentialTrace fuel parent').map
        (fun δ => (δ.certificate.enclosed, δ.height)) =
      (genuineEssentialTrace fuel parent).map
        (fun δ => (δ.certificate.enclosed, 2 * a - δ.height)) := by
  induction fuel generalizing h h' parent parent' with
  | zero => rfl
  | succ fuel ih =>
      have hg := essentialDescendantGeometry_succ hgeom
      have hreflect (η : LoopGeometry v) :
          EssentialChildGeometry η parent' ↔ EssentialChildGeometry η parent :=
        essentialChildGeometry_reflected_iff hR hPR hdomains hheight
      cases hnext : genuineOutermostEssentialGeometry? parent with
      | none =>
          have hnext' : genuineOutermostEssentialGeometry? parent' = none :=
            (genuineOutermost_reflected_none_iff hR hPR hdomains hheight).mpr hnext
          rw [genuineEssentialTrace_eq_nil_of_none hnext,
            genuineEssentialTrace_eq_nil_of_none hnext']
          rfl
      | some γ =>
          cases hnext' : genuineOutermostEssentialGeometry? parent' with
          | none =>
              have hnone : genuineOutermostEssentialGeometry? parent = none :=
                (genuineOutermost_reflected_none_iff hR hPR hdomains hheight).mp hnext'
              rw [hnext] at hnone
              contradiction
          | some δ =>
              have hγ := genuineOutermostEssentialGeometry?_eligible hnext
              have hδ' := genuineOutermostEssentialGeometry?_eligible hnext'
              have hδ : EssentialChildGeometry δ parent := (hreflect δ).mp hδ'
              have hgd : δ.enclosed = γ.enclosed :=
                genuineOutermost_reflected_enclosed hR hPR hdomains hheight
                  hg.1 hnext hnext'
              have hcδ : circuitHeight δ h' = 2 * a - circuitHeight δ h :=
                circuitHeight_reflected (hδ.1.trans hPR) hR
              have hcδγ : circuitHeight δ h = circuitHeight γ h :=
                hg.2.1 δ γ hδ hγ hgd
              let child := EssentialLoopDatum.ofGeometry γ parent hγ
              let child' := EssentialLoopDatum.ofGeometry δ parent' hδ'
              have hchild_domains : child'.certificate.enclosed =
                  child.certificate.enclosed := hgd
              have hchild_height : child'.height = 2 * a - child.height := by
                change circuitHeight δ h' = 2 * a - circuitHeight γ h
                rw [hcδ, hcδγ]
              have hchildPR : child.certificate.enclosed ⊆ R := hγ.1.trans hPR
              rw [genuineEssentialTrace_eq_cons hnext,
                genuineEssentialTrace_eq_cons hnext']
              simp only [List.map_cons, List.cons.injEq]
              refine ⟨Prod.ext hgd hchild_height, ?_⟩
              exact ih hR hchildPR hchild_domains hchild_height (hg.2.2 γ hγ)

lemma genuineDomainTrace_reflected {h h' : ℤ × ℤ → ℤ}
    {R : Finset (ℤ × ℤ)} {a : ℤ}
    (hR : ∀ z ∈ R, h' z = 2 * a - h z)
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    (hPR : parent.certificate.enclosed ⊆ R)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = 2 * a - parent.height) (fuel : ℕ)
    (hgeom : EssentialDescendantGeometry fuel parent) :
    genuineDomainTrace fuel parent' = genuineDomainTrace fuel parent := by
  have hc := congrArg (fun L : List (Finset (ℤ × ℤ) × ℤ) => L.map Prod.fst)
    (genuineEssentialTrace_reflect_covariance hR hPR hdomains hheight fuel hgeom)
  simpa [genuineDomainTrace, essentialDomains, List.map_map, Function.comp_def] using hc

lemma genuineEssentialTrace_reflect_length {h h' : ℤ × ℤ → ℤ}
    {R : Finset (ℤ × ℤ)} {a : ℤ}
    (hR : ∀ z ∈ R, h' z = 2 * a - h z)
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    (hPR : parent.certificate.enclosed ⊆ R)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = 2 * a - parent.height) (fuel : ℕ)
    (hgeom : EssentialDescendantGeometry fuel parent) :
    (genuineEssentialTrace fuel parent').length = (genuineEssentialTrace fuel parent).length := by
  have hc := genuineEssentialTrace_reflect_covariance hR hPR hdomains hheight fuel hgeom
  have hl := congrArg List.length hc
  simpa using hl


lemma genuineEssentialTrace_length_le {h : ℤ × ℤ → ℤ}
    (fuel : ℕ) (parent : EssentialLoopDatum h v) :
    (genuineEssentialTrace fuel parent).length ≤ fuel := by
  induction fuel generalizing parent with
  | zero => simp [genuineEssentialTrace]
  | succ fuel ih =>
      cases hnext : genuineOutermostEssentialGeometry? parent with
      | none => simp [genuineEssentialTrace_eq_nil_of_none hnext]
      | some γ =>
          rw [genuineEssentialTrace_eq_cons hnext]
          simp only [List.length_cons, Nat.add_le_add_iff_right]
          exact ih _

lemma genuineEssentialTrace_take_add {h : ℤ × ℤ → ℤ}
    (m n : ℕ) (parent : EssentialLoopDatum h v) :
    (genuineEssentialTrace (m + n) parent).take m = genuineEssentialTrace m parent := by
  induction m generalizing n parent with
  | zero => rfl
  | succ m ih =>
      cases hnext : genuineOutermostEssentialGeometry? parent with
      | none =>
          have hlarge : genuineEssentialTrace (m + 1 + n) parent = [] := by
            rw [show m + 1 + n = (m + n) + 1 by omega]
            exact genuineEssentialTrace_eq_nil_of_none hnext
          have hsmall : genuineEssentialTrace (m + 1) parent = [] := by
            rw [show m + 1 = m + 1 by rfl]
            exact genuineEssentialTrace_eq_nil_of_none hnext
          simp [hlarge, hsmall]
      | some γ =>
          have hlarge : genuineEssentialTrace (m + 1 + n) parent =
              EssentialLoopDatum.ofGeometry γ parent
                  (genuineOutermostEssentialGeometry?_eligible hnext) ::
                genuineEssentialTrace (m + n)
                  (EssentialLoopDatum.ofGeometry γ parent
                    (genuineOutermostEssentialGeometry?_eligible hnext)) := by
            rw [show m + 1 + n = (m + n) + 1 by omega]
            exact genuineEssentialTrace_eq_cons hnext
          have hsmall := genuineEssentialTrace_eq_cons (fuel := m) hnext
          rw [hlarge, hsmall]
          simp only [List.take_succ_cons, List.cons.injEq, true_and]
          exact ih n _

lemma genuineEssentialTrace_drop_add {h : ℤ × ℤ → ℤ}
    (m n : ℕ) (parent : EssentialLoopDatum h v) :
    (genuineEssentialTrace (m + n) parent).drop m =
      genuineEssentialTrace n
        ((genuineEssentialTrace m parent).getLastD parent) := by
  induction m generalizing n parent with
  | zero => simp [genuineEssentialTrace]
  | succ m ih =>
      cases hnext : genuineOutermostEssentialGeometry? parent with
      | none =>
          have htrace : genuineEssentialTrace (m + 1 + n) parent = [] := by
            rw [show m + 1 + n = (m + n) + 1 by omega]
            exact genuineEssentialTrace_eq_nil_of_none hnext
          have hshort : genuineEssentialTrace (m + 1) parent = [] := by
            exact genuineEssentialTrace_eq_nil_of_none hnext
          have htail : genuineEssentialTrace n parent = [] := by
            cases n with
            | zero => rfl
            | succ n => exact genuineEssentialTrace_eq_nil_of_none hnext
          simp [htrace, hshort, htail]
      | some γ =>
          have hlarge : genuineEssentialTrace (m + 1 + n) parent =
              EssentialLoopDatum.ofGeometry γ parent
                  (genuineOutermostEssentialGeometry?_eligible hnext) ::
                genuineEssentialTrace (m + n)
                  (EssentialLoopDatum.ofGeometry γ parent
                    (genuineOutermostEssentialGeometry?_eligible hnext)) := by
            rw [show m + 1 + n = (m + n) + 1 by omega]
            exact genuineEssentialTrace_eq_cons hnext
          have hsmall := genuineEssentialTrace_eq_cons (fuel := m) hnext
          rw [hlarge, hsmall]
          simp only [List.drop_succ_cons, List.getLastD_cons]
          exact ih n _

/-- The loop whose interior is reflected at stage `k`.  If exploration stops
before then, the last discovered parent is retained; survival fibres below
exclude that fallback for every actual sign. -/
noncomputable def stageParent {h : ℤ × ℤ → ℤ} (parent : EssentialLoopDatum h v)
    (k : ℕ) : EssentialLoopDatum h v :=
  (genuineEssentialTrace k parent).getLastD parent

@[simp] lemma stageParent_zero {h : ℤ × ℤ → ℤ} (parent : EssentialLoopDatum h v) :
    stageParent parent 0 = parent := rfl

lemma genuineEssentialTrace_drop_eq {h : ℤ × ℤ → ℤ}
    (k n : ℕ) (parent : EssentialLoopDatum h v) :
    (genuineEssentialTrace (k + n) parent).drop k =
      genuineEssentialTrace n (stageParent parent k) :=
  genuineEssentialTrace_drop_add k n parent

lemma essentialSignSequence_append {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (L₁ L₂ : List (EssentialLoopDatum h v)) :
    Cor43.essentialSignSequence parent (L₁ ++ L₂) =
      Cor43.essentialSignSequence parent L₁ ++
        Cor43.essentialSignSequence (L₁.getLastD parent) L₂ := by
  induction L₁ generalizing parent with
  | nil => rfl
  | cons child L₁ ih =>
      simp only [List.cons_append, Cor43.essentialSignSequence, List.getLastD_cons,
        List.cons.injEq, true_and]
      exact ih child

lemma essentialSignSequence_split {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (L : List (EssentialLoopDatum h v)) (k : ℕ) :
    Cor43.essentialSignSequence parent L =
      Cor43.essentialSignSequence parent (L.take k) ++
        Cor43.essentialSignSequence ((L.take k).getLastD parent) (L.drop k) := by
  conv_lhs => rw [← List.take_append_drop k L]
  exact essentialSignSequence_append parent _ _

lemma essentialSignSequence_eq_of_heights {h h' : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    (hp : parent'.height = parent.height) {L : List (EssentialLoopDatum h v)}
    {L' : List (EssentialLoopDatum h' v)}
    (hL : L'.map (fun δ => δ.height) = L.map (fun δ => δ.height))
    (hchain : List.IsChain EssentialLoopStep (parent :: L)) :
    Cor43.essentialSignSequence parent' L' = Cor43.essentialSignSequence parent L := by
  induction L generalizing parent parent' L' with
  | nil =>
      cases L' with
      | nil => rfl
      | cons δ L' => simp at hL
  | cons child L ih =>
      cases L' with
      | nil => simp at hL
      | cons child' L' =>
          simp only [List.map_cons, List.cons.injEq] at hL
          have hc := List.isChain_cons_cons.mp hchain
          have hsign : essentialIncrementSign parent' child' =
              essentialIncrementSign parent child := by
            simp [essentialIncrementSign, hp, hL.1]
          simp only [Cor43.essentialSignSequence, List.cons.injEq]
          exact ⟨hsign, ih hL.1 hL.2 hc.2⟩

lemma essentialSignSequence_reflect_of_heights {h h' : ℤ × ℤ → ℤ} {a : ℤ}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    (hp : parent'.height = 2 * a - parent.height) {L : List (EssentialLoopDatum h v)}
    {L' : List (EssentialLoopDatum h' v)}
    (hL : L'.map (fun δ => δ.height) =
      L.map (fun δ => 2 * a - δ.height))
    (hchain : List.IsChain EssentialLoopStep (parent :: L)) :
    Cor43.essentialSignSequence parent' L' =
      (Cor43.essentialSignSequence parent L).map not := by
  induction L generalizing parent parent' L' with
  | nil =>
      cases L' with
      | nil => rfl
      | cons δ L' => simp at hL
  | cons child L ih =>
      cases L' with
      | nil => simp at hL
      | cons child' L' =>
          simp only [List.map_cons, List.cons.injEq] at hL
          have hc := List.isChain_cons_cons.mp hchain
          have hsign : essentialIncrementSign parent' child' =
              !essentialIncrementSign parent child :=
            essentialIncrementSign_reflected hc.1 hp hL.1
          simp only [Cor43.essentialSignSequence, List.map_cons, List.cons.injEq]
          exact ⟨hsign, ih hL.1 hL.2 hc.2⟩


private lemma getLastD_mem {α : Type*} (L : List α) (a : α) (hL : L ≠ []) :
    L.getLastD a ∈ L := by
  induction L generalizing a with
  | nil => contradiction
  | cons b L ih =>
      cases L with
      | nil => simp
      | cons c L =>
          rw [List.getLastD_cons]
          exact List.mem_cons_of_mem _ (ih b (by simp))

lemma stageParent_enclosed_subset {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (k : ℕ) :
    (stageParent parent k).certificate.enclosed ⊆ parent.certificate.enclosed := by
  cases ht : genuineEssentialTrace k parent with
  | nil => simp [stageParent, ht]
  | cons child L =>
      have hs := genuineEssentialTrace_spec k parent
      rw [ht] at hs
      simp only [stageParent, ht]
      exact hs.2.1 _ (getLastD_mem (child :: L) parent (by simp))

/-- The initial-domain fibre on which exactly `n` genuine transitions are
 available.  The fuel bound makes `length = n` equivalent to non-stopping
 throughout the requested history. -/
def SurvivingExtension (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (n : ℕ) :=
  {h : InteriorExtension γ a H //
    (genuineEssentialTrace n (interiorRoot γ a H hH h)).length = n}

@[instance_reducible] noncomputable def survivingExtensionFintype
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    [Fintype (InteriorExtension γ a H)] : Fintype (SurvivingExtension γ a H hH n) :=
  Subtype.fintype _

noncomputable def survivingUniformLaw (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    [Fintype (SurvivingExtension γ a H hH n)]
    [Nonempty (SurvivingExtension γ a H hH n)] :
    PMF (SurvivingExtension γ a H hH n) := PMF.uniformOfFintype _

/-- All actual signs of the requested genuine trace; no default sign is used
 in the unnormalized list. -/
def stageSigns (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ) (h : InteriorExtension γ a H) : List Bool :=
  Cor43.essentialSignSequence (interiorRoot γ a H hH h)
    (genuineEssentialTrace n (interiorRoot γ a H hH h))

@[simp] lemma stageSigns_length (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (h : InteriorExtension γ a H) : (stageSigns γ a H hH n h).length =
      (genuineEssentialTrace n (interiorRoot γ a H hH h)).length := by
  exact Cor43.essentialSignSequence_length _ _

/-- Nested domain history of the exact finite genuine trace. -/
def stageHistory (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (h : InteriorExtension γ a H) : EssentialHistory B where
  domains := genuineDomainTrace n (interiorRoot γ a H hH h)
  nested := genuineDomainTrace_nested n (interiorRoot γ a H hH h)

/-- The literal reflection inside the stage-`k` parent. -/
noncomputable def stageReflectedHeight (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (k : ℕ)
    (h : InteriorExtension γ a H) : ℤ × ℤ → ℤ :=
  reflectHeightWithin
    (stageParent (interiorRoot γ a H hH h) k).certificate.enclosed
    (stageParent (interiorRoot γ a H hH h) k).height (extendedHeight γ h)

lemma stageReflectedHeight_of_mem (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (k : ℕ)
    (h : InteriorExtension γ a H) {z : ℤ × ℤ}
    (hz : z ∈ (stageParent (interiorRoot γ a H hH h) k).certificate.enclosed) :
    stageReflectedHeight γ a H hH k h z =
      2 * (stageParent (interiorRoot γ a H hH h) k).height - extendedHeight γ h z :=
  reflectHeightWithin_of_mem hz

lemma stageReflectedHeight_of_not_mem (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (k : ℕ)
    (h : InteriorExtension γ a H) {z : ℤ × ℤ}
    (hz : z ∉ (stageParent (interiorRoot γ a H hH h) k).certificate.enclosed) :
    stageReflectedHeight γ a H hH k h z = extendedHeight γ h z :=
  reflectHeightWithin_of_not_mem hz

lemma isHeightOn_stageReflectedHeight (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (k : ℕ)
    (h : InteriorExtension γ a H) :
    IsHeightOn (γ.enclosed : Set (ℤ × ℤ))
      (fun z => stageReflectedHeight γ a H hH k h z.1) := by
  let P := stageParent (interiorRoot γ a H hH h) k
  intro z w hzw
  have hbase : |extendedHeight γ h z.1 - extendedHeight γ h w.1| = 1 := by
    simpa [extendedHeight, extendInterior, z.2, w.2] using h.1.2.1 hzw
  by_cases hz : z.1 ∈ P.certificate.enclosed <;>
    by_cases hw : w.1 ∈ P.certificate.enclosed
  · change |stageReflectedHeight γ a H hH k h z.1 -
      stageReflectedHeight γ a H hH k h w.1| = 1
    rw [stageReflectedHeight_of_mem γ a H hH k h hz,
      stageReflectedHeight_of_mem γ a H hH k h hw]
    have heq : (2 * P.height - extendedHeight γ h z.1) -
        (2 * P.height - extendedHeight γ h w.1) =
        -(extendedHeight γ h z.1 - extendedHeight γ h w.1) := by ring
    change |(2 * P.height - extendedHeight γ h z.1) -
      (2 * P.height - extendedHeight γ h w.1)| = 1
    rw [heq, abs_neg]
    exact hbase
  · have hzc : z.1 ∈ P.certificate.circuit :=
      mem_circuit_of_adjacent_not_mem hz hw hzw
    have hlevel : extendedHeight γ h z.1 = P.height := P.exact_level z.1 hzc
    rw [hlevel] at hbase
    change |stageReflectedHeight γ a H hH k h z.1 -
      stageReflectedHeight γ a H hH k h w.1| = 1
    rw [stageReflectedHeight_of_mem γ a H hH k h hz,
      stageReflectedHeight_of_not_mem γ a H hH k h hw, hlevel]
    change |(2 * P.height - P.height) - extendedHeight γ h w.1| = 1
    rw [show 2 * P.height - P.height = P.height by ring]
    exact hbase
  · have hwc : w.1 ∈ P.certificate.circuit :=
      mem_circuit_of_adjacent_not_mem hw hz (coloringAdjacent_symm hzw)
    have hlevel : extendedHeight γ h w.1 = P.height := P.exact_level w.1 hwc
    rw [hlevel] at hbase
    change |stageReflectedHeight γ a H hH k h z.1 -
      stageReflectedHeight γ a H hH k h w.1| = 1
    rw [stageReflectedHeight_of_not_mem γ a H hH k h hz,
      stageReflectedHeight_of_mem γ a H hH k h hw, hlevel]
    change |extendedHeight γ h z.1 - (2 * P.height - P.height)| = 1
    rw [show 2 * P.height - P.height = P.height by ring]
    exact hbase
  · change |stageReflectedHeight γ a H hH k h z.1 -
      stageReflectedHeight γ a H hH k h w.1| = 1
    rw [stageReflectedHeight_of_not_mem γ a H hH k h hz,
      stageReflectedHeight_of_not_mem γ a H hH k h hw]
    simpa [P] using hbase

/-- The original boundary is fixed by the literal stage reflection.  At
 stage zero this holds because the root level is reflected about itself; at a
 later stage the source strict-diagonal nesting supplies the same equality by
 exterior membership.  Avoidance of one's own root enclosure is not required. -/
def StrictStageInterior (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) : Prop :=
  ∀ h : SurvivingExtension γ a H hH n, ∀ z ∈ γ.circuit,
    stageReflectedHeight γ a H hH k h.1 z = extendedHeight γ h.1 z

/-- The reflected full extension, with the actual old boundary and anchor. -/
def stageReflection (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (_ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ)
    (hstrict : StrictStageInterior γ a H hH n k)
    (h : SurvivingExtension γ a H hH n) : InteriorExtension γ a H := by
  refine ⟨⟨fun z => stageReflectedHeight γ a H hH k h.1 z.1,
    isHeightOn_stageReflectedHeight γ a H hH k h.1, ?_⟩, ?_⟩
  · change stageReflectedHeight γ a H hH k h.1 a.1 = H
    rw [hstrict h a.1 _ha]
    simpa [extendedHeight, extendInterior, a.2] using h.1.1.2.2
  · intro z hz
    change stageReflectedHeight γ a H hH k h.1 z.1 = H
    rw [hstrict h z.1 hz]
    simpa [extendedHeight, extendInterior, z.2] using h.1.2 z hz

/-- The reflected ambient root.  Its certified circuit is literally the old
 circuit, not an ad hoc replacement loop. -/
def stageReflectedRoot (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (k : ℕ)
    (h : InteriorExtension γ a H)
    (hs : ∀ z ∈ γ.circuit,
      z ∉ (stageParent (interiorRoot γ a H hH h) k).certificate.enclosed) :
    EssentialLoopDatum (stageReflectedHeight γ a H hH k h) v where
  certificate := γ.recertify _ (by
    intro z hz
    have hzD := γ.circuit_subset z hz
    change stageReflectedHeight γ a H hH k h z % 2 = 0
    rw [stageReflectedHeight_of_not_mem γ a H hH k h (hs z hz),
      show extendedHeight γ h z = H by
        simpa [extendedHeight, extendInterior, hzD] using h.2 ⟨z, hzD⟩ hz]
    exact hH)
  height := H
  exact_level := by
    intro z hz
    have hzD := γ.circuit_subset z hz
    rw [stageReflectedHeight_of_not_mem γ a H hH k h (hs z hz)]
    simpa [extendedHeight, extendInterior, hzD] using h.2 ⟨z, hzD⟩ hz

@[simp] lemma stageReflectedRoot_enclosed (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (k : ℕ)
    (h : InteriorExtension γ a H)
    (hs : ∀ z ∈ γ.circuit,
      z ∉ (stageParent (interiorRoot γ a H hH h) k).certificate.enclosed) :
    (stageReflectedRoot γ a H hH k h hs).certificate.enclosed = γ.enclosed := rfl

@[simp] lemma stageReflectedRoot_height (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (k : ℕ)
    (h : InteriorExtension γ a H)
    (hs : ∀ z ∈ γ.circuit,
      z ∉ (stageParent (interiorRoot γ a H hH h) k).certificate.enclosed) :
    (stageReflectedRoot γ a H hH k h hs).height = H := rfl

lemma extendedHeight_stageReflection (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ)
    (hstrict : StrictStageInterior γ a H hH n k)
    (h : SurvivingExtension γ a H hH n) :
    extendedHeight γ (stageReflection γ a ha H hH n k hstrict h) =
      stageReflectedHeight γ a H hH k h.1 := by
  funext z
  by_cases hz : z ∈ γ.enclosed
  · simp [extendedHeight, extendInterior, hz, stageReflection]
  · have hzP : z ∉ (stageParent (interiorRoot γ a H hH h.1) k).certificate.enclosed := by
      intro hzP
      exact hz ((stageParent_enclosed_subset (interiorRoot γ a H hH h.1) k) hzP)
    simp [extendedHeight, extendInterior, hz,
      stageReflectedHeight_of_not_mem γ a H hH k h.1 hzP]


lemma essentialSignSequence_take {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (L : List (EssentialLoopDatum h v)) (k : ℕ) :
    (Cor43.essentialSignSequence parent L).take k =
      Cor43.essentialSignSequence parent (L.take k) := by
  induction L generalizing parent k with
  | nil => simp [Cor43.essentialSignSequence]
  | cons child L ih =>
      cases k with
      | zero => rfl
      | succ k =>
          simp only [List.take_succ_cons, Cor43.essentialSignSequence, List.cons.injEq,
            true_and]
          exact ih child k

lemma essentialSignSequence_drop {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (L : List (EssentialLoopDatum h v)) (k : ℕ) :
    (Cor43.essentialSignSequence parent L).drop k =
      Cor43.essentialSignSequence ((L.take k).getLastD parent) (L.drop k) := by
  induction L generalizing parent k with
  | nil => simp [Cor43.essentialSignSequence]
  | cons child L ih =>
      cases k with
      | zero => rfl
      | succ k =>
          simp only [List.drop_succ_cons, List.take_succ_cons, List.getLastD_cons]
          exact ih child k

lemma essentialSignSequence_of_covariance_split {h h' : ℤ × ℤ → ℤ}
    {root : EssentialLoopDatum h v} {root' : EssentialLoopDatum h' v}
    {L : List (EssentialLoopDatum h v)} {L' : List (EssentialLoopDatum h' v)}
    (k : ℕ) (hk : k ≤ L.length)
    (hroot : (root'.certificate.enclosed, root'.height) =
      (root.certificate.enclosed, root.height))
    (hcov : L'.map (fun δ => (δ.certificate.enclosed, δ.height)) =
      (L.take k).map (fun δ => (δ.certificate.enclosed, δ.height)) ++
        (L.drop k).map (fun δ => (δ.certificate.enclosed,
          2 * ((L.take k).getLastD root).height - δ.height)))
    (hpchain : List.IsChain EssentialLoopStep (root :: L.take k))
    (hschain : List.IsChain EssentialLoopStep
      (((L.take k).getLastD root) :: L.drop k)) :
    Cor43.essentialSignSequence root' L' =
      (Cor43.essentialSignSequence root L).take k ++
        ((Cor43.essentialSignSequence root L).drop k).map not := by
  let f : EssentialLoopDatum h v → Finset (ℤ × ℤ) × ℤ :=
    fun δ => (δ.certificate.enclosed, δ.height)
  let f' : EssentialLoopDatum h' v → Finset (ℤ × ℤ) × ℤ :=
    fun δ => (δ.certificate.enclosed, δ.height)
  let P := (L.take k).getLastD root
  let P' := (L'.take k).getLastD root'
  change L'.map f' = (L.take k).map f ++ (L.drop k).map
    (fun δ => (δ.certificate.enclosed, 2 * P.height - δ.height)) at hcov
  have hlen : ((L.take k).map f).length = k := by
    rw [List.length_map, List.length_take_of_le hk]
  have hpre : (L'.take k).map f' = (L.take k).map f := by
    have ht := congrArg (fun X => X.take ((L.take k).map f).length) hcov
    rw [List.take_left] at ht
    rw [hlen] at ht
    simpa only [List.map_take] using ht
  have hsuf : (L'.drop k).map f' = (L.drop k).map
      (fun δ => (δ.certificate.enclosed, 2 * P.height - δ.height)) := by
    have hd := congrArg (fun X => X.drop ((L.take k).map f).length) hcov
    rw [List.drop_left] at hd
    rw [hlen] at hd
    simpa only [List.map_drop] using hd
  have hpair : (P'.certificate.enclosed, P'.height) =
      (P.certificate.enclosed, P.height) := by
    have hc := congrArg (fun X : List (Finset (ℤ × ℤ) × ℤ) =>
      X.getLastD (root'.certificate.enclosed, root'.height)) hpre
    rw [List.getLastD_map] at hc
    rw [hroot] at hc
    rw [List.getLastD_map] at hc
    exact hc
  have hpref : Cor43.essentialSignSequence root' (L'.take k) =
      Cor43.essentialSignSequence root (L.take k) := by
    apply essentialSignSequence_eq_of_heights
      (congrArg (fun q : Finset (ℤ × ℤ) × ℤ => q.2) hroot) _ hpchain
    have hh := congrArg (fun X : List (Finset (ℤ × ℤ) × ℤ) => X.map Prod.snd) hpre
    simpa [f, f', List.map_map, Function.comp_def] using hh
  have hpsuf : Cor43.essentialSignSequence P' (L'.drop k) =
      (Cor43.essentialSignSequence P (L.drop k)).map not := by
    have hPheight : P'.height = 2 * P.height - P.height := by
      have hh : P'.height = P.height :=
        congrArg (fun q : Finset (ℤ × ℤ) × ℤ => q.2) hpair
      rw [hh]
      ring
    apply essentialSignSequence_reflect_of_heights hPheight _ hschain
    have hh := congrArg (fun X : List (Finset (ℤ × ℤ) × ℤ) => X.map Prod.snd) hsuf
    simpa [f, f', List.map_map, Function.comp_def] using hh
  calc
    Cor43.essentialSignSequence root' L' =
        Cor43.essentialSignSequence root' (L'.take k) ++
          Cor43.essentialSignSequence P' (L'.drop k) :=
      essentialSignSequence_split root' L' k
    _ = Cor43.essentialSignSequence root (L.take k) ++
        (Cor43.essentialSignSequence P (L.drop k)).map not := by rw [hpref, hpsuf]
    _ = (Cor43.essentialSignSequence root L).take k ++
        ((Cor43.essentialSignSequence root L).drop k).map not := by
      rw [essentialSignSequence_take, essentialSignSequence_drop]

/-- Adaptive saturation of the already explored prefix after the explicit
 stage-`k` interior reflection.  Both enclosed domains and exact heights are
 preserved; representatives need not be. -/
def PrefixStageSaturation (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ)
    (hstrict : StrictStageInterior γ a H hH n k) : Prop :=
  ∀ h : SurvivingExtension γ a H hH n,
    (genuineEssentialTrace k
      (interiorRoot γ a H hH (stageReflection γ a ha H hH n k hstrict h))).map
        (fun δ => (δ.certificate.enclosed, δ.height)) =
    (genuineEssentialTrace k (interiorRoot γ a H hH h.1)).map
      (fun δ => (δ.certificate.enclosed, δ.height))

/-- Envelope and same-domain height-uniqueness geometry for the unexplored
 suffix beginning at the stage-`k` parent. -/
def SuffixStageGeometry (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) : Prop :=
  ∀ h : SurvivingExtension γ a H hH n,
    EssentialDescendantGeometry (n - k)
      (stageParent (interiorRoot γ a H hH h.1) k)

lemma stageParent_stageReflection_pair (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (h : SurvivingExtension γ a H hH n) :
    ((stageParent (interiorRoot γ a H hH
        (stageReflection γ a ha H hH n k hstrict h)) k).certificate.enclosed,
      (stageParent (interiorRoot γ a H hH
        (stageReflection γ a ha H hH n k hstrict h)) k).height) =
    ((stageParent (interiorRoot γ a H hH h.1) k).certificate.enclosed,
      (stageParent (interiorRoot γ a H hH h.1) k).height) := by
  let root := interiorRoot γ a H hH h.1
  let root' := interiorRoot γ a H hH (stageReflection γ a ha H hH n k hstrict h)
  have hp := hprefix h
  have hr : (root'.certificate.enclosed, root'.height) =
      (root.certificate.enclosed, root.height) := by
    exact Prod.ext rfl rfl
  have hc := congrArg
    (fun L : List (Finset (ℤ × ℤ) × ℤ) =>
      L.getLastD (root'.certificate.enclosed, root'.height)) hp
  rw [List.getLastD_map] at hc
  rw [hr] at hc
  rw [List.getLastD_map] at hc
  simpa only [stageParent] using hc

/-- Full trace covariance for the literal reflection inside the stage-`k`
 parent.  Prefix heights are fixed and every suffix height is reflected. -/
theorem stageReflectedTrace_covariance (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    (h : SurvivingExtension γ a H hH n) :
    (genuineEssentialTrace n
      (interiorRoot γ a H hH (stageReflection γ a ha H hH n k hstrict h))).map
        (fun δ => (δ.certificate.enclosed, δ.height)) =
      ((genuineEssentialTrace n (interiorRoot γ a H hH h.1)).take k).map
          (fun δ => (δ.certificate.enclosed, δ.height)) ++
        ((genuineEssentialTrace n (interiorRoot γ a H hH h.1)).drop k).map
          (fun δ => (δ.certificate.enclosed,
            2 * (stageParent (interiorRoot γ a H hH h.1) k).height - δ.height)) := by
  let root := interiorRoot γ a H hH h.1
  let root' := interiorRoot γ a H hH (stageReflection γ a ha H hH n k hstrict h)
  let P := stageParent root k
  let P' := stageParent root' k
  have hn : k + (n - k) = n := Nat.add_sub_of_le hk
  have htake : (genuineEssentialTrace n root).take k = genuineEssentialTrace k root := by
    exact (congrArg (fun N : ℕ =>
      (genuineEssentialTrace N root).take k = genuineEssentialTrace k root) hn).mp
      (genuineEssentialTrace_take_add k (n - k) root)
  have htake' : (genuineEssentialTrace n root').take k = genuineEssentialTrace k root' := by
    exact (congrArg (fun N : ℕ =>
      (genuineEssentialTrace N root').take k = genuineEssentialTrace k root') hn).mp
      (genuineEssentialTrace_take_add k (n - k) root')
  have hdrop : (genuineEssentialTrace n root).drop k =
      genuineEssentialTrace (n - k) P := by
    exact (congrArg (fun N : ℕ =>
      (genuineEssentialTrace N root).drop k = genuineEssentialTrace (n - k) P) hn).mp
      (by simpa only [P, stageParent] using
        genuineEssentialTrace_drop_eq k (n - k) root)
  have hdrop' : (genuineEssentialTrace n root').drop k =
      genuineEssentialTrace (n - k) P' := by
    exact (congrArg (fun N : ℕ =>
      (genuineEssentialTrace N root').drop k = genuineEssentialTrace (n - k) P') hn).mp
      (by simpa only [P', stageParent] using
        genuineEssentialTrace_drop_eq k (n - k) root')
  have hp' := stageParent_stageReflection_pair γ a ha H hH n k hstrict hprefix h
  have hp : (P'.certificate.enclosed, P'.height) =
      (P.certificate.enclosed, P.height) := hp'
  have hdomains : P'.certificate.enclosed = P.certificate.enclosed := congrArg Prod.fst hp
  have hheight : P'.height = 2 * P.height - P.height := by
    have hh : P'.height = P.height :=
      congrArg (fun q : Finset (ℤ × ℤ) × ℤ => q.2) hp
    rw [hh]
    ring
  have hR : ∀ z ∈ P.certificate.enclosed,
      extendedHeight γ (stageReflection γ a ha H hH n k hstrict h) z =
        2 * P.height - extendedHeight γ h.1 z := by
    intro z hz
    rw [extendedHeight_stageReflection γ a ha H hH n k hstrict h]
    exact stageReflectedHeight_of_mem γ a H hH k h.1 hz
  have htail := genuineEssentialTrace_reflect_covariance hR
    (parent := P) (parent' := P') (R := P.certificate.enclosed) (a := P.height)
    subset_rfl hdomains hheight (n - k) (hsuffix h)
  conv_lhs => rw [← List.take_append_drop k (genuineEssentialTrace n root')]
  rw [List.map_append, htake', htake, hdrop', hdrop, hprefix h]
  exact congrArg (fun X => (genuineEssentialTrace k root).map
    (fun δ => (δ.certificate.enclosed, δ.height)) ++ X) htail

/-- Reflection preserves the requested non-stopping fibre. -/
def stageSurvivingReflection (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    (h : SurvivingExtension γ a H hH n) : SurvivingExtension γ a H hH n := by
  refine ⟨stageReflection γ a ha H hH n k hstrict h, ?_⟩
  have hc := stageReflectedTrace_covariance γ a ha H hH n k hk hstrict hprefix hsuffix h
  have hl := congrArg List.length hc
  simp only [List.length_append, List.length_map] at hl
  rw [← List.length_append, List.take_append_drop, h.2] at hl
  exact hl

@[simp] lemma stageSurvivingReflection_val (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    (h : SurvivingExtension γ a H hH n) :
    (stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix h).1 =
      stageReflection γ a ha H hH n k hstrict h := rfl


/-- The actual essential signs after reflection: the explored prefix is fixed
 and every sign from stage `k` onward is reversed. -/
theorem stageSigns_stageSurvivingReflection (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    (h : SurvivingExtension γ a H hH n) :
    stageSigns γ a H hH n
        (stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix h).1 =
      (stageSigns γ a H hH n h.1).take k ++
        ((stageSigns γ a H hH n h.1).drop k).map not := by
  let root := interiorRoot γ a H hH h.1
  let root' := interiorRoot γ a H hH
    (stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix h).1
  let L := genuineEssentialTrace n root
  let L' := genuineEssentialTrace n root'
  let P := stageParent root k
  have hn : k + (n - k) = n := Nat.add_sub_of_le hk
  have htake : L.take k = genuineEssentialTrace k root := by
    exact (congrArg (fun N : ℕ =>
      (genuineEssentialTrace N root).take k = genuineEssentialTrace k root) hn).mp
      (genuineEssentialTrace_take_add k (n - k) root)
  have hdrop : L.drop k = genuineEssentialTrace (n - k) P := by
    exact (congrArg (fun N : ℕ =>
      (genuineEssentialTrace N root).drop k = genuineEssentialTrace (n - k) P) hn).mp
      (by simpa only [P, stageParent] using
        genuineEssentialTrace_drop_eq k (n - k) root)
  have hlen : k ≤ L.length := by
    have hl : L.length = n := h.2
    omega
  have hroot : (root'.certificate.enclosed, root'.height) =
      (root.certificate.enclosed, root.height) := Prod.ext rfl rfl
  have hcov0 := stageReflectedTrace_covariance γ a ha H hH n k hk
    hstrict hprefix hsuffix h
  have hcov : L'.map (fun δ => (δ.certificate.enclosed, δ.height)) =
      (L.take k).map (fun δ => (δ.certificate.enclosed, δ.height)) ++
        (L.drop k).map (fun δ => (δ.certificate.enclosed,
          2 * ((L.take k).getLastD root).height - δ.height)) := by
    simpa only [L, L', root, root', stageSurvivingReflection_val, htake,
      P, stageParent] using hcov0
  have hpchain : List.IsChain EssentialLoopStep (root :: L.take k) := by
    rw [htake]
    exact genuineEssentialTrace_isChain k root
  have hschain : List.IsChain EssentialLoopStep
      (((L.take k).getLastD root) :: L.drop k) := by
    have hs : List.IsChain EssentialLoopStep (P :: L.drop k) := by
      rw [hdrop]
      exact genuineEssentialTrace_isChain (n - k) P
    simpa only [htake, P, stageParent] using hs
  exact essentialSignSequence_of_covariance_split k hlen hroot hcov hpchain hschain

/-- All nested domains in the full history are fixed by stage reflection. -/
theorem stageHistory_stageSurvivingReflection (B : Finset (ℤ × ℤ))
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    (h : SurvivingExtension γ a H hH n) :
    stageHistory B γ a H hH n
        (stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix h).1 =
      stageHistory B γ a H hH n h.1 := by
  apply EssentialHistory.ext
  have hc := congrArg (fun X : List (Finset (ℤ × ℤ) × ℤ) => X.map Prod.fst)
    (stageReflectedTrace_covariance γ a ha H hH n k hk hstrict hprefix hsuffix h)
  simpa [stageHistory, genuineDomainTrace, essentialDomains, List.map_map,
    List.map_append, Function.comp_def] using hc


private lemma reflectHeightWithin_involution_point (R : Finset (ℤ × ℤ)) (a : ℤ)
    (h : ℤ × ℤ → ℤ) (z : ℤ × ℤ) :
    reflectHeightWithin R a (reflectHeightWithin R a h) z = h z := by
  by_cases hz : z ∈ R
  · simp [reflectHeightWithin, hz]
  · simp [reflectHeightWithin, hz]

theorem stageSurvivingReflection_involution (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    (h : SurvivingExtension γ a H hH n) :
    stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix
      (stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix h) = h := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext z
  let P := stageParent (interiorRoot γ a H hH h.1) k
  let P' := stageParent (interiorRoot γ a H hH
    (stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix h).1) k
  have hp : (P'.certificate.enclosed, P'.height) =
      (P.certificate.enclosed, P.height) :=
    stageParent_stageReflection_pair γ a ha H hH n k hstrict hprefix h
  have hdomains : P'.certificate.enclosed = P.certificate.enclosed := congrArg Prod.fst hp
  have hheight : P'.height = P.height := congrArg Prod.snd hp
  have hext : extendedHeight γ h.1 z.1 = h.1.1.1 z := by
    simp [extendedHeight, extendInterior]
  rw [← hext]
  change reflectHeightWithin P'.certificate.enclosed P'.height
    (extendedHeight γ (stageReflection γ a ha H hH n k hstrict h)) z.1 =
      extendedHeight γ h.1 z.1
  rw [extendedHeight_stageReflection γ a ha H hH n k hstrict h]
  change reflectHeightWithin P'.certificate.enclosed P'.height
    (reflectHeightWithin P.certificate.enclosed P.height (extendedHeight γ h.1)) z.1 =
      extendedHeight γ h.1 z.1
  rw [hdomains, hheight]
  exact reflectHeightWithin_involution_point P.certificate.enclosed P.height
    (extendedHeight γ h.1) z.1

/-- The literal stage reflection as an equivalence of the non-stopping fibre. -/
def stageSurvivingReflectionEquiv (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k) :
    SurvivingExtension γ a H hH n ≃ SurvivingExtension γ a H hH n where
  toFun := stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix
  invFun := stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix
  left_inv := stageSurvivingReflection_involution γ a ha H hH n k hk hstrict hprefix hsuffix
  right_inv := stageSurvivingReflection_involution γ a ha H hH n k hk hstrict hprefix hsuffix

/-- Exact invariance of the normalized uniform survival law under every
 admissible stage reflection. -/
theorem survivingUniformLaw_map_stageReflection (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    [Fintype (SurvivingExtension γ a H hH n)]
    [Nonempty (SurvivingExtension γ a H hH n)] :
    (survivingUniformLaw γ a H hH n).map
      (stageSurvivingReflectionEquiv γ a ha H hH n k hk hstrict hprefix hsuffix) =
        survivingUniformLaw γ a H hH n := by
  classical
  apply PMF.ext
  intro b
  rw [PMF.map_apply, tsum_eq_single
    ((stageSurvivingReflectionEquiv γ a ha H hH n k hk hstrict hprefix hsuffix).symm b)]
  · simp [survivingUniformLaw]
  · intro h hh
    let e := stageSurvivingReflectionEquiv γ a ha H hH n k hk hstrict hprefix hsuffix
    have hne : b ≠ e h := by
      intro heq
      apply hh
      apply e.injective
      simpa [e] using heq.symm
    dsimp [e] at hne
    simp [hne]


/-- The `i`-th actual sign, read without inventing a fallback within the
 survival range (`i < n`). -/
def stageSignAt (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ) (h : SurvivingExtension γ a H hH n)
    (i : ℕ) : Bool :=
  (stageSigns γ a H hH n h.1).getD i false

lemma stageSignAt_stageReflection_of_lt (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    (h : SurvivingExtension γ a H hH n) {i : ℕ} (hi : i < k) :
    stageSignAt γ a H hH n
        (stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix h) i =
      stageSignAt γ a H hH n h i := by
  have hs := stageSigns_stageSurvivingReflection γ a ha H hH n k hk
    hstrict hprefix hsuffix h
  have hlen : (stageSigns γ a H hH n h.1).length = n := by
    rw [stageSigns_length, h.2]
  have hkn : k ≤ (stageSigns γ a H hH n h.1).length := by omega
  have htake : ((stageSigns γ a H hH n h.1).take k).length = k :=
    List.length_take_of_le hkn
  simp only [stageSignAt, hs]
  rw [List.getD_append _ _ false i (by omega)]
  simp [List.getD_eq_getElem?_getD, hi]

lemma stageSignAt_stageReflection_self (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k < n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    (h : SurvivingExtension γ a H hH n) :
    stageSignAt γ a H hH n
        (stageSurvivingReflection γ a ha H hH n k hk.le hstrict hprefix hsuffix h) k =
      !stageSignAt γ a H hH n h k := by
  have hs := stageSigns_stageSurvivingReflection γ a ha H hH n k hk.le
    hstrict hprefix hsuffix h
  have hlen : (stageSigns γ a H hH n h.1).length = n := by
    rw [stageSigns_length, h.2]
  have hkn : k ≤ (stageSigns γ a H hH n h.1).length := by omega
  have htake : ((stageSigns γ a H hH n h.1).take k).length = k :=
    List.length_take_of_le hkn
  simp only [stageSignAt, hs]
  rw [List.getD_append_right _ _ false k (by omega)]
  rw [htake]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop,
    Nat.sub_self, Nat.add_zero]
  rw [List.getElem?_eq_getElem (show k < (stageSigns γ a H hH n h.1).length by omega)]
  cases hb : (stageSigns γ a H hH n h.1)[k] <;> simp


def boolFairAverage (F : Bool → ℝ) : ℝ := (F false + F true) / 2

/-- Finite reflection-pairing with an arbitrary invariant real observable. -/
theorem expect_invariant_mul_sign_of_equiv {α : Type*} [Fintype α] [Nonempty α]
    (e : α ≃ α) (G : α → ℝ) (s : α → Bool)
    (hG : ∀ x, G (e x) = G x) (hs : ∀ x, s (e x) = !s x) (F : Bool → ℝ) :
    (𝔼 x : α, G x * F (s x)) = (𝔼 x : α, G x) * boolFairAverage F := by
  let A := ∑ x : α, G x * F (s x)
  let A' := ∑ x : α, G x * F (!s x)
  have hAA' : A = A' := by
    have hsum := Fintype.sum_equiv e
      (fun x : α => G (e x) * F (s (e x))) (fun x : α => G x * F (s x))
      (fun x => by rw [hG, hs])
    simp only [hG, hs] at hsum
    exact hsum.symm
  have hpoint (b : Bool) : F b + F (!b) = F false + F true := by
    cases b <;> simp [add_comm]
  have hadd : A + A' = (F false + F true) * ∑ x : α, G x := by
    dsimp [A, A']
    rw [← Finset.sum_add_distrib]
    calc
      (∑ x : α, (G x * F (s x) + G x * F (!s x))) =
          ∑ x : α, G x * (F false + F true) := by
        apply Finset.sum_congr rfl
        intro x _hx
        rw [← mul_add, hpoint]
      _ = _ := by
        simpa [mul_comm] using
          (Finset.sum_mul Finset.univ (fun x : α => G x) (F false + F true)).symm
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  change A / (Fintype.card α : ℝ) = (∑ x : α, G x) / (Fintype.card α : ℝ) *
    ((F false + F true) / 2)
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance).ne'
  dsimp [A] at hAA'
  field_simp
  nlinarith

/-- One genuine stage sign is fair after multiplication by any real
 observable invariant under the explicit stage reflection. -/
theorem surviving_expect_invariant_mul_sign (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k < n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    [Fintype (SurvivingExtension γ a H hH n)]
    [Nonempty (SurvivingExtension γ a H hH n)]
    (G : SurvivingExtension γ a H hH n → ℝ)
    (hG : ∀ h, G (stageSurvivingReflection γ a ha H hH n k hk.le
      hstrict hprefix hsuffix h) = G h) (F : Bool → ℝ) :
    (𝔼 h : SurvivingExtension γ a H hH n,
        G h * F (stageSignAt γ a H hH n h k)) =
      (𝔼 h : SurvivingExtension γ a H hH n, G h) * boolFairAverage F := by
  exact expect_invariant_mul_sign_of_equiv
    (stageSurvivingReflectionEquiv γ a ha H hH n k hk.le hstrict hprefix hsuffix)
    G (fun h => stageSignAt γ a H hH n h k) hG
    (fun h => stageSignAt_stageReflection_self γ a ha H hH n k hk hstrict hprefix hsuffix h) F

/-- PMF form of the same conditional fair-sign factorization. -/
theorem survivingUniformLaw_expect_invariant_mul_sign (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k < n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    [Fintype (SurvivingExtension γ a H hH n)]
    [Nonempty (SurvivingExtension γ a H hH n)]
    (G : SurvivingExtension γ a H hH n → ℝ)
    (hG : ∀ h, G (stageSurvivingReflection γ a ha H hH n k hk.le
      hstrict hprefix hsuffix h) = G h) (F : Bool → ℝ) :
    Coupling.expect (survivingUniformLaw γ a H hH n)
        (fun h => G h * F (stageSignAt γ a H hH n h k)) =
      Coupling.expect (survivingUniformLaw γ a H hH n) G * boolFairAverage F := by
  rw [survivingUniformLaw, expect_uniformOfFintype, expect_uniformOfFintype]
  exact surviving_expect_invariant_mul_sign γ a ha H hH n k hk hstrict hprefix hsuffix G hG F


/-- All source-loop geometry required at every stage of a length-`n` stopped
 history.  This predicate contains no assertion about signs, measures or
 independence. -/
def StoppedHistoryGeometry (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ) : Prop :=
  ∀ k : ℕ, k < n → ∃ hstrict : StrictStageInterior γ a H hH n k,
    PrefixStageSaturation γ a ha H hH n k hstrict ∧ SuffixStageGeometry γ a H hH n k

/-- Product of arbitrary Boolean observables of the first `k` actual signs. -/
def rangeSignProduct (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (n k : ℕ)
    (F : ℕ → Bool → ℝ) (h : SurvivingExtension γ a H hH n) : ℝ :=
  ∏ i ∈ Finset.range k, F i (stageSignAt γ a H hH n h i)

/-- **Finite genuine-history independence.**  On the exact initial-domain
 survival fibre, the nested domain history and all finite products of genuine
 successive essential signs have the source's fair independent law. -/
theorem surviving_expect_history_signProducts (B : Finset (ℤ × ℤ))
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hgeom : StoppedHistoryGeometry γ a ha H hH n)
    [Fintype (SurvivingExtension γ a H hH n)]
    [Nonempty (SurvivingExtension γ a H hH n)]
    (G : EssentialHistory B → ℝ) (F : ℕ → Bool → ℝ) :
    (𝔼 h : SurvivingExtension γ a H hH n,
        G (stageHistory B γ a H hH n h.1) * rangeSignProduct γ a H hH n n F h) =
      (𝔼 h : SurvivingExtension γ a H hH n, G (stageHistory B γ a H hH n h.1)) *
        ∏ i ∈ Finset.range n, boolFairAverage (F i) := by
  have main : ∀ k : ℕ, k ≤ n →
      (𝔼 h : SurvivingExtension γ a H hH n,
          G (stageHistory B γ a H hH n h.1) * rangeSignProduct γ a H hH n k F h) =
        (𝔼 h : SurvivingExtension γ a H hH n, G (stageHistory B γ a H hH n h.1)) *
          ∏ i ∈ Finset.range k, boolFairAverage (F i) := by
    intro k
    induction k with
    | zero =>
        intro _hk
        simp [rangeSignProduct]
    | succ k ih =>
        intro hk
        have hklt : k < n := by omega
        obtain ⟨hstrict, hprefix, hsuffix⟩ := hgeom k hklt
        let Q : SurvivingExtension γ a H hH n → ℝ := fun h =>
          G (stageHistory B γ a H hH n h.1) * rangeSignProduct γ a H hH n k F h
        have hQ : ∀ h, Q (stageSurvivingReflection γ a ha H hH n k hklt.le
            hstrict hprefix hsuffix h) = Q h := by
          intro h
          have hh := stageHistory_stageSurvivingReflection B γ a ha H hH n k hklt.le
            hstrict hprefix hsuffix h
          have hp : rangeSignProduct γ a H hH n k F
              (stageSurvivingReflection γ a ha H hH n k hklt.le
                hstrict hprefix hsuffix h) = rangeSignProduct γ a H hH n k F h := by
            apply Finset.prod_congr rfl
            intro i hi
            rw [stageSignAt_stageReflection_of_lt γ a ha H hH n k hklt.le
              hstrict hprefix hsuffix h (Finset.mem_range.mp hi)]
          change stageHistory B γ a H hH n (stageReflection γ a ha H hH n k hstrict h) =
            stageHistory B γ a H hH n h.1 at hh
          dsimp [Q]
          rw [hh, hp]
        have hfactor := surviving_expect_invariant_mul_sign γ a ha H hH n k hklt
          hstrict hprefix hsuffix Q hQ (F k)
        have hkn : k ≤ n := by omega
        have hi := ih hkn
        change (𝔼 h : SurvivingExtension γ a H hH n,
          G (stageHistory B γ a H hH n h.1) *
            ∏ i ∈ Finset.range (k + 1), F i (stageSignAt γ a H hH n h i)) = _
        simp only [Finset.prod_range_succ, ← mul_assoc]
        exact hfactor.trans (congrArg (fun X => X * boolFairAverage (F k)) hi)
  exact main n le_rfl

/-- Normalized-PMF form of finite genuine-history independence. -/
theorem survivingUniformLaw_expect_history_signProducts (B : Finset (ℤ × ℤ))
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hgeom : StoppedHistoryGeometry γ a ha H hH n)
    [Fintype (SurvivingExtension γ a H hH n)]
    [Nonempty (SurvivingExtension γ a H hH n)]
    (G : EssentialHistory B → ℝ) (F : ℕ → Bool → ℝ) :
    Coupling.expect (survivingUniformLaw γ a H hH n)
        (fun h => G (stageHistory B γ a H hH n h.1) *
          rangeSignProduct γ a H hH n n F h) =
      Coupling.expect (survivingUniformLaw γ a H hH n)
        (fun h => G (stageHistory B γ a H hH n h.1)) *
          ∏ i ∈ Finset.range n, boolFairAverage (F i) := by
  rw [survivingUniformLaw, expect_uniformOfFintype, expect_uniformOfFintype]
  exact surviving_expect_history_signProducts B γ a ha H hH n hgeom G F


/-- At stage zero the root circuit is fixed by reflection about its own exact
 level.  This is a non-vacuous base case, not an avoidance assumption. -/
theorem strictStageInterior_zero (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (n : ℕ) :
    StrictStageInterior γ a H hH n 0 := by
  intro h z hz
  have hzD : z ∈ (stageParent (interiorRoot γ a H hH h.1) 0).certificate.enclosed := by
    exact γ.circuit_subset z hz
  rw [stageReflectedHeight_of_mem γ a H hH 0 h.1 hzD]
  have hv : extendedHeight γ h.1 z = H := by
    have hz' := γ.circuit_subset z hz
    simpa [extendedHeight, extendInterior, hz'] using h.1.2 ⟨z, hz'⟩ hz
  rw [hv]
  simp only [stageParent_zero, interiorRoot_height]
  ring

/-- No domain or height has yet been explored at stage zero. -/
theorem prefixStageSaturation_zero (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hstrict : StrictStageInterior γ a H hH n 0) :
    PrefixStageSaturation γ a ha H hH n 0 hstrict := by
  intro h
  rfl

/-- Depth-one suffix geometry is exactly the integrated one-step envelope and
 same-domain height-uniqueness input. -/
theorem suffixStageGeometry_one_zero (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (hgeom : InteriorTraceGeometry γ a H hH) :
    SuffixStageGeometry γ a H hH 1 0 := by
  intro h
  change EssentialDescendantGeometry 1 (interiorRoot γ a H hH h.1)
  exact ⟨(hgeom h.1).1, (hgeom h.1).2,
    fun _ _ => essentialDescendantGeometry_zero _⟩

/-- The integrated one-step geometric hypotheses instantiate the new
 arbitrary-stage interface at length one. -/
theorem stoppedHistoryGeometry_one (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0)
    (hgeom : InteriorTraceGeometry γ a H hH) :
    StoppedHistoryGeometry γ a ha H hH 1 := by
  intro k hk
  have hk0 : k = 0 := by omega
  subst k
  exact ⟨strictStageInterior_zero γ a H hH 1,
    prefixStageSaturation_zero γ a ha H hH 1 _,
    suffixStageGeometry_one_zero γ a H hH hgeom⟩

end
end SquareIce.RaySpinka.GenuineExplorationHistory
