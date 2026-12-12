import SquareIce.RaySpinka.Exploration.AdaptiveEssential

/-!
# Actual square-ice height reflection across an essential circuit

A certified enclosure has a useful sharp boundary property: an enclosed site
adjacent to an exterior site lies on the circuit. Consequently reflection
`h ↦ 2H-h` inside an exact level-`H` essential enclosure is again an actual
unit-step height. We normalize it at the origin and construct the corresponding
square-ice environment by `arrowOfHeight`.

For a parent surrounding the origin, the normalized reflected height is `-h`
inside the parent. Thus the recursive adaptive trace from
`RaySpinkaAdaptiveEssential` is invariant under this literally constructed
square-ice environment reflection. No assertion is made that a finite or
infinite square-ice probability law is preserved by the reflection; that is a
separate measure-theoretic input.
-/

namespace SquareIce.RaySpinka

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

open SquareIce

lemma coloringAdjacent_symm {z w : ℤ × ℤ} (h : ColoringAdjacent z w) :
    ColoringAdjacent w z := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

/-- The enclosed side of an enclosed/exterior nearest-neighbour edge is on
the certified circuit. This follows from the exact `separates` field, not from
an additional polygon assumption. -/
lemma mem_circuit_of_adjacent_not_mem {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ} {q : ℤ}
    {γ : CertifiedLevelLoop h v q} {z w : ℤ × ℤ}
    (hz : z ∈ γ.enclosed) (hw : w ∉ γ.enclosed)
    (hzw : ColoringAdjacent z w) : z ∈ γ.circuit := by
  by_contra hzc
  have hwc : w ∉ γ.circuit := by
    intro hwc
    exact hw (γ.circuit_subset w hwc)
  have hwr : Relation.ReflTransGen (AvoidingColoringStep γ.circuit) w γ.exterior := by
    by_contra hnreach
    exact hw ((γ.separates w).mpr (Or.inr hnreach))
  have hznr : ¬ Relation.ReflTransGen (AvoidingColoringStep γ.circuit) z γ.exterior :=
    ((γ.separates z).mp hz).resolve_left hzc
  exact hznr (Relation.ReflTransGen.head ⟨hzw, hzc, hwc⟩ hwr)

/-- Reflection of a height about `a` inside `R`, with no change outside. -/
def reflectHeightWithin (R : Finset (ℤ × ℤ)) (a : ℤ)
    (h : ℤ × ℤ → ℤ) (z : ℤ × ℤ) : ℤ :=
  if z ∈ R then 2 * a - h z else h z

@[simp] lemma reflectHeightWithin_of_mem {R : Finset (ℤ × ℤ)} {a : ℤ}
    {h : ℤ × ℤ → ℤ} {z : ℤ × ℤ} (hz : z ∈ R) :
    reflectHeightWithin R a h z = 2 * a - h z := by simp [reflectHeightWithin, hz]

@[simp] lemma reflectHeightWithin_of_not_mem {R : Finset (ℤ × ℤ)} {a : ℤ}
    {h : ℤ × ℤ → ℤ} {z : ℤ × ℤ} (hz : z ∉ R) :
    reflectHeightWithin R a h z = h z := by simp [reflectHeightWithin, hz]

/-- Exact-level reflection across a certified essential circuit preserves the
actual square-lattice unit-step height predicate. -/
lemma isHeight_reflectHeightWithin {h : ℤ × ℤ → ℤ}
    (γ : EssentialLoopDatum h (0 : ℤ × ℤ)) (hh : IsHeight h) :
    IsHeight (reflectHeightWithin γ.certificate.enclosed γ.height h) := by
  rw [isHeight_iff_adjacent] at hh ⊢
  intro z w hzw
  by_cases hz : z ∈ γ.certificate.enclosed <;>
    by_cases hw : w ∈ γ.certificate.enclosed
  · have hbase := hh z w hzw
    rw [reflectHeightWithin_of_mem hz, reflectHeightWithin_of_mem hw]
    have heq : (2 * γ.height - h z) - (2 * γ.height - h w) = -(h z - h w) := by ring
    rw [heq, abs_neg]
    exact hbase
  · have hzc : z ∈ γ.certificate.circuit :=
      mem_circuit_of_adjacent_not_mem hz hw hzw
    have hlevel : h z = γ.height := γ.exact_level z hzc
    have hbase := hh z w hzw
    rw [hlevel] at hbase
    rw [reflectHeightWithin_of_mem hz, reflectHeightWithin_of_not_mem hw, hlevel]
    ring_nf at hbase ⊢
    exact hbase
  · have hwc : w ∈ γ.certificate.circuit :=
      mem_circuit_of_adjacent_not_mem hw hz (coloringAdjacent_symm hzw)
    have hlevel : h w = γ.height := γ.exact_level w hwc
    have hbase := hh z w hzw
    rw [hlevel] at hbase
    rw [reflectHeightWithin_of_not_mem hz, reflectHeightWithin_of_mem hw, hlevel]
    ring_nf at hbase ⊢
    exact hbase
  · simpa [reflectHeightWithin_of_not_mem hz, reflectHeightWithin_of_not_mem hw]
      using hh z w hzw

/-- Origin-normalized exact-level reflection. Since the origin is enclosed,
`-2H` is exactly the shift which restores value zero at the origin. -/
def normalizedEssentialReflection {h : ℤ × ℤ → ℤ}
    (γ : EssentialLoopDatum h (0 : ℤ × ℤ)) (z : ℤ × ℤ) : ℤ :=
  reflectHeightWithin γ.certificate.enclosed γ.height h z - 2 * γ.height

lemma normalizedEssentialReflection_of_mem {h : ℤ × ℤ → ℤ}
    {γ : EssentialLoopDatum h (0 : ℤ × ℤ)} {z : ℤ × ℤ}
    (hz : z ∈ γ.certificate.enclosed) :
    normalizedEssentialReflection γ z = -h z := by
  simp [normalizedEssentialReflection, hz]

lemma normalizedEssentialReflection_of_not_mem {h : ℤ × ℤ → ℤ}
    {γ : EssentialLoopDatum h (0 : ℤ × ℤ)} {z : ℤ × ℤ}
    (hz : z ∉ γ.certificate.enclosed) :
    normalizedEssentialReflection γ z = h z - 2 * γ.height := by
  simp [normalizedEssentialReflection, hz]

lemma isHeight_normalizedEssentialReflection {h : ℤ × ℤ → ℤ}
    (γ : EssentialLoopDatum h (0 : ℤ × ℤ)) (hh : IsHeight h) :
    IsHeight (normalizedEssentialReflection γ) := by
  have hr := isHeight_reflectHeightWithin γ hh
  rw [isHeight_iff_adjacent] at hr ⊢
  intro z w hzw
  have hbase := hr z w hzw
  change |(reflectHeightWithin γ.certificate.enclosed γ.height h z - 2 * γ.height) -
    (reflectHeightWithin γ.certificate.enclosed γ.height h w - 2 * γ.height)| = 1
  ring_nf at hbase ⊢
  exact hbase

lemma normalizedEssentialReflection_zero {h : ℤ × ℤ → ℤ}
    (γ : EssentialLoopDatum h (0 : ℤ × ℤ)) (h0 : h 0 = 0) :
    normalizedEssentialReflection γ 0 = 0 := by
  rw [normalizedEssentialReflection_of_mem γ.certificate.target_mem, h0, neg_zero]

/-- Forget only the level proof of an essential certificate. -/
def essentialGeometry {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (γ : EssentialLoopDatum h v) : LoopGeometry v where
  circuit := γ.certificate.circuit
  enclosed := γ.certificate.enclosed
  exterior := γ.certificate.exterior
  target_mem := γ.certificate.target_mem
  circuit_subset := γ.certificate.circuit_subset
  exterior_not_mem := γ.certificate.exterior_not_mem
  exterior_not_circuit := γ.certificate.exterior_not_circuit
  separates := γ.certificate.separates
  level := by intro z hz; simp
  circuit_ne := γ.certificate.circuit_ne

/-- The same parent circuit at an arbitrary height which negates `h` on the
parent enclosure. This formulation needs no dependent equality recast. -/
def negatedRoot {h : ℤ × ℤ → ℤ} (γ : EssentialLoopDatum h (0 : ℤ × ℤ))
    (h' : ℤ × ℤ → ℤ)
    (hneg : ∀ z ∈ γ.certificate.enclosed, h' z = -h z) : EssentialLoopDatum h' 0 where
  certificate := (essentialGeometry γ).recertify _ (by
    intro z hz
    have hz' : z ∈ γ.certificate.circuit := hz
    rw [hneg z (γ.certificate.circuit_subset z hz'), γ.exact_level z hz']
    have he := γ.height_even
    omega)
  height := -γ.height
  exact_level := by
    intro z hz
    have hz' : z ∈ γ.certificate.circuit := hz
    rw [hneg z (γ.certificate.circuit_subset z hz')]
    exact congrArg Neg.neg (γ.exact_level z hz')

/-- The same parent circuit with its normalized reflected exact level `-H`. -/
def normalizedReflectedRoot {h : ℤ × ℤ → ℤ}
    (γ : EssentialLoopDatum h (0 : ℤ × ℤ)) :
    EssentialLoopDatum (normalizedEssentialReflection γ) 0 :=
  negatedRoot γ _ (fun _ hz => normalizedEssentialReflection_of_mem hz)

@[simp] lemma normalizedReflectedRoot_enclosed {h : ℤ × ℤ → ℤ}
    (γ : EssentialLoopDatum h (0 : ℤ × ℤ)) :
    (normalizedReflectedRoot γ).certificate.enclosed = γ.certificate.enclosed := rfl

/-- The concrete reflected square-ice environment associated to an actual
environment and one of its exact essential parent loops around the origin. -/
def essentialReflectedEnvironment (ω : Environment)
    (γ : EssentialLoopDatum (normalizedHeight ω) (0 : ℤ × ℤ)) : Environment :=
  arrowOfHeight (normalizedEssentialReflection γ)
    ((isHeight_iff_oneLipschitz _).mp
      (isHeight_normalizedEssentialReflection γ
        ((isHeight_iff_oneLipschitz _).mpr (normalizedHeight_oneLipschitz ω))))

/-- `arrowOfHeight` really has the intended normalized reflected height. -/
lemma normalizedHeight_essentialReflectedEnvironment (ω : Environment)
    (γ : EssentialLoopDatum (normalizedHeight ω) (0 : ℤ × ℤ)) :
    normalizedHeight (essentialReflectedEnvironment ω γ) =
      normalizedEssentialReflection γ := by
  symm
  apply normalizedHeight_unique
    (normalizedEssentialReflection_zero γ (normalizedHeight_zero ω))
  exact arrowOfHeight_rep _ _

/-- Origin-normalized reflection preserves the literal adaptive outermost
trace for any height. -/
lemma adaptiveDomainTrace_normalizedReflectedRoot {h : ℤ × ℤ → ℤ}
    (G : Finset (LoopGeometry (0 : ℤ × ℤ))) (fuel : ℕ)
    (γ : EssentialLoopDatum h 0) :
    adaptiveDomainTrace G fuel (normalizedReflectedRoot γ) =
      adaptiveDomainTrace G fuel γ := by
  apply adaptiveDomainTrace_reflected (parent := γ)
    (parent' := normalizedReflectedRoot γ) (R := γ.certificate.enclosed) (a := 0)
  · intro z hz
    rw [normalizedEssentialReflection_of_mem hz]
    ring
  · exact fun _ hz => hz
  · rfl
  · simp [normalizedReflectedRoot, negatedRoot]

/-- Reflected height sequence for the actual recursively selected essential
trace. -/
lemma adaptiveEssentialTrace_normalizedReflectedRoot_heights {h : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry (0 : ℤ × ℤ))} (fuel : ℕ)
    (γ : EssentialLoopDatum h 0) :
    (adaptiveEssentialTrace G fuel (normalizedReflectedRoot γ)).map
        (fun δ => δ.height) =
      (adaptiveEssentialTrace G fuel γ).map (fun δ => -δ.height) := by
  have hc := adaptiveEssentialTrace_reflect_heights (G := G) (parent := γ)
    (parent' := normalizedReflectedRoot γ) (R := γ.certificate.enclosed) (a := 0)
    (by intro z hz; rw [normalizedEssentialReflection_of_mem hz]; ring)
    (fun _ hz => hz) rfl (by simp [normalizedReflectedRoot, negatedRoot]) fuel
  simpa only [mul_zero, zero_sub] using hc

/-- The same negated root at the normalized height of the actual reflected
square-ice environment. -/
def actualReflectedRoot (ω : Environment)
    (γ : EssentialLoopDatum (normalizedHeight ω) (0 : ℤ × ℤ)) :
    EssentialLoopDatum (normalizedHeight (essentialReflectedEnvironment ω γ)) 0 :=
  negatedRoot γ _ (by
    intro z hz
    rw [normalizedHeight_essentialReflectedEnvironment]
    exact normalizedEssentialReflection_of_mem hz)

/-- The trace statement for the actual constructed square-ice environment,
with the parent root transported along the proved normalized-height equality. -/
lemma adaptiveDomainTrace_essentialReflectedEnvironment (ω : Environment)
    (γ : EssentialLoopDatum (normalizedHeight ω) (0 : ℤ × ℤ))
    (G : Finset (LoopGeometry (0 : ℤ × ℤ))) (fuel : ℕ) :
    adaptiveDomainTrace G fuel (actualReflectedRoot ω γ) =
      adaptiveDomainTrace G fuel γ := by
  apply adaptiveDomainTrace_reflected (parent := γ) (parent' := actualReflectedRoot ω γ)
    (R := γ.certificate.enclosed) (a := 0)
  · intro z hz
    rw [normalizedHeight_essentialReflectedEnvironment,
      normalizedEssentialReflection_of_mem hz]
    ring
  · exact fun _ hz => hz
  · rfl
  · simp [actualReflectedRoot, negatedRoot]

end
end SquareIce.RaySpinka

namespace SquareIce.RaySpinka

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

open SquareIce

/-- Origin-normalized essential reflection is an exact involution on heights. -/
lemma normalizedEssentialReflection_involution {h : ℤ × ℤ → ℤ}
    (γ : EssentialLoopDatum h (0 : ℤ × ℤ)) :
    normalizedEssentialReflection (normalizedReflectedRoot γ) = h := by
  funext z
  by_cases hz : z ∈ γ.certificate.enclosed
  · have hz' : z ∈ (normalizedReflectedRoot γ).certificate.enclosed := hz
    rw [normalizedEssentialReflection_of_mem hz',
      normalizedEssentialReflection_of_mem hz, neg_neg]
  · have hz' : z ∉ (normalizedReflectedRoot γ).certificate.enclosed := hz
    rw [normalizedEssentialReflection_of_not_mem hz',
      normalizedEssentialReflection_of_not_mem hz]
    simp [normalizedReflectedRoot, negatedRoot]

/-- The same involution identity with the root expressed at the actual
normalized height of the first reflected environment. -/
lemma normalizedEssentialReflection_actualReflectedRoot (ω : Environment)
    (γ : EssentialLoopDatum (normalizedHeight ω) (0 : ℤ × ℤ)) :
    normalizedEssentialReflection (actualReflectedRoot ω γ) = normalizedHeight ω := by
  funext z
  by_cases hz : z ∈ γ.certificate.enclosed
  · have hz' : z ∈ (actualReflectedRoot ω γ).certificate.enclosed := hz
    rw [normalizedEssentialReflection_of_mem hz']
    change -normalizedHeight (essentialReflectedEnvironment ω γ) z = normalizedHeight ω z
    rw [normalizedHeight_essentialReflectedEnvironment,
      normalizedEssentialReflection_of_mem hz, neg_neg]
  · have hz' : z ∉ (actualReflectedRoot ω γ).certificate.enclosed := hz
    rw [normalizedEssentialReflection_of_not_mem hz']
    have hheight : (actualReflectedRoot ω γ).height = -γ.height := by
      simp [actualReflectedRoot, negatedRoot]
    rw [hheight, normalizedHeight_essentialReflectedEnvironment,
      normalizedEssentialReflection_of_not_mem hz]
    ring

/-- The actual square-ice environment reflection is an involution, with its
previous exact-level parent used in both applications. -/
lemma essentialReflectedEnvironment_involution (ω : Environment)
    (γ : EssentialLoopDatum (normalizedHeight ω) (0 : ℤ × ℤ)) :
    essentialReflectedEnvironment (essentialReflectedEnvironment ω γ)
      (actualReflectedRoot ω γ) = ω := by
  have hn : normalizedHeight (essentialReflectedEnvironment
      (essentialReflectedEnvironment ω γ) (actualReflectedRoot ω γ)) =
      normalizedHeight ω :=
    (normalizedHeight_essentialReflectedEnvironment _ _).trans
      (normalizedEssentialReflection_actualReflectedRoot ω γ)
  apply Environment.ext
  · funext x
    have hleft := (normalizedHeight_rep (essentialReflectedEnvironment
      (essentialReflectedEnvironment ω γ) (actualReflectedRoot ω γ)) x).1
    have hright := (normalizedHeight_rep ω x).1
    rw [hn] at hleft
    exact hleft.trans hright.symm
  · funext x
    have hleft := (normalizedHeight_rep (essentialReflectedEnvironment
      (essentialReflectedEnvironment ω γ) (actualReflectedRoot ω γ)) x).2
    have hright := (normalizedHeight_rep ω x).2
    rw [hn] at hleft
    exact hleft.trans hright.symm

end
end SquareIce.RaySpinka

namespace SquareIce.RaySpinka

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

open SquareIce

/-- The actual adaptive environment trace packaged in the existing history
carrier used by the prefix filtration. -/
def adaptiveHistory {h : ℤ × ℤ → ℤ} (B : Finset (ℤ × ℤ))
    (G : Finset (LoopGeometry (0 : ℤ × ℤ))) (fuel : ℕ)
    (γ : EssentialLoopDatum h 0) : EssentialHistory B where
  domains := adaptiveDomainTrace G fuel γ
  nested := adaptiveDomainTrace_nested G fuel γ

@[simp] lemma adaptiveHistory_domains {h : ℤ × ℤ → ℤ} (B : Finset (ℤ × ℤ))
    (G : Finset (LoopGeometry (0 : ℤ × ℤ))) (fuel : ℕ)
    (γ : EssentialLoopDatum h 0) :
    (adaptiveHistory B G fuel γ).domains = adaptiveDomainTrace G fuel γ := rfl

/-- The complete existing history observable, including all inside/outside and
first-inside data derived from its domains, is fixed by the actual reflected
square-ice environment. -/
lemma adaptiveHistory_essentialReflectedEnvironment (ω : Environment)
    (γ : EssentialLoopDatum (normalizedHeight ω) (0 : ℤ × ℤ))
    (B : Finset (ℤ × ℤ)) (G : Finset (LoopGeometry (0 : ℤ × ℤ))) (fuel : ℕ) :
    adaptiveHistory B G fuel (actualReflectedRoot ω γ) = adaptiveHistory B G fuel γ := by
  apply EssentialHistory.ext
  exact adaptiveDomainTrace_essentialReflectedEnvironment ω γ G fuel

end
end SquareIce.RaySpinka
