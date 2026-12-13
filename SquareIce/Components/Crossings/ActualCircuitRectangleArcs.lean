import SquareIce.Components.Crossings.ActualSameScaleCrossingBridge
import SquareIce.TorusLimit.SourceJordanArm

/-!
# Rectangle arcs cut from actual signed-agreement circuits

An arc cut from a circuit must be a contiguous infix: an arbitrary sublist can
skip a diagonal-adjacency step.  We prove the resulting path and rectangle
entry/exit lemmas, then assemble one positive and one negative arc into the
literal ordered two-crossing event.  Jordan-nested alternating circuits supply
exactly the required opposite signs.  The infix, side-order and endpoint
premises remain explicit geometric inputs.
-/

namespace SquareIce.OrderedRectangleCrossings

open Components

/-- A contiguous infix of an actual signed-agreement path is an actual
signed-agreement path.  This is false for arbitrary sublists. -/
theorem signedAgreementPath_of_isInfix {h : ℤ × ℤ → ℤ} {κ : ℤ}
    {γ arc : List (ℤ × ℤ)} (hp : SignedAgreementPath h κ γ)
    (harc : arc <:+: γ) : SignedAgreementPath h κ arc := by
  constructor
  · rw [List.forall_iff_forall_mem]
    intro v hv
    exact List.forall_iff_forall_mem.mp hp.1 v (harc.subset hv)
  · exact hp.2.infix harc

/-- Cut one literal rectangle crossing from entry and exit vertices of an
actual signed-agreement path. -/
theorem crossesFrom_of_signedAgreementPath_infix {h : ℤ × ℤ → ℤ}
    {x z w : ℤ × ℤ} {n : ℕ} {d : Fin 4} {sign : ℤ} {γ arc : List (ℤ × ℤ)}
    (hp : SignedAgreementPath h sign γ) (harc : arc <:+: γ)
    (hhead : arc.head? = some z) (hlast : arc.getLast? = some w)
    (hstart : crossingProgress d (z - x) = crossingStart n d)
    (hend : crossingProgress d (w - x) = crossingStart n d + (n : ℤ))
    (hsupport : ∀ v ∈ arc, Components.integerToPlane v ∈ crossingRectangle x n d) :
    CrossesFrom (SignedAgreementPath h) x n d sign z :=
  ⟨arc, w, hhead, hlast, hstart, hend, hsupport,
    signedAgreementPath_of_isInfix hp harc⟩

/-- The circuit-specialized entry/exit lemma. -/
theorem crossesFrom_of_signedAgreementCircuit_infix {h : ℤ × ℤ → ℤ}
    {x z w : ℤ × ℤ} {n : ℕ} {d : Fin 4} {sign : ℤ} {γ arc : List (ℤ × ℤ)}
    (hp : SignedAgreementCircuit h sign γ) (harc : arc <:+: γ)
    (hhead : arc.head? = some z) (hlast : arc.getLast? = some w)
    (hstart : crossingProgress d (z - x) = crossingStart n d)
    (hend : crossingProgress d (w - x) = crossingStart n d + (n : ℤ))
    (hsupport : ∀ v ∈ arc, Components.integerToPlane v ∈ crossingRectangle x n d) :
    CrossesFrom (SignedAgreementPath h) x n d sign z :=
  crossesFrom_of_signedAgreementPath_infix hp.path harc hhead hlast hstart hend hsupport

/-- Positive and negative arcs cut from opposite-signed paths are disjoint. -/
theorem disjoint_signedAgreementPath_infix_one_neg_one {h : ℤ × ℤ → ℤ}
    {γplus γminus arcPlus arcMinus : List (ℤ × ℤ)}
    (hp : SignedAgreementPath h 1 γplus) (hm : SignedAgreementPath h (-1) γminus)
    (hplus : arcPlus <:+: γplus) (hminus : arcMinus <:+: γminus) :
    arcPlus.Disjoint arcMinus :=
  disjoint_signedAgreementPath_one_neg_one
    (signedAgreementPath_of_isInfix hp hplus) (signedAgreementPath_of_isInfix hm hminus)

/-- Two actual crossings with ordered starts and opposite signs form the
literal length-two ordered event. -/
theorem hasOrderedCrossings_two {h : ℤ × ℤ → ℤ} {x zPlus zMinus : ℤ × ℤ}
    {n : ℕ} {d : Fin 4}
    (horder : crossingOrder d (zPlus - x) < crossingOrder d (zMinus - x))
    (hplus : CrossesFrom (SignedAgreementPath h) x n d 1 zPlus)
    (hminus : CrossesFrom (SignedAgreementPath h) x n d (-1) zMinus) :
    HasOrderedCrossings h x n d 1 2 := by
  refine ⟨![zPlus, zMinus], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    · exact hplus
    · exact hminus

/-- A positive circuit arc followed on the starting side by a negative
circuit arc gives two alternating rectangle crossings. -/
theorem hasOrderedCrossings_two_of_signedAgreementCircuits {h : ℤ × ℤ → ℤ}
    {x zPlus zMinus wPlus wMinus : ℤ × ℤ} {n : ℕ} {d : Fin 4}
    {γplus γminus arcPlus arcMinus : List (ℤ × ℤ)}
    (hp : SignedAgreementCircuit h 1 γplus) (hm : SignedAgreementCircuit h (-1) γminus)
    (hplus : arcPlus <:+: γplus) (hminus : arcMinus <:+: γminus)
    (hheadPlus : arcPlus.head? = some zPlus)
    (hlastPlus : arcPlus.getLast? = some wPlus)
    (hstartPlus : crossingProgress d (zPlus - x) = crossingStart n d)
    (hendPlus : crossingProgress d (wPlus - x) = crossingStart n d + (n : ℤ))
    (hsupportPlus : ∀ v ∈ arcPlus, Components.integerToPlane v ∈ crossingRectangle x n d)
    (hheadMinus : arcMinus.head? = some zMinus)
    (hlastMinus : arcMinus.getLast? = some wMinus)
    (hstartMinus : crossingProgress d (zMinus - x) = crossingStart n d)
    (hendMinus : crossingProgress d (wMinus - x) = crossingStart n d + (n : ℤ))
    (hsupportMinus : ∀ v ∈ arcMinus, Components.integerToPlane v ∈ crossingRectangle x n d)
    (horder : crossingOrder d (zPlus - x) < crossingOrder d (zMinus - x)) :
    HasOrderedCrossings h x n d 1 2 :=
  hasOrderedCrossings_two horder
    (crossesFrom_of_signedAgreementCircuit_infix hp hplus hheadPlus hlastPlus
      hstartPlus hendPlus hsupportPlus)
    (crossesFrom_of_signedAgreementCircuit_infix hm hminus hheadMinus hlastMinus
      hstartMinus hendMinus hsupportMinus)

/-- The accepted Jordan nesting structure has exactly the positive outer and
negative inner signs needed by the two-arc constructor.  All rectangle cutting
and start-order premises remain explicit. -/
theorem hasOrderedCrossings_two_of_jordanNestedAlternatingCircuits
    {h : ℤ × ℤ → ℤ} {seed x zPlus zMinus wPlus wMinus : ℤ × ℤ} {r R n : ℕ}
    {d : Fin 4} {arcPlus arcMinus : List (ℤ × ℤ)}
    (A : JordanNestedAlternatingCircuits h seed r R)
    (hplus : arcPlus <:+: A.outer) (hminus : arcMinus <:+: A.inner)
    (hheadPlus : arcPlus.head? = some zPlus)
    (hlastPlus : arcPlus.getLast? = some wPlus)
    (hstartPlus : crossingProgress d (zPlus - x) = crossingStart n d)
    (hendPlus : crossingProgress d (wPlus - x) = crossingStart n d + (n : ℤ))
    (hsupportPlus : ∀ v ∈ arcPlus, Components.integerToPlane v ∈ crossingRectangle x n d)
    (hheadMinus : arcMinus.head? = some zMinus)
    (hlastMinus : arcMinus.getLast? = some wMinus)
    (hstartMinus : crossingProgress d (zMinus - x) = crossingStart n d)
    (hendMinus : crossingProgress d (wMinus - x) = crossingStart n d + (n : ℤ))
    (hsupportMinus : ∀ v ∈ arcMinus, Components.integerToPlane v ∈ crossingRectangle x n d)
    (horder : crossingOrder d (zPlus - x) < crossingOrder d (zMinus - x)) :
    HasOrderedCrossings h x n d 1 2 :=
  hasOrderedCrossings_two_of_signedAgreementCircuits A.outer_signed A.inner_signed
    hplus hminus hheadPlus hlastPlus hstartPlus hendPlus hsupportPlus
    hheadMinus hlastMinus hstartMinus hendMinus hsupportMinus horder

/-- The two arcs selected from Jordan-nested alternating circuits are
vertex-disjoint, independently of the remaining rectangle hypotheses. -/
theorem disjoint_arcs_of_jordanNestedAlternatingCircuits
    {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ} {r R : ℕ} {arcPlus arcMinus : List (ℤ × ℤ)}
    (A : JordanNestedAlternatingCircuits h seed r R)
    (hplus : arcPlus <:+: A.outer) (hminus : arcMinus <:+: A.inner) :
    arcPlus.Disjoint arcMinus :=
  disjoint_signedAgreementPath_infix_one_neg_one
    A.outer_signed.path A.inner_signed.path hplus hminus

/-- Two ordered actual crossings give a nonzero published rectangle count. -/
theorem two_le_orderedCrossingCount {h : ℤ × ℤ → ℤ} {x zPlus zMinus : ℤ × ℤ}
    {n : ℕ} {d : Fin 4}
    (horder : crossingOrder d (zPlus - x) < crossingOrder d (zMinus - x))
    (hplus : CrossesFrom (SignedAgreementPath h) x n d 1 zPlus)
    (hminus : CrossesFrom (SignedAgreementPath h) x n d (-1) zMinus) :
    2 ≤ orderedCrossingCount h x n d := by
  have htwo : HasOrderedCrossings h x n d 1 (2 * 1) := by
    simpa using hasOrderedCrossings_two horder hplus hminus
  exact (le_orderedCrossingCount_iff h x n d 1).mpr htwo

/-- The two actual crossings charge the literal environment crossing counter. -/
theorem two_le_actualOrderedCrossingZ {ω : Environment} {x zPlus zMinus : ℤ × ℤ}
    {t : ℝ} {d : Fin 4}
    (horder : crossingOrder d (zPlus - x) < crossingOrder d (zMinus - x))
    (hplus : CrossesFrom (SignedAgreementPath (normalizedHeight ω)) x (crossingN t) d 1 zPlus)
    (hminus : CrossesFrom (SignedAgreementPath (normalizedHeight ω)) x (crossingN t) d (-1) zMinus) :
    2 ≤ actualOrderedCrossingZ ω x t d := by
  change 2 ≤ orderedCrossingCount (normalizedHeight ω) x (crossingN t) d
  exact two_le_orderedCrossingCount horder hplus hminus

/-- Circuit entry/exit arcs therefore give a nonzero literal
`actualOrderedCrossingZ` on the actual full-plane environment. -/
theorem two_le_actualOrderedCrossingZ_of_signedAgreementCircuits
    {ω : Environment} {x zPlus zMinus wPlus wMinus : ℤ × ℤ} {t : ℝ} {d : Fin 4}
    {γplus γminus arcPlus arcMinus : List (ℤ × ℤ)}
    (hp : SignedAgreementCircuit (normalizedHeight ω) 1 γplus)
    (hm : SignedAgreementCircuit (normalizedHeight ω) (-1) γminus)
    (hplus : arcPlus <:+: γplus) (hminus : arcMinus <:+: γminus)
    (hheadPlus : arcPlus.head? = some zPlus)
    (hlastPlus : arcPlus.getLast? = some wPlus)
    (hstartPlus : crossingProgress d (zPlus - x) = crossingStart (crossingN t) d)
    (hendPlus : crossingProgress d (wPlus - x) = crossingStart (crossingN t) d + (crossingN t : ℤ))
    (hsupportPlus : ∀ v ∈ arcPlus,
      Components.integerToPlane v ∈ crossingRectangle x (crossingN t) d)
    (hheadMinus : arcMinus.head? = some zMinus)
    (hlastMinus : arcMinus.getLast? = some wMinus)
    (hstartMinus : crossingProgress d (zMinus - x) = crossingStart (crossingN t) d)
    (hendMinus : crossingProgress d (wMinus - x) = crossingStart (crossingN t) d + (crossingN t : ℤ))
    (hsupportMinus : ∀ v ∈ arcMinus,
      Components.integerToPlane v ∈ crossingRectangle x (crossingN t) d)
    (horder : crossingOrder d (zPlus - x) < crossingOrder d (zMinus - x)) :
    2 ≤ actualOrderedCrossingZ ω x t d := by
  apply two_le_actualOrderedCrossingZ horder
  · exact crossesFrom_of_signedAgreementCircuit_infix hp hplus hheadPlus hlastPlus
      hstartPlus hendPlus hsupportPlus
  · exact crossesFrom_of_signedAgreementCircuit_infix hm hminus hheadMinus hlastMinus
      hstartMinus hendMinus hsupportMinus

end SquareIce.OrderedRectangleCrossings
