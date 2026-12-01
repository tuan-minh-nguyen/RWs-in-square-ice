import SquareIce.Components.ActualCircuitRectangleExtraction
import SquareIce.Components.ActualCircuitRectangleAlternating

/-!
# Annulus-supported contact windows and actual alternating crossings

The transverse bound for a rectangle is derived from a coordinate-box support
bound, not assumed separately. If the circuit box has radius `R`, the
rectangle centre lies in a concentric box of radius `B`, and `R+B ≤ 24*n`,
then every circuit vertex has the required transverse coordinates.

A contact window records literal start/end indices. Its `clean` field says
that no other start contact lies strictly between the two contacts in the
orientation being traversed. Consequently canonical extraction starts at the
supplied index. Both entry-before-exit and exit-before-entry are handled; the
latter uses the actual reversed path. Two such windows on opposite-signed
circuits assemble the literal length-two alternating crossing event.
-/

namespace SquareIce.OrderedRectangleCrossings

open Components TorusLimit

/-- The same-centre coordinate-box bound in the east direction. -/
theorem crossingOrder_bounds_of_mem_centeredFaceBox_sameCenter
    {x z : ℤ × ℤ} {R n : ℕ} (hz : z ∈ centeredFaceBox x R)
    (hR : R ≤ 24 * n) :
    -(24 * (n : ℤ)) ≤ crossingOrder 0 (z - x) ∧
      crossingOrder 0 (z - x) ≤ 24 * (n : ℤ) := by
  have hz' := mem_centeredFaceBox.mp hz
  have hR' : (R : ℤ) ≤ 24 * (n : ℤ) := by exact_mod_cast hR
  norm_num [crossingOrder]
  omega

/-- The exact off-center correction in every direction: `R+B ≤ 24*n`. -/
theorem crossingOrder_bounds_of_mem_centeredFaceBox
    {seed x z : ℤ × ℤ} {R B n : ℕ} {d : Fin 4}
    (hz : z ∈ centeredFaceBox seed R) (hx : x ∈ centeredFaceBox seed B)
    (hRB : R + B ≤ 24 * n) :
    -(24 * (n : ℤ)) ≤ crossingOrder d (z - x) ∧
      crossingOrder d (z - x) ≤ 24 * (n : ℤ) := by
  have hz' := mem_centeredFaceBox.mp hz
  have hx' := mem_centeredFaceBox.mp hx
  have hRB' : (R : ℤ) + (B : ℤ) ≤ 24 * (n : ℤ) := by exact_mod_cast hRB
  fin_cases d <;> simp [crossingOrder] <;> omega

/-- Annulus support and a same-centre scale inequality imply extraction's
transverse bound for every indexed vertex. -/
theorem crossingOrder_bounds_of_circuitInAnnulus_sameCenter
    {seed : ℤ × ℤ} {γ : List (ℤ × ℤ)} {r R n : ℕ} {d : Fin 4}
    (hann : CircuitInAnnulus seed r R γ) (hR : R ≤ 24 * n)
    (k : ℕ) (hk : k < γ.length) :
    -(24 * (n : ℤ)) ≤ crossingOrder d (γ[k]'hk - seed) ∧
      crossingOrder d (γ[k]'hk - seed) ≤ 24 * (n : ℤ) := by
  have hz : γ[k]'hk ∈ centeredFaceBox seed R :=
    (List.forall_iff_forall_mem.mp hann (γ[k]'hk) (List.getElem_mem hk)).1
  have hB : seed ∈ centeredFaceBox seed 0 := by simp
  exact crossingOrder_bounds_of_mem_centeredFaceBox hz hB (by simpa using hR)

/-- Start and end contacts. `clean` excludes other start contacts between
them in whichever orientation is traversed. -/
structure RectangleContactWindow (x : ℤ × ℤ) (n : ℕ) (d : Fin 4)
    (γ : List (ℤ × ℤ)) where
  s : ℕ
  e : ℕ
  hs : s < γ.length
  he : e < γ.length
  hstart : crossingProgress d (γ[s]'hs - x) = crossingStart n d
  hend : crossingProgress d (γ[e]'he - x) = crossingStart n d + (n : ℤ)
  clean : ∀ k (hk : k < γ.length),
    ((s < k ∧ k ≤ e) ∨ (e ≤ k ∧ k < s)) →
      crossingProgress d (γ[k]'hk - x) ≠ crossingStart n d

/-- Reverse a contact window when the original end precedes its start. -/
def RectangleContactWindow.reverse {x : ℤ × ℤ} {n : ℕ} {d : Fin 4}
    {γ : List (ℤ × ℤ)} (W : RectangleContactWindow x n d γ) (hes : W.e ≤ W.s) :
    RectangleContactWindow x n d γ.reverse where
  s := γ.length - 1 - W.s
  e := γ.length - 1 - W.e
  hs := by
    simp only [List.length_reverse]
    have := W.hs
    omega
  he := by
    simp only [List.length_reverse]
    have := W.he
    omega
  hstart := by
    have hsVal : γ.length - 1 - (γ.length - 1 - W.s) = W.s := by
      have := W.hs
      omega
    rw [List.getElem_reverse]
    simpa only [hsVal] using W.hstart
  hend := by
    have heVal : γ.length - 1 - (γ.length - 1 - W.e) = W.e := by
      have := W.he
      omega
    rw [List.getElem_reverse]
    simpa only [heVal] using W.hend
  clean := by
    intro q hq hqclean
    simp only [List.length_reverse] at hq
    have hk : γ.length - 1 - q < γ.length := by omega
    have hkclean : W.e ≤ γ.length - 1 - q ∧ γ.length - 1 - q < W.s := by
      rcases hqclean with hqforward | hqbackward
      · omega
      · omega
    rw [List.getElem_reverse]
    exact W.clean (γ.length - 1 - q) hk (Or.inr hkclean)

/-- Forward canonical extraction has the supplied start as its exact head. -/
theorem crossesFrom_start_of_contactWindow_forward
    {h : ℤ × ℤ → ℤ} {x : ℤ × ℤ} {γ : List (ℤ × ℤ)}
    {n : ℕ} {d : Fin 4} {sign : ℤ}
    (hp : SignedAgreementPath h sign γ) (W : RectangleContactWindow x n d γ)
    (hse : W.s ≤ W.e)
    (horder : ∀ k (hk : k < γ.length),
      -(24 * (n : ℤ)) ≤ crossingOrder d (γ[k]'hk - x) ∧
        crossingOrder d (γ[k]'hk - x) ≤ 24 * (n : ℤ)) :
    CrossesFrom (SignedAgreementPath h) x n d sign (γ[W.s]'W.hs) := by
  obtain ⟨i, j, z, w, arc, his, hij, hje, hjlen, hiz, hjw, harcdef,
      hzstart, hwend, hstart_max, hend_min, hcross⟩ :=
    exists_crossesFrom_of_signedAgreementPath_indices hp W.hs W.he hse
      W.hstart W.hend horder
  have hilen : i < γ.length := by omega
  have his_le : i ≤ W.s := by
    by_contra hnot
    have hsi : W.s < i := by omega
    have hget : γ[i]'hilen = z := by
      rcases List.getElem?_eq_some_iff.mp hiz with ⟨_, hget⟩
      simpa only using hget
    apply W.clean i hilen (Or.inl ⟨hsi, hij.trans hje⟩)
    rw [hget]
    exact hzstart
  have his_eq : i = W.s := le_antisymm his_le his
  subst i
  have hget : γ[W.s]'W.hs = z := by
    rcases List.getElem?_eq_some_iff.mp hiz with ⟨_, hget⟩
    simpa only using hget
  rw [hget]
  exact hcross

/-- Extraction from an annulus-supported circuit in either orientation has
the exact supplied start. Its transverse bound comes from annulus support. -/
theorem crossesFrom_start_of_circuitInAnnulus_contactWindow
    {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ} {γ : List (ℤ × ℤ)} {sign : ℤ}
    {r R n : ℕ} {d : Fin 4}
    (hp : SignedAgreementCircuit h sign γ) (hann : CircuitInAnnulus seed r R γ)
    (hR : R ≤ 24 * n) (W : RectangleContactWindow seed n d γ) :
    CrossesFrom (SignedAgreementPath h) seed n d sign (γ[W.s]'W.hs) := by
  by_cases hse : W.s ≤ W.e
  · exact crossesFrom_start_of_contactWindow_forward hp.path W hse
      (crossingOrder_bounds_of_circuitInAnnulus_sameCenter hann hR)
  · have hes : W.e ≤ W.s := by omega
    let WR := W.reverse hes
    have hRorder : ∀ k (hk : k < γ.reverse.length),
        -(24 * (n : ℤ)) ≤ crossingOrder d (γ.reverse[k]'hk - seed) ∧
          crossingOrder d (γ.reverse[k]'hk - seed) ≤ 24 * (n : ℤ) := by
      intro k hk
      have hk' : k < γ.length := by simpa only [List.length_reverse] using hk
      have hkorig : γ.length - 1 - k < γ.length := by omega
      rw [List.getElem_reverse hk]
      simpa only using crossingOrder_bounds_of_circuitInAnnulus_sameCenter
        hann hR (γ.length - 1 - k) hkorig
    have hseR : WR.s ≤ WR.e := by
      change γ.length - 1 - W.s ≤ γ.length - 1 - W.e
      omega
    have hcross := crossesFrom_start_of_contactWindow_forward
      (TorusLimit.DKKLMPolarExplored.ProgressEnvelope.signedAgreementPath_reverse hp.path)
      WR hseR hRorder
    have hsVal : γ.length - 1 - (γ.length - 1 - W.s) = W.s := by
      have := W.hs
      omega
    simpa only [WR, RectangleContactWindow.reverse, List.getElem_reverse, hsVal] using hcross

/-- Opposite-signed annulus circuits and clean contact windows give the
actual positive-then-negative ordered crossing pair. -/
theorem hasOrderedCrossings_two_of_annulus_contactWindows
    {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ} {γplus γminus : List (ℤ × ℤ)}
    {r R n : ℕ} {d : Fin 4}
    (hp : SignedAgreementCircuit h 1 γplus)
    (hannp : CircuitInAnnulus seed r R γplus)
    (Wp : RectangleContactWindow seed n d γplus)
    (hm : SignedAgreementCircuit h (-1) γminus)
    (hannm : CircuitInAnnulus seed r R γminus)
    (Wm : RectangleContactWindow seed n d γminus)
    (hR : R ≤ 24 * n)
    (horder : crossingOrder d (γplus[Wp.s]'Wp.hs - seed) <
      crossingOrder d (γminus[Wm.s]'Wm.hs - seed)) :
    HasOrderedCrossings h seed n d 1 2 := by
  have htwo : HasOrderedCrossings h seed n d 1 (2 * 1) := by
    apply hasOrderedCrossings_alternating
      (zPlus := fun _ : Fin 1 => γplus[Wp.s]'Wp.hs)
      (zMinus := fun _ : Fin 1 => γminus[Wm.s]'Wm.hs)
    · intro i
      exact crossesFrom_start_of_circuitInAnnulus_contactWindow hp hannp hR Wp
    · intro i
      exact crossesFrom_start_of_circuitInAnnulus_contactWindow hm hannm hR Wm
    · intro i
      exact horder
    · intro j hj
      omega
  simpa using htwo

/-- The same two circuit windows charge the literal crossing count. -/
theorem two_le_orderedCrossingCount_of_annulus_contactWindows
    {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ} {γplus γminus : List (ℤ × ℤ)}
    {r R n : ℕ} {d : Fin 4}
    (hp : SignedAgreementCircuit h 1 γplus)
    (hannp : CircuitInAnnulus seed r R γplus)
    (Wp : RectangleContactWindow seed n d γplus)
    (hm : SignedAgreementCircuit h (-1) γminus)
    (hannm : CircuitInAnnulus seed r R γminus)
    (Wm : RectangleContactWindow seed n d γminus)
    (hR : R ≤ 24 * n)
    (horder : crossingOrder d (γplus[Wp.s]'Wp.hs - seed) <
      crossingOrder d (γminus[Wm.s]'Wm.hs - seed)) :
    2 ≤ orderedCrossingCount h seed n d := by
  apply (le_orderedCrossingCount_iff h seed n d 1).mpr
  simpa using hasOrderedCrossings_two_of_annulus_contactWindows
    hp hannp Wp hm hannm Wm hR horder

/-- Jordan nesting supplies signed circuits and support; only indexed finite
contact geometry is additionally required. -/
theorem hasOrderedCrossings_two_of_jordanNestedAlternatingCircuits_contactWindows
    {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ} {r R n : ℕ} {d : Fin 4}
    (A : JordanNestedAlternatingCircuits h seed r R)
    (Wp : RectangleContactWindow seed n d A.outer)
    (Wm : RectangleContactWindow seed n d A.inner)
    (hR : R ≤ 24 * n)
    (horder : crossingOrder d (A.outer[Wp.s]'Wp.hs - seed) <
      crossingOrder d (A.inner[Wm.s]'Wm.hs - seed)) :
    HasOrderedCrossings h seed n d 1 2 :=
  hasOrderedCrossings_two_of_annulus_contactWindows
    A.outer_signed A.outer_ann Wp A.inner_signed A.inner_ann Wm hR horder

end SquareIce.OrderedRectangleCrossings
