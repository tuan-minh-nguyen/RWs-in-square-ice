import SquareIce.TorusLimit.DKKLMAuxiliaryLaw

/-!
# Polar domains in the both-zero-winding sector

The boundary of a polar domain consists of even faces with two prescribed
spins. We retain the integer boundary heights when we exchange the interiors
of two configurations. A translation by a multiple of four, possibly composed
with reflection of the height, matches their two boundary levels.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

/-- A periodic interior with a signed even boundary. `some true` denotes the
positive boundary, `some false` the negative boundary, and `none` a face off
the boundary. The two distinguished boundary faces specify the levels. -/
structure PolarDomain (L : ℕ) where
  interior : Set (Vertex L)
  boundarySign : Vertex L → Option Bool
  plusFace : Lattice
  minusFace : Lattice
  plus_sign : boundarySign (vertexMod L plusFace) = some true
  minus_sign : boundarySign (vertexMod L minusFace) = some false
  origin_outside : vertexMod L 0 ∉ interior
  boundary_outside : ∀ x : Lattice, boundarySign (vertexMod L x) ≠ none →
    vertexMod L x ∉ interior
  boundary_even : ∀ x : Lattice, boundarySign (vertexMod L x) ≠ none → EvenFace x
  adjacent_boundary : ∀ x y : Lattice, Adjacent x y → vertexMod L x ∈ interior →
    vertexMod L y ∉ interior → boundarySign (vertexMod L y) ≠ none

variable {L : ℕ}

/-- Membership in the periodic lift of the interior. -/
def PolarDomain.Inside (D : PolarDomain L) (x : Lattice) : Prop :=
  vertexMod L x ∈ D.interior

/-- The positive and negative boundary arcs have constant integer heights.
The positive level is a multiple of four and the negative level differs by
two in absolute value. -/
structure PolarBoundaryHeight (D : PolarDomain L) (h : Lattice → ℤ) : Prop where
  plus_dvd : (4 : ℤ) ∣ h D.plusFace
  gap : h D.minusFace - h D.plusFace = 2 ∨ h D.minusFace - h D.plusFace = -2
  plus_eq : ∀ x, D.boundarySign (vertexMod L x) = some true → h x = h D.plusFace
  minus_eq : ∀ x, D.boundarySign (vertexMod L x) = some false → h x = h D.minusFace

/-- The affine isometry of the integers sending the two boundary levels of
`k` to the corresponding levels of `h`. -/
def polarAlign (D : PolarDomain L) (h k : Lattice → ℤ) (r : ℤ) : ℤ :=
  if h D.minusFace - h D.plusFace = k D.minusFace - k D.plusFace then
    h D.plusFace + (r - k D.plusFace)
  else h D.plusFace - (r - k D.plusFace)

theorem polarAlign_abs_sub (D : PolarDomain L) (h k : Lattice → ℤ) (r s : ℤ) :
    |polarAlign D h k r - polarAlign D h k s| = |r - s| := by
  by_cases he : h D.minusFace - h D.plusFace = k D.minusFace - k D.plusFace
  · simp only [polarAlign, if_pos he, add_sub_add_left_eq_sub, sub_sub_sub_cancel_right]
  · simp only [polarAlign, if_neg he]
    rw [show h D.plusFace - (r - k D.plusFace) - (h D.plusFace - (s - k D.plusFace)) =
          s - r by abel, abs_sub_comm]

theorem polarAlign_eq_iff (D : PolarDomain L) (h k : Lattice → ℤ) {r s : ℤ} :
    polarAlign D h k r = polarAlign D h k s ↔ r = s := by
  unfold polarAlign
  split <;> omega

theorem polarAlign_cancel (D : PolarDomain L) (h k : Lattice → ℤ) (r : ℤ) :
    polarAlign D h k (polarAlign D k h r) = r := by
  by_cases he : h D.minusFace - h D.plusFace = k D.minusFace - k D.plusFace
  · simp only [polarAlign, if_pos he, if_pos he.symm]
    abel
  · simp only [polarAlign, if_neg he, if_neg (Ne.symm he)]
    abel

theorem polarAlign_boundary {D : PolarDomain L} {h k : Lattice → ℤ}
    (hh : PolarBoundaryHeight D h) (hk : PolarBoundaryHeight D k) {x : Lattice}
    (hx : D.boundarySign (vertexMod L x) ≠ none) : polarAlign D h k (k x) = h x := by
  cases hs : D.boundarySign (vertexMod L x) with
  | none => exact (hx hs).elim
  | some s =>
    cases s
    · rw [hk.minus_eq x hs, hh.minus_eq x hs]
      unfold polarAlign
      rcases hh.gap with hd | hd <;> rcases hk.gap with kd | kd <;> split <;> omega
    · rw [hk.plus_eq x hs, hh.plus_eq x hs]
      simp [polarAlign]

theorem evenSpin_polarAlign {D : PolarDomain L} {h k : Lattice → ℤ}
    (hh : PolarBoundaryHeight D h) (hk : PolarBoundaryHeight D k) {x : Lattice}
    (hx : Even (k x)) : evenSpin (fun y => polarAlign D h k (k y)) x = evenSpin k x := by
  obtain ⟨a, ha⟩ := hh.plus_dvd
  obtain ⟨b, hb⟩ := hk.plus_dvd
  obtain ⟨r, hr⟩ := hx
  change signPow (polarAlign D h k (k x) / 2) = signPow (k x / 2)
  have he : (polarAlign D h k (k x) / 2) % 2 = (k x / 2) % 2 := by
    unfold polarAlign
    split <;> omega
  rcases Int.even_or_odd (k x / 2) with hs | hs
  · rw [signPow_of_even hs, signPow_of_even (Int.even_iff.mpr (he.trans (Int.even_iff.mp hs)))]
  · rw [signPow_of_odd hs, signPow_of_odd (Int.odd_iff.mpr (he.trans (Int.odd_iff.mp hs)))]

/-- The height of `h` outside the interior and the aligned height of `k`
inside. The boundary heights are those of `h`. -/
noncomputable def polarSpliceHeight (D : PolarDomain L) (h k : Lattice → ℤ) (x : Lattice) : ℤ := by
  classical
  exact if D.Inside x then polarAlign D h k (k x) else h x

theorem polarSpliceHeight_inside {D : PolarDomain L} (h k : Lattice → ℤ) {x : Lattice}
    (hx : D.Inside x) : polarSpliceHeight D h k x = polarAlign D h k (k x) := by
  classical
  simp [polarSpliceHeight, hx]

theorem polarSpliceHeight_outside {D : PolarDomain L} (h k : Lattice → ℤ) {x : Lattice}
    (hx : ¬ D.Inside x) : polarSpliceHeight D h k x = h x := by
  classical
  simp [polarSpliceHeight, hx]

theorem polarSpliceHeight_boundary {D : PolarDomain L} (h k : Lattice → ℤ) {x : Lattice}
    (hx : D.boundarySign (vertexMod L x) ≠ none) : polarSpliceHeight D h k x = h x :=
  polarSpliceHeight_outside h k (D.boundary_outside x hx)

theorem oneLipschitz_polarSpliceHeight {D : PolarDomain L} {h k : Lattice → ℤ}
    (hh : OneLipschitz h) (hk : OneLipschitz k)
    (hp : PolarBoundaryHeight D h) (kp : PolarBoundaryHeight D k) :
    OneLipschitz (polarSpliceHeight D h k) := by
  intro x y hxy
  have mixed (x y : Lattice) (hxy : Adjacent x y) (hx : D.Inside x) (hy : ¬ D.Inside y) :
      |polarSpliceHeight D h k x - polarSpliceHeight D h k y| = 1 := by
    have hyb := D.adjacent_boundary x y hxy hx hy
    rw [polarSpliceHeight_inside h k hx, polarSpliceHeight_outside h k hy,
      ← polarAlign_boundary hp kp hyb, polarAlign_abs_sub]
    exact hk x y hxy
  by_cases hx : D.Inside x <;> by_cases hy : D.Inside y
  · rw [polarSpliceHeight_inside h k hx, polarSpliceHeight_inside h k hy, polarAlign_abs_sub]
    exact hk x y hxy
  · exact mixed x y hxy hx hy
  · rw [abs_sub_comm]
    exact mixed y x (adjacent_symm hxy) hy hx
  · rw [polarSpliceHeight_outside h k hx, polarSpliceHeight_outside h k hy]
    exact hh x y hxy

theorem polarBoundaryHeight_polarSpliceHeight {D : PolarDomain L} {h k : Lattice → ℤ}
    (hp : PolarBoundaryHeight D h) : PolarBoundaryHeight D (polarSpliceHeight D h k) := by
  have hp' := polarSpliceHeight_boundary h k (D.plus_sign.trans_ne (by decide))
  have hm' := polarSpliceHeight_boundary h k (D.minus_sign.trans_ne (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp']
    exact hp.plus_dvd
  · rw [hp', hm']
    exact hp.gap
  · intro x hx
    rw [polarSpliceHeight_boundary h k (hx.trans_ne (by decide)), hp', hp.plus_eq x hx]
  · intro x hx
    rw [polarSpliceHeight_boundary h k (hx.trans_ne (by decide)), hm', hp.minus_eq x hx]

variable [NeZero L]

private theorem even_twoGaugeHeight (a : ZeroWindingEnvironment L × Bool) {x : Lattice}
    (hx : EvenFace x) : Even (twoGaugeHeight a x) := by
  have h := even_height (zeroWindingHeight a.1).1.2.1 (zeroWindingHeight a.1).1.2.2 hx
  rcases a with ⟨ω, g⟩
  cases g
  · simpa only [twoGaugeHeight_apply_false] using h
  · rw [twoGaugeHeight_apply_true]
    exact h.add (by decide)

private theorem twoGaugeHeight_eq_of_vertexMod_eq (a : ZeroWindingEnvironment L × Bool)
    {x y : Lattice} (hxy : vertexMod L x = vertexMod L y) : twoGaugeHeight a x = twoGaugeHeight a y :=
  congrArg (· + twoGaugeOffset a.2) (torusHeight_apply_of_vertexMod_eq L (h := zeroWindingHeight a.1) hxy)

private theorem twoGaugeHeight_eq_of_mem_signedAgreementPath (a : ZeroWindingEnvironment L × Bool)
    {s : ℤ} {γ : List Lattice} (hγ : SignedAgreementPath (twoGaugeHeight a) s γ)
    {x y : Lattice} (hx : x ∈ γ) (hy : y ∈ γ) : twoGaugeHeight a x = twoGaugeHeight a y := by
  have hne : γ ≠ [] := List.ne_nil_of_mem hx
  have hp : SignedAgreementPath (zeroWindingHeight a.1).1.1 (if a.2 then -s else s) γ := by
    refine ⟨List.forall_iff_forall_mem.mpr ?_, ?_⟩
    · intro v hv
      refine ⟨evenFace_mem_signedAgreementPath hγ hv, ?_⟩
      have hs := evenSpin_mem_signedAgreementPath hγ hv
      rw [evenSpin_twoGaugeHeight] at hs
      cases hg : a.2
      · simpa [hg] using hs
      · have hv' : -evenSpin (zeroWindingHeight a.1).1.1 v = s := by simpa [hg] using hs
        simpa [hg] using congrArg Neg.neg hv'
    · simpa only [agreementDiagonal_twoGaugeHeight] using hγ.2
  have h := height_eq_of_mem_signedAgreementPath (zeroWindingHeight a.1).1.2.1
    (zeroWindingHeight a.1).1.2.2 hp hne hx hy
  exact congrArg (· + twoGaugeOffset a.2) h

/-- Two signed agreement arcs covering the respective boundary faces give
the two-level height condition. A diagonal between the arcs determines
the absolute difference of their heights. -/
theorem polarBoundaryHeight_of_signedArcs (D : PolarDomain L) (a : ZeroWindingEnvironment L × Bool)
    {γ η : List Lattice}
    (hγ : SignedAgreementPath (twoGaugeHeight a) 1 γ)
    (hη : SignedAgreementPath (twoGaugeHeight a) (-1) η)
    (hp : D.plusFace ∈ γ) (hm : D.minusFace ∈ η)
    (hplus : ∀ x, D.boundarySign (vertexMod L x) = some true → ∃ y ∈ γ, vertexMod L x = vertexMod L y)
    (hminus : ∀ x, D.boundarySign (vertexMod L x) = some false → ∃ y ∈ η, vertexMod L x = vertexMod L y)
    {u v : Lattice} (hu : u ∈ γ) (hv : v ∈ η) (huv : DiagonalAdjacent u v) :
    PolarBoundaryHeight D (twoGaugeHeight a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he := even_twoGaugeHeight a (evenFace_mem_signedAgreementPath hγ hp)
    have hs := evenSpin_mem_signedAgreementPath hγ hp
    change signPow (twoGaugeHeight a D.plusFace / 2) = 1 at hs
    have hhalf : Even (twoGaugeHeight a D.plusFace / 2) := by
      rcases Int.even_or_odd (twoGaugeHeight a D.plusFace / 2) with hh | hh
      · exact hh
      · rw [signPow_of_odd hh] at hs
        norm_num at hs
    obtain ⟨k, hk⟩ := hhalf
    obtain ⟨j, hj⟩ := he
    exact ⟨k, by omega⟩
  · rw [← twoGaugeHeight_eq_of_mem_signedAgreementPath a hγ hu hp,
      ← twoGaugeHeight_eq_of_mem_signedAgreementPath a hη hv hm]
    rcases diagonal_height_step (oneLipschitz_twoGaugeHeight a) huv with hs | hs | hs
    · exact Or.inr hs
    · have he : twoGaugeHeight a u = twoGaugeHeight a v := by omega
      have h1 := evenSpin_mem_signedAgreementPath hγ hu
      have h2 := evenSpin_mem_signedAgreementPath hη hv
      rw [evenSpin, he, ← evenSpin, h2] at h1
      norm_num at h1
    · exact Or.inl hs
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hplus x hx
    exact (twoGaugeHeight_eq_of_vertexMod_eq a hxy).trans
      (twoGaugeHeight_eq_of_mem_signedAgreementPath a hγ hy hp)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hminus x hx
    exact (twoGaugeHeight_eq_of_vertexMod_eq a hxy).trans
      (twoGaugeHeight_eq_of_mem_signedAgreementPath a hη hy hm)

private theorem polarSpliceHeight_period {D : PolarDomain L} (a b : ZeroWindingEnvironment L × Bool)
    (x v : Lattice) (hv : vertexMod L v = 0)
    (ha : twoGaugeHeight a (x + v) = twoGaugeHeight a x)
    (hb : twoGaugeHeight b (x + v) = twoGaugeHeight b x) :
    polarSpliceHeight D (twoGaugeHeight a) (twoGaugeHeight b) (x + v) =
      polarSpliceHeight D (twoGaugeHeight a) (twoGaugeHeight b) x := by
  classical
  have hmem : D.Inside (x + v) ↔ D.Inside x := by simp [PolarDomain.Inside, hv]
  simp [polarSpliceHeight, hmem, ha, hb]

private noncomputable def polarSpliceTorusHeight {D : PolarDomain L} (a b : ZeroWindingEnvironment L × Bool)
    (ha : PolarBoundaryHeight D (twoGaugeHeight a)) (hb : PolarBoundaryHeight D (twoGaugeHeight b)) :
    TorusHeight L := by
  let f := polarSpliceHeight D (twoGaugeHeight a) (twoGaugeHeight b)
  let h : NormalizedHeight := ⟨fun x => f x - twoGaugeOffset a.2, by
    dsimp only [f]
    rw [polarSpliceHeight_outside _ _ D.origin_outside, twoGaugeHeight_zero, sub_self], by
    intro x y hxy
    rw [sub_sub_sub_cancel_right]
    exact oneLipschitz_polarSpliceHeight (oneLipschitz_twoGaugeHeight a)
      (oneLipschitz_twoGaugeHeight b) ha hb x y hxy⟩
  refine ⟨h, fun x => ⟨?_, ?_⟩⟩
  · change f (x + ((L : ℤ), 0)) - twoGaugeOffset a.2 = f x - twoGaugeOffset a.2
    dsimp only [f]
    rw [polarSpliceHeight_period (D := D) a b _ _ (by simp [vertexMod])
      (twoGaugeHeight_horizontal_period a x) (twoGaugeHeight_horizontal_period b x)]
  · change f (x + (0, (L : ℤ))) - twoGaugeOffset a.2 = f x - twoGaugeOffset a.2
    dsimp only [f]
    rw [polarSpliceHeight_period (D := D) a b _ _ (by simp [vertexMod])
      (twoGaugeHeight_vertical_period a x) (twoGaugeHeight_vertical_period b x)]

/-- Exchange the interior heights while preserving both periods and the
gauge prescribed by the exterior. -/
noncomputable def polarSplice {D : PolarDomain L} (a b : ZeroWindingEnvironment L × Bool)
    (ha : PolarBoundaryHeight D (twoGaugeHeight a)) (hb : PolarBoundaryHeight D (twoGaugeHeight b)) :
    ZeroWindingEnvironment L × Bool :=
  (zeroWindingEnvironmentOfHeight L (polarSpliceTorusHeight a b ha hb), a.2)

theorem twoGaugeHeight_polarSplice {D : PolarDomain L} (a b : ZeroWindingEnvironment L × Bool)
    (ha : PolarBoundaryHeight D (twoGaugeHeight a)) (hb : PolarBoundaryHeight D (twoGaugeHeight b)) :
    twoGaugeHeight (polarSplice a b ha hb) = polarSpliceHeight D (twoGaugeHeight a) (twoGaugeHeight b) := by
  funext x
  exact (congrArg (fun h : TorusHeight L => h.1.1 x + twoGaugeOffset a.2)
    (zeroWindingHeight_environmentOfHeight L (polarSpliceTorusHeight a b ha hb))).trans
      (sub_add_cancel _ _)

theorem evenSpin_polarSplice_inside {D : PolarDomain L} (a b : ZeroWindingEnvironment L × Bool)
    (ha : PolarBoundaryHeight D (twoGaugeHeight a)) (hb : PolarBoundaryHeight D (twoGaugeHeight b))
    {x : Lattice} (hx : EvenFace x) (hi : D.Inside x) :
    evenSpin (twoGaugeHeight (polarSplice a b ha hb)) x = evenSpin (twoGaugeHeight b) x := by
  rw [twoGaugeHeight_polarSplice]
  change signPow (polarSpliceHeight D (twoGaugeHeight a) (twoGaugeHeight b) x / 2) = _
  rw [polarSpliceHeight_inside _ _ hi]
  exact evenSpin_polarAlign ha hb (even_twoGaugeHeight b hx)

theorem twoGaugeHeight_injective : Function.Injective
    (twoGaugeHeight : ZeroWindingEnvironment L × Bool → Lattice → ℤ) := by
  intro a b h
  have hg : a.2 = b.2 := by
    have h0 := congrFun h 0
    rw [twoGaugeHeight_zero, twoGaugeHeight_zero] at h0
    cases ha : a.2 <;> cases hb : b.2 <;> simp_all
  apply Prod.ext ?_ hg
  apply (zeroWindingHeightEquiv L).injective
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change (zeroWindingHeight a.1).1.1 x = (zeroWindingHeight b.1).1.1 x
  have hx := congrFun h x
  simpa only [twoGaugeHeight, hg, add_right_cancel_iff] using hx

end SquareIce.TorusLimit.DKKLMAuxiliary
