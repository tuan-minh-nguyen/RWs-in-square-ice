import SquareIce.TorusLimit.DKKLMAuxiliaryLaw

/-!
# The finite spin and edge variables of the E8 law

A single Boolean field on the torus stands for the two spin fields on the
even and odd faces. Their agreement edges are read at the endpoints of
the two diagonals of each unit square. The period restriction ensures that
these spins can be read using any lifts of those endpoints.
-/

open scoped ENNReal
open SquareIce.Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

/-- The two choices of height at the origin, with the same lifted arrows. -/
def gaugeHeight {L : ℕ} (a : E8Environment L × Bool) (x : Lattice) : ℤ :=
  normalizedHeight (periodicLift a.1.1) x + twoGaugeOffset a.2

/-- The spin on the parity class of the given face. -/
noncomputable def faceSpin (h : Lattice → ℤ) (x : Lattice) : ℤ := by
  classical
  exact if EvenFace x then evenSpin h x else oddSpin h x

private lemma faceSpin_eq_or (h : Lattice → ℤ) (x : Lattice) :
    faceSpin h x = 1 ∨ faceSpin h x = -1 := by
  unfold faceSpin
  split
  · exact evenSpin_eq_or h x
  · exact oddSpin_eq_or h x

/-- Boolean spins, with `true` corresponding to sign `+1`. -/
noncomputable def torusSpin {L : ℕ} [NeZero L]
    (a : E8Environment L × Bool) (x : Vertex L) : Bool :=
  decide (faceSpin (gaugeHeight a) (vertexRep L x) = 1)

private lemma sign_as_torusSpin {L : ℕ} [NeZero L]
    (a : E8Environment L × Bool) (x : Vertex L) :
    (if torusSpin a x then (1 : ℤ) else -1) = faceSpin (gaugeHeight a) (vertexRep L x) := by
  rcases faceSpin_eq_or (gaugeHeight a) (vertexRep L x) with h | h <;> simp [torusSpin, h]

private lemma evenFace_of_same_residue {L : ℕ} (hL : Even L) {x y : Lattice}
    (hxy : vertexMod L x = vertexMod L y) : EvenFace x ↔ EvenFace y := by
  have hL' : Even (L : ℤ) := by exact_mod_cast hL
  obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x.1 y.1 L).mp (congrArg Prod.fst hxy)
  obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x.2 y.2 L).mp (congrArg Prod.snd hxy)
  have he₁ : Even (y.1 - x.1) := ha.symm ▸ hL'.mul_right a
  have he₂ : Even (y.2 - x.2) := hb.symm ▸ hL'.mul_right b
  unfold EvenFace
  rcases he₁ with ⟨a', ha'⟩
  rcases he₂ with ⟨b', hb'⟩
  exact ⟨fun ⟨k, hk⟩ => ⟨k + a' + b', by omega⟩, fun ⟨k, hk⟩ => ⟨k - a' - b', by omega⟩⟩

private lemma signPow_half_eq_of_eight_dvd_sub {a b : ℤ} (s : ℤ) (hab : (8 : ℤ) ∣ b - a) :
    signPow ((a - s) / 2) = signPow ((b - s) / 2) := by
  obtain ⟨k, hk⟩ := hab
  have hn : (b - s) / 2 = (a - s) / 2 + 4 * k := by omega
  rcases Int.even_or_odd ((a - s) / 2) with ha | ha
  · rcases ha with ⟨j, hj⟩
    rw [signPow_of_even ⟨j, hj⟩, signPow_of_even ⟨j + 2 * k, by omega⟩]
  · rcases ha with ⟨j, hj⟩
    rw [signPow_of_odd ⟨j, hj⟩, signPow_of_odd ⟨j + 2 * k, by omega⟩]

private lemma faceSpin_gaugeHeight_of_same_residue {L : ℕ} [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) {x y : Lattice} (hxy : vertexMod L x = vertexMod L y) :
    faceSpin (gaugeHeight a) x = faceSpin (gaugeHeight a) y := by
  have hp := evenFace_of_same_residue hL hxy
  have hh : (8 : ℤ) ∣ gaugeHeight a y - gaugeHeight a x := by
    simpa only [gaugeHeight, add_sub_add_right_eq_sub] using
      (hasEightPeriodGains_iff_same_residue a.1.1).mp a.1.2 x y hxy
  by_cases hx : EvenFace x
  · simp only [faceSpin, if_pos hx, if_pos (hp.mp hx), evenSpin]
    simpa only [sub_zero] using signPow_half_eq_of_eight_dvd_sub 0 hh
  · simp only [faceSpin, if_neg hx, if_neg (fun hy => hx (hp.mpr hy)), oddSpin]
    exact signPow_half_eq_of_eight_dvd_sub 1 hh

/-- Evaluation on the torus agrees with the spin on every lifted face. -/
theorem torusSpin_vertexMod {L : ℕ} [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (x : Lattice) :
    (if torusSpin a (vertexMod L x) then (1 : ℤ) else -1) = faceSpin (gaugeHeight a) x := by
  rw [sign_as_torusSpin]
  exact faceSpin_gaugeHeight_of_same_residue hL a (vertexMod_vertexRep _ _)

private lemma evenDiagonal_properties (x : Lattice) :
    DiagonalAdjacent (evenDiagonal x).1 (evenDiagonal x).2 ∧
      EvenFace (evenDiagonal x).1 ∧ EvenFace (evenDiagonal x).2 := by
  by_cases hx : EvenFace x
  · simp only [evenDiagonal, if_pos hx]
    have hd : DiagonalAdjacent x (x + (1, 1)) := Or.inl rfl
    exact ⟨hd, hx, evenFace_of_diagonal hd hx⟩
  · have ho := (evenFace_or_oddFace x).resolve_left hx
    have he := evenFace_of_odd_adjacent
      (show Adjacent (x + (1, 0)) x from Or.inr (Or.inl rfl)) ho
    have hd : DiagonalAdjacent (x + (1, 0)) (x + (0, 1)) :=
      Or.inr (Or.inr (Or.inr (by abel)))
    simpa only [evenDiagonal, if_neg hx] using ⟨hd, he, evenFace_of_diagonal hd he⟩

private lemma oddDiagonal_properties (x : Lattice) :
    DiagonalAdjacent (oddDiagonal x).1 (oddDiagonal x).2 ∧
      OddFace (oddDiagonal x).1 ∧ OddFace (oddDiagonal x).2 := by
  by_cases hx : EvenFace x
  · have ho := oddFace_of_even_adjacent (show Adjacent x (x + (1, 0)) from Or.inl rfl) hx
    have hd : DiagonalAdjacent (x + (1, 0)) (x + (0, 1)) :=
      Or.inr (Or.inr (Or.inr (by abel)))
    simpa only [oddDiagonal, if_pos hx] using ⟨hd, ho, oddFace_of_diagonal hd ho⟩
  · have ho := (evenFace_or_oddFace x).resolve_left hx
    have hd : DiagonalAdjacent x (x + (1, 1)) := Or.inl rfl
    simpa only [oddDiagonal, if_neg hx] using ⟨hd, ho, oddFace_of_diagonal hd ho⟩

private lemma diagonal_sign_eq_iff {a b : ℤ} (s : ℤ)
    (hd : b - a = -2 ∨ b - a = 0 ∨ b - a = 2) :
    signPow ((a - s) / 2) = signPow ((b - s) / 2) ↔ a = b := by
  rcases hd with hd | hd | hd
  · rw [show (b - s) / 2 = (a - s) / 2 - 1 by omega, signPow_pred]
    have h := signPow_eq_or ((a - s) / 2)
    omega
  · simp [show b = a by omega]
  · rw [show (b - s) / 2 = (a - s) / 2 + 1 by omega, signPow_succ]
    have h := signPow_eq_or ((a - s) / 2)
    omega

/-- The even agreement set is obtained by comparing the two actual torus
spins at the endpoints of each even edge. -/
theorem mem_evenAgreements_iff_torusSpin {L : ℕ} [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (x : Vertex L) :
    x ∈ evenAgreements a.1.1 ↔
      torusSpin a (vertexMod L (evenDiagonal (vertexRep L x)).1) =
        torusSpin a (vertexMod L (evenDiagonal (vertexRep L x)).2) := by
  let p := evenDiagonal (vertexRep L x)
  let h := normalizedHeight (periodicLift a.1.1)
  have hs : Function.Injective (fun b : Bool => if b then (1 : ℤ) else -1) := by
    intro b c hbc
    cases b <;> cases c <;> simp_all
  rcases evenDiagonal_properties (vertexRep L x) with ⟨hdiag, hfirst, hlast⟩
  change DiagonalAdjacent p.1 p.2 at hdiag
  simp only [evenAgreements, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hs.eq_iff, torusSpin_vertexMod hL, torusSpin_vertexMod hL]
  change h p.1 = h p.2 ↔ faceSpin (gaugeHeight a) p.1 = faceSpin (gaugeHeight a) p.2
  change EvenFace p.1 at hfirst
  change EvenFace p.2 at hlast
  have hdiff : gaugeHeight a p.2 - gaugeHeight a p.1 = -2 ∨
      gaugeHeight a p.2 - gaugeHeight a p.1 = 0 ∨ gaugeHeight a p.2 - gaugeHeight a p.1 = 2 := by
    simpa only [gaugeHeight, add_sub_add_right_eq_sub] using
      diagonal_height_step (normalizedHeight_oneLipschitz (periodicLift a.1.1)) hdiag
  simp only [faceSpin, if_pos hfirst, if_pos hlast, evenSpin]
  simpa only [sub_zero, gaugeHeight, add_left_inj] using
    (diagonal_sign_eq_iff 0 hdiff).symm

/-- The dual odd agreement set is likewise read from the two odd spins. -/
theorem mem_oddAgreements_iff_torusSpin {L : ℕ} [NeZero L] (hL : Even L)
    (a : E8Environment L × Bool) (x : Vertex L) :
    x ∈ oddAgreements a.1.1 ↔
      torusSpin a (vertexMod L (oddDiagonal (vertexRep L x)).1) =
        torusSpin a (vertexMod L (oddDiagonal (vertexRep L x)).2) := by
  let p := oddDiagonal (vertexRep L x)
  let h := normalizedHeight (periodicLift a.1.1)
  have hs : Function.Injective (fun b : Bool => if b then (1 : ℤ) else -1) := by
    intro b c hbc
    cases b <;> cases c <;> simp_all
  rcases oddDiagonal_properties (vertexRep L x) with ⟨hdiag, hfirst, hlast⟩
  change DiagonalAdjacent p.1 p.2 at hdiag
  simp only [oddAgreements, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hs.eq_iff, torusSpin_vertexMod hL, torusSpin_vertexMod hL]
  change h p.1 = h p.2 ↔ faceSpin (gaugeHeight a) p.1 = faceSpin (gaugeHeight a) p.2
  change OddFace p.1 at hfirst
  change OddFace p.2 at hlast
  have hdiff : gaugeHeight a p.2 - gaugeHeight a p.1 = -2 ∨
      gaugeHeight a p.2 - gaugeHeight a p.1 = 0 ∨ gaugeHeight a p.2 - gaugeHeight a p.1 = 2 := by
    simpa only [gaugeHeight, add_sub_add_right_eq_sub] using
      diagonal_height_step (normalizedHeight_oneLipschitz (periodicLift a.1.1)) hdiag
  simp only [faceSpin, if_neg (not_evenFace_of_oddFace hfirst),
    if_neg (not_evenFace_of_oddFace hlast), oddSpin]
  simpa only [gaugeHeight, add_left_inj] using (diagonal_sign_eq_iff 1 hdiff).symm

private lemma faceSpin_gaugeHeight {L : ℕ} (a : E8Environment L × Bool) (x : Lattice) :
    faceSpin (gaugeHeight a) x =
      if a.2 then -faceSpin (normalizedHeight (periodicLift a.1.1)) x
      else faceSpin (normalizedHeight (periodicLift a.1.1)) x := by
  rcases a with ⟨ω, g⟩
  cases g
  · have hf : gaugeHeight (ω, false) = normalizedHeight (periodicLift ω.1) := by
      funext y
      simp [gaugeHeight]
    simp [hf]
  · have ht : gaugeHeight (ω, true) = fun y => normalizedHeight (periodicLift ω.1) y + 2 := rfl
    rw [ht]
    by_cases hx : EvenFace x
    · simp [faceSpin, hx, evenSpin_add_two]
    · simp [faceSpin, hx, oddSpin_add_two]

private lemma faceSpin_gaugeHeight_zero {L : ℕ} (a : E8Environment L × Bool) :
    faceSpin (gaugeHeight a) 0 = if a.2 then -1 else 1 := by
  have hzero : EvenFace (0 : Lattice) := by norm_num [EvenFace]
  rw [faceSpin_gaugeHeight, faceSpin, if_pos hzero, evenSpin, normalizedHeight_zero]
  norm_num

private lemma environment_eq_of_pinned_faceSpins {ω η : Environment}
    (hs : faceSpin (normalizedHeight ω) = faceSpin (normalizedHeight η)) : ω = η := by
  have heven {u v : Lattice} (hu : EvenFace u) (huv : Adjacent u v) :
      normalizedHeight ω v - normalizedHeight ω u =
        normalizedHeight η v - normalizedHeight η u := by
    have hv := not_evenFace_of_oddFace (oddFace_of_even_adjacent huv hu)
    have hfirst := congrFun hs u
    have hlast := congrFun hs v
    simp only [faceSpin, if_pos hu] at hfirst
    simp only [faceSpin, if_neg hv] at hlast
    rw [spin_height (normalizedHeight_zero ω) (normalizedHeight_oneLipschitz ω) huv hu,
      spin_height (normalizedHeight_zero η) (normalizedHeight_oneLipschitz η) huv hu,
      hfirst, hlast]
  have hstep {u v : Lattice} (huv : Adjacent u v) :
      normalizedHeight ω v - normalizedHeight ω u =
        normalizedHeight η v - normalizedHeight η u := by
    rcases evenFace_or_oddFace u with hu | hu
    · exact heven hu huv
    · have hvu : Adjacent v u := by
        rcases huv with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
      have h := heven (evenFace_of_odd_adjacent hvu hu) hvu
      omega
  apply Environment.ext
  · funext x
    rw [(normalizedHeight_rep ω x).1, (normalizedHeight_rep η x).1]
    exact hstep (Or.inr (Or.inr (Or.inl (by abel))))
  · funext x
    rw [(normalizedHeight_rep ω x).2, (normalizedHeight_rep η x).2]
    exact hstep (Or.inr (Or.inl (by abel)))

/-- The two checkerboard spin fields determine the arrows and the gauge. -/
theorem torusSpin_injective {L : ℕ} [NeZero L] (hL : Even L) :
    Function.Injective (torusSpin (L := L)) := by
  intro a b hs
  have hface (x : Lattice) : faceSpin (gaugeHeight a) x = faceSpin (gaugeHeight b) x := by
    rw [← torusSpin_vertexMod hL, ← torusSpin_vertexMod hL, hs]
  have hg : a.2 = b.2 := by
    have h := hface 0
    rw [faceSpin_gaugeHeight_zero, faceSpin_gaugeHeight_zero] at h
    cases ha : a.2 <;> cases hb : b.2 <;> simp_all
  have hpin : faceSpin (normalizedHeight (periodicLift a.1.1)) =
      faceSpin (normalizedHeight (periodicLift b.1.1)) := by
    funext x
    have h := hface x
    rw [faceSpin_gaugeHeight, faceSpin_gaugeHeight, hg] at h
    cases hb : b.2 <;> simpa [hb] using h
  have hw := periodicLift_injective L (environment_eq_of_pinned_faceSpins hpin)
  exact Prod.ext (Subtype.ext hw) hg

/-- The two face-spin fields and the open even edges. A Boolean field on
all faces is equivalent to the two fields on the checkerboard classes. -/
abbrev SpinState (L : ℕ) := (Vertex L → Bool) × Finset (Vertex L)

/-- Evaluation of all the spin and edge variables of Definition 18.1. -/
noncomputable def toSpinState {L : ℕ} [NeZero L] (a : State L) : SpinState L :=
  (torusSpin a.1, a.2)

theorem toSpinState_injective {L : ℕ} [NeZero L] (hL : Even L) :
    Function.Injective (toSpinState (L := L)) := by
  intro a b h
  change (torusSpin a.1, a.2) = (torusSpin b.1, b.2) at h
  exact Prod.ext (torusSpin_injective hL (Prod.mk.inj h).1) (Prod.mk.inj h).2

/-- The law of the spin fields and auxiliary edges, on their finite
Boolean sample space. -/
noncomputable def spinPMF (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : NNReal) (hc : 1 ≤ c) : PMF (SpinState L) :=
  (e8PMF L c hc).map toSpinState

theorem spinPMF_apply_toSpinState (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : NNReal) (hc : 1 ≤ c) (a : State L) :
    spinPMF L c hc (toSpinState a) = (stateWeight c a : ℝ≥0∞) / (normalizer L c : ℝ≥0∞) := by
  classical
  rw [spinPMF, PMF.map_apply, tsum_fintype]
  simp only [(toSpinState_injective hL).eq_iff, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, e8PMF_apply]

end SquareIce.TorusLimit.DKKLMAuxiliary
