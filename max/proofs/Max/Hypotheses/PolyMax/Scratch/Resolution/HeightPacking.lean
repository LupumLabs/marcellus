import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightBall

/-! # A spatial concentration cost on one arithmetic sheet

In a ball about an arbitrary point c of radius 2^(−g−16) times the
distance to the nearest site, conditioned roots cost O((d+n)³) even
at a loss of d(g+1) bits. The remaining roots pay from the joint
height budget. In particular, when g+1 ≥ 2^j, a population exceeding
poly(n)·2^(3r) requires j+4r < n+⌈log₂ h⌉. This improves the global
quantile bound by the depth of spatial clustering. No bound on the
diameter of a general small-field component is asserted.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightPacking

open Electrostatics Conditioned HeightBall LiftInteger Finset

set_option autoImplicit false
noncomputable section

variable {n h d g j r L : ℕ} {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ}
  {T : Finset Space} {c : Space}

theorem profile (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges q) x) {depth k : Space → ℕ}
    (inside : ∀ x ∈ T, deep (sites a) c x (depth x))
    (price : ∀ x ∈ T, k x + 6*n + 19 ≤ d*(depth x+1)) :
    ∃ E ⊆ T, E.card ≤ Directional.budget n d + 1 ∧
      ∑ x ∈ T, (if x ∈ E then 0 else k x) ≤ h * 2 ^ HeightCube.scale n := by
  classical
  let P (x : Space) := SlopeResolved (sites a) (charges q) (k x+6*n+19) x
  refine ⟨T.filter P, filter_subset _ _, HeightBall.count (HeightFloor.active live)
    (p := sites a) (c := c) _ ?_, ?_⟩
  · intro x hx
    obtain ⟨mem,ok⟩ := mem_filter.mp hx
    exact .inr ⟨_, _, inside x mem, ok, price x mem⟩
  have bound := HeightQuantile.losses H live (T := T.filter (fun x => ¬ P x)) (k := k)
    (fun x hx => reg x (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
  rw [sum_filter] at bound
  refine le_trans (le_of_eq ?_) bound
  apply sum_congr rfl
  intro x hx
  by_cases good : P x <;> simp [good,hx]

theorem uniform (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges q) x)
    (inside : ∀ x ∈ T, deep (sites a) c x g)
    (pos : 0 < L) (price : L+6*n+19 ≤ d*(g+1)) :
    T.card ≤ Directional.budget n d + 1 + h * 2 ^ HeightCube.scale n / L := by
  classical
  obtain ⟨E,sub,first,last⟩ := profile H live reg (depth := fun _ => g) (k := fun _ => L)
    inside (fun _ _ => price)
  have eq : ∑ x ∈ T, (if x ∈ E then 0 else L) = (T \ E).card * L := by
    rw [← smul_eq_mul, ← sum_const, sdiff_eq_filter, sum_filter]
    simp only [ite_not]
  rw [eq, card_sdiff_of_subset sub] at last
  have le := (Nat.le_div_iff_mul_le pos).mpr last
  omega

private theorem polynomial (hn : 0 < n) (r : ℕ) :
    Directional.budget n (2^r+6*n+19) + 1 ≤ 2^(3*r+4*Nat.clog 2 n+79) := by
  let u : ℕ := 2 ^ Nat.clog 2 n
  have un : n ≤ u := Nat.le_pow_clog (by decide) _
  have up : 0 < u := hn.trans_le un
  have le : 2*(3*Directional.order n (2^r+6*n+19)+4+4) ≤ 2^25 * u * 2^r := by
    unfold Directional.order
    nlinarith [Nat.two_pow_pos r]
  have cube := Nat.pow_le_pow_left le 3
  have eq : (2^25*u*2^r)^3 = 2^(3*r+3*Nat.clog 2 n+75) := by
    unfold u
    rw [← pow_add, ← pow_add, ← pow_mul]
    congr 1
    ring
  rw [eq] at cube
  apply (Nat.add_le_add_right cube 1).trans
  have grow := Nat.pow_lt_pow_right (by decide : 1 < 2)
    (by omega : 3*r+3*Nat.clog 2 n+75 < 3*r+4*Nat.clog 2 n+79)
  omega

theorem count (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges q) x)
    (inside : ∀ x ∈ T, deep (sites a) c x g)
    (small : 2^j ≤ g+1) (hr : n+Nat.clog 2 h ≤ 4*r+j) :
    T.card ≤ 2^(3*r+4*Nat.clog 2 n+80) := by
  have price : 2^(r+j)+6*n+19 ≤ (2^r+6*n+19)*(g+1) := by
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_left (2^r) small]
  have tail : h * 2 ^ HeightCube.scale n / 2^(r+j) ≤ 2^(3*r+4*Nat.clog 2 n+79) := by
    refine Nat.div_le_of_le_mul ?_
    refine (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) h)).trans ?_
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold HeightCube.scale
    omega
  have bound := uniform H live reg inside (Nat.two_pow_pos _) price
  refine (bound.trans (Nat.add_le_add (polynomial (Nat.zero_lt_of_lt live.choose.isLt) r)
    tail)).trans_eq ?_
  rw [← mul_two, ← pow_succ]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightPacking
