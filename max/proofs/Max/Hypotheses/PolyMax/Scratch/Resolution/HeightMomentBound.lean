import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentSum

/-! # Counting across a family of transverse charts

On an integer array of bit height h, cover selected regular roots by
2^b charts of depth at least 2^j. The cover can cross signings. With
2r+j ≥ n+⌈log₂ h⌉+b the population is at most (18n+87) per chart
plus a single shared 2^(r+2⌈log₂ n⌉+17). Only disjoint assignments
to the charts are needed, with no inter-chart separation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentBound

open HeightMomentSum Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} {n h w j b r : ℕ} [NeZero n] {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ}
  {I : Finset ι} {A : ι → Chart a q}

private theorem lower {g : ℕ} (low : w ≤ g) (m d : ℕ) :
    w*m^2 + (g+2*d)*m ≤ g*m^2 + (w+2*d)*m := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le low
  nlinarith [Nat.mul_le_mul_left v (Nat.le_mul_self m)]

theorem cauchy (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (disj : (I : Set ι).PairwiseDisjoint (labels ∘ A))
    (depth : ∀ i ∈ I, w ≤ (A i).g) :
    w*(∑ i ∈ I, (A i).T.card)^2 ≤
      I.card * (2*(h * 2 ^ HeightCube.scale n) + (w+2*(9*n+43))*(∑ i ∈ I, (A i).T.card)) := by
  let m := fun i => (A i).T.card
  have cmp := sum_le_sum (s := I) fun i hi => lower (depth i hi) (m i) (9*n+43)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at cmp
  have used := HeightMomentSum.sum H live I A disj
  have le : w*(∑ i ∈ I, m i^2) ≤
      2*(h*2^HeightCube.scale n)+(w+2*(9*n+43))*(∑ i ∈ I, m i) := by
    unfold m at *
    omega
  have cs := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℕ)) m
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
  refine (Nat.mul_le_mul_left w cs).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ le

private theorem solve {M N d U P : ℕ} (wp : 0 < w)
    (sq : w*M^2 ≤ N*(2*U+(w+2*d)*M)) (height : N*U ≤ w*P^2) :
    M ≤ (1+2*d)*N + 2*P := by
  by_contra! large
  have more : P ≤ M := by omega
  have mp : 0 < M := by omega
  have terms : w+2*d ≤ w*(1+2*d) := by nlinarith
  apply lt_irrefl (w*M^2)
  calc
    w*M^2 ≤ N*(2*U+(w+2*d)*M) := sq
    _ ≤ N*(2*U+w*(1+2*d)*M) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ terms) _)
    _ = 2*(N*U)+w*M*((1+2*d)*N) := by ring
    _ ≤ 2*(w*P^2)+w*M*((1+2*d)*N) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ height) _
    _ ≤ w*M*((1+2*d)*N+2*P) := by nlinarith [Nat.mul_le_mul_left (w*P) more]
    _ < w*M*M := Nat.mul_lt_mul_of_pos_left large (by positivity)
    _ = w*M^2 := by ring

theorem count (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (disj : (I : Set ι).PairwiseDisjoint (labels ∘ A)) (depth : ∀ i ∈ I, 2^j ≤ (A i).g)
    (many : I.card ≤ 2^b) (price : n + Nat.clog 2 h + b ≤ 2*r+j) :
    ∑ i ∈ I, (A i).T.card ≤ (18*n+87)*I.card + 2^(r+2*Nat.clog 2 n+17) := by
  have height : I.card * (h*2^HeightCube.scale n) ≤ 2^j*(2^(r+2*Nat.clog 2 n+16))^2 := by
    refine (Nat.mul_le_mul many (Nat.mul_le_mul_right _
      (Nat.le_pow_clog (by decide : 1 < 2) h))).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold HeightCube.scale
    omega
  have cap := solve (Nat.two_pow_pos _) (cauchy H live disj depth) height
  rw [show 18*n+87 = 1+2*(9*n+43) by omega, pow_succ, mul_comm _ 2]
  exact cap

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentBound
