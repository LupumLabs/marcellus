import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPrime

/-! # Separating prime components and marked points

A selector for a prime is outside it and inside every distinct prime in
the family. The selectors depend only on the ideals, even in a family
with repetitions. Point selectors separate distinct points by evaluation.
Their degrees may be arbitrary, as the later growth comparison removes
any fixed additive offset.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSelect

open MvPolynomial SixDegree SixPrime

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {J : ι → Ideal Poly}

theorem separate (prime : ∀ i, (J i).IsPrime)
    (apart : ∀ i j, J i ≤ J j → J i = J j) :
    ∃ S : Ideal Poly → Poly, ∀ i, S (J i) ∉ J i ∧ ∀ j, J i ≠ J j → S (J i) ∈ J j := by
  classical
  have each (K : Ideal Poly) :
      ∃ p : Poly, ∀ i, K = J i → p ∉ J i ∧ ∀ j, J i ≠ J j → p ∈ J j := by
    by_cases e : ∃ i, K = J i
    · obtain ⟨i, rfl⟩ := e
      letI : (J i).IsPrime := prime i
      have pick (j : ι) : ∃ p, p ∉ J i ∧ (J i ≠ J j → p ∈ J j) := by
        by_cases same : J i = J j
        · exact ⟨1, (J i).one_notMem, fun h => (h same).elim⟩
        have h : ¬J j ≤ J i := fun sub => same (apart _ _ sub).symm
        have m : ∃ p, p ∈ J j ∧ p ∉ J i := by
          by_contra! bad
          exact h (fun f hf => bad f hf)
        obtain ⟨p, hp, hn⟩ := m
        exact ⟨p, hn, fun _ => hp⟩
      choose p hp using pick
      refine ⟨∏ j, p j, fun k hk => ?_⟩
      rw [← hk]
      constructor
      · intro h
        obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp h
        exact (hp j).1 hj
      exact fun j ne => (J j).prod_mem (Finset.mem_univ j) ((hp j).2 ne)
    exact ⟨0, fun i hi => (e ⟨i, hi⟩).elim⟩
  choose S h using each
  exact ⟨S, fun i => h (J i) i rfl⟩

theorem indicators (x : ι → Point) :
    ∃ L : ι → Poly, ∀ i, eval (x i) (L i) ≠ 0 ∧ ∀ j, x i ≠ x j → eval (x j) (L i) = 0 := by
  classical
  have each (i j : ι) :
      ∃ p : Poly, eval (x i) p ≠ 0 ∧ (x i ≠ x j → eval (x j) p = 0) := by
    by_cases same : x i = x j
    · exact ⟨1, by simp, fun h => (h same).elim⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.mp same
    exact ⟨X k - C (x j k), by simp [sub_ne_zero.mpr hk], fun _ => by simp⟩
  choose p hp using each
  refine ⟨fun i => ∏ j, p i j, fun i => ?_⟩
  constructor
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => (hp i j).1
  intro j h
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) ((hp i j).2 h)

/-- The coefficient of degree zero is tested on the assigned points. When it
vanishes identically one cancels the chosen nonmember and repeats. -/
theorem peel {J : Ideal Poly} (prime : J.IsPrime) {R : Poly} (escape : R ∉ J)
    {n : ℕ} (P : Fin n → Poly) (exactZero : ∀ k F, P k + F * R ∈ J → P k = 0)
    (h : (∑ k, P k * R ^ k.val) ∈ J) : ∀ k, P k = 0 := by
  induction n with
  | zero => exact fun k => k.elim0
  | succ n ih =>
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc,
      ← Finset.sum_mul] at h
    have hx : P 0 = 0 := exactZero 0 _ h
    rw [hx, zero_add] at h
    exact Fin.cases hx (ih (fun k => P k.succ) (fun k => exactZero k.succ)
      ((prime.mem_or_mem h).resolve_right escape))

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSelect
