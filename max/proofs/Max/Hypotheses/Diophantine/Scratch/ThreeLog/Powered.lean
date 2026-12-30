import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Form

/-! # Powered prime triples

Each base has a prime factor absent from the other two. The rational product
therefore differs from one for every nonzero signed exponent vector. The
four local choices below include the depth-three convention at two.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Powered

open Pullback Cleared Character Schedule Envelope Ordinary
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

/-- Each base can be detected by a prime absent from the other two. -/
def Detects (γ : Triple) (q : Fin 3 → ℕ) : Prop :=
  ∀ i, (q i).Prime ∧ (q i : ℤ) ∣ γ i ∧ ∀ j, j ≠ i → ¬(q i : ℤ) ∣ γ j

/-- Inputs satisfied by every local powered triple. The last height test is
retained because the exceptional branch can double any single base. -/
structure Model (p s : ℕ) (γ : Triple) : Prop where
  prime : p.Prime
  depth : 0 < s
  even : p = 2 → 3 ≤ s
  large : ∀ i, 1 < γ i
  principal : ∀ i, (p : ℤ) ^ s ∣ γ i - 1
  prod : product γ ≤ 66 ^ 6
  largest : ∀ i, (γ i).natAbs ≤ 11 ^ 6
  detect : ∃ q, Detects γ q

variable {p s n B : ℕ} {γ c : Triple} {q : Fin 3 → ℕ}

theorem detects (h : Detects γ q) (c : Triple) (i : Fin 3) :
    (q i : ℤ) ∣ weight γ (positive c) ↔ 0 < c i := by
  obtain ⟨prime, dvd, other⟩ := h i
  have hp := Nat.prime_iff_prime_int.mp prime
  have m : weight γ (positive c) = ∏ j, γ j ^ (c j).toNat := by
    rw [Fin.prod_univ_three]
    rfl
  rw [m, hp.dvd_finsetProd_iff]
  constructor
  · rintro ⟨j, _, hj⟩
    have e : j = i := by
      by_contra ne
      exact other j ne (hp.dvd_of_dvd_pow hj)
    subst j
    by_contra! le
    rw [show (c i).toNat = 0 by omega, pow_zero] at hj
    exact hp.not_dvd_one hj
  intro pos
  exact ⟨i, Finset.mem_univ _, (hp.dvd_pow_iff_dvd (by omega : (c i).toNat ≠ 0)).mpr dvd⟩

theorem nonzero (m : Model p s γ) (h : c ≠ 0) : difference γ c ≠ 0 := by
  obtain ⟨q, hq⟩ := m.detect
  intro e
  rw [difference, sub_eq_zero] at e
  apply h
  ext i
  have test := detects hq c i
  rw [e, detects hq, Pi.neg_apply] at test
  simp only [Pi.zero_apply]
  omega

theorem independent (m : Model p s γ) (h : c ≠ 0) : Form.value γ c ≠ 1 :=
  (Form.nontrivial (γ := γ) (fun i => lt_trans zero_lt_one (m.large i))).mpr (nonzero m h)

theorem data (S : RealLogSpec) (m : Model p s γ) (hn : 20 ≤ n) (hb : 0 < B)
    (ceil : S.L (2 * B) ≤ n) (bound : vecInfNorm c ≤ B) (hc : IsPrimitive3 c) :
    Data S p s n B γ c := by
  have hg (i) := lt_trans zero_lt_one (m.large i)
  have h : c ≠ 0 := by
    intro z
    simp [IsPrimitive3, z] at hc
  exact ⟨m.depth, m.even, hn, hb, ceil, hg, (LogBounds.product_log S hg m.prod).le,
    m.principal, bound, hc, nonzero m h⟩

theorem alternative (S : RealLogSpec) (m : Model p s γ) (hn : 20 ≤ n) (hb : 0 < B)
    (ceil : S.L (2 * B) ≤ n) (bound : vecInfNorm c ≤ B) (hc : IsPrimitive3 c) :
    padicValRat p (Form.value γ c - 1) < (s : ℤ) * 1000000000000000 * n ^ 3 ∨
      ∃ a, IsPrimitive3 a ∧ Orthogonal a c ∧ vecInfNorm a < 50000 * n := by
  letI : Fact p.Prime := ⟨m.prime⟩
  exact Form.cubic (data S m hn hb ceil bound hc) m.large

/-- The same powered triple at the first two places, with different depths. -/
theorem two : Model 2 3 ![5 ^ 2, 7 ^ 2, 11 ^ 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ![5, 7, 11], ?_⟩ <;> first | decide | unfold Detects; decide

theorem three : Model 3 1 ![5 ^ 2, 7 ^ 2, 11 ^ 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ![5, 7, 11], ?_⟩ <;> first | decide | unfold Detects; decide

theorem five : Model 5 1 ![2 ^ 4, 3 ^ 4, 11 ^ 4] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ![2, 3, 11], ?_⟩ <;> first | decide | unfold Detects; decide

theorem seven : Model 7 1 ![2 ^ 6, 3 ^ 6, 11 ^ 6] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ![2, 3, 11], ?_⟩ <;> first | decide | unfold Detects; decide

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Powered
