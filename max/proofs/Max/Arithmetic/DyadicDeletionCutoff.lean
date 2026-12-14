import Max.Arithmetic.DyadicDeletionJets

/-!. A polynomial separator for the last branch. Each extra jet costs
at most four bits, independently of the multiplicity on the first two branches. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Polynomial

set_option autoImplicit false

noncomputable section

private def Covers (v : ℤ) (D : ℤ[X]) (m r : ℕ) : Prop :=
  ∃ a : ℤ, Odd a ∧ ∃ P : ℤ[X], (X - C v) ^ m ∣ D * P - C (2 ^ r * a)

private theorem Covers.mono {v : ℤ} {D : ℤ[X]} {m r s : ℕ}
    (h : Covers v D m r) (hrs : r ≤ s) : Covers v D m s := by
  obtain ⟨a, ha, P, hp⟩ := h
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hrs
  refine ⟨a, ha, P * C (2 ^ l), ?_⟩
  convert dvd_mul_of_dvd_left hp (C ((2 : ℤ) ^ l)) using 1
  rw [pow_add]
  simp only [map_mul]
  ring

private theorem add_factor {D : ℤ[X]} {r d t : ℕ} {v u b : ℤ}
    (hc : ∀ k, Covers v D (k + 1) (r + t * k))
    (he : v - u = 2 ^ d * b) (hb : Odd b) (hd : d ≤ t) :
    ∀ k, Covers v ((X - C u) * D) (k + 1) (r + d + t * k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hp : Covers v ((X - C u) * D) k (r + t * k) := by
      cases k with
      | zero => exact ⟨1, odd_one, 0, by simp⟩
      | succ l => exact (ih l (by omega)).mono (by rw [Nat.mul_succ]; omega)
    obtain ⟨a, ha, P, ⟨R, hr⟩⟩ := hc k
    obtain ⟨c, hc', S, ⟨T, ht⟩⟩ := hp
    refine ⟨a * c * b, (ha.mul hc').mul hb, C c * P - C a * S * (X - C v), ?_⟩
    refine ⟨C c * (X - C u) * R - C a * T, ?_⟩
    rw [show r + d + t * k = r + t * k + d by omega, pow_add,
      show (2 : ℤ) ^ (r + t * k) * 2 ^ d * (a * c * b) =
        2 ^ (r + t * k) * a * c * (v - u) by rw [he]; ring]
    simp only [map_mul, map_sub] at hr ht ⊢
    rw [pow_succ] at hr ⊢
    linear_combination C c * (X - C u) * hr - C a * (X - C v) * ht

private theorem separation {v u c e : ℤ} {d t : ℕ}
    (hv : v - 0 = 2 ^ t * c) (hc : Odd c)
    (hu : v - u = 2 ^ d * e) (he : Odd e) (hd : d ≤ t) (a b k : ℕ) :
    Covers v (X ^ a * (X - C u) ^ b) (k + 1) (t * a + d * b + t * k) := by
  induction b generalizing k with
  | zero =>
    simp only [pow_zero, mul_one, mul_zero, add_zero]
    induction a generalizing k with
    | zero => exact ⟨1, odd_one, C (2 ^ (t * k)), by simp⟩
    | succ a ih =>
      have h := add_factor ih hv hc le_rfl k
      simpa only [map_zero, sub_zero, pow_succ', Nat.mul_succ] using h
  | succ b ih =>
    have h := add_factor ih hu he hd k
    rw [pow_succ' _ b, mul_left_comm, Nat.mul_succ, ← add_assoc]
    exact h

/-- Both gaps at the middle node cost three bits per factor and per extra jet. -/
theorem middle_separator {n V : ℕ} (hn : 1 ≤ n) (hV : 9 * n - 3 ≤ V) :
    ∃ a : ℤ, Odd a ∧ ∃ P : ℤ[X],
      (X - C 8) ^ n ∣ X ^ n * (X - C 80) ^ n * P - C (2 ^ V * a) := by
  have h := separation (by decide : (8 : ℤ) - 0 = 2 ^ 3 * 1) odd_one
    (by decide : (8 : ℤ) - 80 = 2 ^ 3 * (-9)) (by decide) le_rfl n n (n - 1)
  rw [Nat.sub_add_cancel hn] at h
  exact h.mono (by omega)

/-- A multiple of the quadratic column by an odd integer already belongs
to the span of the value columns in the stated range. -/
theorem separator {n V : ℕ} (hn : 1 ≤ n) (hV : 11 * n ≤ 2 * V + 4) :
    ∃ a : ℤ, Odd a ∧ ∃ P : ℤ[X],
      a • generator n (2 ^ V) 2 0 = act n (2 ^ V) P (generator n (2 ^ V) 0 0) := by
  have h := separation (by decide : (80 : ℤ) - 0 = 2 ^ 4 * 5) (by decide)
    (by decide : (80 : ℤ) - 8 = 2 ^ 3 * 9) (by decide) (by decide) n n (n - 1)
  obtain ⟨a, ha, P, hp⟩ := h.mono (show _ ≤ 2 * V by omega)
  rw [Nat.sub_add_cancel hn] at hp
  refine ⟨a, ha, X ^ n * (X - C 8) ^ n * P, ?_⟩
  apply Subtype.ext
  apply (((represents_column n (2 ^ V) 2 0).scale a).eq_iff (value_rep n _ _)).mpr
  intro j
  fin_cases j <;> simp (config := { decide := true }) [node, weight]
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · rw [← dvd_neg, neg_sub]
    rw [two_mul, pow_add] at hp
    simpa [pow_two, mul_comm] using hp

theorem cutoff_beta {n V : ℕ} (hn : 1 ≤ n) (hV : 11 * n ≤ 2 * V + 4) :
    beta n (2 ^ V) = 0 := by
  obtain ⟨a, ⟨b, hb⟩, P, hp⟩ := separator hn hV
  have he := congrArg (reduce n (2 ^ V)) hp
  rw [act_value_zero, map_smul, hb, two_mul, add_smul, add_smul, double_zero,
    zero_add, one_smul] at he
  exact he

theorem cutoff_q {n V : ℕ} (hn : 1 ≤ n) (hV : 11 * n ≤ 2 * V + 4) :
    q n (2 ^ V) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [q, length_le_iff _ _ ⟨_, kill_beta n (2 ^ V)⟩, pow_zero, End.one_apply]
  exact cutoff_beta hn hV

open DyadicBlock DyadicExchange DyadicFrontier

theorem cutoff {n V : ℕ} {U : ℤ} (hn : 1 ≤ n) (hV : 11 * n ≤ 2 * V + 4)
    (hu : depth (U - 1) = V) :
    ∀ k, Bound n (unit 9 U) k ↔ ListBound n (2 ^ V) false k := by
  rw [deletion hn (by omega) hu, cutoff_q hn hV]
  exact ⟨Nat.zero_le _, by intro h hp; omega⟩

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
