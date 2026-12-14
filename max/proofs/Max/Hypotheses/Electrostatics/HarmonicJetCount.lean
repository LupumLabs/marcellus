import Max.Hypotheses.Electrostatics.HarmonicJet

/-! # Stage labels and determinant signs

Stage s uses degrees s+2 and s+3. Counts here are over labels in the
model polynomials, before perturbation or any index balance argument.
-/

namespace Max.Hypotheses.Electrostatics.HarmonicJet

set_option autoImplicit false
noncomputable section

def p (s : ℕ) := if Even s then s + 2 else s + 3

def q (s : ℕ) := if Even s then s + 3 else s + 2

abbrev Stages (D : ℕ) := Σ s : Fin (D - 2), Label (p s) (q s)

theorem p_ge_two (s : ℕ) : 2 ≤ p s := by unfold p; split <;> omega

theorem q_ge_two (s : ℕ) : 2 ≤ q s := by unfold q; split <;> omega

theorem adjacent (s : ℕ) : p s + 1 = q s ∨ q s + 1 = p s := by
  unfold p q
  split <;> omega

theorem even_p (s : ℕ) : Even (p s) := by
  unfold p
  split <;> simp only [Nat.even_iff] at * <;> omega

theorem odd_q (s : ℕ) : Odd (q s) := by
  unfold q
  split <;> simp only [Nat.even_iff, Nat.odd_iff] at * <;> omega

theorem card_label (s : ℕ) :
    Fintype.card (Label (p s) (q s)) = (s + 1) * (s + 2) := by
  unfold Label
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  unfold p q
  split <;> simp [mul_comm]

theorem card_stages_sum (D : ℕ) :
    Fintype.card (Stages D) = ∑ s ∈ Finset.range (D - 2), (s + 1) * (s + 2) := by
  unfold Stages
  rw [Fintype.card_sigma]
  simp only [card_label]
  exact Fin.sum_univ_eq_sum_range (fun s => (s + 1) * (s + 2)) (D - 2)

private theorem sum_stages (n : ℕ) :
    (∑ s ∈ Finset.range n, (s + 1) * (s + 2)) * 3 = (n + 2) * (n + 1) * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

theorem card_stages (D : ℕ) : Fintype.card (Stages D) = D * (D - 1) * (D - 2) / 3 := by
  rw [card_stages_sum]
  match D with
  | 0 | 1 => simp
  | n + 2 =>
    rw [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega, ← sum_stages]
    exact (Nat.mul_div_cancel _ (show 0 < 3 by decide)).symm

end
end Max.Hypotheses.Electrostatics.HarmonicJet
