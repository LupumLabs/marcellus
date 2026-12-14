import Max.Hypotheses.Electrostatics.HarmonicJetCount

/-! # Negative determinants in the alternating family

The alternating stage imbalance telescopes. The final lower bound is
conditional on a global index balance and on retaining the selected signs.
-/

namespace Max.Hypotheses.Electrostatics.HarmonicJet

set_option autoImplicit false
noncomputable section

def stageHessian {D : ℕ} (i : Stages D) :=
  hessian (p i.1) (q i.1) (root (p i.1) (q i.1) i.2)

def neg (D : ℕ) : ℕ :=
  ∑ i : Stages D, if (stageHessian i).det < 0 then 1 else 0

def δ (D : ℕ) := if Odd D then D - 1 else 0

theorem neg_eq_card (D : ℕ) :
    neg D = (Finset.univ.filter fun i : Stages D => (stageHessian i).det < 0).card := by
  simp [neg, Finset.sum_boole]

private def stageNeg (s : ℕ) : ℕ :=
  ∑ i : Label (p s) (q s), if (hessian (p s) (q s) (root (p s) (q s) i)).det < 0 then 1 else 0

private theorem neg_sum (D : ℕ) : neg D = ∑ s ∈ Finset.range (D - 2), stageNeg s := by
  unfold neg Stages
  rw [Fintype.sum_sigma]
  exact Fin.sum_univ_eq_sum_range stageNeg _

private def selected (s j : ℕ) : ℕ :=
  if Even s then (if Even j then 1 else 0) else (if Odd j then 1 else 0)

private theorem stageNeg_eq (s : ℕ) :
    stageNeg s = (∑ j ∈ Finset.range (p s - 1), selected s j) * (q s - 1) := by
  unfold stageNeg Label
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (selected s), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have h (k : Fin (q s - 1)) :
      (if (hessian (p s) (q s) (root (p s) (q s) (j, k))).det < 0 then 1 else 0) =
        selected s j := by
    rw [if_congr (root_det_neg_iff (p_ge_two s) (q_ge_two s) (adjacent s) (even_p s) (j, k))
      rfl rfl]
    by_cases hs : Even s <;> simp [p, q, hs, selected]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact mul_comm _ _

private theorem twice_even (n : ℕ) :
    2 * (∑ j ∈ Finset.range n, if Even j then 1 else 0) = n + if Even n then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    by_cases hn : Even n <;> simp [Nat.even_add_one, hn]

private theorem twice_odd (n : ℕ) :
    2 * (∑ j ∈ Finset.range n, if Odd j then 1 else 0) + (if Even n then 0 else 1) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    by_cases hn : Even n <;> simp [Nat.even_add_one, ← Nat.not_even_iff_odd, hn] at * <;> omega

private theorem stage_balance (s : ℕ) :
    2 * stageNeg s + δ (s + 2) = (s + 1) * (s + 2) + δ (s + 3) := by
  rw [stageNeg_eq, ← mul_assoc]
  by_cases hs : Even s
  · have ho : Odd (s + 3) := by simp only [Nat.odd_iff, Nat.even_iff] at *; omega
    have he : ¬Odd (s + 2) := by simp only [Nat.odd_iff, Nat.even_iff] at *; omega
    simp only [p, q, selected, hs, if_true, δ, ho, he, if_false, twice_even]
    simp [Nat.even_add_one, hs]
    ring
  · have ho : ¬Odd (s + 3) := by simp only [Nat.odd_iff, Nat.even_iff] at *; omega
    have he : Odd (s + 2) := by simp only [Nat.odd_iff, Nat.even_iff] at *; omega
    have h := twice_odd (s + 2)
    have hne : ¬Even (s + 2) := Nat.not_even_iff_odd.mpr he
    rw [if_neg hne] at h
    have e : 2 * (∑ j ∈ Finset.range (s + 2), if Odd j then 1 else 0) = s + 1 := by omega
    simp only [p, q, selected, hs, if_false, δ, ho, he, if_true,
      show s + 3 - 1 = s + 2 by omega, e, show s + 2 - 1 = s + 1 by omega]
    ring

private theorem sum_balance (n : ℕ) :
    2 * (∑ s ∈ Finset.range n, stageNeg s) =
      (∑ s ∈ Finset.range n, (s + 1) * (s + 2)) + δ (n + 2) := by
  induction n with
  | zero => simp [δ]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    have h := stage_balance n
    rw [show n + 1 + 2 = n + 3 by omega]
    omega

theorem twice_neg (D : ℕ) : 2 * neg D = Fintype.card (Stages D) + δ D := by
  rw [neg_sum, card_stages_sum]
  match D with
  | 0 | 1 => simp [δ]
  | n + 2 => rw [Nat.add_sub_cancel, sum_balance]

/-- The index balance is a premise about a realized configuration.
Here c₁ and c₂ count all critical points of each Morse index. -/
theorem index_lower_bound {D N c₁ c₂ : ℕ} (selected_le : neg D ≤ c₁)
    (balance : c₂ = c₁ + (N - 1)) :
    D * (D - 1) * (D - 2) / 3 + (N - 1) + δ D ≤ c₁ + c₂ := by
  have h := twice_neg D
  rw [card_stages] at h
  omega

end
end Max.Hypotheses.Electrostatics.HarmonicJet
