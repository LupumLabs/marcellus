import Max.Hypotheses.PolyMax.Scratch.Resolution.BudgetMaximum

/-! # A rank criterion for the subexponential target

At fixed positive exponential rate, any excessive extremal count
forces large weighted branching in every bounded representative.
Conversely it suffices to find, at each large size, one representative
whose rank is little-o of n divided by log n. This rank estimate is open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BudgetRate

open Filter Challenge BudgetMaximum

set_option autoImplicit false
noncomputable section

variable {n d : ℕ}

/-- An upper bound on the bit cost, in terms of the number of labels alone. -/
theorem bits_le (hn : 0 < n) : bits n ≤ 22 * (Nat.clog 2 n + 1) := by
  have h : n ≤ 2^(Nat.clog 2 n) := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  have le : Precision.depth n + 1 ≤ 2^(11 + Nat.clog 2 n * 2) := by
    rw [pow_add,pow_mul,Precision.depth]
    calc
      _ ≤ 2^11 * n^2 := by nlinarith [Nat.one_le_pow 2 n hn]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
  have b := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr le
  unfold bits
  omega

private theorem square (h : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ 2 n]
    nlinarith

private theorem linear (C d : ℕ) (hd : 0 < d) : ∀ᶠ n : ℕ in atTop, C*n ≤ 2^(n/d) := by
  filter_upwards [eventually_ge_atTop ((2*C*d+4)*d)] with n hn
  let k := n/d
  have big : 2*C*d+4 ≤ k := (Nat.le_div_iff_mul_le hd).mpr hn
  have low : n ≤ (k+1)*d := by
    have le := Nat.mod_lt n hd
    have eq : n%d + d*k = n := Nat.mod_add_div n d
    rw [Nat.add_mul,one_mul,mul_comm k d]
    omega
  calc
    _ ≤ C*((k+1)*d) := Nat.mul_le_mul_left _ low
    _ ≤ C*((2*k)*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = 2*C*d*k := by ring
    _ ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := square (by omega : 4 ≤ k)

/-- Explicit rate loss. One representative meeting the hypothesis suffices. -/
theorem threshold (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n),
      letI : NeZero n := ⟨hn.ne'⟩
      ∀ {u : Fin n → ℤ} {a : Fin n → Fin 3 → ℤ} (h : Model u a),
        (Nat.clog 2 n + 1) * rank h ≤ n / (44*d) → maxCount n ≤ 2^(n/d) := by
  obtain ⟨C,bd⟩ := binary
  filter_upwards [linear C (2*d) (by omega)] with n le hn
  letI : NeZero n := ⟨hn.ne'⟩
  intro u a h small
  have pay : bits n * rank h ≤ n/(2*d) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*d)]
    calc
      _ ≤ 22 * (Nat.clog 2 n + 1) * rank h * (2*d) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (bits_le hn))
      _ = ((Nat.clog 2 n + 1)*rank h) * (44*d) := by ring
      _ ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < 44*d)).mp small
  have sum : n/(2*d) + n/(2*d) ≤ n/d := by
    rw [Nat.le_div_iff_mul_le hd]
    convert Nat.div_mul_le_self n (2*d) using 1
    ring
  calc
    _ ≤ C*n * 2^(bits n * rank h) := bd h
    _ ≤ 2^(n/(2*d)) * 2^(n/(2*d)) := Nat.mul_le_mul le (Nat.pow_le_pow_right (by decide) pay)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) sum

/-- Open geometric condition on the occupied rank of bounded maximizers. -/
def Sparse : Prop :=
  ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n),
    letI : NeZero n := ⟨hn.ne'⟩
    ∃ (u : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ) (h : Model u a),
      (Nat.clog 2 n + 1) * rank h ≤ n/d

theorem sufficient (h : Sparse) :
    ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, maxCount n ≤ 2^(n/d) := by
  intro d hd
  filter_upwards [threshold hd,h (44*d) (by omega),eventually_gt_atTop 0] with n bd sparse hn
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨_,_,m,le⟩ := sparse hn
  exact bd hn m le

/-- Excess forces the same obstruction in every bounded representative. -/
theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2^(n/d) < maxCount n → ∀ (hn : 0 < n),
      letI : NeZero n := ⟨hn.ne'⟩
      ∀ {u : Fin n → ℤ} {a : Fin n → Fin 3 → ℤ} (h : Model u a),
        n / (44*d) < (Nat.clog 2 n + 1) * rank h := by
  filter_upwards [threshold hd] with n bd big hn
  intro u a h
  exact lt_of_not_ge fun le => big.not_ge (bd hn h le)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BudgetRate
