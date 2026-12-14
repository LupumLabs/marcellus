import Max.Heat.RollingBoundConstants
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Rolling checkpoint budget

A successful checkpoint pays for its check from the drop in the radical.
On rejection the old certified and tentative heights give two cost bounds.
-/

namespace Max.RollingBound

set_option autoImplicit false

noncomputable def budget (h : ℕ) : ℕ := h + ⌊gamma * Real.sqrt h⌋₊ + 5

noncomputable def block (h : ℕ) : ℕ := ⌈alpha * Real.sqrt h⌉₊

def invariant (m h : ℕ) : Prop := (m : ℝ) ≤ h + alpha * Real.sqrt h + 2

theorem initial (n : ℕ) : invariant n n := by
  unfold invariant
  linarith [mul_nonneg alpha_pos.le (Real.sqrt_nonneg n)]

theorem terminal {m : ℕ} (inv : invariant m 0) : m + 2 ≤ budget 0 := by
  have small : m ≤ 2 := by
    simp [invariant] at inv
    exact_mod_cast inv
  simp [budget]
  omega

variable {m h c : ℕ}

private theorem block_size (pos : 0 < h) : 1 ≤ block h ∧ block h ≤ h := by
  have one : (1 : ℝ) ≤ h := by exact_mod_cast pos
  refine ⟨Nat.ceil_pos.mpr (mul_pos alpha_pos (Real.sqrt_pos.mpr (by positivity))),
    Nat.ceil_le.mpr ?_⟩
  calc
    alpha * Real.sqrt h ≤ Real.sqrt h :=
      mul_le_of_le_one_left (Real.sqrt_nonneg _) alpha_lt_one.le
    _ ≤ h := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

private theorem block_lt (h : ℕ) : (block h : ℝ) < alpha * Real.sqrt h + 1 :=
  Nat.ceil_lt_add_one (mul_nonneg alpha_pos.le (Real.sqrt_nonneg h))

private theorem preserve (ch : c ≤ h) (upper : (c : ℝ) < alpha * Real.sqrt h + 1) :
    invariant h (h-c) := by
  have sign := mul_nonneg alpha_pos.le (Real.sqrt_nonneg (↑(h-c) : ℝ))
  suffices (c : ℝ) - 2 ≤ alpha * Real.sqrt (↑(h-c) : ℝ) by
    unfold invariant
    rw [Nat.cast_sub ch] at this ⊢
    linarith
  by_cases small : c ≤ 2
  · exact le_trans (sub_nonpos.mpr (by exact_mod_cast small)) sign
  have three : (3 : ℝ) ≤ c := by exact_mod_cast (show 3 ≤ c by omega)
  have bound := (sq_lt_sq₀ (by linarith : (0 : ℝ) ≤ c - 1)
    (mul_nonneg alpha_pos.le (Real.sqrt_nonneg h))).mpr (by linarith)
  rw [mul_pow, Real.sq_sqrt (by positivity)] at bound
  apply le_of_sq_le_sq _ sign
  rw [mul_pow, Real.sq_sqrt (by positivity), Nat.cast_sub ch]
  have coeff : alpha ^ 2 ≤ 1 := by nlinarith [alpha_pos, alpha_lt_one]
  linarith [mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

private theorem accept (pos : 0 < h) (ch : c ≤ h) (lower : alpha * Real.sqrt h ≤ c) :
    c + 1 + budget (h-c) ≤ budget h := by
  have sq : Real.sqrt (↑(h-c) : ℝ) ^ 2 = (h : ℝ) - c := by
    rw [Real.sq_sqrt (by positivity), Nat.cast_sub ch]
  have drop : gamma * Real.sqrt (↑(h-c) : ℝ) + 1 ≤ gamma * Real.sqrt h := by
    have hs := Real.sq_sqrt (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
    have saved := mul_le_mul_of_nonneg_left lower gamma_pos.le
    rw [← mul_assoc, gamma_mul_alpha] at saved
    have hp : 0 < (h : ℝ) := by positivity
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hp)
    linarith [mul_nonneg gamma_pos.le (sq_nonneg (Real.sqrt h - Real.sqrt (↑(h-c) : ℝ))),
      congrArg (gamma * ·) sq, congrArg (gamma * ·) hs]
  have floor := Nat.floor_mono drop
  rw [Nat.floor_add_one (mul_nonneg gamma_pos.le (Real.sqrt_nonneg _))] at floor
  unfold budget
  omega

private theorem le_budget {k : ℕ} (bound : (k : ℝ) ≤ h + gamma * Real.sqrt h + 5) :
    k ≤ budget h := by
  have fit : k ≤ ⌊gamma * Real.sqrt h + (↑(h+5) : ℝ)⌋₊ := Nat.le_floor (by
    push_cast
    linarith)
  rw [Nat.floor_add_natCast (mul_nonneg gamma_pos.le (Real.sqrt_nonneg _))] at fit
  unfold budget
  omega

private theorem triangular (pos : 0 < m) :
    ∃ e : ℕ, 2*m ≤ e*(e-1) ∧ (e : ℝ) ≤ Real.sqrt (2*m) + 3/2 := by
  have ex : ∃ e : ℕ, 2*m ≤ e*(e-1) := by
    refine ⟨2*m+1, ?_⟩
    rw [Nat.add_sub_cancel, add_mul, one_mul]
    omega
  let e := Nat.find ex
  have fit : 2*m ≤ e*(e-1) := Nat.find_spec ex
  have two : 2 ≤ e := by
    by_contra! small
    rw [Nat.sub_eq_zero_of_le (by omega), mul_zero] at fit
    omega
  have minimal : (e-1)*(e-1-1) < 2*m :=
    lt_of_not_ge (Nat.find_min ex (show e-1 < e by omega))
  have gap : (↑((e-1)*(e-1-1)) : ℝ) + 1 ≤ 2*m := by exact_mod_cast minimal
  rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ e-1 by omega),
    Nat.cast_sub (show 1 ≤ e by omega), Nat.cast_one] at gap
  refine ⟨e, fit, ?_⟩
  rw [← sub_le_iff_le_add]
  apply Real.le_sqrt_of_sq_le
  linarith

private theorem reject (hm : h ≤ m) (pos : 0 < h) (inv : invariant m h)
    (upper : (c : ℝ) < alpha * Real.sqrt h + 1) :
    ∃ e : ℕ, 2*m ≤ e*(e-1) ∧ c+m+2 ≤ budget h ∧ c+1+h+e ≤ budget h := by
  obtain ⟨e, fit, bound⟩ := triangular (pos.trans_le hm)
  unfold invariant at inv
  have one := Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ h by exact_mod_cast pos)
  have small := mul_le_of_le_one_left (Real.sqrt_nonneg h) alpha_lt_one.le
  refine ⟨e, fit, le_budget ?_, le_budget ?_⟩
  · push_cast
    rw [gamma_eq, add_mul]
    linarith [le_mul_of_one_le_left (Real.sqrt_nonneg h)
      (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2))]
  have root : Real.sqrt (2*m) ≤ Real.sqrt 2 * (Real.sqrt h + 1) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [Real.sq_sqrt (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  push_cast
  rw [gamma_eq, add_mul]
  linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3/2)).mpr (by norm_num : (2 : ℝ) < (3/2)^2)]

theorem block_step (hm : h ≤ m) (pos : 0 < h) (inv : invariant m h) :
    ∃ e : ℕ, 1 ≤ block h ∧ block h ≤ h ∧ 2*m ≤ e*(e-1) ∧ block h+m+2 ≤ budget h ∧
      block h+1+h+e ≤ budget h ∧ invariant h (h-block h) ∧
      block h+1+budget (h-block h) ≤ budget h := by
  obtain ⟨lo, hi⟩ := block_size pos
  obtain ⟨e, fit, first, second⟩ := reject hm pos inv (block_lt h)
  exact ⟨e, lo, hi, fit, first, second, preserve hi (block_lt h), accept pos hi (Nat.le_ceil _)⟩

theorem step (hm : h ≤ m) (pos : 0 < h) (inv : invariant m h) :
    ∃ c e : ℕ, 1 ≤ c ∧ c ≤ h ∧ 2*m ≤ e*(e-1) ∧ c+m+2 ≤ budget h ∧
      c+1+h+e ≤ budget h ∧ invariant h (h-c) ∧ c+1+budget (h-c) ≤ budget h :=
  ⟨block h, block_step hm pos inv⟩

end Max.RollingBound
