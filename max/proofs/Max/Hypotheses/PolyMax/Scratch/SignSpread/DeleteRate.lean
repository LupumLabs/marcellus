import Max.Hypotheses.PolyMax.Scratch.SignSpread.Rate

/-! # It suffices to rule out rapid one-step record growth above the envelope

Use a slightly smaller exponential base and absorb the finite prefix into
a multiplicative constant. The comparison is between consecutive maxima,
without deleting anything from a witness selected at an unrelated size.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteRate

open Filter Challenge

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {a b : ℝ}

def Jump (n d : ℕ) : Prop :=
  2^(n/d) < maxCount n ∧ maxCount n < 4*d*(maxCount n - maxCount (n-1))

private theorem choose (ha : 1 < a) :
    ∃ d : ℕ, 0 < d ∧ 2 ≤ a^d ∧ a ≤ (a-1)*(4*d) := by
  obtain ⟨u,low⟩ := pow_unbounded_of_one_lt (2:ℝ) ha
  obtain ⟨v,high⟩ := exists_nat_gt (a/(a-1))
  refine ⟨u+v+1,by omega,low.le.trans (pow_le_pow_right₀ ha.le (by omega)),?_⟩
  have hv := (div_lt_iff₀ (by linarith : 0 < a-1)).mp high
  rw [mul_comm]
  have le : (v:ℝ) ≤ 4*((u+v+1:ℕ):ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) u,Nat.cast_nonneg (α := ℝ) v]
  exact hv.le.trans (mul_le_mul_of_nonneg_right le (by linarith))

private theorem step (ha : 1 < a) (scale : 2 ≤ a^d) (slope : a ≤ (a-1)*(4*d))
    (no : ¬Jump (n+1) d) :
    (maxCount (n+1) : ℝ) ≤ a^(n+1) ∨ (maxCount (n+1) : ℝ) ≤ a * maxCount n := by
  by_cases small : maxCount (n+1) ≤ 2^((n+1)/d)
  · left
    calc
      _ ≤ (2:ℝ)^((n+1)/d) := by exact_mod_cast small
      _ ≤ (a^d)^((n+1)/d) := pow_le_pow_left₀ (by norm_num) scale _
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ ha.le (Nat.mul_div_le _ _)
  right
  have h : 4*d*(maxCount (n+1) - maxCount n) ≤ maxCount (n+1) :=
    le_of_not_gt (fun k => no ⟨lt_of_not_ge small,k⟩)
  by_cases le : maxCount (n+1) ≤ maxCount n
  · exact (Nat.cast_le.mpr le).trans (le_mul_of_one_le_left (by positivity) ha.le)
  have hh : (4*(d:ℝ))*((maxCount (n+1) : ℝ)-maxCount n) ≤ maxCount (n+1) := by
    have hc := Nat.cast_le (α := ℝ) |>.mpr h
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (le_of_not_ge le)] at hc
    norm_num at hc
    exact hc
  have pos : (maxCount n : ℝ) ≤ maxCount (n+1) := Nat.cast_le.mpr (le_of_not_ge le)
  have paid := (mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr pos)).trans
    (le_trans (le_of_eq (mul_assoc ..)) (mul_le_mul_of_nonneg_left hh (by linarith)))
  linarith

theorem criterion : (∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ¬Jump n d) ↔ Rate.Subexp := by
  constructor
  · intro h
    apply Rate.real_iff.mpr
    intro b hb
    obtain ⟨a,ha,ab⟩ := exists_between hb
    obtain ⟨d,hd,scale,slope⟩ := choose ha
    obtain ⟨N,free⟩ := eventually_atTop.1 (h d hd)
    let C := (maxCount N : ℝ) + 1
    have c : 1 ≤ C := le_add_of_nonneg_left (by positivity)
    have ap : 0 < a := by linarith
    have bound (m : ℕ) (hm : N ≤ m) : (maxCount m : ℝ) ≤ C*a^m := by
      induction m,hm using Nat.le_induction with
      | base =>
        exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha.le))
      | succ m hm ih =>
        rcases step ha scale slope (free (m+1) (by omega)) with lo|rise
        · exact lo.trans (le_mul_of_one_le_left (by positivity) c)
        exact rise.trans ((mul_le_mul_of_nonneg_left ih ap.le).trans_eq (by ring))
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt C ((one_lt_div ap).mpr ab)
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop j] with m hm large
    refine (bound _ hm).trans ?_
    rw [← le_div_iff₀ (by positivity),← div_pow]
    exact hj.le.trans (pow_le_pow_right₀ ((one_lt_div ap).mpr ab).le large)
  intro h d hd
  filter_upwards [h d hd] with n bound
  exact fun jump => jump.1.not_ge bound

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteRate
