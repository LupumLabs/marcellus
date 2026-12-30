import Max.Hypotheses.PolyMax.Bidegree.Truncated.Cost
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecificLimits.Normed

/-! # A binomial tail below any fixed fraction short of one half

Use the expansion of ((1−x)+(1+x))^m. For h/m ≤ a/(2a+1) the smallest
weight of a retained term still grows exponentially, by choosing x small
depending on a. This dominates any fixed polynomial prefactor.
-/

namespace Max.Hypotheses.PolyMax.Sheet.GraphRank

open Filter Topology Bidegree.Truncated

set_option autoImplicit false

private theorem tilt {x : ℝ} (pos : 0 < x) (small : x < 1)
    {m h : ℕ} (le : h ≤ m) :
    (1-x)^h * (1+x)^(m-h) * partialSum m h ≤ (2 : ℝ)^m := by
  conv_rhs => rw [show (2 : ℝ) = (1-x)+(1+x) by ring,add_pow]
  unfold partialSum
  rw [Nat.cast_sum,Finset.mul_sum]
  have a : 0 < 1-x := by linarith
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ le)) (by intros; positivity))
  apply Finset.sum_le_sum
  intro i hi
  have ih : i ≤ h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_of_le_one a.le (by linarith) ih)
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+x) (Nat.sub_le_sub_left ih m))
    (by positivity) (by positivity)) (by positivity)

private theorem gain (a : ℕ) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ 1 < (1-x)^a * (1+x)^(a+1) := by
  let x : ℝ := 1 / (2*(a:ℝ)+2)
  have pos : 0 < x := by unfold x; positivity
  have eq : x * (2*(a:ℝ)+2) = 1 := div_mul_cancel₀ _ (by positivity)
  have small : x < 1 := by nlinarith [show (0 : ℝ) ≤ a by positivity]
  have margin : (a:ℝ) * x * (1+x) < 1 := by
    have step : (a:ℝ) * x * (1+x) ≤ a * x * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  refine ⟨x,pos,small,?_⟩
  rw [pow_succ,← mul_assoc,← mul_pow,show (1-x)*(1+x) = 1 + -(x^2) by ring]
  calc
    _ < (1 + (a:ℝ) * -(x^2)) * (1+x) := by nlinarith [mul_lt_mul_of_pos_left margin pos]
    _ ≤ _ := mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by nlinarith) a) (by positivity)

private theorem weight {x : ℝ} (pos : 0 < x) (small : x < 1) {m a h : ℕ}
    (cut : (2*a+1)*h ≤ a*m) :
    ((1-x)^a * (1+x)^(a+1))^m ≤ ((1-x)^h * (1+x)^(m-h))^(2*a+1) := by
  have le : h ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*a+1)
    exact cut.trans (Nat.mul_le_mul_right _ (by omega))
  have rest : (a+1)*m ≤ (m-h)*(2*a+1) := by
    have eq := congrArg (fun y => (2*a+1)*y) (Nat.add_sub_of_le le)
    simp only [mul_add] at eq
    rw [mul_comm (m-h),add_mul,one_mul]
    linarith only [eq,cut]
  have hx : 0 ≤ 1-x := by linarith
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
  exact mul_le_mul (pow_le_pow_of_le_one hx (by linarith) ((Nat.mul_comm h _).le.trans cut))
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+x) rest) (by positivity) (by positivity)

private theorem dominates (C D r : ℕ) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ m : ℕ in atTop, ((C:ℝ) * (m:ℝ)^D)^r < b^m := by
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt (D*r) hb).const_mul ((C:ℝ)^r)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with m hm
  change (C:ℝ)^r * ((m:ℝ)^(D*r) / b^m) < 1 at hm
  rw [← mul_div_assoc,div_lt_one (by exact pow_pos (by linarith) m)] at hm
  rwa [mul_pow,← pow_mul]

/-- A uniform integer cutoff. Every fixed fraction below one half lies
below a/(2a+1) for some natural a. -/
theorem partialSum_small (a C D : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ h : ℕ, (2*a+1)*h ≤ a*m →
      C*m^D * partialSum m h < 2^m := by
  obtain ⟨x,pos,small,g⟩ := gain a
  filter_upwards [dominates C D (2*a+1) g] with m bound h cut
  have le : h ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*a+1)
    exact cut.trans (Nat.mul_le_mul_right _ (by omega))
  have hx : 0 ≤ 1-x := by linarith
  have strict : (C:ℝ) * (m:ℝ)^D < (1-x)^h * (1+x)^(m-h) :=
    (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by omega : 2*a+1 ≠ 0)).mp
      (bound.trans_le (weight pos small cut))
  have nz : 0 < partialSum m h := by
    unfold partialSum
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,by simp,by simp⟩
  have result := (mul_lt_mul_of_pos_right strict (Nat.cast_pos.mpr nz)).trans_le
    (tilt pos small le)
  exact_mod_cast result

end Max.Hypotheses.PolyMax.Sheet.GraphRank
