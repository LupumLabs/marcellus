import Max.Hypotheses.PolyMax.Index.Basic
import Max.Hypotheses.PolyMax.Sheet.Coordinates

/-! # Orientation imbalance under all charge signings -/

namespace Max.Hypotheses.PolyMax.Challenge.Sheets

open Filter Topology Set

set_option autoImplicit false
noncomputable section

open Sheet Index Finset

variable {n : ℕ} {q : Fin n → ℝ}

def bias (q : Fin n → ℝ) (s : Signs n) : ℝ :=
  ∑ i, orientation (Sheet.charges q s i)

private theorem step (q : Fin (n+1) → ℝ) (s : Signs n) (b : Bool) :
    bias q (Fin.cons b s) = orientation (polarity b * q 0) + bias (fun i => q i.succ) s := by
  rw [bias,Fin.sum_univ_succ]
  rfl

private theorem duo {x : ℝ} (hx : x ≠ 0) (v : ℝ) :
    (orientation (polarity true * x) + v)^2 + (orientation (polarity false * x) + v)^2 =
      2 * v^2 + 2 ∧
    (orientation (polarity true * x) + v)^4 + (orientation (polarity false * x) + v)^4 =
      2 * v^4 + 12 * v^2 + 2 := by
  rcases hx.lt_or_gt with h|h
  · simp only [polarity,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,
      orientation,h,not_lt.mpr h.le,neg_pos,neg_neg_iff_pos]
    constructor <;> ring
  simp only [polarity,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,
    orientation,h,not_lt.mpr h.le,neg_pos,neg_neg_iff_pos]
  constructor <;> ring

/-- Exact second and fourth moments of the signed site imbalance. -/
theorem moments (active : ∀ i, q i ≠ 0) :
    ∑ s, (bias q s)^2 = (2:ℝ)^n * n ∧
    ∑ s, (bias q s)^4 = (2:ℝ)^n * (3 * (n:ℝ)^2 - 2*n) := by
  induction n with
  | zero => simp [bias]
  | succ n ih =>
    let r := fun i : Fin n => q i.succ
    obtain ⟨m₂,m₄⟩ := ih (q := r) fun i => active i.succ
    have decomp (k : ℕ) : (∑ s, (bias q s)^k) =
        ∑ s : Signs n, ((orientation (polarity true * q 0) + bias r s)^k +
          (orientation (polarity false * q 0) + bias r s)^k) := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),
        Fintype.sum_prod_type_right]
      simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fintype.sum_bool,step,r]
    rw [decomp 2,decomp 4]
    simp_rw [(duo (active 0) _).1,(duo (active 0) _).2]
    simp only [sum_add_distrib,← mul_sum,m₂,m₄,sum_const,card_univ,Signs,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
    push_cast
    constructor <;> ring

theorem abs_orientation_le (x : ℝ) : |orientation x| ≤ 1 := by
  unfold orientation
  split_ifs <;> norm_num

theorem abs_bias_le (q : Fin n → ℝ) (s : Signs n) : |bias q s| ≤ n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s := Finset.univ)
    (fun i _ => abs_orientation_le (Sheet.charges q s i)))

/-- An elementary lower polynomial for the absolute value, meeting at
zero and tangent at the chosen scale. -/
private theorem minorant (x a : ℝ) (ha : 0 ≤ a) :
    3 * a^2 * x^2 - x^4 ≤ 2 * a^3 * |x| := by
  have h := mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (|x|-a)))
    (show 0 ≤ |x| + 2*a by positivity)
  rw [← sq_abs x,show x^4 = |x|^4 by rw [Even.pow_abs (by exact ⟨2,rfl⟩ : Even 4)]]
  linarith only [h]

/-- The mean absolute imbalance is at least √(n/3). -/
theorem absolute_moment (hn : 0 < n) (active : ∀ i, q i ≠ 0) :
    (2:ℝ)^n * n ≤ Real.sqrt (3*n) * ∑ s, |bias q s| := by
  let a := Real.sqrt (3*n)
  have sq : a^2 = 3*(n:ℝ) := Real.sq_sqrt (by positivity)
  have cb : a^3 = (3*(n:ℝ))*a := by rw [pow_succ,sq]
  obtain ⟨s₂,s₄⟩ := moments active
  have bound := sum_le_sum (s := Finset.univ) fun s _ =>
    minorant (bias q s) a (Real.sqrt_nonneg _)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,s₂,s₄,sq,cb] at bound
  change _ ≤ a * _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 6*(n:ℝ))
  linarith only [bound, show 0 ≤ (2:ℝ)^n*n by positivity]

end
end Max.Hypotheses.PolyMax.Challenge.Sheets
