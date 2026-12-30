import Max.Hypotheses.PolyMax.Splitting.Planar.Stencil.Weights

/-! # Signs on every bracket of a common stencil

On each side of the origin the constant term dominates up to the
preceding radius, and the leading power dominates from the next
radius on. The sum of all binomial coefficients is less than the base.
-/

namespace Max.Hypotheses.PolyMax.Stencil

set_option autoImplicit false
noncomputable section

variable {K : ℕ}

open Finset Germ

private theorem dominates (σ : Signs K) {d i : ℕ} (hd : d ≤ K) (hi : i ≤ d)
    (one : d.choose i = 1) {X α A : ℝ} (pos : 0 < A)
    (main : α * term σ d i X = A)
    (small : ∀ r ≤ d, r ≠ i → base K * |α * term σ d r X| ≤ A) :
    0 < α * moment (weight σ) d X := by
  have hp := base_pos K
  let f (r : ℕ) := (d.choose r : ℝ) * (base K * (α * term σ d r X) + A)
  have nonneg (r : ℕ) (hr : r ∈ range (d+1)) : 0 ≤ f r := by
    apply mul_nonneg (Nat.cast_nonneg _)
    by_cases eq : r = i
    · rw [eq,main]
      positivity
    have low := mul_le_mul_of_nonneg_left (neg_le_abs (α * term σ d r X)) hp.le
    rw [mul_neg] at low
    linarith [low.trans (small r (Nat.le_of_lt_succ (mem_range.mp hr)) eq)]
  have lower : base K * A ≤ ∑ r ∈ range (d+1), f r := by
    refine le_trans ?_ (single_le_sum nonneg (mem_range.mpr (Nat.lt_succ_of_le hi)))
    simpa [f,one,main] using le_add_of_nonneg_right (a := base K * A) pos.le
  have eval : ∑ r ∈ range (d+1), f r =
      base K * (α * moment (weight σ) d X) + (2:ℝ)^d * A := by
    have count : ∑ r ∈ range (d+1), (d.choose r : ℝ) = (2:ℝ)^d := by
      exact_mod_cast Nat.sum_range_choose d
    rw [expansion σ hd,← count,mul_sum,mul_sum,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold f; ring
  rw [eval] at lower
  have lt : (2:ℝ)^d < base K := pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_of_le hd)
  apply pos_of_mul_pos_right _ hp.le
  linarith [mul_lt_mul_of_pos_right lt pos]

private theorem abs_side (ε : Bool) : |side ε| = 1 := by cases ε <;> simp [side]

private theorem abs_sign (σ : Signs K) (r : ℕ) : |sign σ r| = 1 := by
  unfold sign
  split
  · exact abs_side _
  simp

private theorem term_abs (σ : Signs K) (d r : ℕ) (ε : Bool) {X : ℝ} (hx : 0 ≤ X) :
    |term σ d r (side ε * X)| = base K ^ (2*r^2) * X^(d-r) := by
  simp [term,abs_mul,abs_sign,abs_pow,abs_side,abs_of_nonneg hx,abs_of_pos (base_pos K)]

theorem inner (σ : Signs K) {d : ℕ} (hd : d ≤ K) (ε : Bool) {X : ℝ} (hx : 0 ≤ X)
    (near : X ≤ radius K (d-1)) :
    0 < sign σ d * moment (weight σ) d (side ε * X) := by
  have pos := base_pos K
  refine dominates σ hd le_rfl (Nat.choose_self _) (pow_pos pos (2*d^2)) ?_ ?_
  · simp only [term,tsub_self,pow_zero,mul_one,← mul_assoc,← sq,sign_sq,one_mul]
  intro r hr ne
  rw [abs_mul,abs_sign,one_mul,term_abs σ d r ε hx]
  calc
    _ ≤ base K * (base K ^ (2*r^2) * radius K (d-1) ^ (d-r)) := by
      gcongr
    _ ≤ _ := by
      rw [radius,← pow_mul,← pow_add,← pow_succ']
      apply pow_le_pow_right₀ (one_lt_base K).le
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ d by omega)
      rw [hu,show r+1+u-1=r+u by omega,show r+1+u-r=u+1 by omega]
      nlinarith

theorem outer (σ : Signs K) {d : ℕ} (hd : d ≤ K) (ε : Bool) {X : ℝ}
    (far : radius K d ≤ X) :
    0 < side ε ^ d * moment (weight σ) d (side ε * X) := by
  have pos := base_pos K
  have hx := (radius_pos K d).trans_le far
  refine dominates σ hd (Nat.zero_le d) (by simp) (pow_pos hx d) ?_ ?_
  · have h : side ε ^ d * side ε ^ d = 1 := by
      rw [← mul_pow,← sq,side_sq,one_pow]
    simp [term,mul_pow,← mul_assoc,h]
  intro r hr ne
  rw [abs_mul,abs_pow,abs_side,one_pow,one_mul,term_abs σ d r ε hx.le,← mul_assoc]
  have h : base K * base K ^ (2*r^2) ≤ X^r := by
    refine le_trans ?_ (pow_le_pow_left₀ (radius_pos K d).le far r)
    rw [radius,← pow_mul,← pow_succ']
    exact pow_le_pow_right₀ (one_lt_base K).le (by nlinarith [Nat.pos_of_ne_zero ne])
  simpa only [← pow_add,Nat.add_sub_of_le hr] using
    mul_le_mul_of_nonneg_right h (pow_nonneg hx.le (d-r))

theorem bracket (σ : Signs K) {k r : ℕ} (hr : r ≤ K) (ne : r ≠ k) (ε : Bool)
    {X : ℝ} (hx : X ∈ Set.Icc (radius K (k-1)) (radius K k)) :
    0 < (if r < k then side ε ^ r else sign σ r) *
      moment (weight σ) r (side ε * X) := by
  split
  · exact outer σ hr ε (le_trans ((radius_strictMono K).monotone (by omega)) hx.1)
  exact inner σ hr ε ((radius_pos K _).le.trans hx.1)
    (hx.2.trans ((radius_strictMono K).monotone (by omega)))

end
end Max.Hypotheses.PolyMax.Stencil
