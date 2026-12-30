import Max.Hypotheses.PolyMax.Balance.Variation.Ordered
import Max.Hypotheses.PolyMax.Projective.Level.Regular
import Max.Hypotheses.PolyMax.Projective.Level.Transfer

/-! # Few sign changes exclude shared roots

Let the Cauchy transform of real weights vanish at a point off the real line.
Then the weights divided by the squared distances to that point kill two more
powers of the nodes than the weights do. At a polynomial with the first 2a+1
rows the new weights kill every polynomial of degree at most 2a+2 and keep the
signs of the coefficients. With at most 2a+2 sign changes of nonzero
coefficients at increasing nodes this is impossible.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Finset Polynomial
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n a k : ℕ}

private theorem off_real {u : ℂ} (hu : u.im ≠ 0) (x : ℝ) : (x : ℂ) - u ≠ 0 := by
  intro h
  exact hu (by simpa using (congrArg Complex.im (sub_eq_zero.mp h)).symm)

private theorem first_two {t v : Fin n → ℝ} {u : ℂ} (hu : u.im ≠ 0)
    (eq : ∑ j, (v j : ℂ) / ((t j : ℂ) - u) = 0) :
    (∑ j, v j / ‖(t j : ℂ) - u‖^2) = 0 ∧ (∑ j, v j / ‖(t j : ℂ) - u‖^2 * t j) = 0 := by
  let w := fun j => v j / ‖(t j : ℂ) - u‖^2
  have line : (↑(∑ j, w j * t j) : ℂ) - (↑(∑ j, w j) : ℂ) * conj u = 0 := by
    rw [Complex.ofReal_sum,Complex.ofReal_sum,sum_mul,← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) eq
    have ne := off_real hu (t j)
    rw [Complex.ofReal_mul,← mul_sub,show (t j : ℂ) - conj u = conj ((t j : ℂ) - u) by simp]
    unfold w
    rw [Complex.ofReal_div,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    have nc := (_root_.map_ne_zero (starRingEnd ℂ)).mpr ne
    field_simp
  have im := congrArg Complex.im line
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.conj_im,
    zero_mul,add_zero,Complex.zero_im,zero_sub,mul_neg,neg_neg] at im
  have zero := (mul_eq_zero.mp im).resolve_right hu
  rw [zero,Complex.ofReal_zero,zero_mul,sub_zero] at line
  exact ⟨zero,Complex.ofReal_eq_zero.mp line⟩

/-- Let the Cauchy transform of real weights vanish at a point off the real line.
If the weights kill the powers of the nodes of degree less than k, then the weights
divided by the squared distances to that point kill the powers of degree less than k+2. -/
theorem lift_rows {t v : Fin n → ℝ} {u : ℂ} (hu : u.im ≠ 0)
    (eq : ∑ j, (v j : ℂ) / ((t j : ℂ) - u) = 0) (rows : ∀ m < k, ∑ j, v j * t j^m = 0) :
    ∀ m < k+2, ∑ j, v j / ‖(t j : ℂ) - u‖^2 * t j^m = 0 := by
  obtain ⟨zero,one⟩ := first_two hu eq
  intro m
  induction m using Nat.twoStepInduction with
  | zero => exact fun _ => by simpa using zero
  | one => exact fun _ => by simpa using one
  | more m h₀ h₁ =>
    intro hm
    let w := fun j => v j / ‖(t j : ℂ) - u‖^2
    calc
      _ = ∑ j, (v j * t j^m + 2*u.re*(w j*t j^(m+1)) - Complex.normSq u * (w j*t j^m)) := by
        refine sum_congr rfl fun j _ => ?_
        have fact : v j = w j * ‖(t j : ℂ)-u‖^2 :=
          (div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (off_real hu _)))).symm
        change w j * _ = _
        conv_rhs => lhs; lhs; lhs; rw [fact]
        rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_ofReal,
          Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.conj_re]
        ring
      _ = 0 := by
        rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,rows m (by omega),
          h₀ (by omega),h₁ (by omega)]
        ring

/-- The product of the pivots as a nonzero polynomial of degree at most their number. -/
private theorem pivots (B : List ℝ) : ∃ M : ℝ[X], M ≠ 0 ∧ M.natDegree ≤ B.length ∧
    ∀ s, M.eval s = PowerKernel.multiplier B s := by
  induction B with
  | nil => exact ⟨1,one_ne_zero,by simp,fun s => by simp [PowerKernel.multiplier]⟩
  | cons b B ih =>
    obtain ⟨M,ne,deg,ev⟩ := ih
    have lin : (C b - X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
    refine ⟨(C b - X) * M,mul_ne_zero (fun h => X_sub_C_ne_zero b ?_) ne,?_,fun s => ?_⟩
    · rw [← neg_sub,h,neg_zero]
    · rw [List.length_cons]
      exact natDegree_mul_le.trans (by omega)
    · rw [eval_mul,ev]
      simp [PowerKernel.multiplier]

variable {t c : Fin (n+1) → ℝ} {α : ℝ} {Q : ℝ[X]}

/-- For increasing nodes and nonzero coefficients with at most 2a+2 sign changes, a
polynomial with the first 2a+1 rows shares no complex root with the Cauchy transform
of its weights. -/
theorem free_of_changes (ht : StrictMono t) (nz : ∀ j, c j ≠ 0)
    (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (few : changes c ≤ 2*a+2) : Free t c α Q := by
  obtain ⟨-,-,pos,rows⟩ := h
  intro u root zero
  have hu : u.im ≠ 0 := by
    intro real
    have eq : u = (u.re : ℂ) := Complex.ext rfl (by simpa using real)
    rw [eq] at root
    have bad := (eval_map_apply (p := Q) Complex.ofRealHom u.re).symm.trans root
    exact (pos u.re).ne' (Complex.ofReal_eq_zero.mp bad)
  let p := fun j => 1 / (Q.eval (t j) ^ α * ‖(t j : ℂ) - u‖^2)
  have hp (j) : 0 < p j := one_div_pos.mpr (mul_pos (Real.rpow_pos_of_pos (pos (t j)) α)
    (pow_pos (norm_pos_iff.mpr (off_real hu (t j))) 2))
  have kill := lift_rows hu zero (k := 2*a+1) fun m hm => by
    rw [← rows m hm]
    exact sum_congr rfl fun j _ => div_mul_eq_mul_div _ _ _
  obtain ⟨B,len,al⟩ := PowerKernel.aligned_of_strictMono ht nz
  obtain ⟨M,ne,deg,ev⟩ := pivots B
  have len' : B.length = changes c := len
  have test : ∑ j, c j / Q.eval (t j) ^ α / ‖(t j : ℂ) - u‖^2 * M.eval (t j) = 0 := by
    rw [sum_eval t _ M (show M.natDegree < 2*a+1+2 by omega)]
    exact sum_eq_zero fun i hi => by rw [kill i (mem_range.mp hi),mul_zero]
  let x := fun j => c j * PowerKernel.multiplier B (t j)
  have flat (i) : x i = 0 := by
    have sum : ∑ j, p j * (x i * x j) = 0 := by
      have eq := congrArg (x i * ·) test
      simp only [mul_zero,mul_sum] at eq
      refine Eq.trans (sum_congr rfl fun j _ => ?_) eq
      rw [ev,div_div]
      simp only [p,x]
      ring
    have term := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hp j).le (al i j)).mp sum i
      (mem_univ i)
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp term).resolve_left (hp i).ne')
  refine ne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero M ht.injective (fun i => ?_) ?_)
  · rw [ev]
    exact (mul_eq_zero.mp (flat i)).resolve_left (nz i)
  · rw [Fintype.card_fin]
    have small : changes c ≤ n := (card_filter_le _ _).trans (by simp)
    omega

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
