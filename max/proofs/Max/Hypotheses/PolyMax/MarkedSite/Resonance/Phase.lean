import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-! # Complex cube roots on three axes

A cube root of a real number lies on one of three real lines. Resolving
a vanishing sum along those lines, the three totals of the corresponding
real cube roots agree. If this common sum is nonzero at least three of
the original numbers have the same strict sign.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Resonance

set_option autoImplicit false
noncomputable section

private theorem axes {z : ℂ} {r : ℝ} (h : z ^ 3 = (r : ℂ)) :
    ∃ v : ℝ, v ^ 3 = r ∧
      (v + 2*z.re) * (v-z.re+√3*z.im) = 0 ∧
      (v + 2*z.re) * (v-z.re-√3*z.im) = 0 ∧
      (v-z.re+√3*z.im) * (v-z.re-√3*z.im) = 0 := by
  have re : z.re ^ 3 - 3*z.re*z.im^2 = r := by
    have eq := congrArg Complex.re h
    simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re] at eq
    linear_combination eq
  have im : z.im * (3*z.re^2 - z.im^2) = 0 := by
    have eq := congrArg Complex.im h
    simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_im] at eq
    linear_combination eq
  rcases mul_eq_zero.mp im with van|eq
  · exact ⟨z.re,by simpa only [van,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] using re,
      by simp [van],by simp [van],by simp [van]⟩
  refine ⟨-2*z.re,?_,by ring,by ring,?_⟩
  · linear_combination re - 3*z.re*eq
  linear_combination 3 * eq - z.im^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

variable {ι : Type*} [Fintype ι]

private theorem same_sign {t : ℝ} (ht : t ≠ 0) (f : ι → ℝ) (total : ∑ i, f i = t) :
    ∃ i, 0 < t * f i := by
  by_contra! no
  have le := Finset.sum_nonpos (s := Finset.univ) fun i _ => no i
  rw [← Finset.mul_sum,total,← sq] at le
  exact (sq_pos_of_ne_zero ht).not_ge le

/-- Three equal nonzero phase totals are incompatible with at most two
strictly positive and at most two strictly negative entries. -/
theorem real_roots {z : ι → ℂ} {r : ι → ℝ} (cube : ∀ i, z i ^ 3 = (r i : ℂ))
    (zero : ∑ i, z i = 0)
    (few : ∀ (t : ℝ) (i j k : ι), i ≠ j → i ≠ k → j ≠ k →
      0 < t * r i → 0 < t * r j → 0 < t * r k → False) :
    ∃ v : ι → ℝ, (∀ i, v i ^ 3 = r i) ∧ ∑ i, v i = 0 := by
  choose v hv ab ac bc using fun i => axes (cube i)
  refine ⟨v,hv,?_⟩
  by_contra ht
  let t := ∑ i, v i
  let a i := v i + 2*(z i).re
  let b i := v i - (z i).re + √3*(z i).im
  let c i := v i - (z i).re - √3*(z i).im
  have re : ∑ i, (z i).re = 0 := by rw [← Complex.re_sum,zero,Complex.zero_re]
  have im : ∑ i, (z i).im = 0 := by rw [← Complex.im_sum,zero,Complex.zero_im]
  obtain ⟨i,hi⟩ := same_sign ht a (by
    simp only [a,Finset.sum_add_distrib,← Finset.mul_sum,re,mul_zero,add_zero])
  obtain ⟨j,hj⟩ := same_sign ht b (by
    simp only [b,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      re,im,mul_zero,add_zero,sub_zero])
  obtain ⟨k,hk⟩ := same_sign ht c (by
    simp only [c,Finset.sum_sub_distrib,← Finset.mul_sum,re,im,mul_zero,sub_zero])
  have ni : a i ≠ 0 := right_ne_zero_of_mul hi.ne'
  have nj : b j ≠ 0 := right_ne_zero_of_mul hj.ne'
  have nk : c k ≠ 0 := right_ne_zero_of_mul hk.ne'
  have bi : b i = 0 := (mul_eq_zero.mp (ab i)).resolve_left ni
  have ci : c i = 0 := (mul_eq_zero.mp (ac i)).resolve_left ni
  have aj : a j = 0 := (mul_eq_zero.mp (ab j)).resolve_right nj
  have cj : c j = 0 := (mul_eq_zero.mp (bc j)).resolve_left nj
  have ak : a k = 0 := (mul_eq_zero.mp (ac k)).resolve_right nk
  have bk : b k = 0 := (mul_eq_zero.mp (bc k)).resolve_right nk
  have pos (l) (h : 0 < t * (a l + b l + c l)) : 0 < t^3 * r l := by
    have eq : a l + b l + c l = 3 * v l := by unfold a b c; ring
    rw [eq,mul_left_comm] at h
    rw [← hv,← mul_pow]
    exact pow_pos (pos_of_mul_pos_right h (by norm_num)) _
  apply few (t^3) i j k (fun h => nj (h ▸ bi)) (fun h => nk (h ▸ ci)) (fun h => nk (h ▸ cj))
  · exact pos i (by rwa [bi,ci,add_zero,add_zero])
  · exact pos j (by rwa [aj,cj,zero_add,add_zero])
  · exact pos k (by rwa [ak,bk,zero_add,zero_add])

end
end Max.Hypotheses.PolyMax.MarkedSite.Resonance
