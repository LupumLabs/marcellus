import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualLimit

/-! # A common complex direction is enough to annihilate all the minors

Extend the real coefficient array by scalars, without conjugation.
A complex direction where all three quadratics vanish gives a real
left kernel vector by evaluating monomials at that direction, dividing
by a nonzero pure power, and taking real parts. No converse is used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualComplex

open Finset BranchFlatMoment BranchFlatDualMatrix BranchFlatDualMinor

set_option autoImplicit false
noncomputable section

variable {z : Axis → ℂ} {T : Tensor}

def eval (T : Tensor) (z : Axis → ℂ) (a : Axis) :=
  ∑ k, ∑ l, (T a k l : ℂ) * z k * z l

def vanishes (T : Tensor) (z : Axis → ℂ) : Prop := ∀ a, eval T z a = 0

def monoValue (z : Axis → ℂ) (d : Index) := ∏ j, z j ^ d j

private theorem add (z : Axis → ℂ) (b d : Index) :
    monoValue z (b+d) = monoValue z b * monoValue z d := by
  simp only [monoValue,Pi.add_apply,pow_add,prod_mul_distrib]

private theorem single (z : Axis → ℂ) (j : Axis) (d : ℕ) :
    monoValue z (Pi.single j d) = z j ^ d := by
  rw [monoValue,prod_eq_single j]
  · simp
  · intro i _ ne
    simp [Pi.single_eq_of_ne ne]
  simp

private theorem unit (z : Axis → ℂ) (b : Pair) (k l : Axis) :
    monoValue z (combine b k l).val = monoValue z b.val * z k * z l := by
  simp only [combine,add,single,pow_one]

theorem kernel (nz : ∃ j, z j ≠ 0) (h : vanishes T z) :
    ∃ f : Row → ℝ, (∃ r, f r = 1) ∧ (table T).transpose.mulVec f = 0 := by
  obtain ⟨j,hj⟩ := nz
  let f (r : Row) := (monoValue z r.val / z j^4).re
  refine ⟨f,⟨purePower j,?_⟩,?_⟩
  · simp only [f,purePower,single,div_self (pow_ne_zero 4 hj),Complex.one_re]
  ext c
  have e : (∑ k, ∑ l, (T c.1 k l : ℂ) * (monoValue z (combine c.2 k l).val / z j^4)) =
      monoValue z c.2.val / z j^4 * eval T z c.1 := by
    simp only [unit,eval,mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  rw [h,mul_zero] at e
  rw [pair,Pi.zero_apply]
  simpa only [Complex.re_sum,Complex.re_ofReal_mul,Complex.zero_re] using congrArg Complex.re e

theorem zero (nz : ∃ j, z j ≠ 0) (h : vanishes T z) (σ : Row → Column) :
    minor T σ = 0 := by
  obtain ⟨f,⟨r,e⟩,eq⟩ := kernel nz h
  rw [minor,← Matrix.det_transpose]
  have ker : ((table T).submatrix id σ).transpose.mulVec f = 0 := by
    ext i
    exact congrFun eq (σ i)
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors ker
    (mem_nonZeroDivisors_iff_ne_zero.mpr (e.trans_ne one_ne_zero))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualComplex
