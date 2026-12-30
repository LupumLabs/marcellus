import Max.Hypotheses.PolyMax.Height.Quadratic.Matrix
import Max.Hypotheses.PolyMax.Height.Quadratic.Determinant

/-! # A small height relation for one excess output

The coefficient matrix has size at most `((m+1)*d + 1)^m` for `m` inputs.
Its determinant is a nonzero equation for the interpolated map. The
lowest nonzero coefficient in the interpolation parameter gives the
required integer equation even when the unperturbed system has a common
zero at infinity.
-/

namespace Max.Hypotheses.PolyMax.Height.Quadratic

open MvPolynomial Finset Dependence.Simplex

set_option autoImplicit false
noncomputable section

/-- Size of the coefficient box containing all rows. -/
def width (m d : ℕ) := ((m+1)*d+1)^m

variable {ι : Type} [Fintype ι] {d b : ℕ}

/-- One algebraic relation for any `m+1` integer polynomials in `m` variables. -/
theorem dependence {P : Option ι → Poly ι}
    (deg : ∀ i, (P i).totalDegree ≤ d) (size : ∀ i, weight (P i) ≤ 2^b) :
    ∃ Q : Poly (Option ι), Q ≠ 0 ∧ weight Q ≤ 2^((b+3)*width (Fintype.card ι) d ^ 2) ∧
      ∀ x, value Q (fun i => value (P i) x) = 0 := by
  classical
  choose idx shift eq le using (fun a : Row ι d => divide a)
  let M := Matrix.of (fun a c : Row ι d => entry P a (idx a) (shift a) c)
  have ne : M.det ≠ 0 := by
    have unit : Matrix.of (fun a c => value (M a c) (point 1 0)) = 1 := by
      ext a c
      rw [Matrix.of_apply,Matrix.one_apply]
      exact identity P a (idx a) (shift a) c
    intro zero
    have H := value_det M (point 1 0)
    rw [unit,Matrix.det_one,zero,value_zero] at H
    exact zero_ne_one H
  have bound : Fintype.card (Row ι d) ≤ width (Fintype.card ι) d := by
    change Fintype.card ↥(rows ι (cap ι d)) ≤ _
    rw [Fintype.card_coe]
    exact card_rows_le ..
  have est := weight_det (A := M) bound fun a c => small size a (idx a) (shift a) c
  obtain ⟨Q,nz,hQ,graph⟩ := initial ne
  refine ⟨Q,nz,hQ.trans est,fun x => ?_⟩
  have cont (i) : ContinuousAt (fun t => output P d x t i) 0 := by unfold output; fun_prop
  have h (t : ℝ) : value M.det (point t (output P d x t)) = 0 := by
    rw [value_det]
    let v (a : Row ι d) := value (mon a.val) x
    let a : Row ι d := ⟨0,by simp⟩
    have unit : v a = 1 := by simp [v,a,mon,value_monomial]
    apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
      (v := v) _ (show v a ∈ nonZeroDivisors ℝ by rw [unit]; exact one_mem _)
    funext k
    exact vanish deg (eq k) (le k) x t
  have atZero : output P d x 0 = fun i => value (P i) x := by
    funext i
    simp [output]
  rw [← atZero]
  exact graph _ cont h

end
end Max.Hypotheses.PolyMax.Height.Quadratic
