import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleData

/-! # An exact regular root for the second-difference array

At the origin the physical derivative is diagonal. The vertical
entry is negative even without an upper spacing bound. For spacing
at most one eighth the second entry is negative as well. Since the
trace is zero, the remaining entry is strictly positive.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleRegular

open Electrostatics RayTripleData
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {δ : ℝ}

def mass (δ : ℝ) := 2*δ^4 + 4/R δ^3 - 1/2

def diag (δ : ℝ) : Fin 3 → ℝ :=
  ![mass δ + 3/2 - 48/R δ^5, mass δ - 12*δ^2/R δ^5, mass δ - 6*δ^4]

theorem axial (w : Space) : inner ℝ a w = w 2 := by
  simp [a,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two]

theorem planar (u : ℝ) (w : Space) : inner ℝ (v u) w = 2*w 0 + u*w 1 := by
  simp [v,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two]
  ring


def term (w x : Space) (s d : ℝ) :=
  (s/d^3) • w - (3*s/d^5 * ⟪x,w⟫) • x

theorem even (w x : Space) (s d : ℝ) : term w (-x) s d = term w x s d := by
  simp [term]

theorem expansion (δ : ℝ) (w : Space) :
    fderiv ℝ (field (p δ) (q δ)) 0 w =
      term w a (δ^4) 1 + term w a (δ^4) 1 +
      term w (v (-δ)) 1 (R δ) + term w (v 0) (-2) 2 + term w (v δ) 1 (R δ) +
      term w (v (-δ)) 1 (R δ) + term w (v 0) (-2) 2 + term w (v δ) 1 (R δ) := by
  rw [fderiv_field (off δ),jacobian_apply]
  simp only [distance,zero_sub]
  change (∑ i, term w (-(p δ i)) (q δ i) (r δ i)) = _
  simp only [even,Fin.sum_univ_eight]
  change term w a (δ^4) 1 + term w (-a) (δ^4) 1 +
    term w (v (-δ)) 1 (R δ) + term w (v 0) (-2) 2 + term w (v δ) 1 (R δ) +
    term w (-v (-δ)) 1 (R δ) + term w (-v 0) (-2) 2 + term w (-v δ) 1 (R δ) = _
  simp only [even]

theorem derivative (δ : ℝ) (w : Space) (i : Fin 3) :
    fderiv ℝ (field (p δ) (q δ)) 0 w i = diag δ i * w i := by
  rw [expansion]
  simp only [term,axial,planar]
  fin_cases i <;> norm_num [a,v,diag,mass,Matrix.cons_val_two] <;> ring!

theorem trace (δ : ℝ) : diag δ 0 + diag δ 1 + diag δ 2 = 0 := by
  have pos : 0 < R δ := by linarith [positive δ]
  change mass δ + 3/2 - 48/R δ^5 + (mass δ - 12*δ^2/R δ^5) + (mass δ - 6*δ^4) = 0
  unfold mass
  field_simp
  linear_combination 24 * square δ

theorem bound (δ : ℝ) : mass δ ≤ 2*δ^4 := by
  have pos : 0 < R δ := by linarith [positive δ]
  have cap : 4/R δ^3 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (positive δ) 3]
  unfold mass
  linarith

theorem second (dp : 0 < δ) (small : δ ≤ 1/8) : diag δ 1 < 0 := by
  have pos : 0 < R δ := by linarith [positive δ]
  have lim : R δ ≤ 3 := le_of_sq_le_sq (by rw [square]; nlinarith) (by norm_num)
  have near : mass δ ≤ δ^2/32 := by
    apply (bound δ).trans
    have le := pow_le_pow_left₀ dp.le small 2
    nlinarith [mul_le_mul_of_nonneg_right le (sq_nonneg δ)]
  change mass δ - 12*δ^2/R δ^5 < 0
  rw [sub_neg,lt_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right near (by positivity)).trans_lt ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le lim 5) (by positivity)).trans_lt ?_
  nlinarith

theorem third (dp : 0 < δ) : diag δ 2 < 0 := by
  change mass δ - 6*δ^4 < 0
  linarith [bound δ,pow_pos dp 4]

theorem regular (dp : 0 < δ) (small : δ ≤ 1/8) : Nondegenerate (p δ) (q δ) 0 := by
  have pos : 0 < diag δ 0 := by linarith [trace δ,second dp small,third dp]
  have nz (i : Fin 3) : diag δ i ≠ 0 := by
    fin_cases i
    · exact pos.ne'
    · exact (second dp small).ne
    exact (third dp).ne
  refine ⟨equilibrium δ,?_,fun w => ⟨WithLp.toLp 2 fun i => w i / diag δ i,?_⟩⟩
  · intro x y h
    ext i
    have eq := congrArg (fun z : Space => z i) h
    rw [derivative,derivative] at eq
    exact mul_left_cancel₀ (nz i) eq
  ext i
  rw [derivative]
  exact mul_div_cancel₀ _ (nz i)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleRegular
