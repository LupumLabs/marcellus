import Max.Hypotheses.PolyMax.Cascade.Limit

/-! # Two equal positive sources observed off the symmetry plane

The mean of the two radii is R. Their normalized difference w
parametrizes the signed fraction t of the two inverse-cube weights.
For a balanced observation with horizontal coordinate tU the
dimensionless sum of the two squared radii lies between 3−t² and 3.
The analogous mass comparison retains the factor (1−t²)².
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinWeights

set_option autoImplicit false
noncomputable section


variable {a b t U x y W : ℝ}

structure Pair (x y t U W a b : ℝ) : Prop where
  ap : 0 < a
  bp : 0 < b
  ea : a^2 = (x-1)^2+y^2
  eb : b^2 = (x+1)^2+y^2
  xn : x ≠ 0
  loc : x = t*U
  up : 0 < U
  mass : W = 1/a^3 + 1/b^3
  signed : W*t = 1/a^3 - 1/b^3

structure Shape (y t U W R w : ℝ) : Prop where
  rp : 0 < R
  small : w^2 < 1
  signed : t * (1+3*w^2) = w*(3+w^2)
  force : W*R^3*(1-w^2)^3 = 2*(1+3*w^2)
  radial : R^2 * (1+3*w^2) = U*(3+w^2)
  height : 1 + y^2 + t^2 * U^2 = R^2*(1+w^2)

theorem shape (h : Pair x y t U W a b) : ∃ R w, Shape y t U W R w := by
  have ap := h.ap
  have bp := h.bp
  let R := (a+b)/2
  let w := (b-a)/(a+b)
  have rp : 0 < R := by unfold R; positivity
  have small : w^2 < 1 := by
    unfold w
    rw [div_pow,div_lt_iff₀ (by positivity)]
    nlinarith only [mul_pos ap bp]
  have eq : R^2*w = x := by
    unfold R w
    field_simp
    nlinarith only [h.ea,h.eb]
  have nz : w ≠ 0 := by
    intro z
    exact h.xn (eq.symm.trans (by rw [z,mul_zero]))
  have signed : t*(1+3*w^2) = w*(3+w^2) := by
    have s := h.signed
    rw [h.mass] at s
    field_simp at s
    unfold w
    field_simp
    linarith only [s]
  refine ⟨R,w,rp,small,signed,?_,?_,?_⟩
  · have eqv : 1-w^2 = 4*a*b/(a+b)^2 := by
      unfold w
      field_simp
      ring
    rw [h.mass,eqv]
    unfold R w
    field_simp
    ring
  · apply mul_left_cancel₀ nz
    rw [← mul_assoc,mul_comm w,eq,h.loc]
    linear_combination U*signed
  · rw [← mul_pow,← h.loc]
    have add : R^2*(1+w^2) = (a^2+b^2)/2 := by
      unfold R w
      field_simp
      ring
    rw [add]
    linarith only [h.ea,h.eb]

variable {R w : ℝ}

theorem size (h : Shape y t U W R w) :
    (1-t^2) * (1+3*w^2)^2 = (1-w^2)^3 := by
  have eq := congrArg (· ^ 2) h.signed
  linear_combination -eq

theorem range (h : Shape y t U W R w) : t^2 < 1 := by
  have ok := (size h).trans_gt (pow_pos (sub_pos.mpr h.small) 3)
  exact sub_pos.mp (pos_of_mul_pos_left ok (sq_nonneg _))

theorem height (h : Shape y t U W R w) (up : 0 < U) :
    (3-t^2)*U ≤ 1+y^2+t^2*U^2 ∧ 1+y^2+t^2*U^2 ≤ 3*U := by
  rw [h.height]
  have dp : 0 < 1+3*w^2 := by positivity
  have sq := congrArg (· ^ 2) h.signed
  constructor
  · apply le_of_mul_le_mul_right _ (pow_pos dp 2)
    have n : 0 ≤ 4*U*w^2*(1-w^2)^2 := by positivity
    linear_combination n - U*sq - (1+w^2)*(1+3*w^2)*h.radial
  · apply le_of_mul_le_mul_right _ dp
    have n := mul_nonneg (mul_nonneg up.le (sq_nonneg w))
      (show 0 ≤ 5-w^2 by linarith only [h.small])
    linear_combination n + (1+w^2)*h.radial

theorem mass (h : Shape y t U W R w) : 4 ≤ 27 * W^2 * (1-t^2)^2 * U^3 := by
  have rp := h.rp
  have dp : 0 < 1+3*w^2 := by positivity
  have eq : W*(1-t^2)*R^3*(1+3*w^2) = 2 := by
    apply mul_right_cancel₀ dp.ne'
    linear_combination W*R^3*size h + h.force
  have bound : R^6*(1+3*w^2)^2 ≤ 27*U^3 := by
    apply le_of_mul_le_mul_right _ dp
    rw [mul_assoc,← pow_succ,show R^6 = (R^2)^3 by ring,← mul_pow,h.radial,mul_pow]
    have up : 0 < U := pos_of_mul_pos_left
      (h.radial.symm.trans_gt (by positivity)) (by positivity)
    have k : (3+w^2)^3 ≤ 27*(1+3*w^2) := by
      have hi : 0 < 54-9*w^2-w^4 := by
        nlinarith only [h.small,sq_nonneg w]
      nlinarith only [mul_nonneg (sq_nonneg w) hi.le]
    exact (mul_le_mul_of_nonneg_left k (pow_nonneg up.le 3)).trans_eq (by ring)
  calc
    _ = (W*(1-t^2)*R^3*(1+3*w^2))^2 := by rw [eq]; norm_num
    _ = W^2 * (1-t^2)^2 * (R^6*(1+3*w^2)^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinWeights
