import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeChord

/-! # The four forced derivatives in slope coordinates

A nonnegative surface touching zero at (p,q) has a minimum along
each coordinate line there. Multiply by the fifth power of the varying
radius before differentiating. This prescribes the derivative of a
quadratic polynomial in each of the two blocks.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeContact

open ModeChord Angular Filter Topology

set_option autoImplicit false
noncomputable section

def curve (m n p : ℝ) := 2 * (m * p + n) / R p ^ 3

def slope (m n p : ℝ) := 2 * (m * (1 - 2 * p ^ 2) - 3 * n * p) / R p ^ 5

def cost (m n p q : ℝ) := (curve m n p - curve m n q) / (p - q)

def load (m n p q : ℝ) :=
  (curve m n p - curve m n q - slope m n p * (p - q)) / (p - q) ^ 2

def quad (a b c p : ℝ) := a * p ^ 2 + 2 * b * p + c

def dquad (a b p : ℝ) := 2 * (a * p + b)

def scale (p : ℝ) := R p ^ 5

def drift (p : ℝ) := 5 * p * R p ^ 3

variable {m n a b c p q : ℝ} {W : Weights}

theorem r_deriv (p : ℝ) : HasDerivAt R (p / R p) p := by
  have h := (((hasDerivAt_id' p).fun_pow 2).add_const ((1 : ℝ) ^ 2)).sqrt (by positivity)
  apply h.congr_deriv
  unfold R Jet.radius
  norm_num
  ring

theorem scale_deriv (p : ℝ) : HasDerivAt scale (drift p) p := by
  apply ((r_deriv p).fun_pow 5).congr_deriv
  unfold drift
  have := radius_pos' p
  norm_num
  field_simp

theorem curve_deriv (m n p : ℝ) : HasDerivAt (curve m n) (slope m n p) p := by
  have hr := radius_pos' p
  have d := ((((hasDerivAt_id' p).const_mul m).add_const n).const_mul 2).fun_div
    ((r_deriv p).fun_pow 3) (pow_ne_zero _ hr.ne')
  apply d.congr_deriv
  unfold slope
  norm_num
  field_simp
  linear_combination m * square p

theorem cost_deriv (m n : ℝ) (ne : p ≠ q) :
    HasDerivAt (fun z => cost m n z q) (-load m n p q) p := by
  apply (((curve_deriv m n p).sub_const (curve m n q)).fun_div
    ((hasDerivAt_id' p).sub_const q) (sub_ne_zero.mpr ne)).congr_deriv
  unfold load
  ring

theorem quad_deriv (a b c p : ℝ) : HasDerivAt (quad a b c) (dquad a b p) p := by
  have h := hasDerivAt_id' p
  apply ((((h.fun_pow 2).const_mul a).add (h.const_mul (2*b))).add_const c).congr_deriv
  unfold dquad
  norm_num
  ring

theorem cost_swap (m n p q : ℝ) : cost m n q p = cost m n p q := by
  rw [cost,cost,← neg_sub (curve m n p),← neg_sub p, neg_div_neg_eq]

theorem scaled (a b c p : ℝ) : scale p * blockValue a b c p = quad a b c p := by
  have hr := radius_pos' p
  unfold scale blockValue quad
  field_simp

/-- Tangency at one coordinate, with the other block held fixed. -/
theorem forced {g : ℝ} (ne : p ≠ q)
    (all : ∀ z, z ≠ q → 0 ≤ blockValue a b c z + g + cost m n z q)
    (touch : blockValue a b c p + g + cost m n p q = 0) :
    dquad a b p = drift p * blockValue a b c p + scale p * load m n p q := by
  let f := fun z => quad a b c z + scale z * (g + cost m n z q)
  have eq (z : ℝ) : f z = scale z * (blockValue a b c z + g + cost m n z q) := by
    unfold f
    rw [← scaled]
    ring
  have min : IsLocalMin f p := by
    filter_upwards [continuousAt_id.eventually_ne ne] with z hz
    rw [eq,eq,touch,mul_zero]
    exact mul_nonneg (pow_nonneg (radius_pos' _).le _) (all _ hz)
  have h := min.hasDerivAt_eq_zero ((quad_deriv a b c p).add
    ((scale_deriv p).mul ((cost_deriv m n ne).const_add g)))
  linarith only [h,congrArg (fun x => drift p * x) touch]

structure Touch (W : Weights) (p q : ℝ) : Prop where
  value : left W p + right W q = -cost W.m W.n p q
  first : dquad W.a W.b p = drift p * left W p + scale p * load W.m W.n p q
  second : dquad W.u W.v q = drift q * right W q + scale q * load W.m W.n q p

theorem contact (ne : p ≠ q) (pos : ∀ x y, x ≠ y → 0 ≤ kernel W x y)
    (hit : kernel W p q = 0) : Touch W p q := by
  have e (x y : ℝ) : kernel W x y = right W y + left W x + cost W.m W.n y x := by
    rw [cost_swap, add_comm (right W y)]
    rfl
  refine ⟨eq_neg_of_add_eq_zero_left hit,forced ne (fun z h => pos z q h) hit,?_⟩
  exact forced ne.symm (fun z h => (pos p z h.symm).trans_eq (e p z)) ((e p q).symm.trans hit)

theorem both {r s : ℝ} (h : Support W p q r s) (a : p ≠ q) (b : r ≠ s) :
    Touch W p q ∧ Touch W r s :=
  ⟨contact a h.all h.first,contact b h.all h.second⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeContact
