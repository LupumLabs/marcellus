import Max.Hypotheses.PolyMax.Offplane.Side.Charge

/-! # A unit charge and its contribution to the balancing charges

The inverse distance, its negative directional derivative and its second directional
derivative determine the certificate. The balancing charges are linear combinations
of field components, so both the support gap and the Hessian split over sources.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge Line
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {e : Space} {k l : Fin n}

/-- The potential at x of a unit charge at s: the inverse of the distance. -/
def newton (s x : Space) : ℝ :=
  1 / dist x s

/-- The component along ξ of the field at x of a unit charge at s: the inner product of
x - s with ξ over the cubed distance. -/
def push (s x ξ : Space) : ℝ :=
  ⟪x - s, ξ⟫ / dist x s ^ 3

/-- For x ≠ s, the second derivative along ξ at x of the potential of a unit charge at s. -/
def bend (s x ξ : Space) : ℝ :=
  3 * ⟪x - s, ξ⟫ ^ 2 / dist x s ^ 5 - ‖ξ‖ ^ 2 / dist x s ^ 3

/-- The inverse distances of a point x of space from sites k and l. -/
def gauge (p : Fin n → Space) (k l : Fin n) (x : Space) : ℝ × ℝ :=
  (1 / dist x (p k), 1 / dist x (p l))

/-- For independent A = x - p k and B = x - p l, project the field of a unit charge
at s onto their span. Multiply its two coefficients in the basis A, B by the cubed
distances from x to k and l respectively. -/
def balance (p : Fin n → Space) (k l : Fin n) (s x : Space) : ℝ × ℝ :=
  (cramerA ((1 / dist x s ^ 3) • (x - s)) (x - p k) (x - p l) * dist x (p k) ^ 3,
    cramerB ((1 / dist x s ^ 3) • (x - s)) (x - p k) (x - p l) * dist x (p l) ^ 3)

/-- The defect of a unit charge at s from x to x': its potential at x, plus the product of
its charge map at x with the difference of the inverse distances of x' and x from sites k
and l, minus its potential at x'. -/
def defect (p : Fin n → Space) (k l : Fin n) (s x x' : Space) : ℝ :=
  newton s x + dot (balance p k l s x) (gauge p k l x' - gauge p k l x) - newton s x'

/-- Away from the three sites, the second derivative along ξ at x for a unit source
at s and the negatives of its two balancing coefficients at k and l. -/
def curve (p : Fin n → Space) (k l : Fin n) (s x ξ : Space) : ℝ :=
  bend s x ξ - (balance p k l s x).1 * bend (p k) x ξ - (balance p k l s x).2 * bend (p l) x ξ

/-- The chart at z is the pair of inverse distances of the point of coordinates z. -/
theorem chart_eq (z : ℝ × ℝ) : chart p k l e z = gauge p k l (place p k l e z) := rfl

/-- The potential of charges Q at a point x is the sum over the sites of the charge times the
potential of a unit charge at the site. -/
theorem potential_eq_sum (Q : Fin n → ℝ) (x : Space) :
    potential Q p x = ∑ j, Q j * newton (p j) x := by
  simp only [potential, Kelvin.potential, newton, mul_one_div]

/-- The component along ξ of the field of charges Q at a point x is the sum over the sites of
the charge times that of a unit charge at the site. -/
theorem field_inner (Q : Fin n → ℝ) (x ξ : Space) :
    ⟪field p Q x, ξ⟫ = ∑ j, Q j * push (p j) x ξ := by
  simp only [field, weight, push, sum_inner, real_inner_smul_left]
  exact sum_congr rfl fun j _ => by ring

/-- At a point x that is no site, the second derivative along ξ of the potential of charges Q
is the sum over the sites of the charge times that of a unit charge at the site. -/
theorem hessian_eq_sum {x : Space} (away : ∀ j, x ≠ p j) (Q : Fin n → ℝ) (ξ : Space) :
    iteratedFDeriv ℝ 2 (potential Q p) x ![ξ, ξ] = ∑ j, Q j * bend (p j) x ξ := by
  rw [hessian_self away, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [bend, weight]
  ring

/-- Express both balancing coefficients in terms of the field components along
the two marked displacements. This identity also holds at zero distances. -/
theorem balance_eq (s x : Space) :
    balance p k l s x =
      ((push s x (x - p k) * ‖x - p l‖ ^ 2 - push s x (x - p l) * ⟪x - p k, x - p l⟫) /
          (‖x - p k‖ ^ 2 * ‖x - p l‖ ^ 2 - ⟪x - p k, x - p l⟫ ^ 2) * dist x (p k) ^ 3,
        (push s x (x - p l) * ‖x - p k‖ ^ 2 - push s x (x - p k) * ⟪x - p k, x - p l⟫) /
          (‖x - p k‖ ^ 2 * ‖x - p l‖ ^ 2 - ⟪x - p k, x - p l⟫ ^ 2) * dist x (p l) ^ 3) := by
  simp only [balance, cramerA, cramerB, push, real_inner_smul_left]
  congr 2 <;> ring

/-- The charge map at a point x of space is the sum over the sites of the charge with zero at
sites k and l times the charge map at x of a unit charge at the site. -/
theorem chargeAt_eq_sum (x : Space) :
    chargeAt p q k l x = ∑ j, charges q k l 0 j • balance p k l (p j) x := by
  simp only [chargeAt, balance, cramerA, cramerB, field, weight, sum_inner,
    real_inner_smul_left]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
    rw [sum_mul, sum_mul, ← sum_sub_distrib, sum_div, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
    rw [sum_mul, sum_mul, ← sum_sub_distrib, sum_div, sum_mul]
    exact sum_congr rfl fun j _ => by ring

/-- The positive potential at z, plus the product of the charge map at z with the difference
of the chart at z' and z, minus the positive potential at z', is the sum over the sites of
the charge with zero at sites k and l times the defect of a unit charge at the site from the
point of z to the point of z'. -/
theorem defect_sum (z z' : ℝ × ℝ) :
    pot p q k l e z + dot (charge p q k l e z) (chart p k l e z' - chart p k l e z) -
        pot p q k l e z' =
      ∑ j, charges q k l 0 j * defect p k l (p j) (place p k l e z) (place p k l e z') := by
  simp only [pot, charge, chargeAt_eq_sum, potential_eq_sum, defect, chart_eq, dot,
    Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sum_mul,
    ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- For distinct indices k and l and a point x that is no site, the second derivative along ξ
of the potential of the charges with the opposite of the charge map of x at sites k and l is
the sum over the sites of the charge with zero at sites k and l times `curve` of a unit
charge at the site. -/
theorem curve_sum (ne : k ≠ l) {x : Space} (away : ∀ j, x ≠ p j) (ξ : Space) :
    iteratedFDeriv ℝ 2 (potential (charges q k l (chargeAt p q k l x)) p) x ![ξ, ξ] =
      ∑ j, charges q k l 0 j * curve p k l (p j) x ξ := by
  rw [hessian_eq_sum away]
  have split (c : ℝ × ℝ) (g : Fin n → ℝ) : ∑ j, charges q k l c j * g j =
      ∑ j, charges q k l 0 j * g j - c.1 * g k - c.2 * g l := by
    have each (j : Fin n) : charges q k l c j * g j = charges q k l 0 j * g j -
        (if j = k then c.1 * g k else 0) - (if j = l then c.2 * g l else 0) := by
      rw [charges_each ne c j]
      by_cases hk : j = k
      · subst hk
        simp [ne]
        ring
      · by_cases hl : j = l
        · subst hl
          simp [hk]
          ring
        · simp [hk, hl]
    rw [sum_congr rfl fun j _ => each j, sum_sub_distrib, sum_sub_distrib]
    simp
  rw [split, chargeAt_eq_sum]
  simp only [curve, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_sub, sum_sub_distrib, sum_mul]
  congr 1
  · congr 1
    exact sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun j _ => by ring

private theorem line_deriv (x ξ : Space) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => x + τ • ξ) ξ t := by
  have hd := (hasDerivAt_const t x).add ((hasDerivAt_id' t).smul_const ξ)
  rw [one_smul, zero_add] at hd
  exact hd

/-- Along the line τ ↦ x + τ ξ, at a parameter t whose point is not s, the potential of a
unit charge at s has derivative minus the component of its field along ξ. -/
theorem newton_hasDerivAt {s x ξ : Space} {t : ℝ} (h : x + t • ξ ≠ s) :
    HasDerivAt (fun τ : ℝ => newton s (x + τ • ξ)) (-push s (x + t • ξ) ξ) t := by
  have hd := (inv_hasFDerivAt h).comp_hasDerivAt t (line_deriv x ξ t)
  simpa only [Function.comp_def, newton, push, neg_apply, innerSL_apply_apply,
    real_inner_smul_left, div_eq_mul_inv, one_mul, mul_comm] using hd

/-- Along the line τ ↦ x + τ ξ, at a parameter t whose point is not s, the component along ξ
of the field of a unit charge at s has derivative minus the second derivative of its
potential along ξ. -/
theorem push_hasDerivAt {s x ξ : Space} {t : ℝ} (h : x + t • ξ ≠ s) :
    HasDerivAt (fun τ : ℝ => push s (x + τ • ξ) ξ) (-bend s (x + t • ξ) ξ) t := by
  have hd : HasDerivAt (fun τ : ℝ => ⟪x + τ • ξ - s, ξ⟫) (‖ξ‖ ^ 2) t := by
    simpa only [inner_zero_right, zero_add, real_inner_self_eq_norm_sq] using
      ((line_deriv x ξ t).sub_const s).inner ℝ (hasDerivAt_const t ξ)
  have eq : (fun τ : ℝ => push s (x + τ • ξ) ξ) =
      (fun τ : ℝ => ⟪x + τ • ξ - s, ξ⟫) * (fun τ : ℝ => newton s (x + τ • ξ)) ^ 3 := by
    ext τ
    simp [push, newton, div_eq_mul_inv]
  rw [eq]
  convert hd.mul ((newton_hasDerivAt h).pow 3) using 1 <;> try rfl
  have hr := dist_ne_zero.mpr h
  norm_num [push, newton, bend, Pi.pow_apply]
  field_simp
  ring

/-- At a point x other than s the potential of a unit charge at s is positive. -/
theorem newton_pos {s x : Space} (h : x ≠ s) : 0 < newton s x := by
  exact one_div_pos.mpr (dist_pos.mpr h)

/-- At a point x other than s the component along ξ of the field of a unit charge at s is at
most ‖ξ‖ over the squared distance in absolute value. -/
theorem abs_push_le {s x : Space} (h : x ≠ s) (ξ : Space) :
    |push s x ξ| ≤ ‖ξ‖ / dist x s ^ 2 := by
  have hr := dist_pos.mpr h
  have hξ := abs_real_inner_le_norm (x - s) ξ
  rw [← dist_eq_norm] at hξ
  rw [push, abs_div, abs_of_pos (pow_pos hr 3)]
  refine (div_le_div_of_nonneg_right hξ (pow_pos hr 3).le).trans_eq ?_
  field_simp

/-- At a point x other than s the second derivative along ξ of the potential of a unit charge
at s is at most 4 ‖ξ‖² over the cubed distance in absolute value. -/
theorem abs_bend_le {s x : Space} (h : x ≠ s) (ξ : Space) :
    |bend s x ξ| ≤ 4 * ‖ξ‖ ^ 2 / dist x s ^ 3 := by
  have hr := dist_pos.mpr h
  have hξ := abs_real_inner_le_norm (x - s) ξ
  rw [← dist_eq_norm] at hξ
  have hsq := sq_le_sq.mpr (hξ.trans (le_abs_self _))
  unfold bend
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  calc
    _ ≤ 3 * (dist x s * ‖ξ‖) ^ 2 / dist x s ^ 5 + ‖ξ‖ ^ 2 / dist x s ^ 3 :=
      add_le_add_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)) _
    _ = _ := by field_simp; ring

end
end Max.Hypotheses.PolyMax.Offplane.Side
