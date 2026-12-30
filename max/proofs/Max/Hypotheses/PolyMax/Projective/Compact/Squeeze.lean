import Max.Hypotheses.PolyMax.Projective.Compact.Disk

/-! # Closed inequalities for variable exponents at a possible pole

A variable power can be discontinuous at the corner (0,0). We retain
only comparisons with the powers at zero and at an integer upper bound.
-/

namespace Max.Hypotheses.PolyMax.Projective.Compact

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {n b : ℕ} {d c w : Fin n → ℝ} {r : Fin b → ℝ} {y : Fin b → ℂ}

variable {N : ℕ}

private theorem squeeze {x a : ℝ} (hx : 0 < x) (ha : a ∈ Icc (0 : ℝ) N) :
    min 1 (x^N) ≤ x^a ∧ x^a ≤ max 1 (x^N) := by
  rcases le_total 1 x with h|h
  · refine ⟨(min_le_left _ _).trans ?_, le_max_of_le_right ?_⟩
    · simpa using Real.rpow_le_rpow_of_exponent_le h ha.1
    · simpa using Real.rpow_le_rpow_of_exponent_le h ha.2
  · refine ⟨(min_le_right _ _).trans ?_, le_max_of_le_left ?_⟩
    · simpa using Real.rpow_le_rpow_of_exponent_ge hx h ha.2
    · simpa using Real.rpow_le_rpow_of_exponent_ge hx h ha.1

def lower (d : ℝ) (z : Fin b → ℂ) (N : ℕ) :=
  ∏ i, min 1 (‖value d (z i)‖^N)

def upper (d : ℝ) (z : Fin b → ℂ) (N : ℕ) :=
  ∏ i, max 1 (‖value d (z i)‖^N)

theorem lower_pos {d : ℝ} {z : Fin b → ℂ} (nz : ∀ i, value d (z i) ≠ 0) (N : ℕ) :
    0 < lower d z N :=
  prod_pos fun i _ => lt_min one_pos (pow_pos (norm_pos_iff.mpr (nz i)) N)

private theorem normalized (hn : NoPole d y) (c : Fin n → ℝ) (r : Fin b → ℝ)
    (j : Fin n) (t : ℝ) :
    |t * weights d c r y j| * (∏ i, ‖value (d j) (enter (y i))‖ ^ r i) =
      |t| * |c j| * ∏ i, ((1 + ‖y i‖)⁻¹ : ℝ) ^ r i := by
  rw [abs_mul,weights,abs_mul,abs_prod,← mul_assoc,mul_assoc,← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun i _ => ?_)
  have h := norm_pos_iff.mpr (hn i j)
  rw [factor_eq,abs_of_pos (Real.rpow_pos_of_pos h _),value_enter,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    Real.mul_rpow (by positivity) h.le,Real.rpow_neg h.le]
  rw [mul_left_comm,inv_mul_cancel₀ (Real.rpow_pos_of_pos h _).ne',mul_one]

/-- The comparisons survive both rescaling of the rows and rescaling of the weights. -/
def comparable (d c w : Fin n → ℝ) (z : Fin b → ℂ) (N : ℕ) : Prop :=
  ∀ j k, |c j| * (|w k| * lower (d k) z N) ≤ |c k| * (|w j| * upper (d j) z N)

theorem comparable_enter (hn : NoPole d y) (c : Fin n → ℝ) (t : ℝ)
    (hr : ∀ i, r i ∈ Icc (0 : ℝ) N) :
    comparable d c (t • weights d c r y) (enter ∘ y) N := by
  let P := fun j => ∏ i, ‖value (d j) (enter (y i))‖ ^ r i
  have bound (j : Fin n) (i : Fin b) := squeeze
    (show 0 < ‖value (d j) (enter (y i))‖ by
      rw [value_enter,norm_pos_iff]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (hn i j)) (hr i)
  intro j k
  simp only [Pi.smul_apply,smul_eq_mul]
  calc
    _ ≤ |c j| * (|t * weights d c r y k| * P k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (prod_le_prod (fun _ _ => by positivity) (fun i _ => (bound k i).1))
        (abs_nonneg _)) (abs_nonneg _)
    _ = |c k| * (|t * weights d c r y j| * P j) := by
      unfold P
      rw [normalized hn,normalized hn]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (prod_le_prod (fun _ _ => by positivity) (fun i _ => (bound j i).2))
      (abs_nonneg _)) (abs_nonneg _)

end
end Max.Hypotheses.PolyMax.Projective.Compact
