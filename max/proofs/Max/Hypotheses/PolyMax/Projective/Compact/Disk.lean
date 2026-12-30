import Max.Hypotheses.PolyMax.Projective.Factors

/-! # Compactifying each complex slot by the closed unit disk -/

namespace Max.Hypotheses.PolyMax.Projective.Compact

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {n b : ℕ} {d c w : Fin n → ℝ} {r : Fin b → ℝ} {y : Fin b → ℂ}

/-- The undivided constant coefficient of the normalized form. -/
def scale (z : ℂ) := 1 - ‖z‖

def enter (u : ℂ) := (1 + ‖u‖)⁻¹ • u

def leave (z : ℂ) := (scale z)⁻¹ • z

def value (d : ℝ) (z : ℂ) := (scale z : ℂ) + d * z

theorem scale_enter (u : ℂ) : scale (enter u) = (1 + ‖u‖)⁻¹ := by
  have h : 0 < 1 + ‖u‖ := by positivity
  rw [scale,enter,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)]
  field_simp
  ring

theorem norm_enter (u : ℂ) : ‖enter u‖ < 1 :=
  sub_pos.mp (show 0 < scale (enter u) by rw [scale_enter]; positivity)

@[simp] theorem leave_enter (u : ℂ) : leave (enter u) = u := by
  rw [leave,scale_enter,inv_inv,enter,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]

theorem continuous_value (d : ℝ) : Continuous (value d) := by
  unfold value scale
  fun_prop

theorem value_enter (d : ℝ) (u : ℂ) :
    value d (enter u) = ((1 + ‖u‖)⁻¹ : ℝ) * form d u := by
  rw [value,scale_enter,enter,Complex.real_smul,form]
  ring

theorem value_leave {z : ℂ} (hz : scale z ≠ 0) (d : ℝ) :
    value d z = (scale z : ℂ) * form d (leave z) := by
  rw [value,form,leave,Complex.real_smul,Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hz]

/-- Two distinct nodes determine the form, including at infinity. -/
theorem value_ne {z : ℂ} (hd : Function.Injective d) {j k : Fin n}
    (hj : value (d j) z = 0) (ne : k ≠ j) : value (d k) z ≠ 0 := by
  intro hk
  have eq : ((d k : ℂ) - d j) * z = 0 := by
    unfold value at hj hk
    linear_combination hk - hj
  have h := (mul_eq_zero.mp eq).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne (hd.ne ne)))
  simp [h,value,scale] at hj

/-- Clearing a row leaves the equation continuous right up to a pole. -/
def residue (d w : Fin n → ℝ) (z : ℂ) :=
  ∑ j, (w j : ℂ) * ∏ k ∈ univ.erase j, value (d k) z

theorem residue_enter {u : ℂ} (hn : ∀ j, form (d j) u ≠ 0)
    (eq : row d w u = 0) (t : ℝ) :
    residue d (t • w) (enter u) = 0 := by
  let a := ((1 + ‖u‖)⁻¹ : ℝ)
  have ht : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold a; positivity)
  have h : residue d (t • w) (enter u) =
      (t : ℂ) * row d w u * (∏ k, value (d k) (enter u)) / a := by
    rw [residue,row,mul_sum,sum_mul,Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_prod_erase _ _ (mem_univ j),Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
      value_enter (d j)]
    change _ = _ * ((a * form (d j) u) * _) / a
    field_simp [hn j]
  rw [h,eq]
  simp

theorem vanishing (hd : Function.Injective d) {z : ℂ} (hz : residue d w z = 0)
    {j : Fin n} (hj : value (d j) z = 0) : w j = 0 := by
  rw [residue, sum_eq_single_of_mem j (mem_univ j) (fun k _ ne => by
    rw [prod_eq_zero (mem_erase.mpr ⟨ne.symm,mem_univ _⟩) hj, mul_zero])] at hz
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
    (prod_ne_zero_iff.mpr fun _ hk => value_ne hd hj (mem_erase.mp hk).1))

end
end Max.Hypotheses.PolyMax.Projective.Compact
