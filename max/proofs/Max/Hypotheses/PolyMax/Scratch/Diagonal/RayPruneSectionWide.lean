import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionBearing

/-! # Uniform exterior control in one annular interval

The same prefix s and the same exterior derivative at c apply to
every admissible radius. The grade is the earlier unsigned exterior
inverse-cube sum with its original factor of 8192.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionWide

open RaySplit RayEuler RayPruneSectionRadii RayPruneSectionJet RayPruneSectionModel
open Finset

set_option autoImplicit false
noncomputable section

variable {n M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}
  {R : ℝ} {s : Finset (Fin n)}

def depth (M : ℕ) := (2:ℝ)^(M+31)

theorem big (M : ℕ) : 2 ≤ depth M := by
  unfold depth
  exact le_self_pow₀ (by norm_num) (by omega)

theorem pos (M : ℕ) : 0 < depth M := lt_of_lt_of_le (by norm_num) (big _)

structure Wide (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (s : Finset (Fin n))
    (M : ℕ) (R : ℝ) : Prop where
  rp : 0 < R
  inn : ∀ j ∈ s, 2*dist c (p j) ≤ R
  ext : ∀ j ∈ sᶜ, depth M * R ≤ dist c (p j)
  light : depth M * (load q s / R^3) ≤ grade p q c s

theorem outer (h : Wide p q c s M R) (i : Fin n) (hi : i ∈ sᶜ) :
    2*R ≤ dist c (p i) :=
  (mul_le_mul_of_nonneg_right (big M) h.rp.le).trans (h.ext i hi)

theorem split (h : Wide p q c s M R) (i : Fin n) : Split c R (p i) :=
  if hi : i ∈ s then Or.inl (h.inn i hi) else Or.inr (outer h i (mem_compl.mpr hi))

theorem budget (h : Wide p q c s M R) :
    depth M * (R * bill p q c R) ≤ 2 * grade p q c s := by
  rw [bill,← sum_add_sum_compl s,mul_add,mul_add,two_mul]
  apply add_le_add
  · refine le_trans ?_ h.light
    apply mul_le_mul_of_nonneg_left _ (pos M).le
    rw [RaySplit.load,mul_sum,sum_div]
    refine sum_le_sum fun j hj => ?_
    have rp := h.rp
    have le : dist c (p j) ≤ R := by linarith [h.inn j hj]
    rw [rate,near (h.inn j hj)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right le (pow_nonneg rp.le 5)) (abs_nonneg _)) rp.le).trans_eq
    field_simp
  rw [grade,mul_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have rp := h.rp
  have low := outer h j hj
  have dp : 0 < dist c (p j) := by linarith
  rw [rate,far rp low,mass]
  have le := mul_le_mul_of_nonneg_right (h.ext j hj) (abs_nonneg (q j))
  field_simp
  linarith only [le,mul_nonneg dp.le (abs_nonneg (q j))]

def base (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (s : Finset (Fin n)) :=
  ∑ i ∈ sᶜ, q i • jet c (p i) c

theorem centre (h : Wide p q c s M R) (v : Space) :
    depth M * ‖model p q c R v - base p q c s v‖ ≤ grade p q c s * ‖v‖ := by
  have rem : ∑ i ∈ sᶜ, q i • part c R (p i) = base p q c s := by
    refine sum_congr rfl fun i hi => ?_
    rw [part,if_neg (by linarith only [outer h i hi,h.rp])]
  rw [model,← sum_add_sum_compl s,rem,add_apply,add_sub_cancel_right]
  refine (mul_le_mul_of_nonneg_left ?_ (pos M).le).trans
    (le_trans (le_of_eq (mul_assoc _ _ _).symm) (mul_le_mul_of_nonneg_right h.light
      (norm_nonneg v)))
  rw [_root_.sum_apply,RaySplit.load,sum_div,sum_mul]
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun i hi => ?_
  rw [smul_apply,norm_smul,Real.norm_eq_abs,part,if_pos (h.inn i hi),
    isotropic,smul_apply,ContinuousLinearMap.id_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (pow_pos h.rp _))]
  exact le_of_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionWide
