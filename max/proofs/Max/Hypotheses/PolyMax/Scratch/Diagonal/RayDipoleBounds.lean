import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleInside

/-! # Angular and radial estimates with only signed monopole cost

The inner charges pay their signed sum and their absolute first moment.
The exterior pays the same linear scale as in RaySplit. The signed
exterior constant is unrestricted since the actual field and the other
three terms together bound it.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleBounds

open Electrostatics RayEuler RayCrossover RaySplit RayDipoleInside Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {s : Finset (Fin n)} {x c v : Space} {e M : ℝ}

theorem jac (h : Layout p x c s) (q : Fin n → ℝ) (v : Space) :
    fderiv ℝ (field p q) x v = slope p q x v s + slope p q x v sᶜ := by
  have off (j) := dist_pos.mp (h.pos.trans_le (h.least j))
  rw [RayDipoleInside.slope,RayDipoleInside.slope,sum_add_sum_compl,
    fderiv_field off,jacobian_apply]
  simp only [RayEuler.jac,Conditioned.WeakSite.derivative_apply,dist_eq_norm]

theorem compare (h : Layout p x c s) (q : Fin n → ℝ) (j : Fin n) (hj : j ∈ sᶜ) :
    mass (q j) x (p j) ≤ 8 * mass (q j) c (p j) := by
  have low := h.least j
  have d := h.far j hj
  exact RayMagnitudes.compare (q j) (dist_pos.mp (h.pos.trans_le low))
    (dist_pos.mp (by linarith [h.pos])) (by linarith [dist_triangle c x (p j),dist_comm x c])

theorem outer (h : Layout p x c s) (q : Fin n → ℝ) (small : ‖v‖ ≤ dist x c) :
    ‖slope p q x v sᶜ‖ ≤ dist x c * grade p q c s := by
  rw [RayDipoleInside.slope,grade,mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro j hj
  apply (norm_le (dist_pos.mp (h.pos.trans_le (h.least j))) (q j) v).trans
  have bound := mul_le_mul (compare h q j hj) small (norm_nonneg _)
    (mul_nonneg (by norm_num) (RayEuler.nonneg ..))
  linarith only [bound,mul_nonneg h.pos.le (RayEuler.nonneg (q j) c (p j))]

theorem change (h : Layout p x c s) (q : Fin n → ℝ) (ep : 0 ≤ e)
    (all : ∀ j, tail (dist x c) (dist c (p j)) ≤ e) :
    ‖slope p q x (x-c) sᶜ - outside p q x c s‖ ≤ e * (dist x c * grade p q c s) := by
  rw [RayDipoleInside.slope,outside,← sum_sub_distrib,grade,mul_sum,mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro j hj
  apply (far (q j) (dist_pos.mp (h.pos.trans_le (h.least j))) h.pos
    (h.far j hj) (all j)).trans
  linarith only [mul_le_mul_of_nonneg_left (compare h q j hj) (mul_nonneg ep h.pos.le)]

structure Budget (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space)
    (s : Finset (Fin n)) (M : ℝ) : Prop where
  total : |net q s| / dist x c ^ 2 ≤ M
  first : moment p q c s / dist x c ^ 3 ≤ M
  exterior : dist x c * grade p q c s ≤ M

theorem angular (h : Layout p x c s) (b : Budget p q x c s M) (small : ‖v‖ ≤ dist x c) :
    ‖fderiv ℝ (field p q) x v‖ ≤ 29 * M := by
  rw [jac h]
  apply (norm_add_le ..).trans
  linarith only [RayDipoleInside.angular h q small,outer h q small,b.total,b.first,b.exterior]

theorem radial (h : Layout p x c s) (b : Budget p q x c s M) (ep : 0 ≤ e)
    (all : ∀ j, tail (dist x c) (dist c (p j)) ≤ e) :
    ‖fderiv ℝ (field p q) x (x-c) - ((-2:ℝ) • mono q x c s +
      (-3:ℝ) • rest p q x c s + outside p q x c s)‖ ≤ 8193 * (e * M) := by
  rw [jac h,add_sub_add_comm]
  apply (norm_add_le ..).trans
  linarith only [drift h q all,change h q ep all,mul_le_mul_of_nonneg_left b.exterior ep,
    mul_le_mul_of_nonneg_left b.first ep]

theorem constant (h : Layout p x c s) (b : Budget p q x c s M)
    (hf : ‖field p q x‖ ≤ M) : ‖bias p q c s‖ ≤ 11 * M := by
  have eq : bias p q c s = field p q x -
      (mono q x c s + rest p q x c s + outside p q x c s) := by
    rw [rest,field_sum p q x c s]
    abel
  rw [eq]
  have v := value h q
  rw [mul_div_assoc] at v
  apply (norm_sub_le ..).trans
  linarith only [norm_add_le (mono q x c s + rest p q x c s) (outside p q x c s),
    norm_add_le (mono q x c s) (rest p q x c s),amount h.pos q s,v,
    (RaySplit.outer h q).1,b.total,b.first,b.exterior,hf]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleBounds
