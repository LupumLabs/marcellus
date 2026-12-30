import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedOrders

/-! # Radial and operator payment with matching

The actual field includes every matched charge. The order −3 error
of inner transports and the order zero error of exterior transports
both carry the same distance factor. Thus small scale ratios never
multiply the price of a transport by an inverse ratio.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedDrift

open Electrostatics RaySignedPlan RaySignedCloud RaySignedOrders RayCrossover
open RayDipoleOrders (order)
open RaySplit (Layout)
set_option autoImplicit false
noncomputable section

variable {n l : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {T : Plan n l}
  {c x v : Space} {s : Finset (Fin n)} {e M : ℝ}

theorem radial (p : Fin n → Space) (q : Fin n → ℝ) (T : Plan n l)
    (x c : Space) (s : Finset (Fin n)) :
    RayPowers.radial order 3 (terms p q T x c s) =
    RayPowers.radial order 3 (RayDipoleOrders.terms p q x c s) +
      (-3:ℝ) • RaySignedCloud.value p T x (inner T s) := by
  simp [RayPowers.radial,Fin.sum_univ_four,RayDipoleOrders.order,terms,RayDipoleOrders.terms]
  module

theorem low (h : Layout p x c s) (b : Budget p q T x c s M)
    (ep : 0 ≤ e) (all : ∀ i, tail (dist x c) (dist c (p i)) ≤ e) :
    ‖fderiv ℝ (field p (add q T)) x (x-c) - RayPowers.radial order 3 (terms p q T x c s)‖ ≤
      144 * (e * (1024 * M)) := by
  have off (i) := dist_pos.mp (h.pos.trans_le (h.least i))
  have pos := (far_nonneg ..).trans b.outside
  rw [radial,RayDipoleOrders.radial,split_d off q T (x-c) (inner T s),add_sub_right_comm,
    add_sub_add_comm]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  have z := (outer h T all (v := x-c) (by rw [dist_eq_norm])).2
  linarith only [RayDipoleBounds.radial h b.base ep all,near_drift h T all,z,
    mul_le_mul_of_nonneg_left b.inside ep,mul_le_mul_of_nonneg_left b.outside ep,
    mul_nonneg ep pos]

theorem side (h : Layout p x c s) (b : Budget p q T x c s M)
    (ep : 0 ≤ e) (one : e ≤ 1) (all : ∀ i, tail (dist x c) (dist c (p i)) ≤ e)
    (small : ‖v‖ ≤ dist x c) : ‖fderiv ℝ (field p (add q T)) x v‖ ≤ 437 * M := by
  have off (i) := dist_pos.mp (h.pos.trans_le (h.least i))
  have pos := (far_nonneg ..).trans b.outside
  rw [split_d off q T v (inner T s)]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  linarith only [RayDipoleBounds.angular h b.base small,near_jac h T small,
    (outer h T all small).2,b.inside,mul_le_mul_of_nonneg_left b.outside ep,
    mul_le_mul_of_nonneg_right one pos]

theorem pay (h : Layout p x c s) (b : Budget p q T x c s M)
    (hf : ‖field p (add q T) x‖ ≤ M) (ep : 0 ≤ e)
    (all : ∀ i, tail (dist x c) (dist c (p i)) ≤ e)
    (cuts : ∀ i j, order i < order j →
      tail (dist x c) (RayPowers.cross order (envelope p q T c s) i j) ≤ e) :
    ∃ k : ℝ, ‖fderiv ℝ (field p (add q T)) x (x-c) - k • field p (add q T) x‖ ≤
      524288 * e * M := by
  obtain ⟨k,hk⟩ := RayPowers.residual (RaySignedOrders.nonneg p q T c s) h.pos ep cuts
    (show ∀ j, order j ≤ 4 by intro j; fin_cases j <;> decide)
    (RaySignedOrders.value h q T all) (cap h b hf all) (sum p q T x c s) (low h b ep all)
  norm_num only [Fintype.card_fin,Nat.cast_ofNat] at hk
  exact ⟨k,by linarith only [hk,mul_nonneg ep ((norm_nonneg _).trans hf)]⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedDrift
