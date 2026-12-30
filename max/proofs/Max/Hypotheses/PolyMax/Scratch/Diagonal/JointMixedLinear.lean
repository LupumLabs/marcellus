import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTideStep

/-! # Spatial changes in the Coulomb Jacobian at the unsigned slope scale -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedLinear

open Electrostatics Conditioned SignSpread EventModel JointMixedTideStep JointMixedJacobian

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q b : Fin n → ℝ} {x y : Space} {g ρ u : ℝ}

def J (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) := estimate p q x (exactInput p x)

def DJ (p : Fin n → Space) (q : Fin n → ℝ) (x v : Space) : Mat :=
  Matrix.of fun i j => ∑ k, jet x (p k) v (q k) i j

theorem entry (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i j : Axis) :
    J p q x i j = ∑ k, term x (p k) (q k) i j := rfl

theorem size (off : ∀ k, x ≠ p k) (q : Fin n → ℝ) (i j : Axis) :
    |J p q x i j| ≤ 4 * slope p q x := by
  rw [entry,Conditioned.slope,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
  have hd := dist_pos.mpr (off k)
  rw [term,abs_mul,abs_mul,abs_inv,abs_of_pos (pow_pos hd 5)]
  refine (mul_le_mul_of_nonneg_left (EventBounds.tide x (p k) i j) (by positivity)).trans_eq ?_
  field_simp

theorem affine (p : Fin n → Space) (q b : Fin n → ℝ) (y : Space) (u : ℝ) (i j : Axis) :
    J p (q + u • b) y i j = J p q y i j + u * J p b y i j := by
  rw [entry,entry,entry,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [term,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem slope_nonneg (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : 0 ≤ slope p q x := by
  unfold Conditioned.slope
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem slope_affine (p : Fin n → Space) (q b : Fin n → ℝ) (y : Space) (u : ℝ) :
    slope p (q + u • b) y ≤ slope p q y + |u| * slope p b y := by
  simp only [Conditioned.slope,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_div_assoc,← add_div,← abs_mul]
  exact div_le_div_of_nonneg_right (abs_add_le ..) (by positivity)

structure Step (p : Fin n → Space) (q b : Fin n → ℝ) (x y : Space) (g ρ u : ℝ) : Prop where
  gap : 0 < g
  low : ∀ k, g ≤ dist x (p k)
  nonneg : 0 ≤ ρ
  half : ρ ≤ 1/2
  motion : dist x y ≤ ρ*g
  transfer : |u| * slope p b x ≤ ρ * slope p q x

namespace Step

variable (h : Step p q b x y g ρ u)
include h

theorem off : ∀ k, x ≠ p k := fun k => dist_pos.mp (h.gap.trans_le (h.low k))

theorem close : dist x y ≤ g/2 :=
  h.motion.trans ((mul_le_mul_of_nonneg_right h.half h.gap.le).trans_eq (by ring))

theorem away (k : Fin n) : dist x (p k)/2 ≤ dist y (p k) := by
  linarith [h.close,h.low k,dist_triangle x y (p k)]

theorem clear : ∀ k, y ≠ p k := fun k =>
  dist_pos.mp ((half_pos (h.gap.trans_le (h.low k))).trans_le (h.away k))

theorem nearby (a : Fin n → ℝ) : slope p a y ≤ 8 * slope p a x := by
  rw [Conditioned.slope,Conditioned.slope,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hd := h.gap.trans_le (h.low k)
  calc
    _ ≤ |a k| / (dist x (p k) / 2)^3 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (pow_le_pow_left₀ (by positivity) (h.away k) _)
    _ = _ := by field_simp; norm_num

theorem moving : slope p (q + u • b) y ≤ 12 * slope p q x := by
  apply (slope_affine ..).trans
  linarith only [h.nearby q,mul_le_mul_of_nonneg_left (h.nearby b) (abs_nonneg u),
    h.transfer,mul_le_mul_of_nonneg_right h.half (slope_nonneg p q x)]

theorem spatial (a : Fin n → ℝ) (i j : Axis) :
    |J p a y i j - J p a x i j| ≤ 8192 * slope p a x * ρ ∧
    |J p a y i j - J p a x i j - DJ p a x (y-x) i j| ≤ 65536 * slope p a x * ρ^2 := by
  have one (k) := single x y (p k) (a k) i j (h.gap.trans_le (h.low k))
    (by linarith only [h.close,h.low k])
  have le (k) : dist x y / dist x (p k) ≤ ρ :=
    (div_le_iff₀ (h.gap.trans_le (h.low k))).mpr (h.motion.trans
      (mul_le_mul_of_nonneg_left (h.low k) h.nonneg))
  simp only [entry,DJ,Matrix.of_apply,← Finset.sum_sub_distrib,Conditioned.slope,
    Finset.mul_sum,Finset.sum_mul]
  constructor
  · refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (one k).1.trans ?_
    calc
      _ ≤ |a k|/dist x (p k)^3 * (8192 * ρ) := by gcongr; exact le k
      _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (one k).2.trans ?_
  calc
    _ ≤ |a k|/dist x (p k)^3 * (65536 * ρ^2) := by gcongr; exact le k
    _ = _ := by ring

theorem change (i j : Axis) :
    |J p (q + u • b) y i j - J p q x i j| ≤ 16384 * slope p q x * ρ := by
  rw [affine,add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have up := (size h.clear b i j).trans (mul_le_mul_of_nonneg_left (h.nearby b) (by norm_num))
  linarith only [(h.spatial q i j).1,mul_le_mul_of_nonneg_left up (abs_nonneg u),
    h.transfer,mul_nonneg h.nonneg (slope_nonneg p q x)]

theorem quadratic (i j : Axis) :
    |J p (q + u • b) y i j - J p q x i j - (DJ p q x (y-x) + u • J p b x) i j| ≤
      131072 * slope p q x * ρ^2 := by
  rw [affine,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    show J p q y i j + u * J p b y i j - J p q x i j -
        (DJ p q x (y-x) i j + u * J p b x i j) =
      (J p q y i j - J p q x i j - DJ p q x (y-x) i j) +
        u * (J p b y i j - J p b x i j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith only [(h.spatial q i j).2,mul_le_mul_of_nonneg_left (h.spatial b i j).1 (abs_nonneg u),
    mul_le_mul_of_nonneg_right h.transfer h.nonneg,mul_nonneg (slope_nonneg p q x) (sq_nonneg ρ)]

end Step

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedLinear
