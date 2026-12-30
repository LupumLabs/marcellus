import Max.Hypotheses.PolyMax.Conditioned.Barrier.Taylor

/-! # Separation and boundary estimates at a conditioned zero

The inverse-cube scale controls the local Taylor error. Any larger scale
admitted by the linear gain bound therefore gives both separation from
other zeros and a lower bound for the field on the boundary sphere.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space} {r : ℝ}

theorem slope_pos (active : ∃ j, q j ≠ 0) (off : ∀ j, x ≠ p j) :
    0 < slope p q x := by
  obtain ⟨i,nz⟩ := active
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨i,Finset.mem_univ _,div_pos (abs_pos.mpr nz) (pow_pos (dist_pos.mpr (off _)) _)⟩

theorem slope_le_amplitude (hr : 0 < r) (low : ∀ j, r ≤ dist x (p j)) :
    r * slope p q x ≤ amplitude p q x := by
  rw [slope, amplitude, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hd := hr.trans_le (low j)
  calc
    _ ≤ dist x (p j) * (|q j| / dist x (p j)^3) :=
      mul_le_mul_of_nonneg_right (low j) (by positivity)
    _ = _ := by field_simp

theorem Resolved.slopeResolved (h : Resolved p q L x) : SlopeResolved p q L x := by
  refine ⟨h.root,fun v => ?_⟩
  cases isEmpty_or_nonempty (Fin n) with
  | inl e => simp only [slope, Finset.univ_eq_empty, Finset.sum_empty, zero_mul]; positivity
  | inr e =>
    obtain ⟨i,_,min⟩ := Finset.exists_min_image Finset.univ (fun j => dist x (p j))
      Finset.univ_nonempty
    have hi := dist_pos.mpr (h.root.1 i)
    apply le_of_mul_le_mul_left _ hi
    rw [← mul_assoc, ← mul_assoc, mul_comm (dist x (p i)) ((2 : ℝ)^L)]
    exact (mul_le_mul_of_nonneg_right (slope_le_amplitude hi (fun j => min j (Finset.mem_univ _)))
      (norm_nonneg v)).trans (h.gain v i)

private theorem short (hr : 0 < r) (close : dist x y ≤ 2 * radius L r) :
    dist x y ≤ r/2 ∧ (2 : ℝ)^L * (512 * (dist x y / r)) ≤ 1/2 := by
  have le : (1 : ℝ) ≤ 2^L := one_le_pow₀ (by norm_num)
  rw [radius, pow_add] at close
  field_simp at close
  constructor
  · linarith [mul_le_mul_of_nonneg_left le (dist_nonneg (x := x) (y := y))]
  · field_simp
    linarith

private theorem compare (k : ℕ) (hr : 0 < r) (low : ∀ j, r ≤ dist x (p j))
    (near : dist x y ≤ r/2) :
    ∑ j, |q j| / dist y (p j)^k ≤ 2^k * ∑ j, |q j| / dist x (p j)^k := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hd : 0 < dist x (p j) := hr.trans_le (low j)
  have hu : dist x (p j) / 2 ≤ dist y (p j) := by linarith [low j, dist_triangle x y (p j)]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_left₀
    (by positivity) hu k)).trans ?_
  rw [div_pow, div_div_eq_mul_div]
  exact le_of_eq (by ring)

private theorem growth {A : ℝ} (h : Equilibrium p q x) (pos : 0 < A)
    (scale : r * slope p q x ≤ A)
    (gain : ∀ v : Space, A * ‖v‖ ≤ (2 : ℝ)^L * r * ‖fderiv ℝ (field p q) x v‖)
    (hr : 0 < r) (low : ∀ j, r ≤ dist x (p j)) (close : dist x y ≤ 2 * radius L r) :
    A * dist x y ≤ 2 * (2 : ℝ)^L * r * ‖field p q y‖ := by
  obtain ⟨near,small⟩ := short hr close
  have err := field_remainder (q := q) hr low near
  rw [h.2, sub_zero, norm_sub_rev] at err
  let d := fderiv ℝ (field p q) x (y - x)
  have bound : (2 : ℝ)^L * r * ‖d - field p q y‖ ≤ A * (1/2) * dist x y := by
    refine (mul_le_mul_of_nonneg_left err (by positivity : 0 ≤ (2 : ℝ)^L * r)).trans ?_
    calc
      _ = r * slope p q x * ((2 : ℝ)^L * (512 * (dist x y / r))) * dist x y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul scale small (by positivity) pos.le) dist_nonneg
  have main : A * dist x y ≤ (2 : ℝ)^L * r * (‖d - field p q y‖ + ‖field p q y‖) := by
    rw [dist_comm, dist_eq_norm]
    exact (gain (y - x)).trans
      (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) (by positivity))
  linarith

private theorem boundary {A B : ℝ} (h : Equilibrium p q x) (pos : 0 < A)
    (scale : r * slope p q x ≤ A)
    (gain : ∀ v : Space, A * ‖v‖ ≤ (2 : ℝ)^L * r * ‖fderiv ℝ (field p q) x v‖)
    (hr : 0 < r) (low : ∀ j, r ≤ dist x (p j))
    (edge : dist x y = radius L r) (le : B ≤ 8 * A) :
    B / (2 : ℝ)^(2*L+16) ≤ ‖field p q y‖ := by
  have close : dist x y ≤ 2 * radius L r := by linarith [radius_pos (L := L) hr]
  have bound := growth h pos scale gain hr low close
  rw [edge, radius, pow_add] at bound
  rw [pow_add, mul_comm 2 L, pow_mul]
  field_simp at bound ⊢
  linarith

private theorem SlopeResolved.scaled (h : SlopeResolved p q L x) (hr : 0 < r) (v : Space) :
    r * slope p q x * ‖v‖ ≤ (2 : ℝ)^L * r * ‖fderiv ℝ (field p q) x v‖ := by
  rw [mul_comm ((2 : ℝ)^L), mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.gain v) hr.le

/-- No second zero lies within twice the comparison radius. -/
theorem SlopeResolved.exclusion (h : SlopeResolved p q L x) (active : ∃ j, q j ≠ 0)
    (hit : ∃ j, dist x (p j) = r) (low : ∀ j, r ≤ dist x (p j))
    (close : dist x y ≤ 2 * radius L r) (eq : field p q y = 0) :
    y = x := by
  obtain ⟨i,hi⟩ := hit
  have hr : 0 < r := hi ▸ dist_pos.mpr (h.root.1 i)
  have pos := mul_pos hr (slope_pos active h.root.1)
  have bound := growth h.root pos le_rfl (h.scaled hr) hr low close
  rw [eq, norm_zero, mul_zero] at bound
  exact (dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right bound pos) dist_nonneg)).symm

/-- A slope-conditioned zero gives a lower bound in terms of the
inverse-cube scale measured at the boundary point. -/
theorem SlopeResolved.barrier (h : SlopeResolved p q L x) (active : ∃ j, q j ≠ 0)
    (hit : ∃ j, dist x (p j) = r) (low : ∀ j, r ≤ dist x (p j))
    (edge : dist x y = radius L r) :
    r * slope p q y / (2 : ℝ)^(2*L+16) ≤ ‖field p q y‖ := by
  obtain ⟨i,hi⟩ := hit
  have hr : 0 < r := hi ▸ dist_pos.mpr (h.root.1 i)
  have pos := mul_pos hr (slope_pos active h.root.1)
  apply boundary h.root pos le_rfl (h.scaled hr) hr low edge
  have near := (short (x := x) (y := y) (L := L) hr
    (by linarith [radius_pos (L := L) hr])).1
  rw [mul_left_comm (8 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hr.le
  simpa only [slope, show (2 : ℝ)^3 = 8 by norm_num] using compare (q := q) 3 hr low near

theorem Resolved.exclusion (h : Resolved p q L x) (active : ∃ j, q j ≠ 0)
    (hit : ∃ j, dist x (p j) = r) (low : ∀ j, r ≤ dist x (p j))
    (close : dist x y ≤ 2 * radius L r) (eq : field p q y = 0) :
    y = x :=
  h.slopeResolved.exclusion active hit low close eq

theorem Resolved.barrier (h : Resolved p q L x) (active : ∃ j, q j ≠ 0)
    (hit : ∃ j, dist x (p j) = r) (low : ∀ j, r ≤ dist x (p j))
    (edge : dist x y = radius L r) :
    amplitude p q y / (2 : ℝ)^(2*L+16) ≤ ‖field p q y‖ := by
  obtain ⟨i,hi⟩ := hit
  have hr : 0 < r := hi ▸ dist_pos.mpr (h.root.1 i)
  have pos := amplitude_pos active h.root.1
  have gain (v : Space) := h.gain v i
  simp only [hi] at gain
  apply boundary h.root pos (slope_le_amplitude hr low) gain hr low edge
  have near := (short (x := x) (y := y) (L := L) hr
    (by linarith [radius_pos (L := L) hr])).1
  refine (compare (q := q) 2 hr low near).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) pos.le

end
end Max.Hypotheses.PolyMax.Conditioned
