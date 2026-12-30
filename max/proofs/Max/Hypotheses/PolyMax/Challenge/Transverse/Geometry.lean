import Max.Hypotheses.PolyMax.Challenge.Transverse.Target

/-! # Choosing a transverse site at one fixed scale

Use an old pole if its distance ratio is controlled. Otherwise either
of two fixed coordinate directions suffices to place a new pole. The
factor eight in the intervals leaves room in the factor 1024 of the
mass test even after varying the root and the site.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Transverse

open Electrostatics Record Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x b : Space}
    {i j : Fin n} {R : ℝ}

private theorem target_of_bounds {A : ℝ} (active : q j ≠ 0)
    (big : ∀ k, mass p q x k ≤ mass p q x j)
    (dx : 0 < ‖x-p j‖) (db : 0 < ‖x-b‖)
    (low : ‖x-b‖^3 < A * ‖x-p j‖^3)
    (high : A * ‖x-p j‖^3 < 1024 * ‖x-b‖^3)
    (ang : |⟪x-b,x-p j⟫| < (15/16 : ℝ)*‖x-b‖*‖x-p j‖) :
    Target p q x b (A * |q j|) j := by
  have pos := abs_pos.mpr active
  refine ⟨fun k => (big k).trans_lt ?_,?_,ang⟩
  · rw [mass,div_lt_div_iff₀ (pow_pos dx 3) (pow_pos db 3)]
    exact (mul_lt_mul_of_pos_left low pos).trans_eq (by ring)
  · rw [mass,← mul_div_assoc,div_lt_div_iff₀ (pow_pos db 3) (pow_pos dx 3)]
    exact lt_of_eq_of_lt (by ring : A * |q j| * ‖x-p j‖^3 = |q j| * (A * ‖x-p j‖^3))
      ((mul_lt_mul_of_pos_left high pos).trans_eq (by ring))

/-- The old pole need not be significant before splitting it. -/
theorem ratio_target (active : q j ≠ 0) (off : x ≠ p j)
    (big : ∀ k, mass p q x k ≤ mass p q x j)
    (pos : 0 < R) (lo : R * ‖x-p j‖ ≤ ‖x-p i‖) (hi : ‖x-p i‖ ≤ 8*R * ‖x-p j‖)
    (ang : |⟪axis p x j,x-p i⟫| < (15/16 : ℝ)*‖x-p i‖) :
    Target p q x (p i) (600 * R^3 * |q j|) j := by
  have dx := norm_pos_iff.mpr (sub_ne_zero.mpr off)
  have db := (mul_pos pos dx).trans_le lo
  have pow := pow_pos (mul_pos pos dx) 3
  refine target_of_bounds active big dx db ?_ ?_ ?_
  · refine (pow_le_pow_left₀ db.le hi 3).trans_lt ?_
    nlinarith only [pow]
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos pos dx).le lo 3) (by norm_num : (0:ℝ) ≤ 1024))
    nlinarith only [pow]
  · rw [axis,real_inner_smul_left,abs_mul,abs_inv,abs_of_pos dx,inv_mul_lt_iff₀ dx] at ang
    rw [real_inner_comm]
    exact ang.trans_eq (by ring)

theorem coordinate (v : Space) :
    ∃ k : Fin 2, |v k.castSucc| ≤ (3/4 : ℝ) * ‖v‖ := by
  by_contra! bad
  have sq (k : Fin 2) : ((3/4 : ℝ) * ‖v‖)^2 < (v k.castSucc)^2 := by
    rw [← sq_abs (v _)]
    exact pow_lt_pow_left₀ (bad k) (by positivity) (by decide)
  have sum := EuclideanSpace.real_norm_sq_eq v
  rw [Fin.sum_univ_three] at sum
  have s₀ : ((3/4 : ℝ) * ‖v‖)^2 < (v 0)^2 := sq 0
  have s₁ : ((3/4 : ℝ) * ‖v‖)^2 < (v 1)^2 := sq 1
  nlinarith only [s₀,s₁,sum,sq_nonneg (v 2),sq_nonneg ‖v‖]

def anchor (a : Space) (R : ℝ) (k : Fin 2) : Space :=
  a + (128 * R) • EuclideanSpace.single k.castSucc (1 : ℝ)

private theorem anchor_bounds (v : Space) (k : Fin 2) (pos : 0 < R)
    (lo : R ≤ ‖v‖) (hi : ‖v‖ ≤ 8*R) (small : |v k.castSucc| ≤ (3/4 : ℝ) * ‖v‖) :
    let u := v - (128 * R) • EuclideanSpace.single k.castSucc (1 : ℝ)
    120 * R ≤ ‖u‖ ∧ ‖u‖ ≤ 136 * R ∧ |⟪u,v⟫| < (15/16 : ℝ)*‖u‖*‖v‖ := by
  let w : Space := (128 * R) • EuclideanSpace.single k.castSucc (1 : ℝ)
  have size : ‖w‖ = 128 * R := by simp [w,norm_smul,abs_of_pos pos]
  have left : 120 * R ≤ ‖v-w‖ := by
    have rev := norm_sub_norm_le w v
    rw [norm_sub_rev] at rev
    linarith
  refine ⟨left, (norm_sub_le v w).trans (by linarith), ?_⟩
  have dv := pos.trans_le lo
  have proj : ⟪w,v⟫ = 128 * R * v k.castSucc := by
    simp [w,real_inner_smul_left,EuclideanSpace.inner_single_left]
  change |⟪v-w,v⟫| < _
  rw [inner_sub_left,real_inner_self_eq_norm_sq,proj]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos (by positivity : 0 < 128 * R)]
  calc
    _ ≤ 8*R*‖v‖ + 128*R*((3/4 : ℝ)*‖v‖) := by rw [sq]; gcongr
    _ < (15/16 : ℝ)*(120*R)*‖v‖ := by nlinarith only [mul_pos pos dv]
    _ ≤ (15/16 : ℝ)*‖v-w‖*‖v‖ := by gcongr

theorem radius_target (active : q j ≠ 0) (big : ∀ l, mass p q x l ≤ mass p q x j)
    (pos : 0 < R) (lo : R ≤ ‖x-p j‖) (hi : ‖x-p j‖ ≤ 8*R)
    {k : Fin 2} (small : |(x-p j) k.castSucc| ≤ (3/4 : ℝ)*‖x-p j‖) :
    Target p q x (anchor (p j) R k) (3000000 * |q j|) j := by
  obtain ⟨l,u,a⟩ := anchor_bounds _ k pos lo hi small
  rw [sub_sub] at l u a
  unfold anchor
  have dl := pos.trans_le lo
  have db := lt_of_lt_of_le (by positivity : 0 < 120*R) l
  refine target_of_bounds active big dl db ?_ ?_ a
  · refine (pow_le_pow_left₀ db.le u 3).trans_lt (lt_of_lt_of_le ?_
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le lo 3) (by norm_num : (0:ℝ) ≤ 3000000)))
    nlinarith only [pow_pos pos 3]
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dl.le hi 3)
      (by norm_num : (0:ℝ) ≤ 3000000)).trans_lt (lt_of_lt_of_le ?_
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 3) (by norm_num : (0:ℝ) ≤ 1024)))
    nlinarith only [pow_pos pos 3]

end
end Max.Hypotheses.PolyMax.Challenge.Transverse
