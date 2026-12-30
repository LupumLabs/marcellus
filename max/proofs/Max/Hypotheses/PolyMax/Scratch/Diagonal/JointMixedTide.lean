import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedJacobian

/-! # Quadratic error for a single Coulomb Jacobian

Separate the inverse fifth power from the quadratic tidal tensor.
The error is measured with the old inverse-cube weight. No direction
or sign of the source is restricted.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTide

open Electrostatics SignSpread EventModel
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

theorem radial {u t : ℝ} (small : t ≤ 1/2) (close : |u - 1| ≤ t) :
    |1/u^5 - 1| ≤ 1024*t ∧ |1/u^5 - 1 + (5/2)*(u^2 - 1 - t^2)| ≤ 8192*t^2 := by
  have hl : 1/2 ≤ u := by linarith [(abs_le.mp close).1]
  have hu : u ≤ 2 := by linarith [(abs_le.mp close).2]
  have pos : 0 < u := by linarith
  have lo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hl 5
  have h₂ := pow_le_pow_left₀ pos.le hu 2
  have h₃ := pow_le_pow_left₀ pos.le hu 3
  have h₄ := pow_le_pow_left₀ pos.le hu 4
  have h₅ := pow_le_pow_left₀ pos.le hu 5
  constructor
  · have id : 1/u^5 - 1 = -(u - 1) * ((u^4+u^3+u^2+u+1)/u^5) := by
      field_simp
      ring
    rw [id,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < (u^4+u^3+u^2+u+1)/u^5),mul_comm]
    exact mul_le_mul ((div_le_iff₀ (by positivity)).mpr (by linarith)) close
      (abs_nonneg _) (by norm_num)
  · let B := (5*u^5+10*u^4+8*u^3+6*u^2+4*u+2)/(2*u^5)
    have hb : 0 < B := by unfold B; positivity
    have le : B ≤ 6688 := by
      unfold B
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    have id : 1/u^5 - 1 + (5/2)*(u^2 - 1 - t^2) =
        B * (u - 1)^2 - (5/2)*t^2 := by
      unfold B
      field_simp
      ring
    have sq : (u-1)^2 ≤ t^2 := sq_le_sq.mpr (close.trans (le_abs_self _))
    rw [id]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ B * (u - 1)^2),
      abs_of_nonneg (by positivity : 0 ≤ (5/2)*t^2)]
    linarith [mul_le_mul le sq (sq_nonneg _) (by norm_num),sq_nonneg t]

def variation (x a v : Space) (i j : Axis) :=
  2 * ⟪x-a,v⟫ * (if i = j then 1 else 0) -
    3 * ((x-a) i * v j + v i * (x-a) j)

theorem squared (x y a : Space) :
    dist y a ^ 2 = dist x a ^ 2 + 2 * ⟪x-a,y-x⟫ + dist x y ^ 2 := by
  have sq := norm_add_sq_real (x-a) (y-x)
  rw [show x-a + (y-x) = y-a by abel,← dist_eq_norm,← dist_eq_norm,
      ← dist_eq_norm,dist_comm y x] at sq
  linarith only [sq]

theorem tidal_remainder (x y a : Space) (i j : Axis) :
    |tidal y a i j - tidal x a i j - variation x a (y-x) i j| ≤ 4 * dist x y^2 := by
  have eq : tidal y a i j - tidal x a i j - variation x a (y-x) i j =
      tidal y x i j := by
    unfold tidal variation r2
    rw [squared x y a,dist_comm y x,show y-a = (x-a)+(y-x) by abel]
    simp only [PiLp.add_apply]
    ring
  rw [eq,dist_comm x y]
  exact EventBounds.tide ..

theorem linear_bound (x y a : Space) (i j : Axis) :
    |variation x a (y-x) i j| ≤ 8 * dist x a * dist x y := by
  have k : |(if i = j then 1 else 0 : ℝ)| ≤ 1 := by split <;> norm_num
  have dot : |⟪x-a,y-x⟫| ≤ dist x a * dist x y := by
    simpa only [dist_eq_norm,norm_sub_rev y x] using abs_real_inner_le_norm (x-a) (y-x)
  have co (l) : |(y-x) l| ≤ dist x y := (EventBounds.coord y x l).trans_eq (dist_comm _ _)
  unfold variation
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<3)]
  calc
    _ ≤ 2 * (dist x a * dist x y) * 1 +
        3 * (dist x a * dist x y + dist x y * dist x a) := by
      refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left dot (by norm_num))
        k (abs_nonneg _) (by positivity)) ?_
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (EventBounds.coord ..) (co _) (abs_nonneg _) dist_nonneg)
        (mul_le_mul (co _) (EventBounds.coord ..) (abs_nonneg _) dist_nonneg)
    _ = _ := by ring

theorem variation_bound (x y a : Space) (i j : Axis) (h : dist x y ≤ dist x a / 2) :
    |tidal y a i j - tidal x a i j| ≤ 10 * dist x a * dist x y := by
  have b := (abs_sub_abs_le_abs_sub _ _).trans (tidal_remainder x y a i j)
  linarith only [b,linear_bound x y a i j,mul_le_mul_of_nonneg_right h (dist_nonneg (x := x) (y := y))]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTide
