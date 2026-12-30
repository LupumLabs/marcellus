import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five

/-! # An injective angular map for a repeated dipole direction -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Primary

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def cosine (v X : Space) : ℝ := ⟪X,v⟫^2 / ‖X‖^2

def angular (v X : Space) : Space :=
  (‖X‖^2)⁻¹ • ((4 * ⟪X,v⟫) • v - (1 + cosine v X) • X)

private def P (u : ℝ) := u*(3-u)^2
private def Q (u : ℝ) := 1+10*u-7*u^2

private theorem ratio {u w : ℝ} (hu : 0 ≤ u) (u1 : u ≤ 1)
    (hw : 0 ≤ w) (w1 : w ≤ 1) (h : P u * Q w = P w * Q u) : u = w := by
  have h3 : 0 < 3-u-w := by linarith
  have h10 : 0 < 10-7*u := by linarith
  have eq : (u-w)*((3-u-w)^2+2*u*w+10*u^2*w+u*w^2*(10-7*u)) = 0 := by
    unfold P Q at h
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (by positivity))

variable {X Y v : Space}

private theorem bounds (hx : X ≠ 0) (hv : ‖v‖^2 = 1) :
    0 ≤ cosine v X ∧ cosine v X ≤ 1 := by
  refine ⟨by unfold cosine; positivity, (div_le_one (by positivity : 0 < ‖X‖^2)).mpr ?_⟩
  simpa only [sq_abs,mul_pow,hv,mul_one] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm X v) 2

private theorem along (hv : ‖v‖^2 = 1) (X : Space) :
    ⟪angular v X,v⟫ = (3-cosine v X)*⟪X,v⟫ / ‖X‖^2 := by
  simp only [angular,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,hv]
  ring

private theorem projection (hx : X ≠ 0) (hv : ‖v‖^2 = 1) :
    P (cosine v X) = ‖X‖^2 * ⟪angular v X,v⟫^2 := by
  rw [along hv]
  unfold P cosine
  field_simp

private theorem length (hx : X ≠ 0) (hv : ‖v‖^2 = 1) :
    Q (cosine v X) = ‖X‖^2 * ‖angular v X‖^2 := by
  rw [angular,norm_smul,mul_pow,norm_sub_sq_real,norm_smul,norm_smul,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm X v]
  simp only [Real.norm_eq_abs,mul_pow,sq_abs,hv]
  unfold Q cosine
  field_simp
  ring

/-- Equality determines first the squared angular coordinate, then
the radius and signed axial projection, and finally the point itself. -/
theorem angular_injective (hx : X ≠ 0) (hy : Y ≠ 0) (hv : ‖v‖^2 = 1)
    (eq : angular v X = angular v Y) : X = Y := by
  obtain ⟨a,b⟩ := bounds hx hv
  obtain ⟨c,d⟩ := bounds hy hv
  have h := ratio a b c d (by
    rw [projection hx hv,projection hy hv,length hx hv,length hy hv,eq]
    ring)
  have pos : 0 < Q (cosine v Y) := by
    unfold Q
    nlinarith
  have l := length hx hv
  rw [h,eq] at l
  have nz : 0 < ‖angular v Y‖^2 := pos_of_mul_pos_right (l ▸ pos) (sq_nonneg _)
  have same := mul_right_cancel₀ nz.ne' (l.symm.trans (length hy hv))
  have dot := congrArg (fun z => ⟪z,v⟫) eq
  change ⟪angular v X,v⟫ = ⟪angular v Y,v⟫ at dot
  rw [along hv,along hv,h,same] at dot
  have pr := mul_left_cancel₀ (show 3-cosine v Y ≠ 0 by linarith)
    ((div_left_inj' (by positivity : ‖Y‖^2 ≠ 0)).mp dot)
  rw [angular,angular,h,pr,same] at eq
  have er := smul_right_injective Space (show (‖Y‖^2)⁻¹ ≠ 0 by positivity) eq
  exact smul_right_injective Space (show 1+cosine v Y ≠ 0 by positivity) (sub_right_inj.mp er)

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Primary
