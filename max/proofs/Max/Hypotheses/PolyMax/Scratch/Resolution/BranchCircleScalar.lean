import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSystem

/-! # Linearization of the two scalar moment equations

At the exact circle the potential has no first-order response to
observer motion. The signed inverse-cube sum has radial rate 432.
All charge and position velocities refer to the same first label.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleScalar

open Electrostatics BranchCircleData BranchCircleApproach BranchCircleInverse
open BranchCircleEdit BranchCircleSystem Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def rate (k : ℕ) (v : Space) (d : Data 4) :=
  ∑ i, (d.2 i * (dist 0 (p i))^k - q 0 i *
    (k * (dist 0 (p i))^(k-1) * (⟪-p i,v-d.1 i⟫ / dist 0 (p i)))) /
      ((dist 0 (p i))^k)^2

theorem derivative (k : ℕ) (v : Space) (d : Data 4) :
    HasDerivAt (fun t : ℝ => scalar (reference+t • d) (t • v) k) (rate k v d) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  have off := (root 0).1 i
  have m := ((hasDerivAt_id' (0:ℝ)).smul_const v).fun_sub
    (((hasDerivAt_id' (0:ℝ)).smul_const (d.1 i)).const_add (p i))
  have g : HasDerivAt (fun t : ℝ => dist (t • v) (p i+t • d.1 i))
      (⟪-p i,v-d.1 i⟫ / dist 0 (p i)) 0 := by
    have h := m.norm_sq.sqrt (by
      simpa only [zero_smul,add_zero] using
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr off)))
    simp only [zero_smul,one_smul,add_zero,← dist_eq_norm,Real.sqrt_sq dist_nonneg,
      zero_sub] at h
    exact h.congr_deriv (by rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.sqrt_sq (norm_nonneg _),norm_neg,dist_zero_left])
  have c := ((hasDerivAt_id' (0:ℝ)).mul_const (d.2 i)).const_add (q 0 i)
  have h := c.fun_div (g.fun_pow k) (by
      simpa only [zero_smul,add_zero] using
        pow_ne_zero k (dist_ne_zero.mpr off))
  simpa only [one_mul,zero_smul,zero_mul,add_zero] using! h

set_option maxHeartbeats 800000 in
theorem values (w : Unknown) :
    rate 3 (observer w) (edit w.1) = 432*w.2.1 + w.1 1 - 3*w.1 0 ∧
    rate 1 (observer w) (edit w.1) = w.1 1 - w.1 0 := by
  rw [show edit w.1 = change w.1 from rfl,
    show observer w = w.2.1 • u + w.2.2 • axis from rfl]
  simp only [rate,distance]
  norm_num [Fin.sum_univ_four,r,q,change,p,u,e,axis,PiLp.inner_apply,
    Fin.sum_univ_three,PiLp.single_apply,Matrix.cons_val_two,Matrix.cons_val_three,
    show (0:Fin 3) ≠ 2 by decide,show (2:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 0 by decide]
  constructor <;> ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleScalar
