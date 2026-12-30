import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceScore
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceChannel

/-! # Uniform determinant error with a signed transfer column

Scale the approximate and physical columns by the same true
normalization. The error bound needs no lower bound on the norm of
the signed dipole. Its available-time multiple is controlled by
the unsigned slope of the instantaneous configuration.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceAccuracy

open Electrostatics Conditioned Packing.Charts Resolution.SplitScale SignSpread EventModel EventTrial
open JointMixedSliceMap JointMixedSliceSpeed JointMixedJacobian JointMixedLinear JointMixedRegularTest

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {a b : Fin n → ℝ}
  {x : Space} {c : Chart Space} {P : Polynomial ℝ} {h ε : ℝ}

theorem entry (acc : Accurate P ε) (fine : 84*ε ≤ 1) (g : Domain p c x)
    (a : Fin n → ℝ) (i j : Axis) :
    |matrixAt c P p a x i j - J p a x i j| ≤ 336*ε * slope p a x := by
  have rel (z : ℝ) (lo : 1/8 ≤ z) (hi : z ≤ 12) :
      |(Real.sqrt z)^3 * P.eval z - 1| ≤ ε*12 :=
    (acc.error _ lo hi).trans (mul_le_mul_of_nonneg_left
      (by rw [abs_le]; constructor <;> linarith) acc.nonneg)
  have nw := accurate rel (by linarith [acc.nonneg]) g
  exact (entry_error g.away a nw i j).trans_eq (by ring)

theorem width (prec : 2^32*ε ≤ tol m) : 336*ε ≤ 1 ∧ 160*ε ≤ 1/2 := by
  have le : tol m ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  constructor <;> linarith

variable [NeZero n]

theorem column (acc : Accurate P ε) (g : Domain p c x)
    (hi : dist x c.center ≤ 2*gap p x) (hp : 0 < h)
    (cost : h * slope p b x ≤ slope p a x) :
    ‖h • vector c P p b x - h • field p b x‖ ≤ 160*ε * span p a b x h := by
  have gp := gap_pos g.away
  have ep := acc.nonneg
  have nn := slope_nonneg p b x
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  calc
    _ ≤ h * (80*ε * (dist x c.center * slope p b x)) :=
      mul_le_mul_of_nonneg_left (acc.vector g b) hp.le
    _ ≤ h * (80*ε * (2*gap p x * slope p b x)) := by gcongr
    _ = 160*ε * (gap p x * (h * slope p b x)) := by ring
    _ ≤ 160*ε * span p a b x h :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left cost gp.le).trans
        (le_max_left ..)) (by positivity)

theorem det (acc : Accurate P ε) (g : Domain p c x) (live : ∃ i, a i ≠ 0)
    (prec : 2^32*ε ≤ tol m) (hp : 0 < h) (cost : h * slope p b x ≤ slope p a x)
    (hi : dist x c.center ≤ 2*gap p x) (k : Axis) :
    let σ := slope p a x
    let H := span p a b x h
    |(replace k (matrixAt c P p a x) ((σ/H) • h • vector c P p b x)).det -
      (sectionAt p a b x k (speed p a b x h)).det| ≤ tol m / 4096 * σ^3 := by
  let σ := slope p a x
  let H := span p a b x h
  let V := h • field p b x
  let U := h • vector c P p b x
  let A := replace k (matrixAt c P p a x) ((σ/H) • U)
  let B := replace k (J p a x) ((σ/H) • V)
  have sp : 0 < σ := slope_pos live g.away
  have hp' : 0 < H := positive g.away live b h
  have ep := acc.nonneg
  have small := width prec
  have low (i j) : |B i j| ≤ 4 * σ := by
    by_cases e : j = k
    · subst j
      unfold B replace
      rw [Matrix.updateCol_self]
      apply (coord_le ..).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos sp hp')]
      have l : ‖V‖ ≤ H := le_max_right ..
      exact (mul_le_mul_of_nonneg_left l (div_pos sp hp').le).trans
        (by rw [div_mul_cancel₀ _ hp'.ne']; linarith)
    unfold B replace
    rw [Matrix.updateCol_ne e]
    exact JointMixedLinear.size g.away _ _ _
  have err (i j) : |A i j - B i j| ≤ 336*ε*σ := by
    by_cases e : j = k
    · subst j
      simp only [A,B,replace,Matrix.updateCol_self]
      apply (coord_le i ((σ/H) • U - (σ/H) • V)).trans
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos sp hp')]
      refine (mul_le_mul_of_nonneg_left (column acc g hi hp cost) (div_pos sp hp').le).trans ?_
      change σ/H * (160*ε * H) ≤ _
      rw [mul_left_comm,div_mul_cancel₀ _ hp'.ne']
      linarith only [mul_nonneg ep sp.le]
    simp only [A,B,replace,Matrix.updateCol_ne e]
    exact entry acc (by linarith) g a i j
  have high (i j) : |A i j| ≤ 8 * σ := by
    linarith only [(abs_sub_abs_le_abs_sub ..).trans (err i j),low i j,
      mul_le_mul_of_nonneg_right small.1 sp.le,sp]
  have bound := EventDet.lipschitz A B high (fun i j => (low i j).trans (by linarith)) err
  dsimp only
  rw [physical g.away,speed,mul_smul]
  refine bound.trans ?_
  change 18*(336*ε*σ)*(8*σ)^2 ≤ tol m/4096*σ^3
  linarith only [mul_le_mul_of_nonneg_right prec (pow_pos sp 3).le,
    mul_nonneg ep (pow_pos sp 3).le]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceAccuracy
