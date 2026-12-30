import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalForce

/-! # Smoothness of the global approximation away from the poles -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalSmooth

open Electrostatics Conditioned InvCube JointGlobalRadius JointGlobalScale
  JointGlobalForce Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space}

theorem distance (a x : Space) : ContDiffAt ℝ 2 (fun y => dist y a ^ 2) x := by
  simp only [dist_eq_norm]
  exact (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ

theorem weights (p : Fin n → Space) (x : Space) (i : Fin n) :
    ContDiffAt ℝ 2 (fun y => mass p y i) x := by
  unfold mass
  generalize univ.erase i = s
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact contDiffAt_const
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact ((distance _ _).pow _).mul ih

theorem denominator (p : Fin n → Space) (x : Space) : ContDiffAt ℝ 2 (total p) x :=
  ContDiffAt.sum fun i _ => weights p x i

theorem numerator (p : Fin n → Space) (x : Space) : ContDiffAt ℝ 2 (moment p) x :=
  ContDiffAt.sum fun i _ => (weights p x i).mul (distance _ _)

variable [NeZero n]

theorem radius (off : ∀ i, x ≠ p i) : ContDiffAt ℝ 2 (rad p) x :=
  ((numerator p x).div (denominator p x) (total_pos off).ne').sqrt
    (div_pos (moment_pos off) (total_pos off)).ne'

theorem scale (off : ∀ i, x ≠ p i) (i : Fin n) :
    ContDiffAt ℝ 2 (fun y => upper p y i) x := by
  have s : ContDiffAt ℝ 2 (fun y => offset p y i) x :=
    ContDiffAt.sum fun j _ => (weights p x j).mul contDiffAt_const
  exact (((denominator p x).mul (radius off)).add s).div (denominator p x) (total_pos off).ne'

theorem scalar (off : ∀ i, x ≠ p i) (i : Fin n) (D : ℕ) :
    ContDiffAt ℝ 2 (fun y => kernel p D y i) x := by
  have h := scale off i
  have hi := (upper_pos off i).ne'
  have a : ContDiffAt ℝ 2 (fun y => argument p y i) x :=
    contDiffAt_const.sub ((distance _ x).div (h.pow 2) (pow_ne_zero _ hi))
  exact (ContDiffAt.sum fun k _ => contDiffAt_const.mul
    (a.pow k)).div (h.pow 3) (pow_ne_zero _ hi)

theorem force (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (D : ℕ) :
    ContDiffAt ℝ 2 (approx p q D) x :=
  ContDiffAt.sum fun i _ => (contDiffAt_const.mul (scalar off i D)).smul
    (contDiffAt_id.sub contDiffAt_const)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalSmooth
