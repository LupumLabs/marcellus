import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormLower
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormWeight
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormTop

/-! # Exponential separation of harmonic ternary forms from repeated factors

A real homogeneous perturbation of a degree-d real harmonic form by
strictly less than 2^(−15d) of its coefficient sum remains squarefree
over the complex numbers. This is a distance in the ambient space of
real ternary forms. It does not bound any particular line discriminant
or imply that every binary restriction is squarefree.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormDistance

open MvPolynomial BranchFormGaussian BranchFormMass BranchFormComplex

set_option autoImplicit false
noncomputable section

variable {P R Q F : Poly (Fin 3)} {d r s : ℕ}

theorem upper (hp : P.IsHomogeneous d) (harm : Harmonic P)
    (hr : R.IsHomogeneous r) (hq : Q.IsHomogeneous s) (pos : 0 < r) (deg : 2*r+s = d) :
    avg ((R*Q)^2) ≤ 2^(r+s) * ((r+s).factorial:ℝ) * (size (R^2*Q-P) * size Q) := by
  have qr : Q.totalDegree < d := hq.totalDegree_le.trans_lt (by omega)
  have top : (R^2*Q).totalDegree ≤ d := by
    apply (totalDegree_mul ..).trans
    exact (Nat.add_le_add ((totalDegree_pow ..).trans
      (Nat.mul_le_mul_left _ hr.totalDegree_le)) hq.totalDegree_le).trans_eq deg
  have le : ((R^2*Q-P)*Q).totalDegree ≤ 2*(r+s) := by
    apply (totalDegree_mul ..).trans
    exact (Nat.add_le_add ((totalDegree_sub ..).trans (max_le top hp.totalDegree_le))
      hq.totalDegree_le).trans (by omega)
  rw [← BranchFormSquarefree.residual hp harm qr]
  exact (le_abs_self _).trans ((BranchFormWeight.cost le).trans
    (mul_le_mul_of_nonneg_left (mul ..) (by positivity)))

theorem repeated (hp : P.IsHomogeneous d) (harm : Harmonic P)
    (hr : R.IsHomogeneous r) (hq : Q.IsHomogeneous s) (pos : 0 < r) (deg : 2*r+s = d) :
    size (R^2*Q) ≤ 2^(15*(r+s)) * size (R^2*Q-P) := by
  have paid := (BranchFormLower.ternary hr hq).trans
    (mul_le_mul_of_nonneg_left (upper hp harm hr hq pos deg) (by positivity))
  have le : (size R * size Q)^2 ≤ 2^(15*(r+s)) * size (R^2*Q-P) * size Q := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (r+s).factorial by positivity)
    refine paid.trans_eq ?_
    rw [show 15*(r+s) = 14*(r+s)+(r+s) by omega,pow_add _ (14*(r+s))]
    ring
  by_cases eq : Q = 0
  · rw [eq,mul_zero,show size (0 : Poly (Fin 3)) = 0 by simp [size]]
    exact mul_nonneg (by positivity) (nonneg _)
  apply (mul _ _).trans
  conv_lhs => rw [sq]
  apply (mul_le_mul_of_nonneg_right (mul _ _) (nonneg Q)).trans
  apply le_of_mul_le_mul_right _ (positive eq)
  refine le_trans ?_ le
  exact le_of_eq (by ring)

theorem separation (hp : P.IsHomogeneous d) (harm : Harmonic P)
    (hf : F.IsHomogeneous d) (bad : ¬ Squarefree (widen F)) :
    size P ≤ 2^(15*d) * size (F-P) := by
  have b := sub F (F-P)
  rw [sub_sub_cancel] at b
  apply b.trans
  have z := nonneg (F-P)
  by_cases eq : F = 0
  · rw [show size F = 0 by simp [eq,size],zero_add]
    exact le_mul_of_one_le_left z (one_le_pow₀ (by norm_num))
  obtain ⟨R,Q,r,s,hr,hq,pos,deg,e⟩ := BranchFormTop.repeated hf eq bad
  have h := repeated hp harm hr hq pos deg
  rw [e] at h
  apply (add_le_add h le_rfl).trans
  rw [← add_one_mul]
  apply mul_le_mul_of_nonneg_right _ z
  calc
    _ ≤ 2^(15*(r+s)) + (2:ℝ)^(15*(r+s)) :=
      add_le_add le_rfl (one_le_pow₀ (by norm_num))
    _ = 2^(15*(r+s)+1) := by rw [pow_succ,mul_two]
    _ ≤ 2^(15*d) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem robust (hp : P.IsHomogeneous d) (harm : Harmonic P) (hf : F.IsHomogeneous d)
    (small : 2^(15*d) * size (F-P) < size P) :
    Squarefree (MvPolynomial.map Complex.ofRealHom F) :=
  Classical.byContradiction fun bad => small.not_ge (separation hp harm hf bad)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormDistance
