import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormFraction
import Mathlib.Algebra.MvPolynomial.Funext

/-! # A direction with nonzero leading coefficient

Fix the first coordinate at one and choose the other two so that the
given ternary form does not vanish. The corresponding linear shear
is an automorphism and preserves homogeneity and squarefreeness.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormShear

open MvPolynomial Finset BranchFormGaussian

set_option autoImplicit false
noncomputable section

abbrev Two := Fin 2 → ℝ
abbrev Three := Fin 3 → ℝ
abbrev Form := Poly (Fin 3)

variable {P : Form} {d : ℕ}

theorem scale (h : P.IsHomogeneous d) (x : Three) (t : ℝ) :
    eval (t • x) P = t^d * eval x P := by
  rw [eval_eq',eval_eq',mul_sum]
  apply sum_congr rfl
  intro s hs
  have deg : ∑ i, s i = d := by
    rw [← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.mp hs)
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,deg]
  ring

theorem pick (h : P.IsHomogeneous d) (nz : P ≠ 0) :
    ∃ a : Two, eval (Fin.cons 1 a) P ≠ 0 := by
  by_contra! all
  have eq : X 0 * P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul,eval_X,map_zero]
    by_cases z : x 0 = 0
    · rw [z,zero_mul]
    have cons : (x 0)⁻¹ • x = Fin.cons 1 (fun j => (x 0)⁻¹ * x j.succ) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [z]
    have zero := scale h x (x 0)⁻¹
    rw [cons,all] at zero
    rw [(mul_eq_zero.mp zero.symm).resolve_left (pow_ne_zero _ (inv_ne_zero z)),mul_zero]
  exact mul_ne_zero (X_ne_zero _) nz eq

def entries (a : Two) : Fin 3 → Form :=
  Fin.cons (X 0) fun j => X j.succ + C (a j) * X 0

def move (a : Two) : Form →ₐ[ℝ] Form := aeval (entries a)

theorem linear (a : Two) (i : Fin 3) : (entries a i).IsHomogeneous 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [entries] using (isHomogeneous_X (σ := Fin 3) ℝ 0)
  simp only [entries,Fin.cons_succ]
  exact (isHomogeneous_X ℝ _).add ((isHomogeneous_X ℝ _).C_mul _)

theorem homogeneous (a : Two) (h : P.IsHomogeneous d) : (move a P).IsHomogeneous d := by
  have u := h.aeval (entries a) (linear a)
  rw [one_mul] at u
  exact u

theorem undo (a : Two) (P : Form) : move (-a) (move a P) = P := by
  have eq : (move (-a)).comp (move a) = AlgHom.id ℝ Form := by
    refine algHom_ext fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [move,entries,algebraMap_eq]
  exact DFunLike.congr_fun eq P

theorem squarefree (a : Two) (h : Squarefree P) : Squarefree (move a P) := by
  intro U div
  have rev := map_dvd (move (-a)) div
  rw [undo,map_mul] at rev
  have unit := (h _ rev).map (move a)
  rwa [show move a (move (-a) U) = U by simpa using undo (-a) U] at unit

theorem plot (a b : Two) (P : Form) (t : ℝ) :
    eval (Fin.cons t b) (move a P) = eval (Fin.cons t (b + t • a)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [move,algebraMap_eq]
  | add P Q h k => rw [map_add,map_add,h,k,map_add]
  | mul_X P i h =>
    rw [map_mul,map_mul,h,map_mul]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [move,entries,mul_comm]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormShear
