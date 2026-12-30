import Max.Hypotheses.PolyMax.Challenge.Feasibility.Test
import Max.Hypotheses.PolyMax.Challenge.Feasibility.Physical
import Max.Hypotheses.PolyMax.Discrete.Basic

/-! # Evaluation of the polynomial residuals -/

namespace Max.Hypotheses.PolyMax.Challenge.Feasibility

open Electrostatics Height
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Each block is nonnegative and vanishes exactly on its stated condition. -/
def Checks {σ : Type} (z : σ → ℝ) (t : Term σ) (P : Prop) : Prop :=
  0 ≤ t.eval z ∧ (t.eval z = 0 ↔ P)

namespace Checks

variable {σ : Type} {z : σ → ℝ} {f g : Term σ} {P Q : Prop} {m : ℕ}

theorem add (a : Checks z f P) (b : Checks z g Q) : Checks z (f+g) (P ∧ Q) :=
  ⟨add_nonneg a.1 b.1,by rw [Term.eval_add,add_eq_zero_iff_of_nonneg a.1 b.1,a.2,b.2]⟩

theorem sum {r : Fin m → Term σ} {p : Fin m → Prop} (each : ∀ i, Checks z (r i) (p i)) :
    Checks z (Term.sum r) (∀ i, p i) := by
  rw [Checks,Term.eval_sum]
  have ok (i) (_ : i ∈ Finset.univ) := (each i).1
  refine ⟨Finset.sum_nonneg ok,?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg ok]
  simp only [Finset.mem_univ,forall_true_left,fun i => (each i).2]

theorem squares {r : Fin m → Term σ} {p : Fin m → Prop}
    (each : ∀ i, (r i).eval z = 0 ↔ p i) :
    Checks z (Feasibility.squares r) (∀ i, p i) := by
  apply sum
  intro i
  exact ⟨sq_nonneg _,by rw [Term.eval_pow,sq_eq_zero_iff,each]⟩

theorem vector {r : Fin 3 → Term σ} {v w : Space}
    (each : ∀ i, (r i).eval z = 0 ↔ v i = w i) :
    Checks z (Feasibility.squares r) (v = w) := by
  obtain ⟨nn,zero⟩ := squares each
  exact ⟨nn,zero.trans ⟨fun h => PiLp.ext h,fun e i => by rw [e]⟩⟩

end Checks

variable {n k : ℕ} (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ)
    (z : Slot n k → ℝ) (i : Fin k)

def point : Space := WithLp.toLp 2 fun c => z (loc i c)

def direction (a : Fin 3) : Space := WithLp.toLp 2 fun c => z (column i a c)

theorem distance_eval (j : Fin n) :
    (distance b i j).eval z = ‖point z i - latticeSite (b j)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [distance,diff,Term.eval_sum,Term.eval_pow,Term.eval_sub,Term.eval_var,
    Term.eval_lit,PiLp.sub_apply]
  rfl

theorem force_check :
    Checks z (squares (force p b i))
      (Quartic.force (fun j => (p j : ℝ)) (latticeSite ∘ b) (point z i)
        (fun j => z (radius i j)) = 0) := by
  apply Checks.vector
  intro c
  simp only [force,Term.eval_sum,Term.eval_mul,Term.eval_lit,Term.eval_pow,Term.eval_var,diff,
    Term.eval_sub,Quartic.force,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,
    smul_eq_mul,PiLp.sub_apply,Function.comp_apply]
  rfl

theorem radialColumn_eval (a : Fin 3) (j : Fin n) :
    (radialColumn b i a j).eval z =
      z (radius i j) * ‖point z i - latticeSite (b j)‖ ^ 2 * z (slope i a j) +
      z (radius i j) ^ 2 * ⟪point z i - latticeSite (b j), direction z i a⟫ := by
  simp only [radialColumn,Term.eval_sum,Term.eval_mul,Term.eval_add,Term.eval_pow,
    Term.eval_var,diff,Term.eval_sub,Term.eval_lit,distance_eval,PiLp.inner_apply,
    Real.inner_apply,PiLp.sub_apply]
  simp_rw [mul_comm (z (column i a _))]
  rfl

theorem forceColumn_check (a : Fin 3) :
    Checks z (squares (forceColumn p b i a))
      (Quartic.variation (fun j => (p j : ℝ)) (latticeSite ∘ b) (point z i)
        (fun j => z (radius i j)) (direction z i a) (fun j => z (slope i a j)) =
          EuclideanSpace.single a 1) := by
  apply Checks.vector
  intro c
  rw [forceColumn,Term.eval_sub,sub_eq_zero]
  simp only [Term.eval_sum,Term.eval_mul,Term.eval_add,Term.eval_pow,Term.eval_lit,
    Term.eval_var,Term.eval_one,Term.eval_zero,apply_ite (fun t => Term.eval t z),
    diff,Term.eval_sub,Quartic.variation,WithLp.ofLp_sum,Finset.sum_apply,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply,Function.comp_apply,PiLp.single_apply]
  rfl

theorem separate_eval (l : Fin k) :
    (separate i l).eval z = 0 ↔ (i ≠ l → z (gap i l) * ‖point z i - point z l‖^2 = 1) := by
  by_cases eq : i = l
  · simp [separate,eq]
  rw [separate,if_neg eq,Term.eval_sub,sub_eq_zero,EuclideanSpace.real_norm_sq_eq]
  simp only [Term.eval_sum,Term.eval_mul,Term.eval_pow,Term.eval_var,Term.eval_sub,
    Term.eval_one,PiLp.sub_apply,eq,ne_eq,not_false_eq_true,forall_true_left]
  rfl

end
end Max.Hypotheses.PolyMax.Challenge.Feasibility
