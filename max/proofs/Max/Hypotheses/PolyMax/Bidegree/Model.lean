import Max.Hypotheses.PolyMax.Bidegree.Linear
import Mathlib.Algebra.Polynomial.Coeff

/-! # The two-block Bézout coefficient for products of affine forms

Choose one block in each equation. Picking a block with exponent a
costs a copies of the corresponding linear system. The coefficient
retains just the choices with the right number of rows in each block.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open Set Filter
open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {α β ι : Type}

open Polynomial

variable [Fintype α] [Fintype β]

def factor (d : Degree) : ℕ[X] := C d.1 * X + C d.2

def budget [Fintype ι] (d : ι → Degree) (r : ℕ) := (∏ i, factor (d i)).coeff r

def model (u : ℝ) (d : Degree) : Row α β :=
  ((xrow u).power d.1).times ((yrow u).power d.2)

@[simp] theorem model_d (u : ℝ) (d : Degree) : (model (α := α) (β := β) u d).d = d := by
  change d.1 • ((1,0) : Degree) + d.2 • ((0,1) : Degree) = d
  ext <;> simp

private theorem expand (u r : ℕ) (d : Degree) (p : ℕ[X]) :
    (X^u * (factor d * p)).coeff r =
      d.1 * (X^(u+1) * p).coeff r + d.2 * (X^u * p).coeff r := by
  have eq : X^u * (factor d * p) = C d.1 * (X^(u+1) * p) + C d.2 * (X^u * p) := by
    rw [factor,pow_succ,add_mul,mul_add]
    congr 1 <;> ac_rfl
  rw [eq,coeff_add,coeff_C_mul,coeff_C_mul]

private theorem split {t : ι → ℝ} (inj : Function.Injective t) (d : ι → Degree)
    (s u v : Finset ι) (S : Rows α β)
    (size : s.card + u.card + v.card = Fintype.card α + Fintype.card β)
    (fresh : ∀ i ∈ s, i ∉ u ∧ i ∉ v)
    (prod : ∀ i ∈ s, model (t i) (d i) ∈ S)
    (hx : ∀ i ∈ u, xrow (t i) ∈ S) (hy : ∀ i ∈ v, yrow (t i) ∈ S) :
    Reduces S ((X^u.card * ∏ i ∈ s, factor (d i)).coeff (Fintype.card α)) := by
  classical
  induction s using Finset.induction_on generalizing u v S with
  | empty =>
    simp only [Finset.card_empty,zero_add] at size
    rw [Finset.prod_empty,mul_one,coeff_X_pow]
    exact leaves inj size hx hy
  | @insert i s hi ih =>
    have now := fresh i (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem hi] at size
    have remaining (j) (hj : j ∈ s) {w : Finset ι} (h : j ∉ w) : j ∉ insert i w := by
      simp only [Finset.mem_insert,not_or]
      exact ⟨fun e => hi (e ▸ hj),h⟩
    have x := ih (insert i u) v (insert (xrow (t i)) S)
      (by rw [Finset.card_insert_of_notMem now.1]; omega)
      (fun j hj => ⟨remaining j hj (fresh j (Finset.mem_insert_of_mem hj)).1,
        (fresh j (Finset.mem_insert_of_mem hj)).2⟩)
      (fun j hj => mem_insert_of_mem _ (prod j (Finset.mem_insert_of_mem hj)))
      (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|h
        · exact mem_insert _ _
        exact mem_insert_of_mem _ (hx _ h))
      (fun j hj => mem_insert_of_mem _ (hy j hj))
    have y := ih u (insert i v) (insert (yrow (t i)) S)
      (by rw [Finset.card_insert_of_notMem now.2]; omega)
      (fun j hj => ⟨(fresh j (Finset.mem_insert_of_mem hj)).1,
        remaining j hj (fresh j (Finset.mem_insert_of_mem hj)).2⟩)
      (fun j hj => mem_insert_of_mem _ (prod j (Finset.mem_insert_of_mem hj)))
      (fun j hj => mem_insert_of_mem _ (hx j hj))
      (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|h
        · exact mem_insert _ _
        exact mem_insert_of_mem _ (hy _ h))
    rw [Finset.card_insert_of_notMem now.1] at x
    rw [Finset.prod_insert hi,expand]
    have h := (x.power (d i).1).times (y.power (d i).2)
    have hi := prod i (Finset.mem_insert_self _ _)
    unfold model at hi
    rw [insert_eq_of_mem hi] at h
    exact h

theorem model_reduces [Fintype ι] {t : ι → ℝ} (inj : Function.Injective t) (d : ι → Degree)
    (size : Fintype.card ι = Fintype.card α + Fintype.card β) :
    Reduces (range (fun i => model (α := α) (β := β) (t i) (d i)))
      (budget d (Fintype.card α)) := by
  simpa [budget] using split inj d Finset.univ ∅ ∅
    (range (fun i => model (α := α) (β := β) (t i) (d i))) (by simpa)
    (by simp) (fun i _ => mem_range_self i) (by simp) (by simp)

end
end Max.Hypotheses.PolyMax.Bidegree
