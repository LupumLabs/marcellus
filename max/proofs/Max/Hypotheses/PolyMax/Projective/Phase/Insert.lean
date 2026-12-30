import Max.Hypotheses.PolyMax.Projective.Phase.Support

/-! # Inserting a node for a prescribed real phase -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Phase

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Polynomial
open scoped Classical

variable {n a k : ℕ} {t c : Fin n → ℝ} {α x y b : ℝ} {Q : ℝ[X]}

def value (t c : Fin n → ℝ) (α : ℝ) (Q : ℝ[X]) (x : ℝ) :=
  (Q.eval x)^α * ∑ i, (c i / (Q.eval (t i))^α) / (x-t i)

def nodes (t : Fin n → ℝ) (x : ℝ) : Fin (n+1) → ℝ := Fin.cons x t

def coeffs (t c : Fin n → ℝ) (x b : ℝ) : Fin (n+1) → ℝ :=
  Fin.cons b (fun i => c i / (t i-x))

theorem nodes_injective (ht : Function.Injective t) (hx : ∀ i, x ≠ t i) :
    Function.Injective (nodes t x) := by
  intro i j eq
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact False.elim (hx _ (by simpa [nodes] using eq))
  · exact False.elim (hx _ (by simpa [nodes] using eq.symm))
  · exact congrArg Fin.succ (ht (by simpa [nodes] using eq))

theorem coeffs_nonzero (hx : ∀ i, x ≠ t i) (nc : ∃ j, c j ≠ 0) (b : ℝ) :
    ∃ j, coeffs t c x b j ≠ 0 := by
  obtain ⟨j,hj⟩ := nc
  refine ⟨j.succ,?_⟩
  rw [coeffs,Fin.cons_succ]
  exact div_ne_zero hj (sub_ne_zero.mpr (hx j).symm)

private def test (t c : Fin n → ℝ) (α : ℝ) (Q : ℝ[X]) (x b : ℝ) (k : ℕ) : ℝ :=
  ∑ i, coeffs t c x b i * nodes t x i ^ k / (Q.eval (nodes t x i))^α

private theorem step (hx : ∀ i, x ≠ t i) (c : Fin n → ℝ) (Q : ℝ[X]) (b α : ℝ) (k : ℕ) :
    test t c α Q x b (k+1) - x * test t c α Q x b k =
      ∑ i, c i * t i^k / (Q.eval (t i))^α := by
  unfold test
  rw [mul_sum,← sum_sub_distrib,Fin.sum_univ_succ]
  simp only [nodes,coeffs,Fin.cons_zero,Fin.cons_succ,pow_succ]
  have zero : b * (x^k*x) / (Q.eval x)^α - x*(b*x^k/(Q.eval x)^α) = 0 := by ring
  rw [zero,zero_add]
  refine sum_congr rfl fun i _ => ?_
  have ne := sub_ne_zero.mpr (hx i).symm
  field_simp

theorem insert_rows (hx : ∀ i, x ≠ t i)
    (h : Q ∈ rows t c α a k) (val : value t c α Q x = b) :
    Q ∈ rows (nodes t x) (coeffs t c x b) α a (k+1) := by
  obtain ⟨monic,size,pos,mom⟩ := h
  refine ⟨monic,size,pos,fun j hj => ?_⟩
  change test t c α Q x b j = 0
  induction j with
  | zero =>
    subst b
    rw [test,Fin.sum_univ_succ]
    simp only [nodes,coeffs,Fin.cons_zero,Fin.cons_succ,pow_zero,mul_one,value]
    rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (pos x) _).ne',
      ← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [← neg_sub (t i) x,div_neg]
    ring
  | succ j ih =>
    have eq := step hx c Q b α j
    rw [mom j (by omega),ih (by omega),mul_zero,sub_zero] at eq
    exact eq

theorem value_insert (hx : ∀ i, x ≠ t i) (hy : ∀ i, y ≠ t i) (yx : y ≠ x)
    (pos : ∀ v, 0 < Q.eval v) (val : value t c α Q x = b) :
    value (nodes t x) (coeffs t c x b) α Q y = value t c α Q y / (y-x) := by
  subst b
  rw [value,Fin.sum_univ_succ]
  simp only [nodes,coeffs,Fin.cons_zero,Fin.cons_succ,value]
  rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (pos x) _).ne',
    Finset.sum_div,← sum_add_distrib,mul_div_assoc]
  congr 1
  rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  have nx := sub_ne_zero.mpr (hx i)
  have ny := sub_ne_zero.mpr (hy i)
  have ns := sub_ne_zero.mpr (hx i).symm
  have nt := sub_ne_zero.mpr yx
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Projective.Moments.Phase
