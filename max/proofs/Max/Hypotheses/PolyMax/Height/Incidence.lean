import Max.Hypotheses.PolyMax.Height.Dependence
import Max.Hypotheses.PolyMax.Height.Dependence.Simplex
import Max.Hypotheses.PolyMax.Height.Hessian
import Max.Hypotheses.PolyMax.Height.Incidence.Chart

/-! # An effective discriminant for singular Coulomb equilibria

A nonzero integer polynomial on the original positions and signed
strengths vanishes at every array with a singular equilibrium and no
zero charge. The construction requires no affine span assumption.
The logarithm of the degree is linear in the site count. The logarithm
of the bit size of its coefficient weight is at most quadratic.
-/

namespace Max.Hypotheses.PolyMax.Height

open Finset MvPolynomial

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

namespace Incidence

variable [NeZero n]

private theorem numerator_degree (s : Slot n) :
    (numerator s).totalDegree ≤ 6 := by
  obtain ⟨i,_|k⟩ := s
  · exact (totalDegree_pow _ 3).trans ((Nat.mul_le_mul_left 3 (degree_Z i)).trans (by omega))
  · have d : (X (0,some k) * w i).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X _).le (degree_w i))
    exact (totalDegree_sub _ _).trans (max_le (d.trans (by omega)) ((degree_v i k).trans (by omega)))

omit [NeZero n] in
private theorem denominator_degree (s : Slot n) :
    (denominator s).totalDegree ≤ 6 := by
  obtain ⟨i,_|k⟩ := s
  · exact (totalDegree_pow _ 4).trans ((Nat.mul_le_mul_left 4 (degree_w i)).trans (by omega))
  exact (degree_w _).trans (by omega)

private theorem numerator_weight (hn : 2 ≤ n) (s : Slot n) :
    weight (numerator s) ≤ 2^(64*n^3) := by
  have h : n ≤ 2^n := Nat.lt_two_pow_self.le
  have h' : n ≤ n^3 := Nat.le_self_pow (by decide) _
  obtain ⟨i,_|k⟩ := s
  · have small : weight (Z i) ≤ 2^(2+n*2) := by
      rw [pow_add,pow_mul]
      exact (weight_Z i).trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h _))
    refine (weight_pow_le _ 3).trans ((Nat.pow_le_pow_left small 3).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have small : weight (X (0,some k) * w i - v i k) ≤ 1 + n := by
      exact (weight_sub_le _ _).trans (Nat.add_le_add
        ((weight_mul_le _ _).trans (by simp [w])) (weight_v i k))
    exact small.trans ((show 1+n ≤ 2^n by have := @Nat.lt_two_pow_self n; omega).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))

omit [NeZero n] in
private theorem denominator_weight (s : Slot n) :
    weight (denominator s) ≤ 2^(64*n^3) := by
  refine le_trans (b := 1) ?_ (Nat.one_le_pow _ _ (by decide))
  obtain ⟨i,_|k⟩ := s
  · exact (weight_pow_le _ 4).trans (by simp [w])
  exact weight_w _

omit [NeZero n] in
private theorem same_powers (p : Fin n → Space) {q r : Fin n → ℝ}
    (eq : ∀ j, |r j| = |q j|) (s : Slot n) :
    parameters p r s ^ stride s = parameters p q s ^ stride s := by
  obtain ⟨i,_|k⟩ := s
  · change r i ^ 2 = q i ^ 2
    rw [← sq_abs,eq,sq_abs]
  rfl

end Incidence

open Incidence Electrostatics in
/-- One discriminant for all choices of signs. When every strength is
nonzero, its nonvanishing certifies regularity on every sheet. -/
theorem discriminant_all_small (hn : 2 ≤ n) :
    ∃ Q : Poly (Slot n), Q ≠ 0 ∧ Q.totalDegree ≤
      2 * (4*n * Dependence.Simplex.side (4*n) (10*n)) ∧
      weight Q ≤ 2^((64*n^3+8) * Dependence.Simplex.width (4*n) (10*n) ^ 2) ∧
      ∀ (p : Fin n → Space) (q r : Fin n → ℝ), (∀ j, q j ≠ 0) → (∀ j, |r j| = |q j|) →
        (∃ x, Equilibrium p r x ∧ ¬Nondegenerate p r x) → value Q (parameters p q) = 0 := by
  haveI : NeZero n := ⟨by omega⟩
  have pos (s : Slot n) : 0 < stride s := by obtain ⟨_,_|_⟩ := s <;> simp [stride]
  have le (s : Slot n) : stride s ≤ 2 := by obtain ⟨_,_|_⟩ := s <;> simp [stride]
  obtain ⟨Q,ne,deg,size,zero⟩ := Dependence.Simplex.dependence_small numerator denominator
    (Hessian.poly n) stride pos le (by rw [card_slot]; nlinarith) numerator_degree denominator_degree
    (numerator_weight hn) denominator_weight (Hessian.poly_ne hn)
    (Hessian.poly_degree hn) (Hessian.poly_weight hn)
  rw [card_slot] at deg size
  refine ⟨Q,ne,deg,size,?_⟩
  rintro p q r nz eq ⟨x,hx,sing⟩
  have active (i) : r i ≠ 0 := abs_ne_zero.mp ((eq i).trans_ne (abs_ne_zero.mpr (nz i)))
  refine zero (source p r x) _ (Hessian.poly_zero hx sing source_w (source_v hx))
    (denominator_ne hx active) (fun s => ?_)
  rw [recover hx,same_powers p eq]

open Electrostatics in
/-- The original coefficient estimate with the simplex degree bound. -/
theorem discriminant_all_sharp (hn : 2 ≤ n) :
    ∃ Q : Poly (Slot n), Q ≠ 0 ∧ Q.totalDegree ≤
      2 * (4*n * Dependence.Simplex.side (4*n) (10*n)) ∧
      weight Q ≤ 2^((64*n^3+8) * radius (4*n) (10*n) ^ 2) ∧
      ∀ (p : Fin n → Space) (q r : Fin n → ℝ), (∀ j, q j ≠ 0) → (∀ j, |r j| = |q j|) →
        (∃ x, Equilibrium p r x ∧ ¬Nondegenerate p r x) → value Q (parameters p q) = 0 := by
  obtain ⟨Q,ne,deg,w,eq⟩ := discriminant_all_small hn
  exact ⟨Q,ne,deg,w.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Dependence.Simplex.width_le ..) _))),eq⟩

open Electrostatics in
/-- The original radius bound follows from the smaller simplex degree. -/
theorem discriminant_all (hn : 2 ≤ n) :
    ∃ Q : Poly (Slot n), Q ≠ 0 ∧ Q.totalDegree ≤ 2 * radius (4*n) (10*n) ∧
      weight Q ≤ 2^((64*n^3+8) * radius (4*n) (10*n) ^ 2) ∧
      ∀ (p : Fin n → Space) (q r : Fin n → ℝ), (∀ j, q j ≠ 0) → (∀ j, |r j| = |q j|) →
        (∃ x, Equilibrium p r x ∧ ¬Nondegenerate p r x) → value Q (parameters p q) = 0 := by
  obtain ⟨Q,ne,deg,size,zero⟩ := discriminant_all_sharp hn
  exact ⟨Q,ne,deg.trans (Nat.mul_le_mul_left 2
    (Dependence.Simplex.degree_le (by omega) (by nlinarith))),size,zero⟩

open Electrostatics in
/-- A one-sided discriminant. Its zero set may have extra components. -/
theorem discriminant (hn : 2 ≤ n) :
    ∃ Q : Poly (Slot n), Q ≠ 0 ∧ Q.totalDegree ≤ 2 * radius (4*n) (10*n) ∧
      weight Q ≤ 2^((64*n^3+8) * radius (4*n) (10*n) ^ 2) ∧
      ∀ (p : Fin n → Space) (q : Fin n → ℝ), (∀ j, q j ≠ 0) →
        (∃ x, Equilibrium p q x ∧ ¬Nondegenerate p q x) → value Q (parameters p q) = 0 := by
  obtain ⟨Q,ne,deg,size,zero⟩ := discriminant_all hn
  exact ⟨Q,ne,deg,size,fun p q nz => zero p q q nz fun _ => rfl⟩

end
end Max.Hypotheses.PolyMax.Height
