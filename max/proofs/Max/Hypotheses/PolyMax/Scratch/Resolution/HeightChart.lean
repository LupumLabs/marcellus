import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightIncidence
import Max.Hypotheses.PolyMax.Height.Incidence

/-! # The signed incidence discriminant at average degree three

In the library chart a squared strength costs degree six and each of
its three site coordinates costs two. Thus the average degree is three.
The same polynomial handles every sign of every nonzero strength.
The coordinate weight and recovery estimates follow Height.Incidence.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightChart

open Height Incidence Finset MvPolynomial

set_option autoImplicit false
noncomputable section

def exponent (n : ℕ) := 4 + Nat.clog 2 n + 15 * n

def cost (n : ℕ) := HeightIncidence.coefficient (4*n) (10*n) (64*n^3) (exponent n)

theorem bound (n : ℕ) : HeightLayers.width (4*n) (10*n) ≤ 2 ^ exponent n := by
  rw [HeightLayers.width, exponent, pow_add, pow_add, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.le_pow_clog (by decide) _))
    (Nat.pow_le_pow_left (by decide) _)

variable {n : ℕ}

def allowance (s : Slot n) := s.2.elim 6 fun _ => 2

theorem average (n : ℕ) :
    ∑ s : Slot n, allowance s ≤ Fintype.card (Slot n) * 3 := by
  rw [card_slot, Fintype.sum_prod_type]
  simp [Fintype.sum_option, allowance, mul_comm]; omega

variable [NeZero n]

private theorem numerator_degree (s : Slot n) :
    (numerator s).totalDegree ≤ allowance s := by
  obtain ⟨i,_|k⟩ := s
  · exact (totalDegree_pow _ 3).trans
      ((Nat.mul_le_mul_left 3 (degree_Z i)).trans (by simp [allowance]))
  · have d : (X (0,some k) * w i).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X _).le (degree_w i))
    exact (totalDegree_sub _ _).trans (max_le d ((degree_v i k).trans (by simp [allowance])))

omit [NeZero n] in
private theorem denominator_degree (s : Slot n) :
    (denominator s).totalDegree ≤ allowance s := by
  obtain ⟨i,_|k⟩ := s
  · exact (totalDegree_pow _ 4).trans
      ((Nat.mul_le_mul_left 4 (degree_w i)).trans (by simp [allowance]))
  exact (degree_w _).trans (by simp [allowance])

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

omit [NeZero n] in
open Electrostatics in
theorem discriminant (hn : 2 ≤ n) :
    ∃ Q : Poly (Slot n), Q ≠ 0 ∧ Q.totalDegree ≤
      2 * (4*n * HeightLayers.width (4*n) (10*n)) ∧ Height.weight Q ≤ 2 ^ cost n ∧
      ∀ (p : Fin n → Space) (q r : Fin n → ℝ), (∀ j, q j ≠ 0) → (∀ j, |r j| = |q j|) →
        (∃ x, Equilibrium p r x ∧ ¬Nondegenerate p r x) → value Q (parameters p q) = 0 := by
  haveI : NeZero n := ⟨by omega⟩
  have pos (s : Slot n) : 0 < stride s := by obtain ⟨_,_|_⟩ := s <;> simp [stride]
  have le (s : Slot n) : stride s ≤ 2 := by obtain ⟨_,_|_⟩ := s <;> simp [stride]
  obtain ⟨Q, ne, deg, size, zero⟩ := HeightIncidence.relation numerator denominator
    (Hessian.poly n) stride pos le (by rw [card_slot]; omega) (by omega : 0 < 10*n)
    (e := exponent n) (by rw [card_slot]; exact bound n) allowance numerator_degree
    denominator_degree (average n) (numerator_weight hn) denominator_weight
    (Hessian.poly_ne hn) (Hessian.poly_degree hn) (Hessian.poly_weight hn)
  rw [card_slot] at deg size
  refine ⟨Q, ne, deg, size, ?_⟩
  rintro p q r nz eq ⟨x, hx, sing⟩
  have active (i) : r i ≠ 0 := abs_ne_zero.mp ((eq i).trans_ne (abs_ne_zero.mpr (nz i)))
  refine zero (source p r x) _ (Hessian.poly_zero hx sing source_w (source_v hx))
    (denominator_ne hx active) (fun s => ?_)
  rw [recover hx, same_powers p eq]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightChart
