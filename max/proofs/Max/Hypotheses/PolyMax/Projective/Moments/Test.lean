import Max.Hypotheses.PolyMax.Projective.Moments.Coordinates
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Testing the moments against polynomial and partial-fraction rows -/

namespace Max.Hypotheses.PolyMax.Projective.Moments

open Finset Polynomial
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {a n : ℕ} {Q : ℝ[X]} {x α : ℝ} {z : ℂ} {y : Fin a → ℂ}
  {t c : Fin (n+1) → ℝ}

/-- The full first 2a moment equations at real nodes. -/
def Vanish (t c : Fin (n+1) → ℝ) (α : ℝ) (Q : ℝ[X]) (a : ℕ) : Prop :=
  ∀ k : ℕ, k < 2*a → ∑ j, c j * t j ^ k / (Q.eval (t j)) ^ α = 0

theorem test_poly {k : ℕ}
    (mom : ∀ m < k, ∑ j, c j * t j ^ m / (Q.eval (t j)) ^ α = 0)
    {P : ℂ[X]} (small : P.natDegree < k) :
    ∑ j, (↑(c j / (Q.eval (t j)) ^ α) : ℂ) * P.eval (t j : ℂ) = 0 := by
  simp_rw [eval_eq_sum_range (p := P),mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  have eq := congrArg Complex.ofReal (mom k (by have := mem_range.mp hk; omega))
  rw [Complex.ofReal_sum,Complex.ofReal_zero] at eq
  calc
    _ = P.coeff k * ∑ j, (↑(c j * t j ^ k / (Q.eval (t j)) ^ α) : ℂ) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      push_cast
      ring
    _ = 0 := by rw [eq,mul_zero]

theorem Vanish.poly (mom : Vanish t c α Q a) {P : ℂ[X]} (small : P.natDegree < 2*a) :
    ∑ j, (↑(c j / (Q.eval (t j)) ^ α) : ℂ) * P.eval (t j : ℂ) = 0 :=
  test_poly mom small

/-- Removing one copy of Q from the exponent leaves exactly the weights
of the ordered system up to a common scale. -/
theorem weights_at_nodes (hq : Q.map Complex.ofRealHom = reconstruct x y)
    (ne : ∀ i, y i ≠ 0) (px : 0 < Q.eval x) (α : ℝ)
    (t c : Fin (n+1) → ℝ) (j : Fin (n+1)) (pj : 0 < Q.eval (t j)) :
    weights (fun h => t h - x) c (fun _ => 2*(α-1)) y j =
    (Q.eval x) ^ (α-1) * (c j / (Q.eval (t j)) ^ α) * Q.eval (t j) := by
  have sc : (∏ i, ‖form (t j-x) (y i)‖^2) = Q.eval (t j) / Q.eval x :=
    (eq_div_iff px.ne').mpr (eval_scale_of_ne hq ne _).symm
  simp only [weights,factor,show -(2*(α-1))/2 = -(α-1) by ring]
  rw [Real.finsetProd_rpow _ _ (fun _ _ => sq_nonneg _),sc,
    Real.rpow_neg (div_nonneg pj.le px.le),
    Real.div_rpow pj.le px.le,Real.rpow_sub_one pj.ne']
  field_simp [(Real.rpow_pos_of_pos px (α-1)).ne',pj.ne',
    (Real.rpow_pos_of_pos pj α).ne']

theorem weights_eq (hq : Q.map Complex.ofRealHom = reconstruct x y)
    (upper : ∀ i, 0 < (y i).im) (pos : ∀ v, 0 < Q.eval v) (α : ℝ)
    (t c : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    weights (fun h => t h - x) c (fun _ => 2*(α-1)) y j =
    (Q.eval x) ^ (α-1) * (c j / (Q.eval (t j)) ^ α) * Q.eval (t j) :=
  weights_at_nodes hq (fun i => coordinate_ne (upper i)) (pos x) α t c j (pos (t j))

/-- Any pole of multiplicity k in Q permits tests of degree below k
over the corresponding k-th power of the normalized form. -/
theorem Vanish.test (mom : Vanish t c α Q a) (size : Q.natDegree = 2*a)
    (pos : ∀ v, 0 < Q.eval v) (hq : Q.map Complex.ofRealHom = reconstruct x y)
    (upper : ∀ i, 0 < (y i).im) (hz : 0 < z.im)
    {k : ℕ} (power : (X - C (root x z)) ^ k ∣ Q.map Complex.ofRealHom)
    {P : ℂ[X]} (small : P.natDegree < k) :
    ∑ j, (weights (fun h => t h - x) c (fun _ => 2*(α-1)) y j : ℂ) *
      P.eval (t j : ℂ) / form (t j - x) z ^ k = 0 := by
  obtain ⟨A,hA⟩ := power
  have nz : Q ≠ 0 := by
    rintro rfl
    simpa using pos 0
  have prod_ne := map_ne_zero (f := Complex.ofRealHom) nz
  rw [hA,mul_ne_zero_iff] at prod_ne
  have deg : k + A.natDegree = 2*a := by
    have eq : (Q.map Complex.ofRealHom).natDegree = 2*a := (natDegree_map _).trans size
    rwa [hA,natDegree_mul prod_ne.1 prod_ne.2,natDegree_pow,natDegree_X_sub_C,mul_one] at eq
  have vanish := mom.poly (P := A*P) (natDegree_mul_le.trans_lt (by omega))
  calc
    _ = ((↑((Q.eval x) ^ (α-1)) : ℂ) * (z⁻¹)^k) *
        ∑ j, (↑(c j / (Q.eval (t j)) ^ α) : ℂ) * (A*P).eval (t j : ℂ) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have ev := eval_map_apply (p := Q) Complex.ofRealHom (t j)
      rw [hA,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at ev
      change ((t j : ℂ) - root x z)^k * A.eval (t j : ℂ) = ↑(Q.eval (t j)) at ev
      rw [weights_eq hq upper pos,Complex.ofReal_mul,Complex.ofReal_mul,← ev,
        ← form_mul_inv (coordinate_ne hz) x (t j),mul_pow,eval_mul]
      field_simp [form_ne hz (t j - x)]
    _ = 0 := by rw [vanish,mul_zero]

end
end Max.Hypotheses.PolyMax.Projective.Moments
