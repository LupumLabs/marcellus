import Max.Hypotheses.PolyMax.Annulus.Path.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! # The exact sign average of a path weight

After fixing all remaining signs, summing over the first sign gives the
same answer for either sign of its neighbor. This removes one edge at a time.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Path

open Finset

set_option autoImplicit false

variable {n : ℕ}

private theorem pair (f : ℂ → ℝ) (x y : ℂ) (b : Bool) :
    f (x / ((if b then 1 else -1 : ℂ) * y)) +
    f (-x / ((if b then 1 else -1 : ℂ) * y)) = f (x / y) + f (-(x / y)) := by
  cases b <;> simp [div_neg, neg_div, add_comm]

private theorem product_step {M : Type} [CommMonoid M] (g : Fin (n+2) → Fin (n+2) → M) :
    (∏ i, g (src i) (dst i)) = g 0 1 * ∏ i : Fin n, g i.castSucc.succ i.succ.succ := by
  exact Fin.prod_univ_succ (fun i : Fin (n+1) => g i.castSucc i.succ)

/-- Any test on a directed ratio factors over the edge signs. The first
vertex sign is free when the path is nonempty. -/
theorem sum_edges (r : Fin n → ℂ) (f : ℂ → ℝ) :
    ∑ s, (∏ i, f (flip s r (src i) / flip s r (dst i))) =
      (2 : ℝ) ^ min n 1 * ∏ i, (f (r (src i) / r (dst i)) + f (-(r (src i) / r (dst i)))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      let g := fun i : Fin (n+1) => r i.succ
      have step (s : Fin (n+1) → Bool) :
          ∑ b : Bool, (∏ i, f (flip (Fin.cons b s) r (src i) / flip (Fin.cons b s) r (dst i))) =
            (f (r 0 / r 1) + f (-(r 0 / r 1))) *
              ∏ i, f (flip s g (src i) / flip s g (dst i)) := by
        have head (b : Bool) :
            (∏ i, f (flip (Fin.cons b s) r (src i) / flip (Fin.cons b s) r (dst i))) =
              f (((if b then 1 else -1 : ℂ) * r 0) / ((if s 0 then 1 else -1 : ℂ) * r 1)) *
                ∏ i, f (flip s g (src i) / flip s g (dst i)) := by
          rw [product_step (fun i j => f (flip (Fin.cons b s) r i / flip (Fin.cons b s) r j))]
          rfl
        simp only [Fintype.sum_bool, head, ← add_mul, Bool.false_eq_true, ↓reduceIte,
          one_mul, neg_mul, pair]
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+2) => Bool)),
        Fintype.sum_prod_type_right]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, step]
      rw [← mul_sum, ih g, product_step (fun i j => f (r i / r j) + f (-(r i / r j)))]
      rw [mul_left_comm, show min (n+1) 1 = min (n+2) 1 by omega]
      rfl

/-- Independent signs on a path produce the product of the edge averages. -/
theorem sum_weight (r : Fin n → ℂ) :
    ∑ s, ‖weight (flip s r)‖ ^ 2 =
      (2 : ℝ) ^ n * ∏ i, (1 + ‖r (src i) / r (dst i)‖ ^ 2) := by
  have h (z : ℂ) : ‖1+z‖^2 + ‖1 + -z‖^2 = 2 * (1 + ‖z‖^2) := by
    rw [← sub_eq_add_neg, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_add, Complex.normSq_sub, Complex.normSq_one]
    ring
  simp only [weight, norm_prod, ← prod_pow]
  rw [sum_edges r (fun z => ‖1 + z‖ ^ 2)]
  simp_rw [h]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_assoc,
    ← pow_add, show min n 1 + (n - 1) = n by omega]

end Max.Hypotheses.PolyMax.Annulus.Path
