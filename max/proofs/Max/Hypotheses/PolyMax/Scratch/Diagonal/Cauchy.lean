import Max.Hypotheses.PolyMax.Scratch.Diagonal.Separation
import Max.Hypotheses.PolyMax.Scratch.Diagonal.Secant
import Mathlib.Algebra.Polynomial.Roots

/-! # The obstruction from one mixed denominator

On two samples of distinct positive radii the Cauchy matrix has full
rank. Passing to the physical secant slope can lose at most two ranks.
This rules out bounded exact separation of the individual scalar factors
on positive radii. It leaves room for cancellations in the determinant
or after multiplying by a joint factor.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Cauchy

open Finset Polynomial Separation
set_option autoImplicit false
noncomputable section

variable {J : Type*} [Fintype J] {r s : J → ℝ}

def table (r s : J → ℝ) := Matrix.of fun i j => 1/(r i + s j)

theorem kernel (hr : Function.Injective r) (hs : Function.Injective s)
    (off : ∀ i j, r i + s j ≠ 0) {f : J → ℝ} (hf : (table r s).mulVec f = 0) :
    f = 0 := by
  classical
  ext j
  letI : Nonempty J := ⟨j⟩
  let P := ∑ i, C (f i) * ∏ k ∈ univ.erase i, (X + C (s k))
  have zero : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hr
    · intro i
      have eq : P.eval (r i) = (table r s).mulVec f i * ∏ k, (r i + s k) := by
        simp only [P,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X,
          table,Matrix.mulVec,dotProduct,Matrix.of_apply,sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_prod_erase univ (fun l => r i + s l) (mem_univ k)]
        have h := off i k
        field_simp
      rw [eq,hf,Pi.zero_apply,zero_mul]
    apply lt_of_le_of_lt _ (Nat.sub_lt Fintype.card_pos (by decide : 0 < 1))
    refine natDegree_sum_le_of_forall_le univ _ fun i _ => ?_
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    simp [card_erase_of_mem]
  have hz : P.eval (-s j) = 0 := by rw [zero,eval_zero]
  simp only [P,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X] at hz
  rw [Finset.sum_eq_single j] at hz
  · refine (mul_eq_zero.mp hz).resolve_right (prod_ne_zero_iff.mpr fun i hi h => ?_)
    apply (mem_erase.mp hi).1
    exact hs (by linarith)
  · intro i _ ne
    rw [prod_eq_zero (mem_erase.mpr ⟨ne.symm,mem_univ j⟩) (by simp),mul_zero]
  simp

theorem rank (hr : Function.Injective r) (hs : Function.Injective s)
    (off : ∀ i j, r i + s j ≠ 0) :
    (table r s).rank = Fintype.card J := by
  classical
  apply Matrix.rank_of_isUnit
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g eq
  apply sub_eq_zero.mp
  apply kernel hr hs off
  rw [Matrix.mulVec_sub,eq,sub_self]

theorem cost {k : ℕ} (hr : Function.Injective r) (hs : Function.Injective s)
    (pos : ∀ i, 0 < r i) (pos' : ∀ j, 0 < s j)
    (h : Fits k (fun i j => 1/(r i + s j))) : Fintype.card J ≤ k := by
  rw [← rank hr hs fun i j => (add_pos (pos i) (pos' j)).ne']
  exact matrix h id id

theorem isolate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1/a + 1/b - 2 * a^2 * b^2 * Secant.slope a b = 1/(a+b) := by
  unfold Secant.slope
  field_simp
  ring

theorem slope_cost {k : ℕ} (hr : Function.Injective r) (hs : Function.Injective s)
    (pos : ∀ i, 0 < r i) (pos' : ∀ j, 0 < s j)
    (h : Fits k (fun i j => Secant.slope (r i) (s j))) : Fintype.card J ≤ 2+k := by
  apply cost hr hs pos pos'
  have a := add (left (fun i => 1/r i)) (right (fun j => 1/s j))
  have b := mul (simple (fun i => 2 * r i ^ 2) (fun j => s j ^ 2)) h
  rw [one_mul] at b
  exact Separation.change (sub a b) fun i j => isolate (pos i) (pos' j)

theorem unbounded (k : ℕ) :
    ¬ Fits k (fun (r s : Set.Ioi (0 : ℝ)) => Secant.slope r.val s.val) := by
  intro h
  let f (i : Fin (k+3)) : Set.Ioi (0 : ℝ) := ⟨i.val+1,by simp; positivity⟩
  have inj : Function.Injective (fun i => (f i).val) := by
    intro i j eq
    simp [f] at eq
    exact Fin.ext eq
  have le := slope_cost inj inj (fun i => (f i).property) (fun i => (f i).property)
    (precomp h f f)
  simp only [Fintype.card_fin] at le
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Cauchy
