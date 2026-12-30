import Max.Hypotheses.PolyMax.Challenge.Strengths
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Pencil
import Mathlib.Algebra.Polynomial.Roots

/-! # Integer pencils avoiding all bounded charge relations -/

namespace Max.Hypotheses.PolyMax.Challenge.Sheets.Pencil

open Filter Topology Set
open ComplexDegree

set_option autoImplicit false
noncomputable section

open ComplexDegree.Moments.PathTest Polynomial

variable {n h : ℕ}

private def code (a : Fin n → Fin (h+1)) : ℕ :=
  ∑ i, (a i).val * (h+1)^i.val

private theorem code_injective : Function.Injective (@code n h) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    have peel (a : Fin (n+1) → Fin (h+1)) :
        code a = (a 0).val + (h+1) * code (a ∘ Fin.succ) := by
      rw [code,Fin.sum_univ_succ,code,Finset.mul_sum]
      simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,Function.comp_apply]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
    intro a b eq
    rw [peel,peel] at eq
    have first := congrArg (· % (h+1)) eq
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (a 0).isLt,Nat.mod_eq_of_lt (b 0).isLt] at first
    rw [first] at eq
    have tail := ih (mul_left_cancel₀ (by omega : h+1 ≠ 0) (Nat.add_left_cancel eq))
    exact funext (Fin.cases (Fin.ext first) fun i => congrFun tail i)

def offset (h : ℕ) (i : Fin n) := (h+1)^i.val - 1

/-- At k = 1 this is ordinary positional encoding. -/
def strengths (h : ℕ) (o : Fin n) (k : ℕ) (i : Fin n) : ℤ :=
  (if i = o then (k:ℤ)^6 else 1) * ((k:ℤ) + offset h i)

theorem positive (h : ℕ) (o : Fin n) {k : ℕ} (pk : 0 < k) (i) :
    0 < strengths h o k i := by
  unfold strengths
  split <;> positivity

theorem cast (h : ℕ) (o : Fin n) {k : ℕ} (pk : 0 < k) :
    (fun i => (strengths h o k i : ℂ)) = (k:ℂ) • input (offset h) o k := by
  funext j
  have nz : (k:ℂ) ≠ 0 := by exact_mod_cast pk.ne'
  by_cases e : j = o <;>
    simp [strengths,input,ray,tilt,ComplexDegree.Moments.spike,e] <;> field_simp

private def row (o : Fin n) (a : Fin n → Fin (h+1)) : ℝ[X] :=
  ∑ i, C ((a i).val : ℝ) * ((if i = o then X^6 else 1) * (X + C (offset h i : ℝ)))

private theorem row_one (o : Fin n) (a : Fin n → Fin (h+1)) :
    (row o a).eval 1 = (code a : ℝ) := by
  rw [row,eval_finsetSum,code,Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have eq : 1 + offset h j = (h+1)^j.val := by
    have : 0 < (h+1)^j.val := by positivity
    unfold offset
    omega
  rw [Nat.cast_mul,← eq]
  by_cases e : j = o <;> simp [e]

private theorem row_cast (o : Fin n) (a : Fin n → Fin (h+1)) (k : ℕ) :
    (row o a).eval (k:ℝ) = ∑ i, (a i).val * (strengths h o k i : ℝ) := by
  rw [row,eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ => by by_cases e : j = o <;> simp [strengths,e]

theorem distinct (h : ℕ) (o : Fin n) :
    ∀ᶠ k in atTop, DistinctSums h (fun i => (strengths h o k i : ℝ)) := by
  have avoid : Tendsto (fun k : ℕ => (k:ℝ)) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact (Nat.cast_injective (R := ℝ)).tendsto_cofinite
  have sep (a b : Fin n → Fin (h+1)) :
      ∀ᶠ k : ℕ in atTop, (row o a).eval (k:ℝ) = (row o b).eval (k:ℝ) → a = b := by
    by_cases e : a = b
    · exact Eventually.of_forall fun _ _ => e
    have nz : row o a - row o b ≠ 0 := by
      intro eq
      have same := congrArg (Polynomial.eval 1) (sub_eq_zero.mp eq)
      rw [row_one,row_one] at same
      exact e (code_injective (Nat.cast_injective same))
    filter_upwards [avoid.eventually (finite_setOf_isRoot nz).eventually_cofinite_notMem]
      with k hk eq
    exact (hk (show (row o a - row o b).eval (k:ℝ) = 0 by rw [eval_sub,eq,sub_self])).elim
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr (sep a)] with k hk
  intro a b eq
  exact hk a b (by rwa [row_cast,row_cast])

end
end Max.Hypotheses.PolyMax.Challenge.Sheets.Pencil
