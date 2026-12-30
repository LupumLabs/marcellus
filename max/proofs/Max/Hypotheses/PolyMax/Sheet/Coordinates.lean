import Max.Hypotheses.PolyMax.Sheet.Polynomial

/-! # Signed distance coordinates

The signs are independent. Even if different sheets share a physical
equilibrium, its signed distances recover the whole sign pattern.
This uses the off-site condition at every label.
-/

namespace Max.Hypotheses.PolyMax.Sheet

open Electrostatics Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

open MvPolynomial

abbrev Signs (n : ℕ) := Fin n → Bool

def polarity (b : Bool) : ℝ := if b then 1 else -1

def charges (q : Fin n → ℝ) (s : Signs n) (i : Fin n) := polarity (s i) * q i

def distance (p : Fin n → Space) (s : Signs n) (x : Space) (i : Fin n) :=
  polarity (s i) * dist x (p i)

def factor (p : Fin n → Space) (s : Signs n) (x : Space) :=
  ∏ i, distance p s x i ^ 3

def high (x : Space) (j : Fin 3) : ℝ := if j = 0 then ∑ k, x k ^ 2 else x j

def encode (p : Fin n → Space) (s : Signs n) (x : Space) : Coord n → ℝ :=
  Sum.elim (high x) (Option.elim · (x 0) (distance p s x))

variable {s t : Signs n}

theorem polarity_ne (b : Bool) : polarity b ≠ 0 := by cases b <;> norm_num [polarity]

theorem factor_ne (s : Signs n) (off : ∀ i, x ≠ p i) : factor p s x ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (mul_ne_zero (polarity_ne _) (dist_ne_zero.mpr (off i)))

@[simp] theorem encode_loc (p : Fin n → Space) (s : Signs n) (x : Space) (j : Fin 3) :
    encode p s x (loc j) = x j := by
  by_cases eq : j = 0 <;> simp [encode,loc,high,eq]

theorem recover {y : Space} (off : ∀ i, x ≠ p i) (eq : encode p s x = encode p t y) :
    s = t ∧ x = y := by
  have he : x = y := by
    ext j
    simpa only [encode_loc] using congrFun eq (loc j)
  subst y
  refine ⟨funext fun i => ?_,rfl⟩
  have h : distance p s x i = distance p t x i := congrFun eq (.inr (some i))
  have a : polarity (s i) = polarity (t i) := mul_right_cancel₀ (dist_ne_zero.mpr (off i)) h
  cases hs : s i <;> cases ht : t i <;> first | rfl | norm_num [hs,ht,polarity] at a

theorem first_eq (p : Fin n → Space) (s : Signs n) (x : Space) :
    encode p s x (.inr none)^2 = eval (encode p s x) (first n) := by
  simp [first,encode,high,Fin.sum_univ_three]

theorem radial_eq (p : Fin n → Space) (s : Signs n) (x : Space) (i : Fin n) :
    encode p s x (.inr (some i))^2 = eval (encode p s x) (radial p i) := by
  have h : polarity (s i)^2 = 1 := by cases s i <;> norm_num [polarity]
  simp only [radial,map_add,map_sum,map_mul,eval_C,eval_X,encode_loc]
  change (polarity (s i) * dist x (p i))^2 =
    high x 0 + ∑ j, (p i j ^ 2 + -2*p i j*x j)
  rw [mul_pow,h,one_mul,high,if_pos rfl,EuclideanSpace.dist_sq_eq,← Finset.sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Real.dist_eq,sq_abs]
  ring

private theorem clear (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (s : Signs n) (i : Fin n) :
    factor p s x * weight p (charges q s) x i =
      q i * ∏ k ∈ univ.erase i, distance p s x k ^ 3 := by
  have hi := dist_ne_zero.mpr (off i)
  rw [factor,← mul_prod_erase _ _ (mem_univ i),weight,charges]
  conv_lhs => lhs; lhs; unfold distance
  have h : polarity (s i)^4 = 1 := by cases s i <;> norm_num [polarity]
  field_simp
  linear_combination (q i * ∏ k ∈ univ.erase i, distance p s x k ^ 3) * h

theorem force_eq (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (s : Signs n) (j : Fin 3) :
    eval (encode p s x) (force p q j) = factor p s x * field p (charges q s) x j := by
  simp only [force,offset,map_sum,map_mul,map_add,map_neg,eval_C,eval_X,encode_loc,
    map_prod,map_pow,field,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,
    PiLp.sub_apply,smul_eq_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc (factor p s x),clear off q s]
  change q i * (x j + -p i j) * (∏ k ∈ univ.erase i, distance p s x k ^ 3) = _
  ring

end
end Max.Hypotheses.PolyMax.Sheet
