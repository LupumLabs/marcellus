import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed Kronecker substitution. The bound applies to every coefficient,
including those below the extracted one which could otherwise carry into it. -/

namespace Navier.Arithmetic.PackedConvolution

open Finset Polynomial

set_option autoImplicit false

/-- The balanced digit at place m in a product. Arithmetic right shift implements signed
Euclidean division by a power of two. The rounding bias is zero at place zero. -/
def center (bits m : ℕ) (x y : ℤ) : ℤ :=
  let place := bits*m
  let half := (1 : ℤ) <<< (bits-1)
  ((((x*y + (((1 : ℤ) <<< place) >>> 1)) >>> place) + half) % ((1 : ℤ) <<< bits)) - half

private noncomputable def poly (f : ℕ → ℤ) (n : ℕ) : ℤ[X] := ∑ i ∈ range n, monomial i (f i)

private theorem coeff_poly (f : ℕ → ℤ) (n j : ℕ) :
    (poly f n).coeff j = if j < n then f j else 0 := by
  classical
  simp [poly,coeff_monomial]

private theorem eval_poly (bits n : ℕ) (f : ℕ → ℤ) :
    (poly f n).eval ((2:ℤ)^bits) = ∑ i ∈ range n, f i * ((2:ℤ)^bits)^i := by
  simp [poly,eval_finsetSum,eval_monomial]

private theorem extractBalanced (B P d lo hi : ℤ) (hP : 0 < P)
    (hlo : -P < 2*lo) (hlo' : 2*lo < P) (hd : -B ≤ d) (hd' : d < B) :
    (((lo + P*(d + 2*B*hi) + P/2)/P + B) % (2*B)) - B = d := by
  have hrem : (lo+P/2)/P = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have hmod : (d+B) % (2*B) = d+B := Int.emod_eq_of_lt (by omega) (by omega)
  rw [show lo+P*(d+2*B*hi)+P/2=(lo+P/2)+(d+2*B*hi)*P by ring,
      Int.add_mul_ediv_right _ _ (by omega),hrem,zero_add,
      show d+2*B*hi+B=(d+B)+hi*(2*B) by ring,Int.add_mul_emod_self_right,hmod]
  ring

private theorem balancedTail (H : ℤ) (hH : 0 < H) (a : ℕ → ℤ)
    (ha : ∀ i, -H < a i ∧ a i < H) (m : ℕ) :
    -(2*H)^m < 2*∑ i ∈ range m, a i*(2*H)^i ∧
      2*∑ i ∈ range m, a i*(2*H)^i < (2*H)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    have hp : 0 ≤ (2*H)^m := by positivity
    have hlo : -H+1 ≤ a m := by have := (ha m).1; omega
    have hhi : a m ≤ H-1 := by have := (ha m).2; omega
    constructor
    · nlinarith only [ih.1,mul_le_mul_of_nonneg_right hlo hp,hp]
    · nlinarith only [ih.2,mul_le_mul_of_nonneg_right hhi hp,hp]

private theorem eval_split (p : ℤ[X]) (B : ℤ) (m : ℕ) :
    ∃ h : ℤ, p.eval B = (∑ i ∈ range m, p.coeff i*B^i) + B^m*(p.coeff m + B*h) := by
  refine ⟨∑ j ∈ range (p.natDegree+1), p.coeff (m+1+j)*B^j,?_⟩
  rw [eval_eq_sum_range' (n := (m+1)+(p.natDegree+1)) (by omega),sum_range_add,sum_range_succ]
  have h : ∑ j ∈ range (p.natDegree+1), p.coeff (m+1+j)*B^(m+1+j) =
      B^m*B*(∑ j ∈ range (p.natDegree+1), p.coeff (m+1+j)*B^j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add,pow_succ]
    ring
  rw [h]
  ring

private theorem center_eval (bits m : ℕ) (hbits : 0 < bits) (p q : ℤ[X])
    (bound : ∀ j, |(p*q).coeff j| < (2:ℤ)^(bits-1)) :
    center bits m (p.eval ((2:ℤ)^bits)) (q.eval ((2:ℤ)^bits)) = (p*q).coeff m := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hbits)
  let H : ℤ := 2^b
  have hbase : (2:ℤ)^(b+1) = 2*H := by simp [H,pow_succ,mul_comm]
  have hbound (j : ℕ) : -H < (p*q).coeff j ∧ (p*q).coeff j < H := abs_lt.mp (bound j)
  have ht := balancedTail H (by dsimp [H]; positivity) (p*q).coeff hbound m
  obtain ⟨hi,hEq⟩ := eval_split (p*q) (2*H) m
  have shift (z : ℤ) (k : ℕ) : z >>> k = z/(2:ℤ)^k := by simpa using Int.shiftRight_eq_div_pow z k
  simp only [center,shift,Int.shiftLeft_eq,one_mul,pow_one,Nat.succ_sub_one,← eval_mul,pow_mul,hbase]
  change (((eval (2*H) (p*q)+(2*H)^m/2)/(2*H)^m + H) % (2*H)) - H = _
  rw [hEq]
  exact extractBalanced H _ _ _ _ (by dsimp [H]; positivity) ht.1 ht.2 (hbound m).1.le (hbound m).2

private theorem coeff_abs_bound {n : ℕ} (f g : ℕ → ℤ) (A C : ℕ)
    (hf : ∀ i < n, (f i).natAbs ≤ A) (hg : ∀ i < n, (g i).natAbs ≤ C) (j : ℕ) :
    |(poly f n * poly g n).coeff j| ≤ (n : ℤ)*A*C := by
  classical
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i d =>
    (poly f n).coeff i*(poly g n).coeff d)]
  let F := fun i => (poly f n).coeff i*(poly g n).coeff (j-i)
  have hz : ∑ i ∈ range (j+1), F i = ∑ i ∈ range (min (j+1) n), F i := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (min_le_left _ _))
    intro i hi h
    have hn : ¬ i < n := by
      have := Finset.mem_range.mp hi
      have : ¬ i < min (j+1) n := fun hlt => h (Finset.mem_range.mpr hlt)
      omega
    simp [F,coeff_poly,hn]
  change |∑ i ∈ range (j+1), F i| ≤ _
  rw [hz]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hh : ∀ i ∈ range (min (j+1) n), |F i| ≤ (A : ℤ)*C := by
    intro i hi
    have hn : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_right _ _)
    simp only [F,coeff_poly,if_pos hn,abs_mul]
    by_cases hji : j-i < n
    · rw [if_pos hji]
      apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
      · rw [← Int.natCast_natAbs]; exact_mod_cast (hf i hn)
      · rw [← Int.natCast_natAbs]; exact_mod_cast (hg (j-i) hji)
    · rw [if_neg hji,abs_zero,mul_zero]
      positivity
  apply (Finset.sum_le_sum hh).trans
  simp only [sum_const,card_range,nsmul_eq_mul]
  have hm : ((min (j+1) n : ℕ) : ℤ) ≤ n := by exact_mod_cast min_le_right (j+1) n
  have := mul_le_mul_of_nonneg_right hm (show 0 ≤ (A : ℤ)*C by positivity)
  linarith only [this,show (n : ℤ)*A*C = n*(A*C) by ring]

/-- Any product coefficient in the first n lanes. -/
theorem coefficient {n bits m A C : ℕ} (hbits : 0 < bits) (hm : m < n)
    (f g : ℕ → ℤ) (hf : ∀ i < n, (f i).natAbs ≤ A) (hg : ∀ i < n, (g i).natAbs ≤ C)
    (width : n * A * C < 2 ^ (bits - 1)) :
    center bits m (∑ i ∈ range n, f i * ((2:ℤ)^bits)^i)
      (∑ i ∈ range n, g i * ((2:ℤ)^bits)^i) =
      ∑ i ∈ range (m+1), f i * g (m-i) := by
  rw [← eval_poly, ← eval_poly]
  refine (center_eval _ _ hbits _ _ (fun j => (coeff_abs_bound f g A C hf hg j).trans_lt
    (by exact_mod_cast width))).trans ?_
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i d =>
    (poly f n).coeff i * (poly g n).coeff d)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [coeff_poly, coeff_poly, if_pos (by omega), if_pos (by omega)]

end Navier.Arithmetic.PackedConvolution

/-- info: 'Navier.Arithmetic.PackedConvolution.coefficient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.PackedConvolution.coefficient
