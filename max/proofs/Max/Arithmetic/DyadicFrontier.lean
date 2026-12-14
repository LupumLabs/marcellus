import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!. The three-row frontier in the linear congruence range. -/

namespace Max.Arithmetic.DyadicFrontier

open Matrix

set_option autoImplicit false

/-- Difference orders (n,0), (n+1,0), (n-1,1), (n,1), (n-2,2), (n-1,2),
after extracting (n-2)! from each of the three rows. -/
def boundary (n t : ℤ) : Matrix (Fin 3) (Fin 6) ℤ :=
  !![n * (n-1),         0,           t * (n-1),               0,             0,               0;
     -n * (n-1),        0,           0,                       0,             2*t^2,           0;
     n^2 * (n^2-1) / 2, n * (n^2-1), (n-1)*(t*n*(n-1)+t^2), 2*t*n*(n-1), t^2*(n-1)*(n-2), 2*t^2*(n-1)]

def minor (n t : ℤ) (i j k : Fin 6) : ℤ :=
  ((boundary n t).submatrix id ![i, j, k]).det

theorem twice_corner (n : ℤ) : 2 * (n^2 * (n^2-1) / 2) = n^2 * (n^2-1) := by
  apply Int.mul_ediv_cancel'
  have h := Int.two_dvd_mul_add_one (n^2 - 1)
  rw [show n^2 - 1 + 1 = n^2 by omega, mul_comm] at h
  exact h

/-- The signed nonzero polynomial minors, in increasing column order. -/
theorem minors (n t : ℤ) :
    minor n t 0 1 2 = -(n^2 * t * (n-1)^3 * (n+1)) ∧
    minor n t 0 1 4 = -(2 * n^2 * t^2 * (n-1)^2 * (n+1)) ∧
    minor n t 0 2 3 = 2 * n^2 * t^2 * (n-1)^3 ∧
    minor n t 0 2 4 = -(2 * n * t^3 * (n-1)^2 * (t-1)) ∧
    minor n t 0 2 5 = 2 * n * t^3 * (n-1)^3 ∧
    minor n t 0 3 4 = -(4 * n^2 * t^3 * (n-1)^2) ∧
    minor n t 0 4 5 = 4 * n * t^4 * (n-1)^2 ∧
    minor n t 1 2 4 = 2 * n * t^3 * (n-1)^2 * (n+1) ∧
    minor n t 2 3 4 = -(4 * n * t^4 * (n-1)^2) ∧
    minor n t 2 4 5 = 4 * t^5 * (n-1)^2 := by
  simp [minor, boundary, det_fin_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try ring1
  linear_combination (t^3 * (n-1)) * twice_corner n

private lemma sorted (M : Matrix (Fin 3) (Fin 6) ℤ) (d : ℤ)
    (h : ∀ i j k : Fin 6, i < j → j < k → d ∣ (M.submatrix id ![i, j, k]).det)
    (f : Fin 3 → Fin 6) : d ∣ (M.submatrix id f).det := by
  let m (i j k : Fin 6) := (M.submatrix id ![i, j, k]).det
  have cyc (i j k) : m i j k = m j k i := by simp [m, det_fin_three]; ring
  have swap (i j k) : m i j k = -m j i k := by simp [m, det_fin_three]; ring
  have ord (i j k) (hij : i ≤ j) (hjk : j ≤ k) : d ∣ m i j k := by
    rcases hij.eq_or_lt with rfl | hij
    · rw [show m i i k = 0 by simp [m, det_fin_three]]; exact dvd_zero _
    rcases hjk.eq_or_lt with rfl | hjk
    · rw [show m i j j = 0 by simp [m, det_fin_three]]; exact dvd_zero _
    exact h _ _ _ hij hjk
  have left (i j k) (hij : i ≤ j) : d ∣ m i j k := by
    rcases le_total j k with hjk | hkj
    · exact ord _ _ _ hij hjk
    rw [cyc, cyc]
    rcases le_total k i with hki | hik
    · exact ord _ _ _ hki hij
    rw [swap, dvd_neg]
    exact ord _ _ _ hik hkj
  rw [show f = ![f 0, f 1, f 2] by funext i; fin_cases i <;> rfl]
  change d ∣ m (f 0) (f 1) (f 2)
  rcases le_total (f 0) (f 1) with h01 | h10
  · exact left _ _ _ h01
  rw [swap, dvd_neg]
  exact left _ _ _ h10

theorem dvd_iff (n t d : ℤ) :
    (∀ f : Fin 3 → Fin 6, d ∣ ((boundary n t).submatrix id f).det) ↔
    d ∣ minor n t 0 1 2 ∧ d ∣ minor n t 0 1 4 ∧ d ∣ minor n t 0 2 3 ∧
    d ∣ minor n t 0 2 4 ∧ d ∣ minor n t 0 2 5 ∧ d ∣ minor n t 0 3 4 ∧
    d ∣ minor n t 0 4 5 ∧ d ∣ minor n t 1 2 4 ∧ d ∣ minor n t 2 3 4 ∧
    d ∣ minor n t 2 4 5 := by
  constructor
  · exact fun h => ⟨h ![0,1,2], h ![0,1,4], h ![0,2,3], h ![0,2,4], h ![0,2,5],
      h ![0,3,4], h ![0,4,5], h ![1,2,4], h ![2,3,4], h ![2,4,5]⟩
  rintro ⟨a, b, c, e, g, h, l, p, q, r⟩
  apply sorted
  intro i j k hij hjk
  change d ∣ minor n t i j k
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
  all_goals fin_cases k <;> first | exact absurd hjk (by decide) | skip
  all_goals simp only [Fin.reduceFinMk, a, b, c, e, g, h, l, p, q, r]
  all_goals simp [minor, boundary, det_fin_three]

abbrev ν (n : ℕ) := padicValNat 2 n

def boundaryDepth (n R : ℕ) : ℕ :=
  if Even n then min (2 * ν n + R) (2 + 5 * R)
  else 2 * ν (n - 1) + 1 + R + min (max (ν (n - 1)) (ν (n + 1))) (R + 1)

lemma neighbors {n : ℕ} (hn : 2 ≤ n) :
    (Even n ∧ 1 ≤ ν n ∧ ν (n - 1) = 0 ∧ ν (n + 1) = 0) ∨
    (¬Even n ∧ ν n = 0 ∧
      (ν (n - 1) = 1 ∧ 2 ≤ ν (n + 1) ∨ 2 ≤ ν (n - 1) ∧ ν (n + 1) = 1)) := by
  have bits (m : ℕ) (hm : m ≠ 0) :
      (2 ∣ m ↔ 1 ≤ ν m) ∧ (4 ∣ m ↔ 2 ≤ ν m) :=
    ⟨padicValNat_dvd_iff_le (p := 2) (n := 1) hm, padicValNat_dvd_iff_le (p := 2) (n := 2) hm⟩
  obtain ⟨ha, _⟩ := bits n (by omega)
  obtain ⟨hb, hb'⟩ := bits (n-1) (by omega)
  obtain ⟨hc, hc'⟩ := bits (n+1) (by omega)
  rw [even_iff_two_dvd]
  omega

lemma depth_nat {m : ℕ} (hm : m ≠ 0) :
    emultiplicity (2 : ℤ) (m : ℤ) = (ν m : ℕ∞) := by
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), Int.natCast_emultiplicity,
    padicValNat_eq_emultiplicity hm]

theorem boundary_iff {n R : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (∀ f : Fin 3 → Fin 6, (2 : ℤ)^k ∣ ((boundary n (2^R)).submatrix id f).det) ↔
    k ≤ boundaryDepth n R := by
  have ha := depth_nat (show n ≠ 0 by omega)
  have hb := depth_nat (show n - 1 ≠ 0 by omega)
  have hc := depth_nat (show n + 1 ≠ 0 by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hb
  rw [Nat.cast_add, Nat.cast_one] at hc
  have h₂ : emultiplicity (2 : ℤ) 2 = ((1 : ℕ) : ℕ∞) := emultiplicity_eq_coe.mpr (by decide)
  have h₄ : emultiplicity (2 : ℤ) 4 = ((2 : ℕ) : ℕ∞) := emultiplicity_eq_coe.mpr (by decide)
  have odd_part (a : ℤ) :
      (2 : ℤ)^k ∣ -(a * (2^R - 1)) ↔ R = 0 ∨ (2 : ℤ)^k ∣ a := by
    by_cases hr : R = 0
    · simp [hr]
    have ht : emultiplicity (2 : ℤ) (2^R - 1) = 0 := by
      have : (2 : ℤ) ∣ 2^R := dvd_pow_self _ hr
      rw [emultiplicity_eq_zero]
      omega
    rw [dvd_neg, pow_dvd_iff_le_emultiplicity, emultiplicity_mul Int.prime_two,
      ht, add_zero, pow_dvd_iff_le_emultiplicity, or_iff_right hr]
  obtain ⟨a, b, c, d, e, f, g, h, i, j⟩ := minors n (2^R)
  rw [dvd_iff, a, b, c, d, e, f, g, h, i, j, odd_part]
  simp only [pow_dvd_iff_le_emultiplicity, emultiplicity_neg, emultiplicity_mul Int.prime_two,
    emultiplicity_pow Int.prime_two, ha, hb, hc, h₂, h₄, ← ENat.coe_mul, ← ENat.coe_add,
    ENat.coe_le_coe]
  unfold boundaryDepth
  rcases neighbors hn with ⟨he, _, hb, hc⟩ | ⟨he, ha, h⟩
  · rw [if_pos he]
    omega
  · rw [if_neg he]
    omega

/-- The order-one block uses the infinite valuation convention at zero. -/
def gain (n R : ℕ) : ℕ :=
  if R = 0 then 0
  else if n = 1 then 3 * R
  else if Even n then 2 * (1 + 2 * R - ν n)
  else 1 + 4 * R - min (max (ν (n - 1)) (ν (n + 1))) (R + 1)

theorem gain_mono (n : ℕ) : Monotone (gain n) := by
  intro r R h
  unfold gain
  split_ifs <;> omega

def factorialSum (n : ℕ) := ∑ i ∈ Finset.range n, ν i.factorial

def constantDepth (n V : ℕ) := 3 * factorialSum n + n * (3 * V + 1)

def interiorDepth (n R : ℕ) :=
  factorialSum n + factorialSum (n - 1) + factorialSum (n - 2) + (3*n - 5) * R + (n - 2)

theorem accounting {n R : ℕ} (hn : 2 ≤ n) (s : ℕ) :
    3*s*n + interiorDepth n R + 3 * ν (n-2).factorial + boundaryDepth n R + gain n R =
      constantDepth n (s + R) := by
  have balance : boundaryDepth n R + gain n R = 2 * ν (n-1) + 2 + 5*R := by
    unfold gain boundaryDepth
    rw [if_neg (by omega : n ≠ 1)]
    rcases neighbors hn with ⟨he, ha, hb, _⟩ | ⟨he, _, h⟩
    · rw [if_pos he, if_pos he]
      split <;> omega
    · rw [if_neg he, if_neg he]
      split <;> omega
  rw [add_assoc _ (boundaryDepth n R), balance]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m]
  unfold constantDepth interiorDepth factorialSum
  simp only [Nat.add_sub_cancel, Nat.add_succ_sub_one,
    Finset.sum_range_succ]
  rw [show 3*(m+2)-5 = 3*m+1 by omega]
  rw [show ν (m+1).factorial = ν (m+1) + ν m.factorial by
    rw [Nat.factorial_succ]
    exact padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
  ring

end Max.Arithmetic.DyadicFrontier
