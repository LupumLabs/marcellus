import Navier.UnitSignCapture.Capacity.Recurrence
import Navier.Semantics.UnitSign.OneCircle

/-! The kernel's leaf test as the leaf test of `Navier.Semantics.UnitSign`.

`accCoef_eq`: the accumulator after `n` rounds is the coefficient list of `leafPoly`.
`leafPoly_map` (for `0 < s`): mapped to `ℝ[X]`, `leafPoly h n a s` is `s^n` times the ray
transform `OneCircle.ray` of `realPoly h n` on `[a / s, a / s + 1 / s]`. `controlsPass_iff`
(for `n ≤ 32`):
`ControlsPass (accCoef h n a (2 ^ D) n) n ↔ LeafPositive n (realPoly h n) ⟨D, a⟩`. -/

namespace Navier.UnitSignCapture.Capacity

open Polynomial Navier.Semantics.UnitSign

set_option autoImplicit false

theorem coeff_mul_linear (p : ℤ[X]) (lo hi : ℤ) (k : ℕ) :
    (p * (C lo + C hi * X)).coeff k = lo * p.coeff k + hi * prev p.coeff k := by
  have split : p * (C lo + C hi * X) = C lo * p + C hi * (p * X) := by ring
  rw [split, coeff_add, coeff_C_mul, coeff_C_mul]
  unfold prev
  cases k with
  | zero => simp
  | succ k => simp [coeff_mul_X]

theorem powerCoef_poly (s : ℤ) (m k : ℕ) : ((C s + C s * X) ^ m).coeff k = powerCoef s m k := by
  induction m generalizing k with
  | zero =>
    rw [pow_zero, coeff_one, powerCoef]
  | succ m ih =>
    have same : ((C s + C s * X) ^ m).coeff = powerCoef s m := funext ih
    rw [pow_succ, coeff_mul_linear, powerCoef, stepCoef, same]
    ring

/-- The accumulator after `m` rounds as a polynomial. -/
noncomputable def accPoly (h : ℕ → ℤ) (n : ℕ) (a s : ℤ) (m : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (m + 1),
    C (h (n - m + i)) * (C a + C (a + 1) * X) ^ i * (C s + C s * X) ^ (m - i)

private theorem horner_succ (h : ℕ → ℤ) (L M : ℤ[X]) (d j : ℕ) (below : j + 1 ≤ d) :
    ∑ m ∈ Finset.range (d - j + 1), C (h (j + m)) * L ^ m * M ^ (d - j - m) =
      (∑ m ∈ Finset.range (d - (j + 1) + 1), C (h (j + 1 + m)) * L ^ m *
        M ^ (d - (j + 1) - m)) * L + C (h j) * M ^ (d - j) := by
  rw [show d - j + 1 = (d - (j + 1) + 1) + 1 by omega, Finset.sum_range_succ', Finset.sum_mul]
  simp only [add_zero, pow_zero, mul_one, Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [show j + (m + 1) = j + 1 + m by omega, show d - j - (m + 1) = d - (j + 1) - m by omega,
    pow_succ]
  ring

theorem accPoly_succ (h : ℕ → ℤ) (n : ℕ) (a s : ℤ) {m : ℕ} (hm : m < n) :
    accPoly h n a s (m + 1) = accPoly h n a s m * (C a + C (a + 1) * X) +
      C (h (n - (m + 1))) * (C s + C s * X) ^ (m + 1) := by
  have key := horner_succ h (C a + C (a + 1) * X) (C s + C s * X) n (n - (m + 1)) (by omega)
  rw [show n - (n - (m + 1)) = m + 1 by omega, show n - (n - (m + 1) + 1) = m by omega,
    show n - (m + 1) + 1 = n - m by omega] at key
  unfold accPoly
  rw [key]

theorem accCoef_poly (h : ℕ → ℤ) (n : ℕ) (a s : ℤ) {m : ℕ} (hm : m ≤ n) (k : ℕ) :
    (accPoly h n a s m).coeff k = accCoef h n a s m k := by
  induction m generalizing k with
  | zero =>
    simp only [accPoly, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      Nat.sub_zero, accCoef, coeff_C]
    by_cases zero : k = 0 <;> simp [zero]
  | succ m ih =>
    rw [accPoly_succ h n a s (by omega), coeff_add, coeff_mul_linear, coeff_C_mul,
      powerCoef_poly, accCoef, stepCoef, ih (by omega),
      show prev (accPoly h n a s m).coeff = prev (accCoef h n a s m) from by
        rw [show (accPoly h n a s m).coeff = accCoef h n a s m from funext (ih (by omega))]]

/-- `accCoef h n a s n k = (leafPoly h n a s).coeff k`. -/
theorem accCoef_eq (h : ℕ → ℤ) (n : ℕ) (a s : ℤ) (k : ℕ) :
    accCoef h n a s n k = (leafPoly h n a s).coeff k := by
  rw [← accCoef_poly h n a s le_rfl k]
  congr 1
  unfold accPoly leafPoly
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.sub_self, zero_add]

/-! The ray transform. -/

/-- The factor at formal degree `n` as a real polynomial. -/
noncomputable def realPoly (h : ℕ → ℤ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), C ((h j : ℤ) : ℝ) * X ^ j

theorem realPoly_natDegree (h : ℕ → ℤ) (n : ℕ) : (realPoly h n).natDegree ≤ n := by
  unfold realPoly
  apply natDegree_sum_le_of_forall_le
  intro j member
  have := Finset.mem_range.mp member
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem realPoly_eval (h : ℕ → ℤ) (n : ℕ) (x : ℝ) :
    (realPoly h n).eval x = ∑ j ∈ Finset.range (n + 1), (h j : ℝ) * x ^ j := by
  simp [realPoly, eval_finsetSum]

/-- For `0 < s`: `(leafPoly h n a s).map (Int.castRingHom ℝ)` is
`C (s ^ n) * OneCircle.ray n (realPoly h n) (a / s) (1 / s)`. -/
theorem leafPoly_map (h : ℕ → ℤ) (n : ℕ) (a : ℤ) {s : ℤ} (hs : 0 < s) :
    (leafPoly h n a s).map (Int.castRingHom ℝ) =
      C ((s : ℝ) ^ n) * OneCircle.ray n (realPoly h n) (a / s) (1 / s) := by
  have sR : (0 : ℝ) < s := by exact_mod_cast hs
  have ray := OneCircle.ray_eq (realPoly_natDegree h n) (l := (a : ℝ) / s) (w := 1 / s)
    (G := C (1 / (s : ℝ) ^ n) * (leafPoly h n a s).map (Int.castRingHom ℝ)) (by
      intro T hT
      rw [eval_mul, eval_C, eval_map, leafPoly_eval, realPoly_eval, Finset.mul_sum,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j member
      have below : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp member)
      have hT1 : (0 : ℝ) < 1 + T := by linarith
      have split1 : (1 + T) ^ n = (1 + T) ^ j * (1 + T) ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_cancel' below]
      have split2 : (s : ℝ) ^ n = (s : ℝ) ^ j * (s : ℝ) ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_cancel' below]
      have point : (a : ℝ) / s + 1 / s * (T / (1 + T)) =
          ((a : ℝ) + (a + 1) * T) / (s * (1 + T)) := by
        field_simp
        ring
      have side : (s : ℝ) + s * T = s * (1 + T) := by ring
      rw [point, side, split1, split2, div_pow, mul_pow, mul_pow]
      field_simp)
  rw [ray, ← mul_assoc, ← C_mul, mul_one_div_cancel (by positivity), C_1, one_mul]

theorem ray_coeff_high (n : ℕ) (p : ℝ[X]) (l w : ℝ) {k : ℕ} (above : n < k) :
    (OneCircle.ray n p l w).coeff k = 0 := by
  unfold OneCircle.ray
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_C_mul_X_pow, if_neg]
  have := i.isLt
  omega

/-- For `k : Fin (n + 1)`: the control `(leafPoly h n a (2 ^ D)).coeff k` is
`2 ^ (D * n) * n.choose k` times the restricted Bernstein coefficient `k` of `realPoly h n` on
`[a / 2^D, a / 2^D + 1 / 2^D]`. -/
theorem leafPoly_coeff (h : ℕ → ℤ) (n a D : ℕ) (k : Fin (n + 1)) :
    ((leafPoly h n a (2 ^ D)).coeff k : ℝ) =
      2 ^ (D * n) * n.choose k * restricted n (realPoly h n) ((a : ℝ) / 2 ^ D) (1 / 2 ^ D) k := by
  have map := congrArg (fun q : ℝ[X] => q.coeff k) (leafPoly_map h n a (s := 2 ^ D) (by positivity))
  simp only [coeff_map, eq_intCast, coeff_C_mul, OneCircle.ray_coeff] at map
  push_cast at map
  rw [map, pow_mul]
  ring

/-- For `0 < s` and `n < k`: `(leafPoly h n a s).coeff k = 0`. -/
theorem leafPoly_coeff_high (h : ℕ → ℤ) (n : ℕ) (a s : ℤ) (hs : 0 < s) {k : ℕ} (above : n < k) :
    (leafPoly h n a s).coeff k = 0 := by
  have map := congrArg (fun q : ℝ[X] => q.coeff k) (leafPoly_map h n a hs)
  simp only [coeff_map, eq_intCast, coeff_C_mul, ray_coeff_high n _ _ _ above, mul_zero] at map
  exact_mod_cast map

/-- The kernel leaf test on controls `c` of formal degree `n`: `0 < c 0`, `0 < c n` and
`0 ≤ c k` for every `k < 33`. -/
def ControlsPass (c : ℕ → ℤ) (n : ℕ) : Prop := 0 < c 0 ∧ 0 < c n ∧ ∀ k < 33, 0 ≤ c k

/-- For `n ≤ 32`:
`ControlsPass (accCoef h n a (2 ^ D) n) n ↔ LeafPositive n (realPoly h n) ⟨D, a⟩`. -/
theorem controlsPass_iff (h : ℕ → ℤ) {n : ℕ} (hn : n ≤ 32) (D a : ℕ) :
    ControlsPass (accCoef h n a (2 ^ D) n) n ↔ LeafPositive n (realPoly h n) ⟨D, a⟩ := by
  have scale (k : Fin (n + 1)) : (0 : ℝ) < 2 ^ (D * n) * n.choose k := by
    have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
    positivity
  have value (k : Fin (n + 1)) :
      ((accCoef h n a (2 ^ D) n k : ℤ) : ℝ) =
        2 ^ (D * n) * n.choose k * restricted n (realPoly h n) ((a : ℝ) / 2 ^ D) (1 / 2 ^ D) k := by
    rw [accCoef_eq]
    exact leafPoly_coeff h n a D k
  have high (k : ℕ) (above : n < k) : accCoef h n a (2 ^ D) n k = 0 := by
    rw [accCoef_eq]
    exact leafPoly_coeff_high h n a _ (by positivity) above
  have sign (k : Fin (n + 1)) :
      (0 ≤ accCoef h n a (2 ^ D) n k ↔
        0 ≤ restricted n (realPoly h n) ((a : ℝ) / 2 ^ D) (1 / 2 ^ D) k) ∧
      (0 < accCoef h n a (2 ^ D) n k ↔
        0 < restricted n (realPoly h n) ((a : ℝ) / 2 ^ D) (1 / 2 ^ D) k) := by
    have v := value k
    constructor
    · rw [← Int.cast_nonneg_iff (R := ℝ), v]
      exact mul_nonneg_iff_of_pos_left (scale k)
    · rw [← Int.cast_pos (R := ℝ), v]
      exact mul_pos_iff_of_pos_left (scale k)
  unfold ControlsPass LeafPositive Passes Leaf.low Leaf.width
  simp only
  constructor
  · rintro ⟨first, last, all⟩
    refine ⟨fun k => (sign k ).1.1 (all k (by omega)), ?_, ?_⟩
    · exact (sign 0 ).2.1 first
    · exact (sign (Fin.last n) ).2.1 last
  · rintro ⟨all, first, last⟩
    refine ⟨(sign 0 ).2.2 first,
      (sign (Fin.last n) ).2.2 last, fun k inside => ?_⟩
    by_cases low : k ≤ n
    · exact (sign ⟨k, by omega⟩ ).1.2 (all ⟨k, by omega⟩)
    · rw [high k (by omega)]

end Navier.UnitSignCapture.Capacity
