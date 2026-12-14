import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! One binary quotient step uses a doubling only in the branch where its
result is below the modulus. -/

namespace Navier.Arithmetic.ResidueSign

set_option autoImplicit false

/-- The next quotient bit and remainder when dividing `2 * remainder`.
Admission guarantees `remainder < modulus`. -/
def quotientStep (modulus remainder : ℕ) : ℕ × ℕ :=
  let complement := modulus - remainder
  if complement ≤ remainder then (1, remainder - complement) else (0, remainder + remainder)

theorem quotientStep_spec {modulus remainder : ℕ} (canonical : remainder < modulus) :
    let next := quotientStep modulus remainder
    next.1 < 2 ∧ next.2 < modulus ∧ remainder + remainder = next.1 * modulus + next.2 := by
  dsimp only [quotientStep]
  split <;> simp <;> omega

/-- Fractional bits of `a / modulus`, most significant bit first. -/
def quotientBits (modulus a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, a)
  | p + 1 =>
    let state := quotientBits modulus a p
    let next := quotientStep modulus state.2
    (state.1 + state.1 + next.1, next.2)

theorem quotientBits_spec {modulus a : ℕ} (canonical : a < modulus) (p : ℕ) :
    let state := quotientBits modulus a p
    state.1 < 2 ^ p ∧ state.2 < modulus ∧ 2 ^ p * a = state.1 * modulus + state.2 := by
  induction p with
  | zero => simp [quotientBits, canonical]
  | succ p ih =>
    dsimp only at ih ⊢
    obtain ⟨quot_bound, rem_bound, decompose⟩ := ih
    let s := quotientBits modulus a p
    let next := quotientStep modulus s.2
    have ⟨bit_bound, next_bound, step⟩ := quotientStep_spec rem_bound
    change s.1 + s.1 + next.1 < 2 ^ (p + 1) ∧ next.2 < modulus ∧
      2 ^ (p + 1) * a = (s.1 + s.1 + next.1) * modulus + next.2
    refine ⟨?_, next_bound, ?_⟩
    · change s.1 < 2 ^ p at quot_bound
      change next.1 < 2 at bit_bound
      rw [pow_succ]
      omega
    · change 2 ^ p * a = s.1 * modulus + s.2 at decompose
      change s.2 + s.2 = next.1 * modulus + next.2 at step
      calc
        _ = (2 ^ p * a) + (2 ^ p * a) := by rw [pow_succ]; ring
        _ = (s.1 + s.1) * modulus + (s.2 + s.2) := by rw [decompose]; ring
        _ = _ := by rw [step]; ring

/-- Addition modulo the grid with a bounded temporary whenever the inputs
are canonical. -/
def addModulo (modulus left right : ℕ) : ℕ :=
  let complement := modulus - right
  if complement ≤ left then left - complement else left + right

theorem addModulo_spec {modulus left right : ℕ} (hl : left < modulus) (hr : right < modulus) :
    addModulo modulus left right = (left + right) % modulus := by
  dsimp only [addModulo]
  split
  · rw [Nat.mod_eq_sub_mod (by omega : modulus ≤ left + right), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : left + right < modulus)]

theorem fold_addModulo {modulus state : ℕ} (digits : List ℕ) (state_lt : state < modulus)
    (digits_lt : ∀ digit ∈ digits, digit < modulus) :
    digits.foldl (addModulo modulus) state = (state + digits.sum) % modulus := by
  induction digits generalizing state with
  | nil => simp [Nat.mod_eq_of_lt state_lt]
  | cons digit ds ih =>
    have first := addModulo_spec state_lt (digits_lt digit List.mem_cons_self)
    have next : addModulo modulus state digit < modulus := by
      rw [first]
      exact Nat.mod_lt _ (Nat.zero_lt_of_lt state_lt)
    rw [List.foldl_cons, ih next (fun d hd => digits_lt d (List.mem_cons_of_mem digit hd)), first,
      Nat.mod_add_mod, List.sum_cons, Nat.add_assoc]

end Navier.Arithmetic.ResidueSign
