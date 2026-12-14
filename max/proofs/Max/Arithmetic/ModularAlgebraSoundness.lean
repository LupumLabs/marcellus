import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of Common-Factor Zero Witnesses, Principal-Unit Group Law, Brahmagupta Pell Invariance, and General-Dimension Modular Lattices

Completely `Complex`-free, spectral-free, `Padic.log`-free, `ZLattice`-free
soundness theorems backing the Tier-1 `#![no_std]` Rust verifiers in
`crates/max-arith`:

1. `aeval_eq_zero_of_common_factor` and `bezout_zero_witness_unsound`:
   proves soundness of common-factor divisibility `m = g * a, p = g * b` with
   root isolation of `g` inside `[lo, hi]`, and refutes bare Bezout witnesses
   `u * p + v * m = g` via `m = X, p = 1, u = X, g = X` at `α = 0`.
2. `principalUnitOp`, `principal_unit_pow_lift`, and `principal_unit_ratio_sound`
: pure-`ℤ` soundness of the finite principal-unit coordinate group
   law `y ⋆ z = y + z + p^s y z (mod p^k)`, completely removing `Padic.log` from
   the online modular-lattice TCB.
3. `brahmagupta_norm_mul` and `pell_orbit_norm_invariant`:
   proves that checking the seed norm once and the unit norm `+1` once preserves
   `x_n^2 - d y_n^2 = x_0^2 - d y_0^2` at every orbit step without re-squaring.
4. `f_power_bound_6prime_sound`: exact pure-`ℕ` soundness of the
   6-prime base-13 reference-exponent reduction `verify_f_power_bound_6prime`.
5. `modular_lattice_box_general_sound`: arbitrary-dimension `Fin n`
   modular-lattice box exclusion for any primitive kernel vector `c`
   (`∃ u, ∑ c_i u_i = 1`), covering both 3x3 `U256` and 4x4 `U384` verifiers.
-/

namespace Max.Arithmetic.ModularAlgebraSoundness

open scoped BigOperators Matrix

set_option autoImplicit false

/-! ## Section 1: Sound Common-Factor Zero Witness vs Unsound Bare Bezout -/

/-- **Sound Format-A Common-Factor Zero Witness:**
If `m = g * a`, `p = g * b` in `R[X]`, `g` has a root `β ∈ S`, and `m` has at
most one root in `S`, then any root `α ∈ S` of `m` satisfies `p(α) = 0`.
Requires no irreducibility, no squarefreeness, and no GCD. -/
theorem aeval_eq_zero_of_common_factor {R : Type*} [CommRing R]
    (m g p a b : Polynomial R) (S : Set R)
    (hm : m = g * a) (hp : p = g * b)
    (huniq : ∀ x ∈ S, ∀ y ∈ S, m.eval x = 0 → m.eval y = 0 → x = y)
    {β : R} (hβS : β ∈ S) (hβg : g.eval β = 0)
    {α : R} (hαS : α ∈ S) (hαm : m.eval α = 0) :
    p.eval α = 0 := by
  have hβm : m.eval β = 0 := by
    rw [hm, Polynomial.eval_mul, hβg, zero_mul]
  have hαβ : α = β := huniq α hαS β hβS hαm hβm
  rw [hαβ, hp, Polynomial.eval_mul, hβg, zero_mul]

/-- ** Counterexample: Bare Bezout Identity `u * p + v * m = g` is Unsound:**
With `m = X`, `p = 1`, `u = X`, `v = 0`, `g = X` over any nontrivial commutative
ring `R`, we have `u * p + v * m = g`, `m(0) = 0`, and `g(0) = 0`, yet `p(0) = 1 ≠ 0`. -/
theorem bezout_zero_witness_unsound {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ m p u v g : Polynomial R,
      u * p + v * m = g ∧ m.eval 0 = 0 ∧ g.eval 0 = 0 ∧ p.eval 0 ≠ 0 := by
  refine ⟨Polynomial.X, 1, Polynomial.X, 0, Polynomial.X, ?_, ?_, ?_, ?_⟩
  · ring
  · simp
  · simp
  · simp

/-! ## Section 2: Pure-`ℤ` Principal-Unit Coordinate Group Law -/

/-- Finite principal-unit coordinate group law `y ⋆ z = y + z + p^s * y * z` on `ℤ`. -/
def principalUnitOp (p : ℤ) (s : ℕ) (y z : ℤ) : ℤ :=
  y + z + p ^ s * y * z

/-- Repeated group-law power `y^{⋆ n}` on `ℤ` (identity `0`). -/
def principalUnitPow (p : ℤ) (s : ℕ) (y : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => principalUnitOp p s (principalUnitPow p s y n) y

/-- Exact multiplicative homomorphism identity:
`1 + p^s * (y ⋆ z) = (1 + p^s * y) * (1 + p^s * z)` in `ℤ`. -/
theorem principal_unit_op_lift (p : ℤ) (s : ℕ) (y z : ℤ) :
    1 + p ^ s * principalUnitOp p s y z = (1 + p ^ s * y) * (1 + p ^ s * z) := by
  unfold principalUnitOp
  ring

/-- Exact power-lift identity: `(1 + p^s * y)^n = 1 + p^s * (y^{⋆ n})` in `ℤ`. -/
theorem principal_unit_pow_lift (p : ℤ) (s : ℕ) (y : ℤ) (n : ℕ) :
    (1 + p ^ s * y) ^ n = 1 + p ^ s * principalUnitPow p s y n := by
  induction n with
  | zero =>
    simp [principalUnitPow]
  | succ n ih =>
    rw [pow_succ, ih, principalUnitPow, principal_unit_op_lift]

/-- Modular congruence compatibility: if `y ⋆ z` is reduced modulo `p^k`, then
`(1 + p^s * y) * (1 + p^s * z) ≡ 1 + p^s * w [ZMOD p^(k + s)]`. -/
theorem principal_unit_ratio_sound (p : ℤ) (k s : ℕ) (ref tgt y_ref y_tgt : ℤ)
    (t r : ℕ)
    (href : ref ^ t = 1 + p ^ s * y_ref)
    (htgt : tgt ^ t = 1 + p ^ s * y_tgt)
    (hmod : principalUnitPow p s y_ref r ≡ y_tgt [ZMOD p ^ k]) :
    (ref ^ t) ^ r ≡ tgt ^ t [ZMOD p ^ (k + s)] := by
  rw [href, htgt, principal_unit_pow_lift, Int.modEq_iff_dvd]
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod
  refine ⟨m, ?_⟩
  rw [pow_add]
  have h1 : (1 + p ^ s * y_tgt) - (1 + p ^ s * principalUnitPow p s y_ref r) =
      p ^ s * (y_tgt - principalUnitPow p s y_ref r) := by ring
  rw [h1, hm]
  ring

private lemma one_add_mul_pow_mod_sq (M u : ℤ) (q : ℕ) :
    (1 + M * u) ^ q ≡ 1 + (q : ℤ) * M * u [ZMOD M ^ 2] := by
  induction q with
  | zero => simp [Int.ModEq]
  | succ q ih =>
    rw [pow_succ (1 + M * u)]
    have hmul : (1 + M * u) ^ q * (1 + M * u) ≡ (1 + (q : ℤ) * M * u) * (1 + M * u) [ZMOD M ^ 2] :=
      ih.mul_right (1 + M * u)
    have hstep : (1 + (q : ℤ) * M * u) * (1 + M * u) ≡
        1 + ((q + 1 : ℕ) : ℤ) * M * u [ZMOD M ^ 2] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-((q : ℤ) * u ^ 2), ?_⟩
      push_cast
      ring
    exact hmul.trans hstep

private lemma principal_unit_pow_prime_step {p : ℕ} (hp : p.Prime) {s : ℕ}
    (hs : 1 ≤ s) (hs2 : p = 2 → 2 ≤ s) (u : ℤ) (hndvd : ¬ ((p : ℤ) ∣ u)) :
    ∃ u' : ℤ, (1 + (p : ℤ) ^ s * u) ^ p = 1 + (p : ℤ) ^ (s + 1) * u' ∧ ¬ ((p : ℤ) ∣ u') := by
  have hp2 : 2 ≤ p := hp.two_le
  have hbinom : (1 + (p : ℤ) ^ s * u) ^ p =
      ∑ j ∈ Finset.range (p + 1), ((p : ℤ) ^ s * u) ^ j * (p.choose j : ℤ) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have hsplit : ∑ j ∈ Finset.range (p + 1), ((p : ℤ) ^ s * u) ^ j * (p.choose j : ℤ) =
      1 + (p : ℤ) ^ (s + 1) * u +
      ∑ j ∈ (Finset.range (p + 1)).filter (fun j => 2 ≤ j),
        ((p : ℤ) ^ s * u) ^ j * (p.choose j : ℤ) := by
    have h01 : Finset.range (p + 1) =
        insert 0 (insert 1 ((Finset.range (p + 1)).filter (fun j => 2 ≤ j))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]
      omega
    have h0not : (0 : ℕ) ∉ insert 1 ((Finset.range (p + 1)).filter (fun j => 2 ≤ j)) := by
      simp
    have h1not : (1 : ℕ) ∉ (Finset.range (p + 1)).filter (fun j => 2 ≤ j) := by
      simp
    conv_lhs => rw [h01]
    rw [Finset.sum_insert h0not, Finset.sum_insert h1not]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
      Nat.choose_one_right]
    ring
  have hdvd_tail : (p : ℤ) ^ (s + 2) ∣
      ∑ j ∈ (Finset.range (p + 1)).filter (fun j => 2 ≤ j),
        ((p : ℤ) ^ s * u) ^ j * (p.choose j : ℤ) := by
    refine Finset.dvd_sum fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rcases hj with ⟨hjlt, hj2⟩
    rw [mul_pow, ← pow_mul]
    by_cases hjp : j = p
    · rw [hjp]
      have hps : s + 2 ≤ s * p := by
        by_cases hpeq : p = 2
        · have := hs2 hpeq; subst hpeq; omega
        · have hp3 : 3 ≤ p := by omega
          nlinarith
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hps) _) _
    · have hj_lt_p : j < p := by omega
      have hchoose : (p : ℤ) ∣ (p.choose j : ℤ) := by
        exact_mod_cast hp.dvd_choose_self (by omega) hj_lt_p
      have hjs : s + 1 ≤ s * j := by nlinarith
      have hpow : (p : ℤ) ^ (s + 1) ∣ (p : ℤ) ^ (s * j) := pow_dvd_pow (p : ℤ) hjs
      have hprod : (p : ℤ) ^ (s + 1) * (p : ℤ) ∣
          (p : ℤ) ^ (s * j) * (p.choose j : ℤ) := mul_dvd_mul hpow hchoose
      have hre : (p : ℤ) ^ (s + 2) ∣ (p : ℤ) ^ (s * j) * u ^ j * (p.choose j : ℤ) := by
        rw [show (p : ℤ) ^ (s + 2) = (p : ℤ) ^ (s + 1) * (p : ℤ) by rw [pow_succ]]
        rw [show (p : ℤ) ^ (s * j) * u ^ j * (p.choose j : ℤ) =
            (p : ℤ) ^ (s * j) * (p.choose j : ℤ) * u ^ j by ring]
        exact dvd_mul_of_dvd_left hprod _
      exact hre
  obtain ⟨w, hw⟩ := hdvd_tail
  refine ⟨u + (p : ℤ) * w, ?_, ?_⟩
  · rw [hbinom, hsplit, hw]
    ring
  · intro hdiv
    have hpw : (p : ℤ) ∣ (p : ℤ) * w := dvd_mul_right _ _
    exact hndvd ((dvd_add_left hpw).mp hdiv)

/-- **Lifting-The-Exponent (Exact Principal-Unit Power):**
For prime `p`, `s ≥ 1` (`s ≥ 2` when `p = 2`), and `p ∤ u`, raising `1 + p^s u`
to the `p^m`-th power yields `1 + p^(s + m) u_m` with `p ∤ u_m`. -/
theorem principal_unit_pow_prime_pow {p : ℕ} (hp : p.Prime) {s : ℕ}
    (hs : 1 ≤ s) (hs2 : p = 2 → 2 ≤ s) (u : ℤ) (hndvd : ¬ ((p : ℤ) ∣ u)) (m : ℕ) :
    ∃ u_m : ℤ, (1 + (p : ℤ) ^ s * u) ^ (p ^ m) = 1 + (p : ℤ) ^ (s + m) * u_m ∧
      ¬ ((p : ℤ) ∣ u_m) := by
  induction m with
  | zero => exact ⟨u, by simp, hndvd⟩
  | succ m ih =>
    obtain ⟨u_m, hval, hnd⟩ := ih
    have hsm : 1 ≤ s + m := by omega
    have hsm2 : p = 2 → 2 ≤ s + m := fun h => by have := hs2 h; omega
    obtain ⟨u_next, hstep, hnd_next⟩ := principal_unit_pow_prime_step hp hsm hsm2 u_m hnd
    refine ⟨u_next, ?_, hnd_next⟩
    rw [pow_succ, pow_mul, hval, hstep, add_assoc]

/-- **Exact Order of the Reference Principal Unit:**
If `p` is prime, `s ≥ 1` (`s ≥ 2` for `p = 2`), and `p ∤ u`, then
`p^(k + s) ∣ (1 + p^s u)^n - 1` implies `p^k ∣ n` in `ℤ`. -/
theorem principal_unit_exact_order_dvd {p : ℕ} (hp : p.Prime) {s : ℕ}
    (hs : 1 ≤ s) (hs2 : p = 2 → 2 ≤ s) (u : ℤ) (hndvd : ¬ ((p : ℤ) ∣ u))
    (k n : ℕ) (hdvd : (p : ℤ) ^ (k + s) ∣ (1 + (p : ℤ) ^ s * u) ^ n - 1) :
    (p : ℤ) ^ k ∣ (n : ℤ) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hdvd_prev : (p : ℤ) ^ (k + s) ∣ (1 + (p : ℤ) ^ s * u) ^ n - 1 :=
      dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hdvd
    have hpk_int : (p : ℤ) ^ k ∣ (n : ℤ) := ih n hdvd_prev
    have hpk_nat : p ^ k ∣ n := by exact_mod_cast hpk_int
    obtain ⟨q, rfl⟩ := hpk_nat
    obtain ⟨u_k, huk_eq, huk_ndvd⟩ := principal_unit_pow_prime_pow hp hs hs2 u hndvd k
    have hmod_sq : (1 + (p : ℤ) ^ (s + k) * u_k) ^ q ≡
        1 + (q : ℤ) * (p : ℤ) ^ (s + k) * u_k [ZMOD ((p : ℤ) ^ (s + k)) ^ 2] :=
      one_add_mul_pow_mod_sq ((p : ℤ) ^ (s + k)) u_k q
    have hsq_dvd : (p : ℤ) ^ (k + 1 + s) ∣ ((p : ℤ) ^ (s + k)) ^ 2 := by
      rw [← pow_mul]
      exact pow_dvd_pow (p : ℤ) (by omega)
    have hmod_k1 : (1 + (p : ℤ) ^ (s + k) * u_k) ^ q ≡
        1 + (q : ℤ) * (p : ℤ) ^ (s + k) * u_k [ZMOD (p : ℤ) ^ (k + 1 + s)] :=
      hmod_sq.of_dvd hsq_dvd
    have hdiff_dvd : (p : ℤ) ^ (k + 1 + s) ∣
        (1 + (p : ℤ) ^ (s + k) * u_k) ^ q - 1 := by
      rwa [pow_mul, huk_eq] at hdvd
    have hlin_dvd : (p : ℤ) ^ (k + 1 + s) ∣ (q : ℤ) * (p : ℤ) ^ (s + k) * u_k := by
      have h1 : (p : ℤ) ^ (k + 1 + s) ∣
          (1 + (q : ℤ) * (p : ℤ) ^ (s + k) * u_k) - (1 + (p : ℤ) ^ (s + k) * u_k) ^ q :=
        Int.modEq_iff_dvd.mp hmod_k1
      have h2 := dvd_add h1 hdiff_dvd
      simpa [sub_add_sub_cancel] using h2
    have hfactor : (p : ℤ) ^ (k + 1 + s) = (p : ℤ) ^ (s + k) * (p : ℤ) := by
      rw [← pow_succ]; congr 1; omega
    have hp_pos : (0 : ℤ) < (p : ℤ) ^ (s + k) := pow_pos (by exact_mod_cast hp.pos) _
    have hlin_dvd' : (p : ℤ) ^ (s + k) * (p : ℤ) ∣ (p : ℤ) ^ (s + k) * ((q : ℤ) * u_k) := by
      rw [← hfactor]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hlin_dvd
    have hp_dvd_qu : (p : ℤ) ∣ (q : ℤ) * u_k :=
      (mul_dvd_mul_iff_left (ne_of_gt hp_pos)).mp hlin_dvd'
    have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp_dvd_q : (p : ℤ) ∣ (q : ℤ) :=
      (hp_prime_int.dvd_or_dvd hp_dvd_qu).resolve_right huk_ndvd
    push_cast
    rw [pow_succ]
    exact mul_dvd_mul_left ((p : ℤ) ^ k) hp_dvd_q

/-- **Valuation-to-Kernel Implication for Principal-Unit Ratios:**
Given a prime `p`, precision `k ≥ 1`, valuation `s ≥ 1` (`s ≥ 2` when `p = 2`),
reference base `ref` and target bases `b1, b2` all coprime to `p` with verified
principal-unit discrete-log ratios `r1, r2 (mod p^k)` (`t = 2` for `p = 2`,
`t = p - 1` for odd `p`), any difference
`A - B = ref^a0 * b1^a1 * b2^a2 - ref^c0 * b1^c1 * b2^c2` divisible by
`p^(cutoff + 1)` (where `cutoff = k + s - 2` for `p = 2` and `k + s - 1` for
odd `p`, so `cutoff + 1 = k + s - 1` for `p = 2` and `k + s` for odd `p`) forces
the signed exponent vector `(a0 - c0, a1 - c1, a2 - c2)` into the modular kernel
`(a0 - c0) + r1 * (a1 - c1) + r2 * (a2 - c2) ≡ 0 [ZMOD p^k]`. -/
theorem principal_unit_high_val_mem_kernel {p : ℕ} (hp : p.Prime) {k s : ℕ}
    (hs : 1 ≤ s) (hs2 : p = 2 → 2 ≤ s)
    (ref b1 b2 u0 u1 u2 : ℤ) (r1 r2 : ℕ) (a0 a1 a2 c0 c1 c2 : ℕ)
    (hndvd_ref : ¬ ((p : ℤ) ∣ ref)) (hndvd_b1 : ¬ ((p : ℤ) ∣ b1)) (hndvd_b2 : ¬ ((p : ℤ) ∣ b2))
    (hndvd_u0 : ¬ ((p : ℤ) ∣ u0))
    (href : ref ^ (if p = 2 then 2 else p - 1) = 1 + (p : ℤ) ^ s * u0)
    (hb1 : b1 ^ (if p = 2 then 2 else p - 1) = 1 + (p : ℤ) ^ s * u1)
    (hb2 : b2 ^ (if p = 2 then 2 else p - 1) = 1 + (p : ℤ) ^ s * u2)
    (hr1 : principalUnitPow (p : ℤ) s u0 r1 ≡ u1 [ZMOD (p : ℤ) ^ k])
    (hr2 : principalUnitPow (p : ℤ) s u0 r2 ≡ u2 [ZMOD (p : ℤ) ^ k])
    (hval : (p : ℤ) ^ (k + s - if p = 2 then 1 else 0) ∣
      ref ^ a0 * b1 ^ a1 * b2 ^ a2 - ref ^ c0 * b1 ^ c1 * b2 ^ c2) :
    (p : ℤ) ^ k ∣
      ((a0 : ℤ) - c0) + (r1 : ℤ) * ((a1 : ℤ) - c1) + (r2 : ℤ) * ((a2 : ℤ) - c2) := by
  set t : ℕ := if p = 2 then 2 else p - 1
  set A : ℤ := ref ^ a0 * b1 ^ a1 * b2 ^ a2
  set B : ℤ := ref ^ c0 * b1 ^ c1 * b2 ^ c2
  have hAtBt : (p : ℤ) ^ (k + s) ∣ A ^ t - B ^ t := by
    by_cases hp2 : p = 2
    · have ht2 : t = 2 := if_pos hp2
      have hval2 : (2 : ℤ) ^ (k + s - 1) ∣ A - B := by simpa [hp2] using hval
      have hpZ : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
      have hodd_pow : ∀ (x : ℤ) (n : ℕ), ¬ ((2 : ℤ) ∣ x) → ¬ ((2 : ℤ) ∣ x ^ n) := fun x n hx =>
        fun hd => hx (hpZ.dvd_of_dvd_pow hd)
      have hodd_mul : ∀ x y : ℤ, ¬ ((2 : ℤ) ∣ x) → ¬ ((2 : ℤ) ∣ y) → ¬ ((2 : ℤ) ∣ x * y) :=
        fun x y hx hy hd => (hpZ.dvd_or_dvd hd).elim hx hy
      have hA_odd : ¬ ((2 : ℤ) ∣ A) := by
        apply hodd_mul
        · apply hodd_mul
          · exact hodd_pow ref a0 (by simpa [hp2] using hndvd_ref)
          · exact hodd_pow b1 a1 (by simpa [hp2] using hndvd_b1)
        · exact hodd_pow b2 a2 (by simpa [hp2] using hndvd_b2)
      have hB_odd : ¬ ((2 : ℤ) ∣ B) := by
        apply hodd_mul
        · apply hodd_mul
          · exact hodd_pow ref c0 (by simpa [hp2] using hndvd_ref)
          · exact hodd_pow b1 c1 (by simpa [hp2] using hndvd_b1)
        · exact hodd_pow b2 c2 (by simpa [hp2] using hndvd_b2)
      have hA_mod : A % 2 = 1 := by omega
      have hB_mod : B % 2 = 1 := by omega
      have hsum_even : (2 : ℤ) ∣ A + B := by omega
      have hprod : (2 : ℤ) ^ (k + s - 1) * 2 ∣ (A - B) * (A + B) :=
        mul_dvd_mul hval2 hsum_even
      have hks : k + s - 1 + 1 = k + s := by have := hs2 hp2; omega
      rw [hp2, ht2, show A ^ 2 - B ^ 2 = (A - B) * (A + B) by ring, ← hks, pow_succ]
      exact hprod
    · have hval_odd : (p : ℤ) ^ (k + s) ∣ A - B := by simpa [hp2] using hval
      have hmodAB : B ≡ A [ZMOD (p : ℤ) ^ (k + s)] := Int.modEq_iff_dvd.mpr hval_odd
      exact Int.modEq_iff_dvd.mp (hmodAB.pow t)
  have hmod1 : (ref ^ t) ^ r1 ≡ b1 ^ t [ZMOD (p : ℤ) ^ (k + s)] :=
    principal_unit_ratio_sound (p : ℤ) k s ref b1 u0 u1 t r1 href hb1 hr1
  have hmod2 : (ref ^ t) ^ r2 ≡ b2 ^ t [ZMOD (p : ℤ) ^ (k + s)] :=
    principal_unit_ratio_sound (p : ℤ) k s ref b2 u0 u2 t r2 href hb2 hr2
  set NA : ℕ := a0 + r1 * a1 + r2 * a2
  set NB : ℕ := c0 + r1 * c1 + r2 * c2
  have hA_cong : (ref ^ t) ^ NA ≡ A ^ t [ZMOD (p : ℤ) ^ (k + s)] := by
    have hA_expand : A ^ t = (ref ^ t) ^ a0 * (b1 ^ t) ^ a1 * (b2 ^ t) ^ a2 := by
      dsimp only [A]; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_comm a0 t, mul_comm a1 t, mul_comm a2 t, pow_mul, pow_mul, pow_mul]
    rw [hA_expand]
    have hNA_expand : (ref ^ t) ^ NA =
        (ref ^ t) ^ a0 * ((ref ^ t) ^ r1) ^ a1 * ((ref ^ t) ^ r2) ^ a2 := by
      dsimp only [NA]; rw [pow_add, pow_add, pow_mul, pow_mul]
    rw [hNA_expand]
    exact ((Int.ModEq.refl _).mul (hmod1.pow a1)).mul (hmod2.pow a2)
  have hB_cong : (ref ^ t) ^ NB ≡ B ^ t [ZMOD (p : ℤ) ^ (k + s)] := by
    have hB_expand : B ^ t = (ref ^ t) ^ c0 * (b1 ^ t) ^ c1 * (b2 ^ t) ^ c2 := by
      dsimp only [B]; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_comm c0 t, mul_comm c1 t, mul_comm c2 t, pow_mul, pow_mul, pow_mul]
    rw [hB_expand]
    have hNB_expand : (ref ^ t) ^ NB =
        (ref ^ t) ^ c0 * ((ref ^ t) ^ r1) ^ c1 * ((ref ^ t) ^ r2) ^ c2 := by
      dsimp only [NB]; rw [pow_add, pow_add, pow_mul, pow_mul]
    rw [hNB_expand]
    exact ((Int.ModEq.refl _).mul (hmod1.pow c1)).mul (hmod2.pow c2)
  have hAB_cong : A ^ t ≡ B ^ t [ZMOD (p : ℤ) ^ (k + s)] := by
    rw [Int.modEq_iff_dvd]
    simpa [neg_sub] using dvd_neg.mpr hAtBt
  have hNANB : (ref ^ t) ^ NA ≡ (ref ^ t) ^ NB [ZMOD (p : ℤ) ^ (k + s)] :=
    (hA_cong.trans hAB_cong).trans hB_cong.symm
  have hcop : IsCoprime ((p : ℤ) ^ (k + s)) (ref ^ t) := by
    have hp_cop : IsCoprime (p : ℤ) ref :=
      (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd_ref
    exact (hp_cop.pow_left).pow_right
  have hlin_eq : ((a0 : ℤ) - c0) + (r1 : ℤ) * ((a1 : ℤ) - c1) + (r2 : ℤ) * ((a2 : ℤ) - c2) =
      (NA : ℤ) - (NB : ℤ) := by
    dsimp only [NA, NB]; push_cast; ring
  rw [hlin_eq]
  rcases le_total NB NA with hle | hle
  · have hdvd_prod : (p : ℤ) ^ (k + s) ∣ (ref ^ t) ^ NB * ((ref ^ t) ^ (NA - NB) - 1) := by
      have h1 : (p : ℤ) ^ (k + s) ∣ (ref ^ t) ^ NB - (ref ^ t) ^ NA :=
        Int.modEq_iff_dvd.mp hNANB
      have h2 : (ref ^ t) ^ NB * ((ref ^ t) ^ (NA - NB) - 1) =
          -((ref ^ t) ^ NB - (ref ^ t) ^ NA) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hle]; ring
      rw [h2]
      exact dvd_neg.mpr h1
    have hdvd_diff : (p : ℤ) ^ (k + s) ∣ (1 + (p : ℤ) ^ s * u0) ^ (NA - NB) - 1 := by
      rw [← href]
      exact (hcop.pow_right).dvd_of_dvd_mul_left hdvd_prod
    have hpk := principal_unit_exact_order_dvd hp hs hs2 u0 hndvd_u0 k (NA - NB) hdvd_diff
    rwa [Nat.cast_sub hle] at hpk
  · have hdvd_prod : (p : ℤ) ^ (k + s) ∣ (ref ^ t) ^ NA * ((ref ^ t) ^ (NB - NA) - 1) := by
      have h1 : (p : ℤ) ^ (k + s) ∣ (ref ^ t) ^ NB - (ref ^ t) ^ NA :=
        Int.modEq_iff_dvd.mp hNANB
      have h2 : (ref ^ t) ^ NA * ((ref ^ t) ^ (NB - NA) - 1) =
          (ref ^ t) ^ NB - (ref ^ t) ^ NA := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hle]
      rw [h2]
      exact h1
    have hdvd_diff : (p : ℤ) ^ (k + s) ∣ (1 + (p : ℤ) ^ s * u0) ^ (NB - NA) - 1 := by
      rw [← href]
      exact (hcop.pow_right).dvd_of_dvd_mul_left hdvd_prod
    have hpk := principal_unit_exact_order_dvd hp hs hs2 u0 hndvd_u0 k (NB - NA) hdvd_diff
    rw [Nat.cast_sub hle] at hpk
    simpa [neg_sub] using dvd_neg.mpr hpk

/-! ## Section 3: Brahmagupta Norm Invariance for Wide Pell Orbits -/

/-- Quadratic Pell norm `x^2 - d * y^2` on `ℤ × ℤ`. -/
def pellNorm (d x y : ℤ) : ℤ :=
  x ^ 2 - d * y ^ 2

/-- Single Pell orbit step `(x, y) ↦ (x * u + d * y * v, x * v + y * u)`. -/
def pellStep (d u v : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * u + d * p.2 * v, p.1 * v + p.2 * u)

/-- Exact Brahmagupta identity `N_d(pellStep d u v p) = N_d(p) * N_d(u, v)`. -/
theorem brahmagupta_norm_mul (d u v x y : ℤ) :
    pellNorm d (x * u + d * y * v) (x * v + y * u) = pellNorm d x y * pellNorm d u v := by
  unfold pellNorm
  ring

/-- **Brahmagupta Orbit Invariance:**
If the seed `(x_0, y_0)` has norm `N` and the unit `(u, v)` has norm `+1`, then
every iterate `(pellStep d u v)^[n] (x_0, y_0)` automatically has norm `N`,
eliminating per-step `x_n^2` re-squaring in `verify_pell_orbit_u256`. -/
theorem pell_orbit_norm_invariant (d u v N : ℤ) (p0 : ℤ × ℤ)
    (hseed : pellNorm d p0.1 p0.2 = N)
    (hunit : pellNorm d u v = 1) (n : ℕ) :
    let pn := (pellStep d u v)^[n] p0
    pellNorm d pn.1 pn.2 = N := by
  induction n with
  | zero => exact hseed
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [pellStep]
    rw [brahmagupta_norm_mul, ih, hunit, mul_one]

/-! ## Section 4: Six-Prime Base-13 Reference-Exponent Soundness -/

private lemma pow_le_of_base_lt {a b c d : ℕ} (h : a ^ b < c ^ d) (m : ℕ) :
    a ^ (b * m) ≤ c ^ (d * m) := by
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (le_of_lt h) m

private lemma pow_lt_of_base_lt_pos {a b c d m : ℕ} (h : a ^ b < c ^ d) (hm : 0 < m) :
    a ^ (b * m) < c ^ (d * m) := by
  rw [pow_mul, pow_mul]
  exact Nat.pow_lt_pow_left h (Nat.ne_of_gt hm)

/-- **Six-Prime `f`-Power Bound Soundness (`verify_f_power_bound_6prime`):**
From `2^a 3^b 5^c` and `7^d 11^e` bounded by `(a_cap..e_cap)` and the two
cleared LCM inequalities matching `verify_f_power_bound_6prime`, proves
`13^f ≤ 2 * max(2^a 3^b 5^c, 7^d 11^e) → f ≤ f_cap` using exact strict base-13
inequalities `2^37 < 13^10`, `3^7 < 13^3`, `5^43 < 13^27`, `7^25 < 13^19`,
and `11^31 < 13^29`. -/
theorem f_power_bound_6prime_sound
    {a b c d e f a_cap b_cap c_cap d_cap e_cap f_cap : ℕ}
    (ha : a ≤ a_cap) (hb : b ≤ b_cap) (hc : c ≤ c_cap) (hd : d ≤ d_cap) (he : e ≤ e_cap)
    (hleft : 3010 * (a_cap + 1) + 4773 * b_cap + 6993 * c_cap ≤ 11137 * (f_cap + 1))
    (hright : 7750 + 21793 * d_cap + 26825 * e_cap ≤ 28675 * (f_cap + 1))
    (hsum : 13 ^ f ≤ 2 * max (2 ^ a * 3 ^ b * 5 ^ c) (7 ^ d * 11 ^ e)) :
    f ≤ f_cap := by
  have h2 : (2 : ℕ) ^ 37 < 13 ^ 10 := by norm_num
  have h3 : (3 : ℕ) ^ 7 < 13 ^ 3 := by norm_num
  have h5 : (5 : ℕ) ^ 43 < 13 ^ 27 := by norm_num
  have h7 : (7 : ℕ) ^ 25 < 13 ^ 19 := by norm_num
  have h11 : (11 : ℕ) ^ 31 < 13 ^ 29 := by norm_num
  have hA_lt : 2 * (2 ^ a * 3 ^ b * 5 ^ c) < 13 ^ (f_cap + 1) := by
    let M1 : ℕ := 11137
    have hM1_2 : (a + 1) * M1 = 37 * (301 * (a + 1)) := by dsimp [M1]; ring
    have hM1_3 : b * M1 = 7 * (1591 * b) := by dsimp [M1]; ring
    have hM1_5 : c * M1 = 43 * (259 * c) := by dsimp [M1]; ring
    have hpow_lt : (2 * (2 ^ a * 3 ^ b * 5 ^ c)) ^ M1 < (13 ^ (f_cap + 1)) ^ M1 := by
      have h1 : 2 * (2 ^ a * 3 ^ b * 5 ^ c) = 2 ^ (a + 1) * 3 ^ b * 5 ^ c := by ring
      rw [h1, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      have h2m : 2 ^ ((a + 1) * M1) < 13 ^ (3010 * (a + 1)) := by
        have he2 : 10 * (301 * (a + 1)) = 3010 * (a + 1) := by ring
        rw [hM1_2, ← he2]
        exact pow_lt_of_base_lt_pos h2 (by omega)
      have h3m : 3 ^ (b * M1) ≤ 13 ^ (4773 * b) := by
        have he3 : 3 * (1591 * b) = 4773 * b := by ring
        rw [hM1_3, ← he3]
        exact pow_le_of_base_lt h3 (1591 * b)
      have h5m : 5 ^ (c * M1) ≤ 13 ^ (6993 * c) := by
        have he5 : 27 * (259 * c) = 6993 * c := by ring
        rw [hM1_5, ← he5]
        exact pow_le_of_base_lt h5 (259 * c)
      have hprod :
          2 ^ ((a + 1) * M1) * 3 ^ (b * M1) * 5 ^ (c * M1) <
            13 ^ (3010 * (a + 1)) * 13 ^ (4773 * b) * 13 ^ (6993 * c) := by
        have h12 : 2 ^ ((a + 1) * M1) * 3 ^ (b * M1) <
            13 ^ (3010 * (a + 1)) * 13 ^ (4773 * b) :=
          Nat.mul_lt_mul_of_lt_of_le' h2m h3m (by positivity)
        exact Nat.mul_lt_mul_of_lt_of_le' h12 h5m (by positivity)
      have hexp : 3010 * (a + 1) + 4773 * b + 6993 * c ≤ (f_cap + 1) * M1 := by
        dsimp [M1]; nlinarith
      calc 2 ^ ((a + 1) * M1) * 3 ^ (b * M1) * 5 ^ (c * M1)
          < 13 ^ (3010 * (a + 1)) * 13 ^ (4773 * b) * 13 ^ (6993 * c) := hprod
        _ = 13 ^ (3010 * (a + 1) + 4773 * b + 6993 * c) := by rw [← pow_add, ← pow_add]
        _ ≤ 13 ^ ((f_cap + 1) * M1) := Nat.pow_le_pow_right (by norm_num) hexp
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (Nat.pow_le_pow_left hge M1) hpow_lt
  have hB_lt : 2 * (7 ^ d * 11 ^ e) < 13 ^ (f_cap + 1) := by
    let M2 : ℕ := 28675
    have hM2_2 : M2 = 37 * 775 := rfl
    have hM2_7 : d * M2 = 25 * (1147 * d) := by dsimp [M2]; ring
    have hM2_11 : e * M2 = 31 * (925 * e) := by dsimp [M2]; ring
    have hpow_lt : (2 * (7 ^ d * 11 ^ e)) ^ M2 < (13 ^ (f_cap + 1)) ^ M2 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have h2m : 2 ^ M2 < 13 ^ 7750 := by
        have he2 : 10 * 775 = 7750 := rfl
        rw [hM2_2, ← he2]
        exact pow_lt_of_base_lt_pos h2 (by omega)
      have h7m : 7 ^ (d * M2) ≤ 13 ^ (21793 * d) := by
        have he7 : 19 * (1147 * d) = 21793 * d := by ring
        rw [hM2_7, ← he7]
        exact pow_le_of_base_lt h7 (1147 * d)
      have h11m : 11 ^ (e * M2) ≤ 13 ^ (26825 * e) := by
        have he11 : 29 * (925 * e) = 26825 * e := by ring
        rw [hM2_11, ← he11]
        exact pow_le_of_base_lt h11 (925 * e)
      have hprod :
          2 ^ M2 * (7 ^ (d * M2) * 11 ^ (e * M2)) <
            13 ^ 7750 * (13 ^ (21793 * d) * 13 ^ (26825 * e)) := by
        have h711 : 7 ^ (d * M2) * 11 ^ (e * M2) ≤
            13 ^ (21793 * d) * 13 ^ (26825 * e) :=
          Nat.mul_le_mul h7m h11m
        exact Nat.mul_lt_mul_of_lt_of_le' h2m h711 (by positivity)
      have hexp : 7750 + 21793 * d + 26825 * e ≤ (f_cap + 1) * M2 := by
        dsimp [M2]; nlinarith
      calc 2 ^ M2 * (7 ^ (d * M2) * 11 ^ (e * M2))
          < 13 ^ 7750 * (13 ^ (21793 * d) * 13 ^ (26825 * e)) := hprod
        _ = 13 ^ (7750 + 21793 * d + 26825 * e) := by rw [← pow_add, ← pow_add, add_assoc]
        _ ≤ 13 ^ ((f_cap + 1) * M2) := Nat.pow_le_pow_right (by norm_num) hexp
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (Nat.pow_le_pow_left hge M2) hpow_lt
  have hf_lt : 13 ^ f < 13 ^ (f_cap + 1) := by
    have hmax : 2 * max (2 ^ a * 3 ^ b * 5 ^ c) (7 ^ d * 11 ^ e) < 13 ^ (f_cap + 1) := by
      rcases le_total (2 ^ a * 3 ^ b * 5 ^ c) (7 ^ d * 11 ^ e) with hle | hle
      · rw [max_eq_right hle]; exact hB_lt
      · rw [max_eq_left hle]; exact hA_lt
    exact lt_of_le_of_lt hsum hmax
  have hlt : f < f_cap + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 13)).mp hf_lt
  omega

/-! ## Section 5: General `n`-Dimensional Unit-Lead Modular-Lattice Exclusion -/

/-- **General `(n + 1)`-Dimensional Pure-Integer Modular-Lattice Box Exclusion:**
Let `q ≥ 2`, `c : Fin (n + 1) → ℤ` have unit leading coordinate `c 0 = 1`
(matching `verify_modular_lattice_box_3x3_u256` and the `lattice_wide.cpp`),
and `B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ` have every row in `ker(c) mod q`
with `|det B| = q`. Then every `x ∈ ker(c) mod q` lies in the exact integer row
span `ℤ^(n+1) B`, so verifying that every nonzero `z` in the dual `L^1` box
`|z_j| ≤ C_j` escapes `Box(H)` proves `ker(c) mod q ∩ Box(H) = {0}` in ANY
dimension `n + 1` (covering both 3x3 `U256` and 4x4 `U384` verifiers) with zero
`ZLattice`, `ZMod`, `Real`, or `Complex` imports. -/
theorem modular_lattice_box_general_sound {n : ℕ}
    {q : ℤ} (hq : 1 < q)
    (c : Fin (n + 1) → ℤ) (hc0 : c 0 = 1)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hker : ∀ r : Fin (n + 1), q ∣ ∑ j : Fin (n + 1), B r j * c j)
    (hdet : |B.det| = q)
    (H C : Fin (n + 1) → ℤ)
    (hC : ∀ j : Fin (n + 1), ∑ i : Fin (n + 1), H i * |(B.adjugate) i j| < (C j + 1) * q)
    (hscan : ∀ z : Fin (n + 1) → ℤ, (∀ j : Fin (n + 1), |z j| ≤ C j) → (∃ j, z j ≠ 0) →
      ∃ i : Fin (n + 1), H i < |∑ j : Fin (n + 1), z j * B j i|)
    (x : Fin (n + 1) → ℤ)
    (hx_ker : q ∣ ∑ i : Fin (n + 1), x i * c i)
    (hx_box : ∀ i : Fin (n + 1), |x i| ≤ H i) :
    ∀ i : Fin (n + 1), x i = 0 := by
  -- Canonical lower-triangular basis `C0` of `ker(c) mod q`:
  -- row 0 is `(q, 0, ..., 0)`, row `i ≠ 0` is `(-c i, ..., 1 at col i, ...)`.
  let C0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j =>
      if j = 0 then (if i = 0 then q else -c i)
      else (if i = j then 1 else 0)
  have hC0_lt : C0.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    change C0 i j = 0
    simp only [C0, Matrix.of_apply]
    have hj0 : j ≠ 0 := by
      intro h0
      subst h0
      exact not_lt_of_ge (Fin.zero_le i) hij'
    have hij_ne : i ≠ j := ne_of_lt hij'
    simp [hj0, hij_ne]
  have hC0_det : C0.det = q := by
    rw [Matrix.det_of_lowerTriangular C0 hC0_lt]
    rw [Fin.prod_univ_succ]
    have h0 : C0 0 0 = q := by simp [C0]
    have hrest : ∀ k : Fin n, C0 k.succ k.succ = 1 := fun k => by
      simp [C0, Fin.succ_ne_zero]
    rw [h0, Finset.prod_eq_one (fun k _ => hrest k), mul_one]
  -- Express every row of `B` as an integer combination of rows of `C0`: `B = T * C0`.
  have hker_quot : ∀ r : Fin (n + 1), ∃ k : ℤ, ∑ j : Fin (n + 1), B r j * c j = q * k := hker
  choose t0 ht0 using hker_quot
  let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun r k => if k = 0 then t0 r else B r k
  have hB_eq : B = T * C0 := by
    ext r j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    by_cases hj0 : j = 0
    · subst hj0
      have hfirst : T r 0 * C0 0 0 = t0 r * q := by simp [T, C0]
      have hrest : ∑ k : Fin n, T r k.succ * C0 k.succ 0 =
          ∑ k : Fin n, B r k.succ * (-c k.succ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [T, C0, Fin.succ_ne_zero]
      rw [hfirst, hrest]
      have hsum := ht0 r
      rw [Fin.sum_univ_succ, hc0, mul_one] at hsum
      have hneg : ∑ k : Fin n, B r k.succ * (-c k.succ) =
          -(∑ k : Fin n, B r k.succ * c k.succ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hneg]
      linarith
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
      have hfirst : T r 0 * C0 0 j'.succ = 0 := by
        simp [T, C0, Fin.succ_ne_zero, (Fin.succ_ne_zero j').symm]
      rw [hfirst, zero_add]
      rw [Finset.sum_eq_single j']
      · simp [T, C0, Fin.succ_ne_zero]
      · intro k _ hne
        have hne' : k.succ ≠ j'.succ := fun h => hne (Fin.succ_injective _ h)
        simp [T, C0, Fin.succ_ne_zero, hne']
      · intro habs; exact False.elim (habs (Finset.mem_univ j'))
  -- From `|det(T)| * q = |det(B)| = q` we get `T.det * T.det = 1`, so `C0 = (T.det • T.adjugate) * B`.
  have hTdet_abs : |T.det| = 1 := by
    have hmul : |T.det| * q = q := by
      have h1 : B.det = T.det * C0.det := by rw [hB_eq, Matrix.det_mul]
      rw [h1, hC0_det, abs_mul, abs_of_pos (by linarith : (0 : ℤ) < q)] at hdet
      exact hdet
    nlinarith
  have hTdet_sq : T.det * T.det = 1 := by
    have h := sq_abs T.det
    rw [hTdet_abs, one_pow] at h
    linarith [sq T.det]
  have hC0_from_B : (T.det • T.adjugate) * B = C0 := by
    calc (T.det • T.adjugate) * B
        = (T.det • T.adjugate) * (T * C0) := by rw [hB_eq]
      _ = ((T.det • T.adjugate) * T) * C0 := by rw [Matrix.mul_assoc]
      _ = (T.det • (T.adjugate * T)) * C0 := by rw [Matrix.smul_mul]
      _ = (T.det • (T.det • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ))) * C0 := by
            rw [Matrix.adjugate_mul]
      _ = ((T.det * T.det) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)) * C0 := by
            rw [smul_smul]
      _ = C0 := by rw [hTdet_sq, one_smul, Matrix.one_mul]
  -- Express `x` in `ker(c) mod q` as `w ᵥ* C0`, hence `x = z ᵥ* B` for integer `z`.
  obtain ⟨wx0, hwx0⟩ := hx_ker
  let w : Fin (n + 1) → ℤ := fun k => if k = 0 then wx0 else x k
  have hx_C0 : ∀ j : Fin (n + 1), x j = ∑ k : Fin (n + 1), w k * C0 k j := by
    intro j
    rw [Fin.sum_univ_succ]
    by_cases hj0 : j = 0
    · subst hj0
      have hfirst : w 0 * C0 0 0 = wx0 * q := by simp [w, C0]
      have hrest : ∑ k : Fin n, w k.succ * C0 k.succ 0 =
          -(∑ k : Fin n, x k.succ * c k.succ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [w, C0, Fin.succ_ne_zero]
      rw [hfirst, hrest]
      rw [Fin.sum_univ_succ, hc0, mul_one] at hwx0
      linarith
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
      have hfirst : w 0 * C0 0 j'.succ = 0 := by
        simp [w, C0, Fin.succ_ne_zero, (Fin.succ_ne_zero j').symm]
      rw [hfirst, zero_add]
      rw [Finset.sum_eq_single j']
      · simp [w, C0, Fin.succ_ne_zero]
      · intro k _ hne
        have hne' : k.succ ≠ j'.succ := fun h => hne (Fin.succ_injective _ h)
        simp [w, C0, Fin.succ_ne_zero, hne']
      · intro habs; exact False.elim (habs (Finset.mem_univ j'))
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := T.det • T.adjugate
  let z : Fin (n + 1) → ℤ := fun j => ∑ k : Fin (n + 1), w k * M k j
  have hx_B : ∀ i : Fin (n + 1), x i = ∑ j : Fin (n + 1), z j * B j i := by
    intro i
    rw [hx_C0 i]
    have hMB : ∀ k : Fin (n + 1), C0 k i = ∑ j : Fin (n + 1), M k j * B j i := fun k => by
      have h := congrFun (congrFun hC0_from_B.symm k) i
      simpa [M, Matrix.mul_apply] using h
    calc ∑ k : Fin (n + 1), w k * C0 k i
        = ∑ k : Fin (n + 1), w k * ∑ j : Fin (n + 1), M k j * B j i := by
            refine Finset.sum_congr rfl fun k _ => by rw [hMB k]
      _ = ∑ k : Fin (n + 1), ∑ j : Fin (n + 1), (w k * M k j) * B j i := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), (w k * M k j) * B j i := Finset.sum_comm
      _ = ∑ j : Fin (n + 1), z j * B j i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [z]
            rw [Finset.sum_mul]
  -- Bound `|z j| ≤ C j` via `B * adj(B) = det(B) • I`.
  have hz_box : ∀ j : Fin (n + 1), |z j| ≤ C j := by
    intro j
    have hmul_adj : ∑ i : Fin (n + 1), x i * B.adjugate i j = B.det * z j := by
      calc ∑ i : Fin (n + 1), x i * B.adjugate i j
          = ∑ i : Fin (n + 1), (∑ k : Fin (n + 1), z k * B k i) * B.adjugate i j := by
              refine Finset.sum_congr rfl fun i _ => by rw [hx_B i]
        _ = ∑ i : Fin (n + 1), ∑ k : Fin (n + 1), z k * (B k i * B.adjugate i j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin (n + 1), ∑ i : Fin (n + 1), z k * (B k i * B.adjugate i j) := Finset.sum_comm
        _ = ∑ k : Fin (n + 1), z k * (B * B.adjugate) k j := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.mul_sum, Matrix.mul_apply]
        _ = ∑ k : Fin (n + 1), z k * (B.det • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)) k j := by
              rw [Matrix.mul_adjugate]
        _ = B.det * z j := by
              rw [Finset.sum_eq_single j]
              · simp [mul_comm]
              · intro k _ hne; simp [Matrix.one_apply_ne hne]
              · intro habs; exact False.elim (habs (Finset.mem_univ j))
    have htri : q * |z j| ≤ ∑ i : Fin (n + 1), H i * |B.adjugate i j| := by
      have h1 : q * |z j| = |∑ i : Fin (n + 1), x i * B.adjugate i j| := by
        rw [hmul_adj, abs_mul, hdet]
      rw [h1]
      calc |∑ i : Fin (n + 1), x i * B.adjugate i j|
          ≤ ∑ i : Fin (n + 1), |x i * B.adjugate i j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin (n + 1), |x i| * |B.adjugate i j| := by
              refine Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ i : Fin (n + 1), H i * |B.adjugate i j| := by
              refine Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_right (hx_box i) (abs_nonneg _)
    have hlt : q * |z j| < (C j + 1) * q := lt_of_le_of_lt htri (hC j)
    nlinarith
  have hz0 : ∀ j : Fin (n + 1), z j = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := hscan z hz_box hne
    rw [← hx_B i] at hi
    exact not_lt_of_ge (hx_box i) hi
  intro i
  rw [hx_B i]
  exact Finset.sum_eq_zero fun j _ => by rw [hz0 j, zero_mul]

/-- **End-to-End Principal-Unit Box-Exclusion Pivot Cutoff Soundness:**
Composes `principal_unit_high_val_mem_kernel` with `modular_lattice_box_general_sound`
(`n = 2`, 3x3 lattice): if two principal-unit ratios `r1, r2 (mod p^k)` share a
common reference base `ref` and the 3x3 modular-lattice box exclusion holds for
`c = ![1, r1, r2]` and box `H`, then for EVERY nonzero signed exponent vector
`(a0 - c0, a1 - c1, a2 - c2)` inside `prod_i [-H i, H i]`, the difference
`ref^a0 * b1^a1 * b2^a2 - ref^c0 * b1^c1 * b2^c2` is NOT divisible by
`p^(k + s - (if p = 2 then 1 else 0))` (equivalently, its `p`-adic valuation is
at most the verified cutoff `k + s - 2` for `p = 2` and `k + s - 1` for odd `p`). -/
theorem principal_unit_box_cutoff_sound {p : ℕ} (hp : p.Prime) {k s : ℕ}
    (hk : 1 ≤ k) (hs : 1 ≤ s) (hs2 : p = 2 → 2 ≤ s)
    (ref b1 b2 u0 u1 u2 : ℤ) (r1 r2 : ℕ) (a0 a1 a2 c0 c1 c2 : ℕ)
    (hndvd_ref : ¬ ((p : ℤ) ∣ ref)) (hndvd_b1 : ¬ ((p : ℤ) ∣ b1)) (hndvd_b2 : ¬ ((p : ℤ) ∣ b2))
    (hndvd_u0 : ¬ ((p : ℤ) ∣ u0))
    (href : ref ^ (if p = 2 then 2 else p - 1) = 1 + (p : ℤ) ^ s * u0)
    (hb1 : b1 ^ (if p = 2 then 2 else p - 1) = 1 + (p : ℤ) ^ s * u1)
    (hb2 : b2 ^ (if p = 2 then 2 else p - 1) = 1 + (p : ℤ) ^ s * u2)
    (hr1 : principalUnitPow (p : ℤ) s u0 r1 ≡ u1 [ZMOD (p : ℤ) ^ k])
    (hr2 : principalUnitPow (p : ℤ) s u0 r2 ≡ u2 [ZMOD (p : ℤ) ^ k])
    (B : Matrix (Fin 3) (Fin 3) ℤ) (H C : Fin 3 → ℤ)
    (hrows : ∀ i : Fin 3,
      (p : ℤ) ^ k ∣ B i 0 + (r1 : ℤ) * B i 1 + (r2 : ℤ) * B i 2)
    (hdet : |B.det| = (p : ℤ) ^ k)
    (hC : ∀ j : Fin 3, ∑ i : Fin 3, H i * |B.adjugate i j| < (C j + 1) * (p : ℤ) ^ k)
    (hscan : ∀ z : Fin 3 → ℤ, (∀ j, |z j| ≤ C j) → (∃ j, z j ≠ 0) →
      ∃ i : Fin 3, H i < |∑ j : Fin 3, z j * B j i|)
    (hbox0 : |(a0 : ℤ) - c0| ≤ H 0) (hbox1 : |(a1 : ℤ) - c1| ≤ H 1)
    (hbox2 : |(a2 : ℤ) - c2| ≤ H 2)
    (hnonzero : (a0 : ℤ) - c0 ≠ 0 ∨ (a1 : ℤ) - c1 ≠ 0 ∨ (a2 : ℤ) - c2 ≠ 0) :
    ¬ ((p : ℤ) ^ (k + s - if p = 2 then 1 else 0) ∣
      ref ^ a0 * b1 ^ a1 * b2 ^ a2 - ref ^ c0 * b1 ^ c1 * b2 ^ c2) := by
  intro hval
  have hkern := principal_unit_high_val_mem_kernel hp hs hs2 ref b1 b2 u0 u1 u2 r1 r2
    a0 a1 a2 c0 c1 c2 hndvd_ref hndvd_b1 hndvd_b2 hndvd_u0 href hb1 hb2 hr1 hr2 hval
  let cvec : Fin 3 → ℤ := fun i => match i.val with
    | 0 => 1
    | 1 => (r1 : ℤ)
    | _ => (r2 : ℤ)
  let xvec : Fin 3 → ℤ := fun i => match i.val with
    | 0 => (a0 : ℤ) - c0
    | 1 => (a1 : ℤ) - c1
    | _ => (a2 : ℤ) - c2
  have hq : (1 : ℤ) < (p : ℤ) ^ k :=
    one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by omega)
  have hc0 : cvec 0 = 1 := rfl
  have hrows' : ∀ i : Fin 3, (p : ℤ) ^ k ∣ ∑ j : Fin 3, B i j * cvec j := by
    intro i
    have hsum : ∑ j : Fin 3, B i j * cvec j = B i 0 + (r1 : ℤ) * B i 1 + (r2 : ℤ) * B i 2 := by
      simp [Fin.sum_univ_three, cvec]; ring
    rw [hsum]
    exact hrows i
  have hxk : (p : ℤ) ^ k ∣ ∑ j : Fin 3, xvec j * cvec j := by
    have hsum : ∑ j : Fin 3, xvec j * cvec j =
        ((a0 : ℤ) - c0) + (r1 : ℤ) * ((a1 : ℤ) - c1) + (r2 : ℤ) * ((a2 : ℤ) - c2) := by
      simp [Fin.sum_univ_three, cvec, xvec]; ring
    rw [hsum]
    exact hkern
  have hxb : ∀ i : Fin 3, |xvec i| ≤ H i := fun i => by
    fin_cases i
    · exact hbox0
    · exact hbox1
    · exact hbox2
  have hx0 := modular_lattice_box_general_sound hq cvec hc0 B hrows' hdet H C hC
    hscan xvec hxk hxb
  rcases hnonzero with h | h | h
  · exact h (hx0 0)
  · exact h (hx0 1)
  · exact h (hx0 2)

end Max.Arithmetic.ModularAlgebraSoundness
