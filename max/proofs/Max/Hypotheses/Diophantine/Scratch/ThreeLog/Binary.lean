import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Raise

/-! # Kernel evaluation of the finite power tests

The bounded recurrence below reduces modulo the working modulus after
every square. Its agreement with ordinary integer powers has a bit-length
premise. Every application checks that premise as part of the certificate.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Binary

set_option autoImplicit false

def residue (m x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | n + 1, e => ((residue m x n (e / 2)) ^ 2 * x ^ (e % 2)) % m

variable {m x q D n e : ℕ}

theorem congruent (m x : ℕ) (h : e < 2 ^ n) : residue m x n e ≡ x ^ e [MOD m] := by
  induction n generalizing e with
  | zero =>
    have z : e = 0 := by omega
    simp [z, residue, Nat.ModEq]
  | succ n ih =>
    have le : e / 2 < 2 ^ n := by rw [pow_succ] at h; omega
    have lower := ((ih le).pow 2).mul_right (x ^ (e % 2))
    rw [← pow_mul, ← pow_add, mul_comm (e / 2), Nat.div_add_mod] at lower
    simpa only [residue, Nat.ModEq, Nat.mod_mod] using lower

/-- Recover the coordinate in 1 + D u from the least residue. -/
def coord (q D x : ℕ) : ℕ := residue (q * D) x 320 q / D

def Check (q D x : ℕ) : Prop :=
  residue (q * D) x 320 q = 1 + D * coord q D x

instance checkDecidable (q D x : ℕ) : Decidable (Check q D x) := by
  unfold Check
  infer_instance

theorem coordinate (limit : q < 2 ^ 320) (test : Check q D x) :
    (x : ℤ) ^ q ≡ 1 + D * (coord q D x : ℤ) [ZMOD (q : ℤ) * D] := by
  have h := (congruent (q * D) x limit).symm
  rw [show residue (q * D) x 320 q = _ from test] at h
  exact_mod_cast Int.natCast_modEq_iff.mpr h

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Binary
