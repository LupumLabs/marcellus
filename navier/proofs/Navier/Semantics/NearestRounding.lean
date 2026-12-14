import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith

/-! Nearest nonnegative lattice point, with an even index at a midpoint. -/

namespace Navier.Semantics.NearestRounding

/-- Distance is measured before division, so the specification uses exact integers. -/
def NearestEven (numerator denominator rounded : Nat) : Prop :=
  2 * Nat.dist numerator (rounded * denominator) ≤ denominator ∧
    (2 * Nat.dist numerator (rounded * denominator) = denominator → rounded % 2 = 0)

theorem nearest {n d k : Nat} (h : NearestEven n d k)
    (other : Nat) : Nat.dist n (k * d) ≤ Nat.dist n (other * d) := by
  by_cases same : k = other
  · simp [same]
  have apart : 1 ≤ Nat.dist k other := Nat.dist_pos_of_ne same
  have triangle := Nat.dist.triangle_inequality (k * d) n (other * d)
  rw [Nat.dist_mul_right, Nat.dist_comm (k * d) n] at triangle
  have separated : d ≤ Nat.dist k other * d := by nlinarith
  have bound := h.1
  omega

theorem unique {n d k l : Nat} (positive : 0 < d)
    (hk : NearestEven n d k) (hl : NearestEven n d l) : k = l := by
  by_contra different
  have apart := Nat.dist_pos_of_ne different
  have triangle := Nat.dist.triangle_inequality (k * d) n (l * d)
  rw [Nat.dist_mul_right, Nat.dist_comm (k * d) n] at triangle
  have boundk := hk.1
  have boundl := hl.1
  have close : Nat.dist k l ≤ 1 := by nlinarith
  have adjacent : Nat.dist k l = 1 := by omega
  rw [adjacent, one_mul] at triangle
  have evenk := hk.2 (by omega)
  have evenl := hl.2 (by omega)
  unfold Nat.dist at adjacent
  omega

def RoundUp (q r d : Nat) : Prop := d - r < r ∨ (r = d - r ∧ q % 2 = 1)

instance (q r d : Nat) : Decidable (RoundUp q r d) := inferInstanceAs
  (Decidable (d - r < r ∨ (r = d - r ∧ q % 2 = 1)))

def quotient (q r d : Nat) : Nat := if RoundUp q r d then q + 1 else q

theorem quotient_spec {n q r d : Nat} (equation : n = q * d + r)
    (reduced : r < d) : NearestEven n d (quotient q r d) := by
  have lower : Nat.dist n (q * d) = r := by simp only [equation, Nat.dist]; omega
  have upper : Nat.dist n ((q + 1) * d) = d - r := by
    simp only [equation, Nat.add_mul, one_mul, Nat.dist]
    omega
  unfold quotient NearestEven
  by_cases up : RoundUp q r d
  · rw [if_pos up, upper]
    unfold RoundUp at up
    omega
  · rw [if_neg up, lower]
    unfold RoundUp at up
    omega

theorem quotient_le_numerator {n q r d : Nat} (equation : n = q * d + r)
    (reduced : r < d) : quotient q r d ≤ n := by
  have base : q ≤ q * d := by nlinarith
  unfold quotient
  split_ifs with up
  · have nonzero : 0 < r := by unfold RoundUp at up; omega
    omega
  · omega

theorem exact {q d : Nat} (positive : 0 < d) : NearestEven (q * d) d q := by
  simp only [NearestEven, Nat.dist_self, Nat.mul_zero]
  exact ⟨Nat.zero_le _, fun impossible => by omega⟩

theorem exact_unique {n d k : Nat} (positive : 0 < d)
    (h : NearestEven (n * d) d k) : k = n := unique positive h (exact positive)

end Navier.Semantics.NearestRounding

/-- info: 'Navier.Semantics.NearestRounding.nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.NearestRounding.nearest

/-- info: 'Navier.Semantics.NearestRounding.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.NearestRounding.unique

/-- info: 'Navier.Semantics.NearestRounding.quotient_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.NearestRounding.quotient_spec

/-- info: 'Navier.Semantics.NearestRounding.quotient_le_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.NearestRounding.quotient_le_numerator

/-- info: 'Navier.Semantics.NearestRounding.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.NearestRounding.exact

/-- info: 'Navier.Semantics.NearestRounding.exact_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.NearestRounding.exact_unique
