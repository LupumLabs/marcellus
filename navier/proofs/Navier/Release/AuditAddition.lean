import Navier.Arithmetic.Addition

/-! Release refusal retains the modular sum produced by register addition. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.release.audit

namespace Navier.SourceProofs.ReleaseAudit

theorem add_spec {N : Std.Usize} (left right : reference.Register N) :
    add left right ⦃ returned =>
      denote returned.2 = (denote left + denote right) % radix ^ N.val ∧
      returned.1 = if denote left + denote right < radix ^ N.val then .Ok () else .Err .Capacity ⦄ := by
  obtain ⟨⟨carry, result⟩, called, arithmetic⟩ := spec_imp_exists (overflowing_add_spec left right)
  have bound := denote_bound result
  unfold add
  rw [called, bind_tc_ok]
  cases carry <;> simp only [Bool.toNat_false, Bool.toNat_true, zero_mul,
    one_mul, Nat.add_zero] at arithmetic
  · have fits : denote left + denote right < radix ^ N.val := by omega
    simp! only [Bool.false_eq_true, ↓reduceIte, spec_ok, if_pos fits,
      Nat.mod_eq_of_lt fits, and_true]
    exact arithmetic
  · have full : ¬denote left + denote right < radix ^ N.val := by omega
    simp! only [↓reduceIte, spec_ok, if_neg full, and_true]
    rw [← arithmetic, Nat.add_mod_right, Nat.mod_eq_of_lt bound]

theorem add_exact {N : Std.Usize} (left right : reference.Register N)
    (fits : denote left + denote right < radix ^ N.val) :
    add left right ⦃ returned => returned.1 = .Ok () ∧ denote returned.2 = denote left + denote right ⦄ := by
  obtain ⟨result, called, arithmetic⟩ := overflowing_add_exact left right fits
  simp! only [add, called, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, spec_ok, true_and]
  exact arithmetic

end Navier.SourceProofs.ReleaseAudit

/-- info: 'Navier.SourceProofs.ReleaseAudit.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.add_spec
/-- info: 'Navier.SourceProofs.ReleaseAudit.add_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseAudit.add_exact
