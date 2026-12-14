import Navier.CyclicTail.Capture.Funs

/-! Totality and exact status of the integer perturbation test. -/

namespace Navier.CyclicTail

open Aeneas Aeneas.Std WP Result NavierCyclicTailCapture
open hom_poly.cyclic hom_poly.kernel

set_option autoImplicit false

private theorem widen (a : U64) : (UScalar.cast .U128 a).val = a.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  have := U64.lt_succ_max a
  change a.val < 2 ^ 128
  omega

private theorem widen32 (a : U32) : (UScalar.cast .U128 a).val = a.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  have := U32.lt_succ_max a
  change a.val < 2 ^ 128
  omega

private theorem product_cap (a : U32) (b : U64) : a.val * b.val ≤ 2 ^ 96 := by
  change _ ≤ 2^32 * 2^64
  exact Nat.mul_le_mul (show a.val ≤ 2^32 by have := U32.lt_succ_max a; omega)
    (show b.val ≤ 2^64 by have := U64.lt_succ_max b; omega)

private theorem check_budget_exact (b : CyclicTailBudget) (t : U64) (c d : U32) :
    check_budget b t c d = ok
      (if t.val = 0 ∨ b.viscosity_floor.val = 0 then HomStatus.InvalidScale
       else if d.val * (t.val + b.remainder_cap.val) + c.val * b.amplitude_cap.val ≤
          d.val * b.viscosity_floor.val then HomStatus.Ok else HomStatus.BracketFailed) := by
  have hz (x : U64) : x = 0#u64 ↔ x.val = 0 :=
    ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  unfold check_budget
  by_cases ht : t.val = 0
  · simp [hz, ht]
  by_cases hv : b.viscosity_floor.val = 0
  · simp [hz, hv, ht]
  obtain ⟨s, hs, sv⟩ := spec_imp_exists (U128.add_spec
    (x := UScalar.cast .U128 t) (y := UScalar.cast .U128 b.remainder_cap)
    (by rw [widen, widen, U128.max_eq]; scalar_tac))
  rw [widen, widen] at sv
  have sum_cap : d.val * s.val ≤ 2 * 2 ^ 96 := by
    rw [sv, Nat.mul_add]
    have := product_cap d t
    have := product_cap d b.remainder_cap
    omega
  obtain ⟨m, hm, mv⟩ := spec_imp_exists (U128.mul_spec
    (x := UScalar.cast .U128 d) (y := s)
    (by rw [widen32, U128.max_eq]; omega))
  obtain ⟨a, ha, av⟩ := spec_imp_exists (U128.mul_spec
    (x := UScalar.cast .U128 c) (y := UScalar.cast .U128 b.amplitude_cap)
    (by rw [widen32, widen, U128.max_eq]; have := product_cap c b.amplitude_cap; omega))
  rw [widen32] at mv
  rw [widen32, widen] at av
  obtain ⟨r, hr, rv⟩ := spec_imp_exists (U128.add_spec (x := m) (y := a)
    (by rw [mv, av, U128.max_eq]; have := product_cap c b.amplitude_cap; omega))
  obtain ⟨v, hν, vv⟩ := spec_imp_exists (U128.mul_spec
    (x := UScalar.cast .U128 d) (y := UScalar.cast .U128 b.viscosity_floor)
    (by rw [widen32, widen, U128.max_eq]; have := product_cap d b.viscosity_floor; omega))
  rw [widen32, widen] at vv
  simp only [hz, ht, hv, or_self, if_false, lift, bind_tc_ok, hs, hm, ha, hr, hν,
    UScalar.le_equiv, rv, mv, sv, av, vv]
  split <;> rfl

theorem check_perturbed_floor_exact (b : CyclicTailBudget) (t : U64) :
    check_perturbed_floor b t = ok
      (if t.val = 0 ∨ b.viscosity_floor.val = 0 then HomStatus.InvalidScale
       else if 50 * (t.val + b.remainder_cap.val) + 3 * b.amplitude_cap.val ≤
          50 * b.viscosity_floor.val then HomStatus.Ok else HomStatus.BracketFailed) := by
  exact check_budget_exact b t 3#u32 50#u32

theorem check_direct_floor_exact (b : CyclicTailBudget) (t : U64) :
    check_direct_floor b t = ok
      (if t.val = 0 ∨ b.viscosity_floor.val = 0 then HomStatus.InvalidScale
       else if 2000000 * (t.val + b.remainder_cap.val) + 103849 * b.amplitude_cap.val ≤
          2000000 * b.viscosity_floor.val then HomStatus.Ok else HomStatus.BracketFailed) := by
  exact check_budget_exact b t 103849#u32 2000000#u32

theorem check_perturbed_floor_iff (b : CyclicTailBudget) (t : U64) :
    check_perturbed_floor b t = ok HomStatus.Ok ↔ 0 < t.val ∧
      50 * (t.val + b.remainder_cap.val) + 3 * b.amplitude_cap.val ≤
        50 * b.viscosity_floor.val := by
  rw [check_perturbed_floor_exact, Result.ok.injEq]
  split_ifs <;> simp <;> omega

theorem check_direct_floor_iff (b : CyclicTailBudget) (t : U64) :
    check_direct_floor b t = ok HomStatus.Ok ↔ 0 < t.val ∧
      2000000 * (t.val + b.remainder_cap.val) + 103849 * b.amplitude_cap.val ≤
        2000000 * b.viscosity_floor.val := by
  rw [check_direct_floor_exact, Result.ok.injEq]
  split_ifs <;> simp <;> omega

theorem check_strong_budget_exact (b : CyclicTailBudget) (t : U64) :
    check_strong_budget b t = ok
      (if t.val = 0 ∨ b.viscosity_floor.val = 0 then HomStatus.InvalidScale
       else if 20000000 * (t.val + b.remainder_cap.val) + 754801 * b.amplitude_cap.val ≤
          20000000 * b.viscosity_floor.val ∧
          1000000 * (t.val + b.remainder_cap.val) ≤ 245199 * b.viscosity_floor.val
       then HomStatus.Ok else HomStatus.BracketFailed) := by
  obtain ⟨s, hs, sv⟩ := spec_imp_exists (U128.add_spec
    (x := UScalar.cast .U128 t) (y := UScalar.cast .U128 b.remainder_cap)
    (by rw [widen, widen, U128.max_eq]; scalar_tac))
  rw [widen, widen] at sv
  obtain ⟨r, hr, rv⟩ := spec_imp_exists (U128.mul_spec (x := 1000000#u128) (y := s)
    (by rw [UScalar.ofNatCore_val_eq, sv, U128.max_eq]
        have := U64.lt_succ_max t
        have := U64.lt_succ_max b.remainder_cap
        omega))
  obtain ⟨v, hv, vv⟩ := spec_imp_exists (U128.mul_spec
    (x := 245199#u128) (y := UScalar.cast .U128 b.viscosity_floor)
    (by rw [UScalar.ofNatCore_val_eq, widen, U128.max_eq]
        have := U64.lt_succ_max b.viscosity_floor
        omega))
  simp only [check_strong_budget, check_budget_exact, UScalar.ofNatCore_val_eq]
  split
  · rfl
  split
  · next h =>
      simp only [h, true_and, lift, bind_tc_ok, hs, hr, hv, UScalar.le_equiv, rv, vv,
        UScalar.ofNatCore_val_eq, sv, widen]
      split <;> rfl
  · next h => simp [h]

theorem check_strong_budget_iff (b : CyclicTailBudget) (t : U64) :
    check_strong_budget b t = ok HomStatus.Ok ↔ 0 < t.val ∧
      20000000 * (t.val + b.remainder_cap.val) + 754801 * b.amplitude_cap.val ≤
        20000000 * b.viscosity_floor.val ∧
      1000000 * (t.val + b.remainder_cap.val) ≤ 245199 * b.viscosity_floor.val := by
  rw [check_strong_budget_exact, Result.ok.injEq]
  split_ifs <;> simp <;> omega

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.check_strong_budget_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.check_strong_budget_exact

/-- info: 'Navier.CyclicTail.check_perturbed_floor_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.check_perturbed_floor_exact

/-- info: 'Navier.CyclicTail.check_direct_floor_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.check_direct_floor_exact
