import Navier.Arithmetic.UpperBoundWrappers

/-! Exact bounded integer ratios from the executed seam-tent coefficient source. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource

namespace Navier.SourceProofs.Arithmetic.TentCoefficient

def Admitted (cells cell : Nat) : Prop := 3 ≤ cells ∧ cells ≤ 64 ∧ cell < cells

instance (cells cell : Nat) : Decidable (Admitted cells cell) := by
  unfold Admitted
  infer_instance

def numerator (cells distance : Nat) : Nat :=
  if distance = 0 then 8 * (cells - 1)
  else if 4 * distance + 2 ≤ cells then 8 * (cells - 4 * distance)
  else if 4 * distance < cells + 2 then (cells + 2 - 4 * distance) ^ 2
  else 0

private theorem numerator_spec (n d : Std.U64)
    (lower : 3 ≤ n.val) (upper : n.val ≤ 64) (distance : d.val ≤ n.val / 2) :
    (if d = 0#u64 then do
      let i ← n - 1#u64
      8#u64 * i
    else do
      let i ← 4#u64 * d
      let i1 ← i + 2#u64
      if i1 <= n then do
        let i2 ← n - i
        8#u64 * i2
      else do
        let i2 ← n + 2#u64
        if i < i2 then do
          let width ← i2 - i
          width * width
        else ok 0#u64) ⦃ result => result.val = numerator n.val d.val ⦄ := by
  by_cases zero : d = 0#u64
  · have zero_value : d.val = 0 := by scalar_tac
    obtain ⟨predecessor, subtracted, predecessor_value⟩ := spec_imp_exists
      (Std.U64.sub_spec (x := n) (y := 1#u64) (by scalar_tac))
    obtain ⟨result, multiplied, result_value⟩ := spec_imp_exists
      (Std.U64.mul_spec (x := 8#u64) (y := predecessor) (by scalar_tac))
    simp only [if_pos zero, subtracted, bind_tc_ok, multiplied, spec_ok]
    simp only [numerator, zero_value]
    scalar_tac
  · have nonzero : d.val ≠ 0 := by scalar_tac
    have distance_bound : d.val ≤ 32 := by omega
    obtain ⟨four, multiplied, four_value⟩ := spec_imp_exists
      (Std.U64.mul_spec (x := 4#u64) (y := d) (by scalar_tac))
    obtain ⟨two, added, two_value⟩ := spec_imp_exists
      (Std.U64.add_spec (x := four) (y := 2#u64) (by scalar_tac))
    simp only [if_neg zero, multiplied, bind_tc_ok, added]
    by_cases full : two <= n
    · have full_value : 4 * d.val + 2 ≤ n.val := by scalar_tac
      obtain ⟨remainder, subtracted, remainder_value⟩ := spec_imp_exists
        (Std.U64.sub_spec (x := n) (y := four) (by scalar_tac))
      obtain ⟨result, multiplied_result, result_value⟩ := spec_imp_exists
        (Std.U64.mul_spec (x := 8#u64) (y := remainder) (by scalar_tac))
      simp only [if_pos full, subtracted, bind_tc_ok, multiplied_result, spec_ok,
        numerator, if_neg nonzero, if_pos full_value]
      scalar_tac
    · have full_value : ¬4 * d.val + 2 ≤ n.val := by scalar_tac
      obtain ⟨edge, added_edge, edge_value⟩ := spec_imp_exists
        (Std.U64.add_spec (x := n) (y := 2#u64) (by scalar_tac))
      simp only [if_neg full, added_edge, bind_tc_ok]
      by_cases crossing : four < edge
      · have crossing_value : 4 * d.val < n.val + 2 := by scalar_tac
        obtain ⟨width, subtracted, width_value⟩ := spec_imp_exists
          (Std.U64.sub_spec (x := edge) (y := four) (by scalar_tac))
        have width_bound : width.val ≤ 3 := by scalar_tac
        obtain ⟨result, squared, result_value⟩ := spec_imp_exists
          (Std.U64.mul_spec (x := width) (y := width) (by scalar_tac))
        simp only [if_pos crossing, subtracted, bind_tc_ok, squared, spec_ok,
          numerator, if_neg nonzero, if_neg full_value, if_pos crossing_value, pow_two]
        scalar_tac
      · have crossing_value : ¬4 * d.val < n.val + 2 := by scalar_tac
        simp only [if_neg crossing, spec_ok, numerator, if_neg nonzero,
          if_neg full_value, if_neg crossing_value]
        rfl

theorem coefficient_ratio_spec (cells cell : Std.Usize) :
    reference.observation.probe.coefficient_ratio cells cell ⦃ returned =>
      returned.map (fun pair => (pair.1.val, pair.2.val)) =
        if Admitted cells.val cell.val then
          some (numerator cells.val (min cell.val (cells.val - cell.val)), 8 * cells.val)
        else none ⦄ := by
  by_cases below : cells < 3#usize
  · have invalid : ¬Admitted cells.val cell.val := by unfold Admitted; scalar_tac
    simp only [reference.observation.probe.coefficient_ratio, if_pos below, spec_ok,
      Option.map_none, if_neg invalid]
  · by_cases above : cells > 64#usize
    · have invalid : ¬Admitted cells.val cell.val := by unfold Admitted; scalar_tac
      simp only [reference.observation.probe.coefficient_ratio, if_neg below, if_pos above,
        spec_ok, Option.map_none, if_neg invalid]
    · by_cases outside : cell >= cells
      · have invalid : ¬Admitted cells.val cell.val := by unfold Admitted; scalar_tac
        simp only [reference.observation.probe.coefficient_ratio, if_neg below, if_neg above,
          if_pos outside, spec_ok, Option.map_none, if_neg invalid]
      · have admitted : Admitted cells.val cell.val := by unfold Admitted; scalar_tac
        have lower : 3 ≤ cells.val := admitted.1
        have upper : cells.val ≤ 64 := admitted.2.1
        have inside : cell.val < cells.val := admitted.2.2
        have n_value : (UScalar.cast .U64 cells).val = cells.val := by
          apply UScalar.cast_val_mod_pow_of_inBounds_eq
          scalar_tac
        obtain ⟨mirror, subtracted, mirror_value⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := cells) (y := cell) (by scalar_tac))
        have selected : (if cell <= mirror then ok cell else ok mirror) ⦃ distance =>
            distance.val = min cell.val (cells.val - cell.val) ∧
              distance.val ≤ cells.val / 2 ⦄ := by
          by_cases before : cell <= mirror
          · have order : cell.val ≤ cells.val - cell.val := by scalar_tac
            simp only [if_pos before, spec_ok, Nat.min_eq_left order]
            exact ⟨trivial, by omega⟩
          · have order : cells.val - cell.val ≤ cell.val := by scalar_tac
            simp only [if_neg before, spec_ok, Nat.min_eq_right order]
            exact ⟨mirror_value.1, by omega⟩
        obtain ⟨distance, selected_call, distance_value, distance_bound⟩ := spec_imp_exists selected
        have d_value : (UScalar.cast .U64 distance).val = distance.val := by
          apply UScalar.cast_val_mod_pow_of_inBounds_eq
          scalar_tac
        obtain ⟨value, numerator_call, numerator_value⟩ := spec_imp_exists
          (numerator_spec (UScalar.cast .U64 cells) (UScalar.cast .U64 distance)
            (by simpa only [n_value] using lower) (by simpa only [n_value] using upper)
            (by simpa only [n_value, d_value] using distance_bound))
        obtain ⟨denominator, multiplied, denominator_value⟩ := spec_imp_exists
          (Std.U64.mul_spec (x := 8#u64) (y := UScalar.cast .U64 cells) (by scalar_tac))
        simp only [reference.observation.probe.coefficient_ratio, if_neg below, if_neg above,
          if_neg outside, lift, bind_tc_ok, subtracted, selected_call, numerator_call,
          multiplied, spec_ok, Option.map_some, if_pos admitted]
        congr 1
        exact Prod.ext (by simpa only [n_value, d_value, distance_value] using numerator_value)
          (by scalar_tac)

theorem numerator_bounded (cells distance : Nat) (lower : 3 ≤ cells) :
    numerator cells distance ≤ 8 * (cells - 1) := by
  unfold numerator
  split_ifs with zero full crossing
  · rfl
  · have distance_positive : 1 ≤ distance := by omega
    omega
  · have width : cells + 2 - 4 * distance ≤ 3 := by omega
    have first : cells - 1 ≥ 2 := by omega
    nlinarith
  · omega

theorem coefficient_ratio_admitted (cells cell : Std.Usize)
    (admitted : Admitted cells.val cell.val) :
    ∃ p q, reference.observation.probe.coefficient_ratio cells cell = ok (some (p, q)) ∧
      p.val = numerator cells.val (min cell.val (cells.val - cell.val)) ∧
      q.val = 8 * cells.val ∧ p.val ≤ 504 ∧ 24 ≤ q.val ∧ q.val ≤ 512 ∧ p.val ≤ q.val := by
  obtain ⟨returned, called, contract⟩ := spec_imp_exists (coefficient_ratio_spec cells cell)
  rw [if_pos admitted] at contract
  cases returned with
  | none => simp only [Option.map_none, reduceCtorEq] at contract
  | some pair =>
    rcases pair with ⟨p, q⟩
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at contract
    have bounded := numerator_bounded cells.val (min cell.val (cells.val - cell.val)) admitted.1
    have lower := admitted.1
    have upper := admitted.2.1
    refine ⟨p, q, called, contract.1, contract.2, ?_, ?_, ?_, ?_⟩ <;> omega

theorem coefficient_ratio_refused (cells cell : Std.Usize)
    (invalid : ¬Admitted cells.val cell.val) :
    reference.observation.probe.coefficient_ratio cells cell = ok none := by
  obtain ⟨returned, called, contract⟩ := spec_imp_exists (coefficient_ratio_spec cells cell)
  rw [if_neg invalid] at contract
  cases returned with
  | none => exact called
  | some pair => simp only [Option.map_some, reduceCtorEq] at contract

theorem coefficient_ratio_from_values (cells cell : Std.Usize) (p q : Std.U64)
    (admitted : Admitted cells.val cell.val)
    (numerator_value : p.val = numerator cells.val (min cell.val (cells.val - cell.val)))
    (denominator_value : q.val = 8 * cells.val) :
    reference.observation.probe.coefficient_ratio cells cell = ok (some (p, q)) := by
  obtain ⟨actual_p, actual_q, called, p_value, q_value, _⟩ := coefficient_ratio_admitted cells cell admitted
  have same_p : actual_p = p := by scalar_tac
  have same_q : actual_q = q := by scalar_tac
  simpa only [same_p, same_q] using called

end Navier.SourceProofs.Arithmetic.TentCoefficient

/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficient.coefficient_ratio_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficient.coefficient_ratio_spec
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficient.numerator_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficient.numerator_bounded
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficient.coefficient_ratio_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficient.coefficient_ratio_admitted
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficient.coefficient_ratio_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficient.coefficient_ratio_refused
/-- info: 'Navier.SourceProofs.Arithmetic.TentCoefficient.coefficient_ratio_from_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.TentCoefficient.coefficient_ratio_from_values
