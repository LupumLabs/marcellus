import Navier.StationaryReplayCapture.Folds

/-! The captured sign check verifies the exact lengths and every supplied
comparison. The generator-major index is in range at each required residue. -/

namespace Navier.StationaryReplayCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierStationaryReplayCapture
open replay (Comparison)

structure SignCoverage (earlier residues : Slice Comparison) (entry period generators : Usize) :
    Prop where
  entry_le : entry.val ≤ 128
  period_pos : 0 < period.val
  period_le : period.val ≤ 128
  generators_pos : 0 < generators.val
  generators_le : generators.val ≤ 32
  prefix_len : earlier.val.length = entry.val - 1
  residues_len : residues.val.length = period.val * generators.val
  prefix_safe : ∀ comparison ∈ earlier.val, comparison.lhs.val ≤ comparison.rhs.val
  residue_safe : ∀ comparison ∈ residues.val, comparison.lhs.val ≤ comparison.rhs.val

theorem SignCoverage.prefix_at {earlier residues : Slice Comparison} {entry period generators : Usize}
    (coverage : SignCoverage earlier residues entry period generators) {n : Nat}
    (positive : 0 < n) (before_entry : n < entry.val) :
    ∃ comparison, earlier.val[n - 1]? = some comparison ∧ comparison.lhs.val ≤ comparison.rhs.val := by
  have index : n - 1 < earlier.val.length := by
    rw [coverage.prefix_len]
    omega
  exact ⟨earlier.val[n - 1], List.getElem?_eq_getElem index,
    coverage.prefix_safe _ (List.getElem_mem _)⟩

theorem SignCoverage.residue_at {earlier residues : Slice Comparison} {entry period generators : Usize}
    (coverage : SignCoverage earlier residues entry period generators) {j i : Nat}
    (phase : j < period.val) (generator : i < generators.val) :
    ∃ comparison, residues.val[i * period.val + j]? = some comparison ∧
      comparison.lhs.val ≤ comparison.rhs.val := by
  have index : i * period.val + j < residues.val.length := by
    rw [coverage.residues_len, Nat.mul_comm period.val generators.val]
    calc
      _ < i * period.val + period.val := Nat.add_lt_add_left phase _
      _ = (i + 1) * period.val := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt generator)
  exact ⟨residues.val[i * period.val + j], List.getElem?_eq_getElem index,
    coverage.residue_safe _ (List.getElem_mem _)⟩

private theorem all_comparisons_spec (comparisons : Slice Comparison) :
    replay.all_comparisons comparisons ⦃ accepted => accepted = true →
      ∀ comparison ∈ comparisons.val, comparison.lhs.val ≤ comparison.rhs.val ⦄ := by
  unfold replay.all_comparisons replay.all_comparisons_loop
  apply loop.spec_decr_nat
    (measure := fun state : Bool × Usize => comparisons.val.length - state.2.val)
    (inv := fun state : Bool × Usize => state.2.val ≤ comparisons.val.length ∧
      (state.1 = true → ∀ comparison ∈ comparisons.val.take state.2.val,
        comparison.lhs.val ≤ comparison.rhs.val))
  · rintro ⟨accepted, index⟩ ⟨bounded, before⟩
    dsimp only at bounded before
    by_cases running : index < Slice.len comparisons
    · have inside : index.val < comparisons.val.length := (UScalar.lt_equiv _ _).1 running
      obtain ⟨comparison, read, found⟩ :=
        spec_imp_exists (Slice.index_usize_spec comparisons index inside)
      obtain ⟨next, advanced, nextVal⟩ := next_index running
      have next_le : next.val ≤ comparisons.val.length := by omega
      have decreased : comparisons.val.length - next.val <
          comparisons.val.length - index.val := by omega
      have take : comparisons.val.take next.val = comparisons.val.take index.val ++ [comparison] := by
        rw [nextVal, ← List.take_concat_get' comparisons.val index.val inside, ← found]
      simp only [replay.all_comparisons_loop.body, if_pos running, read, bind_tc_ok, advanced,
        spec_ok, Bool.and_eq_true, decide_eq_true_eq, IScalar.le_equiv]
      refine ⟨⟨next_le, ?_⟩, decreased⟩
      intro agrees c member
      rw [take] at member
      rcases List.mem_append.1 member with earlier | last
      · exact before agrees.1 c earlier
      · rw [List.mem_singleton.1 last]
        exact agrees.2
    · have finished : index.val = comparisons.val.length :=
        le_antisymm bounded (le_of_not_gt ((UScalar.lt_equiv _ _).not.1 running))
      simpa only [replay.all_comparisons_loop.body, if_neg running, spec_ok, finished,
        List.take_length] using before
  · simp

private theorem prefix_count (entry : Usize) :
    ∃ count,
      (if entry = 0#usize then ok 0#usize else entry - 1#usize) = ok count ∧
      count.val = entry.val - 1 := by
  by_cases zero : entry = 0#usize
  · subst entry
    exact ⟨0#usize, by simp, rfl⟩
  · have one_le : (1#usize).val ≤ entry.val := by
      have nonzero := (UScalar.eq_equiv entry 0#usize).not.1 zero
      scalar_tac
    obtain ⟨count, call, value⟩ := spec_imp_exists
      (UScalar.sub_spec (x := entry) (y := 1#usize) one_le)
    exact ⟨count, by simpa only [if_neg zero] using call, value.1⟩

theorem check_signs_accepted {earlier residues : Slice Comparison} {entry period generators : Usize}
    (called : replay.check_signs earlier residues entry period generators = ok true) :
    SignCoverage earlier residues entry period generators := by
  by_cases bad_entry : entry > replay.MAX_ENTRY
  · simp [replay.check_signs, bad_entry] at called
  by_cases zero_period : period = 0#usize
  · simp [replay.check_signs, bad_entry, zero_period] at called
  by_cases bad_period : period > replay.MAX_PERIOD
  · simp [replay.check_signs, bad_entry, zero_period, bad_period] at called
  by_cases zero_generators : generators = 0#usize
  · simp [replay.check_signs, bad_entry, zero_period, bad_period, zero_generators] at called
  by_cases bad_generators : generators > replay.MAX_GENERATORS
  · simp [replay.check_signs, bad_entry, zero_period, bad_period, zero_generators,
      bad_generators] at called
  have period_le : period.val ≤ 128 := by
    simpa [replay.MAX_PERIOD] using (UScalar.le_equiv _ _).1 (le_of_not_gt bad_period)
  have generators_le : generators.val ≤ 32 := by
    simpa [replay.MAX_GENERATORS] using (UScalar.le_equiv _ _).1 (le_of_not_gt bad_generators)
  obtain ⟨prefixCount, countCall, prefixValue⟩ := prefix_count entry
  have productFits : period.val * generators.val ≤ UScalar.max UScalarTy.Usize := by
    exact (Nat.mul_le_mul period_le generators_le).trans (by scalar_tac)
  obtain ⟨residueCount, product, residueValue⟩ :=
    spec_imp_exists (UScalar.mul_spec (x := period) (y := generators) productFits)
  simp only [replay.check_signs, if_neg bad_entry, if_neg zero_period, if_neg bad_period,
    if_neg zero_generators, if_neg bad_generators, countCall, product, bind_tc_ok] at called
  by_cases prefixMatch : Slice.len earlier = prefixCount
  swap
  · simp [prefixMatch] at called
  by_cases residueMatch : Slice.len residues = residueCount
  swap
  · simp [prefixMatch, residueMatch] at called
  obtain ⟨prefixOk, prefixCall, prefixSpec⟩ := spec_imp_exists (all_comparisons_spec earlier)
  obtain ⟨residueOk, residueCall, residueSpec⟩ := spec_imp_exists (all_comparisons_spec residues)
  simp [prefixMatch, residueMatch, prefixCall, residueCall] at called
  have prefixPasses : prefixOk = true := by
    by_contra failed
    simp [failed] at called
  have residuePasses : residueOk = true := by
    simpa [prefixPasses] using called
  exact ⟨by simpa [replay.MAX_ENTRY] using (UScalar.le_equiv _ _).1 (le_of_not_gt bad_entry),
    by have h := (UScalar.eq_equiv _ _).not.1 zero_period; scalar_tac, period_le,
    by have h := (UScalar.eq_equiv _ _).not.1 zero_generators; scalar_tac, generators_le,
    (congrArg (fun word : Usize => word.val) prefixMatch).trans prefixValue,
    (congrArg (fun word : Usize => word.val) residueMatch).trans residueValue,
    prefixSpec prefixPasses, residueSpec residuePasses⟩

end Navier.StationaryReplayCapture
