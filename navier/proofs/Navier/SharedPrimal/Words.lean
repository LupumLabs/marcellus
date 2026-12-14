import Navier.SharedPrimalSource.Funs

/-! Checked word operations used to prepare shared primal bounds. -/

open Aeneas Aeneas.Std Result
open NavierSharedPrimalSource.local_velocity.primal_words

namespace Navier.SharedPrimal

/-- Twice the resistance is one on the outlet edge and two on an active shared edge. -/
def doubledResistance (ground : Bool) : ℕ := if ground then 1 else 2

theorem extend_path_bound_execution (parent subtree : U64) (ground : Bool) :
    ∃ result, extend_path_bound parent subtree ground = ok result ∧
      match result with
      | none => U64.max < parent.val + subtree.val * doubledResistance ground
      | some word => word.val = parent.val + subtree.val * doubledResistance ground := by
  cases ground
  · unfold extend_path_bound
    simp only [Bool.false_eq_true, if_false, lift, bind_tc_ok, doubledResistance]
    have mulSpec := U64.checked_mul_bv_spec subtree 2#u64
    cases hm : U64.checked_mul subtree 2#u64 with
    | none =>
      rw [hm] at mulSpec
      change U64.max < subtree.val * 2 at mulSpec
      exact ⟨none, rfl, by omega⟩
    | some term =>
      rw [hm] at mulSpec
      have termEq : term.val = subtree.val * 2 := mulSpec.2.1
      have addSpec := U64.checked_add_bv_spec parent term
      cases ha : U64.checked_add parent term with
      | none => exact ⟨none, by simp [ha], by simpa [ha, termEq] using addSpec⟩
      | some word =>
        rw [ha] at addSpec
        exact ⟨some word, by simp [ha], by simpa only [termEq] using addSpec.2.1⟩
  · unfold extend_path_bound
    simp only [if_true, doubledResistance, Nat.mul_one]
    have addSpec := U64.checked_add_bv_spec parent subtree
    cases ha : U64.checked_add parent subtree with
    | none => exact ⟨none, rfl, by simpa [ha] using addSpec⟩
    | some word =>
      rw [ha] at addSpec
      exact ⟨some word, rfl, addSpec.2.1⟩

theorem accumulate_residual_square_execution (sum magnitude : U128) :
    ∃ result, accumulate_residual_square sum magnitude = ok result ∧
      match result with
      | none => U128.max < sum.val + magnitude.val ^ 2
      | some word => word.val = sum.val + magnitude.val ^ 2 := by
  unfold accumulate_residual_square
  simp only [lift, bind_tc_ok, pow_two]
  have mulSpec := U128.checked_mul_bv_spec magnitude magnitude
  cases hm : U128.checked_mul magnitude magnitude with
  | none =>
    rw [hm] at mulSpec
    exact ⟨none, rfl, by omega⟩
  | some square =>
    rw [hm] at mulSpec
    have squareEq : square.val = magnitude.val * magnitude.val := mulSpec.2.1
    have addSpec := U128.checked_add_bv_spec sum square
    cases ha : U128.checked_add sum square with
    | none => exact ⟨none, by simp [ha], by simpa [ha, squareEq] using addSpec⟩
    | some word =>
      rw [ha] at addSpec
      exact ⟨some word, by simp [ha], by simpa only [squareEq] using addSpec.2.1⟩

theorem scale_residual_norm_execution (bound : U64) (norm : U128) :
    ∃ result, scale_residual_norm bound norm = ok result ∧
      match result with
      | none => U128.max < norm.val * bound.val
      | some word => word.val = norm.val * bound.val := by
  unfold scale_residual_norm
  simp only [lift, bind_tc_ok]
  let wide := core.convert.num.FromU128U64.from bound
  change ∃ result, ok (U128.checked_mul norm wide) = ok result ∧ _
  have wideEq : wide.val = bound.val := core.convert.num.FromU128U64.from_val_eq bound
  have mulSpec := U128.checked_mul_bv_spec norm wide
  cases hm : U128.checked_mul norm wide with
  | none => exact ⟨none, rfl, by simpa [hm, wideEq] using mulSpec⟩
  | some word =>
    rw [hm] at mulSpec
    exact ⟨some word, rfl, by simpa only [wideEq] using mulSpec.2.1⟩

/-- The residual-norm loop, given the exact magnitudes of the active residuals in traversal order. -/
def foldResidualNorm (sum : U128) : List U128 → Result (Option U128)
  | [] => ok (some sum)
  | magnitude :: rest => do
    let step ← accumulate_residual_square sum magnitude
    match step with
    | none => ok none
    | some next => foldResidualNorm next rest

theorem fold_residual_norm_execution (sum : U128) (magnitudes : List U128) :
    ∃ result, foldResidualNorm sum magnitudes = ok result ∧
      match result with
      | none => U128.max < sum.val + (magnitudes.map fun m => m.val ^ 2).sum
      | some word => word.val = sum.val + (magnitudes.map fun m => m.val ^ 2).sum := by
  induction magnitudes generalizing sum with
  | nil => exact ⟨some sum, rfl, by simp⟩
  | cons magnitude rest ih =>
    obtain ⟨step, called, spec⟩ := accumulate_residual_square_execution sum magnitude
    rw [foldResidualNorm, called, bind_tc_ok]
    cases step with
    | none =>
      refine ⟨none, rfl, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      omega
    | some next =>
      obtain ⟨result, ran, meaning⟩ := ih next
      refine ⟨result, ran, ?_⟩
      cases result <;> simpa only [spec, List.map_cons, List.sum_cons, Nat.add_assoc] using meaning

theorem fold_residual_norm_accepted (sum : U128) (magnitudes : List U128) (word : U128)
    (called : foldResidualNorm sum magnitudes = ok (some word)) :
    word.val = sum.val + (magnitudes.map fun m => m.val ^ 2).sum := by
  obtain ⟨result, ran, meaning⟩ := fold_residual_norm_execution sum magnitudes
  have eq := Result.ok.inj (ran.symm.trans called)
  subst result
  exact meaning

theorem scale_residual_norm_accepted (bound : U64) (norm word : U128)
    (called : scale_residual_norm bound norm = ok (some word)) : word.val = norm.val * bound.val := by
  obtain ⟨result, ran, meaning⟩ := scale_residual_norm_execution bound norm
  have eq := Result.ok.inj (ran.symm.trans called)
  subst result
  exact meaning

/-- Prepare the doubled energy word from a cached path-bound word and active magnitudes. -/
def prepareResidualEnergy (bound : U64) (magnitudes : List U128) : Result (Option U128) := do
  let sum ← foldResidualNorm 0#u128 magnitudes
  match sum with
  | none => ok none
  | some norm => scale_residual_norm bound norm

theorem prepare_residual_energy_execution (bound : U64) (magnitudes : List U128) :
    ∃ result, prepareResidualEnergy bound magnitudes = ok result ∧
      match result with
      | none => U128.max < (magnitudes.map fun m => m.val ^ 2).sum ∨
          U128.max < (magnitudes.map fun m => m.val ^ 2).sum * bound.val
      | some word => word.val = (magnitudes.map fun m => m.val ^ 2).sum * bound.val := by
  obtain ⟨sum, ran, normSpec⟩ := fold_residual_norm_execution 0#u128 magnitudes
  rw [prepareResidualEnergy, ran, bind_tc_ok]
  cases sum with
  | none => exact ⟨none, rfl, Or.inl (by simpa using normSpec)⟩
  | some norm =>
    obtain ⟨result, scaled, meaning⟩ := scale_residual_norm_execution bound norm
    have normEq : norm.val = (magnitudes.map fun m => m.val ^ 2).sum := by simpa using normSpec
    refine ⟨result, scaled, ?_⟩
    cases result with
    | none => exact Or.inr (by simpa only [normEq] using meaning)
    | some word => simpa only [normEq] using meaning

theorem prepare_residual_energy_accepted (bound : U64) (magnitudes : List U128) (word : U128)
    (called : prepareResidualEnergy bound magnitudes = ok (some word)) :
    word.val = (magnitudes.map fun m => m.val ^ 2).sum * bound.val := by
  obtain ⟨result, ran, meaning⟩ := prepare_residual_energy_execution bound magnitudes
  have eq := Result.ok.inj (ran.symm.trans called)
  subst result
  exact meaning

end Navier.SharedPrimal
