import Navier.CameraOmissionSource.Funs
import Navier.FreeSurfaceResponseSurfaceObservationSource.RootArithmetic

/-! The successful emitted comparison interprets both integer cross-products. -/

open Aeneas Aeneas.Std Result WP NavierCameraOmissionSource

namespace Navier.CameraOmissionSource.Comparison

open Navier.SourceProofs.Inventory (Ordered)
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurfaceResponseSurfaceObservationSource.RootArithmetic (q64_register_successful)
open Navier.FreeSurfaceResponseSurfaceObservationSource.SharedArithmetic
  (natDenote mul_word_successful multiply_successful compare_spec)
open free_surface.response.camera_omission
open free_surface.response.residual.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev EnergyNatural := reference.Register 96#usize

private theorem word128_call (word : U128) :
    word128 word =
      NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.catalogue_observation.kernel.q64_register
        word := rfl

private theorem multiply_call {L R : Usize} (O : Usize)
    (left : reference.Register L) (right : reference.Register R) :
    multiply O left right =
      NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.residual.arithmetic.multiply
        O left right := by
  unfold multiply
    NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.residual.arithmetic.multiply
    reference.Register.ZERO NavierFreeSurfaceResponseSurfaceObservationSource.reference.Register.ZERO
  rfl

private theorem mul_word_call {N : Usize} (value : reference.Register N) (factor : U64) :
    mul_word value factor =
      NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.residual.arithmetic.mul_word
        value factor := rfl

private theorem compare_call {N : Usize} (left right : reference.Register N) :
    compare left right =
      NavierFreeSurfaceResponseSurfaceObservationSource.free_surface.response.residual.arithmetic.compare
        left right := rfl

private theorem wide_square (word : U64) :
    ∃ output, core.convert.num.FromU128U64.from word * core.convert.num.FromU128U64.from word =
      ok output ∧ output.val = word.val ^ 2 := by
  obtain ⟨output, called, value⟩ := spec_imp_exists
    (U128.mul_spec (x := core.convert.num.FromU128U64.from word)
      (y := core.convert.num.FromU128U64.from word) (by
        simp only [core.convert.num.FromU128U64.from_val_eq]
        have limit : word.val < (2 : ℕ) ^ 64 := word.bv.isLt
        have product := Nat.mul_le_mul_right word.val limit.le
        have strict := Nat.mul_lt_mul_of_pos_left limit (by decide : 0 < (2 : ℕ) ^ 64)
        have bound : word.val * word.val < 2 ^ 128 := by
          simpa only [← pow_add, show 64 + 64 = 128 from rfl] using lt_of_le_of_lt product strict
        rw [U128.max_eq]
        omega))
  exact ⟨output, called, by simpa only [core.convert.num.FromU128U64.from_val_eq, pow_two] using value⟩

local macro "follow_checked " first:term " as " value:ident ", " called:ident " at " actual:ident : tactic =>
  `(tactic|
    (have prior := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ := bind_success $first _ _ prior
     clear prior
     have successful : ∃ input, reply = core.result.Result.Ok input := by
       cases reply with
       | Ok input => exact ⟨input, rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $actual:ident
     obtain ⟨$value, replyValue⟩ := successful
     rw [replyValue] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

theorem successful (density : U128) (numerator denominator : EnergyNatural)
    (tolerance : U64) (answer : Bool)
    (actual : compare_bound density numerator denominator tolerance = ok (.Ok answer)) :
    answer = true ↔
      density.val * natDenote numerator * 2 ^ 32 ≤ tolerance.val ^ 2 * natDenote denominator := by
  obtain ⟨squareWord, squareCall, squareValue⟩ := wide_square tolerance
  have shift : (1#u64 <<< 32#i32 : Result U64) = ok 4294967296#u64 := rfl
  simp only [compare_bound, lift, bind_tc_ok, squareCall, shift] at actual
  obtain ⟨square, promotedSquare, actual⟩ := bind_success _ _ _ actual
  obtain ⟨densityWords, promotedDensity, actual⟩ := bind_success _ _ _ actual
  rw [word128_call] at promotedSquare promotedDensity
  have squareExact := q64_register_successful _ _ promotedSquare
  have densityExact := q64_register_successful _ _ promotedDensity
  follow_checked (multiply 99#usize numerator densityWords) as product, productCall at actual
  follow_checked (mul_word product 4294967296#u64) as left, leftCall at actual
  follow_checked (multiply 99#usize denominator square) as right, rightCall at actual
  obtain ⟨order, compared, actual⟩ := bind_success _ _ _ actual
  rw [multiply_call] at productCall rightCall
  rw [mul_word_call] at leftCall
  rw [compare_call] at compared
  have leftValue : natDenote left = density.val * natDenote numerator * 2 ^ 32 := by
    rw [mul_word_successful _ _ _ leftCall,
      multiply_successful _ _ _ _ productCall, densityExact,
      Nat.mul_comm (natDenote numerator) density.val]
    rfl
  have rightValue : natDenote right = tolerance.val ^ 2 * natDenote denominator := by
    rw [multiply_successful _ _ _ _ rightCall, squareExact, squareValue, Nat.mul_comm]
  have relation : Ordered (natDenote left) (natDenote right) order := by
    simpa only [compared, spec_ok] using compare_spec left right
  rw [leftValue, rightValue] at relation
  cases order with
  | lt =>
    cases actual
    exact ⟨fun _ => relation.le, fun _ => rfl⟩
  | eq =>
    cases actual
    exact ⟨fun _ => relation.le, fun _ => rfl⟩
  | gt =>
    cases actual
    constructor
    · intro impossible
      cases impossible
    · intro bound
      exact False.elim ((Nat.not_le_of_gt relation) bound)

theorem real_bound (density : U128) (numerator denominator : EnergyNatural)
    (tolerance : U64) (answer : Bool)
    (positive : 0 < natDenote denominator)
    (actual : compare_bound density numerator denominator tolerance = ok (.Ok answer)) :
    answer = true ↔
      ((density.val : ℝ) / 2 ^ 32) * ((natDenote numerator : ℝ) / natDenote denominator) ≤
        ((tolerance.val : ℝ) / 2 ^ 32) ^ 2 := by
  let q : ℝ := 2 ^ 32
  let d : ℝ := density.val
  let n : ℝ := natDenote numerator
  let m : ℝ := natDenote denominator
  let t : ℝ := tolerance.val
  have hq : 0 < q := by norm_num [q]
  have hm : 0 < m := Nat.cast_pos.mpr positive
  have left : (d / q * (n / m)) * (q ^ 2 * m) = d * n * q := by
    field_simp
  have right : (t / q) ^ 2 * (q ^ 2 * m) = t ^ 2 * m := by
    field_simp
  have factor : 0 < q ^ 2 * m := mul_pos (pow_pos hq _) hm
  change answer = true ↔ d / q * (n / m) ≤ (t / q) ^ 2
  rw [← mul_le_mul_iff_of_pos_right factor, left, right, successful _ _ _ _ _ actual]
  change (_ ≤ _) ↔
    (density.val : ℝ) * (natDenote numerator : ℝ) * (2 : ℝ) ^ 32 ≤
      (tolerance.val : ℝ) ^ 2 * (natDenote denominator : ℝ)
  exact_mod_cast Iff.rfl

end Navier.CameraOmissionSource.Comparison
