import Navier.FreeSurfaceSource.Funs
import Navier.Arithmetic.Product
import Navier.Arithmetic.Addition
import Navier.Arithmetic.Rounding

/-! Integer meanings of the actual fixed-width signed operations. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceSource
open Navier.SourceProofs.Arithmetic Navier.SourceProofs.Inventory

namespace Navier.FreeSurface.Word

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

abbrev Signed := reference.free_surface.Signed

def signedValue (value : Signed) : ℤ :=
  if value.negative then -(value.magnitude.val : ℤ) else value.magnitude.val

def Canonical (value : Signed) : Prop :=
  value.magnitude.val = 0 → value.negative = false

def wordValue (word : Std.U64) : ℤ :=
  if word.val < 2 ^ 63 then word.val else (word.val : ℤ) - 2 ^ 64

theorem signedValue_abs (value : Signed) : (signedValue value).natAbs = value.magnitude.val := by
  cases flag : value.negative <;> simp [signedValue, flag]

theorem signedValue_sq (value : Signed) :
    signedValue value ^ 2 = (value.magnitude.val : ℤ) ^ 2 := by
  cases flag : value.negative <;> simp [signedValue, flag]

theorem negate_exact (value : Signed) :
    ∃ returned, reference.free_surface.negate value = ok returned ∧
      signedValue returned = -signedValue value ∧ Canonical returned ∧
      returned.magnitude = value.magnitude := by
  cases flag : value.negative
  · by_cases zero : value.magnitude = 0#u128
    · refine ⟨⟨false, value.magnitude⟩, by simp [reference.free_surface.negate, flag, zero], ?_, ?_, rfl⟩
      · simp [signedValue, flag, zero]
      · simp [Canonical]
    · refine ⟨⟨true, value.magnitude⟩, by simp [reference.free_surface.negate, flag, zero], ?_, ?_, rfl⟩
      · simp [signedValue, flag]
      · intro impossible
        have : value.magnitude = 0#u128 := by scalar_tac
        exact False.elim (zero this)
  · refine ⟨⟨false, value.magnitude⟩, by simp [reference.free_surface.negate, flag], ?_, ?_, rfl⟩
    · simp [signedValue, flag]
    · simp [Canonical]

private theorem cast64_128 (word : Std.U64) :
    (core.convert.num.FromU128U64.from word).val = word.val := by
  simp only [core.convert.num.FromU128U64.from]
  change (BitVec.setWidth 128 word.bv).toNat = word.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := word.bv.isLt; omega)

private theorem complement64 (word : Std.U64) :
    (~~~word).val = 2 ^ 64 - 1 - word.val := by
  change (~~~word.bv).toNat = _
  exact BitVec.toNat_not

theorem decode_exact (word : Std.U64) :
    ∃ returned, reference.free_surface.decode word = ok returned ∧
      signedValue returned = wordValue word ∧ Canonical returned ∧
      returned.magnitude.val ≤ 2 ^ 63 := by
  obtain ⟨high, shift, shifted, _⟩ := spec_imp_exists
    (Std.U64.ShiftRight_IScalar_spec word 63#i32 (by decide) (by decide))
  have high_value : high.val = word.val / 2 ^ 63 := by
    simpa only [show (63#i32).toNat = 63 from rfl, Nat.shiftRight_eq_div_pow] using shifted
  have word_bound : word.val < 2 ^ 64 := word.bv.isLt
  by_cases clear : high = 0#u64
  · have small : word.val < 2 ^ 63 := by
      have : high.val = 0 := by scalar_tac
      rw [this] at high_value
      have := Nat.div_eq_zero_iff.mp high_value.symm
      omega
    refine ⟨⟨false, core.convert.num.FromU128U64.from word⟩, ?_, ?_, ?_, ?_⟩
    · simp [reference.free_surface.decode, shift, clear, lift, bind_tc_ok]
    · simp only [signedValue, Bool.false_eq_true, ↓reduceIte, wordValue, if_pos small,
        cast64_128]
    · simp [Canonical]
    · rw [cast64_128]
      omega
  · have large : 2 ^ 63 ≤ word.val := by
      by_contra h
      have zero : high.val = 0 := by rw [high_value]; exact Nat.div_eq_of_lt (by omega)
      have : high = 0#u64 := by scalar_tac
      exact clear this
    have lifted := cast64_128 (~~~word)
    have complement := complement64 word
    obtain ⟨magnitude, added, sum⟩ := spec_imp_exists
      (Std.U128.add_spec (x := core.convert.num.FromU128U64.from (~~~word))
        (y := 1#u128) (by scalar_tac))
    have mag : magnitude.val = 2 ^ 64 - word.val := by
      have one : (1#u128).val = 1 := rfl
      rw [one, lifted, complement] at sum
      omega
    refine ⟨⟨true, magnitude⟩, ?_, ?_, ?_, ?_⟩
    · simp [reference.free_surface.decode, shift, clear, lift, bind_tc_ok, added]
    · simp only [signedValue, ↓reduceIte, wordValue,
        if_neg (by omega : ¬word.val < 2 ^ 63)]
      rw [mag, Int.natCast_sub (by omega)]
      norm_num
    · intro zero
      change magnitude.val = 0 at zero
      omega
    · simpa only using (show magnitude.val ≤ 2 ^ 63 by omega)

private def normalized (negative : Bool) (magnitude : Std.U128) : Signed :=
  ⟨negative && magnitude != 0#u128, magnitude⟩

private theorem normalized_value (negative : Bool) (magnitude : Std.U128) :
    signedValue (normalized negative magnitude) =
      if negative then -(magnitude.val : ℤ) else magnitude.val := by
  cases negative <;> by_cases zero : magnitude = 0#u128 <;>
    simp [normalized, signedValue, zero]

private theorem normalized_canonical (negative : Bool) (magnitude : Std.U128) :
    Canonical (normalized negative magnitude) := by
  intro zero
  change magnitude.val = 0 at zero
  have same : magnitude = 0#u128 := by scalar_tac
  simp [normalized, same]

def AddMeaning (left right : Signed)
    (reply : core.result.Result Signed reference.free_surface.Capacity) : Prop :=
  match reply with
  | .Ok returned => signedValue returned = signedValue left + signedValue right ∧
      Canonical returned
  | .Err _ => 2 ^ 128 ≤ (signedValue left + signedValue right).natAbs

theorem add_exact (left right : Signed) :
    ∃ reply, reference.free_surface.add left right = ok reply ∧ AddMeaning left right reply := by
  unfold reference.free_surface.add
  by_cases same : left.negative = right.negative
  · rw [if_pos same]
    have spec := Std.U128.checked_add_bv_spec left.magnitude right.magnitude
    cases checked : Std.U128.checked_add left.magnitude right.magnitude with
    | none =>
      simp only [checked] at spec
      refine ⟨.Err (), by simp [lift, bind_tc_ok], ?_⟩
      have large : 2 ^ 128 ≤ left.magnitude.val + right.magnitude.val := by
        rw [Std.U128.max_eq] at spec
        omega
      have absolute : (signedValue left + signedValue right).natAbs =
          left.magnitude.val + right.magnitude.val := by
        simp only [signedValue, ← same]
        cases left.negative <;>
          simp only [Bool.false_eq_true, ↓reduceIte, ← neg_add, ← Nat.cast_add,
            Int.natAbs_neg, Int.natAbs_natCast]
      simpa only [AddMeaning, absolute] using large
    | some magnitude =>
      simp only [checked] at spec
      refine ⟨.Ok (normalized left.negative magnitude), ?_, ?_,
        normalized_canonical _ _⟩
      · cases flag : left.negative <;>
          simp [lift, bind_tc_ok, normalized]
      · rw [normalized_value]
        simp only [signedValue, ← same]
        cases left.negative <;> simp <;> omega
  · rw [if_neg same]
    by_cases ordered : left.magnitude ≥ right.magnitude
    · rw [if_pos ordered]
      have fits : right.magnitude.val ≤ left.magnitude.val := by scalar_tac
      obtain ⟨magnitude, subtracted, difference⟩ := spec_imp_exists
        (Std.U128.sub_spec (x := left.magnitude) (y := right.magnitude) fits)
      refine ⟨.Ok (normalized left.negative magnitude), ?_, ?_,
        normalized_canonical _ _⟩
      · cases flag : left.negative <;>
          simp [subtracted, bind_tc_ok, normalized]
      · rw [normalized_value]
        simp only [signedValue]
        rw [difference.1, Int.natCast_sub fits]
        cases ln : left.negative <;> cases rn : right.negative <;>
          simp_all <;> omega
    · rw [if_neg ordered]
      have fits : left.magnitude.val ≤ right.magnitude.val := by scalar_tac
      obtain ⟨magnitude, subtracted, difference⟩ := spec_imp_exists
        (Std.U128.sub_spec (x := right.magnitude) (y := left.magnitude) fits)
      have positive : magnitude ≠ 0#u128 := by scalar_tac
      refine ⟨.Ok (normalized right.negative magnitude), ?_, ?_,
        normalized_canonical _ _⟩
      · simp [subtracted, bind_tc_ok, normalized, positive]
      · rw [normalized_value]
        simp only [signedValue]
        rw [difference.1, Int.natCast_sub fits]
        cases ln : left.negative <;> cases rn : right.negative <;>
          simp_all <;> omega

theorem add_of_success (left right returned : Signed)
    (actual : reference.free_surface.add left right = ok (.Ok returned)) :
    signedValue returned = signedValue left + signedValue right ∧ Canonical returned := by
  obtain ⟨reply, called, meaning⟩ := add_exact left right
  have same := Result.ok.inj (called.symm.trans actual)
  simpa only [same, AddMeaning] using meaning

theorem add_total (left right : Signed)
    (small : (signedValue left + signedValue right).natAbs < 2 ^ 128) :
    ∃ returned, reference.free_surface.add left right = ok (.Ok returned) ∧
      signedValue returned = signedValue left + signedValue right ∧ Canonical returned := by
  obtain ⟨reply, called, meaning⟩ := add_exact left right
  cases reply with
  | Ok returned => exact ⟨returned, called, meaning⟩
  | Err error => simp only [AddMeaning] at meaning; omega

def MultiplyMeaning (value : Signed) (factor : Std.U128)
    (reply : core.result.Result Signed reference.free_surface.Capacity) : Prop :=
  match reply with
  | .Ok returned => signedValue returned = signedValue value * factor.val ∧
      Canonical returned
  | .Err _ => 2 ^ 128 ≤ value.magnitude.val * factor.val

theorem multiply_exact (value : Signed) (factor : Std.U128) :
    ∃ reply, reference.free_surface.multiply value factor = ok reply ∧
      MultiplyMeaning value factor reply := by
  have spec := Std.U128.checked_mul_bv_spec value.magnitude factor
  cases checked : Std.U128.checked_mul value.magnitude factor with
  | none =>
    simp only [checked] at spec
    refine ⟨.Err (), by simp [reference.free_surface.multiply, checked, lift, bind_tc_ok], ?_⟩
    simp only [MultiplyMeaning]
    rw [Std.U128.max_eq] at spec
    omega
  | some magnitude =>
    simp only [checked] at spec
    refine ⟨.Ok (normalized value.negative magnitude), ?_, ?_, normalized_canonical _ _⟩
    · cases flag : value.negative <;>
        simp [reference.free_surface.multiply, checked, lift, bind_tc_ok, flag, normalized]
    · rw [normalized_value]
      simp only [signedValue]
      rw [spec.2.1, Nat.cast_mul]
      cases value.negative <;> simp

theorem multiply_of_success (value returned : Signed) (factor : Std.U128)
    (actual : reference.free_surface.multiply value factor = ok (.Ok returned)) :
    signedValue returned = signedValue value * factor.val ∧ Canonical returned := by
  obtain ⟨reply, called, meaning⟩ := multiply_exact value factor
  have same := Result.ok.inj (called.symm.trans actual)
  simpa only [same, MultiplyMeaning] using meaning

theorem multiply_total (value : Signed) (factor : Std.U128)
    (small : value.magnitude.val * factor.val < 2 ^ 128) :
    ∃ returned, reference.free_surface.multiply value factor = ok (.Ok returned) ∧
      signedValue returned = signedValue value * factor.val ∧ Canonical returned := by
  obtain ⟨reply, called, meaning⟩ := multiply_exact value factor
  cases reply with
  | Ok returned => exact ⟨returned, called, meaning⟩
  | Err error => simp only [MultiplyMeaning] at meaning; omega

abbrev Pair := Array Signed 2#usize

def component (values : Pair) (index : Fin 2) : Signed :=
  values.val[index.val]'(by rw [values.property]; exact index.isLt)

def normSquared (values : Pair) : Nat :=
  (component values 0).magnitude.val ^ 2 + (component values 1).magnitude.val ^ 2

theorem component_read (values : Pair) (index : Std.Usize) (inside : index.val < 2) :
    Array.index_usize values index = ok (component values ⟨index.val, inside⟩) := by
  obtain ⟨entry, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec values index (by simpa using inside))
  simpa only [component, same] using called

def NormMeaning (values : Pair)
    (reply : core.result.Result Std.U128 reference.free_surface.Capacity) : Prop :=
  match reply with
  | .Ok returned => returned.val = normSquared values
  | .Err _ => 2 ^ 128 ≤ normSquared values

theorem norm_squared_exact (values : Pair) :
    ∃ reply, reference.free_surface.norm_squared values = ok reply ∧ NormMeaning values reply := by
  have read0 : Array.index_usize values 0#usize = ok (component values 0) :=
    component_read values 0#usize (by decide)
  have read1 : Array.index_usize values 1#usize = ok (component values 1) :=
    component_read values 1#usize (by decide)
  have spec0 := Std.U128.checked_mul_bv_spec (component values 0).magnitude
    (component values 0).magnitude
  have spec1 := Std.U128.checked_mul_bv_spec (component values 1).magnitude
    (component values 1).magnitude
  unfold reference.free_surface.norm_squared
  rw [read0, bind_tc_ok]
  cases checked0 : Std.U128.checked_mul (component values 0).magnitude
      (component values 0).magnitude with
  | none =>
    simp only [checked0, Std.U128.max_eq] at spec0
    refine ⟨.Err (), by simp [lift, bind_tc_ok], ?_⟩
    simp only [NormMeaning, normSquared, pow_two]
    omega
  | some square0 =>
    simp only [checked0] at spec0
    simp only [lift, bind_tc_ok]
    rw [read1, bind_tc_ok]
    cases checked1 : Std.U128.checked_mul (component values 1).magnitude
        (component values 1).magnitude with
    | none =>
      simp only [checked1, Std.U128.max_eq] at spec1
      refine ⟨.Err (), rfl, ?_⟩
      simp only [NormMeaning, normSquared, pow_two]
      omega
    | some square1 =>
      simp only [checked1] at spec1
      have specSum := Std.U128.checked_add_bv_spec square0 square1
      cases checkedSum : Std.U128.checked_add square0 square1 with
      | none =>
        simp only [checkedSum, Std.U128.max_eq] at specSum
        refine ⟨.Err (), by simp [checkedSum], ?_⟩
        simp only [NormMeaning, normSquared, pow_two]
        omega
      | some total =>
        simp only [checkedSum] at specSum
        refine ⟨.Ok total, by simp [checkedSum], ?_⟩
        simp only [NormMeaning, normSquared, pow_two]
        omega

theorem norm_squared_of_success (values : Pair) (returned : Std.U128)
    (actual : reference.free_surface.norm_squared values = ok (.Ok returned)) :
    returned.val = normSquared values := by
  obtain ⟨reply, called, meaning⟩ := norm_squared_exact values
  have same := Result.ok.inj (called.symm.trans actual)
  simpa only [same, NormMeaning] using meaning

theorem norm_squared_total (values : Pair) (small : normSquared values < 2 ^ 128) :
    ∃ returned, reference.free_surface.norm_squared values = ok (.Ok returned) ∧
      returned.val = normSquared values := by
  obtain ⟨reply, called, meaning⟩ := norm_squared_exact values
  cases reply with
  | Ok returned => exact ⟨returned, called, meaning⟩
  | Err error => simp only [NormMeaning] at meaning; omega

theorem normSquared_integer (values : Pair) :
    (normSquared values : ℤ) = signedValue (component values 0) ^ 2 +
      signedValue (component values 1) ^ 2 := by
  simp only [normSquared, Nat.cast_add, Nat.cast_pow, signedValue_sq]

private theorem bind_success {α β : Type} (call : Result α) (next : α → Result β)
    {returned : β} (actual : call >>= next = ok returned) :
    ∃ input, call = ok input ∧ next input = ok returned := by
  cases call <;> simp_all [bind_tc_ok, bind_tc_fail, bind_tc_div]

private theorem multiply_magnitude (value returned : Signed) (factor : Std.U128)
    (actual : reference.free_surface.multiply value factor = ok (.Ok returned)) :
    returned.magnitude.val = value.magnitude.val * factor.val := by
  have exact_value := (multiply_of_success value returned factor actual).1
  have absolute := congrArg Int.natAbs exact_value
  simpa only [signedValue_abs, Int.natAbs_mul, Int.natAbs_natCast] using absolute

local macro "unpack_checked " input:ident called:ident rest:ident " from " actual:ident : tactic =>
  `(tactic|
    (obtain ⟨reply, $called, $rest⟩ := bind_success _ _ $actual
     have has_value : ∃ value, reply = core.result.Result.Ok value := by
       cases reply with
       | Ok value => exact ⟨value, rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $rest:ident
     obtain ⟨$input, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $rest:ident
     dsimp only [core.result.Result.Insts.CoreOpsTry.branch] at $rest:ident
     simp only [bind_tc_ok] at $rest:ident))

theorem q_numerator_of_success (force height : Std.U64) (kn kd : Std.U128)
    (returned : Signed)
    (actual : reference.free_surface.q_numerator force height kn kd = ok (.Ok returned)) :
    signedValue returned = (kd.val : ℤ) * wordValue force -
      (kn.val : ℤ) * wordValue height ∧ Canonical returned := by
  obtain ⟨f, f_call, f_value, _, _⟩ := decode_exact force
  obtain ⟨h, h_call, h_value, _, _⟩ := decode_exact height
  unfold reference.free_surface.q_numerator at actual
  rw [f_call, bind_tc_ok] at actual
  unpack_checked ft ft_call rest from actual
  rw [h_call, bind_tc_ok] at rest
  unpack_checked ht ht_call rest from rest
  obtain ⟨negative, negative_call, negative_value, _, _⟩ := negate_exact ht
  rw [negative_call, bind_tc_ok] at rest
  obtain ⟨added_value, canonical⟩ := add_of_success ft negative returned rest
  have ft_value := (multiply_of_success f ft kd ft_call).1
  have ht_value := (multiply_of_success h ht kn ht_call).1
  refine ⟨?_, canonical⟩
  rw [added_value, negative_value, ft_value, ht_value, f_value, h_value]
  ring

theorem q_numerator_total (force height : Std.U64) (kn kd : Std.U128)
    (small : (wordValue force).natAbs * kd.val + (wordValue height).natAbs * kn.val < 2 ^ 128) :
    ∃ returned, reference.free_surface.q_numerator force height kn kd = ok (.Ok returned) ∧
      signedValue returned = (kd.val : ℤ) * wordValue force -
        (kn.val : ℤ) * wordValue height ∧ Canonical returned ∧
      returned.magnitude.val ≤
        (wordValue force).natAbs * kd.val + (wordValue height).natAbs * kn.val := by
  obtain ⟨f, f_call, f_value, _, _⟩ := decode_exact force
  obtain ⟨h, h_call, h_value, _, _⟩ := decode_exact height
  have fm : f.magnitude.val = (wordValue force).natAbs := by
    rw [← f_value, signedValue_abs]
  have hm : h.magnitude.val = (wordValue height).natAbs := by
    rw [← h_value, signedValue_abs]
  obtain ⟨ft, ft_call, _, _⟩ := multiply_total f kd (by rw [fm]; omega)
  obtain ⟨ht, ht_call, _, _⟩ := multiply_total h kn (by rw [hm]; omega)
  obtain ⟨negative, negative_call, negative_value, _, _⟩ := negate_exact ht
  have bound : (signedValue ft + signedValue negative).natAbs ≤
      (wordValue force).natAbs * kd.val + (wordValue height).natAbs * kn.val := by
    calc
      _ ≤ (signedValue ft).natAbs + (signedValue negative).natAbs := Int.natAbs_add_le _ _
      _ = _ := by
        rw [negative_value, Int.natAbs_neg, signedValue_abs, signedValue_abs,
          multiply_magnitude f ft kd ft_call, multiply_magnitude h ht kn ht_call, fm, hm]
  obtain ⟨returned, added, represented, canonical⟩ := add_total ft negative (by omega)
  have called : reference.free_surface.q_numerator force height kn kd = ok (.Ok returned) := by
    simp [reference.free_surface.q_numerator, f_call, ft_call, h_call, ht_call,
      negative_call, added, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine ⟨returned, called, (q_numerator_of_success force height kn kd returned called).1,
    canonical, ?_⟩
  rw [← signedValue_abs, represented]
  exact bound

theorem q_numerator_admitted_total (force height : Std.U64) (kn kd : Std.U128)
    (kn_small : kn.val < 2 ^ 73) (kd_small : kd.val < 2 ^ 72)
    (force_small : (wordValue force).natAbs ≤ 2 ^ 36)
    (height_small : (wordValue height).natAbs ≤ 2 ^ 36) :
    ∃ returned, reference.free_surface.q_numerator force height kn kd = ok (.Ok returned) ∧
      signedValue returned = (kd.val : ℤ) * wordValue force -
        (kn.val : ℤ) * wordValue height ∧ Canonical returned ∧
      returned.magnitude.val < 2 ^ 110 := by
  have force_product := Nat.mul_le_mul force_small (Nat.le_of_lt kd_small)
  have height_product := Nat.mul_le_mul height_small (Nat.le_of_lt kn_small)
  have small : (wordValue force).natAbs * kd.val + (wordValue height).natAbs * kn.val <
      2 ^ 110 := by norm_num at force_product height_product ⊢; omega
  obtain ⟨returned, called, represented, canonical, bounded⟩ :=
    q_numerator_total force height kn kd (by omega)
  exact ⟨returned, called, represented, canonical, by omega⟩

def Representable (value : Signed) : Prop :=
  -(2 ^ 63 : ℤ) ≤ signedValue value ∧ signedValue value < 2 ^ 63

theorem wordValue_bounds (word : Std.U64) :
    -(2 ^ 63 : ℤ) ≤ wordValue word ∧ wordValue word < 2 ^ 63 := by
  have bound : word.val < 2 ^ 64 := word.bv.isLt
  unfold wordValue
  split_ifs <;> omega

def EncodeMeaning (value : Signed)
    (reply : core.result.Result Std.U64 reference.free_surface.Capacity) : Prop :=
  match reply with
  | .Ok returned => wordValue returned = signedValue value
  | .Err _ => ¬Representable value

theorem encode_exact (value : Signed) :
    ∃ reply, reference.free_surface.encode value = ok reply ∧ EncodeMeaning value reply := by
  have threshold : (1#u128 <<< 63#i32 : Result Std.U128) = ok 9223372036854775808#u128 := rfl
  unfold reference.free_surface.encode
  cases flag : value.negative
  · simp only [Bool.false_eq_true, ↓reduceIte, threshold, bind_tc_ok]
    by_cases excess : value.magnitude ≥ 9223372036854775808#u128
    · refine ⟨.Err (), by simp [excess], ?_⟩
      simp only [EncodeMeaning, Representable, signedValue, flag, Bool.false_eq_true, ↓reduceIte]
      have : 2 ^ 63 ≤ value.magnitude.val := by scalar_tac
      omega
    · have small : value.magnitude.val < 2 ^ 63 := by scalar_tac
      have cast : (UScalar.cast .U64 value.magnitude).val = value.magnitude.val := by
        apply UScalar.cast_val_mod_pow_of_inBounds_eq
        change value.magnitude.val < 2 ^ 64
        omega
      refine ⟨.Ok (UScalar.cast .U64 value.magnitude), by simp [excess, lift, bind_tc_ok], ?_⟩
      simp only [EncodeMeaning, wordValue, cast, if_pos small, signedValue, flag,
        Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    by_cases zero : value.magnitude = 0#u128
    · have cast_zero : UScalar.cast .U64 0#u128 = 0#u64 := by
        have val : (UScalar.cast .U64 0#u128).val = 0 := by
          rw [UScalar.cast_val_eq]
          rfl
        scalar_tac
      refine ⟨.Ok 0#u64, by simp [zero, threshold, lift, bind_tc_ok, cast_zero], ?_⟩
      simp [EncodeMeaning, wordValue, signedValue, flag, zero]
    · have nonzero : (value.magnitude != 0#u128) = true := by simp [zero]
      simp only [nonzero, ↓reduceIte, threshold, bind_tc_ok]
      by_cases excess : value.magnitude > 9223372036854775808#u128
      · refine ⟨.Err (), by simp [excess], ?_⟩
        simp only [EncodeMeaning, Representable, signedValue, flag, ↓reduceIte]
        have : 2 ^ 63 < value.magnitude.val := by scalar_tac
        omega
      · have small : value.magnitude.val ≤ 2 ^ 63 := by scalar_tac
        have positive : 0 < value.magnitude.val := by scalar_tac
        have cast : (UScalar.cast .U64 value.magnitude).val = value.magnitude.val := by
          apply UScalar.cast_val_mod_pow_of_inBounds_eq
          change value.magnitude.val < 2 ^ 64
          omega
        obtain ⟨predecessor, subtracted, difference, _⟩ := spec_imp_exists
          (Std.U64.sub_spec (x := UScalar.cast .U64 value.magnitude) (y := 1#u64)
            (by rw [cast]; exact positive))
        have complemented := complement64 predecessor
        have encoded : (~~~predecessor).val = 2 ^ 64 - value.magnitude.val := by
          rw [cast] at difference
          change predecessor.val = value.magnitude.val - 1 at difference
          omega
        refine ⟨.Ok (~~~predecessor),
          by simp [excess, lift, bind_tc_ok, subtracted], ?_⟩
        simp only [EncodeMeaning, wordValue, encoded,
          if_neg (by omega : ¬2 ^ 64 - value.magnitude.val < 2 ^ 63),
          signedValue, flag, ↓reduceIte]
        rw [Int.natCast_sub (by omega)]
        norm_num

theorem encode_of_success (value : Signed) (returned : Std.U64)
    (actual : reference.free_surface.encode value = ok (.Ok returned)) :
    wordValue returned = signedValue value ∧ Representable value := by
  obtain ⟨reply, called, meaning⟩ := encode_exact value
  have same := Result.ok.inj (called.symm.trans actual)
  have represented : wordValue returned = signedValue value := by
    simpa only [same, EncodeMeaning] using meaning
  exact ⟨represented, by simpa only [Representable, ← represented] using wordValue_bounds returned⟩

theorem encode_total (value : Signed) (within : Representable value) :
    ∃ returned, reference.free_surface.encode value = ok (.Ok returned) ∧
      wordValue returned = signedValue value := by
  obtain ⟨reply, called, meaning⟩ := encode_exact value
  cases reply with
  | Ok returned => exact ⟨returned, called, meaning⟩
  | Err error => exact False.elim (meaning within)

abbrev Wide := reference.Register 4#usize

def limb (register : Wide) (index : Fin 4) : Std.U64 := register.limbs.val[index.val]!

theorem wide_expansion (register : Wide) :
    denote register = (limb register 0).val + (limb register 1).val * 2 ^ 64 +
      (limb register 2).val * 2 ^ 128 + (limb register 3).val * 2 ^ 192 := by
  simp only [denote, show (4#usize).val = 4 from rfl, value_succ, value_zero,
    limb, pow_zero, mul_one, zero_add]
  norm_num [radix]

theorem limb_read (register : Wide) (index : Std.Usize) (inside : index.val < 4) :
    Array.index_usize register.limbs index = ok (limb register ⟨index.val, inside⟩) := by
  obtain ⟨entry, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec register.limbs index (by simpa using inside))
  have within : index.val < register.limbs.val.length := by simpa using inside
  simpa only [limb, getElem!_pos register.limbs.val index.val within, same] using called

private theorem limb3_zero (register : Wide) (small : denote register < 2 ^ 192) :
    limb register 3 = 0#u64 := by
  have expanded := wide_expansion register
  have zero : (limb register 3).val = 0 := by omega
  scalar_tac

theorem upper_limbs_zero (register : Wide) (small : denote register < 2 ^ 128) :
    limb register 2 = 0#u64 ∧ limb register 3 = 0#u64 := by
  have expanded := wide_expansion register
  have zero2 : (limb register 2).val = 0 := by omega
  have zero3 : (limb register 3).val = 0 := by omega
  constructor <;> scalar_tac

theorem wide_exact (value : Std.U128) :
    ∃ returned, reference.free_surface.wide value = ok returned ∧ denote returned = value.val := by
  obtain ⟨high, shifted, high_value, _⟩ := spec_imp_exists
    (Std.U128.ShiftRight_IScalar_spec value 64#i32 (by decide) (by decide))
  have high_nat : high.val = value.val / 2 ^ 64 := by
    simpa only [show (64#i32).toNat = 64 from rfl, Nat.shiftRight_eq_div_pow] using high_value
  have high_small : high.val < 2 ^ 64 := by
    have bound : value.val < 2 ^ 128 := value.bv.isLt
    rw [high_nat]
    omega
  have high_cast : (UScalar.cast .U64 high).val = high.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    exact high_small
  have low_cast : (UScalar.cast .U64 value).val = value.val % 2 ^ 64 :=
    UScalar.cast_val_eq _ _
  let returned : Wide := ⟨Array.make 4#usize
    [UScalar.cast .U64 value, UScalar.cast .U64 high, 0#u64, 0#u64]⟩
  refine ⟨returned, ?_, ?_⟩
  · simp only [reference.free_surface.wide, lift, bind_tc_ok, shifted]
    rfl
  · rw [wide_expansion]
    simp only [returned, limb, Array.make]
    norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, List.getElem!_cons_zero,
      List.getElem!_cons_succ, UScalar.ofNatCore_val_eq, zero_mul, add_zero,
      high_cast, low_cast, high_nat]
    have decomposition := Nat.mod_add_div value.val (2 ^ 64)
    norm_num at decomposition
    omega

theorem wide_of_success (value : Std.U128) (returned : Wide)
    (actual : reference.free_surface.wide value = ok returned) : denote returned = value.val := by
  obtain ⟨expected, called, represented⟩ := wide_exact value
  have same := Result.ok.inj (called.symm.trans actual)
  simpa only [same] using represented

private theorem mul_word_fit (source : Wide) (factor : Std.U64)
    (small : denote source * factor.val < 2 ^ 256) :
    ∃ returned, reference.Register.mul_word source factor = ok (returned, 0#u64) ∧
      denote returned = denote source * factor.val := by
  obtain ⟨⟨returned, carry⟩, called, represented⟩ := spec_imp_exists (mul_word_spec source factor)
  have arithmetic : denote returned + carry.val * 2 ^ 256 = denote source * factor.val := by
    simpa only [show (4#usize).val = 4 from rfl, radix, ← pow_mul] using represented
  have zero : carry.val = 0 := by omega
  have same : carry = 0#u64 := by scalar_tac
  exact ⟨returned, by simpa only [same] using called, by omega⟩

theorem square_exact (value : Std.U128) :
    ∃ returned, reference.free_surface.square value = ok (.Ok returned) ∧
      denote returned = value.val ^ 2 := by
  obtain ⟨source, source_call, source_value⟩ := wide_exact value
  have bounded : value.val ≤ 2 ^ 128 - 1 := by
    have bound : value.val < 2 ^ 128 := value.bv.isLt
    omega
  have low_cast : (UScalar.cast .U64 value).val = value.val % 2 ^ 64 :=
    UScalar.cast_val_eq _ _
  have low_small : (UScalar.cast .U64 value).val ≤ 2 ^ 64 - 1 := by scalar_tac
  have low_product := Nat.mul_le_mul bounded low_small
  obtain ⟨low, low_call, low_value⟩ := mul_word_fit source (UScalar.cast .U64 value)
    (by rw [source_value]; norm_num at low_product ⊢; omega)
  obtain ⟨upper, upper_call, upper_value, _⟩ := spec_imp_exists
    (Std.U128.ShiftRight_IScalar_spec value 64#i32 (by decide) (by decide))
  have upper_nat : upper.val = value.val / 2 ^ 64 := by
    simpa only [show (64#i32).toNat = 64 from rfl, Nat.shiftRight_eq_div_pow] using upper_value
  have upper_small : upper.val < 2 ^ 64 := by rw [upper_nat]; omega
  have upper_cast : (UScalar.cast .U64 upper).val = upper.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    exact upper_small
  have high_small : (UScalar.cast .U64 upper).val ≤ 2 ^ 64 - 1 := by scalar_tac
  have high_product := Nat.mul_le_mul bounded high_small
  obtain ⟨high, high_call, high_value⟩ := mul_word_fit source (UScalar.cast .U64 upper)
    (by rw [source_value]; norm_num at high_product ⊢; omega)
  have high_bound : denote high < 2 ^ 192 := by
    rw [high_value, source_value]
    norm_num at high_product ⊢
    omega
  have high_zero := limb3_zero high high_bound
  let shifted : Wide := ⟨Array.make 4#usize [0#u64, limb high 0, limb high 1, limb high 2]⟩
  have shifted_value : denote shifted = denote high * 2 ^ 64 := by
    rw [wide_expansion, wide_expansion high, high_zero]
    simp only [shifted, limb, Array.make]
    norm_num
    ring
  have decomposition : (UScalar.cast .U64 value).val +
      (UScalar.cast .U64 upper).val * 2 ^ 64 = value.val := by
    rw [low_cast, upper_cast, upper_nat]
    simpa only [Nat.mul_comm] using Nat.mod_add_div value.val (2 ^ 64)
  have sum_value : denote low + denote shifted = value.val ^ 2 := by
    rw [low_value, shifted_value, high_value, source_value]
    nlinarith only [congrArg (fun n => value.val * n) decomposition]
  have square_small := Nat.mul_le_mul bounded bounded
  obtain ⟨returned, added, returned_value⟩ := overflowing_add_exact low shifted
    (by rw [sum_value]; norm_num [radix, pow_two] at square_small ⊢; omega)
  have read0 : Array.index_usize high.limbs 0#usize = ok (limb high 0) :=
    limb_read high 0#usize (by decide)
  have read1 : Array.index_usize high.limbs 1#usize = ok (limb high 1) :=
    limb_read high 1#usize (by decide)
  have read2 : Array.index_usize high.limbs 2#usize = ok (limb high 2) :=
    limb_read high 2#usize (by decide)
  have read3 : Array.index_usize high.limbs 3#usize = ok 0#u64 := by
    have read : Array.index_usize high.limbs 3#usize = ok (limb high 3) :=
      limb_read high 3#usize (by decide)
    simpa only [high_zero] using read
  refine ⟨returned, ?_, by simpa only [sum_value] using returned_value⟩
  simp! only [reference.free_surface.square, source_call, lift, bind_tc_ok,
    low_call, upper_call, high_call]
  simp! only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, read3, read0, read1,
    read2, bind_tc_ok, from_limbs_spec]
  change (do let pair ← reference.Register.overflowing_add low shifted
             if pair.1 then ok (core.result.Result.Err ())
             else ok (core.result.Result.Ok pair.2)) = ok (core.result.Result.Ok returned)
  simp only [added, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]

theorem square_of_success (value : Std.U128) (returned : Wide)
    (actual : reference.free_surface.square value = ok (.Ok returned)) :
    denote returned = value.val ^ 2 := by
  obtain ⟨expected, called, represented⟩ := square_exact value
  have same := core.result.Result.Ok.inj (Result.ok.inj (called.symm.trans actual))
  simpa only [same] using represented

def WithinBounds (q : Pair) (denominator : Std.U128) : Prop :=
  normSquared q * 2 ^ 24 < 2 ^ 256 ∧ denominator.val * 2 ^ 44 < 2 ^ 128 ∧
    (denominator.val * 2 ^ 44) ^ 2 * 25 < 2 ^ 256

def WithinMeaning (q : Pair) (denominator : Std.U128)
    (reply : core.result.Result Bool reference.free_surface.Capacity) : Prop :=
  match reply with
  | .Ok returned => (returned = true ↔
      normSquared q * 2 ^ 24 ≤ (denominator.val * 2 ^ 44) ^ 2 * 25)
  | .Err _ => ¬WithinBounds q denominator

theorem within_q_exact (q : Pair) (denominator : Std.U128) :
    ∃ reply, reference.free_surface.within_q q denominator = ok reply ∧
      WithinMeaning q denominator reply := by
  have read0 : Array.index_usize q 0#usize = ok (component q 0) :=
    component_read q 0#usize (by decide)
  have read1 : Array.index_usize q 1#usize = ok (component q 1) :=
    component_read q 1#usize (by decide)
  obtain ⟨square0, call0, value0⟩ := square_exact (component q 0).magnitude
  obtain ⟨square1, call1, value1⟩ := square_exact (component q 1).magnitude
  obtain ⟨⟨carry, sum⟩, sum_call, sum_value⟩ := spec_imp_exists
    (overflowing_add_spec square0 square1)
  have sum_arithmetic : denote sum + carry.toNat * 2 ^ 256 = normSquared q := by
    simpa only [value0, value1, normSquared, show (4#usize).val = 4 from rfl,
      radix, ← pow_mul] using sum_value
  unfold reference.free_surface.within_q
  simp! only [read0, call0, read1, call1, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, sum_call]
  cases carry
  · simp! only [Bool.false_eq_true, ↓reduceIte]
    have sum_exact : denote sum = normSquared q := by simpa using sum_arithmetic
    have shift24 : (1#u64 <<< 24#i32 : Result Std.U64) = ok 16777216#u64 := rfl
    simp only [shift24, bind_tc_ok]
    obtain ⟨⟨left, left_carry⟩, left_call, left_value⟩ := spec_imp_exists
      (mul_word_spec sum 16777216#u64)
    have left_arithmetic : denote left + left_carry.val * 2 ^ 256 = normSquared q * 2 ^ 24 := by
      simpa only [sum_exact, show (16777216#u64).val = 2 ^ 24 from rfl,
        show (4#usize).val = 4 from rfl, radix, ← pow_mul] using left_value
    simp! only [left_call, bind_tc_ok]
    by_cases excess_left : left_carry ≠ 0#u64
    · have nonzero : (left_carry != 0#u64) = true := by simp [excess_left]
      refine ⟨.Err (), by simp only [nonzero, ↓reduceIte], ?_⟩
      have positive : 0 < left_carry.val := by scalar_tac
      simp only [WithinMeaning, WithinBounds]
      omega
    · have zero : left_carry = 0#u64 := Classical.not_not.mp excess_left
      simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have left_exact : denote left = normSquared q * 2 ^ 24 := by
        rw [zero] at left_arithmetic
        simpa using left_arithmetic
      have shift44 : (1#u128 <<< 44#i32 : Result Std.U128) = ok 17592186044416#u128 := rfl
      simp only [shift44, bind_tc_ok]
      have denominator_spec := Std.U128.checked_mul_bv_spec denominator 17592186044416#u128
      cases checked : Std.U128.checked_mul denominator 17592186044416#u128 with
      | none =>
        refine ⟨.Err (), by simp [lift, bind_tc_ok], ?_⟩
        simp only [checked, Std.U128.max_eq] at denominator_spec
        simp only [WithinMeaning, WithinBounds]
        change 340282366920938463463374607431768211455 < denominator.val * 2 ^ 44 at denominator_spec
        omega
      | some scaled =>
        simp only [checked] at denominator_spec
        simp only [lift, bind_tc_ok]
        obtain ⟨denominator_square, square_call, square_value⟩ := square_exact scaled
        simp! only [square_call, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
        obtain ⟨⟨right, right_carry⟩, right_call, right_value⟩ := spec_imp_exists
          (mul_word_spec denominator_square 25#u64)
        have scaled_value : scaled.val = denominator.val * 2 ^ 44 := denominator_spec.2.1
        have right_arithmetic : denote right + right_carry.val * 2 ^ 256 =
            (denominator.val * 2 ^ 44) ^ 2 * 25 := by
          simpa only [square_value, scaled_value, show (25#u64).val = 25 from rfl,
            show (4#usize).val = 4 from rfl, radix, ← pow_mul] using right_value
        simp! only [right_call, bind_tc_ok]
        by_cases excess_right : right_carry ≠ 0#u64
        · have nonzero : (right_carry != 0#u64) = true := by simp [excess_right]
          refine ⟨.Err (), by simp only [nonzero, ↓reduceIte], ?_⟩
          have positive : 0 < right_carry.val := by scalar_tac
          simp only [WithinMeaning, WithinBounds]
          omega
        · have zero : right_carry = 0#u64 := Classical.not_not.mp excess_right
          simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have right_exact : denote right = (denominator.val * 2 ^ 44) ^ 2 * 25 := by
            rw [zero] at right_arithmetic
            simpa using right_arithmetic
          obtain ⟨order, compared, ordered⟩ := spec_imp_exists (compare_spec left right)
          change Ordered (denote left) (denote right) order at ordered
          rw [left_exact, right_exact] at ordered
          cases order
          · refine ⟨.Ok true, by simp [compared, bind_tc_ok], ?_⟩
            simp only [WithinMeaning, true_iff]
            exact Nat.le_of_lt ordered
          · refine ⟨.Ok true, by simp [compared, bind_tc_ok], ?_⟩
            simp only [WithinMeaning, true_iff]
            exact Nat.le_of_eq ordered
          · refine ⟨.Ok false, by simp [compared, bind_tc_ok], ?_⟩
            simp only [WithinMeaning, Bool.false_eq_true, false_iff]
            exact Nat.not_le_of_gt ordered
  · refine ⟨.Err (), by simp, ?_⟩
    simp only [Bool.toNat_true, one_mul] at sum_arithmetic
    simp only [WithinMeaning, WithinBounds]
    omega

theorem within_q_of_success (q : Pair) (denominator : Std.U128) (returned : Bool)
    (actual : reference.free_surface.within_q q denominator = ok (.Ok returned)) :
    returned = true ↔ normSquared q * 2 ^ 24 ≤ (denominator.val * 2 ^ 44) ^ 2 * 25 := by
  obtain ⟨reply, called, meaning⟩ := within_q_exact q denominator
  have same := Result.ok.inj (called.symm.trans actual)
  simpa only [same, WithinMeaning] using meaning

theorem within_q_total (q : Pair) (denominator : Std.U128)
    (bounds : WithinBounds q denominator) :
    ∃ returned, reference.free_surface.within_q q denominator = ok (.Ok returned) ∧
      (returned = true ↔ normSquared q * 2 ^ 24 ≤ (denominator.val * 2 ^ 44) ^ 2 * 25) := by
  obtain ⟨reply, called, meaning⟩ := within_q_exact q denominator
  cases reply with
  | Ok returned => exact ⟨returned, called, meaning⟩
  | Err error => exact False.elim (meaning bounds)

theorem within_q_admitted_bounds (q : Pair) (denominator : Std.U128)
    (q0_small : (component q 0).magnitude.val < 2 ^ 110)
    (q1_small : (component q 1).magnitude.val < 2 ^ 110)
    (denominator_small : denominator.val < 2 ^ 72) : WithinBounds q denominator := by
  have bound0 := Nat.mul_le_mul (Nat.le_of_lt q0_small) (Nat.le_of_lt q0_small)
  have bound1 := Nat.mul_le_mul (Nat.le_of_lt q1_small) (Nat.le_of_lt q1_small)
  have scaled_bound : denominator.val * 2 ^ 44 ≤ 2 ^ 116 := by omega
  have square_bound := Nat.mul_le_mul scaled_bound scaled_bound
  simp only [WithinBounds, normSquared, pow_two]
  norm_num at bound0 bound1 square_bound ⊢
  omega

open Navier.Semantics.NearestRounding

private theorem pack_exact (low high : Std.U64) :
    ∃ shifted, (core.convert.num.FromU128U64.from high <<< 64#i32 : Result Std.U128) = ok shifted ∧
      ((core.convert.num.FromU128U64.from low) ||| shifted).val = low.val + high.val * 2 ^ 64 := by
  obtain ⟨shifted, called, represented, _⟩ := spec_imp_exists
    (Std.U128.ShiftLeft_IScalar_spec (core.convert.num.FromU128U64.from high) 64#i32
      (by decide) (by decide))
  have high_bound : high.val < 2 ^ 64 := high.bv.isLt
  have low_bound : low.val < 2 ^ 64 := low.bv.isLt
  have shifted_value : shifted.val = high.val * 2 ^ 64 := by
    simpa only [show (64#i32).toNat = 64 from rfl, Nat.shiftLeft_eq, cast64_128,
      Std.U128.size, Std.U128.numBits,
      show UScalarTy.U128.numBits = 128 from rfl,
      Nat.mod_eq_of_lt (by omega : high.val * 2 ^ 64 < 2 ^ 128)] using represented
  refine ⟨shifted, called, ?_⟩
  rw [UScalar.val_or, cast64_128, shifted_value, Nat.or_comm]
  have combined := Nat.two_pow_add_eq_or_of_lt low_bound high.val
  rw [Nat.mul_comm (2 ^ 64) high.val] at combined
  rw [← combined]
  omega

private theorem nearest_upper {numerator denominator rounded : Nat}
    (nearest : NearestEven numerator denominator rounded) :
    2 * (rounded * denominator) ≤ 2 * numerator + denominator := by
  have triangle := Nat.dist_tri_right numerator (rounded * denominator)
  have half := nearest.1
  omega

private theorem positive64 {word : Std.U64} (nonzero : word ≠ 0#u64) : 0 < word.val := by
  scalar_tac

def IncrementBounds (q : Signed) (beta : Std.U64) (denominator : Std.U128) : Prop :=
  0 < denominator.val ∧ denominator.val * 2 ^ 53 < 2 ^ 128 ∧
    q.magnitude.val * beta.val < 2 ^ 256 ∧
    2 * (q.magnitude.val * beta.val) + denominator.val * 2 ^ 53 <
      2 ^ 129 * (denominator.val * 2 ^ 53)

def IncrementMeaning (q : Signed) (beta : Std.U64) (denominator : Std.U128)
    (reply : core.result.Result Signed reference.free_surface.Capacity) : Prop :=
  match reply with
  | .Ok returned => 0 < denominator.val ∧
      NearestEven (q.magnitude.val * beta.val) (denominator.val * 2 ^ 53) returned.magnitude.val ∧
      signedValue returned = (if q.negative then -(returned.magnitude.val : ℤ) else returned.magnitude.val) ∧
      Canonical returned
  | .Err _ => ¬IncrementBounds q beta denominator

theorem increment_exact (q : Signed) (beta : Std.U64) (denominator : Std.U128) :
    ∃ reply, reference.free_surface.increment q beta denominator = ok reply ∧
      IncrementMeaning q beta denominator reply := by
  obtain ⟨source, source_call, source_value⟩ := wide_exact q.magnitude
  obtain ⟨⟨numerator, carry⟩, multiplied, numerator_value⟩ := spec_imp_exists
    (mul_word_spec source beta)
  have numerator_arithmetic : denote numerator + carry.val * 2 ^ 256 = q.magnitude.val * beta.val := by
    simpa only [source_value, show (4#usize).val = 4 from rfl, radix, ← pow_mul] using numerator_value
  unfold reference.free_surface.increment
  simp! only [source_call, multiplied, bind_tc_ok]
  by_cases excess : carry ≠ 0#u64
  · have nonzero : (carry != 0#u64) = true := by simp [excess]
    refine ⟨.Err (), by simp only [nonzero, ↓reduceIte], ?_⟩
    have positive : 0 < carry.val := by scalar_tac
    simp only [IncrementMeaning, IncrementBounds]
    omega
  · have zero : carry = 0#u64 := Classical.not_not.mp excess
    simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have numerator_exact : denote numerator = q.magnitude.val * beta.val := by
      rw [zero] at numerator_arithmetic
      simpa using numerator_arithmetic
    have shift53 : (1#u128 <<< 53#i32 : Result Std.U128) = ok 9007199254740992#u128 := rfl
    simp only [shift53, bind_tc_ok]
    have denominator_spec := Std.U128.checked_mul_bv_spec denominator 9007199254740992#u128
    cases checked : Std.U128.checked_mul denominator 9007199254740992#u128 with
    | none =>
      refine ⟨.Err (), by simp [lift, bind_tc_ok], ?_⟩
      simp only [checked, Std.U128.max_eq] at denominator_spec
      simp only [IncrementMeaning, IncrementBounds]
      change 340282366920938463463374607431768211455 < denominator.val * 2 ^ 53 at denominator_spec
      omega
    | some scaled =>
      simp only [checked] at denominator_spec
      simp only [lift, bind_tc_ok]
      have scaled_value : scaled.val = denominator.val * 2 ^ 53 := denominator_spec.2.1
      obtain ⟨divisor, divisor_call, divisor_value⟩ := wide_exact scaled
      obtain ⟨nonzero, nonzero_call, nonzero_value⟩ := spec_imp_exists (nonzero_new_spec divisor)
      simp only [divisor_call, bind_tc_ok, nonzero_call]
      by_cases empty : denote divisor = 0
      · have none : nonzero = none := by simpa only [if_pos empty] using nonzero_value
        refine ⟨.Err (), by simp only [none], ?_⟩
        simp only [IncrementMeaning, IncrementBounds]
        rw [divisor_value, scaled_value] at empty
        omega
      · have some : nonzero = some divisor := by simpa only [if_neg empty] using nonzero_value
        simp only [some]
        have positive : 0 < denote divisor := Nat.pos_of_ne_zero empty
        obtain ⟨rounded, rounded_call, nearest⟩ := div_round_ties_even_exact numerator divisor positive
        rw [numerator_exact, divisor_value, scaled_value] at nearest
        have upper := nearest_upper nearest
        simp only [rounded_call, bind_tc_ok]
        have read2 : Array.index_usize rounded.limbs 2#usize = ok (limb rounded 2) :=
          limb_read rounded 2#usize (by decide)
        rw [read2, bind_tc_ok]
        by_cases excess2 : limb rounded 2 ≠ 0#u64
        · have nonzero : (limb rounded 2 != 0#u64) = true := by simp [excess2]
          refine ⟨.Err (), by simp only [nonzero, ↓reduceIte], ?_⟩
          have limb_positive := positive64 excess2
          have expanded := wide_expansion rounded
          have large : 2 ^ 128 ≤ denote rounded := by omega
          simp only [IncrementMeaning]
          rintro ⟨_, _, _, fits⟩
          have multiplied := Nat.mul_le_mul_right (denominator.val * 2 ^ 53) large
          nlinarith only [upper, multiplied, fits]
        · have zero2 : limb rounded 2 = 0#u64 := Classical.not_not.mp excess2
          simp only [zero2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have read3 : Array.index_usize rounded.limbs 3#usize = ok (limb rounded 3) :=
            limb_read rounded 3#usize (by decide)
          rw [read3, bind_tc_ok]
          by_cases excess3 : limb rounded 3 ≠ 0#u64
          · have nonzero : (limb rounded 3 != 0#u64) = true := by simp [excess3]
            refine ⟨.Err (), by simp only [nonzero, ↓reduceIte], ?_⟩
            have limb_positive := positive64 excess3
            have expanded := wide_expansion rounded
            have large : 2 ^ 128 ≤ denote rounded := by omega
            simp only [IncrementMeaning]
            rintro ⟨_, _, _, fits⟩
            have multiplied := Nat.mul_le_mul_right (denominator.val * 2 ^ 53) large
            nlinarith only [upper, multiplied, fits]
          · have zero3 : limb rounded 3 = 0#u64 := Classical.not_not.mp excess3
            simp only [zero3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have read0 : Array.index_usize rounded.limbs 0#usize = ok (limb rounded 0) :=
              limb_read rounded 0#usize (by decide)
            have read1 : Array.index_usize rounded.limbs 1#usize = ok (limb rounded 1) :=
              limb_read rounded 1#usize (by decide)
            obtain ⟨shifted, shifted_call, packed⟩ := pack_exact (limb rounded 0) (limb rounded 1)
            let magnitude := (core.convert.num.FromU128U64.from (limb rounded 0)) ||| shifted
            have magnitude_value : magnitude.val = denote rounded := by
              have expanded := wide_expansion rounded
              rw [zero2, zero3] at expanded
              simp only [show (0#u64).val = 0 from rfl, zero_mul, add_zero] at expanded
              exact packed.trans expanded.symm
            refine ⟨.Ok (normalized q.negative magnitude), ?_, ?_, ?_, ?_, normalized_canonical _ _⟩
            · cases flag : q.negative <;>
                simp [read0, read1, bind_tc_ok, shifted_call, magnitude, normalized]
            · rw [divisor_value, scaled_value] at positive
              omega
            · simpa only [normalized, magnitude_value] using nearest
            · exact normalized_value _ _

theorem increment_of_success (q returned : Signed) (beta : Std.U64) (denominator : Std.U128)
    (actual : reference.free_surface.increment q beta denominator = ok (.Ok returned)) :
    0 < denominator.val ∧
      NearestEven (q.magnitude.val * beta.val) (denominator.val * 2 ^ 53) returned.magnitude.val ∧
      signedValue returned = (if q.negative then -(returned.magnitude.val : ℤ) else returned.magnitude.val) ∧
      Canonical returned := by
  obtain ⟨reply, called, meaning⟩ := increment_exact q beta denominator
  have same := Result.ok.inj (called.symm.trans actual)
  simpa only [same, IncrementMeaning] using meaning

theorem increment_total (q : Signed) (beta : Std.U64) (denominator : Std.U128)
    (bounds : IncrementBounds q beta denominator) :
    ∃ returned, reference.free_surface.increment q beta denominator = ok (.Ok returned) ∧
      0 < denominator.val ∧
      NearestEven (q.magnitude.val * beta.val) (denominator.val * 2 ^ 53) returned.magnitude.val ∧
      signedValue returned = (if q.negative then -(returned.magnitude.val : ℤ) else returned.magnitude.val) ∧
      Canonical returned := by
  obtain ⟨reply, called, meaning⟩ := increment_exact q beta denominator
  cases reply with
  | Ok returned => exact ⟨returned, called, meaning⟩
  | Err error => exact False.elim (meaning bounds)

theorem increment_admitted_bounds (q : Signed) (beta : Std.U64) (denominator : Std.U128)
    (q_small : q.magnitude.val < 2 ^ 110) (beta_small : beta.val < 2 ^ 48)
    (denominator_positive : 0 < denominator.val) (denominator_small : denominator.val < 2 ^ 72) :
    IncrementBounds q beta denominator := by
  have product_bound := Nat.mul_le_mul (Nat.le_of_lt q_small) (Nat.le_of_lt beta_small)
  simp only [IncrementBounds]
  norm_num at product_bound ⊢
  omega

private theorem integer_distance (left right : Nat) :
    ((left : ℤ) - right).natAbs = Nat.dist left right := by
  by_cases ordered : left ≤ right
  · rw [Nat.dist_eq_sub_of_le ordered,
      show (left : ℤ) - right = -((right - left : Nat) : ℤ) from by omega,
      Int.natAbs_neg, Int.natAbs_natCast]
  · have opposite : right ≤ left := by omega
    rw [Nat.dist_eq_sub_of_le_right opposite,
      show (left : ℤ) - right = ((left - right : Nat) : ℤ) from by omega,
      Int.natAbs_natCast]

private theorem signed_distance (q returned : Signed) (beta : Std.U64) (denominator : Nat)
    (restored : signedValue returned =
      if q.negative then -(returned.magnitude.val : ℤ) else returned.magnitude.val) :
    (signedValue returned * denominator - signedValue q * beta.val).natAbs =
      Nat.dist (q.magnitude.val * beta.val) (returned.magnitude.val * denominator) := by
  rw [restored]
  unfold signedValue
  cases flag : q.negative
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Nat.cast_mul, ← Nat.cast_mul, integer_distance, Nat.dist_comm]
  · simp only [↓reduceIte]
    rw [show -(returned.magnitude.val : ℤ) * denominator - -(q.magnitude.val : ℤ) * beta.val =
      -(((returned.magnitude.val * denominator : Nat) : ℤ) -
        ((q.magnitude.val * beta.val : Nat) : ℤ)) from by push_cast; ring,
      Int.natAbs_neg, integer_distance, Nat.dist_comm]

theorem increment_half_unit (q returned : Signed) (beta : Std.U64) (denominator : Std.U128)
    (actual : reference.free_surface.increment q beta denominator = ok (.Ok returned)) :
    2 * (signedValue returned * (denominator.val * 2 ^ 53 : Nat) -
      signedValue q * beta.val).natAbs ≤ denominator.val * 2 ^ 53 ∧
      (2 * (signedValue returned * (denominator.val * 2 ^ 53 : Nat) -
        signedValue q * beta.val).natAbs = denominator.val * 2 ^ 53 →
          returned.magnitude.val % 2 = 0) := by
  obtain ⟨_, nearest, restored, _⟩ := increment_of_success q returned beta denominator actual
  rw [signed_distance q returned beta (denominator.val * 2 ^ 53) restored]
  exact nearest

theorem within_q_component_bound (q : Pair) (denominator : Std.U128)
    (actual : reference.free_surface.within_q q denominator = ok (.Ok true)) :
    (component q 0).magnitude.val ≤ 5 * denominator.val * 2 ^ 32 ∧
      (component q 1).magnitude.val ≤ 5 * denominator.val * 2 ^ 32 := by
  have coupled := (within_q_of_success q denominator true actual).mp rfl
  simp only [normSquared, pow_two] at coupled
  constructor <;> nlinarith

theorem wordValue_injective : Function.Injective wordValue := by
  intro left right same
  have left_bound : left.val < 2 ^ 64 := left.bv.isLt
  have right_bound : right.val < 2 ^ 64 := right.bv.isLt
  have equal : left.val = right.val := by
    unfold wordValue at same
    split_ifs at same <;> omega
  scalar_tac

theorem decode_encode (word : Std.U64) :
    ∃ decoded, reference.free_surface.decode word = ok decoded ∧
      reference.free_surface.encode decoded = ok (.Ok word) := by
  obtain ⟨decoded, called, represented, _, _⟩ := decode_exact word
  have within : Representable decoded := by
    simpa only [Representable, represented] using wordValue_bounds word
  obtain ⟨encoded, encoded_call, encoded_value⟩ := encode_total decoded within
  have same := wordValue_injective (encoded_value.trans represented)
  exact ⟨decoded, called, by simpa only [same] using encoded_call⟩

theorem advance_returns (height : Std.U64) (q : Signed) (beta : Std.U64) (denominator : Std.U128) :
    ∃ reply, reference.free_surface.advance height q beta denominator = ok reply := by
  obtain ⟨decoded, decoded_call, _, _, _⟩ := decode_exact height
  obtain ⟨increment, increment_call, _⟩ := increment_exact q beta denominator
  unfold reference.free_surface.advance
  simp only [decoded_call, increment_call, bind_tc_ok]
  cases increment with
  | Err error =>
    exact ⟨.Err error, rfl⟩
  | Ok delta =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨sum, sum_call, _⟩ := add_exact decoded delta
    simp only [sum_call, bind_tc_ok]
    cases sum with
    | Err error => exact ⟨.Err error, rfl⟩
    | Ok updated =>
      simp only [bind_tc_ok]
      obtain ⟨reply, called, _⟩ := encode_exact updated
      exact ⟨reply, called⟩

theorem advance_of_success (height returned : Std.U64) (q : Signed) (beta : Std.U64)
    (denominator : Std.U128)
    (actual : reference.free_surface.advance height q beta denominator = ok (.Ok returned)) :
    ∃ delta, reference.free_surface.increment q beta denominator = ok (.Ok delta) ∧
      wordValue returned = wordValue height + signedValue delta ∧
      NearestEven (q.magnitude.val * beta.val) (denominator.val * 2 ^ 53) delta.magnitude.val ∧
      signedValue delta = (if q.negative then -(delta.magnitude.val : ℤ) else delta.magnitude.val) ∧
      Canonical delta ∧ 0 < denominator.val := by
  obtain ⟨decoded, decoded_call, decoded_value, _, _⟩ := decode_exact height
  unfold reference.free_surface.advance at actual
  rw [decoded_call, bind_tc_ok] at actual
  unpack_checked delta delta_call rest from actual
  unpack_checked updated updated_call rest from rest
  obtain ⟨encoded_value, _⟩ := encode_of_success updated returned rest
  obtain ⟨sum_value, _⟩ := add_of_success decoded delta updated updated_call
  obtain ⟨positive, nearest, restored, canonical⟩ := increment_of_success q delta beta denominator delta_call
  exact ⟨delta, delta_call, by rw [encoded_value, sum_value, decoded_value],
    nearest, restored, canonical, positive⟩

theorem advance_half_unit (height returned : Std.U64) (q : Signed) (beta : Std.U64)
    (denominator : Std.U128)
    (actual : reference.free_surface.advance height q beta denominator = ok (.Ok returned)) :
    2 * ((wordValue returned - wordValue height) * (denominator.val * 2 ^ 53 : Nat) -
      signedValue q * beta.val).natAbs ≤ denominator.val * 2 ^ 53 ∧
      (2 * ((wordValue returned - wordValue height) * (denominator.val * 2 ^ 53 : Nat) -
        signedValue q * beta.val).natAbs = denominator.val * 2 ^ 53 →
          (wordValue returned - wordValue height).natAbs % 2 = 0) := by
  obtain ⟨delta, delta_call, updated, _, _, _, _⟩ :=
    advance_of_success height returned q beta denominator actual
  have difference : wordValue returned - wordValue height = signedValue delta := by omega
  rw [difference, signedValue_abs]
  exact increment_half_unit q delta beta denominator delta_call

theorem advance_admitted_total (height : Std.U64) (q : Signed) (beta : Std.U64)
    (denominator : Std.U128) (height_small : (wordValue height).natAbs ≤ 2 ^ 36)
    (q_ratio : q.magnitude.val ≤ denominator.val * 2 ^ 35)
    (beta_small : beta.val < 2 ^ 48) (denominator_positive : 0 < denominator.val)
    (denominator_small : denominator.val < 2 ^ 72) :
    ∃ returned, reference.free_surface.advance height q beta denominator = ok (.Ok returned) ∧
      (wordValue returned - wordValue height).natAbs ≤ 2 ^ 31 := by
  have q_small : q.magnitude.val < 2 ^ 110 := by omega
  obtain ⟨delta, delta_call, _, nearest, _, _⟩ := increment_total q beta denominator
    (increment_admitted_bounds q beta denominator q_small beta_small denominator_positive denominator_small)
  have upper := nearest_upper nearest
  have product_bound := Nat.mul_le_mul q_ratio (Nat.le_of_lt beta_small)
  have delta_small : delta.magnitude.val ≤ 2 ^ 31 := by
    by_contra excess
    have lower : 2 ^ 31 + 1 ≤ delta.magnitude.val := by omega
    have scaled_lower := Nat.mul_le_mul_right (denominator.val * 2 ^ 53) lower
    nlinarith only [upper, product_bound, scaled_lower, denominator_positive]
  obtain ⟨decoded, decoded_call, decoded_value, _, _⟩ := decode_exact height
  have sum_bound : (signedValue decoded + signedValue delta).natAbs ≤ 2 ^ 36 + 2 ^ 31 := by
    have triangle := Int.natAbs_add_le (signedValue decoded) (signedValue delta)
    rw [decoded_value, signedValue_abs] at triangle
    omega
  obtain ⟨updated, updated_call, updated_value, _⟩ := add_total decoded delta (by omega)
  have updated_bound : (signedValue updated).natAbs < 2 ^ 63 := by rw [updated_value]; omega
  have within : Representable updated := by
    have lower : -signedValue updated ≤ (((-signedValue updated).natAbs : Nat) : ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at lower
    have upper : signedValue updated ≤ (((signedValue updated).natAbs : Nat) : ℤ) := Int.le_natAbs
    unfold Representable
    omega
  obtain ⟨returned, encoded, encoded_value⟩ := encode_total updated within
  refine ⟨returned, ?_, ?_⟩
  · simp [reference.free_surface.advance, decoded_call, delta_call, updated_call, encoded,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  · rw [encoded_value, updated_value, decoded_value]
    simpa only [add_sub_cancel_left, signedValue_abs] using delta_small

theorem q_numerator_returns (force height : Std.U64) (kn kd : Std.U128) :
    ∃ reply, reference.free_surface.q_numerator force height kn kd = ok reply := by
  obtain ⟨f, f_call, _, _, _⟩ := decode_exact force
  obtain ⟨h, h_call, _, _, _⟩ := decode_exact height
  obtain ⟨ft, ft_call, _⟩ := multiply_exact f kd
  unfold reference.free_surface.q_numerator
  simp only [f_call, ft_call, bind_tc_ok]
  cases ft with
  | Err error => exact ⟨.Err error, rfl⟩
  | Ok ft =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, h_call]
    obtain ⟨ht, ht_call, _⟩ := multiply_exact h kn
    simp only [ht_call, bind_tc_ok]
    cases ht with
    | Err error => exact ⟨.Err error, rfl⟩
    | Ok ht =>
      simp only [bind_tc_ok]
      obtain ⟨negative, negative_call, _, _, _⟩ := negate_exact ht
      simp only [negative_call, bind_tc_ok]
      obtain ⟨reply, called, _⟩ := add_exact ft negative
      exact ⟨reply, called⟩

theorem add_refuses (left right : Signed)
    (excess : 2 ^ 128 ≤ (signedValue left + signedValue right).natAbs) :
    reference.free_surface.add left right = ok (.Err ()) := by
  obtain ⟨reply, called, meaning⟩ := add_exact left right
  cases reply with
  | Ok returned =>
    have represented := congrArg Int.natAbs meaning.1
    rw [signedValue_abs] at represented
    have bound : returned.magnitude.val < 2 ^ 128 := returned.magnitude.bv.isLt
    omega
  | Err error => cases error; exact called

theorem multiply_refuses (value : Signed) (factor : Std.U128)
    (excess : 2 ^ 128 ≤ value.magnitude.val * factor.val) :
    reference.free_surface.multiply value factor = ok (.Err ()) := by
  obtain ⟨reply, called, meaning⟩ := multiply_exact value factor
  cases reply with
  | Ok returned =>
    have represented := multiply_magnitude value returned factor called
    have bound : returned.magnitude.val < 2 ^ 128 := returned.magnitude.bv.isLt
    omega
  | Err error => cases error; exact called

theorem norm_squared_refuses (values : Pair) (excess : 2 ^ 128 ≤ normSquared values) :
    reference.free_surface.norm_squared values = ok (.Err ()) := by
  obtain ⟨reply, called, meaning⟩ := norm_squared_exact values
  cases reply with
  | Ok returned =>
    have bound : returned.val < 2 ^ 128 := returned.bv.isLt
    change returned.val = normSquared values at meaning
    omega
  | Err error => cases error; exact called

theorem encode_refuses (value : Signed) (excess : ¬Representable value) :
    reference.free_surface.encode value = ok (.Err ()) := by
  obtain ⟨reply, called, _⟩ := encode_exact value
  cases reply with
  | Ok returned => exact False.elim (excess (encode_of_success value returned called).2)
  | Err error => cases error; exact called

theorem increment_zero_denominator (q : Signed) (beta : Std.U64) :
    reference.free_surface.increment q beta 0#u128 = ok (.Err ()) := by
  obtain ⟨reply, called, meaning⟩ := increment_exact q beta 0#u128
  cases reply with
  | Ok returned =>
    have positive := meaning.1
    change 0 < 0 at positive
    omega
  | Err error => cases error; exact called

end Navier.FreeSurface.Word
