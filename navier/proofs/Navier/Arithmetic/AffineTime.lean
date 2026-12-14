import Navier.Arithmetic.Duration
import Navier.Arithmetic.PeriodicAffine
import Navier.Arithmetic.Product
import Navier.Arithmetic.ShiftedLimb

/-! Exact time scaling of the source-backed affine residual coefficients. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.transport.periodic.audit.affine reference.transport.periodic.audit.affine.time

namespace Navier.SourceProofs.Arithmetic.AffineTime

set_option exponentiation.threshold 16384

theorem place_loop_spec (source : reference.Register 66#usize)
    (shift : Std.Usize) (initial : Array Std.U64 132#usize) :
    place_loop source shift initial 0#usize ⦃ returned =>
      value returned.val 132 = denote source * 2 ^ shift.val % radix ^ 132 ⦄ := by
  unfold place_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => 132 - index.val)
    (inv := fun (words, index) => index.val ≤ 132 ∧
      value words.val index.val = denote source * 2 ^ shift.val % radix ^ index.val)
    (post := fun returned =>
      value returned.val 132 = denote source * 2 ^ shift.val % radix ^ 132)
    (body := fun (words, index) => place_loop.body source shift words index)
    (x := (initial, 0#usize))
  · rintro ⟨words, index⟩ ⟨bound, arithmetic⟩
    dsimp only
    by_cases inside : index.val < 132
    · have admitted : index < 132#usize := by simpa using inside
      obtain ⟨limb, read_eq, digit⟩ := spec_imp_exists (shifted_limb_spec source shift index)
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec words index limb (by simpa using inside))
      subst updated
      obtain ⟨next, advance_eq, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = index.val + 1 := by scalar_tac
      have body_eq : place_loop.body source shift words index =
          ok (.cont (words.set index limb, next)) := by
        simp [place_loop.body, admitted, read_eq, update_eq, advance_eq]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [next_count, value_set_next _ _ _ inside, arithmetic, digit, pow_succ]
      simpa only [Nat.mul_comm, Nat.add_comm] using
        (Nat.mod_mul (a := radix ^ index.val) (b := radix)
          (x := denote source * 2 ^ shift.val)).symm
    · have finished : ¬index < 132#usize := by simpa using inside
      have final_count : index.val = 132 := by omega
      simp only [place_loop.body, if_neg finished, spec_ok]
      simpa only [final_count] using arithmetic
  · simp [value_zero, Nat.mod_one]

theorem place_spec (source : reference.Register 66#usize) (shift : Std.Usize) :
    place source shift ⦃ returned =>
      denote returned = denote source * 2 ^ shift.val % radix ^ 132 ⦄ := by
  obtain ⟨words, called, arithmetic⟩ := spec_imp_exists
    (place_loop_spec source shift (Array.repeat 132#usize 0#u64))
  simpa only [place, called, bind_tc_ok, spec_ok, denote, show (132#usize).val = 132 from rfl] using arithmetic

theorem mul_pow_bound {a bound shift limit : Nat} (small : a < 2 ^ bound) (bounded : shift ≤ limit) :
    a * 2 ^ shift < 2 ^ (bound + limit) := by
  calc
    _ ≤ a * 2 ^ limit := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bounded)
    _ < 2 ^ bound * 2 ^ limit := Nat.mul_lt_mul_of_pos_right small (by positivity)
    _ = _ := by rw [← pow_add]

theorem mul_bound {a b m n : Nat} (left : a < 2 ^ m) (right : b < 2 ^ n) :
    a * b < 2 ^ (m + n) := by
  calc
    _ ≤ a * 2 ^ n := Nat.mul_le_mul_left _ (Nat.le_of_lt right)
    _ < 2 ^ m * 2 ^ n := Nat.mul_lt_mul_of_pos_right left (by positivity)
    _ = _ := by rw [← pow_add]

theorem capacity {value power : Nat} (small : value < 2 ^ power) (fits : power ≤ 8448) :
    value < radix ^ 132 := by
  apply small.trans_le
  change 2 ^ power ≤ (2 ^ 64) ^ 132
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) fits

theorem place_exact (source : reference.Register 66#usize) (shift : Std.Usize)
    (bounded : shift.val ≤ 4090) :
    ∃ result, place source shift = ok result ∧
      denote result = denote source * 2 ^ shift.val ∧ denote result < 2 ^ 8314 := by
  have source_bound : denote source < 2 ^ 4224 := by
    have h := denote_bound source
    change denote source < (2 ^ 64) ^ 66 at h
    rwa [← pow_mul] at h
  have small := mul_pow_bound source_bound bounded
  obtain ⟨result, called, arithmetic⟩ := spec_imp_exists (place_spec source shift)
  rw [Nat.mod_eq_of_lt (capacity small (by decide))] at arithmetic
  exact ⟨result, called, arithmetic, arithmetic ▸ small⟩

theorem multiply_exact {N : Std.Usize} (source : reference.Register N) (factor : Std.U64)
    (fits : denote source * factor.val < radix ^ N.val) :
    ∃ result, reference.Register.mul_word source factor = ok (result, 0#u64) ∧
      denote result = denote source * factor.val := by
  obtain ⟨⟨result, high⟩, called, arithmetic⟩ := spec_imp_exists (mul_word_spec source factor)
  dsimp only at arithmetic
  have zero : high.val = 0 := by
    have small : high.val * radix ^ N.val < 1 * radix ^ N.val := by omega
    have : high.val < 1 := (Nat.mul_lt_mul_right (Nat.pow_pos (by decide : 0 < radix))).mp small
    omega
  have same : high = 0#u64 := by scalar_tac
  refine ⟨result, by simpa only [same] using called, ?_⟩
  simpa only [zero, zero_mul, Nat.add_zero] using arithmetic

def numerator (residual : AffineResidual) (duration : reference.duration.Duration) : Nat :=
  (Word.magnitude duration.bits * denote residual.audit.numerator) * 2 ^ 1075 +
    Word.magnitude duration.bits ^ 2 * denote residual.slope

theorem bound_spec (residual : AffineResidual) (duration : reference.duration.Duration)
    (valid : Duration.Valid duration) :
    AffineResidual.bound residual duration ⦃ returned =>
      returned.audit = residual.audit ∧ returned.duration = duration ∧
      denote returned.numerator = numerator residual duration ∧
      denote returned.numerator < 2 ^ 8421 ⦄ := by
  have small := valid.2.2.1
  have bounded := valid.2.2.2
  obtain ⟨linearShift, shifted, linear_shift⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := duration.decoded.shift) (y := 1075#usize) (by scalar_tac))
  have linear_count : linearShift.val = duration.decoded.shift.val + 1075 := by scalar_tac
  obtain ⟨quadraticShift, doubled, quadratic_shift⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := duration.decoded.shift) (y := 2#usize) (by scalar_tac))
  have quadratic_count : quadraticShift.val = duration.decoded.shift.val * 2 := by scalar_tac
  obtain ⟨linearBase, placed_linear, linear_base, linear_base_bound⟩ :=
    place_exact residual.audit.numerator linearShift (by omega)
  have linear_bound := mul_bound linear_base_bound small
  obtain ⟨linear, linear_call, linear_value⟩ :=
    multiply_exact linearBase duration.decoded.significand (capacity linear_bound (by decide))
  obtain ⟨quadraticBase, placed_quadratic, quadratic_base, quadratic_base_bound⟩ :=
    place_exact residual.slope quadraticShift (by omega)
  have first_bound := mul_bound quadratic_base_bound small
  obtain ⟨first, first_call, first_value⟩ :=
    multiply_exact quadraticBase duration.decoded.significand (capacity first_bound (by decide))
  have first_small : denote first < 2 ^ 8367 := first_value ▸ first_bound
  have quadratic_bound := mul_bound first_small small
  obtain ⟨quadratic, quadratic_call, quadratic_value⟩ :=
    multiply_exact first duration.decoded.significand (capacity quadratic_bound (by decide))
  have sum_bound : denote quadratic + denote linear < 2 ^ 8421 := by
    have linear_small : denote linear < 2 ^ 8420 :=
      (linear_value ▸ linear_bound).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
    have quadratic_small : denote quadratic < 2 ^ 8420 := quadratic_value ▸ quadratic_bound
    calc
      _ < 2 ^ 8420 + 2 ^ 8420 := Nat.add_lt_add quadratic_small linear_small
      _ = 2 ^ 8421 := by rw [pow_succ]; omega
  obtain ⟨result, added, result_value⟩ := overflowing_add_exact quadratic linear (capacity sum_bound (by decide))
  have exact_value : denote result = numerator residual duration := by
    rw [result_value, quadratic_value, first_value, quadratic_base, linear_value, linear_base,
      linear_count, quadratic_count, pow_add, pow_mul]
    unfold numerator
    rw [← valid.2.1]
    ring
  simp! only [AffineResidual.bound, time.evaluate, reference.duration.Duration.parts, binary64.Nonnegative.parts,
    reference.transport.periodic.audit.Audit.impl.numerator, bind_tc_ok, shifted, placed_linear,
    linear_call, doubled, placed_quadratic, first_call, quadratic_call, added, spec_ok]
  exact ⟨trivial, trivial, exact_value, result_value ▸ sum_bound⟩

noncomputable def elapsed (duration : reference.duration.Duration) : ℝ :=
  (Word.magnitude duration.bits : ℝ) / (2 : ℝ) ^ 1074

theorem elapsed_nonnegative (duration : reference.duration.Duration) : 0 ≤ elapsed duration := by
  unfold elapsed
  positivity

theorem numerator_denotes (residual : AffineResidual) (duration : reference.duration.Duration) :
    (numerator residual duration : ℝ) / (2 : ℝ) ^ 4297 =
      (elapsed duration * (denote residual.audit.numerator : ℝ) +
        elapsed duration ^ 2 / 2 * (denote residual.slope : ℝ)) / (2 : ℝ) ^ 2148 := by
  have linear_scale : (2 : ℝ) ^ 1075 = 2 * (2 : ℝ) ^ 1074 := by rw [pow_succ]; ring
  have coefficient_scale : (2 : ℝ) ^ 2148 = ((2 : ℝ) ^ 1074) ^ 2 := by rw [← pow_mul]
  have total_scale : (2 : ℝ) ^ 4297 = 2 * ((2 : ℝ) ^ 1074) ^ 4 := by
    rw [← pow_mul, pow_succ]; ring
  simp only [numerator, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    elapsed, linear_scale, coefficient_scale, total_scale]
  have positive : (0 : ℝ) < 2 ^ 1074 := by positivity
  generalize (2 : ℝ) ^ 1074 = scale at *
  field_simp

theorem successful_error (model : reference.transport.periodic.Periodic)
    (valid : PeriodicAdmission.ValidInput model)
    (initialBudget budget next : reference.rhs.AuditBudget)
    (rounded : reference.transport.periodic.audit.AuditedDerivative) (residual : AffineResidual)
    (word : Std.U64) (duration : reference.duration.Duration) (bound : AffineBound)
    (assembled : reference.transport.periodic.Periodic.evaluate_audited model initialBudget = ok (.Ok rounded, budget))
    (audited : reference.transport.periodic.audit.Audit.affine rounded.audit budget = ok (.Ok residual, next))
    (admitted_time : reference.duration.Duration.from_bits word = ok (.Ok duration))
    (scaled : AffineResidual.bound residual duration = ok bound) :
    let words := PeriodicAudit.inputWords model rounded.values
    ∃ admitted : RhsAudit.InputAdmitted words,
      bound.audit = rounded.audit ∧ bound.duration.bits = word ∧
      next.remaining.val + 2 = initialBudget.remaining.val ∧
      ∀ time : ℝ, 0 ≤ time → time ≤ elapsed duration → Navier.Endpoint.distance
        (Navier.Semantics.AffineTransport.path
          (RhsAudit.storedField words.source words.source.val.length)
          (RhsAudit.storedField words.derivative words.source.val.length) time)
        ((RhsAudit.inputRing words admitted).endpoint time
          (RhsAudit.storedField words.source words.source.val.length)) ≤
        (denote bound.numerator : ℝ) / (2 : ℝ) ^ 4297 := by
  have checked_time := Duration.from_bits_spec word
  simp only [admitted_time, spec_ok] at checked_time
  have computed := bound_spec residual duration checked_time.2
  simp only [scaled, spec_ok] at computed
  obtain ⟨admitted, retained, debit, _, error⟩ :=
    PeriodicAffine.successful_error model valid initialBudget budget next rounded residual assembled audited
  refine ⟨admitted, computed.1.trans retained, by rw [computed.2.1, checked_time.1], debit, ?_⟩
  intro time nonnegative within
  apply (error time nonnegative).trans
  rw [computed.2.2.1, numerator_denotes, retained]
  gcongr

theorem successful_endpoint_error (model : reference.transport.periodic.Periodic)
    (valid : PeriodicAdmission.ValidInput model)
    (initialBudget budget next : reference.rhs.AuditBudget)
    (rounded : reference.transport.periodic.audit.AuditedDerivative) (residual : AffineResidual)
    (word : Std.U64) (duration : reference.duration.Duration) (bound : AffineBound)
    (assembled : reference.transport.periodic.Periodic.evaluate_audited model initialBudget = ok (.Ok rounded, budget))
    (audited : reference.transport.periodic.audit.Audit.affine rounded.audit budget = ok (.Ok residual, next))
    (admitted_time : reference.duration.Duration.from_bits word = ok (.Ok duration))
    (scaled : AffineResidual.bound residual duration = ok bound) :
    let words := PeriodicAudit.inputWords model rounded.values
    ∃ admitted : RhsAudit.InputAdmitted words,
      ∀ time : ℝ, 0 ≤ time → time ≤ elapsed duration → ∀ candidate : Fin words.source.val.length → ℝ,
        Navier.Endpoint.distance candidate
          ((RhsAudit.inputRing words admitted).endpoint time
            (RhsAudit.storedField words.source words.source.val.length)) ≤
        Navier.Endpoint.distance candidate (Navier.Semantics.AffineTransport.path
          (RhsAudit.storedField words.source words.source.val.length)
          (RhsAudit.storedField words.derivative words.source.val.length) time) +
          (denote bound.numerator : ℝ) / (2 : ℝ) ^ 4297 := by
  obtain ⟨admitted, _, _, _, error⟩ := successful_error model valid initialBudget budget next rounded
    residual word duration bound assembled audited admitted_time scaled
  refine ⟨admitted, ?_⟩
  intro time nonnegative within candidate
  exact (Navier.Endpoint.distance_triangle candidate _ _).trans
    (add_le_add le_rfl (error time nonnegative within))

theorem accessors (bound : AffineBound) :
    AffineBound.impl.audit bound = ok bound.audit ∧
      AffineBound.impl.duration bound = ok bound.duration ∧
      AffineBound.impl.numerator bound = ok bound.numerator := ⟨rfl, rfl, rfl⟩

end Navier.SourceProofs.Arithmetic.AffineTime

/-- info: 'Navier.SourceProofs.Arithmetic.AffineTime.place_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineTime.place_loop_spec

/-- info: 'Navier.SourceProofs.Arithmetic.AffineTime.place_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineTime.place_spec

/-- info: 'Navier.SourceProofs.Arithmetic.AffineTime.mul_pow_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineTime.mul_pow_bound

/-- info: 'Navier.SourceProofs.Arithmetic.AffineTime.mul_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineTime.mul_bound

/-- info: 'Navier.SourceProofs.Arithmetic.AffineTime.capacity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineTime.capacity

/-- info: 'Navier.SourceProofs.Arithmetic.AffineTime.place_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineTime.place_exact

/-- info: 'Navier.SourceProofs.Arithmetic.AffineTime.multiply_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineTime.multiply_exact

/-- info: 'Navier.SourceProofs.Arithmetic.AffineTime.numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineTime.numerator

/-- info: 'Navier.SourceProofs.Arithmetic.AffineTime.bound_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineTime.bound_spec

/-- info: 'Navier.SourceProofs.Arithmetic.AffineTime.elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineTime.elapsed

/-- info: 'Navier.SourceProofs.Arithmetic.AffineTime.elapsed_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineTime.elapsed_nonnegative

/-- info: 'Navier.SourceProofs.Arithmetic.AffineTime.numerator_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineTime.numerator_denotes

/-- info: 'Navier.SourceProofs.Arithmetic.AffineTime.successful_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineTime.successful_error

/-- info: 'Navier.SourceProofs.Arithmetic.AffineTime.successful_endpoint_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineTime.successful_endpoint_error

/-- info: 'Navier.SourceProofs.Arithmetic.AffineTime.accessors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.AffineTime.accessors
