import Navier.Semantics.FreeSurfacePolynomialDenotation
import Navier.FreeSurface.ResidualArithmetic

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic

namespace Navier.FreeSurface.ResidualPolynomial

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section

def arrayEntry {α : Type} {N : Std.Usize} (a : Array α N) (i : Fin N.val) : α :=
  a.val[i.val]'(by rw [a.property]; exact i.isLt)

theorem array_read {α : Type} {N : Std.Usize} (a : Array α N) (i : Std.Usize)
    (inside : i.val < N.val) :
    Array.index_usize a i = ok (arrayEntry a ⟨i.val, inside⟩) := by
  obtain ⟨out, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec a i (by simpa using inside))
  simpa only [same, arrayEntry] using called

theorem array_update {α : Type} {N : Std.Usize} (a : Array α N) (i : Std.Usize)
    (x : α) (inside : i.val < N.val) : Array.update a i x = ok (a.set i x) := by
  obtain ⟨out, called, same⟩ := spec_imp_exists
    (Array.update_spec a i x (by simpa using inside))
  simpa only [same] using called

theorem array_set_same {α : Type} {N : Std.Usize} (a : Array α N)
    (i : Std.Usize) (x : α) (inside : i.val < N.val) :
    arrayEntry (a.set i x) ⟨i.val, inside⟩ = x := by
  simp only [arrayEntry, Array.set_val_eq, List.getElem_set_self]

theorem array_set_ne {α : Type} {N : Std.Usize} (a : Array α N)
    (i : Std.Usize) (x : α) (j : Fin N.val) (distinct : i.val ≠ j.val) :
    arrayEntry (a.set i x) j = arrayEntry a j := by
  dsimp only [arrayEntry, Array.set]
  exact List.getElem_set_ne distinct _

def primitiveLcm : Nat := 27720

theorem primitive_lcm_divisible (i : Nat) (small : i < 11) :
    primitiveLcm / (i + 1) * (i + 1) = primitiveLcm := by
  interval_cases i <;> norm_num [primitiveLcm]

theorem primitive_factor_positive (i : Nat) (small : i < 11) :
    0 < primitiveLcm / (i + 1) := by
  interval_cases i <;> norm_num [primitiveLcm]

def numerator (a : Nat → Int) : Polynomial Int :=
  ∑ i ∈ Finset.range 12, Polynomial.monomial i (a i)

theorem numerator_coeff (a : Nat → Int) (i : Nat) :
    (numerator a).coeff i = if i < 12 then a i else 0 := by
  simp [numerator, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]

def Denominator := {d : Nat // 0 < d}

def denominatorPrimitive (d : Denominator) : Denominator :=
  ⟨primitiveLcm * d.val, Nat.mul_pos (by decide) d.property⟩

def rationalNumerator (a : Nat → Int) (d : Denominator) : Polynomial ℚ :=
  ∑ i ∈ Finset.range 12, Polynomial.monomial i ((a i : ℚ) / d.val)

theorem rationalNumerator_coeff (a : Nat → Int) (d : Denominator) (i : Nat) :
    (rationalNumerator a d).coeff i = if i < 12 then (a i : ℚ) / d.val else 0 := by
  simp [rationalNumerator, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]

theorem rationalNumerator_degree (a : Nat → Int) (d : Denominator) :
    (rationalNumerator a d).natDegree ≤ 11 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i after
  rw [rationalNumerator_coeff, if_neg (by omega)]

theorem rational_primitive_factor (a : Int) (d : Denominator) (i : Nat)
    (small : i < 11) :
    (a : ℚ) * (primitiveLcm / (i + 1) : Nat) /
        (denominatorPrimitive d).val = ((a : ℚ) / d.val) / (i + 1) := by
  have factor := primitive_lcm_divisible i small
  have denominator_ne : (d.val : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt d.property
  have successor_ne : ((i + 1 : Nat) : ℚ) ≠ 0 := by positivity
  have lcm_ne : (primitiveLcm : ℚ) ≠ 0 := by norm_num [primitiveLcm]
  have factor_rat : (primitiveLcm / (i + 1) : Nat) * (i + 1 : ℚ) = primitiveLcm := by
    exact_mod_cast factor
  dsimp only [denominatorPrimitive]
  simp only [Nat.cast_mul]
  field_simp
  linear_combination (a : ℚ) * factor_rat

theorem signed_word_cast (w : Std.I64) :
    (if (IScalar.hcast .U64 w).val < 2 ^ 63
      then ((IScalar.hcast .U64 w).val : Int)
      else ((IScalar.hcast .U64 w).val : Int) - 2 ^ 64) = w.val := by
  have cast_bits : (IScalar.hcast .U64 w).bv = w.bv := by
    exact BitVec.signExtend_eq w.bv
  have cast_value : (IScalar.hcast .U64 w).val = w.bv.toNat := by
    exact congrArg BitVec.toNat cast_bits
  rw [cast_value]
  change _ = w.bv.toInt
  rw [BitVec.toInt_eq_toNat_cond]
  have bound_equiv : w.bv.toNat < 2 ^ 63 ↔ 2 * w.bv.toNat < 2 ^ 64 := by omega
  simp only [bound_equiv, Nat.cast_pow, Nat.cast_ofNat]

abbrev Stored := free_surface.residual.Polynomial
abbrev Stage := free_surface.residual.Stage
abbrev Refusal := free_surface.residual.Refusal

def stored (p : Stored) (i : Fin 12) : Signed := arrayEntry p.coefficients i

def coefficient (p : Stored) (i : Nat) : Int :=
  if h : i < 12 then signedValue (stored p ⟨i, h⟩) else 0

def AllCanonical (p : Stored) : Prop := ∀ i : Fin 12, Canonical (stored p i)

def integer (p : Stored) : Polynomial Int := numerator (coefficient p)

def rational (p : Stored) (d : Denominator) : Polynomial ℚ :=
  rationalNumerator (coefficient p) d

def replace (p : Stored) (i : Std.Usize) (x : Signed) : Stored :=
  ⟨p.coefficients.set i x⟩

def zero : Stored :=
  ⟨Array.repeat 12#usize free_surface.residual.arithmetic.Signed.ZERO⟩

theorem zero_equation : free_surface.residual.Polynomial.zero = ok zero := by
  simp only [free_surface.residual.Polynomial.zero, zero,
    free_surface.residual.arithmetic.Signed.ZERO, reference.Register.ZERO,
    NavierArithmeticSource.reference.Register.ZERO]

theorem stored_zero (i : Fin 12) :
    stored zero i = free_surface.residual.arithmetic.Signed.ZERO := by
  simp only [stored, zero, arrayEntry, Array.repeat, List.getElem_replicate]

theorem zero_magnitude :
    natValue free_surface.residual.arithmetic.Signed.ZERO.magnitude = 0 := by
  simp only [free_surface.residual.arithmetic.Signed.ZERO, natValue,
    Navier.SourceProofs.Arithmetic.denote, reference.Register.ZERO,
    NavierArithmeticSource.reference.Register.ZERO]
  exact Navier.SourceProofs.Tolerance.value_repeat_zero 64 (by decide)

theorem zero_canonical : AllCanonical zero := by
  intro i
  rw [stored_zero]
  intro _
  simp only [free_surface.residual.arithmetic.Signed.ZERO]

theorem zero_coefficient (i : Nat) : coefficient zero i = 0 := by
  unfold coefficient
  split
  · rw [stored_zero]
    have sign : free_surface.residual.arithmetic.Signed.ZERO.negative = false := by
      simp only [free_surface.residual.arithmetic.Signed.ZERO]
    simp only [signedValue, sign, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (fun n : Nat => (n : Int)) zero_magnitude
  · rfl

theorem zero_spec : free_surface.residual.Polynomial.zero ⦃ out =>
    AllCanonical out ∧ ∀ i, coefficient out i = 0 ⦄ := by
  rw [zero_equation]
  exact ⟨zero_canonical, zero_coefficient⟩

theorem coefficient_inside (p : Stored) (i : Nat) (inside : i < 12) :
    coefficient p i = signedValue (stored p ⟨i, inside⟩) := dif_pos inside

theorem coefficient_outside (p : Stored) (i : Nat) (outside : 12 ≤ i) :
    coefficient p i = 0 := dif_neg (by omega)

theorem stored_replace_same (p : Stored) (i : Std.Usize) (x : Signed) (inside : i.val < 12) :
    stored (replace p i x) ⟨i.val, inside⟩ = x := array_set_same p.coefficients i x inside

theorem stored_replace_ne (p : Stored) (i : Std.Usize) (x : Signed)
    (j : Fin 12) (distinct : i.val ≠ j.val) :
    stored (replace p i x) j = stored p j := array_set_ne p.coefficients i x j distinct

theorem coefficient_replace_same (p : Stored) (i : Std.Usize) (x : Signed)
    (inside : i.val < 12) : coefficient (replace p i x) i.val = signedValue x := by
  rw [coefficient_inside _ _ inside, stored_replace_same]

theorem coefficient_replace_ne (p : Stored) (i : Std.Usize) (x : Signed)
    (j : Nat) (distinct : i.val ≠ j) :
    coefficient (replace p i x) j = coefficient p j := by
  by_cases inside : j < 12
  · rw [coefficient_inside _ _ inside, coefficient_inside _ _ inside,
      stored_replace_ne _ _ _ _ distinct]
  · simp only [coefficient, dif_neg inside]

theorem canonical_replace (p : Stored) (i : Std.Usize) (x : Signed)
    (prior : AllCanonical p) (canonical : Canonical x) : AllCanonical (replace p i x) := by
  intro j
  by_cases same : i.val = j.val
  · have inside : i.val < 12 := same ▸ j.isLt
    have exact_j : j = ⟨i.val, inside⟩ := Fin.ext same.symm
    rw [exact_j, stored_replace_same]
    exact canonical
  · rw [stored_replace_ne _ _ _ _ same]
    exact prior j

theorem integer_coefficient (p : Stored) (i : Nat) : (integer p).coeff i = coefficient p i := by
  rw [integer, numerator_coeff]
  split
  · rfl
  · exact (coefficient_outside _ _ (by omega)).symm

theorem rational_coefficient (p : Stored) (d : Denominator) (i : Nat) :
    (rational p d).coeff i = (coefficient p i : ℚ) / d.val := by
  rw [rational, rationalNumerator_coeff]
  split
  · rfl
  · rw [coefficient_outside _ _ (by omega)]
    simp

theorem rational_degree (p : Stored) (d : Denominator) : (rational p d).natDegree ≤ 11 :=
  rationalNumerator_degree (coefficient p) d

def wordsCoefficient (words : Array Std.I64 8#usize) (i : Nat) : Int :=
  if h : i < 8 then (arrayEntry words ⟨i, h⟩).val else 0

def AuxiliaryPrefix (words : Array Std.I64 8#usize) (initial : Stored)
    (count : Nat) (p : Stored) : Prop :=
  ∀ j : Fin 12, if j.val < count then
    Canonical (stored p j) ∧ coefficient p j.val = wordsCoefficient words j.val
  else stored p j = stored initial j

def scaledTerm (other : Stored) (factor : Natural) (i : Nat) : Int :=
  coefficient other i * (natValue factor : Int)

def scaledCoefficient (initial other : Stored) (factor : Natural)
    (subtract : Bool) (i : Nat) : Int :=
  if subtract then coefficient initial i - scaledTerm other factor i
  else coefficient initial i + scaledTerm other factor i

/-- A refusal retains precisely the completed private prefix. -/
def CompletedPrefix (initial other : Stored) (factor : Natural) (subtract : Bool)
    (count : Nat) (p : Stored) : Prop :=
  ∀ j : Fin 12, if j.val < count then
    Canonical (stored p j) ∧
      coefficient p j.val = scaledCoefficient initial other factor subtract j.val
  else stored p j = stored initial j

def AddScaledReply (initial other : Stored) (factor : Natural) (subtract : Bool)
    (stage : Stage) (reply : core.result.Result Unit Refusal × Stored) : Prop :=
  match reply.1 with
  | .Ok _ => CompletedPrefix initial other factor subtract 12 reply.2
  | .Err error => error = .ArithmeticCapacity stage ∧
      ∃ count < 12, CompletedPrefix initial other factor subtract count reply.2 ∧
        (capacity ≤ (scaledTerm other factor count).natAbs ∨
          capacity ≤ (scaledCoefficient initial other factor subtract count).natAbs)

def primitiveTerm (input : Array Signed 12#usize) (i : Nat) : Int :=
  coefficient ⟨input⟩ i * (primitiveLcm / (i + 1) : Nat)

def PrimitivePrefix (input : Array Signed 12#usize) (backward : Bool)
    (count : Nat) (p : Stored) : Prop :=
  AllCanonical p ∧
  coefficient p 0 = (if backward then ∑ i ∈ Finset.range count, primitiveTerm input i else 0) ∧
  ∀ i < 11, coefficient p (i + 1) =
    (if i < count then (if backward then -primitiveTerm input i else primitiveTerm input i) else 0)

def PrimitiveFailureAt (input : Array Signed 12#usize) (backward : Bool) (i : Nat) : Prop :=
  capacity ≤ (primitiveTerm input i).natAbs ∨ backward = true ∧
    capacity ≤ (∑ j ∈ Finset.range (i + 1), primitiveTerm input j).natAbs

def PrimitiveLoopReply (input : Array Signed 12#usize) (backward : Bool)
    (reply : core.result.Result Stored Refusal) : Prop :=
  match reply with
  | .Ok p => PrimitivePrefix input backward 11 p
  | .Err error => error = .ArithmeticCapacity .Primitive ∧
      ∃ i < 11, PrimitiveFailureAt input backward i

def PrimitiveReply (input : Stored) (backward : Bool)
    (reply : core.result.Result Stored Refusal) : Prop :=
  match reply with
  | .Ok p => natValue (stored input ⟨11, by decide⟩).magnitude = 0 ∧
      PrimitivePrefix input.coefficients backward 11 p
  | .Err error => error = .ArithmeticCapacity .Primitive ∧
      (natValue (stored input ⟨11, by decide⟩).magnitude ≠ 0 ∨
        ∃ i < 11, PrimitiveFailureAt input.coefficients backward i)

theorem prefix_initial (initial other : Stored) (factor : Natural) (subtract : Bool) :
    CompletedPrefix initial other factor subtract 0 initial := by
  intro j
  simp

theorem prefix_step (initial other : Stored) (factor : Natural) (subtract : Bool)
    (p : Stored) (index : Std.Usize) (x : Signed)
    (prior : CompletedPrefix initial other factor subtract index.val p)
    (canonical : Canonical x)
    (exact_value : signedValue x = scaledCoefficient initial other factor subtract index.val) :
    CompletedPrefix initial other factor subtract (index.val + 1) (replace p index x) := by
  intro j
  by_cases before : j.val < index.val
  · have distinct : index.val ≠ j.val := by omega
    rw [if_pos (by omega), stored_replace_ne _ _ _ _ distinct,
      coefficient_replace_ne _ _ _ _ distinct]
    simpa only [if_pos before] using prior j
  · by_cases same : j.val = index.val
    · have inside : index.val < 12 := by omega
      have at_index : j = ⟨index.val, inside⟩ := Fin.ext same
      subst j
      rw [if_pos (by omega), stored_replace_same, coefficient_replace_same _ _ _ inside]
      exact ⟨canonical, exact_value⟩
    · have distinct : index.val ≠ j.val := Ne.symm same
      rw [if_neg (by omega), stored_replace_ne _ _ _ _ distinct]
      simpa only [if_neg before] using prior j

theorem prefix_complete (initial other : Stored) (factor : Natural) (subtract : Bool)
    (p : Stored) (completed : CompletedPrefix initial other factor subtract 12 p) :
    AllCanonical p ∧ ∀ i, coefficient p i = scaledCoefficient initial other factor subtract i := by
  constructor
  · intro j
    have at_j := completed j
    exact (by simpa only [if_pos j.isLt] using at_j :
      Canonical (stored p j) ∧ _).1
  · intro i
    by_cases inside : i < 12
    · have at_i := completed ⟨i, inside⟩
      exact (by simpa only [if_pos inside] using at_i :
        Canonical (stored p ⟨i, inside⟩) ∧ _).2
    · simp only [scaledCoefficient, scaledTerm,
        coefficient_outside p i (by omega), coefficient_outside initial i (by omega),
        coefficient_outside other i (by omega), zero_mul, sub_zero, add_zero,
        ite_self]

theorem auxiliary_prefix_step (words : Array Std.I64 8#usize) (initial p : Stored)
    (index : Std.Usize) (x : Signed)
    (prior : AuxiliaryPrefix words initial index.val p)
    (canonical : Canonical x) (exact_value : signedValue x = wordsCoefficient words index.val) :
    AuxiliaryPrefix words initial (index.val + 1) (replace p index x) := by
  intro j
  by_cases before : j.val < index.val
  · have distinct : index.val ≠ j.val := by omega
    rw [if_pos (by omega), stored_replace_ne _ _ _ _ distinct,
      coefficient_replace_ne _ _ _ _ distinct]
    simpa only [if_pos before] using prior j
  · by_cases same : j.val = index.val
    · have inside : index.val < 12 := by omega
      have at_index : j = ⟨index.val, inside⟩ := Fin.ext same
      subst j
      rw [if_pos (by omega), stored_replace_same, coefficient_replace_same _ _ _ inside]
      exact ⟨canonical, exact_value⟩
    · have distinct : index.val ≠ j.val := Ne.symm same
      rw [if_neg (by omega), stored_replace_ne _ _ _ _ distinct]
      simpa only [if_neg before] using prior j

theorem primitive_forward_step (input : Array Signed 12#usize) (p : Stored)
    (count : Nat) (index : Std.Usize) (x : Signed)
    (position : index.val = count + 1)
    (prior : PrimitivePrefix input false count p)
    (canonical : Canonical x) (exact_value : signedValue x = primitiveTerm input count) :
    PrimitivePrefix input false (count + 1) (replace p index x) := by
  refine ⟨canonical_replace p index x prior.1 canonical, ?_, ?_⟩
  · rw [coefficient_replace_ne _ _ _ _ (by omega)]
    exact prior.2.1
  · intro i small
    by_cases same : i = count
    · subst i
      have inside : index.val < 12 := by omega
      rw [← position, coefficient_replace_same _ _ _ inside]
      simpa only [position, Bool.false_eq_true, ↓reduceIte,
        if_pos (by omega : count < count + 1)] using exact_value
    · rw [coefficient_replace_ne _ _ _ _ (by omega), prior.2.2 i small]
      by_cases before : i < count
      · simp only [if_pos before, if_pos (by omega : i < count + 1)]
      · simp only [if_neg before, if_neg (by omega : ¬i < count + 1)]

theorem primitive_backward_step (input : Array Signed 12#usize) (p : Stored)
    (count : Nat) (index : Std.Usize) (constant next : Signed)
    (position : index.val = count + 1)
    (prior : PrimitivePrefix input true count p)
    (canonical_constant : Canonical constant) (canonical_next : Canonical next)
    (constant_value : signedValue constant = coefficient p 0 + primitiveTerm input count)
    (next_value : signedValue next = -primitiveTerm input count) :
    PrimitivePrefix input true (count + 1) (replace (replace p 0#usize constant) index next) := by
  refine ⟨canonical_replace _ index next
    (canonical_replace p 0#usize constant prior.1 canonical_constant) canonical_next, ?_, ?_⟩
  · have constant_eq := coefficient_replace_same p 0#usize constant (by decide)
    change coefficient (replace p 0#usize constant) 0 = signedValue constant at constant_eq
    rw [coefficient_replace_ne _ _ _ _ (by omega), constant_eq]
    rw [constant_value, prior.2.1]
    simp only [↓reduceIte, Finset.sum_range_succ]
  · intro i small
    by_cases same : i = count
    · subst i
      have inside : index.val < 12 := by omega
      rw [← position, coefficient_replace_same _ _ _ inside]
      simpa only [position, Bool.true_eq, ↓reduceIte,
        if_pos (by omega : count < count + 1)] using next_value
    · rw [coefficient_replace_ne _ _ _ _ (by omega),
        coefficient_replace_ne _ _ _ _ (by simp), prior.2.2 i small]
      by_cases before : i < count
      · simp only [if_pos before, if_pos (by omega : i < count + 1)]
      · simp only [if_neg before, if_neg (by omega : ¬i < count + 1)]

theorem primitive_initial (input : Array Signed 12#usize) (backward : Bool) :
    PrimitivePrefix input backward 0 zero := by
  refine ⟨zero_canonical, ?_, ?_⟩
  · simp only [zero_coefficient, Finset.range_zero, Finset.sum_empty, ite_self]
  · intro i _
    simp only [zero_coefficient, Nat.not_lt_zero, ↓reduceIte]

theorem forwardRat_finset_sum (s : Finset Nat) (f : Nat → Polynomial ℚ) :
    Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat (∑ i ∈ s, f i) =
      ∑ i ∈ s, Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,
      Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_zero]
  | @insert i s absent ih =>
    simp only [Finset.sum_insert absent,
      Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_add, ih]

theorem rational_successor_expansion (p : Stored) (d : Denominator) :
    rational p d = Polynomial.C ((coefficient p 0 : ℚ) / d.val) +
      ∑ i ∈ Finset.range 11,
        Polynomial.monomial (i + 1) ((coefficient p (i + 1) : ℚ) / d.val) := by
  unfold rational rationalNumerator
  rw [show 12 = 11 + 1 by rfl, Finset.sum_range_succ']
  simp only [Polynomial.monomial_zero_left]
  exact add_comm _ _

theorem forward_rational_expansion (p : Stored) (d : Denominator)
    (top_zero : coefficient p 11 = 0) :
    Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat (rational p d) =
      ∑ i ∈ Finset.range 11,
        Polynomial.monomial (i + 1) (((coefficient p i : ℚ) / d.val) / (i + 1)) := by
  simp only [rational, rationalNumerator, forwardRat_finset_sum,
    Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_monomial]
  rw [show 12 = 11 + 1 by rfl, Finset.sum_range_succ]
  simp only [top_zero, Int.cast_zero, zero_div, map_zero, add_zero]

theorem primitive_forward_rational (input out : Stored) (d : Denominator)
    (top_zero : coefficient input 11 = 0)
    (exact_output : PrimitivePrefix input.coefficients false 11 out) :
    rational out (denominatorPrimitive d) =
      Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat (rational input d) := by
  rw [rational_successor_expansion, exact_output.2.1]
  simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_div, map_zero, zero_add]
  rw [forward_rational_expansion input d top_zero]
  apply Finset.sum_congr rfl
  intro i member
  have small : i < 11 := Finset.mem_range.mp member
  rw [exact_output.2.2 i small, if_pos small]
  simp only [Bool.false_eq_true, ↓reduceIte, primitiveTerm, Int.cast_mul, Int.cast_natCast]
  congr 1
  exact rational_primitive_factor (coefficient input i) d i small

theorem primitive_backward_rational (input out : Stored) (d : Denominator)
    (top_zero : coefficient input 11 = 0)
    (exact_output : PrimitivePrefix input.coefficients true 11 out) :
    rational out (denominatorPrimitive d) =
      Navier.Semantics.FreeSurfacePolynomialDenotation.backwardRat (rational input d) := by
  rw [rational_successor_expansion, exact_output.2.1]
  simp only [↓reduceIte]
  have constant :
      ((∑ i ∈ Finset.range 11, primitiveTerm input.coefficients i : Int) : ℚ) /
          (denominatorPrimitive d).val =
        ∑ i ∈ Finset.range 11, ((coefficient input i : ℚ) / d.val) / (i + 1) := by
    rw [Int.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i member
    have small : i < 11 := Finset.mem_range.mp member
    simp only [primitiveTerm, Int.cast_mul, Int.cast_natCast]
    exact rational_primitive_factor (coefficient input i) d i small
  rw [constant, Navier.Semantics.FreeSurfacePolynomialDenotation.backwardRat,
    forward_rational_expansion input d top_zero]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, one_pow, mul_one,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i member
  have small : i < 11 := Finset.mem_range.mp member
  rw [exact_output.2.2 i small, if_pos small]
  simp only [↓reduceIte, Int.cast_neg, neg_div, ← map_neg]
  congr 2
  simp only [primitiveTerm, Int.cast_mul, Int.cast_natCast]
  exact rational_primitive_factor (coefficient input i) d i small

theorem primitive_degree (input out : Stored) (backward : Bool) (degree : Nat)
    (input_degree : ∀ i, degree < i → coefficient input i = 0)
    (exact_output : PrimitivePrefix input.coefficients backward 11 out)
    (d : Denominator) : (rational out d).natDegree ≤ degree + 1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i after
  rw [rational_coefficient]
  by_cases outside : 12 ≤ i
  · rw [coefficient_outside _ _ outside]
    simp
  · have positive : 0 < i := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have small : j < 11 := by omega
    rw [exact_output.2.2 j small, if_pos small]
    simp only [primitiveTerm, input_degree j (by omega), zero_mul, neg_zero, ite_self,
      Int.cast_zero, zero_div]

theorem primitive_coefficient_degree (input out : Stored) (backward : Bool) (degree : Nat)
    (input_degree : ∀ i, degree < i → coefficient input i = 0)
    (exact_output : PrimitivePrefix input.coefficients backward 11 out) :
    ∀ i, degree + 1 < i → coefficient out i = 0 := by
  intro i after
  by_cases outside : 12 ≤ i
  · exact coefficient_outside _ _ outside
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have small : j < 11 := by omega
    rw [exact_output.2.2 j small, if_pos small]
    simp only [primitiveTerm, input_degree j (by omega), zero_mul, neg_zero, ite_self]

theorem signed_value_zero (x : Signed) (magnitude_zero : natValue x.magnitude = 0) :
    signedValue x = 0 := by
  simp only [signedValue, magnitude_zero, Int.ofNat_zero, neg_zero, ite_self]

theorem primitive_top_zero (input out : Stored) (backward : Bool)
    (success : PrimitiveReply input backward (.Ok out)) : coefficient input 11 = 0 := by
  rw [coefficient_inside _ _ (by decide)]
  exact signed_value_zero _ success.1

theorem completed_rational (initial other out : Stored) (factor : Natural) (subtract : Bool)
    (d : Denominator) (success : CompletedPrefix initial other factor subtract 12 out) :
    rational out d = if subtract then rational initial d - (natValue factor : ℚ) • rational other d
      else rational initial d + (natValue factor : ℚ) • rational other d := by
  have values := (prefix_complete initial other factor subtract out success).2
  apply Polynomial.ext
  intro i
  cases subtract <;> simp only [Bool.false_eq_true, ↓reduceIte, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul, rational_coefficient,
    values, scaledCoefficient, scaledTerm, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast] <;> ring

theorem refusal_prefix_suffix (initial other out : Stored) (factor : Natural) (subtract : Bool)
    (stage : Stage) (error : Refusal)
    (refused : AddScaledReply initial other factor subtract stage (.Err error, out)) :
    error = .ArithmeticCapacity stage ∧ ∃ count < 12,
      (∀ j : Fin 12, j.val < count → Canonical (stored out j) ∧
        coefficient out j.val = scaledCoefficient initial other factor subtract j.val) ∧
      (∀ j : Fin 12, count ≤ j.val → stored out j = stored initial j) := by
  obtain ⟨same_stage, count, small, completed, _⟩ := refused
  refine ⟨same_stage, count, small, ?_, ?_⟩
  · intro j before
    simpa only [if_pos before] using completed j
  · intro j after
    simpa only [if_neg (by omega : ¬j.val < count)] using completed j

def auxiliaryDenominator : Denominator := ⟨2 ^ 48, by norm_num⟩

theorem words_coefficient_outside (words : Array Std.I64 8#usize) (i : Nat)
    (outside : 8 ≤ i) : wordsCoefficient words i = 0 := dif_neg (by omega)

theorem auxiliary_complete (words : Array Std.I64 8#usize) (out : Stored)
    (completed : AuxiliaryPrefix words zero 8 out) :
    AllCanonical out ∧ ∀ i, coefficient out i = wordsCoefficient words i := by
  constructor
  · intro j
    by_cases before : j.val < 8
    · exact (by simpa only [if_pos before] using completed j : _ ∧ _).1
    · have untouched : stored out j = stored zero j := by
        simpa only [if_neg before] using completed j
      rw [untouched]
      exact zero_canonical j
  · intro i
    by_cases before : i < 8
    · exact (by simpa only [if_pos before] using completed ⟨i, by omega⟩ : _ ∧ _).2
    · rw [words_coefficient_outside words i (by omega)]
      by_cases inside : i < 12
      · have untouched : stored out ⟨i, inside⟩ = stored zero ⟨i, inside⟩ := by
          simpa only [if_neg before] using completed ⟨i, inside⟩
        rw [coefficient_inside _ _ inside, untouched]
        simpa only [coefficient_inside _ _ inside] using zero_coefficient i
      · exact coefficient_outside out i (by omega)

theorem auxiliary_degree (words : Array Std.I64 8#usize) (out : Stored)
    (completed : AuxiliaryPrefix words zero 8 out) (d : Denominator) :
    (rational out d).natDegree ≤ 7 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i after
  rw [rational_coefficient, (auxiliary_complete words out completed).2 i,
    words_coefficient_outside words i (by omega)]
  simp

theorem zero_rational (d : Denominator) : rational zero d = 0 := by
  apply Polynomial.ext
  intro i
  simp only [rational_coefficient, zero_coefficient, Int.cast_zero, zero_div, Polynomial.coeff_zero]

theorem signed_value_natAbs (x : Signed) : (signedValue x).natAbs = natValue x.magnitude := by
  unfold signedValue
  split
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
  · exact Int.natAbs_natCast _

theorem signed_value_zero_iff (x : Signed) : signedValue x = 0 ↔ natValue x.magnitude = 0 := by
  rw [← signed_value_natAbs, Int.natAbs_eq_zero]

theorem capacity_positive : 0 < capacity :=
  Nat.pow_pos (by decide : 0 < Navier.SourceProofs.Inventory.radix)

theorem coefficient_bound (p : Stored) (i : Nat) : (coefficient p i).natAbs < capacity := by
  by_cases inside : i < 12
  · rw [coefficient_inside _ _ inside, signed_value_natAbs]
    exact Navier.SourceProofs.Arithmetic.denote_bound _
  · rw [coefficient_outside _ _ (by omega)]
    exact capacity_positive

def MagnitudeBound (p : Stored) (bound : Nat) : Prop :=
  ∀ i, (coefficient p i).natAbs ≤ bound

theorem i64_magnitude_bound (word : Std.I64) : word.val.natAbs ≤ 2 ^ 63 := by
  have bounds := word.hBounds
  have lower : -(2 ^ 63 : Int) ≤ word.val := by scalar_tac
  have upper : word.val ≤ (2 ^ 63 : Int) := by scalar_tac
  apply Int.ofNat_le.mp
  change (word.val.natAbs : Int) ≤ (2 ^ 63 : Int)
  by_cases nonnegative : 0 ≤ word.val
  · rw [Int.ofNat_natAbs_of_nonneg nonnegative]
    exact upper
  · rw [Int.ofNat_natAbs_of_nonpos (by omega)]
    omega

theorem auxiliary_magnitude (words : Array Std.I64 8#usize) (out : Stored)
    (values : ∀ i, coefficient out i = wordsCoefficient words i) :
    MagnitudeBound out (2 ^ 63) := by
  intro i
  rw [values]
  unfold wordsCoefficient
  split
  · exact i64_magnitude_bound _
  · exact Nat.zero_le _

theorem primitive_term_bound (input : Stored) (bound : Nat)
    (bounded : MagnitudeBound input bound) (i : Nat) :
    (primitiveTerm input.coefficients i).natAbs ≤ bound * primitiveLcm := by
  simp only [primitiveTerm, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul (bounded i) (Nat.div_le_self _ _)

theorem primitive_sum_bound (input : Stored) (bound count : Nat)
    (bounded : MagnitudeBound input bound) :
    (∑ i ∈ Finset.range count, primitiveTerm input.coefficients i).natAbs ≤
      count * bound * primitiveLcm := by
  calc
    _ ≤ ∑ i ∈ Finset.range count, (primitiveTerm input.coefficients i).natAbs :=
      Int.natAbs_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range count, bound * primitiveLcm :=
      Finset.sum_le_sum (fun i _ => primitive_term_bound input bound bounded i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

theorem primitive_magnitude (input out : Stored) (backward : Bool) (bound : Nat)
    (bounded : MagnitudeBound input bound)
    (exact_output : PrimitivePrefix input.coefficients backward 11 out) :
    MagnitudeBound out (11 * bound * primitiveLcm) := by
  intro i
  by_cases at_zero : i = 0
  · subst i
    rw [exact_output.2.1]
    cases backward
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_zero, Nat.zero_le]
    · exact primitive_sum_bound input bound 11 bounded
  · by_cases outside : 12 ≤ i
    · rw [coefficient_outside _ _ outside]
      exact Nat.zero_le _
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero at_zero
      have small : j < 11 := by omega
      rw [exact_output.2.2 j small, if_pos small]
      have term_bound := primitive_term_bound input bound bounded j
      cases backward <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg] <;>
        nlinarith only [term_bound]

set_option maxHeartbeats 10000 in
theorem clone_spec (p : Stored) :
    free_surface.residual.Polynomial.Insts.CoreCloneClone.clone p = ok p := by
  obtain ⟨out, called, same⟩ := spec_imp_exists
    (core.array.CloneArray.clone_spec free_surface.residual.arithmetic.Signed.Insts.CoreCloneClone
      p.coefficients (by intro x _; exact signed_clone_spec x))
  rw [← same] at called
  simp only [free_surface.residual.Polynomial.Insts.CoreCloneClone.clone, called, bind_tc_ok]

set_option maxHeartbeats 10000 in
theorem auxiliary_body_spec (words : Array Std.I64 8#usize) (initial p : Stored)
    (index : Std.Usize) (bound : index.val ≤ 8)
    (prior : AuxiliaryPrefix words initial index.val p) :
    free_surface.residual.Polynomial.auxiliary_loop.body words p index ⦃ reply =>
      match reply with
      | .done out => AuxiliaryPrefix words initial 8 out
      | .cont (out, next) => next.val ≤ 8 ∧ AuxiliaryPrefix words initial next.val out ∧
          8 - next.val < 8 - index.val ⦄ := by
  by_cases inside : index.val < 8
  · have active : index < 8#usize := by simpa using inside
    let word := arrayEntry words ⟨index.val, inside⟩
    have read : Array.index_usize words index = ok word := array_read words index inside
    obtain ⟨x, converted, canonical, exact_value⟩ := spec_imp_exists
      (from_word_spec (IScalar.hcast .U64 word))
    have value : signedValue x = wordsCoefficient words index.val := by
      rw [exact_value]
      simpa only [wordValue, wordsCoefficient, dif_pos inside] using signed_word_cast word
    obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
      (Array.update_spec p.coefficients index x (by simp; omega))
    subst updated
    obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have next_count : next.val = index.val + 1 := by scalar_tac
    have body_eq : free_surface.residual.Polynomial.auxiliary_loop.body words p index =
        ok (.cont (replace p index x, next)) := by
      simp only [free_surface.residual.Polynomial.auxiliary_loop.body, if_pos active,
        read, bind_tc_ok, lift, converted, update_eq, advanced, replace]
    rw [body_eq]
    simp only [spec_ok]
    refine ⟨by omega, ?_, by omega⟩
    rw [next_count]
    exact auxiliary_prefix_step words initial p index x prior canonical value
  · have inactive : ¬index < 8#usize := by simpa using inside
    have finished : index.val = 8 := by omega
    simp only [free_surface.residual.Polynomial.auxiliary_loop.body, if_neg inactive, spec_ok]
    simpa only [finished] using prior

set_option maxHeartbeats 10000 in
theorem auxiliary_loop_spec (words : Array Std.I64 8#usize) (initial p : Stored)
    (index : Std.Usize) (bound : index.val ≤ 8)
    (prior : AuxiliaryPrefix words initial index.val p) :
    free_surface.residual.Polynomial.auxiliary_loop words p index ⦃ out =>
      AuxiliaryPrefix words initial 8 out ⦄ := by
  unfold free_surface.residual.Polynomial.auxiliary_loop
  apply loop.spec_decr_nat
    (measure := fun (state : Stored × Std.Usize) => 8 - state.2.val)
    (inv := fun (out, next) => next.val ≤ 8 ∧ AuxiliaryPrefix words initial next.val out)
    (post := fun out => AuxiliaryPrefix words initial 8 out)
    (body := fun (out, next) => free_surface.residual.Polynomial.auxiliary_loop.body words out next)
    (x := (p, index))
  · rintro ⟨out, next⟩ ⟨bounded, current⟩
    apply spec_mono (auxiliary_body_spec words initial out next bounded current)
    intro reply correct
    cases reply with
    | done result => exact correct
    | cont state =>
      rcases state with ⟨result, advanced⟩
      exact ⟨⟨correct.1, correct.2.1⟩, correct.2.2⟩
  · exact ⟨bound, prior⟩

set_option maxHeartbeats 10000 in
theorem auxiliary_spec (words : Array Std.I64 8#usize) :
    free_surface.residual.Polynomial.auxiliary words ⦃ out =>
      AllCanonical out ∧ ∀ i, coefficient out i = wordsCoefficient words i ⦄ := by
  have initial : AuxiliaryPrefix words zero 0 zero := by intro j; simp
  obtain ⟨out, called, completed⟩ := spec_imp_exists
    (auxiliary_loop_spec words zero zero 0#usize (by decide) initial)
  simp only [free_surface.residual.Polynomial.auxiliary, zero_equation, bind_tc_ok, called, spec_ok]
  exact auxiliary_complete words out completed

def wordsPolynomial (words : Array Std.I64 8#usize) : Polynomial ℚ :=
  ∑ i ∈ Finset.range 8, Polynomial.monomial i ((wordsCoefficient words i : ℚ) / 2 ^ 48)

theorem auxiliary_rational (words : Array Std.I64 8#usize) (out : Stored)
    (values : ∀ i, coefficient out i = wordsCoefficient words i) :
    rational out auxiliaryDenominator = wordsPolynomial words := by
  apply Polynomial.ext
  intro i
  rw [rational_coefficient, values]
  by_cases inside : i < 8
  · simp only [wordsPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_range, if_pos inside, auxiliaryDenominator]
    norm_num
  · simp only [wordsPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_range, if_neg inside,
      words_coefficient_outside words i (by omega), Int.cast_zero, zero_div]

theorem auxiliary_rational_degree (words : Array Std.I64 8#usize) (out : Stored)
    (values : ∀ i, coefficient out i = wordsCoefficient words i) (d : Denominator) :
    (rational out d).natDegree ≤ 7 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i after
  rw [rational_coefficient, values, words_coefficient_outside words i (by omega)]
  simp

theorem auxiliary_rational_spec (words : Array Std.I64 8#usize) :
    free_surface.residual.Polynomial.auxiliary words ⦃ out =>
      AllCanonical out ∧ rational out auxiliaryDenominator = wordsPolynomial words ∧
        (rational out auxiliaryDenominator).natDegree ≤ 7 ⦄ := by
  obtain ⟨out, called, canonical, values⟩ := spec_imp_exists (auxiliary_spec words)
  rw [called]
  simp only [spec_ok]
  exact ⟨canonical, auxiliary_rational words out values,
    auxiliary_rational_degree words out values auxiliaryDenominator⟩

theorem primitive_index (index : Std.Usize) (bound : index.val ≤ 11) :
    ∃ next divisor factor,
      index + 1#usize = ok next ∧ next.val = index.val + 1 ∧
      UScalar.cast .U64 index + 1#u64 = ok divisor ∧ divisor.val = index.val + 1 ∧
      free_surface.residual.PRIMITIVE_LCM / divisor = ok factor ∧
      factor.val = primitiveLcm / (index.val + 1) := by
  obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  have next_count : next.val = index.val + 1 := by scalar_tac
  have cast_value : (UScalar.cast .U64 index).val = index.val := by
    rw [UScalar.cast_val_eq]
    change index.val % 2 ^ 64 = index.val
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨divisor, divisor_call, divisor_value⟩ := spec_imp_exists
    (Std.U64.add_spec (x := UScalar.cast .U64 index) (y := 1#u64) (by scalar_tac))
  have divisor_count : divisor.val = index.val + 1 := by scalar_tac
  obtain ⟨factor, factor_call, factor_value⟩ := spec_imp_exists
    (Std.U64.div_spec free_surface.residual.PRIMITIVE_LCM
      (y := divisor) (by omega))
  refine ⟨next, divisor, factor, advanced, next_count, divisor_call, divisor_count, factor_call, ?_⟩
  simpa only [free_surface.residual.PRIMITIVE_LCM,
    show (27720#u64 : Std.U64).val = 27720 from rfl, divisor_count, primitiveLcm] using factor_value

theorem primitive_top_refusal (input : Stored) (backward : Bool)
    (nonzero : natValue (stored input ⟨11, by decide⟩).magnitude ≠ 0) :
    free_surface.residual.Polynomial.primitive input backward =
      ok (.Err (.ArithmeticCapacity .Primitive)) := by
  have top_index : free_surface.residual.SPATIAL - 1#usize = ok 11#usize := by
    obtain ⟨index, called, exact_value⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := 12#usize) (y := 1#usize) (by scalar_tac))
    have same : index = 11#usize := by scalar_tac
    simpa only [free_surface.residual.SPATIAL, same] using called
  have read : Array.index_usize input.coefficients 11#usize =
      ok (stored input ⟨11, by decide⟩) := array_read input.coefficients 11#usize (by decide)
  obtain ⟨is_zero, zero_call, correct⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.is_zero_spec (stored input ⟨11, by decide⟩).magnitude)
  change is_zero = true ↔ natValue (stored input ⟨11, by decide⟩).magnitude = 0 at correct
  have flag : is_zero = false := by cases is_zero <;> simp_all
  change reference.Register.is_zero (stored input ⟨11, by decide⟩).magnitude = ok is_zero at zero_call
  simp only [free_surface.residual.Polynomial.primitive, top_index, bind_tc_ok, read,
    magnitude_spec, zero_call, flag, Bool.false_eq_true, ↓reduceIte]

theorem primitive_body_scale_refusal (input : Array Signed 12#usize) (backward : Bool)
    (p : Stored) (index next : Std.Usize) (divisor factor : Std.U64)
    (inside : index.val < 11) (next_value : next.val = index.val + 1)
    (advance : index + 1#usize = ok next)
    (divisor_call : UScalar.cast .U64 index + 1#u64 = ok divisor)
    (factor_call : free_surface.residual.PRIMITIVE_LCM / divisor = ok factor)
    (refused : free_surface.residual.arithmetic.Signed.scale_word
      (arrayEntry input ⟨index.val, by simpa using (show index.val < 12 by omega)⟩) factor = ok (.Err ())) :
    free_surface.residual.Polynomial.primitive_loop.body input backward p index =
      ok (.done (.Err (.ArithmeticCapacity .Primitive))) := by
  have active : next < free_surface.residual.SPATIAL := by
    simp only [free_surface.residual.SPATIAL]
    scalar_tac
  have read := array_read input index (by simpa using (show index.val < 12 by omega))
  simp only [free_surface.residual.Polynomial.primitive_loop.body, advance, bind_tc_ok,
    if_pos active, read, lift, divisor_call, factor_call, refused, free_surface.residual.checked,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem primitive_body_forward (input : Array Signed 12#usize) (p : Stored)
    (index next : Std.Usize) (divisor factor : Std.U64) (x : Signed)
    (inside : index.val < 11) (next_value : next.val = index.val + 1)
    (advance : index + 1#usize = ok next)
    (divisor_call : UScalar.cast .U64 index + 1#u64 = ok divisor)
    (factor_call : free_surface.residual.PRIMITIVE_LCM / divisor = ok factor)
    (scaled : free_surface.residual.arithmetic.Signed.scale_word
      (arrayEntry input ⟨index.val, by simpa using (show index.val < 12 by omega)⟩) factor = ok (.Ok x)) :
    free_surface.residual.Polynomial.primitive_loop.body input false p index =
      ok (.cont (false, replace p next x, next)) := by
  have active : next < free_surface.residual.SPATIAL := by
    simp only [free_surface.residual.SPATIAL]
    scalar_tac
  have read := array_read input index (by simpa using (show index.val < 12 by omega))
  have update := array_update p.coefficients next x (by simpa using (show next.val < 12 by omega))
  simp only [free_surface.residual.Polynomial.primitive_loop.body, advance, bind_tc_ok,
    if_pos active, read, lift, divisor_call, factor_call, scaled, free_surface.residual.checked,
    core.result.Result.Insts.CoreOpsTry.branch, Bool.false_eq_true, ↓reduceIte, update, replace]

theorem primitive_body_constant_refusal (input : Array Signed 12#usize) (p : Stored)
    (index next : Std.Usize) (divisor factor : Std.U64) (x : Signed)
    (inside : index.val < 11) (next_value : next.val = index.val + 1)
    (advance : index + 1#usize = ok next)
    (divisor_call : UScalar.cast .U64 index + 1#u64 = ok divisor)
    (factor_call : free_surface.residual.PRIMITIVE_LCM / divisor = ok factor)
    (scaled : free_surface.residual.arithmetic.Signed.scale_word
      (arrayEntry input ⟨index.val, by simpa using (show index.val < 12 by omega)⟩) factor = ok (.Ok x))
    (refused : free_surface.residual.arithmetic.Signed.add
      (stored p ⟨0, by decide⟩) x = ok (.Err ())) :
    free_surface.residual.Polynomial.primitive_loop.body input true p index =
      ok (.done (.Err (.ArithmeticCapacity .Primitive))) := by
  have active : next < free_surface.residual.SPATIAL := by
    simp only [free_surface.residual.SPATIAL]
    scalar_tac
  have read := array_read input index (by simpa using (show index.val < 12 by omega))
  have read_constant : Array.index_usize p.coefficients 0#usize =
      ok (stored p ⟨0, by decide⟩) := array_read p.coefficients 0#usize (by decide)
  simp only [free_surface.residual.Polynomial.primitive_loop.body, advance, bind_tc_ok,
    if_pos active, read, lift, divisor_call, factor_call, scaled, free_surface.residual.checked,
    core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte, read_constant, refused,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem primitive_body_backward (input : Array Signed 12#usize) (p : Stored)
    (index next : Std.Usize) (divisor factor : Std.U64) (x constant negated : Signed)
    (inside : index.val < 11) (next_value : next.val = index.val + 1)
    (advance : index + 1#usize = ok next)
    (divisor_call : UScalar.cast .U64 index + 1#u64 = ok divisor)
    (factor_call : free_surface.residual.PRIMITIVE_LCM / divisor = ok factor)
    (scaled : free_surface.residual.arithmetic.Signed.scale_word
      (arrayEntry input ⟨index.val, by simpa using (show index.val < 12 by omega)⟩) factor = ok (.Ok x))
    (added : free_surface.residual.arithmetic.Signed.add
      (stored p ⟨0, by decide⟩) x = ok (.Ok constant))
    (negated_call : free_surface.residual.arithmetic.Signed.negate x = ok negated) :
    free_surface.residual.Polynomial.primitive_loop.body input true p index =
      ok (.cont (true, replace (replace p 0#usize constant) next negated, next)) := by
  have active : next < free_surface.residual.SPATIAL := by
    simp only [free_surface.residual.SPATIAL]
    scalar_tac
  have read := array_read input index (by simpa using (show index.val < 12 by omega))
  have read_constant : Array.index_usize p.coefficients 0#usize =
      ok (stored p ⟨0, by decide⟩) := array_read p.coefficients 0#usize (by decide)
  have update_constant := array_update p.coefficients 0#usize constant (by decide)
  have update_next := array_update (p.coefficients.set 0#usize constant) next negated (by simpa using (show next.val < 12 by omega))
  simp only [free_surface.residual.Polynomial.primitive_loop.body, advance, bind_tc_ok,
    if_pos active, read, lift, divisor_call, factor_call, scaled, free_surface.residual.checked,
    core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte, read_constant, added,
    update_constant, negated_call, update_next, replace]

theorem add_scaled_body_scale_refusal (other p : Stored) (factor : Natural)
    (subtract : Bool) (stage : Stage) (index : Std.Usize) (inside : index.val < 12)
    (refused : free_surface.residual.arithmetic.Signed.scale
      (stored other ⟨index.val, inside⟩) factor = ok (.Err ())) :
    free_surface.residual.Polynomial.add_scaled_loop.body other factor subtract stage p index =
      ok (.done (.Err (.ArithmeticCapacity stage), p)) := by
  have active : index < free_surface.residual.SPATIAL := by
    simpa only [free_surface.residual.SPATIAL, UScalar.lt_equiv,
      show (12#usize : Std.Usize).val = 12 from rfl] using inside
  have read : Array.index_usize other.coefficients index = ok (stored other ⟨index.val, inside⟩) :=
    array_read other.coefficients index (by simpa using inside)
  simp only [free_surface.residual.Polynomial.add_scaled_loop.body, if_pos active, read,
    bind_tc_ok, refused, free_surface.residual.checked, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem add_scaled_body_sum_refusal (other p : Stored) (factor : Natural)
    (subtract : Bool) (stage : Stage) (index : Std.Usize) (term : Signed)
    (inside : index.val < 12)
    (scaled : free_surface.residual.arithmetic.Signed.scale
      (stored other ⟨index.val, inside⟩) factor = ok (.Ok term))
    (refused : (if subtract then
      free_surface.residual.arithmetic.Signed.subtract (stored p ⟨index.val, inside⟩) term
      else free_surface.residual.arithmetic.Signed.add (stored p ⟨index.val, inside⟩) term) =
      ok (.Err ())) :
    free_surface.residual.Polynomial.add_scaled_loop.body other factor subtract stage p index =
      ok (.done (.Err (.ArithmeticCapacity stage), p)) := by
  have active : index < free_surface.residual.SPATIAL := by
    simpa only [free_surface.residual.SPATIAL, UScalar.lt_equiv,
      show (12#usize : Std.Usize).val = 12 from rfl] using inside
  have read : Array.index_usize other.coefficients index = ok (stored other ⟨index.val, inside⟩) :=
    array_read other.coefficients index (by simpa using inside)
  have current : Array.index_usize p.coefficients index = ok (stored p ⟨index.val, inside⟩) :=
    array_read p.coefficients index (by simpa using inside)
  simp only [free_surface.residual.Polynomial.add_scaled_loop.body, if_pos active, read,
    bind_tc_ok, scaled, free_surface.residual.checked, core.result.Result.Insts.CoreOpsTry.branch]
  have combined : (if subtract then do
      let s ← Array.index_usize p.coefficients index
      free_surface.residual.arithmetic.Signed.subtract s term
    else do
      let s ← Array.index_usize p.coefficients index
      free_surface.residual.arithmetic.Signed.add s term) = ok (.Err ()) := by
    simpa only [current, bind_tc_ok] using refused
  simp only [combined, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem add_scaled_body_advance (other p : Stored) (factor : Natural)
    (subtract : Bool) (stage : Stage) (index next : Std.Usize) (term out : Signed)
    (inside : index.val < 12) (advance : index + 1#usize = ok next)
    (scaled : free_surface.residual.arithmetic.Signed.scale
      (stored other ⟨index.val, inside⟩) factor = ok (.Ok term))
    (added : (if subtract then
      free_surface.residual.arithmetic.Signed.subtract (stored p ⟨index.val, inside⟩) term
      else free_surface.residual.arithmetic.Signed.add (stored p ⟨index.val, inside⟩) term) =
      ok (.Ok out)) :
    free_surface.residual.Polynomial.add_scaled_loop.body other factor subtract stage p index =
      ok (.cont (replace p index out, next)) := by
  have active : index < free_surface.residual.SPATIAL := by
    simpa only [free_surface.residual.SPATIAL, UScalar.lt_equiv,
      show (12#usize : Std.Usize).val = 12 from rfl] using inside
  have read : Array.index_usize other.coefficients index = ok (stored other ⟨index.val, inside⟩) :=
    array_read other.coefficients index (by simpa using inside)
  have current : Array.index_usize p.coefficients index = ok (stored p ⟨index.val, inside⟩) :=
    array_read p.coefficients index (by simpa using inside)
  have update := array_update p.coefficients index out (by simpa using inside)
  simp only [free_surface.residual.Polynomial.add_scaled_loop.body, if_pos active, read,
    bind_tc_ok, scaled, free_surface.residual.checked, core.result.Result.Insts.CoreOpsTry.branch]
  have combined : (if subtract then do
      let s ← Array.index_usize p.coefficients index
      free_surface.residual.arithmetic.Signed.subtract s term
    else do
      let s ← Array.index_usize p.coefficients index
      free_surface.residual.arithmetic.Signed.add s term) = ok (.Ok out) := by
    simpa only [current, bind_tc_ok] using added
  simp only [combined, bind_tc_ok, update, advance, replace]

set_option maxHeartbeats 100000 in
theorem primitive_body_spec (input : Array Signed 12#usize) (backward : Bool)
    (p : Stored) (index : Std.Usize) (bound : index.val ≤ 11)
    (prior : PrimitivePrefix input backward index.val p) :
    free_surface.residual.Polynomial.primitive_loop.body input backward p index ⦃ reply =>
      match reply with
      | .done result => PrimitiveLoopReply input backward result
      | .cont (direction, out, next) => direction = backward ∧ next.val ≤ 11 ∧
          PrimitivePrefix input backward next.val out ∧ 11 - next.val < 11 - index.val ⦄ := by
  obtain ⟨next, divisor, factor, advance, next_value, divisor_call, divisor_value,
    factor_call, factor_value⟩ := primitive_index index bound
  by_cases inside : index.val < 11
  · obtain ⟨reply, scaled, meaning⟩ := spec_imp_exists
      (signed_scale_word_spec (arrayEntry input ⟨index.val, by simpa using (show index.val < 12 by omega)⟩) factor)
    have wanted : signedValue (arrayEntry input ⟨index.val, by simpa using (show index.val < 12 by omega)⟩) *
        (factor.val : Int) = primitiveTerm input index.val := by
      simp only [primitiveTerm,
        coefficient_inside (⟨input⟩ : Stored) index.val (by omega), stored, factor_value]
      rfl
    rw [wanted] at meaning
    cases reply with
    | Err error =>
      cases error
      rw [primitive_body_scale_refusal input backward p index next divisor factor inside
        next_value advance divisor_call factor_call scaled]
      simp only [spec_ok, PrimitiveLoopReply]
      exact ⟨True.intro, index.val, inside, Or.inl meaning⟩
    | Ok x =>
      change Canonical x ∧ signedValue x = primitiveTerm input index.val at meaning
      cases backward with
      | false =>
        rw [primitive_body_forward input p index next divisor factor x inside next_value
          advance divisor_call factor_call scaled]
        simp only [spec_ok]
        refine ⟨True.intro, by omega, ?_, by omega⟩
        simpa only [next_value] using
          primitive_forward_step input p index.val next x next_value prior meaning.1 meaning.2
      | true =>
        obtain ⟨reply, added, sum_meaning⟩ := spec_imp_exists
          (signed_add_spec (stored p ⟨0, by decide⟩) x)
        have sum_value : signedValue (stored p ⟨0, by decide⟩) + signedValue x =
            ∑ i ∈ Finset.range (index.val + 1), primitiveTerm input i := by
          rw [← coefficient_inside p 0 (by decide), meaning.2, prior.2.1]
          simp only [↓reduceIte, Finset.sum_range_succ]
        cases reply with
        | Err error =>
          cases error
          rw [primitive_body_constant_refusal input p index next divisor factor x inside
            next_value advance divisor_call factor_call scaled added]
          simp only [spec_ok, PrimitiveLoopReply]
          refine ⟨True.intro, index.val, inside, Or.inr ⟨rfl, ?_⟩⟩
          simpa only [SignedReply, sum_value] using sum_meaning
        | Ok constant =>
          change Canonical constant ∧ signedValue constant =
            signedValue (stored p ⟨0, by decide⟩) + signedValue x at sum_meaning
          obtain ⟨negated, negated_call, canonical_negated, negated_value⟩ :=
            spec_imp_exists (negate_spec x)
          rw [primitive_body_backward input p index next divisor factor x constant negated
            inside next_value advance divisor_call factor_call scaled added negated_call]
          simp only [spec_ok]
          refine ⟨True.intro, by omega, ?_, by omega⟩
          have constant_value : signedValue constant = coefficient p 0 + primitiveTerm input index.val := by
            simpa only [coefficient_inside p 0 (by decide), meaning.2] using sum_meaning.2
          have negated_exact : signedValue negated = -primitiveTerm input index.val :=
            negated_value.trans (congrArg Neg.neg meaning.2)
          simpa only [next_value] using
            primitive_backward_step input p index.val next constant negated next_value prior
              sum_meaning.1 canonical_negated constant_value negated_exact
  · have inactive : ¬next < free_surface.residual.SPATIAL := by
      simp only [free_surface.residual.SPATIAL]
      scalar_tac
    have finished : index.val = 11 := by omega
    simp only [free_surface.residual.Polynomial.primitive_loop.body, advance, bind_tc_ok,
      if_neg inactive, spec_ok, PrimitiveLoopReply]
    simpa only [finished] using prior

theorem primitive_loop_spec (input : Array Signed 12#usize) (backward : Bool)
    (p : Stored) (index : Std.Usize) (bound : index.val ≤ 11)
    (prior : PrimitivePrefix input backward index.val p) :
    free_surface.residual.Polynomial.primitive_loop input backward p index ⦃ reply =>
      PrimitiveLoopReply input backward reply ⦄ := by
  unfold free_surface.residual.Polynomial.primitive_loop
  apply loop.spec_decr_nat
    (measure := fun (state : Bool × Stored × Std.Usize) => 11 - state.2.2.val)
    (inv := fun (direction, out, next) => direction = backward ∧ next.val ≤ 11 ∧
      PrimitivePrefix input backward next.val out)
    (post := fun reply => PrimitiveLoopReply input backward reply)
    (body := fun (direction, out, next) =>
      free_surface.residual.Polynomial.primitive_loop.body input direction out next)
    (x := (backward, p, index))
  · rintro ⟨direction, out, next⟩ ⟨same, bounded, current⟩
    have current_direction : PrimitivePrefix input direction next.val out := by
      simpa only [same] using current
    apply spec_mono (primitive_body_spec input direction out next bounded current_direction)
    intro reply correct
    cases reply with
    | done result => simpa only [same] using correct
    | cont state =>
      rcases state with ⟨returned_direction, result, advanced⟩
      refine ⟨⟨correct.1.trans same, correct.2.1, ?_⟩, correct.2.2.2⟩
      simpa only [same] using correct.2.2.1
  · exact ⟨rfl, bound, prior⟩

theorem primitive_spec (input : Stored) (backward : Bool) :
    free_surface.residual.Polynomial.primitive input backward ⦃ reply =>
      PrimitiveReply input backward reply ⦄ := by
  by_cases top_zero : natValue (stored input ⟨11, by decide⟩).magnitude = 0
  · have top_index : free_surface.residual.SPATIAL - 1#usize = ok 11#usize := by
      obtain ⟨index, called, exact_value⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := 12#usize) (y := 1#usize) (by scalar_tac))
      have same : index = 11#usize := by scalar_tac
      simpa only [free_surface.residual.SPATIAL, same] using called
    have read : Array.index_usize input.coefficients 11#usize =
        ok (stored input ⟨11, by decide⟩) := array_read input.coefficients 11#usize (by decide)
    obtain ⟨is_zero, zero_call, correct⟩ := spec_imp_exists
      (Navier.SourceProofs.Arithmetic.is_zero_spec (stored input ⟨11, by decide⟩).magnitude)
    change is_zero = true ↔ natValue (stored input ⟨11, by decide⟩).magnitude = 0 at correct
    have flag : is_zero = true := correct.mpr top_zero
    change reference.Register.is_zero (stored input ⟨11, by decide⟩).magnitude = ok is_zero at zero_call
    obtain ⟨reply, called, meaning⟩ := spec_imp_exists
      (primitive_loop_spec input.coefficients backward zero 0#usize (by decide)
        (primitive_initial input.coefficients backward))
    simp only [free_surface.residual.Polynomial.primitive, top_index, bind_tc_ok, read,
      magnitude_spec, zero_call, flag, ↓reduceIte, zero_equation, called, spec_ok]
    cases reply with
    | Ok out => exact ⟨top_zero, meaning⟩
    | Err error => exact ⟨meaning.1, Or.inr meaning.2⟩
  · rw [primitive_top_refusal input backward top_zero]
    simp only [spec_ok, PrimitiveReply, true_and]
    exact Or.inl top_zero

theorem primitive_success_contract (input out : Stored) (backward : Bool)
    (actual : free_surface.residual.Polynomial.primitive input backward = ok (.Ok out)) :
    natValue (stored input ⟨11, by decide⟩).magnitude = 0 ∧
      PrimitivePrefix input.coefficients backward 11 out := by
  have correct := primitive_spec input backward
  rw [actual] at correct
  simpa only [spec_ok, PrimitiveReply] using correct

theorem primitive_forward_success (input out : Stored) (d : Denominator)
    (actual : free_surface.residual.Polynomial.primitive input false = ok (.Ok out)) :
    rational out (denominatorPrimitive d) =
      Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat (rational input d) := by
  have correct := primitive_success_contract input out false actual
  exact primitive_forward_rational input out d (primitive_top_zero input out false correct) correct.2

theorem primitive_backward_success (input out : Stored) (d : Denominator)
    (actual : free_surface.residual.Polynomial.primitive input true = ok (.Ok out)) :
    rational out (denominatorPrimitive d) =
      Navier.Semantics.FreeSurfacePolynomialDenotation.backwardRat (rational input d) := by
  have correct := primitive_success_contract input out true actual
  exact primitive_backward_rational input out d (primitive_top_zero input out true correct) correct.2

theorem primitive_success_of_magnitude (input : Stored) (backward : Bool) (bound : Nat)
    (top_zero : coefficient input 11 = 0) (bounded : MagnitudeBound input bound)
    (fits : 11 * bound * primitiveLcm < capacity) :
    ∃ out, free_surface.residual.Polynomial.primitive input backward = ok (.Ok out) ∧
      PrimitivePrefix input.coefficients backward 11 out ∧
      MagnitudeBound out (11 * bound * primitiveLcm) := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (primitive_spec input backward)
  cases reply with
  | Ok out => exact ⟨out, called, meaning.2, primitive_magnitude input out backward bound bounded meaning.2⟩
  | Err error =>
    have magnitude_zero : natValue (stored input ⟨11, by decide⟩).magnitude = 0 :=
      (signed_value_zero_iff _).mp
        (by simpa only [coefficient_inside input 11 (by decide)] using top_zero)
    rcases meaning.2 with nonzero | ⟨i, small, failed⟩
    · exact False.elim (nonzero magnitude_zero)
    · rcases failed with term_failed | ⟨_, sum_failed⟩
      · have term_bound := primitive_term_bound input bound bounded i
        exfalso
        nlinarith only [term_bound, term_failed, fits]
      · have sum_bound := primitive_sum_bound input bound (i + 1) bounded
        have count_bound : (i + 1) * bound * primitiveLcm ≤ 11 * bound * primitiveLcm :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        omega

theorem coefficient_replace_formula (p : Stored) (index : Std.Usize) (x : Signed) (i : Nat) :
    coefficient (replace p index x) i =
      if index.val = i then (if i < 12 then signedValue x else 0) else coefficient p i := by
  by_cases same : index.val = i
  · rw [if_pos same]
    by_cases inside : i < 12
    · rw [if_pos inside, ← same, coefficient_replace_same _ _ _ (by omega)]
    · rw [if_neg inside, coefficient_outside _ _ (by omega)]
  · rw [if_neg same, coefficient_replace_ne _ _ _ _ same]

theorem magnitude_replace (p : Stored) (index : Std.Usize) (x : Signed) (bound : Nat)
    (prior : MagnitudeBound p bound) (bounded : (signedValue x).natAbs ≤ bound) :
    MagnitudeBound (replace p index x) bound := by
  intro i
  rw [coefficient_replace_formula]
  split
  · split
    · exact bounded
    · exact Nat.zero_le _
  · exact prior i

theorem zero_magnitude_bound (bound : Nat) : MagnitudeBound zero bound := by
  intro i
  rw [zero_coefficient]
  exact Nat.zero_le _

def iterationBound (n : Nat) : Nat := (11 * primitiveLcm) ^ n * 2 ^ 63

theorem iteration_bound_step (n : Nat) :
    11 * iterationBound n * primitiveLcm = iterationBound (n + 1) := by
  simp only [iterationBound, pow_succ]
  ring

set_option exponentiation.threshold 8192 in
theorem iteration_bound_fits (n : Nat) (small : n < 4) :
    11 * iterationBound n * primitiveLcm < capacity := by
  interval_cases n <;> norm_num [iterationBound, primitiveLcm, capacity, Navier.SourceProofs.Inventory.radix]

set_option maxHeartbeats 100000 in
theorem add_scaled_body_spec (initial other p : Stored) (factor : Natural)
    (subtract : Bool) (stage : Stage) (index : Std.Usize) (bound : index.val ≤ 12)
    (prior : CompletedPrefix initial other factor subtract index.val p) :
    free_surface.residual.Polynomial.add_scaled_loop.body other factor subtract stage p index ⦃ reply =>
      match reply with
      | .done result => AddScaledReply initial other factor subtract stage result
      | .cont (out, next) => next.val ≤ 12 ∧
          CompletedPrefix initial other factor subtract next.val out ∧
          12 - next.val < 12 - index.val ⦄ := by
  by_cases inside : index.val < 12
  · obtain ⟨reply, scaled, meaning⟩ := spec_imp_exists
      (signed_scale_spec (stored other ⟨index.val, inside⟩) factor)
    have wanted : signedValue (stored other ⟨index.val, inside⟩) * (natValue factor : Int) =
        scaledTerm other factor index.val := by
      rw [scaledTerm, coefficient_inside _ _ inside]
    rw [wanted] at meaning
    cases reply with
    | Err error =>
      cases error
      rw [add_scaled_body_scale_refusal other p factor subtract stage index inside scaled]
      simp only [spec_ok, AddScaledReply]
      exact ⟨True.intro, index.val, inside, prior, Or.inl meaning⟩
    | Ok term =>
      change Canonical term ∧ signedValue term = scaledTerm other factor index.val at meaning
      have untouched : stored p ⟨index.val, inside⟩ = stored initial ⟨index.val, inside⟩ := by
        simpa only [lt_self_iff_false, ↓reduceIte] using prior ⟨index.val, inside⟩
      have current_value : signedValue (stored p ⟨index.val, inside⟩) = coefficient initial index.val := by
        rw [untouched, coefficient_inside _ _ inside]
      have combine_spec : (if subtract then
          free_surface.residual.arithmetic.Signed.subtract (stored p ⟨index.val, inside⟩) term
          else free_surface.residual.arithmetic.Signed.add (stored p ⟨index.val, inside⟩) term) ⦃ result =>
            SignedReply result (scaledCoefficient initial other factor subtract index.val) ⦄ := by
        cases subtract
        · simpa only [Bool.false_eq_true, ↓reduceIte, scaledCoefficient, current_value, meaning.2] using
            signed_add_spec (stored p ⟨index.val, inside⟩) term
        · simpa only [↓reduceIte, scaledCoefficient, current_value, meaning.2] using
            signed_subtract_spec (stored p ⟨index.val, inside⟩) term
      obtain ⟨reply, combined, sum_meaning⟩ := spec_imp_exists combine_spec
      cases reply with
      | Err error =>
        cases error
        rw [add_scaled_body_sum_refusal other p factor subtract stage index term inside scaled combined]
        simp only [spec_ok, AddScaledReply]
        exact ⟨True.intro, index.val, inside, prior, Or.inr sum_meaning⟩
      | Ok out =>
        change Canonical out ∧ signedValue out = scaledCoefficient initial other factor subtract index.val
          at sum_meaning
        obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have next_count : next.val = index.val + 1 := by scalar_tac
        rw [add_scaled_body_advance other p factor subtract stage index next term out inside advanced scaled combined]
        simp only [spec_ok]
        refine ⟨by omega, ?_, by omega⟩
        rw [next_count]
        exact prefix_step initial other factor subtract p index out prior sum_meaning.1 sum_meaning.2
  · have inactive : ¬index < free_surface.residual.SPATIAL := by
      simpa only [free_surface.residual.SPATIAL, UScalar.lt_equiv,
        show (12#usize : Std.Usize).val = 12 from rfl] using inside
    have finished : index.val = 12 := by omega
    simp only [free_surface.residual.Polynomial.add_scaled_loop.body, if_neg inactive, spec_ok, AddScaledReply]
    simpa only [finished] using prior

theorem add_scaled_loop_spec (initial other p : Stored) (factor : Natural)
    (subtract : Bool) (stage : Stage) (index : Std.Usize) (bound : index.val ≤ 12)
    (prior : CompletedPrefix initial other factor subtract index.val p) :
    free_surface.residual.Polynomial.add_scaled_loop p other factor subtract stage index ⦃ reply =>
      AddScaledReply initial other factor subtract stage reply ⦄ := by
  unfold free_surface.residual.Polynomial.add_scaled_loop
  apply loop.spec_decr_nat
    (measure := fun (state : Stored × Std.Usize) => 12 - state.2.val)
    (inv := fun (out, next) => next.val ≤ 12 ∧ CompletedPrefix initial other factor subtract next.val out)
    (post := fun reply => AddScaledReply initial other factor subtract stage reply)
    (body := fun (out, next) =>
      free_surface.residual.Polynomial.add_scaled_loop.body other factor subtract stage out next)
    (x := (p, index))
  · rintro ⟨out, next⟩ ⟨bounded, current⟩
    apply spec_mono (add_scaled_body_spec initial other out factor subtract stage next bounded current)
    intro reply correct
    cases reply with
    | done result => exact correct
    | cont state =>
      rcases state with ⟨result, advanced⟩
      exact ⟨⟨correct.1, correct.2.1⟩, correct.2.2⟩
  · exact ⟨bound, prior⟩

theorem add_scaled_spec (initial other : Stored) (factor : Natural) (subtract : Bool) (stage : Stage) :
    free_surface.residual.Polynomial.add_scaled initial other factor subtract stage ⦃ reply =>
      AddScaledReply initial other factor subtract stage reply ⦄ :=
  add_scaled_loop_spec initial other initial factor subtract stage 0#usize (by decide)
    (prefix_initial initial other factor subtract)

theorem add_scaled_success_contract (initial other out : Stored) (factor : Natural)
    (subtract : Bool) (stage : Stage)
    (actual : free_surface.residual.Polynomial.add_scaled initial other factor subtract stage =
      ok (.Ok (), out)) : CompletedPrefix initial other factor subtract 12 out := by
  have correct := add_scaled_spec initial other factor subtract stage
  rw [actual] at correct
  simpa only [spec_ok, AddScaledReply] using correct

theorem add_scaled_rational_success (initial other out : Stored) (factor : Natural)
    (subtract : Bool) (stage : Stage) (d : Denominator)
    (actual : free_surface.residual.Polynomial.add_scaled initial other factor subtract stage =
      ok (.Ok (), out)) :
    rational out d = if subtract then rational initial d - (natValue factor : ℚ) • rational other d
      else rational initial d + (natValue factor : ℚ) • rational other d :=
  completed_rational initial other out factor subtract d
    (add_scaled_success_contract initial other out factor subtract stage actual)

def SubtractReply (initial other : Stored) (stage : Stage)
    (reply : core.result.Result Stored Refusal) : Prop :=
  match reply with
  | .Ok out => AllCanonical out ∧ ∀ i, coefficient out i = coefficient initial i - coefficient other i
  | .Err error => error = .ArithmeticCapacity stage ∧
      ∃ i < 12, capacity ≤ (coefficient initial i - coefficient other i).natAbs

theorem subtract_spec (initial other : Stored) (stage : Stage) :
    free_surface.residual.Polynomial.subtract initial other stage ⦃ reply =>
      SubtractReply initial other stage reply ⦄ := by
  obtain ⟨factor, natural_call, natural_value⟩ := spec_imp_exists (natural_spec 1#u64)
  have factor_value : natValue factor = 1 := by simpa using natural_value
  obtain ⟨⟨reply, out⟩, called, meaning⟩ := spec_imp_exists
    (add_scaled_spec initial other factor true stage)
  simp only [free_surface.residual.Polynomial.subtract, clone_spec, natural_call, bind_tc_ok, called]
  cases reply with
  | Ok payload =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, SubtractReply]
    obtain ⟨canonical, values⟩ := prefix_complete initial other factor true out meaning
    refine ⟨canonical, fun i => ?_⟩
    simpa only [scaledCoefficient, ↓reduceIte, scaledTerm, factor_value, Nat.cast_one, mul_one] using values i
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, SubtractReply]
    obtain ⟨same_stage, i, small, _, failed⟩ := meaning
    refine ⟨same_stage, i, small, ?_⟩
    have term_bound : (scaledTerm other factor i).natAbs < capacity := by
      simpa only [scaledTerm, factor_value, Nat.cast_one, mul_one] using coefficient_bound other i
    rcases failed with scaled_failed | sum_failed
    · omega
    · simpa only [scaledCoefficient, ↓reduceIte, scaledTerm, factor_value, Nat.cast_one, mul_one] using sum_failed

theorem subtract_success_contract (initial other out : Stored) (stage : Stage)
    (actual : free_surface.residual.Polynomial.subtract initial other stage = ok (.Ok out)) :
    AllCanonical out ∧ ∀ i, coefficient out i = coefficient initial i - coefficient other i := by
  have correct := subtract_spec initial other stage
  rw [actual] at correct
  simpa only [spec_ok, SubtractReply] using correct

theorem subtract_rational_success (initial other out : Stored) (stage : Stage) (d : Denominator)
    (actual : free_surface.residual.Polynomial.subtract initial other stage = ok (.Ok out)) :
    rational out d = rational initial d - rational other d := by
  have values := (subtract_success_contract initial other out stage actual).2
  apply Polynomial.ext
  intro i
  simp only [Polynomial.coeff_sub, rational_coefficient, values, Int.cast_sub]
  ring

end
end Navier.FreeSurface.ResidualPolynomial
