import Navier.Arithmetic.Encoding
import Navier.Arithmetic.ShiftedLimb

/-! Ordinary rounding returns retain either the encoded point or a typed range refusal. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.encoding
open Navier.SourceProofs.Inventory
open Navier.Semantics.BinaryEncoding
open Navier.Semantics.NearestRounding

namespace Navier.SourceProofs.Arithmetic.Encoding

def Outcome (lattice : BinaryLattice) (sign : Sign) (index : Nat) :
    core.result.Result BinaryWord EncodingError → Prop
  | .Err .Scale => False
  | .Err .Significand => 2 * (format lattice.format).hidden < index
  | .Err .Unnormalized => index ≤ 2 * (format lattice.format).hidden ∧
      lattice.scale.val ≠ 0 ∧ index < (format lattice.format).hidden
  | .Ok word => ∃ significand : Std.U64, significand.val = index ∧
      PointValid ⟨lattice, significand⟩ ∧ Encoded ⟨lattice, significand⟩ sign word

private theorem magnitude_limit (source : BinaryFormat) : 2 * (format source).hidden < radix := by
  cases source <;> norm_num [format, Format.hidden, Format.fractionBits, radix]

private theorem finish_spec {N : Std.Usize} (lattice : BinaryLattice) (sign : Sign)
    (rounded : reference.Register N) (index : Std.Usize)
    (valid : LatticeValid lattice) (width : 0 < N.val) (finished : ¬index < N)
    (small : denote rounded = value rounded.limbs.val 1) :
    BinaryLattice.round_loop.body lattice sign rounded index ⦃ returned =>
      match returned with
      | .done result => Outcome lattice sign (denote rounded) result
      | .cont _ => False ⦄ := by
  obtain ⟨word, read, read_value⟩ := spec_imp_exists
    (Array.index_usize_spec rounded.limbs 0#usize (by simpa using width))
  have exact_word : denote rounded = word.val := by
    rw [small, value_succ, value_zero, pow_zero, Nat.mul_one, Nat.zero_add]
    have inside : 0 < rounded.limbs.val.length := by simpa using width
    rw [getElem!_pos rounded.limbs.val 0 inside]
    simpa using (congrArg UScalar.val read_value).symm
  unfold BinaryLattice.round_loop.body
  rw [if_neg finished, read, bind_tc_ok, point_spec, bind_tc_ok]
  by_cases large : 2 * (format lattice.format).hidden < word.val
  · simp only [if_pos large, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok, Outcome]
    simpa only [exact_word] using large
  · rw [if_neg large]
    by_cases low : lattice.scale.val ≠ 0 ∧ word.val < (format lattice.format).hidden
    · simp only [if_pos low, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, spec_ok, Outcome]
      rw [exact_word]
      exact ⟨by omega, low⟩
    · have point_valid : PointValid ⟨lattice, word⟩ := by
        change Valid (format lattice.format) lattice.scale.val word.val
        exact ⟨valid, by omega, by omega⟩
      obtain ⟨encoded, actual, specification⟩ := encode_spec ⟨lattice, word⟩ sign point_valid
      simp only [if_neg low, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        actual, spec_ok, Outcome]
      exact ⟨word, exact_word.symm, point_valid, specification⟩

theorem round_loop_spec {N : Std.Usize} (lattice : BinaryLattice) (sign : Sign)
    (rounded : reference.Register N) (valid : LatticeValid lattice) (width : 0 < N.val) :
    BinaryLattice.round_loop lattice sign rounded 1#usize ⦃ result =>
      Outcome lattice sign (denote rounded) result ⦄ := by
  unfold BinaryLattice.round_loop
  apply loop.spec_decr_nat
    (measure := fun index : Std.Usize => N.val - index.val)
    (inv := fun index => 1 ≤ index.val ∧ index.val ≤ N.val ∧
      value rounded.limbs.val index.val = value rounded.limbs.val 1)
    (post := fun result => Outcome lattice sign (denote rounded) result)
    (body := fun index => BinaryLattice.round_loop.body lattice sign rounded index)
    (x := 1#usize)
  · intro index invariant
    obtain ⟨positive, bound, prefix_value⟩ := invariant
    by_cases inside : index < N
    · have within : index.val < N.val := by simpa using inside
      obtain ⟨word, read, read_value⟩ := spec_imp_exists
        (Array.index_usize_spec rounded.limbs index (by simpa using within))
      have digit : rounded.limbs.val[index.val]!.val = word.val := by
        have h : index.val < rounded.limbs.val.length := by simpa using within
        simp only [getElem!_pos rounded.limbs.val index.val h, read_value]
      unfold BinaryLattice.round_loop.body
      rw [if_pos inside, read, bind_tc_ok]
      by_cases zero : word = 0#u64
      · obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have count : next.val = index.val + 1 := by scalar_tac
        simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          advanced, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        rw [count, value_succ, digit, zero]
        simpa using prefix_value
      · have flag : (word != 0#u64) = true := by simp [zero]
        simp only [flag, ↓reduceIte, spec_ok, Outcome]
        have digit_positive : 0 < word.val := by scalar_tac
        have prefix_bound : value rounded.limbs.val (index.val + 1) ≤ denote rounded := by
          rw [← value_mod_prefix _ N.val (index.val + 1) (by omega)]
          exact Nat.mod_le _ _
        have weight : radix ≤ radix ^ index.val := by
          simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ radix) positive
        rw [value_succ, digit] at prefix_bound
        have limit := magnitude_limit lattice.format
        nlinarith
    · have final : index.val = N.val := by scalar_tac
      have small : denote rounded = value rounded.limbs.val 1 := by
        simpa only [final, denote] using prefix_value
      obtain ⟨returned, actual, post⟩ := spec_imp_exists
        (finish_spec lattice sign rounded index valid width inside small)
      rw [actual]
      simp only [spec_ok]
      cases returned with
      | done result => exact post
      | cont _ => exact False.elim post
  · exact ⟨by simp, by change 1 ≤ N.val; omega, rfl⟩

theorem round_spec {N : Std.Usize} (lattice : BinaryLattice) (sign : Sign)
    (numerator : reference.Register N) (denominator : reference.NonZeroRegister N)
    (valid : LatticeValid lattice) (positive : 0 < denote denominator) :
    ∃ result index, BinaryLattice.round lattice sign numerator denominator = ok result ∧
      NearestEven (denote numerator) (denote denominator) index ∧ Outcome lattice sign index result := by
  have width : 0 < N.val := by
    have bounded := denote_bound denominator
    by_contra empty
    have zero : N.val = 0 := by omega
    rw [zero, pow_zero] at bounded
    omega
  obtain ⟨rounded, actual, nearest⟩ := div_round_ties_even_exact numerator denominator positive
  obtain ⟨result, scanned, outcome⟩ := spec_imp_exists (round_loop_spec lattice sign rounded valid width)
  exact ⟨result, denote rounded, by simp [BinaryLattice.round, actual, scanned], nearest, outcome⟩

theorem round_finite_error {N : Std.Usize} (lattice : BinaryLattice) (sign : Sign)
    (numerator : reference.Register N) (denominator : reference.NonZeroRegister N)
    (word : BinaryWord) (output : Nat) (valid : LatticeValid lattice)
    (positive : 0 < denote denominator)
    (actual : BinaryLattice.round lattice sign numerator denominator = ok (.Ok word))
    (finite : decode (format lattice.format)
      (wordBits word % (format lattice.format).signBit) = some output) :
    2 * Nat.dist (denote numerator * 2 ^ lattice.scale.val) (output * denote denominator) ≤
      denote denominator * 2 ^ lattice.scale.val := by
  obtain ⟨result, index, returned, rounded, outcome⟩ := round_spec lattice sign
    numerator denominator valid positive
  rw [actual] at returned
  have same := Result.ok.inj returned
  subst result
  obtain ⟨significand, exact_index, point_valid, encoded⟩ := outcome
  have magnitude := encoded_magnitude ⟨lattice, significand⟩ sign word point_valid encoded
  dsimp only at magnitude
  rw [magnitude] at finite
  apply lattice_error point_valid finite
  simpa only [exact_index] using rounded

end Navier.SourceProofs.Arithmetic.Encoding

/-- info: 'Navier.SourceProofs.Arithmetic.Encoding.round_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Encoding.round_loop_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Encoding.round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Encoding.round_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Encoding.round_finite_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Encoding.round_finite_error
