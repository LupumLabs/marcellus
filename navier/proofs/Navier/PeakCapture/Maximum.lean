import Navier.PeakCapture.Funs
import Navier.ExactRoundCapture.Correct

/-! The shared maximum in the diagnostic, projection bookkeeping and checkpoint reader. -/

namespace Navier.PeakCapture

open Aeneas Aeneas.Std Result WP NavierPeakCapture
open Navier.ExactRoundCapture (raw finite_iff)
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open ControlFlow
open Navier.SourceProofs.Arithmetic.FiniteDecoding (unsigned unsigned_value)

/-- Exact maximum of the sign-cleared words, before capping NaNs. -/
structure Largest (xs : List U64) (n : ℕ) : Prop where
  upper : ∀ x ∈ xs, raw x ≤ n
  tight : n = 0 ∨ ∃ x ∈ xs, raw x = n

theorem Largest.append {xs : List U64} {n : ℕ} (before : Largest xs n) (x : U64) :
    Largest (xs ++ [x]) (max n (raw x)) := by
  constructor
  · intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact le_max_of_le_left (before.upper y hy)
    · exact le_max_right _ _
  · rcases le_total n (raw x) with le | le
    · exact Or.inr ⟨x, by simp, (max_eq_right le).symm⟩
    · rw [max_eq_left le]
      exact before.tight.imp_right fun ⟨y, hy, eq⟩ => ⟨y, List.mem_append_left _ hy, eq⟩

def bits := BuiltinFn U64 U64
def cp : core.marker.Copy U64 := ⟨{ clone := ok }⟩

/-- The word model uses the identity for `f64::to_bits`. -/
def run (xs : Slice U64) := peak.magnitude cp bits xs ok

private theorem scan (xs : Slice U64) :
    peak.magnitude_loop bits ⟨xs, 0⟩ ok 0#u64 ⦃ y => Largest xs.val y.val ⦄ := by
  unfold peak.magnitude_loop
  apply loop.spec_decr_nat
    (measure := fun state : core.slice.iter.Iter U64 × U64 => xs.val.length - state.1.i)
    (inv := fun state => state.1.slice = xs ∧ state.1.i ≤ xs.val.length ∧
      Largest (xs.val.take state.1.i) state.2.val)
  · rintro ⟨⟨slice, i⟩, acc⟩ ⟨same, bound, best⟩
    dsimp only at same bound best ⊢
    simp only [same]
    by_cases active : i < xs.val.length
    · have live : i < xs.len.val := active
      simp! only [peak.magnitude_loop.body, core.slice.iter.IteratorSliceIter.next,
        dif_pos live, bits, BuiltinFn, bind_tc_ok, lift, core.cmp.max, core.cmp.OrdU64,
        liftFun2, spec_ok, core.cmp.impls.OrdU64.max_val]
      refine ⟨⟨trivial, active, ?_⟩, by omega⟩
      rw [List.take_succ_eq_append_getElem active]
      change Largest _ (max acc.val (unsigned xs.val[i]).val)
      rw [unsigned_value]
      exact best.append xs.val[i]
    · have done : ¬i < xs.len.val := active
      simp! only [peak.magnitude_loop.body, core.slice.iter.IteratorSliceIter.next,
        dif_neg done, bind_tc_ok, spec_ok]
      rwa [List.take_of_length_le (by omega)] at best
  · exact ⟨rfl, Nat.zero_le _, ⟨fun x hx => by simp at hx, Or.inl rfl⟩⟩

abbrev infinity := Semantics.BinaryEncoding.Format.binary64.infinity

def Capped (xs : List U64) (y : U64) : Prop :=
  ∃ n, Largest xs n ∧ y.val = min n infinity

theorem run_spec (xs : Slice U64) : run xs ⦃ y => Capped xs.val y ⦄ := by
  obtain ⟨p, call, best⟩ := spec_imp_exists (scan xs)
  obtain ⟨_, stop, rfl⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_U64.spec p 9218868437227405312#u64)
  simp only [run, peak.magnitude, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok, call, stop, spec_ok]
  exact ⟨_, best, core.cmp.impls.OrdU64.min_val _ _⟩

variable {xs : List U64} {y : U64}

theorem Capped.bits (h : Capped xs y) : y.val ≤ infinity ∧ raw y = y.val := by
  obtain ⟨_, _, cap⟩ := h
  have bound : y.val ≤ infinity := cap.trans_le (min_le_right _ _)
  exact ⟨bound, Nat.mod_eq_of_lt (lt_of_le_of_lt bound (by decide))⟩

theorem Capped.finite (h : Capped xs y) :
    exponent y < 2047 ↔ ∀ x ∈ xs, exponent x < 2047 := by
  rw [finite_iff, h.bits.2]
  obtain ⟨n, best, cap⟩ := h
  change y.val < infinity ↔ _
  rw [cap, min_lt_iff, or_iff_left (lt_irrefl _)]
  constructor
  · exact fun lt x hx => (finite_iff x).mpr ((best.upper x hx).trans_lt lt)
  · intro all
    rcases best.tight with rfl | ⟨x, hx, rfl⟩
    · decide
    · exact (finite_iff x).mp (all x hx)

theorem Capped.nonfinite (h : Capped xs y) {x : U64} (mem : x ∈ xs)
    (bad : ¬ exponent x < 2047) : y = 9218868437227405312#u64 := by
  have notSmall : ¬ exponent y < 2047 := fun f => bad (h.finite.mp f x mem)
  rw [finite_iff, h.bits.2] at notSmall
  exact UScalar.eq_of_val_eq (le_antisymm h.bits.1 (le_of_not_gt notSmall))

theorem Capped.largest (h : Capped xs y) (finite : exponent y < 2047) :
    Largest xs y.val := by
  rw [finite_iff, h.bits.2] at finite
  obtain ⟨n, best, cap⟩ := h
  rw [cap, min_eq_left (show n ≤ infinity by
    rw [cap] at finite
    change min n infinity < infinity at finite
    omega)]
  exact best

open Navier.SourceProofs.Arithmetic.FiniteDecoding (decoded_word)
open Navier.ExactRoundCapture (value_eq signedBy spacing spacing_pos)
open Navier.SourceProofs.Word (magnitude)

private theorem absolute (x : U64) :
    |realValue x| = (magnitude x : ℝ) * spacing 0 := by
  have nonneg := mul_nonneg (Nat.cast_nonneg (α := ℝ) (magnitude x)) (spacing_pos 0).le
  rw [value_eq, signedBy]
  split <;> simp only [abs_neg, abs_of_nonneg nonneg]

private theorem monotone {a b : U64} (fa : exponent a < 2047) (fb : exponent b < 2047)
    (order : raw a ≤ raw b) : |realValue a| ≤ |realValue b| := by
  rw [absolute, absolute]
  apply mul_le_mul_of_nonneg_right _ (spacing_pos 0).le
  apply Nat.cast_le.mpr
  rcases order.eq_or_lt with same | lt
  · have left := decoded_word a fa
    rw [show a.val % 2^63 = b.val % 2^63 from same, decoded_word b fb] at left
    exact (Option.some.inj left).ge
  · exact (Semantics.BinaryEncoding.decode_strict_mono
      (decoded_word a fa) (decoded_word b fb) lt).le

theorem Capped.nonnegative (h : Capped xs y) : 0 ≤ realValue y := by
  have sign : y.val / 2^63 = 0 :=
    Nat.div_eq_of_lt (lt_of_le_of_lt h.bits.1 (by decide))
  rw [value_eq, signedBy, ExactSumCapture.negative, sign, if_neg (by decide)]
  exact mul_nonneg (Nat.cast_nonneg _) (spacing_pos 0).le

theorem Capped.upper (h : Capped xs y) (finite : exponent y < 2047) (x : U64) (mem : x ∈ xs) :
    |realValue x| ≤ realValue y := by
  have order := (h.largest finite).upper x mem
  exact (monotone (h.finite.mp finite x mem) finite (order.trans_eq h.bits.2.symm)).trans_eq
    (abs_of_nonneg h.nonnegative)

/-- Zero is the maximum on the empty input. On a nonempty input
the word is the exact absolute value of at least one sample. -/
theorem Capped.tight (h : Capped xs y) (finite : exponent y < 2047) :
    realValue y = 0 ∨ ∃ x ∈ xs, realValue y = |realValue x| := by
  rcases (h.largest finite).tight with zero | ⟨x, mem, eq⟩
  · left
    have z : y = 0#u64 := UScalar.eq_of_val_eq zero
    rw [z, value_eq, show magnitude 0#u64 = 0 by decide]
    simp [signedBy]
  · right
    have le := monotone finite (h.finite.mp finite x mem) (h.bits.2.trans eq.symm).le
    exact ⟨x, mem, le_antisymm ((le_abs_self _).trans le) (h.upper finite x mem)⟩

theorem Capped.le_iff (h : Capped xs y) (finite : exponent y < 2047) {b : ℝ} (hb : 0 ≤ b) :
    realValue y ≤ b ↔ ∀ x ∈ xs, |realValue x| ≤ b := by
  constructor
  · exact fun le x mem => (h.upper finite x mem).trans le
  · intro all
    rcases h.tight finite with z | ⟨x, mem, eq⟩
    · exact z.trans_le hb
    · exact eq.trans_le (all x mem)

/-- info: 'Navier.PeakCapture.run_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_spec

/-- info: 'Navier.PeakCapture.Capped.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Capped.finite

/-- info: 'Navier.PeakCapture.Capped.nonfinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Capped.nonfinite

/-- info: 'Navier.PeakCapture.Capped.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Capped.upper

/-- info: 'Navier.PeakCapture.Capped.le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Capped.le_iff

end
end Navier.PeakCapture
