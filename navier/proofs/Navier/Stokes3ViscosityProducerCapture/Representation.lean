import Navier.Stokes3ViscosityProducerCapture.Funs
import Mathlib.Tactic

/-! Little-endian values of the actual emitted register representation. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false

abbrev Words := Array U64 160#usize
abbrev Rational := NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.CertificateRational
abbrev Exact := NavierStokes3ViscosityProducerCapture.cartesian.stokes3.stress.patch.initial_pressure.rational.ExactRational3

abbrev radix : ℕ := 2 ^ 64

def value (words : List U64) : ℕ → ℕ
  | 0 => 0
  | n + 1 => value words n + words[n]!.val * radix ^ n

def wordsValue {N : Usize} (words : Array U64 N) : ℕ := value words.val N.val

def limb {N : Usize} (words : Array U64 N) (i : Fin N.val) : U64 :=
  words.val[i.val]'(by rw [words.length_eq]; exact i.isLt)

def ZeroSuffix {N : Usize} (words : Array U64 N) (start : ℕ) : Prop :=
  ∀ i : Fin N.val, start ≤ i.val → limb words i = 0#u64

def numerator (r : Rational) : ℕ := wordsValue r.numerator.limbs
def denominator (r : Rational) : ℕ := wordsValue r.denominator.limbs
def Valid (r : Rational) : Prop := 0 < denominator r

def rationalValue (r : Rational) : ℚ :=
  (if r.negative then -1 else 1) * (numerator r : ℚ) / (denominator r : ℚ)

theorem value_zero (words : List U64) : value words 0 = 0 := rfl

theorem value_succ (words : List U64) (n : ℕ) :
    value words (n + 1) = value words n + words[n]!.val * radix ^ n := rfl

theorem limb_read {N : Usize} (words : Array U64 N) (i : Usize) (inside : i.val < N.val) :
    Array.index_usize words i = ok (limb words ⟨i.val, inside⟩) := by
  obtain ⟨out, call, same⟩ := spec_imp_exists
    (Array.index_usize_spec words i (by simpa using inside))
  have exact_word : out = limb words ⟨i.val, inside⟩ := same
  simpa only [exact_word] using call

theorem value_array_succ {N : Usize} (words : Array U64 N) (i : Fin N.val) :
    value words.val (i.val + 1) = value words.val i.val + (limb words i).val * radix ^ i.val := by
  have inside : i.val < words.val.length := by rw [words.length_eq]; exact i.isLt
  simp only [value_succ, getElem!_pos words.val i.val inside, limb]

end Navier.Stokes3ViscosityProducerCapture
