import Navier.Channel3AccuracySource.Funs
import Navier.Word
import Navier.Semantics.BinaryEncoding
import Navier.Channel3.Certificate.SourceTemporal

/-! Exact stored-word meaning of the original channel accuracy rows.
The live binary64 representation remains the existing external contact. -/

open Aeneas Aeneas.Std Result Finset

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

namespace Navier.Channel3.Certificate.SourceRows

open Navier.SourceProofs
open NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows

/-- This proposition excludes infinities and NaNs; capture itself does not test it. -/
def FiniteWord (word : U64) : Prop := Word.exponent word < 2047

/-- Signed exact rational value, in the accepted minimum-subnormal units.
Its binary64 interpretation is asserted only under `FiniteWord`. -/
def wordQ (word : U64) : ℚ :=
  ((if word.val / 2 ^ 63 = 0 then (Word.magnitude word : ℤ)
    else -(Word.magnitude word : ℤ)) : ℚ) / 2 ^ 1074

theorem finite_decode (word : U64) (finite : FiniteWord word) :
    Navier.Semantics.BinaryEncoding.decode .binary64 (word.val % 2 ^ 63) =
      some (Word.magnitude word) := by
  have exponent : (word.val % 2 ^ 63) / 2 ^ 52 = Word.exponent word := by
    unfold Word.exponent
    have split : (2 : Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 := by rw [← pow_add]
    rw [split, Nat.mod_mul_right_div_self]
  have fraction : (word.val % 2 ^ 63) % 2 ^ 52 = Word.fraction word :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 52 ≤ 63))
  have bounded : word.val % 2 ^ 63 < Navier.Semantics.BinaryEncoding.Format.infinity .binary64 := by
    change word.val % 2 ^ 63 < 2047 * 2 ^ 52
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 52)).mp (exponent ▸ finite)
  unfold Navier.Semantics.BinaryEncoding.decode
  rw [if_pos bounded]
  change some (if (word.val % 2 ^ 63) / 2 ^ 52 = 0 then (word.val % 2 ^ 63) % 2 ^ 52
    else (2 ^ 52 + (word.val % 2 ^ 63) % 2 ^ 52) * 2 ^ ((word.val % 2 ^ 63) / 2 ^ 52 - 1)) = _
  rw [exponent, fraction]
  rfl

theorem wordQ_zero : wordQ 0#u64 = 0 := by
  norm_num [wordQ, Word.magnitude, Word.exponent, Word.fraction]

theorem wordQ_negative_zero : wordQ 9223372036854775808#u64 = 0 := by
  norm_num [wordQ, Word.magnitude, Word.exponent, Word.fraction]

theorem wordQ_one : wordQ ONE = 1 := by
  norm_num [wordQ, ONE, Word.magnitude, Word.exponent, Word.fraction]

def arrayAt {α : Type} {n : Usize} (values : Array α n) (i : Fin n.val) : α :=
  values.val[i.val]'(by simpa only [Array.length_eq] using i.isLt)

def termQ (term : QuarticTerm3) : ℚ :=
  (term.coefficient.val : ℚ) * ∏ i : Fin 4, wordQ (arrayAt term.factors i)

def rowQ (terms : Array QuarticTerm3 46#usize) : ℚ :=
  ∑ i : Fin 46, termQ (arrayAt terms i)

theorem termQ_zero : termQ QuarticTerm3.ZERO = 0 := by
  simp [termQ, QuarticTerm3.ZERO]

/-- Integer safety needed by assembly, without any geometry or residual premise. -/
structure Ready (words : RowWords3) : Prop where
  component : words.component.val < 3
  walls : ∀ side : Fin 2, 0 ≤ (arrayAt words.walls side).val ∧ (arrayAt words.walls side).val ≤ 2

def slot (direction : Fin 3) (side : Fin 2) : Fin 6 :=
  ⟨2 * direction.val + side.val, by have := direction.isLt; have := side.isLt; omega⟩

/-- Four times the centered flux, expanded from the original velocity words. -/
def fourFluxQ : FluxWords3 → ℚ
  | .Interior values =>
    (wordQ (arrayAt values (0 : Fin 4)) + wordQ (arrayAt values (1 : Fin 4))) *
      (wordQ (arrayAt values (2 : Fin 4)) + wordQ (arrayAt values (3 : Fin 4)))
  | .Cut value => wordQ value ^ 2
  | .Closed => 0

def convection4Q (words : RowWords3) : ℚ :=
  ∑ direction : Fin 3, wordQ (arrayAt words.inverse direction) *
    (fourFluxQ (arrayAt words.flux (slot direction 1)) -
      fourFluxQ (arrayAt words.flux (slot direction 0)))

def viscousBoundaryQ (words : RowWords3) (direction : Fin 3) (side : Fin 2) : ℚ :=
  match arrayAt words.neighbors (slot direction side) with
  | some neighbor => wordQ words.selected - wordQ neighbor
  | none => if direction.val = 1 then (arrayAt words.walls side).val * wordQ words.selected else 0

def viscousQ (words : RowWords3) : ℚ :=
  ∑ direction : Fin 3, wordQ (arrayAt words.rates direction) *
    (viscousBoundaryQ words direction 0 + viscousBoundaryQ words direction 1)

/-- The explicit original numerator, transport, viscosity, gradient and force
sum. Its relation to the finite CFD equation is a separate theorem. -/
def polynomialQ (words : RowWords3)
    (m : NavierChannel3AccuracySource.cartesian.channel3.ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m)))
    (component : words.component.val < 3) : ℚ :=
  let scale : ℚ := (SourceTemporal.descriptor m).scale.val
  let dt := wordQ words.timestep
  4 * (SourceTemporal.entry m stage 0).val * wordQ words.first +
    4 * (SourceTemporal.entry m stage 1).val * wordQ words.second -
    4 * (SourceTemporal.source m stage).val * wordQ words.old +
    scale * dt * convection4Q words + 4 * scale * dt * viscousQ words +
    4 * scale * dt * wordQ (arrayAt words.inverse ⟨words.component.val, component⟩) *
      (wordQ (arrayAt words.pressure (1 : Fin 2)) - wordQ (arrayAt words.pressure (0 : Fin 2))) -
    4 * scale * dt * wordQ words.force

end Navier.Channel3.Certificate.SourceRows
