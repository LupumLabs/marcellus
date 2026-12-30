import Navier.WideCapture.RowError

/-! The returned Wide square sum on all three paths in jumps::squares. -/

namespace Navier.WideCapture

open Aeneas Aeneas.Std Result WP NavierWideCapture
open Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent fraction magnitude)
open Navier.ExactRoundCapture (signedBy)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture.Stage (NormalDigits)

namespace Row

/-- For finite samples equality of faces includes opposite signed zeros.
Only equal rows can bypass recomputation on a zero hardware result. -/
def Identical (xs : List Jump) := ∀ j ∈ xs, j.delta = 0

private theorem Identical.zero {xs : List Jump} (h : Identical xs) :
    exact .squares xs = 0 := by
  induction xs with
  | nil => rfl
  | cons j tail ih =>
    change j.delta^2 + exact .squares tail = 0
    rw [h j (by simp), ih (fun k hk => h k (by simp [hk]))]
    norm_num

open Classical

def squares (xs : List Jump) (word : U64) (buf : Storage) : Result (U64 × I32) := do
  let accept ← NavierExactRoundCapture.rounding.ordinary_square_row word
  if accept then normalize.split word 0#i64
  else if magnitude word = 0 ∧ Identical xs then
    let power ← normalize.POWER_OF_ZERO
    ok (0#u64, power)
  else reduce .squares xs buf

/-- The hardware trace is needed only for an accepted ordinary row.
A rejected result, even infinity, imposes no arithmetic hypothesis. -/
theorem squares_spec (xs : List Jump) (word : U64) (buf : Storage) (count : xs.length ≤ 2^60)
    (budget : ℝ) (hardware : Ordinary word → Scan 0 xs (realValue word) budget) :
    squares xs word buf ⦃ p => NormalDigits p.1 p.2 ∧ 0 ≤ realValue p.1 * 2^p.2.val ∧
      |realValue p.1 * 2^p.2.val - exact .squares xs| ≤
        if Ordinary word then budget + realValue word / 2^53 else |exact .squares xs| / 2^53 ⦄ := by
  obtain ⟨yes, test, choice⟩ := spec_imp_exists (ordinary word)
  rw [squares, test, bind_tc_ok]
  by_cases accept : Ordinary word
  · obtain ⟨p, run, norm, _, eq⟩ := spec_imp_exists (from_word word accept.range.1)
    rw [if_pos (choice.mpr accept), run, spec_ok, eq, if_pos accept]
    have pos := Navier.ExactRoundCapture.spacing_pos 0
    exact ⟨norm, (show 0 ≤ 2^113 * Navier.ExactRoundCapture.spacing 0 by positivity).trans
      accept.range.2, ordinary_error count accept (hardware accept)⟩
  rw [if_neg (mt choice.mp accept)]
  split
  next identical =>
    have zero : realValue 0#u64 = 0 := by
      rw [Navier.ExactRoundCapture.value_eq, show magnitude 0#u64 = 0 by decide]
      simp [signedBy]
    rw [zero_power, bind_tc_ok, spec_ok]
    exact ⟨Or.inl ⟨by decide, by decide⟩, by simp [identical.2.zero, zero]⟩
  next =>
    obtain ⟨p, run, spec⟩ := spec_imp_exists (reduce_spec .squares xs buf count)
    rw [run, spec_ok]
    have nonneg : 0 ≤ exact .squares xs := by
      apply List.sum_nonneg
      intro t ht
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      exact sq_nonneg _
    have bound := spec.error
    rw [abs_of_nonneg nonneg] at bound
    exact ⟨spec.normal, by linarith [(abs_le.mp bound).1], spec.error⟩

end Row

/-- info: 'Navier.WideCapture.Row.squares_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Row.squares_spec

end
end Navier.WideCapture
