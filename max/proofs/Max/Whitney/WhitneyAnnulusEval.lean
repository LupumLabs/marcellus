import Max.Generated.WhitneyAnnulusSource
import Max.Arithmetic.CheckedRefinementVerdictEncoding
import Max.Arithmetic.CheckedRefinementWords

/-!
# Closed replay of extracted Whitney loops

Use `open scoped Max.WhitneyAnnulusEval` before `cbv` to evaluate closed
captured programs. Lean reduces `Aeneas.Std.loop` using its equation theorem
and follows the selected branch. Checked portable index construction keeps
small, valid words computable without assigning a platform pointer width.
-/

namespace Max.WhitneyAnnulusEval

open Aeneas Aeneas.Std Result

set_option autoImplicit false
universe u

/-- Evaluate words that fit both pointer widths without opening the platform
constant. Other inputs retain the original bounds check and overflow result. -/
def portableIndex (n : Nat) : Result Usize :=
  if small : n ≤ UScalar.cMax .Usize then ok (Usize.ofNat n small)
  else Result.ofOption (UScalar.tryMkOpt .Usize n) .integerOverflow

theorem tryMkUsize_eq (n : Nat) : UScalar.tryMk .Usize n = portableIndex n := by
  by_cases small : n ≤ UScalar.cMax .Usize
  · have fits : n < 2 ^ System.Platform.numBits := UScalar.bound_suffices .Usize n small
    simp [portableIndex, small, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, fits,
      Result.ofOption]
  · simp [portableIndex, small, UScalar.tryMk]

/-- Append using the common pointer bound when it suffices. -/
private def portablePush {α : Type u} (v : alloc.vec.Vec α) (x : α) : Result (alloc.vec.Vec α) :=
  if small : v.val.length + 1 ≤ UScalar.cMax .Usize then
    ok ⟨v.val ++ [x], by simpa using CheckedRefinementVerdict.pointerBound _ small⟩
  else if fits : v.val.length + 1 ≤ Usize.max then
    ok ⟨v.val ++ [x], by simpa using fits⟩
  else fail .maximumSizeExceeded

theorem push_eq {α : Type u} (v : alloc.vec.Vec α) (x : α) :
    alloc.vec.Vec.push v x = portablePush v x := by
  have append (fits : v.val.length + 1 ≤ Usize.max) :
      alloc.vec.Vec.push v x = ok ⟨v.val ++ [x], by simpa using fits⟩ := by
    obtain ⟨out, run, values⟩ := WP.spec_imp_exists (alloc.vec.Vec.push_spec v x (by omega))
    rw [run]
    exact congrArg Result.ok (Subtype.ext values)
  unfold portablePush
  split
  · rename_i small
    exact append (CheckedRefinementVerdict.pointerBound _ small)
  · split
    · rename_i fits
      exact append fits
    · rename_i tooLarge
      have h32 : ¬v.val.length + 1 ≤ U32.max := fun h =>
        tooLarge (CheckedRefinementVerdict.pointerBound _ (h.trans (by rw [U32.max_eq, UScalar.cMax_Usize_eq])))
      simp [alloc.vec.Vec.push, h32, tooLarge]

private def gcdValue (a b : I128) : ℤ := Nat.gcd a.val.natAbs b.val.natAbs

private theorem gcdBound (a b : I128) (h : 0 ≤ a.val ∧ 0 ≤ b.val) :
    IScalar.cMin .I128 ≤ gcdValue a b ∧ gcdValue a b ≤ IScalar.cMax .I128 := by
  obtain ⟨g, _, value⟩ := CheckedRefinementWords.gcd_spec (b.val.natAbs + 1) a b (Nat.lt_succ_self _) h.1 h.2
  change g.val = gcdValue a b at value
  rw [← value]
  exact g.hrBounds

private def nonnegativeGcd (a b : I128) : Result I128 :=
  if h : 0 ≤ a.val ∧ 0 ≤ b.val then ok (I128.ofInt (gcdValue a b) (gcdBound a b h))
  else MaxEllipsoidCurlSource.ellipsoid_curl.kernel.gcd a b

/-- The captured Euclidean loops have the same body. Use the proved gcd value on nonnegative words. -/
theorem gcd_eq (a b : I128) :
    MaxWhitneyAnnulusSource.ellipsoid_curl.kernel.gcd_loop a b = nonnegativeGcd a b := by
  change MaxEllipsoidCurlSource.ellipsoid_curl.kernel.gcd a b = nonnegativeGcd a b
  by_cases h : 0 ≤ a.val ∧ 0 ≤ b.val
  · rw [nonnegativeGcd, dif_pos h]
    obtain ⟨g, run, value⟩ := CheckedRefinementWords.gcd_spec (b.val.natAbs + 1) a b (Nat.lt_succ_self _) h.1 h.2
    rw [run]
    congr 1
    apply IScalar.eq_of_val_eq
    simp [value, gcdValue]
  · simp [nonnegativeGcd, h]

attribute [scoped cbv_eval] tryMkUsize_eq push_eq gcd_eq EllipsoidCurlVerifiedChecks.div_replay

section Controls

open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxEllipsoidCurlSource.patch_curl.chain.kernel

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private def gram : Slice Rational :=
  ⟨[⟨3#i128, 2#i128⟩, ⟨1#i128, 3#i128⟩, ⟨1#i128, 3#i128⟩, ⟨5#i128, 2#i128⟩],
    by scalar_tac⟩

private def field : Slice Rational :=
  ⟨[⟨2#i128, 3#i128⟩, ⟨(-1)#i128, 2#i128⟩], by scalar_tac⟩

/-- The complete original outer and inner loops accumulate the signed
quadratic form and its nonzero initial value. -/
theorem nested_energy_replay : energy_from ⟨1#i128, 4#i128⟩ gram field =
    ok (some ⟨95#i128, 72#i128⟩) := by
  cbv

/-- An invalid strided address keeps the original interpreter error. -/
theorem address_error_replay : checked_dot gram 4#usize 1#usize field =
    fail .arrayOutOfBounds := by
  cbv

end Controls

end Max.WhitneyAnnulusEval
