import Navier.FreeSurfaceResponseCurl.Source.SharedArithmetic

/-! Exact reading of a shifted integer register, with a checked high-limb spill. -/

open Aeneas Aeneas.Std Result WP NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source.ShiftArithmetic

open Navier.SourceProofs.Inventory
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open SharedArithmetic
open free_surface.response.residual.arithmetic
open free_surface.response.vorticity

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private theorem update_empty_limb {N : Usize} (words : Array U64 N) (index : Usize)
    (replacement : U64) (count : ℕ) (inside : index.val < count) (bounded : count ≤ N.val)
    (empty : words.val[index.val]!.val = 0) :
    value (words.set index replacement).val count =
      value words.val count + replacement.val * radix ^ index.val := by
  induction count with
  | zero => omega
  | succ count ih =>
    by_cases last : index.val = count
    · have width : index.val < N.val := by omega
      rw [← last, value_set_next _ _ _ width, value_succ, empty, zero_mul, add_zero]
    · have prior : index.val < count := by omega
      have other : index.val ≠ count := by omega
      have unchanged : (words.set index replacement).val[count]! = words.val[count]! := by
        simpa only [Array.getElem!_Nat_eq] using
          Array.getElem!_Nat_set_ne words index count replacement other
      rw [value_succ, value_succ, unchanged, ih prior (by omega)]
      ac_rfl

private theorem add_mod_digit (magnitude index : ℕ) :
    magnitude % radix ^ index + (magnitude / radix ^ index % radix) * radix ^ index =
      magnitude % radix ^ (index + 1) := by
  rw [pow_succ]
  simpa only [Nat.mul_comm, Nat.add_comm] using
    (Nat.mod_mul (a := radix ^ index) (b := radix) (x := magnitude)).symm

private theorem first_limb_zero (magnitude shift : ℕ) :
    magnitude * 2 ^ shift % radix ^ (shift / 64) = 0 := by
  have divisor : radix ^ (shift / 64) ∣ (2 : ℕ) ^ shift := by
    change (2 ^ 64) ^ (shift / 64) ∣ _
    rw [← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right divisor magnitude)

private theorem last_limb_fits (magnitude width shift : ℕ)
    (bounded : magnitude < radix ^ width) :
    magnitude * 2 ^ shift < radix ^ (shift / 64 + width + 1) := by
  have shiftBound : shift ≤ 64 * (shift / 64 + 1) := by omega
  calc
    _ < radix ^ width * 2 ^ shift := Nat.mul_lt_mul_of_pos_right bounded (Nat.two_pow_pos _)
    _ ≤ radix ^ width * radix ^ (shift / 64 + 1) := by
      refine Nat.mul_le_mul_left _ ?_
      change _ ≤ (2 ^ 64) ^ (shift / 64 + 1)
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) shiftBound
    _ = _ := by rw [← pow_add, show width + (shift / 64 + 1) = shift / 64 + width + 1 by omega]

private theorem zero_spill (spill digit : U64) (clear : (spill ||| digit).val = 0) :
    spill.val = 0 ∧ digit.val = 0 := by
  rw [UScalar.val_or] at clear
  have left : spill.val ≤ spill.val ||| digit.val := Nat.left_le_or
  have right : digit.val ≤ spill.val ||| digit.val := Nat.right_le_or
  omega

private theorem shifted_loop_spec {L O : Usize} (input : Integer L) (shift first last : Usize)
    (firstValue : first.val = shift.val / 64) (bounded : first.val ≤ last.val) :
    kernel.shifted_loop input shift (Array.repeat O 0#u64) first last 0#u64 ⦃ returned =>
      returned.1 = input ∧ (returned.2.2.val = 0 →
        value returned.2.1.val O.val =
          natDenote input.magnitude * 2 ^ shift.val % radix ^ last.val) ⦄ := by
  let target := natDenote input.magnitude * 2 ^ shift.val
  unfold kernel.shifted_loop
  apply loop.spec_decr_nat
    (measure := fun (_, next, _) => last.val - next.val)
    (inv := fun (words, next, spill) => next.val ≤ last.val ∧
      (spill.val = 0 → value words.val O.val = target % radix ^ next.val) ∧
      ∀ j, next.val ≤ j → j < O.val → words.val[j]!.val = 0)
    (post := fun returned => returned.1 = input ∧
      (returned.2.2.val = 0 → value returned.2.1.val O.val = target % radix ^ last.val))
    (body := fun (words, next, spill) => kernel.shifted_loop.body input shift last words next spill)
    (x := (Array.repeat O 0#u64, first, 0#u64))
  · rintro ⟨words, next, spill⟩ ⟨bound, arithmetic, unused⟩
    dsimp only
    by_cases progress : next < last
    · have ahead : next.val < last.val := by scalar_tac
      obtain ⟨digit, read, digitValue⟩ := spec_imp_exists (shifted_limb_spec input.magnitude shift next)
      change digit.val = target / radix ^ next.val % radix at digitValue
      obtain ⟨following, advanced, _⟩ := spec_imp_exists
        (Usize.add_spec (x := next) (y := 1#usize) (by scalar_tac))
      have successor : following.val = next.val + 1 := by
        have right := UScalar.add_equiv next 1#usize
        rw [advanced] at right
        exact right.2.1
      by_cases inside : next < O
      · have within : next.val < O.val := by scalar_tac
        obtain ⟨updated, update, same⟩ := spec_imp_exists
          (Array.update_spec words next digit (by simpa using within))
        subst updated
        simp only [kernel.shifted_loop.body, if_pos progress, read, bind_tc_ok, if_pos inside,
          update, uncurry_apply_pair, advanced, spec_ok]
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro clear
          rw [update_empty_limb _ _ _ _ within (Nat.le_refl _) (unused _ (Nat.le_refl _) within),
            arithmetic clear, digitValue, successor, add_mod_digit]
        · intro j after width
          have kept : (words.set next digit).val[j]! = words.val[j]! := by
            simpa only [Array.getElem!_Nat_eq] using
              Array.getElem!_Nat_set_ne words next j digit (by omega)
          rw [kept]
          exact unused j (by omega) width
      · simp only [kernel.shifted_loop.body, if_pos progress, read, bind_tc_ok, if_neg inside,
          lift, uncurry_apply_pair, advanced, spec_ok]
        refine ⟨⟨by omega, ?_, fun j after width => unused j (by omega) width⟩, by omega⟩
        intro clear
        obtain ⟨oldClear, noDigit⟩ := zero_spill spill digit clear
        rw [arithmetic oldClear, successor, ← add_mod_digit, ← digitValue, noDigit, zero_mul, add_zero]
    · have finished : next.val = last.val := by scalar_tac
      simp only [kernel.shifted_loop.body, if_neg progress, spec_ok, finished] at arithmetic ⊢
      exact ⟨trivial, arithmetic⟩
  · refine ⟨bounded, ?_, ?_⟩
    · intro _
      rw [firstValue, first_limb_zero]
      exact Navier.SourceProofs.Tolerance.value_repeat_zero O.val (Nat.le_refl _)
    · intro j _ within
      change ((List.replicate O.val (0#u64 : U64))[j]!).val = 0
      rw [getElem!_pos _ _ (by simpa using within), List.getElem_replicate]
      rfl

theorem shifted_successful {L : Usize} (O : Usize) (input : Integer L) (shift : Usize)
    (output : Integer O) (actual : kernel.shifted O input shift = ok (.Ok output)) :
    intDenote output = intDenote input * (2 : ℤ) ^ shift.val := by
  obtain ⟨first, divided, dividedValue⟩ := spec_imp_exists (Usize.div_spec shift (y := 64#usize) (by decide))
  have firstValue : first.val = shift.val / 64 := by simpa using dividedValue
  unfold kernel.shifted at actual
  rw [divided, bind_tc_ok] at actual
  obtain ⟨near, added, actual⟩ := bind_success (first + L) _ _ actual
  obtain ⟨last, lastCall, actual⟩ := bind_success (near + 1#usize) _ _ actual
  have nearValue : near.val = first.val + L.val := by
    have law := UScalar.add_equiv first L
    rw [added] at law
    exact law.2.1
  have lastValue : last.val = shift.val / 64 + L.val + 1 := by
    have law := UScalar.add_equiv near 1#usize
    rw [lastCall] at law
    simpa only [nearValue, firstValue, show (1#usize : Usize).val = 1 from rfl] using law.2.1
  obtain ⟨⟨retained, limbs, spill⟩, evaluated, same, arithmetic⟩ := spec_imp_exists
    (shifted_loop_spec (O := O) input shift first last firstValue (by omega))
  rw [evaluated, bind_tc_ok] at actual
  dsimp only at same arithmetic actual
  subst retained
  change (if (spill != 0#u64) = true then ok (core.result.Result.Err () : core.result.Result (Integer O) Capacity) else do
    let r ← reference.Register.from_limbs limbs
    let signed ← Integer.signed r input.negative
    ok (core.result.Result.Ok signed)) = ok (core.result.Result.Ok output) at actual
  by_cases failed : (spill != 0#u64) = true
  · simp only [if_pos failed] at actual
    cases actual
  · rw [if_neg failed] at actual
    have clear : spill.val = 0 := by simpa using failed
    have exactMagnitude := arithmetic clear
    have fits : natDenote input.magnitude * 2 ^ shift.val < radix ^ (shift.val / 64 + L.val + 1) :=
      last_limb_fits _ _ _ (value_bound input.magnitude.limbs.val L.val)
    rw [lastValue, Nat.mod_eq_of_lt fits] at exactMagnitude
    simp only [reference.Register.from_limbs, bind_tc_ok] at actual
    let magnitude : reference.Register O := ⟨limbs⟩
    obtain ⟨returned, signed, same⟩ := bind_success (Integer.signed magnitude input.negative) _ _ actual
    have signMeaning := (signed_successful magnitude input.negative returned signed).1
    cases same
    change natDenote magnitude = _ at exactMagnitude
    rw [signMeaning, exactMagnitude]
    change _ = (if input.negative then -(natDenote input.magnitude : ℤ)
      else (natDenote input.magnitude : ℤ)) * (2 : ℤ) ^ shift.val
    cases input.negative <;> push_cast <;> simp [neg_mul]

end Navier.FreeSurfaceResponseCurl.Source.ShiftArithmetic
