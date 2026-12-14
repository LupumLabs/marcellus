import Navier.Stokes3RowRootCapture.Funs
import Navier.Stokes3RowRootCapture.Invariant

/-! The actual emitted row square-root loop, on its stated input range. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3RowRootCapture.cartesian.stokes3.certificate.observation.row

namespace Navier.Stokes3RowRootCapture

private theorem add128 (x y : I128) (lower : 0 ≤ x.val + y.val) (upper : x.val + y.val < (2 : Int) ^ 127) :
    ∃ out, x + y = ok out ∧ out.val = x.val + y.val := by
  refine spec_imp_exists (I128.add_spec (x := x) (y := y) ?_ ?_)
  · rw [I128.min_eq]
    omega
  · rw [I128.max_eq]
    norm_num at upper
    omega

private theorem sub128 (x y : I128) (lower : 0 ≤ x.val - y.val) (upper : x.val - y.val < (2 : Int) ^ 127) :
    ∃ out, x - y = ok out ∧ out.val = x.val - y.val := by
  refine spec_imp_exists (I128.sub_spec (x := x) (y := y) ?_ ?_)
  · rw [I128.min_eq]
    omega
  · rw [I128.max_eq]
    norm_num at upper
    omega

private theorem shiftOne (x : I128) : ∃ out, x >>> 1#i32 = ok out ∧ out.val = x.val / 2 := by
  obtain ⟨out, called, val, _⟩ := spec_imp_exists (I128.ShiftRight_IScalar_spec x 1#i32 (by decide) (by decide))
  exact ⟨out, called, by rw [val, Int.shiftRight_eq_div_pow]; rfl⟩

private theorem shiftTwo (x : I128) : ∃ out, x >>> 2#i32 = ok out ∧ out.val = x.val / 4 := by
  obtain ⟨out, called, val, _⟩ := spec_imp_exists (I128.ShiftRight_IScalar_spec x 2#i32 (by decide) (by decide))
  exact ⟨out, called, by rw [val, Int.shiftRight_eq_div_pow]; rfl⟩

private theorem bump (step : I32) (lower : 0 ≤ step.val) (upper : step.val < 63) :
    ∃ out, step + 1#i32 = ok out ∧ out.val = step.val + 1 := by
  refine spec_imp_exists (I32.add_spec (x := step) (y := 1#i32) ?_ ?_)
  · rw [I32.min_eq]
    change -2147483648 ≤ step.val + 1
    omega
  · rw [I32.max_eq]
    change step.val + 1 ≤ 2147483647
    omega

private theorem emitted_step {x p s : Int} {remainder root place : I128} {step : I32}
    (inv : Prefix x p s) (radicand : x < (2 : Int) ^ 126) (pBound : p ≤ (2 : Int) ^ 62)
    (remEq : remainder.val = x - s ^ 2) (rootEq : root.val = 2 * p * s) (placeEq : place.val = p ^ 2)
    (stepLo : 0 ≤ step.val) (stepHi : step.val < 63) :
    kernel.root_floor_loop.body remainder root place step ⦃ control =>
      ∃ r u v : I128, ∃ j : I32, ∃ next : Int, control = .cont (r, u, v, j) ∧
        0 ≤ next ∧ next ^ 2 ≤ x ∧ x < (next + p) ^ 2 ∧
        r.val = x - next ^ 2 ∧ u.val = p * next ∧ v.val = p ^ 2 / 4 ∧ j.val = step.val + 1 ⦄ := by
  obtain ⟨rLo, rHi, uLo, vLo, addHi, updateLo, updateHi⟩ := operation_bounds inv radicand pBound
  rw [← remEq] at rLo rHi
  rw [← rootEq] at uLo
  rw [← placeEq] at vLo
  rw [← rootEq, ← placeEq] at addHi updateLo updateHi
  obtain ⟨test, testCall, testValue⟩ := add128 root place (Int.add_nonneg uLo vLo) addHi
  obtain ⟨half, halfCall, halfValue⟩ := shiftOne root
  obtain ⟨quarter, quarterCall, quarterValue⟩ := shiftTwo place
  obtain ⟨j, stepCall, stepValue⟩ := bump step stepLo stepHi
  have enter : step < 63#i32 := stepHi
  have active : test ≤ remainder ↔ root.val + place.val ≤ remainder.val := by
    change test.val ≤ remainder.val ↔ _
    rw [testValue]
  have newPlace : quarter.val = p ^ 2 / 4 := quarterValue.trans (congrArg (· / 4) placeEq)
  by_cases accepts : test ≤ remainder
  · obtain ⟨r, remCall, remValue⟩ := sub128 remainder test (by change test.val ≤ remainder.val at accepts; omega)
      (by change test.val ≤ remainder.val at accepts; norm_num at rHi ⊢; omega)
    obtain ⟨u, rootCall, updateValue⟩ := add128 half place (by rwa [halfValue]) (by rwa [halfValue])
    obtain ⟨lo, sq, hi, remNext, rootNext⟩ := take inv remEq rootEq placeEq (active.mp accepts)
    simp only [kernel.root_floor_loop.body, if_pos enter, testCall, bind_tc_ok, if_pos accepts, remCall,
      halfCall, rootCall, quarterCall, stepCall]
    exact ⟨r, u, quarter, j, s + p, rfl, lo, sq, hi,
      (by rw [remValue, testValue, remNext]), (by rw [updateValue, halfValue, rootNext]), newPlace, stepValue⟩
  · obtain ⟨lo, sq, hi, remNext, rootNext⟩ := skip inv remEq rootEq placeEq (active.not.mp accepts)
    simp only [kernel.root_floor_loop.body, if_pos enter, testCall, bind_tc_ok, if_neg accepts,
      halfCall, quarterCall, stepCall]
    exact ⟨remainder, half, quarter, j, s, rfl, lo, sq, hi, remNext, halfValue.trans rootNext, newPlace, stepValue⟩

/-- The exact emitted call succeeds and returns a nonnegative floor root on
the full documented range of the signed radicand. -/
theorem root_floor_spec (x : I128) (nonneg : 0 ≤ x.val) (radicand : x.val < (2 : Int) ^ 126) :
    kernel.root_floor x ⦃ out => 0 ≤ out.val ∧ out.val ^ 2 ≤ x.val ∧ x.val < (out.val + 1) ^ 2 ⦄ := by
  have initialShift : (1#i128 <<< 124#i32) = ok 21267647932558653966460912964485513216#i128 := rfl
  unfold kernel.root_floor kernel.root_floor_loop
  rw [initialShift, bind_tc_ok]
  apply loop.spec_decr_nat
    (measure := fun state : I128 × I128 × I128 × I32 => (63 - state.2.2.2.val).toNat)
    (inv := fun state => ∃ k : Nat, k ≤ 63 ∧ state.2.2.2.val = (63 : Int) - k ∧
      if k = 0 then 0 ≤ state.2.1.val ∧ state.2.1.val ^ 2 ≤ x.val ∧ x.val < (state.2.1.val + 1) ^ 2
      else ∃ s : Int, let p := (2 : Int) ^ (k - 1)
        Prefix x.val p s ∧ state.1.val = x.val - s ^ 2 ∧ state.2.1.val = 2 * p * s ∧ state.2.2.1.val = p ^ 2)
  · rintro ⟨remainder, root, place, step⟩ ⟨k, kBound, stepEq, inv⟩
    change step.val = (63 : Int) - k at stepEq
    cases k with
    | zero =>
        have done : ¬ step < 63#i32 := by change ¬ step.val < 63; omega
        have bracket : 0 ≤ root.val ∧ root.val ^ 2 ≤ x.val ∧ x.val < (root.val + 1) ^ 2 :=
          by simpa only [if_true] using inv
        simpa only [kernel.root_floor_loop.body, if_neg done, spec_ok] using bracket
    | succ k =>
        obtain ⟨s, inv, remEq, rootEq, placeEq⟩ := by simpa only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one] using inv
        let p := (2 : Int) ^ k
        have pBound : p ≤ (2 : Int) ^ 62 := pow_le_pow_right₀ (by decide) (by omega)
        have stepLo : 0 ≤ step.val := by omega
        have stepHi : step.val < 63 := by omega
        obtain ⟨control, call, r, u, v, j, next, rfl, lo, sq, hi, remNext, rootNext, placeNext, stepNext⟩ :=
          spec_imp_exists (emitted_step (step := step) inv radicand pBound remEq rootEq placeEq stepLo stepHi)
        simp only [call, spec_ok]
        refine ⟨⟨k, by omega, by omega, ?_⟩, by omega⟩
        cases k with
        | zero =>
            change 0 ≤ u.val ∧ u.val ^ 2 ≤ x.val ∧ x.val < (u.val + 1) ^ 2
            rw [rootNext]
            simpa only [pow_zero, one_mul] using And.intro lo (And.intro sq hi)
        | succ k =>
            simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
            let q := (2 : Int) ^ k
            have relation : (2 : Int) ^ (k + 1) = 2 * q := by dsimp only [q]; rw [pow_succ, mul_comm]
            have vNext : v.val = q ^ 2 := by
              rw [placeNext, place_div_four, if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one]
            refine ⟨next, ⟨by positivity, lo, sq, ?_⟩, remNext, ?_, vNext⟩
            · rwa [relation] at hi
            · rwa [relation] at rootNext
  · refine ⟨63, le_rfl, rfl, ?_⟩
    simp only [show (63 : Nat) ≠ 0 by decide, if_false]
    refine ⟨0, ⟨by decide, by decide, ?_, ?_⟩, ?_, rfl, rfl⟩
    · simpa using nonneg
    · exact radicand
    · simp

/-- A direct successful-return equation for the emitted floor-root leaf. -/
theorem root_floor_returns (x : I128) (nonneg : 0 ≤ x.val) (radicand : x.val < (2 : Int) ^ 126) :
    ∃ root, kernel.root_floor x = ok root ∧
      0 ≤ root.val ∧ root.val ^ 2 ≤ x.val ∧ x.val < (root.val + 1) ^ 2 :=
  spec_imp_exists (root_floor_spec x nonneg radicand)

end Navier.Stokes3RowRootCapture

/-- info: 'Navier.Stokes3RowRootCapture.root_floor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowRootCapture.root_floor_spec

/-- info: 'Navier.Stokes3RowRootCapture.root_floor_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3RowRootCapture.root_floor_returns
