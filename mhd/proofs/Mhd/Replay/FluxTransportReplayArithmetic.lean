import Mhd.Generated.FluxTransportReplay
import Mhd.Replay.NativeCtReplayRows

/-! Exact word arithmetic for the extracted whole-cell flux transport checks. -/

namespace Mhd.FluxTransportReplayArithmetic

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.FluxTransport.flux_transport.kernel (difference squared_flux)
open Mhd.Generated.NativeCt.native_ct_replay.kernel (curl curl_component)
open Mhd.NativeCtReplay (decode64 mul_word read_x read_y read_z wordRow wordRow_x wordRow_y
  wordRow_z)

private theorem widen16 (x : I16) : (IScalar.cast .I32 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I32 x (by decide)

private theorem widen32 (x : I32) : (IScalar.cast .I64 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I64 x (by decide)

private theorem widened_bound (x : I32) : |(IScalar.cast .I64 x).val| ≤ 2 ^ 31 := by
  rw [widen32, abs_le]
  exact ⟨x.hmin, x.hmax.le⟩

/-- Subtraction after widening is exact for every pair of signed 16-bit words. -/
theorem difference_spec (positive negative : I16) :
    ∃ out : I32, difference positive negative = ok out ∧
      out.val = positive.val - negative.val ∧ |out.val| ≤ 65535 := by
  have positiveMin : -(2 : ℤ) ^ 15 ≤ positive.val := positive.hmin
  have positiveMax : positive.val < (2 : ℤ) ^ 15 := positive.hmax
  have negativeMin : -(2 : ℤ) ^ 15 ≤ negative.val := negative.hmin
  have negativeMax : negative.val < (2 : ℤ) ^ 15 := negative.hmax
  have bound : |positive.val - negative.val| ≤ 65535 := by
    rw [abs_le]
    omega
  have fits :
      I32.min ≤ (IScalar.cast .I32 positive).val - (IScalar.cast .I32 negative).val ∧
        (IScalar.cast .I32 positive).val - (IScalar.cast .I32 negative).val ≤ I32.max := by
    simp only [widen16, I32.min_eq, I32.max_eq]
    rw [abs_le] at bound
    omega
  obtain ⟨out, run, value⟩ := spec_imp_exists (I32.sub_spec fits.1 fits.2)
  simp only [widen16] at value
  exact ⟨out, by simpa only [difference, lift, bind_tc_ok] using run, value, value ▸ bound⟩

/-- Squaring and converting to an unsigned word is exact for every signed 32-bit word. -/
theorem squared_flux_spec (flux : I32) :
    ∃ out : U64, squared_flux flux = ok out ∧ (out.val : ℤ) = flux.val ^ 2 := by
  have fluxBound := widened_bound flux
  obtain ⟨square, run, value, bound⟩ := mul_word _ _ fluxBound fluxBound
  simp only [widen32] at value
  have fits : 0 ≤ square.val ∧ square.val ≤ UScalar.max .U64 := by
    constructor
    · rw [value]
      exact mul_self_nonneg _
    · rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
      exact (le_abs_self _).trans (bound.trans (by norm_num))
  have castValue : ((IScalar.hcast .U64 square).val : ℤ) = square.val := by
    simpa only [lift, spec_ok] using IScalar.hcast_inBounds_spec .U64 square fits
  exact ⟨IScalar.hcast .U64 square, by simp only [squared_flux, lift, bind_tc_ok, run],
    by rw [castValue, value, pow_two]⟩

/-- The native curl of two y-only rows on the axial grid gives the signed x face difference. -/
theorem axial_curl_spec (v0 v1 : I32) :
    let c := wordRow (0#i64) (IScalar.cast .I64 v0) (0#i64)
    let z := wordRow (0#i64) (IScalar.cast .I64 v1) (0#i64)
    ∃ out, curl c c c z = ok out ∧ decode64 out = (v0.val - v1.val, 0, 0) := by
  let a := IScalar.cast .I64 v0
  let b := IScalar.cast .I64 v1
  let zero : I64 := 0#i64
  have zeroValue : zero.val = 0 := rfl
  have zeroBound : |zero.val| ≤ 2 ^ 31 := by rw [zeroValue]; norm_num
  have aBound := widened_bound v0
  have bBound := widened_bound v1
  have spec := HallReplayArithmetic.curl_component_spec (bound := 2 ^ 31) (h := by norm_num)
  obtain ⟨x, xr, xv, _⟩ := spec zero zero b a zeroBound zeroBound bBound aBound
  obtain ⟨y, yr, yv, _⟩ := spec zero zero zero zero zeroBound zeroBound zeroBound zeroBound
  obtain ⟨z, zr, zv, _⟩ := spec a a zero zero aBound aBound zeroBound zeroBound
  change curl_component _ _ _ _ = ok x at xr
  change curl_component _ _ _ _ = ok y at yr
  change curl_component _ _ _ _ = ok z at zr
  refine ⟨wordRow x y z, ?_, ?_⟩
  · change curl (wordRow zero a zero) (wordRow zero a zero) (wordRow zero a zero)
      (wordRow zero b zero) = _
    simp only [curl, read_x, read_y, read_z, wordRow_x, wordRow_y, wordRow_z, xr, yr, zr, bind_tc_ok]
    rfl
  · have av : a.val = v0.val := widen32 v0
    have bv : b.val = v1.val := widen32 v1
    simp only [decode64, wordRow_x, wordRow_y, wordRow_z, xv, yv, zv, zeroValue, av, bv,
      sub_self, zero_sub, neg_sub]

/-- info: 'Mhd.FluxTransportReplayArithmetic.difference_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms difference_spec

/-- info: 'Mhd.FluxTransportReplayArithmetic.squared_flux_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms squared_flux_spec

/-- info: 'Mhd.FluxTransportReplayArithmetic.axial_curl_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms axial_curl_spec

end Mhd.FluxTransportReplayArithmetic
