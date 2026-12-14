import Navier.XPatchIntegralCapture.ModeOperands

/-! Bounded signed division for the integral's mode and final count quotients. -/

open Aeneas Aeneas.Std Result NavierXPatchIntegralCapture

namespace Navier.XPatchIntegralCapture.DirectedDivision

open cartesian.stokes3.stress.patch.weights (ceil quotient)
open Navier.PeriodicPatchTractionSource

set_option autoImplicit false

theorem signed_word (value : ℤ) (lower : -(2^118) ≤ value) (upper : value ≤ 2^118) :
    ∃ output, IScalar.tryMk .I128 value = ok output ∧ output.val = value := by
  have fit : IScalar.inBounds .I128 value := by unfold IScalar.inBounds; scalar_tac
  have spec := IScalar.tryMk_eq .I128 value
  cases actual : IScalar.tryMk .I128 value with
  | ok output => rw [actual] at spec; exact ⟨output,rfl,spec.1⟩
  | fail error => rw [actual] at spec; exact False.elim (spec fit)
  | div => rw [actual] at spec; exact False.elim spec

theorem negate_returns (n : I128) (cap : -(2^118) ≤ n.val ∧ n.val ≤ 2^118) :
    ∃ out, -. n = ok out ∧ out.val = -n.val :=
  signed_word (-n.val) (by omega) (by omega)

/-- A scaled numerator bound implies an exact Euclidean quotient bound. -/
theorem floor_returns (n d : I128) (cap : ℤ) (positive : 0 < d.val) (capFits : cap ≤ 2^118)
    (lower : -(cap*d.val) ≤ n.val) (upper : n.val ≤ cap*d.val) :
    ∃ out, core.num.I128.div_euclid n d = ok out ∧
      out.val = n.val / d.val ∧ (-cap ≤ out.val ∧ out.val ≤ cap) ∧
      (out.val : ℝ) ≤ (n.val : ℝ) / d.val := by
  have lo : -cap ≤ n.val / d.val := (Int.le_ediv_iff_mul_le positive).2 (by rw [neg_mul]; exact lower)
  have hi : n.val / d.val ≤ cap := by
    have widened : n.val < (cap+1)*d.val := by rw [add_mul,one_mul]; omega
    have := (Int.ediv_lt_iff_lt_mul positive).2 widened
    omega
  obtain ⟨result, returned, exactValue⟩ := signed_word (n.val/d.val) (by omega) (by omega)
  refine ⟨result, ?_, exactValue, ⟨exactValue.symm ▸ lo, exactValue.symm ▸ hi⟩, ?_⟩
  · change NavierPeriodicPatchTractionSource.core.num.I128.div_euclid n d = _
    simp only [NavierPeriodicPatchTractionSource.core.num.I128.div_euclid, if_neg positive.ne', returned]
  · have posReal : 0 < (d.val : ℝ) := by exact_mod_cast positive
    apply (le_div_iff₀ posReal).2
    rw [exactValue]
    exact_mod_cast Int.ediv_mul_le n.val positive.ne'

theorem ceil_returns (n d : I128) (cap : ℤ) (positive : 0 < d.val) (capFits : cap ≤ 2^118)
    (nFits : -(2^118) ≤ n.val ∧ n.val ≤ 2^118)
    (lower : -(cap*d.val) ≤ n.val) (upper : n.val ≤ cap*d.val) :
    ∃ out, ceil n d = ok out ∧ (-cap ≤ out.val ∧ out.val ≤ cap) ∧
      (n.val : ℝ) / d.val ≤ (out.val : ℝ) := by
  obtain ⟨negative,negCall,negValue⟩ := negate_returns n nFits
  obtain ⟨floor,floorCall,_,floorBound,_⟩ :=
    floor_returns negative d cap positive capFits (by rw [negValue]; omega) (by rw [negValue]; omega)
  obtain ⟨out,outCall,outValue⟩ := negate_returns floor (by omega)
  have actual : ceil n d = ok out := by
    change NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.weights.ceil n d = _
    simp only [NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.weights.ceil,
      negCall,bind_tc_ok,floorCall,outCall]
  exact ⟨out,actual,by rw [outValue]; omega,(WeightQuotient.ceil_successful n d out positive actual).1⟩

/-- The integral mode quotient is total and at most `2^63` in magnitude even
    with the full original i64 difference range. -/
theorem mode_quotient_returns (n lo hi : I128) (upper : Bool)
    (nBound : -(2^112) ≤ n.val ∧ n.val ≤ 2^112)
    (loBound : 2^49 ≤ lo.val) (hiBound : 2^49 ≤ hi.val) :
    ∃ out, quotient n lo hi upper = ok out ∧ -(2^63) ≤ out.val ∧ out.val ≤ 2^63 := by
  let d := if (n ≥ 0#i128) = upper then lo else hi
  have dBound : 2^49 ≤ d.val := by
    dsimp only [d]
    split
    · exact loBound
    · exact hiBound
  have dPos : 0 < d.val := by omega
  have scaled : 2^112 ≤ 2^63*d.val := by
    have := mul_le_mul_of_nonneg_left dBound (by norm_num : 0 ≤ (2:ℤ)^63)
    norm_num at this ⊢
    exact this
  have left : -(2^63*d.val) ≤ n.val := by omega
  have right : n.val ≤ 2^63*d.val := by omega
  have selected : quotient n lo hi upper =
      if upper then ceil n d else core.num.I128.div_euclid n d := by
    change NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.weights.quotient n lo hi upper = _
    by_cases lowerDivisor : (n ≥ 0#i128) = upper
    · simp only [NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.weights.quotient,
        d, if_pos lowerDivisor, bind_tc_ok]
    · simp only [NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.weights.quotient,
        d, if_neg lowerDivisor, bind_tc_ok]
  by_cases up : upper = true
  · obtain ⟨out,called,bounds,_⟩ := ceil_returns n d (2^63) dPos (by norm_num)
      (by omega) left right
    exact ⟨out, by rw [selected, if_pos up]; exact called, bounds⟩
  · obtain ⟨out,called,_,bounds,_⟩ := floor_returns n d (2^63) dPos (by norm_num) left right
    exact ⟨out, by rw [selected, if_neg up]; exact called, bounds⟩

end Navier.XPatchIntegralCapture.DirectedDivision

/-- info: 'Navier.XPatchIntegralCapture.DirectedDivision.floor_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.DirectedDivision.floor_returns

/-- info: 'Navier.XPatchIntegralCapture.DirectedDivision.ceil_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.DirectedDivision.ceil_returns

/-- info: 'Navier.XPatchIntegralCapture.DirectedDivision.mode_quotient_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.DirectedDivision.mode_quotient_returns
