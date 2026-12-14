import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.MomentCalls

/-! Literal physical factor graph, with actual natural/signed conversion and
successful restoring-force arithmetic connected to its rational denotation.
-/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.Factors

open WordMeaning ChartCalls
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Navier.FreeSurface.PiecewiseCharge

theorem magnitude_nonnegative {N : Usize} (value : Integer N)
    (nonnegative : 0 ≤ intDenote value) :
    (natDenote value.magnitude : ℤ) = intDenote value := by
  change (natDenote value.magnitude : ℤ) =
    if value.negative then -(natDenote value.magnitude : ℤ) else (natDenote value.magnitude : ℤ)
  change 0 ≤ (if value.negative then -(natDenote value.magnitude : ℤ) else (natDenote value.magnitude : ℤ)) at nonnegative
  cases negative : value.negative with
  | false => simp only [Bool.false_eq_true,↓reduceIte]
  | true =>
    have zero : natDenote value.magnitude = 0 := by
      simp only [negative,↓reduceIte] at nonnegative
      omega
    simp only [↓reduceIte,zero,Nat.cast_zero,neg_zero]

theorem powers_values (a b c d e f g : U8) :
    (fun index : Fin 7 => (entry (Array.make 7#usize [a,b,c,d,e,f,g]) index).val) =
      ChartAlgebra.row7 a.val b.val c.val d.val e.val f.val g.val := by
  funext index
  fin_cases index <;> rfl

theorem restoring_numerator_successful (ctx : Context) (chart : kernel.Chart)
    (mode : Fin 3) (n : U64) (wave : n.val = ChartAlgebra.n mode)
    (output : Register 160#usize) (next : Context)
    (actual : kernel.restoring_numerator ctx chart n = ok (.Ok output,next)) :
    (natDenote output : ℚ) = ChartAlgebra.Rnum (chartOfWords chart.fractional chart.«parameters») mode := by
  unfold kernel.restoring_numerator at actual
  obtain ⟨⟨first,afterFirst⟩,firstCall,tail⟩ := bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at tail
  cases first with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok first =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    obtain ⟨⟨second,afterSecond⟩,secondCall,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases second with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok second =>
      simp only [bind_tc_ok] at tail
      obtain ⟨signedFirst,signedFirstCall,tail⟩ := bind_success _ _ _ tail
      obtain ⟨signedSecond,signedSecondCall,tail⟩ := bind_success _ _ _ tail
      obtain ⟨⟨sum,afterSum⟩,sumCall,tail⟩ := bind_success _ _ _ tail
      simp only [uncurry_apply_pair] at tail
      cases sum with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
      | Ok sum =>
        simp only [bind_tc_ok] at tail
        have returned : sum.magnitude = output :=
          core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
        have firstValue := monomial_rational_successful ctx chart.«parameters» chart.fractional
          (Array.make 7#usize [0#u8,1#u8,0#u8,1#u8,0#u8,0#u8,0#u8]) 1#u32 1#u64 first afterFirst firstCall
        have secondValue := monomial_rational_successful afterFirst chart.«parameters» chart.fractional
          (Array.make 7#usize [0#u8,0#u8,0#u8,0#u8,1#u8,2#u8,0#u8]) 0#u32 n second afterSecond secondCall
        rw [powers_values] at firstValue secondValue
        have firstSigned := ArithmeticFacts.verified.signed first false signedFirst signedFirstCall
        have secondSigned := ArithmeticFacts.verified.signed second false signedSecond signedSecondCall
        simp only [Bool.false_eq_true,↓reduceIte] at firstSigned secondSigned
        have sumValue := ArithmeticFacts.verified.add afterSecond signedFirst signedSecond sum afterSum sumCall
        rw [firstSigned,secondSigned] at sumValue
        have nonnegative : 0 ≤ intDenote sum := by rw [sumValue]; positivity
        have magnitude := (magnitude_nonnegative sum nonnegative).trans sumValue
        have rational : (natDenote sum.magnitude : ℚ) =
            (natDenote first : ℚ)+(natDenote second : ℚ) := by exact_mod_cast magnitude
        rw [← returned,rational,firstValue,secondValue]
        simp only [ChartAlgebra.Rnum,wave]
        rfl

theorem multiplied_word (left right output : U64)
    (actual : left*right = ok output) : output.val = left.val*right.val := by
  have meaning := UScalar.mul_equiv left right
  change UScalar.mul left right = ok output at actual
  rw [actual] at meaning
  exact meaning.2.1

theorem divided_word (left right output : U64) (nonzero : right.val ≠ 0)
    (actual : left/right = ok output) : output.val = left.val/right.val := by
  obtain ⟨value,called,meaning⟩ := UScalar.div_spec left nonzero
  rw [actual] at called
  have same : output = value := Result.ok.inj called
  exact same ▸ meaning

theorem weight_successful (ctx : Context) (chart : kernel.Chart)
    (mode : Fin 3) (n : U64) (wave : n.val = ChartAlgebra.n mode) (index : Fin 4)
    (output : Register 160#usize) (next : Context)
    (actual : kernel.weight ctx chart n (MomentCalls.indexWord index (by decide)) = ok (.Ok output,next)) :
    (natDenote output : ℚ) = ChartAlgebra.weight
      (chartOfWords chart.fractional chart.«parameters») mode index := by
  have nonzero : n.val ≠ 0 := by rw [wave]; exact Nat.ne_of_gt (ChartAlgebra.n_pos mode)
  fin_cases index
  · change kernel.monomial ctx chart.«parameters» chart.fractional
      (Array.make 7#usize [2#u8,0#u8,0#u8,0#u8,0#u8,4#u8,0#u8]) 4#u32 400#u64 = ok (.Ok output,next) at actual
    have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ output next actual
    rw [powers_values] at meaning
    convert meaning using 1
    rfl
  · change (do
      let multiplier ← 1600#u64*n
      kernel.monomial ctx chart.«parameters» chart.fractional
        (Array.make 7#usize [4#u8,0#u8,0#u8,0#u8,0#u8,6#u8,0#u8]) 0#u32 multiplier) = ok (.Ok output,next) at actual
    obtain ⟨multiplier,called,remaining⟩ := bind_success _ _ _ actual
    have value := multiplied_word 1600#u64 n multiplier called
    have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ output next remaining
    rw [powers_values,value,wave] at meaning
    convert meaning using 1
    rfl
  · change (do
      let multiplier ← 1600#u64/n
      kernel.monomial ctx chart.«parameters» chart.fractional
        (Array.make 7#usize [2#u8,0#u8,0#u8,0#u8,0#u8,2#u8,0#u8]) 6#u32 multiplier) = ok (.Ok output,next) at actual
    obtain ⟨multiplier,called,remaining⟩ := bind_success _ _ _ actual
    have value := divided_word 1600#u64 n multiplier nonzero called
    have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ output next remaining
    rw [powers_values,value,wave] at meaning
    convert meaning using 1
    rfl
  · change (do
      let square ← n*n
      let multiplier ← 1600#u64/square
      kernel.monomial ctx chart.«parameters» chart.fractional (Array.repeat 7#usize 0#u8)
        10#u32 multiplier) = ok (.Ok output,next) at actual
    obtain ⟨square,squared,remaining⟩ := bind_success _ _ _ actual
    obtain ⟨multiplier,divided,remaining⟩ := bind_success _ _ _ remaining
    have squareValue := multiplied_word n n square squared
    have squareNonzero : square.val ≠ 0 := by rw [squareValue]; exact mul_ne_zero nonzero nonzero
    have value := divided_word 1600#u64 square multiplier squareNonzero divided
    have meaning := monomial_rational_successful ctx chart.«parameters» chart.fractional _ _ _ output next remaining
    have zeroPowers : (fun i : Fin 7 => (entry (Array.repeat 7#usize 0#u8) i).val) =
        ChartAlgebra.row7 0 0 0 0 0 0 0 := by funext i; fin_cases i <;> rfl
    rw [zeroPowers,value,squareValue,wave] at meaning
    convert meaning using 1
    rfl

end Navier.FreeSurfaceResponsePiecewiseChargeSource.Factors
