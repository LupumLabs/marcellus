import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.NativeShellTraceLift
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair.Metric
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.GradientTailBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Physical energy of the conforming terminal trace test on the intact five cells. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.NativeRieszTestEnergy

noncomputable section

open Polynomial MeasureTheory RectangularSweep
open RectangularSweep.Reflection (square)
open RangeCertificate SelectedBand.WitnessFields NativeShellTraceLift
open PhysicalRTk.Analytic (locX locY)

/-- Squared one-dimensional polynomial mass on a physical interval. -/
def mass (f : ℝ[X]) (a b : ℝ) : ℝ := ∫ x in a..b, f.eval x * f.eval x

private theorem mass_join (f : ℝ[X]) (a b c : ℝ) :
    mass f a b + mass f b c = mass f a c :=
  intervalIntegral.integral_add_adjacent_intervals ((f.continuous.mul f.continuous).intervalIntegrable ..)
    ((f.continuous.mul f.continuous).intervalIntegrable ..)

/-- Each term is integrated on the actual square using its original physical side lengths. -/
theorem tensor_cell (c : Cell) (P Q : ℝ[X]) :
    ‖Reflection.fieldCell c (EndpointRecovery.tensorStream P Q)‖^2 =
      mass P (square c).left (square c).right * mass Q.derivative (square c).bottom (square c).top +
      mass P.derivative (square c).left (square c).right * mass Q (square c).bottom (square c).top := by
  rw [Reflection.cell_energy]
  let first (z : ℂ) := (P.eval z.re * P.eval z.re) * (Q.derivative.eval z.im * Q.derivative.eval z.im)
  let second (z : ℂ) := (P.derivative.eval z.re * P.derivative.eval z.re) * (Q.eval z.im * Q.eval z.im)
  have eqn (z : ℂ) : ‖Reflection.rot (EndpointRecovery.tensorStream P Q) z‖^2 = first z + second z := by
    rw [EndpointRecovery.rot_tensorStream,Complex.sq_norm,Complex.normSq_apply]
    dsimp only [first,second]
    ring
  simp_rw [eqn]
  have cx : Continuous first := ((P.continuous.comp Complex.continuous_re).mul (P.continuous.comp Complex.continuous_re)).mul
    ((Q.derivative.continuous.comp Complex.continuous_im).mul (Q.derivative.continuous.comp Complex.continuous_im))
  have cy : Continuous second := ((P.derivative.continuous.comp Complex.continuous_re).mul (P.derivative.continuous.comp Complex.continuous_re)).mul
    ((Q.continuous.comp Complex.continuous_im).mul (Q.continuous.comp Complex.continuous_im))
  rw [integral_add ((square c).integrable_cell cx.continuousOn) ((square c).integrable_cell cy.continuousOn)]
  exact congrArg₂ (·+·) ((square c).integral_separated (fun t => P.eval t*P.eval t)
    (fun t => Q.derivative.eval t*Q.derivative.eval t)) ((square c).integral_separated
    (fun t => P.derivative.eval t*P.derivative.eval t) (fun t => Q.eval t*Q.eval t))

/-- One physical polynomial on the whole right block is integrated exactly by its four
fine squares. The normal polynomial may change at the hanging interface. -/
theorem two_block_energy (P R Q : ℝ[X]) :
    ‖Reflection.field (fun c => EndpointRecovery.tensorStream (if c=0 then P else R) Q)‖^2 =
      (mass P 0 1 + mass R 1 2)*mass Q.derivative 0 1 +
      (mass P.derivative 0 1 + mass R.derivative 1 2)*mass Q 0 1 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_five]
  simp only [Reflection.field_apply,tensor_cell]
  let rect (f : ℝ[X]) (x y h : ℝ) := mass f x (x+h)*mass Q.derivative y (y+h) +
    mass f.derivative x (x+h)*mass Q y (y+h)
  change rect P 0 0 1 + rect R 1 0 (1/2) + rect R (3/2) 0 (1/2) +
    rect R (3/2) (1/2) (1/2) + rect R 1 (1/2) (1/2) = _
  norm_num [rect]
  have eqn (f g : ℝ[X]) :
      mass f 1 (3/2)*mass g 0 (1/2) + mass f (3/2) 2*mass g 0 (1/2) +
      mass f (3/2) 2*mass g (1/2) 1 + mass f 1 (3/2)*mass g (1/2) 1 =
      mass f 1 2*mass g 0 1 := by
    rw [← mass_join f 1 (3/2) 2,← mass_join g 0 (1/2) 1]
    ring
  linear_combination eqn R Q.derivative + eqn R.derivative Q

private def axial (k : ℕ) : Cell → ℚ[X] :=
  let n := k+1
  let near := (1-(1/2 : ℚ) • X)^n
  let far := ((1/2 : ℚ) • (1-X))^n
  ![X^n,near,far,far,near]

private def tangent (k : ℕ) : Cell → ℚ[X] :=
  let q := terminalTrace k
  ![q,tracePull (some 0) q,tracePull (some 0) q,tracePull (some 1) q,tracePull (some 1) q]

private theorem terms_eq (k : ℕ) (c : Cell) : nativeRieszTestTerms k c = [(axial k c,tangent k c)] := by
  fin_cases c <;> rfl

/-- The local polynomial lists represent one physical tensor on each of the two full blocks. -/
theorem original_stream (k : ℕ) :
    termsState (nativeRieszTestTerms k) = fun c => EndpointRecovery.tensorStream
      (if c=0 then X^(k+1) else (C 2-X)^(k+1)) ((terminalTrace k).map (algebraMap ℚ ℝ)) := by
  funext c
  apply Subtype.ext
  funext z
  rw [termsState_value,terms_eq]
  change ([(axial k c,tangent k c)].map _).sum =
    (if c=0 then X^(k+1) else (C 2-X)^(k+1) : ℝ[X]).eval z.re *
      realEval (terminalTrace k) z.im
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  apply congrArg₂ (·*·)
  · fin_cases c <;> simp [axial,realEval,locX,square,smul_eq_C_mul] <;> ring_nf
  · fin_cases c <;> simp [tangent,tracePull_eval,locY,square] <;> ring_nf

theorem actual_two_block_energy {k : ℕ} (hk : 0 < k) :
    let P := (X^(k+1) : ℝ[X])
    let R := ((C 2-X)^(k+1) : ℝ[X])
    let Q := (terminalTrace k).map (algebraMap ℚ ℝ)
    ‖field (rotCoeff k (nativeRieszTestTerms k))‖^2 =
      (mass P 0 1 + mass R 1 2)*mass Q.derivative 0 1 +
      (mass P.derivative 0 1 + mass R.derivative 1 2)*mass Q 0 1 := by
  rw [field_rotCoeff k _ (nativeRieszTest_bounded hk),original_stream,two_block_energy]

private theorem mass_smul (c : ℝ) (f : ℝ[X]) (a b : ℝ) : mass (c • f) a b = c^2*mass f a b := by
  simp only [mass,eval_smul,smul_eq_mul]
  simp_rw [show ∀ x : ℝ, c*f.eval x*(c*f.eval x) = c^2*(f.eval x*f.eval x) by intro x; ring]
  rw [intervalIntegral.integral_const_mul]

private def reflected (f : ℝ[X]) := f.comp (C 2-X)

private theorem mass_reflected (f : ℝ[X]) : mass (reflected f) 1 2 = mass f 0 1 := by
  simp only [mass,reflected,eval_comp,eval_sub,eval_C,eval_X]
  have h := intervalIntegral.integral_comp_sub_left (a := (1:ℝ)) (b := 2) (fun x => f.eval x*f.eval x) 2
  simpa only [sub_self, show (2:ℝ)-1=1 by norm_num] using h

private theorem mass_reflected_derivative (f : ℝ[X]) :
    mass (reflected f).derivative 1 2 = mass f.derivative 0 1 := by
  have he : (reflected f).derivative = (-1:ℝ) • reflected f.derivative := by
    simp [reflected,derivative_comp]
  rw [he,mass_smul,mass_reflected]
  ring

private theorem mass_power (n : ℕ) : mass (X^n) 0 1 = 1/(2*(n:ℝ)+1) := by
  simp only [mass,eval_pow,eval_X,← pow_add,integral_pow,one_pow,
    zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_add]
  ring

private theorem mass_power_derivative (k : ℕ) :
    mass (X^(k+1) : ℝ[X]).derivative 0 1 = ((k:ℝ)+1)^2/(2*(k:ℝ)+1) := by
  have he : (X^(k+1) : ℝ[X]).derivative = ((k:ℝ)+1) • X^k := by
    simp [derivative_pow,smul_eq_C_mul]
  rw [he,mass_smul,mass_power]
  ring

private def modeR (i : ℕ) := (packetPolynomial i).map (algebraMap ℚ ℝ)

private theorem modeR_cast (i : ℕ) : modeR i = ((-1:ℝ)^i) • DegreeEdgeTraceRepair.mode i := by
  simp [modeR,packetPolynomial,DegreeEdgeTraceRepair.mode,smul_eq_C_mul]

private theorem gram (i : ℕ) : DegreeEdgeTraceRepair.coarsePair (modeR i) (modeR i) = 1/(2*(i:ℝ)+1) := by
  rw [modeR_cast]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,DegreeEdgeTraceRepair.mode_mass]
  rw [←mul_assoc,←sq,pow_right_comm]
  norm_num

private theorem cross {i j : ℕ} (h : i < j) : DegreeEdgeTraceRepair.coarsePair (modeR j) (modeR i) = 0 := by
  have hd := mem_degreeLE.mp (DegreeEdgeTraceRepair.mode_degreeLE i)
  have lt : DegreeEdgeTraceRepair.mode i ∈ degreeLT ℝ j :=
    mem_degreeLT.mpr (hd.trans_lt (WithBot.coe_lt_coe.mpr h))
  rw [modeR_cast,modeR_cast]
  simp [DegreeEdgeTraceRepair.mode_orthogonal j lt]

/-- Exact univariate masses of both the moving terminal trace and its physical derivative. -/
theorem terminal_masses {k : ℕ} (hk : 0 < k) :
    let Q := (terminalTrace k).map (algebraMap ℚ ℝ)
    mass Q 0 1 = 1/(2*((k:ℝ)+1)+1) + 1/(2*((k:ℝ)-1)+1) ∧
    mass Q.derivative 0 1 = 4*(2*(k:ℝ)+1) := by
  dsimp only
  constructor
  · rw [terminalTrace_formula hk,Polynomial.map_sub]
    change DegreeEdgeTraceRepair.coarsePair (modeR (k+1)-modeR (k-1)) (modeR (k+1)-modeR (k-1)) = _
    have orth := cross (i := k-1) (j := k+1) (by omega)
    have rev := (DegreeEdgeTraceRepair.coarsePair_comm (modeR (k-1)) (modeR (k+1))).trans orth
    simp only [map_sub,LinearMap.sub_apply,gram,orth,rev,sub_zero,zero_sub,sub_neg_eq_add,
      Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : 1 ≤ k)]
  · have he : ((terminalTrace k).map (algebraMap ℚ ℝ)).derivative =
          (2*(2*(k:ℝ)+1)) • modeR k := by
      rw [derivative_map,terminalTrace_derivative hk]
      simp [modeR,smul_eq_C_mul]
    rw [he,mass_smul,show mass (modeR k) 0 1 = 1/(2*(k:ℝ)+1) from gram k]
    field_simp
    ring

/-- Exact energy of the actual native Riesz test in the original physical metric. -/
theorem nativeRieszTest_energy {k : ℕ} (hk : 0 < k) :
    ‖field (rotCoeff k (nativeRieszTestTerms k))‖^2 =
      4*((k:ℝ)+1)^2/((2*((k:ℝ)+1)+1)*(2*((k:ℝ)+1)-3)) +
      8*(2*((k:ℝ)+1)-1)/(2*((k:ℝ)+1)+1) := by
  have h := actual_two_block_energy hk
  dsimp only at h
  rw [h,show ((C 2-X)^(k+1) : ℝ[X]) = reflected (X^(k+1)) by simp [reflected],
    mass_reflected,mass_reflected_derivative,mass_power,mass_power_derivative,
    (terminal_masses hk).1,(terminal_masses hk).2]
  push_cast
  have one : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  field_simp [show 2*((k:ℝ)-1)+1 ≠ 0 by linarith,show 2*((k:ℝ)+1)-3 ≠ 0 by linarith]
  ring


/-- The projected physical trace representer satisfies the native lower bound at every
positive order, using the conforming power test. -/
theorem native_energy_lower {k : ℕ} (hk : 0 < k) :
    GradientTailBound.nativeLower (k+1) ≤ ‖GradientTailBound.FiveCell.nativePart k‖^2 := by
  apply GradientTailBound.FiveCell.native_lower_of_test (by omega : 1 ≤ k) _ (nativeRieszTest_mem hk)
  · rw [nativeRieszTest_pair hk]
    push_cast
    ring_nf
  · simpa only [Nat.cast_add,Nat.cast_one] using (nativeRieszTest_energy hk).le

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.NativeRieszTestEnergy
