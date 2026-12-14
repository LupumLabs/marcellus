import Navier.CompleteWork.ModeLeaves
import Navier.CompleteWork.PolynomialLeaves

/-! The actual six-mode convection catalog, with all three coefficients of
its affine products. The two returned component rows are horizontal; the
basis has identically zero vertical convection. All premises below concern
finite arithmetic capacity, independently of any physical admission. -/
namespace Navier.CompleteWork.ConvectionLeaves

open Aeneas Aeneas.Std Result
open NavierCompleteWorkSource
open Kernel Representation
open Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

private theorem repeated_zero :
    Array.repeat 3#usize
      ({ negative := false, magnitude := { limbs := Array.repeat 64#usize 0#u64 } } :
        free_surface.complete_work.arithmetic.Signed)=
    Arrays.encode 3#usize (fun _ => 0) := by
  have zero := Arrays.zero_encoded
  unfold free_surface.complete_work.arithmetic.Signed.ZERO reference.Register.ZERO at zero
  rw [zero]
  rfl

theorem convection_encoded (a : Fin 3 → Fin 2 → ℤ)
    (inputs_fit : ∀ i t,(a i t).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (products_fit : ∀ i j t u,(a i t*a j u).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (middles_fit : ∀ i j,(a i 0*a j 1+a i 1*a j 0).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (scaled_fit : ∀ i j t,
      (FreeSurfaceTriadScaling.linearProduct (a i) (a j) t).natAbs*8<
        Navier.FreeSurface.ResidualArithmetic.capacity)
    (mode : Fin 6) :
    free_surface.complete_work.convection
      (Arrays.ofFn 3#usize (fun i => Arrays.encode 2#usize (a i)))
      (ModeLeaves.wordOfFin 6#usize mode)=
      ok (.Ok (Arrays.ofFn 2#usize (fun component =>
        Arrays.encode 3#usize (FreeSurfaceTriadScaling.convection a mode component.castSucc)))) := by
  have row_zero := Arrays.index_ofFn 3#usize (fun i => Arrays.encode 2#usize (a i)) 0#usize (by decide)
  have row_one := Arrays.index_ofFn 3#usize (fun i => Arrays.encode 2#usize (a i)) 1#usize (by decide)
  have row_two := Arrays.index_ofFn 3#usize (fun i => Arrays.encode 2#usize (a i)) 2#usize (by decide)
  change Array.index_usize (Arrays.ofFn 3#usize (fun i => Arrays.encode 2#usize (a i))) 0#usize=
    ok (Arrays.encode 2#usize (a 0)) at row_zero
  change Array.index_usize (Arrays.ofFn 3#usize (fun i => Arrays.encode 2#usize (a i))) 1#usize=
    ok (Arrays.encode 2#usize (a 1)) at row_one
  change Array.index_usize (Arrays.ofFn 3#usize (fun i => Arrays.encode 2#usize (a i))) 2#usize=
    ok (Arrays.encode 2#usize (a 2)) at row_two
  have ab := PolynomialLeaves.linear_product_encoded (a 0) (a 1)
    (inputs_fit 0) (inputs_fit 1) (products_fit 0 1) (middles_fit 0 1)
  have ac := PolynomialLeaves.linear_product_encoded (a 0) (a 2)
    (inputs_fit 0) (inputs_fit 2) (products_fit 0 2) (middles_fit 0 2)
  have bc := PolynomialLeaves.linear_product_encoded (a 1) (a 2)
    (inputs_fit 1) (inputs_fit 2) (products_fit 1 2) (middles_fit 1 2)
  have scaled_call (i j : Fin 3) (coefficient : Std.I64)
      (not_minimum : coefficient≠IScalar.min .I64) (small : coefficient.val.natAbs≤8) :
      free_surface.complete_work.scale_quadratic
        (Arrays.encode 3#usize (FreeSurfaceTriadScaling.linearProduct (a i) (a j))) coefficient=
      ok (.Ok (Arrays.encode 3#usize
        (fun t => FreeSurfaceTriadScaling.linearProduct (a i) (a j) t*coefficient.val))) := by
    have inputs : ∀ t,(FreeSurfaceTriadScaling.linearProduct (a i) (a j) t).natAbs<
        Navier.FreeSurface.ResidualArithmetic.capacity := by
      intro t
      have bound := scaled_fit i j t
      omega
    have results : ∀ t,(FreeSurfaceTriadScaling.linearProduct (a i) (a j) t*coefficient.val).natAbs<
        Navier.FreeSurface.ResidualArithmetic.capacity := by
      intro t
      rw [Int.natAbs_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ small) (scaled_fit i j t)
    exact PolynomialLeaves.scale_quadratic_encoded _ inputs coefficient not_minimum results
  have bc_neg8 := scaled_call 1 2 (-8)#i64 (by scalar_tac) (by decide +kernel)
  have bc_pos2 := scaled_call 1 2 2#i64 (by scalar_tac) (by decide +kernel)
  have ac_pos4 := scaled_call 0 2 4#i64 (by scalar_tac) (by decide +kernel)
  have ac_neg4 := scaled_call 0 2 (-4)#i64 (by scalar_tac) (by decide +kernel)
  have ab_neg4 := scaled_call 0 1 (-4)#i64 (by scalar_tac) (by decide +kernel)
  have ab_neg2 := scaled_call 0 1 (-2)#i64 (by scalar_tac) (by decide +kernel)
  have ab_pos2 := scaled_call 0 1 2#i64 (by scalar_tac) (by decide +kernel)
  have bc_neg2 := scaled_call 1 2 (-2)#i64 (by scalar_tac) (by decide +kernel)
  unfold free_surface.complete_work.convection
  rw [row_zero,bind_tc_ok,row_one,bind_tc_ok,ab,bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw [row_two,bind_tc_ok,ac,bind_tc_ok]
  simp only [bind_tc_ok]
  rw [bc,bind_tc_ok]
  simp only [bind_tc_ok,ModeLeaves.wordOfFin_val]
  fin_cases mode <;>
    simp only [bc_neg8,bc_pos2,ac_pos4,ac_neg4,ab_neg4,ab_neg2,ab_pos2,bc_neg2,
      bind_tc_ok,repeated_zero]
  all_goals
    simp [Arrays.ofFn_two,Arrays.ofFn_three,Arrays.encode,
      FreeSurfaceTriadScaling.convection,mul_comm]

end
end Navier.CompleteWork.ConvectionLeaves
