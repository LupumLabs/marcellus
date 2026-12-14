import Navier.PoloidalCompleteWork.ProfileUpdates

/-! Finite assembly identity for the captured acceleration insertion table.
This separates scalar algebra from the checked-call/refusal proof. -/
namespace Navier.PoloidalCompleteWork.ProfileTable
open Aeneas Aeneas.Std NavierPoloidalCompleteWorkSource
open Meaning TensorScalars ProfileUpdates
open Navier.Semantics
open Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial
open Navier.Semantics.FreeSurfacePoloidalTriadTensorCoefficients
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def assembly (R Q : ℝ) (U : AffineNumerators) (V : FreeSurfacePoloidalTriadAlgebra.Coeff)
    (mode : Fin 7) : Fin 3 → AccelerationProfile :=
  match mode.val with
  | 0 => (0 : Fin 3 → AccelerationProfile)+
      coordinate 0#usize 0#usize 1#usize (V 3*Q^2*((4#i64:Std.I64).val:ℝ))+
      coordinate 0#usize 0#usize 2#usize (V 3*Q^2*(((-6)#i64:Std.I64).val:ℝ))+
      coordinate 1#usize 0#usize 1#usize (V 0*Q^2*((2#i64:Std.I64).val:ℝ))+
      coordinate 2#usize 0#usize 2#usize (V 3*Q^2*(((-2)#i64:Std.I64).val:ℝ))+
      coordinate 2#usize 0#usize 3#usize (V 3*Q^2*((2#i64:Std.I64).val:ℝ))+
      productPrefix 0#usize 2#usize (scaledProduct R U 1 2) (((-8)#i64:Std.I64).val:ℝ) 3+
      productPrefix 1#usize 2#usize (scaledProduct R U 1 2) ((2#i64:Std.I64).val:ℝ) 3
  | 1 => (0 : Fin 3 → AccelerationProfile)+
      coordinate 0#usize 0#usize 1#usize (V 1*Q^2*(((-4)#i64:Std.I64).val:ℝ))+
      productPrefix 0#usize 2#usize (scaledProduct R U 0 2) ((4#i64:Std.I64).val:ℝ) 3+
      productPrefix 0#usize 2#usize (scaledProduct R U 2 3) ((2#i64:Std.I64).val:ℝ) 3+
      productPrefix 0#usize 3#usize (scaledProduct R U 2 3) (((-2)#i64:Std.I64).val:ℝ) 3+
      productPrefix 1#usize 2#usize (scaledProduct R U 0 2) (((-4)#i64:Std.I64).val:ℝ) 3+
      productPrefix 1#usize 2#usize (scaledProduct R U 2 3) (((-3)#i64:Std.I64).val:ℝ) 3+
      productPrefix 1#usize 3#usize (scaledProduct R U 2 3) ((4#i64:Std.I64).val:ℝ) 3+
      productPrefix 2#usize 3#usize (scaledProduct R U 2 3) (((-2)#i64:Std.I64).val:ℝ) 3+
      productPrefix 2#usize 4#usize (scaledProduct R U 2 3) ((2#i64:Std.I64).val:ℝ) 3
  | 2 => (0 : Fin 3 → AccelerationProfile)+
      coordinate 0#usize 0#usize 1#usize (V 2*Q^2*(((-4)#i64:Std.I64).val:ℝ))+
      coordinate 1#usize 0#usize 1#usize (V 2*Q^2*((2#i64:Std.I64).val:ℝ))+
      productPrefix 0#usize 2#usize (scaledProduct R U 0 1) (((-4)#i64:Std.I64).val:ℝ) 3+
      productPrefix 0#usize 2#usize (scaledProduct R U 1 3) (((-2)#i64:Std.I64).val:ℝ) 3+
      productPrefix 0#usize 3#usize (scaledProduct R U 1 3) ((4#i64:Std.I64).val:ℝ) 3+
      productPrefix 1#usize 2#usize (scaledProduct R U 0 1) (((-2)#i64:Std.I64).val:ℝ) 3+
      productPrefix 2#usize 3#usize (scaledProduct R U 1 3) ((2#i64:Std.I64).val:ℝ) 3+
      productPrefix 2#usize 4#usize (scaledProduct R U 1 3) (((-2)#i64:Std.I64).val:ℝ) 3
  | 3 => (0 : Fin 3 → AccelerationProfile)+
      productPrefix 0#usize 2#usize (scaledProduct R U 0 1) (((-4)#i64:Std.I64).val:ℝ) 3+
      productPrefix 0#usize 2#usize (scaledProduct R U 1 3) ((2#i64:Std.I64).val:ℝ) 3+
      productPrefix 0#usize 3#usize (scaledProduct R U 1 3) (((-4)#i64:Std.I64).val:ℝ) 3+
      productPrefix 1#usize 2#usize (scaledProduct R U 0 1) ((2#i64:Std.I64).val:ℝ) 3+
      productPrefix 2#usize 3#usize (scaledProduct R U 1 3) (((-2)#i64:Std.I64).val:ℝ) 3+
      productPrefix 2#usize 4#usize (scaledProduct R U 1 3) ((2#i64:Std.I64).val:ℝ) 3
  | 4 => (0 : Fin 3 → AccelerationProfile)+
      productPrefix 0#usize 2#usize (scaledProduct R U 0 2) (((-4)#i64:Std.I64).val:ℝ) 3+
      productPrefix 0#usize 2#usize (scaledProduct R U 2 3) (((-6)#i64:Std.I64).val:ℝ) 3+
      productPrefix 0#usize 3#usize (scaledProduct R U 2 3) ((10#i64:Std.I64).val:ℝ) 3+
      productPrefix 1#usize 2#usize (scaledProduct R U 2 3) ((1#i64:Std.I64).val:ℝ) 3+
      productPrefix 1#usize 3#usize (scaledProduct R U 2 3) (((-2)#i64:Std.I64).val:ℝ) 3+
      productPrefix 2#usize 3#usize (scaledProduct R U 2 3) ((2#i64:Std.I64).val:ℝ) 3+
      productPrefix 2#usize 4#usize (scaledProduct R U 2 3) (((-2)#i64:Std.I64).val:ℝ) 3
  | 5 => (0 : Fin 3 → AccelerationProfile)+
      productPrefix 1#usize 2#usize (scaledProduct R U 1 2) (((-2)#i64:Std.I64).val:ℝ) 3
  | _ => (0 : Fin 3 → AccelerationProfile)+
      productPrefix 0#usize 2#usize (scaledProduct R U 3 3) ((2#i64:Std.I64).val:ℝ) 3+
      productPrefix 0#usize 3#usize (scaledProduct R U 3 3) (((-4)#i64:Std.I64).val:ℝ) 3+
      productPrefix 0#usize 4#usize (scaledProduct R U 3 3) ((3#i64:Std.I64).val:ℝ) 3+
      productPrefix 1#usize 2#usize (scaledProduct R U 0 3) ((1#i64:Std.I64).val:ℝ) 3+
      productPrefix 1#usize 3#usize (scaledProduct R U 0 3) (((-2)#i64:Std.I64).val:ℝ) 3

theorem assembly_eq (R Q : ℝ) (U : AffineNumerators)
    (V : FreeSurfacePoloidalTriadAlgebra.Coeff) (mode : Fin 7) :
    assembly R Q U V mode=(fun c => accelerationProfile R Q U V mode c) := by
  fin_cases mode <;> funext c t n <;>
    fin_cases c <;> fin_cases t <;> fin_cases n <;>
    norm_num [assembly,coordinate,productPrefix,accelerationProfile,accelerationTable,
      scaledRate,constant,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply,smul_eq_mul] <;> ring
  all_goals congr 2

end
end Navier.PoloidalCompleteWork.ProfileTable
