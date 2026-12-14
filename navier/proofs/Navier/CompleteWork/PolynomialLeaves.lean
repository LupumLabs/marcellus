import Navier.CompleteWork.Arrays
import Navier.CompleteWork.Scalar
import Navier.Semantics.FreeSurfaceTriadScaling

/-! Exact emitted affine-product and coefficient-scaling calls. The hypotheses
are only the explicit arithmetic capacity bounds needed for successful calls;
no physical or complete-cell interpretation is inferred from them. -/
namespace Navier.CompleteWork.PolynomialLeaves

open Aeneas Aeneas.Std Result
open NavierCompleteWorkSource
open Kernel Representation
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

theorem linear_product_encoded (a b : Fin 2 → ℤ)
    (ha : ∀ i,(a i).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hb : ∀ i,(b i).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (products : ∀ i j,(a i*b j).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (middle : (a 0*b 1+a 1*b 0).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.linear_product (Arrays.encode 2#usize a) (Arrays.encode 2#usize b)=
      ok (.Ok (Arrays.encode 3#usize
        (Navier.Semantics.FreeSurfaceTriadScaling.linearProduct a b))) := by
  have az := Arrays.index_encode 2#usize a 0#usize (by decide)
  have ao := Arrays.index_encode 2#usize a 1#usize (by decide)
  have bz := Arrays.index_encode 2#usize b 0#usize (by decide)
  have bo := Arrays.index_encode 2#usize b 1#usize (by decide)
  change Array.index_usize (Arrays.encode 2#usize a) 0#usize=ok (encodeSigned (a 0)) at az
  change Array.index_usize (Arrays.encode 2#usize a) 1#usize=ok (encodeSigned (a 1)) at ao
  change Array.index_usize (Arrays.encode 2#usize b) 0#usize=ok (encodeSigned (b 0)) at bz
  change Array.index_usize (Arrays.encode 2#usize b) 1#usize=ok (encodeSigned (b 1)) at bo
  have p01 := multiply_encoded (a 0) (b 1) (ha 0) (hb 1) .Convection
  have p10 := multiply_encoded (a 1) (b 0) (ha 1) (hb 0) .Convection
  have p00 := multiply_encoded (a 0) (b 0) (ha 0) (hb 0) .Convection
  have p11 := multiply_encoded (a 1) (b 1) (ha 1) (hb 1) .Convection
  have middle_call := add_encoded (a 0*b 1) (a 1*b 0)
    (products 0 1) (products 1 0) .Convection
  simp only [free_surface.complete_work.linear_product,az,ao,bz,bo,p01,p10,p00,p11,
    middle_call,signedResult,if_pos (products 0 1),if_pos (products 1 0),
    if_pos (products 0 0),if_pos (products 1 1),if_pos middle,
    bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rfl

theorem scale_quadratic_encoded (a : Fin 3 → ℤ)
    (ha : ∀ i,(a i).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (coefficient : Std.I64) (not_minimum : coefficient≠IScalar.min .I64)
    (result_fits : ∀ i,(a i*coefficient.val).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.scale_quadratic (Arrays.encode 3#usize a) coefficient=
      ok (.Ok (Arrays.encode 3#usize (fun i => a i*coefficient.val))) := by
  have az := Arrays.index_encode 3#usize a 0#usize (by decide)
  have ao := Arrays.index_encode 3#usize a 1#usize (by decide)
  have atwo := Arrays.index_encode 3#usize a 2#usize (by decide)
  change Array.index_usize (Arrays.encode 3#usize a) 0#usize=ok (encodeSigned (a 0)) at az
  change Array.index_usize (Arrays.encode 3#usize a) 1#usize=ok (encodeSigned (a 1)) at ao
  change Array.index_usize (Arrays.encode 3#usize a) 2#usize=ok (encodeSigned (a 2)) at atwo
  have sz := Scalar.scale_encoded (a 0) (ha 0) coefficient not_minimum .Convection
  have so := Scalar.scale_encoded (a 1) (ha 1) coefficient not_minimum .Convection
  have stwo := Scalar.scale_encoded (a 2) (ha 2) coefficient not_minimum .Convection
  simp only [free_surface.complete_work.scale_quadratic,az,ao,atwo,sz,so,stwo,
    signedResult,if_pos (result_fits 0),if_pos (result_fits 1),if_pos (result_fits 2),
    bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rfl

end
end Navier.CompleteWork.PolynomialLeaves
