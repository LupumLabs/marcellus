import Navier.CompleteWork.Arrays
import Navier.CompleteWork.Scalar
import Navier.Semantics.FreeSurfaceTriadScaling

/-! Exact emitted mode amplitudes at bounded finite indices. The affine time
index has exactly two entries; the generated quadratic convection coefficient
is handled by PolynomialLeaves and is not discarded here. -/
namespace Navier.CompleteWork.ModeLeaves

open Aeneas Aeneas.Std Result
open NavierCompleteWorkSource
open Kernel Representation
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

def wordOfFin (bound : Std.Usize) (index : Fin bound.val) : Std.Usize :=
  Usize.ofNatCore index.val (Nat.lt_trans index.isLt (UScalar.hBounds bound))

theorem wordOfFin_val (bound : Std.Usize) (index : Fin bound.val) :
    (wordOfFin bound index).val=index.val := by
  simp only [wordOfFin,Usize.ofNatCore,UScalar.ofNatCore_val_eq]

private theorem index_encoded_word (count : Std.Usize) (value : Fin count.val → ℤ)
    (index : Fin count.val) :
    Array.index_usize (Arrays.encode count value) (wordOfFin count index)=
      ok (encodeSigned (value index)) := by
  have bound : (wordOfFin count index).val<count.val := by
    rw [wordOfFin_val]
    exact index.isLt
  have same : (⟨(wordOfFin count index).val,bound⟩ : Fin count.val)=index := by
    apply Fin.ext
    exact wordOfFin_val count index
  simpa only [same] using Arrays.index_encode count value (wordOfFin count index) bound

private theorem negative_two_encoded (a : ℤ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hd : (-2*a).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.scale (encodeSigned a) (-2)#i64 .Tensor=
      ok (.Ok (encodeSigned (-2*a))) := by
  rw [Scalar.scale_encoded a ha (-2)#i64 (by scalar_tac) .Tensor]
  have value : a*((-2)#i64 : Std.I64).val=-2*a := by
    change a*(-2)=-2*a
    ring
  rw [value]
  simp only [signedResult,if_pos hd]

theorem mode_vector_encoded (a : Fin 3 → ℤ)
    (ha : ∀ i,(a i).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (doubles : ∀ i,(-2*a i).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (mode : Fin 6) (component : Fin 3) :
    free_surface.complete_work.mode_vector (Arrays.encode 3#usize a)
      (wordOfFin 6#usize mode) (wordOfFin 3#usize component)=
      ok (.Ok (encodeSigned (Navier.Semantics.FreeSurfaceTriadScaling.amplitude a mode component))) := by
  have az := Arrays.index_encode 3#usize a 0#usize (by decide)
  have ao := Arrays.index_encode 3#usize a 1#usize (by decide)
  have atwo := Arrays.index_encode 3#usize a 2#usize (by decide)
  change Array.index_usize (Arrays.encode 3#usize a) 0#usize=ok (encodeSigned (a 0)) at az
  change Array.index_usize (Arrays.encode 3#usize a) 1#usize=ok (encodeSigned (a 1)) at ao
  change Array.index_usize (Arrays.encode 3#usize a) 2#usize=ok (encodeSigned (a 2)) at atwo
  have scale_one := negative_two_encoded (a 1) (ha 1) (doubles 1)
  have scale_two := negative_two_encoded (a 2) (ha 2) (doubles 2)
  fin_cases mode <;> fin_cases component <;>
    simp [free_surface.complete_work.mode_vector,wordOfFin_val,
      Navier.Semantics.FreeSurfaceTriadScaling.amplitude,az,ao,atwo,
      scale_one,scale_two,Scalar.clone_encoded,Arrays.zero_encoded,
      core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]

theorem affine_mode_encoded (a : Fin 3 → Fin 2 → ℤ)
    (ha : ∀ i t,(a i t).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (doubles : ∀ i t,(-2*a i t).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (mode : Fin 6) (component : Fin 3) (time : Fin 2) :
    free_surface.complete_work.affine_mode
      (Arrays.ofFn 3#usize (fun i => Arrays.encode 2#usize (a i)))
      (wordOfFin 6#usize mode) (wordOfFin 3#usize component) (wordOfFin 2#usize time)=
      ok (.Ok (encodeSigned
        (Navier.Semantics.FreeSurfaceTriadScaling.amplitude (fun i => a i time) mode component))) := by
  have row_zero := Arrays.index_ofFn 3#usize (fun i => Arrays.encode 2#usize (a i)) 0#usize (by decide)
  have row_one := Arrays.index_ofFn 3#usize (fun i => Arrays.encode 2#usize (a i)) 1#usize (by decide)
  have row_two := Arrays.index_ofFn 3#usize (fun i => Arrays.encode 2#usize (a i)) 2#usize (by decide)
  change Array.index_usize (Arrays.ofFn 3#usize (fun i => Arrays.encode 2#usize (a i))) 0#usize=
    ok (Arrays.encode 2#usize (a 0)) at row_zero
  change Array.index_usize (Arrays.ofFn 3#usize (fun i => Arrays.encode 2#usize (a i))) 1#usize=
    ok (Arrays.encode 2#usize (a 1)) at row_one
  change Array.index_usize (Arrays.ofFn 3#usize (fun i => Arrays.encode 2#usize (a i))) 2#usize=
    ok (Arrays.encode 2#usize (a 2)) at row_two
  have at_zero := index_encoded_word 2#usize (a 0) time
  have at_one := index_encoded_word 2#usize (a 1) time
  have at_two := index_encoded_word 2#usize (a 2) time
  have scale_one := negative_two_encoded (a 1 time) (ha 1 time) (doubles 1 time)
  have scale_two := negative_two_encoded (a 2 time) (ha 2 time) (doubles 2 time)
  fin_cases mode <;> fin_cases component <;>
    simp [free_surface.complete_work.affine_mode,wordOfFin_val,
      Navier.Semantics.FreeSurfaceTriadScaling.amplitude,row_zero,row_one,row_two,
      at_zero,at_one,at_two,scale_one,scale_two,Scalar.clone_encoded,Arrays.zero_encoded,
      core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]

end
end Navier.CompleteWork.ModeLeaves
