import Navier.CompleteWork.MomentLeaves

/-! Exact tensor storage updates in the emitted producing program. Every
constructed polynomial retains all three time and five depth slots. A write
outside that support is a typed refusal and leaves storage unchanged. -/
namespace Navier.CompleteWork.TensorLeaves

open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource
open Kernel Representation
open Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

def inserted (p : FreeSurfaceTriadScaling.Polynomial) (time : Fin 3) (depth : Fin 5)
    (value : ℤ) : FreeSurfaceTriadScaling.Polynomial :=
  fun t d => if t=time ∧ d=depth then p t d+value else p t d

private theorem index_word {α : Type} (count : Std.Usize) (value : Fin count.val → α)
    (index : Fin count.val) :
    Array.index_usize (Arrays.ofFn count value) (ModeLeaves.wordOfFin count index)=
      ok (value index) := by
  have inside : (ModeLeaves.wordOfFin count index).val<count.val := by
    rw [ModeLeaves.wordOfFin_val]
    exact index.isLt
  have same : (⟨(ModeLeaves.wordOfFin count index).val,inside⟩ : Fin count.val)=index := by
    apply Fin.ext
    exact ModeLeaves.wordOfFin_val count index
  simpa only [same] using Arrays.index_ofFn count value (ModeLeaves.wordOfFin count index) inside

private theorem update_eq_set {α : Type} (count : Std.Usize) (row : Array α count)
    (index : Std.Usize) (replacement : α) (inside : index.val<count.val) :
    Array.update row index replacement=ok (row.set index replacement) := by
  obtain ⟨updated,called,same⟩ := spec_imp_exists
    (Array.update_spec row index replacement (by simpa only [Array.length,Array.length_eq] using inside))
  simpa only [same] using called

private theorem coefficients_set (p : FreeSurfaceTriadScaling.Polynomial)
    (time : Fin 3) (depth : Fin 5) (value : ℤ) :
    (Arrays.ofFn 3#usize (fun t => Arrays.encode 5#usize (p t))).set
      (ModeLeaves.wordOfFin 3#usize time)
      ((Arrays.encode 5#usize (p time)).set (ModeLeaves.wordOfFin 5#usize depth)
        (encodeSigned (p time depth+value)))=
    (MomentLeaves.encodePolynomial (inserted p time depth value)).coefficients := by
  have set_row :
      (Arrays.encode 5#usize (p time)).set (ModeLeaves.wordOfFin 5#usize depth)
        (encodeSigned (p time depth+value))=
      Arrays.encode 5#usize (inserted p time depth value time) := by
    dsimp only [Arrays.encode]
    rw [Arrays.set_ofFn]
    have entries : (fun d : Fin 5 =>
        if d.val=(ModeLeaves.wordOfFin 5#usize depth).val then encodeSigned (p time depth+value)
        else encodeSigned (p time d))=
        (fun d : Fin 5 => encodeSigned (inserted p time depth value time d)) := by
      funext d
      by_cases same_depth : d=depth
      · subst d
        simp [ModeLeaves.wordOfFin_val,inserted]
      · have different_values : d.val≠depth.val := fun same => same_depth (Fin.ext same)
        simp [ModeLeaves.wordOfFin_val,inserted,same_depth,different_values]
    exact congrArg (Arrays.ofFn 5#usize) entries
  dsimp only [MomentLeaves.encodePolynomial]
  rw [Arrays.set_ofFn]
  have rows : (fun t : Fin 3 =>
      if t.val=(ModeLeaves.wordOfFin 3#usize time).val then
        (Arrays.encode 5#usize (p time)).set (ModeLeaves.wordOfFin 5#usize depth)
          (encodeSigned (p time depth+value)) else Arrays.encode 5#usize (p t))=
      (fun t : Fin 3 => Arrays.encode 5#usize (inserted p time depth value t)) := by
    funext t
    by_cases same_time : t=time
    · subst t
      simpa only [ModeLeaves.wordOfFin_val,ite_true,eq_self] using set_row
    · have different_values : t.val≠time.val := fun same => same_time (Fin.ext same)
      simp only [ModeLeaves.wordOfFin_val,if_neg different_values]
      apply congrArg (Arrays.encode 5#usize)
      funext d
      have outside : ¬(t=time ∧ d=depth) := fun same => same_time same.1
      simp only [inserted,if_neg outside]
  exact congrArg (Arrays.ofFn 3#usize) rows

theorem zero_encoded :
    free_surface.complete_work.TensorPolynomial.zero=
      ok (MomentLeaves.encodePolynomial (fun _ _ => 0)) := by
  have zero := Arrays.zero_encoded
  unfold free_surface.complete_work.arithmetic.Signed.ZERO reference.Register.ZERO at zero
  unfold free_surface.complete_work.TensorPolynomial.zero
  dsimp only
  simp only [zero]
  rfl

theorem insert_encoded (p : FreeSurfaceTriadScaling.Polynomial)
    (time : Fin 3) (depth : Fin 5) (value : ℤ)
    (point_fits : (p time depth).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (value_fits : value.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (sum_fits : (p time depth+value).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.TensorPolynomial.insert (MomentLeaves.encodePolynomial p)
      (ModeLeaves.wordOfFin 3#usize time) (ModeLeaves.wordOfFin 5#usize depth) (encodeSigned value)=
      ok (.Ok (),MomentLeaves.encodePolynomial (inserted p time depth value)) := by
  have time_value := ModeLeaves.wordOfFin_val 3#usize time
  have depth_value := ModeLeaves.wordOfFin_val 5#usize depth
  have time_inside := time.isLt
  have depth_inside := depth.isLt
  have admitted_time : ¬ModeLeaves.wordOfFin 3#usize time≥3#usize := by scalar_tac
  have admitted_depth : ¬ModeLeaves.wordOfFin 5#usize depth≥5#usize := by scalar_tac
  have row_call := index_word 3#usize (fun t => Arrays.encode 5#usize (p t)) time
  have entry_call := index_word 5#usize (fun d => encodeSigned (p time d)) depth
  change Array.index_usize (Arrays.encode 5#usize (p time)) (ModeLeaves.wordOfFin 5#usize depth)=
    ok (encodeSigned (p time depth)) at entry_call
  have sum_call := add_encoded (p time depth) value point_fits value_fits .Tensor
  have updated := update_eq_set 5#usize (Arrays.encode 5#usize (p time))
    (ModeLeaves.wordOfFin 5#usize depth) (encodeSigned (p time depth+value)) (by scalar_tac)
  unfold free_surface.complete_work.TensorPolynomial.insert
  rw [if_neg admitted_time,if_neg admitted_depth]
  dsimp only [MomentLeaves.encodePolynomial]
  rw [row_call,bind_tc_ok,entry_call,bind_tc_ok,sum_call,bind_tc_ok]
  simp only [signedResult,if_pos sum_fits,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw [Array.index_mut_usize,row_call,bind_tc_ok,bind_tc_ok]
  change (do
    let row ← (Arrays.encode 5#usize (p time)).update (ModeLeaves.wordOfFin 5#usize depth)
      (encodeSigned (p time depth+value))
    ok (core.result.Result.Ok (), ({ coefficients := ((Arrays.ofFn 3#usize (fun t => Arrays.encode 5#usize (p t))).set
      (ModeLeaves.wordOfFin 3#usize time) row) } : free_surface.complete_work.TensorPolynomial)))=
    ok (core.result.Result.Ok (),MomentLeaves.encodePolynomial (inserted p time depth value))
  rw [updated,bind_tc_ok]
  rw [coefficients_set]

theorem insert_time_outside_support (self : free_surface.complete_work.TensorPolynomial)
    (time depth : Std.Usize) (value : Signed) (outside : 3≤time.val) :
    free_surface.complete_work.TensorPolynomial.insert self time depth value=
      ok (.Err .PolynomialBandwidth,self) := by
  have outside_word : time≥3#usize := by scalar_tac
  simp only [free_surface.complete_work.TensorPolynomial.insert,if_pos outside_word]

theorem insert_depth_outside_support (self : free_surface.complete_work.TensorPolynomial)
    (time depth : Std.Usize) (value : Signed) (inside : time.val<3) (outside : 5≤depth.val) :
    free_surface.complete_work.TensorPolynomial.insert self time depth value=
      ok (.Err .PolynomialBandwidth,self) := by
  have inside_word : ¬time≥3#usize := by scalar_tac
  have outside_word : depth≥5#usize := by scalar_tac
  simp only [free_surface.complete_work.TensorPolynomial.insert,if_neg inside_word,if_pos outside_word]

end
end Navier.CompleteWork.TensorLeaves
