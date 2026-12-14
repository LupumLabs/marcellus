import Navier.CompleteWork.ModeLeaves
import Navier.CompleteWork.MomentBounds
import Navier.CompleteWork.FixedMomentLoops

/-! Actual signed moment leaves and their complete 225-step composition.
All arithmetic-capacity premises concern exact finite integers. The source
refusal behavior is unchanged; no residual norm or physical admission is a
premise or a conclusion of these call equations. -/
namespace Navier.CompleteWork.MomentLeaves

open Aeneas Aeneas.Std Result WP
open NavierCompleteWorkSource
open Kernel Representation
open Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

def encodePolynomial (p : FreeSurfaceTriadScaling.Polynomial) :
    free_surface.complete_work.TensorPolynomial :=
  ⟨Arrays.ofFn 3#usize (fun t => Arrays.encode 5#usize (p t))⟩

def pairProduct (p : FreeSurfaceTriadScaling.Polynomial) (index : Fin 225) : ℤ :=
  let positions := MomentIndex.pairChart index
  p positions.1.1 positions.1.2*p positions.2.1 positions.2.2

theorem add_square_pair_encoded (p : FreeSurfaceTriadScaling.Polynomial)
    (sum : ℤ) (index : Fin 225)
    (coefficients_fit : ∀ t d,(p t d).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (sum_fits : sum.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (product_fits : (pairProduct p index).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (term_fits : (MomentIndex.momentTerm p index).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (next_fits : (sum+MomentIndex.momentTerm p index).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.TensorPolynomial.add_square_pair (encodePolynomial p)
      (encodeSigned sum) (ModeLeaves.wordOfFin 225#usize index)=
      ok (.Ok (encodeSigned (sum+MomentIndex.momentTerm p index))) := by
  let word := ModeLeaves.wordOfFin 225#usize index
  have word_value : word.val=index.val := ModeLeaves.wordOfFin_val 225#usize index
  obtain ⟨first,first_call,first_value⟩ := spec_imp_exists
    (Usize.div_spec (x:=word) (y:=15#usize) (by decide))
  obtain ⟨second,second_call,second_value⟩ := spec_imp_exists
    (Usize.rem_spec (x:=word) (y:=15#usize) (by decide))
  obtain ⟨ti,ti_call,ti_value⟩ := spec_imp_exists
    (Usize.div_spec (x:=first) (y:=5#usize) (by decide))
  obtain ⟨ri,ri_call,ri_value⟩ := spec_imp_exists
    (Usize.rem_spec (x:=first) (y:=5#usize) (by decide))
  obtain ⟨tj,tj_call,tj_value⟩ := spec_imp_exists
    (Usize.div_spec (x:=second) (y:=5#usize) (by decide))
  obtain ⟨rj,rj_call,rj_value⟩ := spec_imp_exists
    (Usize.rem_spec (x:=second) (y:=5#usize) (by decide))
  change first.val=word.val/15 at first_value
  change second.val=word.val%15 at second_value
  change ti.val=first.val/5 at ti_value
  change ri.val=first.val%5 at ri_value
  change tj.val=second.val/5 at tj_value
  change rj.val=second.val%5 at rj_value
  have ti_bound : ti.val<3 := by have := index.isLt; omega
  have ri_bound : ri.val<5 := by omega
  have tj_bound : tj.val<3 := by omega
  have rj_bound : rj.val<5 := by omega
  let positions := MomentIndex.pairChart index
  have chart := MomentIndex.pairChart_values index
  have ti_fin : (⟨ti.val,ti_bound⟩ : Fin 3)=positions.1.1 := by
    apply Fin.ext
    dsimp only [positions]
    rw [chart.1]
    omega
  have ri_fin : (⟨ri.val,ri_bound⟩ : Fin 5)=positions.1.2 := by
    apply Fin.ext
    dsimp only [positions]
    rw [chart.2.1]
    omega
  have tj_fin : (⟨tj.val,tj_bound⟩ : Fin 3)=positions.2.1 := by
    apply Fin.ext
    dsimp only [positions]
    rw [chart.2.2.1]
    omega
  have rj_fin : (⟨rj.val,rj_bound⟩ : Fin 5)=positions.2.2 := by
    apply Fin.ext
    dsimp only [positions]
    rw [chart.2.2.2]
    omega
  have row_first := Arrays.index_ofFn 3#usize (fun t => Arrays.encode 5#usize (p t)) ti ti_bound
  have row_second := Arrays.index_ofFn 3#usize (fun t => Arrays.encode 5#usize (p t)) tj tj_bound
  change Array.index_usize (Arrays.ofFn 3#usize (fun t => Arrays.encode 5#usize (p t))) ti=
    ok (Arrays.encode 5#usize (p (⟨ti.val,ti_bound⟩ : Fin 3))) at row_first
  change Array.index_usize (Arrays.ofFn 3#usize (fun t => Arrays.encode 5#usize (p t))) tj=
    ok (Arrays.encode 5#usize (p (⟨tj.val,tj_bound⟩ : Fin 3))) at row_second
  rw [ti_fin] at row_first
  rw [tj_fin] at row_second
  have entry_first := Arrays.index_encode 5#usize (p positions.1.1) ri ri_bound
  have entry_second := Arrays.index_encode 5#usize (p positions.2.1) rj rj_bound
  change Array.index_usize (Arrays.encode 5#usize (p positions.1.1)) ri=
    ok (encodeSigned (p positions.1.1 (⟨ri.val,ri_bound⟩ : Fin 5))) at entry_first
  change Array.index_usize (Arrays.encode 5#usize (p positions.2.1)) rj=
    ok (encodeSigned (p positions.2.1 (⟨rj.val,rj_bound⟩ : Fin 5))) at entry_second
  rw [ri_fin] at entry_first
  rw [rj_fin] at entry_second
  have multiplied := multiply_encoded
    (p positions.1.1 positions.1.2) (p positions.2.1 positions.2.2)
    (coefficients_fit _ _) (coefficients_fit _ _) .Moment
  obtain ⟨time_sum,time_sum_call,time_sum_value⟩ := spec_imp_exists
    (Usize.add_spec (x:=ti) (y:=tj) (by scalar_tac))
  obtain ⟨time_degree,time_degree_call,time_degree_value⟩ := spec_imp_exists
    (Usize.add_spec (x:=time_sum) (y:=1#usize) (by scalar_tac))
  obtain ⟨depth_sum,depth_sum_call,depth_sum_value⟩ := spec_imp_exists
    (Usize.add_spec (x:=ri) (y:=rj) (by scalar_tac))
  obtain ⟨depth_degree,depth_degree_call,depth_degree_value⟩ := spec_imp_exists
    (Usize.add_spec (x:=depth_sum) (y:=1#usize) (by scalar_tac))
  have degree_bound : time_degree.val*depth_degree.val≤45 := by
    exact Nat.mul_le_mul (by scalar_tac : time_degree.val≤5)
      (by scalar_tac : depth_degree.val≤9)
  have degree_positive : 0<time_degree.val*depth_degree.val := by
    exact Nat.mul_pos (by scalar_tac) (by scalar_tac)
  obtain ⟨degree,degree_call,degree_value⟩ := spec_imp_exists
    (Usize.mul_spec (x:=time_degree) (y:=depth_degree) (by scalar_tac))
  obtain ⟨divisor,cast_call,divisor_value⟩ := spec_imp_exists
    (UScalar.cast_inBounds_spec .U64 degree (by scalar_tac))
  obtain ⟨weight,weight_call,weight_value⟩ := spec_imp_exists
    (U64.div_spec (x:=free_surface.complete_work.MOMENT_LCM) (y:=divisor) (by scalar_tac))
  have lcm_value : free_surface.complete_work.MOMENT_LCM.val=151200 := by
    unfold free_surface.complete_work.MOMENT_LCM
    rfl
  rw [lcm_value] at weight_value
  have divisor_matches : divisor.val=FreeSurfaceTriadScaling.momentDenominator
      positions.1.1 positions.1.2 positions.2.1 positions.2.2 := by
    change divisor.val=(positions.1.1.val+positions.2.1.val+1)*
      (positions.1.2.val+positions.2.2.val+1)
    have a := congrArg Fin.val ti_fin
    have b := congrArg Fin.val ri_fin
    have c := congrArg Fin.val tj_fin
    have d := congrArg Fin.val rj_fin
    scalar_tac
  have weighted_value : pairProduct p index*(weight.val:ℤ)=MomentIndex.momentTerm p index := by
    rw [weight_value,divisor_matches]
    rfl
  have scaled := Scalar.signed_scale_word_encoded (pairProduct p index) product_fits weight
  have added := add_encoded sum (MomentIndex.momentTerm p index) sum_fits term_fits .Moment
  unfold free_surface.complete_work.TensorPolynomial.add_square_pair
  rw [first_call,bind_tc_ok,second_call,bind_tc_ok,ti_call,bind_tc_ok,ri_call,bind_tc_ok,
    tj_call,bind_tc_ok,rj_call,bind_tc_ok]
  dsimp only [encodePolynomial]
  rw [row_first,bind_tc_ok,entry_first,bind_tc_ok,row_second,bind_tc_ok,entry_second,bind_tc_ok,multiplied,bind_tc_ok]
  have product_same : pairProduct p index=
      p positions.1.1 positions.1.2*p positions.2.1 positions.2.2 := by rfl
  rw [product_same] at product_fits scaled weighted_value
  simp only [signedResult,if_pos product_fits,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw [time_sum_call,bind_tc_ok,time_degree_call,bind_tc_ok,depth_sum_call,bind_tc_ok,
    depth_degree_call,bind_tc_ok,degree_call,bind_tc_ok,cast_call,bind_tc_ok,weight_call,bind_tc_ok,
    scaled,bind_tc_ok,weighted_value]
  simp only [if_pos term_fits,free_surface.complete_work.checked,bind_tc_ok]
  rw [added]
  simp only [signedResult,if_pos next_fits]


theorem square_moment_encoded (p : FreeSurfaceTriadScaling.Polynomial)
    (coefficients_fit : ∀ t d,(p t d).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (prefixes_fit : ∀ count,count≤225 →
      (MomentIndex.momentPrefix p count).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (products_fit : ∀ index,(pairProduct p index).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (terms_fit : ∀ index,(MomentIndex.momentTerm p index).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.TensorPolynomial.square_moment (encodePolynomial p)=
      ok (.Ok (encodeSigned (FreeSurfaceTriadScaling.squareMomentNum p))) := by
  have calls : ∀ index : Std.Usize,index.val<225 →
      free_surface.complete_work.TensorPolynomial.add_square_pair (encodePolynomial p)
        (encodeSigned (MomentIndex.momentPrefix p index.val)) index=
      ok (.Ok (encodeSigned (MomentIndex.momentPrefix p (index.val+1)))) := by
    intro index inside
    let position : Fin 225 := ⟨index.val,inside⟩
    have same_word : ModeLeaves.wordOfFin 225#usize position=index := by
      apply UScalar.eq_of_val_eq
      exact ModeLeaves.wordOfFin_val 225#usize position
    have next_prefix : MomentIndex.momentPrefix p (index.val+1)=
        MomentIndex.momentPrefix p index.val+MomentIndex.momentTerm p position := by
      rw [MomentIndex.momentPrefix_succ]
      simp only [MomentIndex.pairTerm,dif_pos inside,position]
    have next_fits : (MomentIndex.momentPrefix p index.val+
        MomentIndex.momentTerm p position).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
      rw [←next_prefix]
      exact prefixes_fit _ (by omega)
    have called := add_square_pair_encoded p (MomentIndex.momentPrefix p index.val) position
      coefficients_fit (prefixes_fit _ (by omega)) (products_fit position) (terms_fit position) next_fits
    rw [same_word,←next_prefix] at called
    exact called
  have complete := FixedMomentLoops.square_moment_accepting_prefix (encodePolynomial p)
    (fun count => encodeSigned (MomentIndex.momentPrefix p count)) 0#usize (by decide) calls
  change free_surface.complete_work.TensorPolynomial.square_moment_loop (encodePolynomial p)
    (.Ok (encodeSigned (MomentIndex.momentPrefix p 0))) 0#usize=
    ok (.Ok (encodeSigned (MomentIndex.momentPrefix p 225))) at complete
  rw [MomentIndex.momentPrefix_zero,MomentIndex.momentPrefix_complete] at complete
  unfold free_surface.complete_work.TensorPolynomial.square_moment
  rw [Arrays.zero_encoded]
  exact complete


theorem square_moment_encoded_of_bound (p : FreeSurfaceTriadScaling.Polynomial) (B : ℕ)
    (bounded : ∀ t d,(p t d).natAbs≤B)
    (coefficient_fits : B<Navier.FreeSurface.ResidualArithmetic.capacity)
    (prefix_majorant_fits : 225*(B*B*151200)<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.TensorPolynomial.square_moment (encodePolynomial p)=
      ok (.Ok (encodeSigned (FreeSurfaceTriadScaling.squareMomentNum p))) := by
  apply square_moment_encoded p
  · intro t d
    exact lt_of_le_of_lt (bounded t d) coefficient_fits
  · intro count inside
    exact lt_of_le_of_lt ((MomentBounds.momentPrefix_natAbs_le p B count bounded).trans
      (Nat.mul_le_mul_right _ inside)) prefix_majorant_fits
  · intro index
    have product_bound : (pairProduct p index).natAbs≤B*B :=
      MomentBounds.ordered_product_natAbs_le p B bounded index
    exact lt_of_le_of_lt (product_bound.trans
      ((Nat.le_mul_of_pos_right (B*B) (by decide : 0<151200)).trans
        (Nat.le_mul_of_pos_left (B*B*151200) (by decide : 0<225)))) prefix_majorant_fits
  · intro index
    exact lt_of_le_of_lt ((MomentBounds.momentTerm_natAbs_le p B bounded index).trans
      (Nat.le_mul_of_pos_left (B*B*151200) (by decide : 0<225))) prefix_majorant_fits

end
end Navier.CompleteWork.MomentLeaves
