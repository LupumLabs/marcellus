import Navier.CompleteWork.TensorLeaves
import Navier.CompleteWorkWitness.Moments
import Navier.CompleteWorkWitness.Loops

/-! Exact emitted signed bilinear moments, retaining every ordered pair. -/
namespace Navier.CompleteWorkWitness.Bilinear

open Aeneas Aeneas.Std Result WP
open NavierCompleteWorkSource
open Navier.CompleteWork Navier.CompleteWork.MomentLeaves
open Kernel Representation
open Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

def pairProduct (p q : FreeSurfaceTriadScaling.Polynomial) (index : Fin 225) : ℤ :=
  let positions := MomentIndex.pairChart index
  p positions.1.1 positions.1.2*q positions.2.1 positions.2.2

theorem add_bilinear_pair_encoded (p q : FreeSurfaceTriadScaling.Polynomial)
    (sum : ℤ) (index : Fin 225)
    (coefficients_fit : ∀ t d,(p t d).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (right_fit : ∀ t d,(q t d).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (sum_fits : sum.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (product_fits : (pairProduct p q index).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (term_fits : (Moments.term p q index).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (next_fits : (sum+Moments.term p q index).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.paired_witness.add_bilinear_pair (encodeSigned sum)
      (encodePolynomial p) (encodePolynomial q) (ModeLeaves.wordOfFin 225#usize index)=
      ok (.Ok (encodeSigned (sum+Moments.term p q index))) := by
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
  have row_second := Arrays.index_ofFn 3#usize (fun t => Arrays.encode 5#usize (q t)) tj tj_bound
  change Array.index_usize (Arrays.ofFn 3#usize (fun t => Arrays.encode 5#usize (p t))) ti=
    ok (Arrays.encode 5#usize (p (⟨ti.val,ti_bound⟩ : Fin 3))) at row_first
  change Array.index_usize (Arrays.ofFn 3#usize (fun t => Arrays.encode 5#usize (q t))) tj=
    ok (Arrays.encode 5#usize (q (⟨tj.val,tj_bound⟩ : Fin 3))) at row_second
  rw [ti_fin] at row_first
  rw [tj_fin] at row_second
  have entry_first := Arrays.index_encode 5#usize (p positions.1.1) ri ri_bound
  have entry_second := Arrays.index_encode 5#usize (q positions.2.1) rj rj_bound
  change Array.index_usize (Arrays.encode 5#usize (p positions.1.1)) ri=
    ok (encodeSigned (p positions.1.1 (⟨ri.val,ri_bound⟩ : Fin 5))) at entry_first
  change Array.index_usize (Arrays.encode 5#usize (q positions.2.1)) rj=
    ok (encodeSigned (q positions.2.1 (⟨rj.val,rj_bound⟩ : Fin 5))) at entry_second
  rw [ri_fin] at entry_first
  rw [rj_fin] at entry_second
  have multiplied := multiply_encoded
    (p positions.1.1 positions.1.2) (q positions.2.1 positions.2.2)
    (coefficients_fit _ _) (right_fit _ _) .Moment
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
  have weighted_value : pairProduct p q index*(weight.val:ℤ)=Moments.term p q index := by
    rw [weight_value,divisor_matches]
    rfl
  have scaled := Scalar.signed_scale_word_encoded (pairProduct p q index) product_fits weight
  have added := add_encoded sum (Moments.term p q index) sum_fits term_fits .Moment
  unfold free_surface.complete_work.paired_witness.add_bilinear_pair
  rw [first_call,bind_tc_ok,second_call,bind_tc_ok,ti_call,bind_tc_ok,ri_call,bind_tc_ok,
    tj_call,bind_tc_ok,rj_call,bind_tc_ok]
  dsimp only [encodePolynomial]
  rw [row_first,bind_tc_ok,entry_first,bind_tc_ok,row_second,bind_tc_ok,entry_second,bind_tc_ok,multiplied,bind_tc_ok]
  have product_same : pairProduct p q index=
      p positions.1.1 positions.1.2*q positions.2.1 positions.2.2 := by rfl
  rw [product_same] at product_fits scaled weighted_value
  simp only [signedResult,if_pos product_fits,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw [time_sum_call,bind_tc_ok,time_degree_call,bind_tc_ok,depth_sum_call,bind_tc_ok,
    depth_degree_call,bind_tc_ok,degree_call,bind_tc_ok,cast_call,bind_tc_ok,weight_call,bind_tc_ok,
    scaled,bind_tc_ok,weighted_value]
  simp only [if_pos term_fits,free_surface.complete_work.checked,bind_tc_ok]
  rw [added]
  simp only [signedResult,if_pos next_fits]


theorem bilinear_moment_encoded (p q : FreeSurfaceTriadScaling.Polynomial)
    (coefficients_fit : ∀ t d,(p t d).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (right_fit : ∀ t d,(q t d).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (prefixes_fit : ∀ count,count≤225 →
      (Moments.momentPrefix p q count).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (products_fit : ∀ index,(pairProduct p q index).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (terms_fit : ∀ index,(Moments.term p q index).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.paired_witness.bilinear_moment (encodePolynomial p) (encodePolynomial q)=
      ok (.Ok (encodeSigned (Moments.bilinear p q))) := by
  have calls : ∀ index : Std.Usize,index.val<225 →
      free_surface.complete_work.paired_witness.add_bilinear_pair
        (encodeSigned (Moments.momentPrefix p q index.val)) (encodePolynomial p) (encodePolynomial q) index=
      ok (.Ok (encodeSigned (Moments.momentPrefix p q (index.val+1)))) := by
    intro index inside
    let position : Fin 225 := ⟨index.val,inside⟩
    have same_word : ModeLeaves.wordOfFin 225#usize position=index := by
      apply UScalar.eq_of_val_eq
      exact ModeLeaves.wordOfFin_val 225#usize position
    have next_prefix : Moments.momentPrefix p q (index.val+1)=
        Moments.momentPrefix p q index.val+Moments.term p q position := by
      rw [Moments.prefix_succ]
      simp only [Moments.pairTerm,dif_pos inside,position]
    have next_fits : (Moments.momentPrefix p q index.val+
        Moments.term p q position).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
      rw [←next_prefix]
      exact prefixes_fit _ (by omega)
    have called := add_bilinear_pair_encoded p q (Moments.momentPrefix p q index.val) position
      coefficients_fit right_fit (prefixes_fit _ (by omega)) (products_fit position) (terms_fit position) next_fits
    rw [same_word,←next_prefix] at called
    exact called
  have complete := Loops.bilinear_accepting_prefix (encodePolynomial p) (encodePolynomial q)
    (fun count => encodeSigned (Moments.momentPrefix p q count)) 0#usize (by decide) calls
  change free_surface.complete_work.paired_witness.bilinear_moment_loop (encodePolynomial p) (encodePolynomial q)
    (.Ok (encodeSigned (Moments.momentPrefix p q 0))) 0#usize=
    ok (.Ok (encodeSigned (Moments.momentPrefix p q 225))) at complete
  rw [Moments.prefix_zero,Moments.prefix_complete] at complete
  unfold free_surface.complete_work.paired_witness.bilinear_moment
  rw [Arrays.zero_encoded]
  exact complete

theorem bilinear_moment_encoded_of_bounds (p q : FreeSurfaceTriadScaling.Polynomial)
    (P Q : ℕ) (hp : ∀ t d,(p t d).natAbs≤P) (hq : ∀ t d,(q t d).natAbs≤Q)
    (p_fits : P<Navier.FreeSurface.ResidualArithmetic.capacity)
    (q_fits : Q<Navier.FreeSurface.ResidualArithmetic.capacity)
    (prefix_bound : 225*(P*Q*151200)<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.paired_witness.bilinear_moment (encodePolynomial p) (encodePolynomial q)=
      ok (.Ok (encodeSigned (Moments.bilinear p q))) := by
  apply bilinear_moment_encoded p q
  · intro t d
    exact lt_of_le_of_lt (hp t d) p_fits
  · intro t d
    exact lt_of_le_of_lt (hq t d) q_fits
  · intro count bound
    exact lt_of_le_of_lt ((Moments.prefix_bound p q P Q count hp hq).trans
      (Nat.mul_le_mul_right _ bound)) prefix_bound
  · intro index
    have small : (pairProduct p q index).natAbs≤P*Q := by
      exact (Int.natAbs_mul _ _).le.trans (Nat.mul_le_mul (hp _ _) (hq _ _))
    apply lt_of_le_of_lt small
    exact lt_of_le_of_lt (by omega : P*Q≤225*(P*Q*151200)) prefix_bound
  · intro index
    exact lt_of_le_of_lt ((Moments.term_bound p q P Q hp hq index).trans
      (by omega : P*Q*151200≤225*(P*Q*151200))) prefix_bound

end
end Navier.CompleteWorkWitness.Bilinear
