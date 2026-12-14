import Navier.CompleteWork.TensorBuild

/-! Actual nine-component and six-mode source sums, with every signed
prefix retained. No final-only bound substitutes for the serial additions. -/
namespace Navier.CompleteWork.TensorMomentLeaves

open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource
open Kernel Representation Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096
noncomputable section

private theorem mode_capacity :
    9*(225*(TensorUniversalBounds.tensorCoefficientBound*TensorUniversalBounds.tensorCoefficientBound*151200))<
      Navier.FreeSurface.ResidualArithmetic.capacity := by
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0<6))
    TensorUniversalBounds.moment_prefix_capacity

private theorem square_capacity :
    225*(TensorUniversalBounds.tensorCoefficientBound*TensorUniversalBounds.tensorCoefficientBound*151200)<
      Navier.FreeSurface.ResidualArithmetic.capacity := by
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0<9)) mode_capacity

private theorem phase_bounds_of_selected (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen B : ℕ)
    (selected : ∀ i j mode t d,(TensorMomentIndex.tensorPolynomial a D dtNum dtDen i j mode t d).natAbs≤B) :
    ∀ i j mode t d,
      (FreeSurfaceTriadScaling.cosineNum a D dtNum dtDen i j mode t d).natAbs≤B ∧
      (FreeSurfaceTriadScaling.sineNum a D dtNum dtDen i j mode t d).natAbs≤B := by
  intro i j mode t d
  by_cases both : i=2 ∧ j=2
  · have not_cross : ¬((i=2 ∨ j=2) ∧ ¬(i=2 ∧ j=2)) := fun h => h.2 both
    have selected_cosine := selected i j mode t d
    simp only [TensorMomentIndex.tensorPolynomial,if_neg not_cross] at selected_cosine
    exact ⟨selected_cosine,by simp only [FreeSurfaceTriadScaling.sineNum,if_pos both,Int.natAbs_zero,Nat.zero_le]⟩
  · by_cases cross : i=2 ∨ j=2
    · have is_cross : (i=2 ∨ j=2) ∧ ¬(i=2 ∧ j=2) := ⟨cross,both⟩
      have selected_sine := selected i j mode t d
      simp only [TensorMomentIndex.tensorPolynomial,if_pos is_cross] at selected_sine
      exact ⟨by simp only [FreeSurfaceTriadScaling.cosineNum,if_neg both,if_pos cross,Int.natAbs_zero,Nat.zero_le],selected_sine⟩
    · have not_cross : ¬((i=2 ∨ j=2) ∧ ¬(i=2 ∧ j=2)) := fun h => cross h.1
      have selected_cosine := selected i j mode t d
      simp only [TensorMomentIndex.tensorPolynomial,if_neg not_cross] at selected_cosine
      exact ⟨selected_cosine,by simp only [FreeSurfaceTriadScaling.sineNum,if_neg both,if_neg cross,Int.natAbs_zero,Nat.zero_le]⟩

theorem tensor_polynomials_bounded (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ)
    (affine_bound : ∀ k t,(TensorModel.affineInput a D dtNum dtDen k t).natAbs<2^457)
    (rate_bound : ∀ k,(FreeSurfaceTriadScaling.rateNum a D k).natAbs<2^393)
    (D_small : D<2^192) (dtDen_small : dtDen<2^64) :
    ∀ i j mode t d,
      (FreeSurfaceTriadScaling.cosineNum a D dtNum dtDen i j mode t d).natAbs≤TensorUniversalBounds.tensorCoefficientBound ∧
      (FreeSurfaceTriadScaling.sineNum a D dtNum dtDen i j mode t d).natAbs≤TensorUniversalBounds.tensorCoefficientBound := by
  apply phase_bounds_of_selected
  intro i j mode t d
  have a_bound : ∀ k t,(TensorModel.affineInput a D dtNum dtDen k t).natAbs≤2^918 := by
    intro k t
    exact le_trans (Nat.le_of_lt (affine_bound k t)) (by norm_num)
  have r_bound : ∀ k,(FreeSurfaceTriadScaling.rateNum a D k).natAbs≤2^918 := by
    intro k
    exact le_trans (Nat.le_of_lt (rate_bound k)) (by norm_num)
  have n_bound : ∀ k t,(TensorModel.nonlinearInput a D dtNum dtDen mode k t).natAbs≤2^918 := by
    intro k t
    exact Nat.le_of_lt (TensorUniversalBounds.convection_lt_pow918 _ affine_bound mode k.castSucc t)
  have bounded := TensorGrowth.component_bounded_universal _ _ _ mode i j _ _ a_bound r_bound n_bound
    (TensorUniversalBounds.rateDen_lt_pow389 D D_small)
    (TensorUniversalBounds.affineDen_lt_pow453 D dtDen D_small dtDen_small)
  rw [TensorModel.component_eq_tensorPolynomial] at bounded
  exact bounded t d

theorem tensor_component_scaling_encoded (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ)
    (affine_bound : ∀ k t,(TensorModel.affineInput a D dtNum dtDen k t).natAbs<2^457)
    (rate_bound : ∀ k,(FreeSurfaceTriadScaling.rateNum a D k).natAbs<2^393)
    (D_small : D<2^192) (dtDen_small : dtDen<2^64) (mode : Fin 6) (i j : Fin 3) :
    free_surface.complete_work.tensor_component
      (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (TensorModel.affineInput a D dtNum dtDen k)))
      (Arrays.encode 3#usize (FreeSurfaceTriadScaling.rateNum a D))
      (Arrays.ofFn 2#usize (fun k => Arrays.encode 3#usize (TensorModel.nonlinearInput a D dtNum dtDen mode k)))
      (ModeLeaves.wordOfFin 6#usize mode) (ModeLeaves.wordOfFin 3#usize i) (ModeLeaves.wordOfFin 3#usize j)
      (encodeNat (FreeSurfaceTriadScaling.rateDen D)) (encodeNat (FreeSurfaceTriadScaling.affineDen D dtDen))=
      ok (.Ok (MomentLeaves.encodePolynomial (TensorMomentIndex.tensorPolynomial a D dtNum dtDen i j mode))) := by
  have a_bound : ∀ k t,(TensorModel.affineInput a D dtNum dtDen k t).natAbs≤2^918 := by
    intro k t
    exact le_trans (Nat.le_of_lt (affine_bound k t)) (by norm_num)
  have r_bound : ∀ k,(FreeSurfaceTriadScaling.rateNum a D k).natAbs≤2^918 := by
    intro k
    exact le_trans (Nat.le_of_lt (rate_bound k)) (by norm_num)
  have n_bound : ∀ k t,(TensorModel.nonlinearInput a D dtNum dtDen mode k t).natAbs≤2^918 := by
    intro k t
    exact Nat.le_of_lt (TensorUniversalBounds.convection_lt_pow918 _ affine_bound mode k.castSucc t)
  have called := TensorBuild.tensor_component_encoded _ _ _ mode i j _ _ a_bound r_bound n_bound
    (TensorUniversalBounds.rateDen_lt_pow389 D D_small)
    (TensorUniversalBounds.affineDen_lt_pow453 D dtDen D_small dtDen_small)
  rw [TensorModel.component_eq_tensorPolynomial] at called
  exact called

theorem add_component_moment_encoded (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ)
    (affine_bound : ∀ k t,(TensorModel.affineInput a D dtNum dtDen k t).natAbs<2^457)
    (rate_bound : ∀ k,(FreeSurfaceTriadScaling.rateNum a D k).natAbs<2^393)
    (D_small : D<2^192) (dtDen_small : dtDen<2^64)
    (mode : Fin 6) (component : Fin 9) (moment : ℤ)
    (moment_fits : moment.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (next_fits : (moment+TensorMomentIndex.componentTerm a D dtNum dtDen mode component).natAbs<
      Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.add_component_moment (encodeSigned moment)
      (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (TensorModel.affineInput a D dtNum dtDen k)))
      (Arrays.encode 3#usize (FreeSurfaceTriadScaling.rateNum a D))
      (Arrays.ofFn 2#usize (fun k => Arrays.encode 3#usize (TensorModel.nonlinearInput a D dtNum dtDen mode k)))
      (ModeLeaves.wordOfFin 6#usize mode) (ModeLeaves.wordOfFin 9#usize component)
      (encodeNat (FreeSurfaceTriadScaling.rateDen D)) (encodeNat (FreeSurfaceTriadScaling.affineDen D dtDen))=
      ok (.Ok (encodeSigned (moment+TensorMomentIndex.componentTerm a D dtNum dtDen mode component))) := by
  let i := (TensorMomentIndex.componentChart component).1
  let j := (TensorMomentIndex.componentChart component).2
  let polynomial := TensorMomentIndex.tensorPolynomial a D dtNum dtDen i j mode
  have tensor := tensor_component_scaling_encoded a D dtNum dtDen affine_bound rate_bound D_small dtDen_small mode i j
  have bounded : ∀ t d,(polynomial t d).natAbs≤TensorUniversalBounds.tensorCoefficientBound := by
    intro t d
    exact TensorMomentIndex.tensorPolynomial_natAbs_le a D dtNum dtDen _
      (tensor_polynomials_bounded a D dtNum dtDen affine_bound rate_bound D_small dtDen_small) i j mode t d
  have room := TensorUniversalBounds.moment_prefix_capacity
  have coefficient_fits := TensorUniversalBounds.tensor_step_capacity.2
  have prefix_fits : 225*(TensorUniversalBounds.tensorCoefficientBound*TensorUniversalBounds.tensorCoefficientBound*151200)<
      Navier.FreeSurface.ResidualArithmetic.capacity := square_capacity
  have square := MomentLeaves.square_moment_encoded_of_bound polynomial _ bounded coefficient_fits prefix_fits
  have term_fits : (TensorMomentIndex.componentTerm a D dtNum dtDen mode component).natAbs<
      Navier.FreeSurface.ResidualArithmetic.capacity := by
    exact lt_of_le_of_lt (TensorMomentIndex.componentTerm_natAbs_le a D dtNum dtDen _
      (tensor_polynomials_bounded a D dtNum dtDen affine_bound rate_bound D_small dtDen_small) mode component) prefix_fits
  have added := add_encoded moment (TensorMomentIndex.componentTerm a D dtNum dtDen mode component)
    moment_fits term_fits .Moment
  simp only [signedResult,if_pos next_fits] at added
  have word_value := ModeLeaves.wordOfFin_val 9#usize component
  obtain ⟨quotient,quotient_call,quotient_value⟩ := spec_imp_exists
    (Usize.div_spec (x:=ModeLeaves.wordOfFin 9#usize component) (y:=3#usize) (by scalar_tac))
  obtain ⟨remainder,remainder_call,remainder_value⟩ := spec_imp_exists
    (Usize.rem_spec (x:=ModeLeaves.wordOfFin 9#usize component) (y:=3#usize) (by scalar_tac))
  have quotient_same : quotient=ModeLeaves.wordOfFin 3#usize i := by
    apply UScalar.eq_of_val_eq
    rw [ModeLeaves.wordOfFin_val,quotient_value,word_value]
    exact (TensorMomentIndex.componentChart_values component).1.symm
  have remainder_same : remainder=ModeLeaves.wordOfFin 3#usize j := by
    apply UScalar.eq_of_val_eq
    rw [ModeLeaves.wordOfFin_val,remainder_value,word_value]
    exact (TensorMomentIndex.componentChart_values component).2.symm
  rw [quotient_same] at quotient_call
  rw [remainder_same] at remainder_call
  unfold free_surface.complete_work.add_component_moment
  rw (config := { transparency := .default }) [quotient_call,bind_tc_ok,remainder_call,bind_tc_ok,tensor,bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw (config := { transparency := .default }) [square,bind_tc_ok]
  simp only [bind_tc_ok]
  exact added

theorem convection_scaling_encoded (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ)
    (affine_bound : ∀ k t,(TensorModel.affineInput a D dtNum dtDen k t).natAbs<2^457) (mode : Fin 6) :
    free_surface.complete_work.convection
      (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (TensorModel.affineInput a D dtNum dtDen k)))
      (ModeLeaves.wordOfFin 6#usize mode)=
      ok (.Ok (Arrays.ofFn 2#usize (fun k => Arrays.encode 3#usize (TensorModel.nonlinearInput a D dtNum dtDen mode k)))) := by
  have room : (2:ℕ)^918<Navier.FreeSurface.ResidualArithmetic.capacity := by
    norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix]
  apply ConvectionLeaves.convection_encoded
  · intro i t
    exact lt_trans (affine_bound i t) (by norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix])
  · intro i j t u
    rw [Int.natAbs_mul]
    exact lt_trans (TensorUniversalBounds.mul_lt_pow_add _ _ 457 457 (affine_bound i t) (affine_bound j u))
      (by norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix])
  · intro i j
    have bound := TensorUniversalBounds.linearProduct_lt_pow915 _ affine_bound i j 1
    exact lt_trans bound (by norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix])
  · intro i j t
    have bound := TensorUniversalBounds.linearProduct_lt_pow915 _ affine_bound i j t
    calc
      _<2^915*8 := Nat.mul_lt_mul_of_pos_right bound (by decide)
      _<Navier.FreeSurface.ResidualArithmetic.capacity := by
        norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix]

theorem mode_moment_encoded (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ)
    (affine_bound : ∀ k t,(TensorModel.affineInput a D dtNum dtDen k t).natAbs<2^457)
    (rate_bound : ∀ k,(FreeSurfaceTriadScaling.rateNum a D k).natAbs<2^393)
    (D_small : D<2^192) (dtDen_small : dtDen<2^64) (mode : Fin 6) :
    free_surface.complete_work.mode_moment
      (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (TensorModel.affineInput a D dtNum dtDen k)))
      (Arrays.encode 3#usize (FreeSurfaceTriadScaling.rateNum a D))
      (ModeLeaves.wordOfFin 6#usize mode)
      (encodeNat (FreeSurfaceTriadScaling.rateDen D)) (encodeNat (FreeSurfaceTriadScaling.affineDen D dtDen))=
      ok (.Ok (encodeSigned (TensorMomentIndex.componentPrefix a D dtNum dtDen mode 9))) := by
  have phases := tensor_polynomials_bounded a D dtNum dtDen affine_bound rate_bound D_small dtDen_small
  have room := TensorUniversalBounds.moment_prefix_capacity
  have prefixes (count : ℕ) (inside : count≤9) :
      (TensorMomentIndex.componentPrefix a D dtNum dtDen mode count).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    apply lt_of_le_of_lt (TensorMomentIndex.componentPrefix_natAbs_le a D dtNum dtDen _ count phases mode)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ inside) mode_capacity
  have calls : ∀ index : Std.Usize,index.val<9 →
      free_surface.complete_work.add_component_moment
        (encodeSigned (TensorMomentIndex.componentPrefix a D dtNum dtDen mode index.val))
        (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (TensorModel.affineInput a D dtNum dtDen k)))
        (Arrays.encode 3#usize (FreeSurfaceTriadScaling.rateNum a D))
        (Arrays.ofFn 2#usize (fun k => Arrays.encode 3#usize (TensorModel.nonlinearInput a D dtNum dtDen mode k)))
        (ModeLeaves.wordOfFin 6#usize mode) index
        (encodeNat (FreeSurfaceTriadScaling.rateDen D)) (encodeNat (FreeSurfaceTriadScaling.affineDen D dtDen))=
        ok (.Ok (encodeSigned (TensorMomentIndex.componentPrefix a D dtNum dtDen mode (index.val+1)))) := by
    intro index inside
    let component : Fin 9 := ⟨index.val,inside⟩
    have word_same : ModeLeaves.wordOfFin 9#usize component=index := by
      apply UScalar.eq_of_val_eq
      exact ModeLeaves.wordOfFin_val 9#usize component
    have next : TensorMomentIndex.componentPrefix a D dtNum dtDen mode (index.val+1)=
        TensorMomentIndex.componentPrefix a D dtNum dtDen mode index.val+
          TensorMomentIndex.componentTerm a D dtNum dtDen mode component := by
      rw [TensorMomentIndex.componentPrefix_succ]
      simp only [TensorMomentIndex.serialComponentTerm,dif_pos inside,component]
    have next_fits : (TensorMomentIndex.componentPrefix a D dtNum dtDen mode index.val+
        TensorMomentIndex.componentTerm a D dtNum dtDen mode component).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
      rw [←next]
      exact prefixes _ (by omega)
    have called := add_component_moment_encoded a D dtNum dtDen affine_bound rate_bound D_small dtDen_small mode component
      (TensorMomentIndex.componentPrefix a D dtNum dtDen mode index.val) (prefixes _ (by omega)) next_fits
    rw [word_same,←next] at called
    exact called
  have complete := FixedMomentLoops.mode_moment_accepting_prefix
    (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (TensorModel.affineInput a D dtNum dtDen k)))
    (Arrays.encode 3#usize (FreeSurfaceTriadScaling.rateNum a D)) (ModeLeaves.wordOfFin 6#usize mode)
    (encodeNat (FreeSurfaceTriadScaling.rateDen D)) (encodeNat (FreeSurfaceTriadScaling.affineDen D dtDen))
    (Arrays.ofFn 2#usize (fun k => Arrays.encode 3#usize (TensorModel.nonlinearInput a D dtNum dtDen mode k)))
    (fun count => encodeSigned (TensorMomentIndex.componentPrefix a D dtNum dtDen mode count)) 0#usize (by decide) calls
  change free_surface.complete_work.mode_moment_loop _ _ _ _ _ _
    (.Ok (encodeSigned (TensorMomentIndex.componentPrefix a D dtNum dtDen mode 0))) 0#usize=
    ok (.Ok (encodeSigned (TensorMomentIndex.componentPrefix a D dtNum dtDen mode 9))) at complete
  rw [TensorMomentIndex.componentPrefix_zero] at complete
  unfold free_surface.complete_work.mode_moment
  rw (config := { transparency := .default }) [convection_scaling_encoded a D dtNum dtDen affine_bound mode,bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw [Arrays.zero_encoded]
  exact complete

theorem add_mode_moment_encoded (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ)
    (affine_bound : ∀ k t,(TensorModel.affineInput a D dtNum dtDen k t).natAbs<2^457)
    (rate_bound : ∀ k,(FreeSurfaceTriadScaling.rateNum a D k).natAbs<2^393)
    (D_small : D<2^192) (dtDen_small : dtDen<2^64) (mode : Fin 6) (moment : ℤ)
    (moment_fits : moment.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (next_fits : (moment+TensorMomentIndex.componentPrefix a D dtNum dtDen mode 9).natAbs<
      Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.add_mode_moment (encodeSigned moment)
      (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (TensorModel.affineInput a D dtNum dtDen k)))
      (Arrays.encode 3#usize (FreeSurfaceTriadScaling.rateNum a D)) (ModeLeaves.wordOfFin 6#usize mode)
      (encodeNat (FreeSurfaceTriadScaling.rateDen D)) (encodeNat (FreeSurfaceTriadScaling.affineDen D dtDen))=
      ok (.Ok (encodeSigned (moment+TensorMomentIndex.componentPrefix a D dtNum dtDen mode 9))) := by
  have phases := tensor_polynomials_bounded a D dtNum dtDen affine_bound rate_bound D_small dtDen_small
  have term_fits : (TensorMomentIndex.componentPrefix a D dtNum dtDen mode 9).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    exact lt_of_le_of_lt (TensorMomentIndex.componentPrefix_natAbs_le a D dtNum dtDen _ 9 phases mode)
      mode_capacity
  have added := add_encoded moment (TensorMomentIndex.componentPrefix a D dtNum dtDen mode 9) moment_fits term_fits .Moment
  simp only [signedResult,if_pos next_fits] at added
  unfold free_surface.complete_work.add_mode_moment
  rw (config := { transparency := .default }) [mode_moment_encoded a D dtNum dtDen affine_bound rate_bound D_small dtDen_small mode,bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  exact added

theorem complete_moment_encoded (a : FreeSurfaceTriadScaling.Coeff) (D dtNum dtDen : ℕ)
    (affine_bound : ∀ k t,(TensorModel.affineInput a D dtNum dtDen k t).natAbs<2^457)
    (rate_bound : ∀ k,(FreeSurfaceTriadScaling.rateNum a D k).natAbs<2^393)
    (D_small : D<2^192) (dtDen_small : dtDen<2^64) :
    free_surface.complete_work.complete_moment
      (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (TensorModel.affineInput a D dtNum dtDen k)))
      (Arrays.encode 3#usize (FreeSurfaceTriadScaling.rateNum a D))
      (encodeNat (FreeSurfaceTriadScaling.rateDen D)) (encodeNat (FreeSurfaceTriadScaling.affineDen D dtDen))=
      ok (.Ok (encodeSigned (FreeSurfaceTriadScaling.completeMomentNum a D dtNum dtDen))) := by
  have phases := tensor_polynomials_bounded a D dtNum dtDen affine_bound rate_bound D_small dtDen_small
  have room := TensorUniversalBounds.moment_prefix_capacity
  have prefixes (count : ℕ) (inside : count≤6) :
      (TensorMomentIndex.completePrefix a D dtNum dtDen count).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    exact lt_of_le_of_lt (TensorMomentIndex.completePrefix_natAbs_le a D dtNum dtDen _ count phases)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ inside) room)
  have calls : ∀ index : Std.Usize,index.val<6 →
      free_surface.complete_work.add_mode_moment (encodeSigned (TensorMomentIndex.completePrefix a D dtNum dtDen index.val))
        (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (TensorModel.affineInput a D dtNum dtDen k)))
        (Arrays.encode 3#usize (FreeSurfaceTriadScaling.rateNum a D)) index
        (encodeNat (FreeSurfaceTriadScaling.rateDen D)) (encodeNat (FreeSurfaceTriadScaling.affineDen D dtDen))=
        ok (.Ok (encodeSigned (TensorMomentIndex.completePrefix a D dtNum dtDen (index.val+1)))) := by
    intro index inside
    let mode : Fin 6 := ⟨index.val,inside⟩
    have word_same : ModeLeaves.wordOfFin 6#usize mode=index := by
      apply UScalar.eq_of_val_eq
      exact ModeLeaves.wordOfFin_val 6#usize mode
    have next : TensorMomentIndex.completePrefix a D dtNum dtDen (index.val+1)=
        TensorMomentIndex.completePrefix a D dtNum dtDen index.val+
          TensorMomentIndex.componentPrefix a D dtNum dtDen mode 9 := by
      rw [TensorMomentIndex.completePrefix_succ]
      simp only [TensorMomentIndex.modeTerm,dif_pos inside,mode]
    have next_fits : (TensorMomentIndex.completePrefix a D dtNum dtDen index.val+
        TensorMomentIndex.componentPrefix a D dtNum dtDen mode 9).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
      rw [←next]
      exact prefixes _ (by omega)
    have called := add_mode_moment_encoded a D dtNum dtDen affine_bound rate_bound D_small dtDen_small mode
      (TensorMomentIndex.completePrefix a D dtNum dtDen index.val) (prefixes _ (by omega)) next_fits
    rw [word_same,←next] at called
    exact called
  have complete := FixedMomentLoops.complete_moment_accepting_prefix
    (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (TensorModel.affineInput a D dtNum dtDen k)))
    (Arrays.encode 3#usize (FreeSurfaceTriadScaling.rateNum a D))
    (encodeNat (FreeSurfaceTriadScaling.rateDen D)) (encodeNat (FreeSurfaceTriadScaling.affineDen D dtDen))
    (fun count => encodeSigned (TensorMomentIndex.completePrefix a D dtNum dtDen count)) 0#usize (by decide) calls
  change free_surface.complete_work.complete_moment_loop _ _ _ _
    (.Ok (encodeSigned (TensorMomentIndex.completePrefix a D dtNum dtDen 0))) 0#usize=
    ok (.Ok (encodeSigned (TensorMomentIndex.completePrefix a D dtNum dtDen 6))) at complete
  rw [TensorMomentIndex.completePrefix_zero,TensorMomentIndex.completePrefix_complete] at complete
  unfold free_surface.complete_work.complete_moment
  rw [Arrays.zero_encoded]
  exact complete

end
end Navier.CompleteWork.TensorMomentLeaves
