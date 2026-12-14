import Navier.CompleteWorkWitness.BudgetCalls

/-! Every nontrivial product/addition of the witness budget is checked in the
emitted source order. A lower sign decision occurs only after the full signed
cell integral. -/
namespace Navier.CompleteWorkWitness.EndpointCalls
open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource
open Navier.CompleteWork Navier.CompleteWork.Representation CellSourceLeaves
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
noncomputable section

theorem upper_triple (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.scale (encodeSigned (CellBudget.numerator input:ℤ)) 3#i64 .Budget=
      ok (.Ok (encodeSigned ((CellBudget.numerator input:ℤ)*3))) := by
  have small : (CellBudget.numerator input:ℤ).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    simpa only [Int.natAbs_natCast] using (below_capacity (CellBudget.raw_numerator_lt_pow3776 input) (by decide))
  rw [Scalar.scale_encoded _ small 3#i64 (by scalar_tac) .Budget]
  simp only [signedResult,show (3#i64 : Std.I64).val=3 from rfl,
    if_pos (below_capacity (EndpointCapacity.triple input) (by decide))]

theorem trace_time (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.arithmetic.Signed.scale_word (encodeSigned (EndpointModel.trace input)) input.duration.numerator=
      ok (.Ok (encodeSigned (EndpointModel.trace input*(input.duration.numerator.val:ℤ)))) :=
  BudgetCalls.scale_word _ _ (below_capacity (EndpointModel.trace_bound input) (by decide))
    (below_capacity (EndpointCapacity.trace_time input) (by decide))

theorem upper_join (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.add (encodeSigned ((CellBudget.numerator input:ℤ)*3))
      (encodeSigned (-(EndpointModel.trace input*(input.duration.numerator.val:ℤ)))) .Budget=
      ok (.Ok (encodeSigned (EndpointModel.upperSigned input))) := by
  have same : (CellBudget.numerator input:ℤ)*3+ -(EndpointModel.trace input*(input.duration.numerator.val:ℤ))=
      EndpointModel.upperSigned input := by unfold EndpointModel.upperSigned Budgets.upperSigned; ring
  rw [BudgetCalls.add _ _ (below_capacity (EndpointCapacity.triple input) (by decide))
    (by simpa only [Int.natAbs_neg] using below_capacity (EndpointCapacity.trace_time input) (by decide))
    (by rw [same]; exact below_capacity (EndpointCapacity.upper_signed input) (by decide)),same]

theorem upper_product (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.product (encodeNat (EndpointModel.upperSigned input).natAbs)
      (encodeNat (Budgets.q48^2)) .Budget=ok (.Ok (encodeNat (EndpointModel.upper input))) := by
  have abs_nat : (EndpointModel.upperSigned input).natAbs=(EndpointModel.upperSigned input).toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_natAbs,abs_of_nonneg (EndpointModel.upper_nonnegative input),
      Int.toNat_of_nonneg (EndpointModel.upper_nonnegative input)]
  have same : (EndpointModel.upperSigned input).natAbs*Budgets.q48^2=EndpointModel.upper input := by
    rw [abs_nat]
    rfl
  rw [←same]
  apply product_fits (EndpointModel.upperSigned input).natAbs (Budgets.q48^2)
    (below_capacity (EndpointCapacity.upper_signed input) (by decide))
    (below_capacity (by norm_num [Budgets.q48] : Budgets.q48^2<2^97) (by decide))
    (by rw [same]; exact below_capacity (EndpointCapacity.upper input) (by decide)) .Budget

theorem cross (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    free_surface.complete_work.arithmetic.Signed.scale_word (encodeSigned (EndpointModel.action input test)) 562949953421312#u64=
      ok (.Ok (encodeSigned (EndpointModel.action input test*(2*(Budgets.q48:ℤ))))) := by
  exact BudgetCalls.scale_word _ _ (below_capacity (EndpointModel.action_bound input test) (by decide))
    (below_capacity (EndpointCapacity.cross input test) (by decide))

theorem energy (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    free_surface.complete_work.arithmetic.Signed.scale (encodeSigned (EndpointModel.strain test)) (encodeNat (CellBudget.tensorDen input))=
      ok (.Ok (encodeSigned (EndpointModel.strain test*(CellBudget.tensorDen input:ℤ)))) :=
  BudgetCalls.scale_register _ _ (below_capacity (EndpointModel.strain_bound test) (by decide))
    (below_capacity (CellBudget.raw_tensorDen_lt_pow1300 input) (by decide))
    (below_capacity (EndpointCapacity.energy input test) (by decide))

theorem minorant_join (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    free_surface.complete_work.add (encodeSigned (EndpointModel.action input test*(2*(Budgets.q48:ℤ))))
      (encodeSigned (EndpointModel.strain test*(CellBudget.tensorDen input:ℤ))) .Budget=
      ok (.Ok (encodeSigned (-EndpointModel.minorant input test))) := by
  have same : EndpointModel.action input test*(2*(Budgets.q48:ℤ))+
      EndpointModel.strain test*(CellBudget.tensorDen input:ℤ)= -EndpointModel.minorant input test := by
    unfold EndpointModel.minorant Budgets.minorant
    ring
  rw [BudgetCalls.add _ _ (below_capacity (EndpointCapacity.cross input test) (by decide))
    (below_capacity (EndpointCapacity.energy input test) (by decide))
    (by rw [same,Int.natAbs_neg]; exact below_capacity (EndpointCapacity.minorant input test) (by decide)),same]

theorem lower_time (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    free_surface.complete_work.times (encodeNat (EndpointModel.minorant input test).natAbs) input.duration.numerator .Budget=
      ok (.Ok (encodeNat ((EndpointModel.minorant input test).natAbs*input.duration.numerator.val))) :=
  times_fits _ _ (below_capacity (EndpointCapacity.minorant input test) (by decide))
    (below_capacity (EndpointCapacity.lower_time input test) (by decide)) _

theorem lower_tensor (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    free_surface.complete_work.product (encodeNat ((EndpointModel.minorant input test).natAbs*input.duration.numerator.val))
      (encodeNat (CellBudget.tensorDen input)) .Budget=
      ok (.Ok (encodeNat ((EndpointModel.minorant input test).natAbs*input.duration.numerator.val*CellBudget.tensorDen input))) :=
  product_fits _ _ (below_capacity (EndpointCapacity.lower_time input test) (by decide))
    (below_capacity (CellBudget.raw_tensorDen_lt_pow1300 input) (by decide))
    (below_capacity (EndpointCapacity.lower_tensor input test) (by decide)) _

theorem lower_full (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    free_surface.complete_work.times
      (encodeNat ((EndpointModel.minorant input test).natAbs*input.duration.numerator.val*CellBudget.tensorDen input)) 3#u64 .Budget=
      ok (.Ok (encodeNat ((EndpointModel.minorant input test).natAbs*input.duration.numerator.val*CellBudget.tensorDen input*3))) :=
  times_fits _ _ (below_capacity (EndpointCapacity.lower_tensor input test) (by decide))
    (below_capacity (EndpointCapacity.lower_full input test) (by decide)) _

theorem denominator_square (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.product (encodeNat (CellBudget.tensorDen input)) (encodeNat (CellBudget.tensorDen input)) .Budget=
      ok (.Ok (encodeNat (CellBudget.tensorDen input*CellBudget.tensorDen input))) :=
  product_fits _ _ (below_capacity (CellBudget.raw_tensorDen_lt_pow1300 input) (by decide))
    (below_capacity (CellBudget.raw_tensorDen_lt_pow1300 input) (by decide))
    (below_capacity (EndpointCapacity.square input) (by decide)) _

theorem denominator_time (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.times (encodeNat (CellBudget.tensorDen input*CellBudget.tensorDen input)) input.duration.denominator .Budget=
      ok (.Ok (encodeNat (CellBudget.tensorDen input*CellBudget.tensorDen input*input.duration.denominator.val))) :=
  times_fits _ _ (below_capacity (EndpointCapacity.square input) (by decide))
    (below_capacity (EndpointCapacity.time input) (by decide)) _

theorem denominator_moment (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.times (encodeNat (CellBudget.tensorDen input*CellBudget.tensorDen input*input.duration.denominator.val)) 1814400#u64 .Budget=
      ok (.Ok (encodeNat (CellBudget.tensorDen input*CellBudget.tensorDen input*input.duration.denominator.val*(12*151200)))) :=
  times_fits _ _ (below_capacity (EndpointCapacity.time input) (by decide))
    (below_capacity (EndpointCapacity.moment input) (by decide)) _

theorem denominator_full (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.product
      (encodeNat (CellBudget.tensorDen input*CellBudget.tensorDen input*input.duration.denominator.val*(12*151200)))
      (encodeNat (Budgets.q48^2)) .Budget=ok (.Ok (encodeNat (EndpointModel.denominator input))) := by
  have same : CellBudget.tensorDen input*CellBudget.tensorDen input*input.duration.denominator.val*(12*151200)*Budgets.q48^2=
      EndpointModel.denominator input := by
    simp only [EndpointModel.denominator,Budgets.sharedDenominator,pow_two]
  rw [←same]
  apply product_fits
    (CellBudget.tensorDen input*CellBudget.tensorDen input*input.duration.denominator.val*(12*151200))
    (Budgets.q48^2) (below_capacity (EndpointCapacity.moment input) (by decide))
    (below_capacity (by norm_num [Budgets.q48] : Budgets.q48^2<2^97) (by decide))
    (by rw [same]; exact below_capacity (EndpointCapacity.denominator input) (by decide)) .Budget

end
end Navier.CompleteWorkWitness.EndpointCalls
