import Navier.CompleteWorkWitness.EndpointModel

/-! Register capacity of every budget product in source order. The bounds are
for signed prefixes before clamping, with one shared endpoint denominator. -/
namespace Navier.CompleteWorkWitness.EndpointCapacity
open Navier.CompleteWork Navier.CompleteWorkWitness
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096
noncomputable section

theorem multiply {a b p q : ℕ} (ha : a<2^p) (hb : b<2^q) : a*b<2^(p+q) :=
  TensorUniversalBounds.mul_lt_pow_add a b p q ha hb

theorem shift {a p q : ℕ} (ha : a<2^p) : a*2^q<2^(p+q) := by
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right ha (by positivity)

theorem add {a b p : ℕ} (ha : a<2^p) (hb : b<2^p) : a+b<2^(p+1) := by
  rw [pow_succ]
  omega

theorem raise_bound {a p q : ℕ} (ha : a<2^p) (pq : p≤q) : a<2^q :=
  lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) pq)

theorem triple (input : NavierCompleteWorkSource.free_surface.complete_work.TriadCellInput) :
    ((CellBudget.numerator input:ℤ)*3).natAbs<2^3778 := by
  simpa only [Int.natAbs_mul,Int.natAbs_natCast,show (3:ℤ).natAbs=3 from rfl] using
    multiply (CellBudget.raw_numerator_lt_pow3776 input) (by decide : 3<2^2)

theorem trace_time (input : NavierCompleteWorkSource.free_surface.complete_work.TriadCellInput) :
    (EndpointModel.trace input*(input.duration.numerator.val:ℤ)).natAbs<2^3776 := by
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using
    multiply (p:=3712) (q:=64) (EndpointModel.trace_bound input) input.duration.numerator.hmax

theorem upper_signed (input : NavierCompleteWorkSource.free_surface.complete_work.TriadCellInput) :
    (EndpointModel.upperSigned input).natAbs<2^3779 := by
  apply lt_of_le_of_lt (Int.natAbs_sub_le _ _)
  exact add (by simpa only [mul_comm] using triple input)
    (raise_bound (trace_time input) (by decide))

theorem upper (input : NavierCompleteWorkSource.free_surface.complete_work.TriadCellInput) :
    EndpointModel.upper input<2^3875 := by
  have h:=shift (q:=96) (upper_signed input)
  have abs_nat : (EndpointModel.upperSigned input).toNat=(EndpointModel.upperSigned input).natAbs := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (EndpointModel.upper_nonnegative input),
      Int.natCast_natAbs,abs_of_nonneg (EndpointModel.upper_nonnegative input)]
  change (EndpointModel.upperSigned input).toNat*Budgets.q48^2<2^3875
  rw [abs_nat]
  norm_num only [Budgets.q48,←pow_mul] at *
  exact h

theorem cross (input : NavierCompleteWorkSource.free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    (EndpointModel.action input test*(2*(Budgets.q48:ℤ))).natAbs<2^1991 := by
  simpa only [Int.natAbs_mul,show (2*(Budgets.q48:ℤ)).natAbs=2^49 from rfl] using
    shift (q:=49) (EndpointModel.action_bound input test)

theorem energy (input : NavierCompleteWorkSource.free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    (EndpointModel.strain test*(CellBudget.tensorDen input:ℤ)).natAbs<2^1472 := by
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using
    multiply (EndpointModel.strain_bound test) (CellBudget.raw_tensorDen_lt_pow1300 input)

theorem minorant (input : NavierCompleteWorkSource.free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    (EndpointModel.minorant input test).natAbs<2^1992 := by
  unfold EndpointModel.minorant Budgets.minorant
  rw [Int.natAbs_neg]
  apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
  exact add (by simpa only [mul_comm] using cross input test)
    (by simpa only [mul_comm] using raise_bound (energy input test) (by decide : 1472≤1991))

theorem lower_time (input : NavierCompleteWorkSource.free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    (EndpointModel.minorant input test).natAbs*input.duration.numerator.val<2^2056 :=
  multiply (minorant input test) input.duration.numerator.hmax

theorem lower_tensor (input : NavierCompleteWorkSource.free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    (EndpointModel.minorant input test).natAbs*input.duration.numerator.val*CellBudget.tensorDen input<2^3356 :=
  multiply (lower_time input test) (CellBudget.raw_tensorDen_lt_pow1300 input)

theorem lower_full (input : NavierCompleteWorkSource.free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    (EndpointModel.minorant input test).natAbs*input.duration.numerator.val*CellBudget.tensorDen input*3<2^3358 :=
  multiply (lower_tensor input test) (by decide : 3<2^2)

theorem square (input : NavierCompleteWorkSource.free_surface.complete_work.TriadCellInput) :
    CellBudget.tensorDen input*CellBudget.tensorDen input<2^2600 :=
  multiply (CellBudget.raw_tensorDen_lt_pow1300 input) (CellBudget.raw_tensorDen_lt_pow1300 input)

theorem time (input : NavierCompleteWorkSource.free_surface.complete_work.TriadCellInput) :
    CellBudget.tensorDen input*CellBudget.tensorDen input*input.duration.denominator.val<2^2664 :=
  multiply (square input) input.duration.denominator.hmax

theorem moment (input : NavierCompleteWorkSource.free_surface.complete_work.TriadCellInput) :
    CellBudget.tensorDen input*CellBudget.tensorDen input*input.duration.denominator.val*(12*151200)<2^2685 :=
  multiply (time input) (by decide : 12*151200<2^21)

theorem denominator (input : NavierCompleteWorkSource.free_surface.complete_work.TriadCellInput) :
    EndpointModel.denominator input<2^2781 := by
  have h:=shift (q:=96) (moment input)
  change CellBudget.tensorDen input^2*input.duration.denominator.val*(12*151200)*(2^48)^2<2^2781
  rw [pow_two (CellBudget.tensorDen input),←pow_mul]
  exact h

end
end Navier.CompleteWorkWitness.EndpointCapacity
