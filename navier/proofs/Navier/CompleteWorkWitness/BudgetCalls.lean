import Navier.CompleteWorkWitness.EndpointCapacity
import Navier.CompleteWorkWitness.Words

/-! Exact checked arithmetic leaves of the emitted witness budget tail.
All representatives are canonical bounded registers; endpoint zero is0/1. -/
namespace Navier.CompleteWorkWitness.BudgetCalls
open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource
open Navier.CompleteWork Navier.CompleteWork.Representation CellSourceLeaves
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096
noncomputable section

def canonicalDenominator (n d : ℕ) : ℕ := if n=0 then 1 else d

def budget (n d : ℕ) : free_surface.complete_work.WorkBudget :=
  ⟨encodeNat n,encodeNat (canonicalDenominator n d)⟩

theorem register_clone (n : ℕ) : reference.Register.Insts.CoreCloneClone.clone (encodeNat n)=ok (encodeNat n) := by
  rw [Arithmetic.register_clone_eq]
  exact Navier.SourceProofs.Arithmetic.clone_spec _

theorem signed_positive (n : ℕ) : free_surface.complete_work.arithmetic.Signed.positive (encodeNat n)=
    ok (encodeSigned (n:ℤ)) := by
  have not_negative : ¬(n:ℤ)<0 := by omega
  simp only [free_surface.complete_work.arithmetic.Signed.positive,encodeSigned,
    not_negative,decide_false,Int.natAbs_natCast]

theorem scale_word (a : ℤ) (word : Std.U64)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hs : (a*(word.val:ℤ)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.arithmetic.Signed.scale_word (encodeSigned a) word=
      ok (.Ok (encodeSigned (a*(word.val:ℤ)))) := by
  rw [Scalar.signed_scale_word_encoded a ha word,if_pos hs]

theorem scale_register (a : ℤ) (n : ℕ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hn : n<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hs : (a*(n:ℤ)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.arithmetic.Signed.scale (encodeSigned a) (encodeNat n)=
      ok (.Ok (encodeSigned (a*(n:ℤ)))) := by
  rw [Scalar.signed_scale_encoded a n ha hn,if_pos hs]

theorem add (a b : ℤ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hb : b.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hs : (a+b).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.add (encodeSigned a) (encodeSigned b) .Budget=
      ok (.Ok (encodeSigned (a+b))) := by
  rw [add_encoded a b ha hb]
  simp only [signedResult,if_pos hs]

theorem canonical_budget (n d : ℕ)
    (hn : n<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hd : d<Navier.FreeSurface.ResidualArithmetic.capacity) (positive : 0<d) :
    free_surface.complete_work.paired_witness.canonical_budget (encodeNat n) (encodeNat d)=
      ok (.Ok (budget n d)) := by
  unfold free_surface.complete_work.paired_witness.canonical_budget
  rw [BudgetLeaves.register_is_zero_encoded n hn,bind_tc_ok]
  by_cases zero : n=0
  · simp only [zero,decide_true,if_true]
    rw [natural_encoded,bind_tc_ok]
    simp only [show (1#u64 : Std.U64).val=1 from rfl]
    rw [Encoded.positive_encoded 1 (Encoded.word_small 1#u64) .Budget]
    simp only [show ¬(1:ℕ)=0 from by decide,if_false,bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch,budget,canonicalDenominator,if_true]
  · simp only [zero,decide_false,Bool.false_eq_true,if_false]
    rw [register_clone,bind_tc_ok,Encoded.positive_encoded d hd .Budget,if_neg (Nat.ne_of_gt positive),bind_tc_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,budget,canonicalDenominator,if_neg zero]

theorem h_squared : free_surface.complete_work.product (encodeNat Budgets.q48) (encodeNat Budgets.q48) .Budget=
    ok (.Ok (encodeNat (Budgets.q48^2))) := by
  simpa only [pow_two] using product_fits Budgets.q48 Budgets.q48
    (by norm_num [Budgets.q48,Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix])
    (by norm_num [Budgets.q48,Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix])
    (by norm_num [Budgets.q48,Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix]) .Budget

theorem double_h : (2#u64*281474976710656#u64 : Result Std.U64)=ok 562949953421312#u64 := by rfl

theorem moment_factor : (12#u64*free_surface.complete_work.MOMENT_LCM : Result Std.U64)=ok 1814400#u64 := by
  unfold free_surface.complete_work.MOMENT_LCM
  rfl

end
end Navier.CompleteWorkWitness.BudgetCalls
