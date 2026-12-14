import Navier.CompleteWork.InitialLeaves
import Navier.CompleteWork.RateLeaves

/-! Universal bounds from the original U64 words. These discharge the encoded
helper premises for every raw input, rather than selecting a smaller accepted
class. Validation and absolute-clock overflow remain separate source checks. -/
namespace Navier.CompleteWork.InputRateBounds

open Aeneas Aeneas.Std Result
open NavierCompleteWorkSource
open Kernel Representation InitialLeaves
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section


-- Keep the default exponentiation threshold. These ring identities split the
-- bit bounds into powers at most 192 before closed arithmetic normalization.
private theorem pow384 : (2:ℕ)^384=2^192*2^192 := by
  simpa only [show 192+192=384 from rfl] using (pow_add (2:ℕ) 192 192)

private theorem pow393 : (2:ℕ)^393=(2^192*2^192)*2^9 := by
  calc
    (2:ℕ)^393=2^384*2^9 := by
      simpa only [show 384+9=393 from rfl] using (pow_add (2:ℕ) 384 9)
    _=(2^192*2^192)*2^9 := by rw [pow384]

private theorem pow448 : (2:ℕ)^448=(2^192*2^192)*2^64 := by
  calc
    (2:ℕ)^448=2^384*2^64 := by
      simpa only [show 384+64=448 from rfl] using (pow_add (2:ℕ) 384 64)
    _=(2^192*2^192)*2^64 := by rw [pow384]

private theorem pow457 : (2:ℕ)^457=((2^192*2^192)*2^9)*2^64 := by
  calc
    (2:ℕ)^457=2^393*2^64 := by
      simpa only [show 393+64=457 from rfl] using (pow_add (2:ℕ) 393 64)
    _=((2^192*2^192)*2^9)*2^64 := by rw [pow393]

private theorem pow458 : (2:ℕ)^458=(((2^192*2^192)*2^9)*2^64)*2 := by
  calc
    (2:ℕ)^458=2^457*2 := by rw [show 458=457+1 from rfl,pow_succ]
    _=(((2^192*2^192)*2^9)*2^64)*2 := by rw [pow457]

private theorem word_lt_pow64 (word : Std.U64) : word.val<2^64 := by
  exact word.hmax

private theorem word_product_lt_pow192 (a b c : Std.U64) : a.val*b.val*c.val<2^192 := by
  calc
    a.val*b.val*c.val < (2^64*2^64)*2^64 :=
      Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt (word_lt_pow64 a) (word_lt_pow64 b)) (word_lt_pow64 c)
    _ = 2^192 := by norm_num [pow384,pow393,pow448,pow457,pow458]

theorem commonDenominator_lt_pow192 (input : free_surface.complete_work.TriadCellInput) :
    commonDenominator input<2^192 := by
  exact word_product_lt_pow192 _ _ _

theorem scaledNumerator_lt_pow192 (input : free_surface.complete_work.TriadCellInput) (index : Fin 3) :
    (scaledNumerator input index).natAbs<2^192 := by
  unfold scaledNumerator rawSignedValue
  split <;> simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
  all_goals exact word_product_lt_pow192 _ _ _

private theorem base_lt_pow384 (input : free_surface.complete_work.TriadCellInput) (i : Fin 3) :
    (scaledNumerator input i*(commonDenominator input:ℤ)).natAbs<2^384 := by
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  calc
    (scaledNumerator input i).natAbs*commonDenominator input < 2^192*2^192 :=
      Nat.mul_lt_mul_of_lt_of_lt (scaledNumerator_lt_pow192 input i) (commonDenominator_lt_pow192 input)
    _ = 2^384 := by norm_num [pow384,pow393,pow448,pow457,pow458]

private theorem pair_lt_pow384 (input : free_surface.complete_work.TriadCellInput) (i j : Fin 3) :
    (scaledNumerator input i*scaledNumerator input j).natAbs<2^384 := by
  rw [Int.natAbs_mul]
  calc
    (scaledNumerator input i).natAbs*(scaledNumerator input j).natAbs < 2^192*2^192 :=
      Nat.mul_lt_mul_of_lt_of_lt (scaledNumerator_lt_pow192 input i) (scaledNumerator_lt_pow192 input j)
    _ = 2^384 := by norm_num [pow384,pow393,pow448,pow457,pow458]

theorem raw_rate_lt_pow393 (input : free_surface.complete_work.TriadCellInput) (index : Fin 3) :
    (Navier.Semantics.FreeSurfaceTriadScaling.rateNum (scaledNumerator input) (commonDenominator input) index).natAbs<2^393 := by
  let a := scaledNumerator input
  let D := commonDenominator input
  have base : ∀ i,(a i*(D:ℤ)).natAbs≤2^384 := fun i => Nat.le_of_lt (base_lt_pow384 input i)
  have pair : ∀ i j,(a i*a j).natAbs≤2^384 := fun i j => Nat.le_of_lt (pair_lt_pow384 input i j)
  fin_cases index
  · change ((-80)*a 0*(D:ℤ)-15*a 1*a 2).natAbs<2^393
    calc
      ((-80)*a 0*(D:ℤ)-15*a 1*a 2).natAbs ≤
          ((-80)*a 0*(D:ℤ)).natAbs+(15*a 1*a 2).natAbs := Int.natAbs_sub_le _ _
      _ = 80*(a 0*(D:ℤ)).natAbs+15*(a 1*a 2).natAbs := by
        simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
        ring
      _ ≤ 80*2^384+15*2^384 :=
        Nat.add_le_add (Nat.mul_le_mul_left 80 (base 0)) (Nat.mul_le_mul_left 15 (pair 1 2))
      _ < 2^393 := by norm_num [pow384,pow393,pow448,pow457,pow458]
  · change ((-140)*a 1*(D:ℤ)+15*a 2*a 0).natAbs<2^393
    calc
      ((-140)*a 1*(D:ℤ)+15*a 2*a 0).natAbs ≤
          ((-140)*a 1*(D:ℤ)).natAbs+(15*a 2*a 0).natAbs := Int.natAbs_add_le _ _
      _ = 140*(a 1*(D:ℤ)).natAbs+15*(a 2*a 0).natAbs := by
        simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
        ring
      _ ≤ 140*2^384+15*2^384 :=
        Nat.add_le_add (Nat.mul_le_mul_left 140 (base 1)) (Nat.mul_le_mul_left 15 (pair 2 0))
      _ < 2^393 := by norm_num [pow384,pow393,pow448,pow457,pow458]
  · change ((-160)*a 2*(D:ℤ)-9*a 0*a 1).natAbs<2^393
    calc
      ((-160)*a 2*(D:ℤ)-9*a 0*a 1).natAbs ≤
          ((-160)*a 2*(D:ℤ)).natAbs+(9*a 0*a 1).natAbs := Int.natAbs_sub_le _ _
      _ = 160*(a 2*(D:ℤ)).natAbs+9*(a 0*a 1).natAbs := by
        simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
        ring
      _ ≤ 160*2^384+9*2^384 :=
        Nat.add_le_add (Nat.mul_le_mul_left 160 (base 2)) (Nat.mul_le_mul_left 9 (pair 0 1))
      _ < 2^393 := by norm_num [pow384,pow393,pow448,pow457,pow458]

private theorem euler_linear_fits (input : free_surface.complete_work.TriadCellInput) (i : Fin 3) :
    (scaledNumerator input i*(commonDenominator input:ℤ)).natAbs*160<
      Navier.FreeSurface.ResidualArithmetic.capacity := by
  calc
    _ ≤ 2^384*160 := Nat.mul_le_mul_right 160 (Nat.le_of_lt (base_lt_pow384 input i))
    _ < _ := by norm_num [pow384,pow393,pow448,pow457,pow458,Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix]

private theorem euler_mixed_fits (input : free_surface.complete_work.TriadCellInput) (i j : Fin 3) :
    (scaledNumerator input i*scaledNumerator input j).natAbs*15<
      Navier.FreeSurface.ResidualArithmetic.capacity := by
  calc
    _ ≤ 2^384*15 := Nat.mul_le_mul_right 15 (Nat.le_of_lt (pair_lt_pow384 input i j))
    _ < _ := by norm_num [pow384,pow393,pow448,pow457,pow458,Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix]

private theorem rate_fits (input : free_surface.complete_work.TriadCellInput) (i : Fin 3) :
    (Navier.Semantics.FreeSurfaceTriadScaling.rateNum (scaledNumerator input) (commonDenominator input) i).natAbs<
      Navier.FreeSurface.ResidualArithmetic.capacity := by
  exact lt_trans (raw_rate_lt_pow393 input i)
    (by norm_num [pow384,pow393,pow448,pow457,pow458,Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix])

theorem raw_euler_rate_component_encoded (input : free_surface.complete_work.TriadCellInput) (index : Fin 3) :
    free_surface.complete_work.euler_rate_component (Arrays.encode 3#usize (scaledNumerator input))
      (encodeNat (commonDenominator input)) (ModeLeaves.wordOfFin 3#usize index)=
      ok (.Ok (encodeSigned (Navier.Semantics.FreeSurfaceTriadScaling.rateNum
        (scaledNumerator input) (commonDenominator input) index))) := by
  exact RateLeaves.euler_rate_component_encoded _ _ (scaled_numerator_fits input) (common_denominator_fits input)
    (euler_linear_fits input) (euler_mixed_fits input) (rate_fits input) index

theorem raw_euler_rates_encoded (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.euler_rates (Arrays.encode 3#usize (scaledNumerator input))
      (encodeNat (commonDenominator input))=
      ok (.Ok (Arrays.encode 3#usize (Navier.Semantics.FreeSurfaceTriadScaling.rateNum
        (scaledNumerator input) (commonDenominator input)))) := by
  exact RateLeaves.euler_rates_encoded _ _ (scaled_numerator_fits input) (common_denominator_fits input)
    (euler_linear_fits input) (euler_mixed_fits input) (rate_fits input)

theorem raw_affine_lt_pow457 (input : free_surface.complete_work.TriadCellInput) (time : Fin 3) (index : Fin 3) :
    (Navier.Semantics.FreeSurfaceTriadScaling.affineNum (scaledNumerator input) (commonDenominator input)
      input.duration.numerator.val input.duration.denominator.val time index).natAbs<2^457 := by
  let a := scaledNumerator input
  let D := commonDenominator input
  fin_cases time
  · change (20*a index*(D:ℤ)*(input.duration.denominator.val:ℤ)).natAbs<2^457
    have product_bound : (a index).natAbs*D*input.duration.denominator.val<2^448 := by
      calc
        _ < (2^192*2^192)*2^64 := Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt (scaledNumerator_lt_pow192 input index) (commonDenominator_lt_pow192 input))
          (word_lt_pow64 _)
        _ = _ := by norm_num [pow384,pow393,pow448,pow457,pow458]
    calc
      _ = 20*((a index).natAbs*D*input.duration.denominator.val) := by
        simp only [Int.natAbs_mul,Int.natAbs_natCast]
        ring
      _ < 2^5*2^448 := Nat.mul_lt_mul_of_lt_of_lt (by norm_num) product_bound
      _ < 2^457 := by norm_num [pow384,pow393,pow448,pow457,pow458]
  · change ((input.duration.numerator.val:ℤ)*
      Navier.Semantics.FreeSurfaceTriadScaling.rateNum a D index).natAbs<2^457
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    calc
      _ < 2^64*2^393 := Nat.mul_lt_mul_of_lt_of_lt (word_lt_pow64 _) (raw_rate_lt_pow393 input index)
      _ = _ := by norm_num [pow384,pow393,pow448,pow457,pow458]
  · norm_num [Navier.Semantics.FreeSurfaceTriadScaling.affineNum]

theorem raw_endpoint_lt_pow458 (input : free_surface.complete_work.TriadCellInput) (index : Fin 3) :
    (Navier.Semantics.FreeSurfaceTriadScaling.affineNum (scaledNumerator input) (commonDenominator input)
        input.duration.numerator.val input.duration.denominator.val 0 index+
      Navier.Semantics.FreeSurfaceTriadScaling.affineNum (scaledNumerator input) (commonDenominator input)
        input.duration.numerator.val input.duration.denominator.val 1 index).natAbs<2^458 := by
  calc
    _ ≤ (Navier.Semantics.FreeSurfaceTriadScaling.affineNum (scaledNumerator input) (commonDenominator input)
        input.duration.numerator.val input.duration.denominator.val 0 index).natAbs+
      (Navier.Semantics.FreeSurfaceTriadScaling.affineNum (scaledNumerator input) (commonDenominator input)
        input.duration.numerator.val input.duration.denominator.val 1 index).natAbs := Int.natAbs_add_le _ _
    _ < 2^457+2^457 := Nat.add_lt_add (raw_affine_lt_pow457 input 0 index) (raw_affine_lt_pow457 input 1 index)
    _ = _ := by norm_num [pow384,pow393,pow448,pow457,pow458]

private theorem common_duration_fits (input : free_surface.complete_work.TriadCellInput) :
    commonDenominator input*input.duration.denominator.val<Navier.FreeSurface.ResidualArithmetic.capacity := by
  calc
    _ < 2^192*2^64 := Nat.mul_lt_mul_of_lt_of_lt (commonDenominator_lt_pow192 input) (word_lt_pow64 _)
    _ < _ := by norm_num [pow384,pow393,pow448,pow457,pow458,Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix]

private theorem lift_fits (input : free_surface.complete_work.TriadCellInput) :
    20*commonDenominator input*input.duration.denominator.val<Navier.FreeSurface.ResidualArithmetic.capacity := by
  calc
    _ ≤ 20*2^192*2^64 := Nat.mul_le_mul
      (Nat.mul_le_mul_left 20 (Nat.le_of_lt (commonDenominator_lt_pow192 input))) (Nat.le_of_lt (word_lt_pow64 _))
    _ < _ := by norm_num [pow384,pow393,pow448,pow457,pow458,Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix]

private theorem affine_fits (input : free_surface.complete_work.TriadCellInput) (i : Fin 3) (t : Fin 2) :
    (Navier.Semantics.FreeSurfaceTriadScaling.affineNum (scaledNumerator input) (commonDenominator input)
      input.duration.numerator.val input.duration.denominator.val t.castSucc i).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
  exact lt_trans (raw_affine_lt_pow457 input t.castSucc i)
    (by norm_num [pow384,pow393,pow448,pow457,pow458,Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix])

private theorem endpoint_fits (input : free_surface.complete_work.TriadCellInput) (i : Fin 3) :
    (Navier.Semantics.FreeSurfaceTriadScaling.affineNum (scaledNumerator input) (commonDenominator input)
        input.duration.numerator.val input.duration.denominator.val 0 i+
      Navier.Semantics.FreeSurfaceTriadScaling.affineNum (scaledNumerator input) (commonDenominator input)
        input.duration.numerator.val input.duration.denominator.val 1 i).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
  exact lt_trans (raw_endpoint_lt_pow458 input i)
    (by norm_num [pow384,pow393,pow448,pow457,pow458,Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix])

theorem raw_affine_endpoints_encoded (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.affine_endpoints (Arrays.encode 3#usize (scaledNumerator input))
      (Arrays.encode 3#usize (Navier.Semantics.FreeSurfaceTriadScaling.rateNum (scaledNumerator input) (commonDenominator input)))
      (encodeNat (commonDenominator input)) input.duration=
      ok (.Ok (Arrays.ofFn 3#usize (fun i => Arrays.encode 2#usize (fun t =>
        Navier.Semantics.FreeSurfaceTriadScaling.affineNum (scaledNumerator input) (commonDenominator input)
          input.duration.numerator.val input.duration.denominator.val t.castSucc i)),
        Arrays.encode 3#usize (fun i =>
          Navier.Semantics.FreeSurfaceTriadScaling.affineNum (scaledNumerator input) (commonDenominator input)
            input.duration.numerator.val input.duration.denominator.val 0 i+
          Navier.Semantics.FreeSurfaceTriadScaling.affineNum (scaledNumerator input) (commonDenominator input)
            input.duration.numerator.val input.duration.denominator.val 1 i))) := by
  exact RateLeaves.affine_endpoints_encoded _ _ input.duration (scaled_numerator_fits input) (rate_fits input)
    (common_denominator_fits input) (common_duration_fits input) (lift_fits input) (affine_fits input) (endpoint_fits input)

end
end Navier.CompleteWork.InputRateBounds
