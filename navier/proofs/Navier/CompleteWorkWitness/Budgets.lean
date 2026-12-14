import Navier.CompleteWorkWitness.Moments

/-! Shared-denominator endpoint arithmetic. The lower endpoint clamps the
integrated signed minorant. These finite equations alone carry no field or
physical admission; the emitted-call and work theorems supply those links. -/
namespace Navier.CompleteWorkWitness.Budgets
open Navier.CompleteWork Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096
noncomputable section

def q48 : ℕ := 2^48
def upperSigned (rawNumerator : ℕ) (trace : ℤ) (dtNum : ℕ) : ℤ :=
  3*(rawNumerator:ℤ)-trace*(dtNum:ℤ)
def upperNumerator (rawNumerator : ℕ) (trace : ℤ) (dtNum : ℕ) : ℕ :=
  (upperSigned rawNumerator trace dtNum).toNat*q48^2
def minorant (action strain : ℤ) (tensorDen : ℕ) : ℤ :=
  -(2*(q48:ℤ)*action+(tensorDen:ℤ)*strain)
def lowerNumerator (action strain : ℤ) (tensorDen dtNum : ℕ) : ℕ :=
  (minorant action strain tensorDen).toNat*dtNum*tensorDen*3
def sharedDenominator (tensorDen dtDen : ℕ) : ℕ :=
  tensorDen^2*dtDen*(12*151200)*q48^2

theorem shared_denominator_pos (tensorDen dtDen : ℕ) (ht : 0<tensorDen) (hd : 0<dtDen) :
    0<sharedDenominator tensorDen dtDen := by
  unfold sharedDenominator q48
  positivity

theorem post_integral_clamp (action strain : ℤ) (tensorDen dtNum dtDen : ℕ)
    (ht : 0<tensorDen) (hd : 0<dtDen) :
    (lowerNumerator action strain tensorDen dtNum:ℝ)/(sharedDenominator tensorDen dtDen:ℝ)=
      max 0 ((dtNum:ℝ)*(-(2*(q48:ℝ)*(action:ℝ)+(tensorDen:ℝ)*(strain:ℝ)))/
        (4*(dtDen:ℝ)*151200*(tensorDen:ℝ)*(q48:ℝ)^2)) := by
  have ht' : (tensorDen:ℝ)>0 := by exact_mod_cast ht
  have hd' : (dtDen:ℝ)>0 := by exact_mod_cast hd
  have hq : (q48:ℝ)>0 := by norm_num [q48]
  have hn : (dtNum:ℝ)≥0 := by positivity
  by_cases sign : 0≤minorant action strain tensorDen
  · have cast_minorant : ((minorant action strain tensorDen).toNat:ℝ)=
        -(2*(q48:ℝ)*(action:ℝ)+(tensorDen:ℝ)*(strain:ℝ)) := by
      have cast_equal : ((minorant action strain tensorDen).toNat:ℝ)=
          (minorant action strain tensorDen:ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg sign
      rw [cast_equal]
      simp [minorant]
    have nonnegative : 0≤(-(2*(q48:ℝ)*(action:ℝ)+(tensorDen:ℝ)*(strain:ℝ))) := by
      exact_mod_cast sign
    rw [max_eq_right (div_nonneg (mul_nonneg hn nonnegative) (by positivity))]
    unfold lowerNumerator sharedDenominator
    push_cast
    rw [cast_minorant]
    field_simp
    ring
  · have zero : (minorant action strain tensorDen).toNat=0 := by
      exact Int.toNat_eq_zero.mpr (by omega)
    have nonpositive : -(2*(q48:ℝ)*(action:ℝ)+(tensorDen:ℝ)*(strain:ℝ))≤0 := by
      have h : minorant action strain tensorDen≤0 := by omega
      exact_mod_cast h
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hn nonpositive) (by positivity))]
    simp [lowerNumerator,zero]

theorem upper_fraction (rawNumerator : ℕ) (trace : ℤ) (tensorDen dtNum dtDen : ℕ)
    (ht : 0<tensorDen) (hd : 0<dtDen)
    (nonnegative : 0≤upperSigned rawNumerator trace dtNum) :
    (upperNumerator rawNumerator trace dtNum:ℝ)/(sharedDenominator tensorDen dtDen:ℝ)=
      (3*(rawNumerator:ℝ)-(trace:ℝ)*(dtNum:ℝ))/
        (12*(dtDen:ℝ)*151200*(tensorDen:ℝ)^2) := by
  have ht' : (tensorDen:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt ht
  have hd' : (dtDen:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hd
  have hq : (q48:ℝ)≠0 := by norm_num [q48]
  unfold upperNumerator sharedDenominator
  push_cast
  have cast_equal : ((upperSigned rawNumerator trace dtNum).toNat:ℝ)=
      (upperSigned rawNumerator trace dtNum:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg nonnegative
  rw [cast_equal]
  simp only [upperSigned,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  field_simp [ht',hd',hq]
  ring

/-- Conservative bounds cover all products in source order. The source does
not compare independently-denominated endpoint ratios by cross multiplication. -/
theorem shared_capacity_constants :
    (3*((2:ℕ)^3776)+(2:ℕ)^3712*2^64)*q48^2<2^3875 ∧
    (2*q48*2^1942+2^1300*2^172)*2^64*2^1300*3<2^3358 ∧
    ((2:ℕ)^1300)^2*2^64*(12*151200)*q48^2<2^2781 ∧
    2^3875<Navier.FreeSurface.ResidualArithmetic.capacity ∧
    2^3358<Navier.FreeSurface.ResidualArithmetic.capacity ∧
    2*2^2781<Navier.FreeSurface.ResidualArithmetic.capacity := by
  norm_num [q48,Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix]

end
end Navier.CompleteWorkWitness.Budgets
