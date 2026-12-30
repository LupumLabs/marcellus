import Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcJoint

/-! # Exponentially many rows can avoid every exact angular collision

This is an additional necessary property of the maximizing array at a
jump. The original rows, component precision, bit profiles, timing and
the selected third of the labels are unchanged. For each start and
affordable label set there is one shared subset of companions, with at
least half the original exponent. Angular resolution is still open.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcRate

open Filter Finset DeleteWitness ArcCount ArcConflict ArcJoint

set_option autoImplicit false
noncomputable section


open Rates TubeWidth DeleteThree

variable {n d : ℕ}

theorem polynomial (h : 1 ≤ n) : loss n ≤ 116*n^7 := by
  have lo : n ≤ n^3 := by
    simpa using Nat.pow_le_pow_right h (by decide : 1 ≤ 3)
  have mid : n^2 ≤ n^3 := Nat.pow_le_pow_right h (by decide)
  have p : ArcCount.price n 1 ≤ 29*n^3 := by
    unfold ArcCount.price
    omega
  have up : n+1 ≤ 2*n := by omega
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right n up) 2) p).trans_eq
    (by ring)

theorem pay (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2^(depth n d/2)*loss n ≤ 2^(depth n d) := by
  filter_upwards [Rate.poly 116 (64*d*2) 7 (by omega),eventually_ge_atTop 1] with n h pos
  rw [← Nat.div_div_eq_div_mul] at h
  have b : loss n ≤ 2^(depth n d/2) := (polynomial pos).trans h
  refine (Nat.mul_le_mul_left _ b).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Rich (A : Table n) (d : ℕ) : Prop :=
  let e := depth n d
  ∀ x ∈ A.T, ∀ S ⊆ A.L, Fits n e S.card →
    ∃ U ⊆ A.T, x ∈ U ∧ 2^(e/2) < U.card ∧ Shared A e x S U ∧ Separate A U

theorem rich [NeZero n] {A : Table n} (h : Hard A d)
    (room : 2^(depth n d/2)*loss n ≤ 2^(depth n d)) : Rich A d := by
  intro x hx S sub fit
  obtain ⟨U,inc,keep,many,joint,sep⟩ := pack h x hx S sub fit
  exact ⟨U,inc,keep,lt_of_mul_lt_mul_right (room.trans_lt many) (Nat.zero_le _),joint,sep⟩

theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], DeleteRate.Jump n d →
      ∃ A : Table n, Hard A d ∧ Rich A d ∧ ∃ k, Uniform A d k := by
  filter_upwards [DeleteWitness.necessary hd,pay hd] with n get room
  intro inst jump
  obtain ⟨A,h⟩ := get jump
  exact ⟨A,h,rich h room,common h⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcRate
