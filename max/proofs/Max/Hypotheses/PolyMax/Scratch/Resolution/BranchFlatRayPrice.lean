import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentRate
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightQuantile

/-! # Balancing annular charts against tiny determinants

A cutoff after about 2^(n/3) shells costs n/3 bits and leaves
a tail of order 2^(2n/3), with polynomial dependence on the label
count, the bit height and the inverse gain of the second derivative.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRayPrice

set_option autoImplicit false

variable {n : ℕ}

def third (n : ℕ) := (n+2)/3

def cutoff (n : ℕ) := 2^third n + 6*n + 21

def boxes (n h M K : ℕ) := third n + 2*Nat.clog 2 n + Nat.clog 2 h + 3*(M+K) + 174

def charge (n h M K : ℕ) := 2*third n + Nat.clog 2 n + Nat.clog 2 h + 2*(M+K) + 87

def price (n h M K : ℕ) := 2*third n + 4*Nat.clog 2 n + Nat.clog 2 h + 3*(M+K) + 183

theorem levels (hn : 0 < n) : cutoff n + 1 ≤ 2^(third n + Nat.clog 2 n + 5) := by
  have le := Nat.le_pow_clog (by decide : 1 < 2) n
  have pos := Nat.two_pow_pos (third n)
  rw [pow_add,pow_add]
  unfold cutoff
  nlinarith

theorem many (hn : 0 < n) (h M K : ℕ) :
    2^HeightMomentRate.width n h M * (cutoff n + 1) * 2^(3*(K+7+1+23)) ≤
      2^boxes n h M K := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (levels hn))).trans_eq ?_
  rw [← pow_add,← pow_add]
  congr 1
  unfold HeightMomentRate.width boxes
  omega

theorem pay (n h M K : ℕ) : n + Nat.clog 2 h + boxes n h M K ≤ 2*charge n h M K := by
  unfold charge boxes third
  omega

theorem combine (hn : 0 < n) (h M K : ℕ) :
    (18*n+87)*2^boxes n h M K + 2^(charge n h M K + 2*Nat.clog 2 n+17) +
      h*2^HeightCube.scale n / 2^third n ≤ 2^price n h M K := by
  let e := 2*third n + 4*Nat.clog 2 n + Nat.clog 2 h + 3*(M+K) + 181
  have coeff : 18*n+87 ≤ 2^(Nat.clog 2 n+7) := by
    rw [pow_add]
    have le := Nat.le_pow_clog (by decide : 1 < 2) n
    omega
  have first : (18*n+87)*2^boxes n h M K ≤ 2^e := by
    apply (Nat.mul_le_mul_right _ coeff).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold e boxes; omega)
  have second : 2^(charge n h M K + 2*Nat.clog 2 n+17) ≤ 2^e :=
    Nat.pow_le_pow_right (by decide) (by unfold e charge; omega)
  have last : h*2^HeightCube.scale n / 2^third n ≤ 2^e := by
    apply Nat.div_le_of_le_mul
    apply (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) h)).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold e third HeightCube.scale; omega)
  rw [show price n h M K = e + 2 by rfl,pow_add _ e 2]
  omega

end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRayPrice
