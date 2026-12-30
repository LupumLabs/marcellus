import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeries
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCoulomb
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBitBudget

/-! # Polynomial cost of signed comparison to the first n terms

A fixed menu of 36n² signed models with 4n auxiliary readings per
model costs at most 2¹⁸⁰ n³⁷ (d+1)⁶ in the angular comparison.
The exponent of the bit count stays six.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSeriesPrice

open Electrostatics RaySeriesFrame RaySeriesModel RaySeriesRecords JointProbe
open RayRationalFrame RaySurface RayAtlas RayIntegral Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n d : ℕ}

def budget (n d : ℕ) := 2^180*n^37*(d+1)^6

theorem degree_bound (pos : 0 < n) (d : ℕ) :
    n + degree n (d+3) ≤ 2^20*n^2*(d+1) := by
  have h : n+(d+3)+1 ≤ 6*n*(d+1) := by
    have l : d ≤ n*d := Nat.le_mul_of_pos_left d pos
    rw [mul_add,mul_one,mul_assoc]
    omega
  have f : n ≤ n^2*(d+1) := by
    refine le_trans (by simpa using Nat.pow_le_pow_right pos (show 1 ≤ 2 from by decide)) ?_
    exact Nat.le_mul_of_pos_right _ (by positivity)
  unfold RaySeriesModel.degree
  refine (Nat.add_le_add f (Nat.mul_le_mul_left _ h)).trans ?_
  calc
    _ = (1+2^16*6) * n^2*(d+1) := by ring
    _ ≤ _ := by gcongr; norm_num

theorem price (pos : 0 < n) (d : ℕ) :
    JointTransfer.price n (degree n (d+3)) (Fintype.card (Key n)) (Fintype.card (Slot n)) ≤
      budget n d := by
  have a : Fintype.card (Key n) = 36*n^2 := by simp [Key,Chart,Row]; ring
  have b : Fintype.card (Slot n) = 4*n := by simp [Slot,Row]; ring
  rw [a,b]
  have c : 3+4*n ≤ 8*n := by omega
  apply (JointPrices.model pos _ _ _).trans
  have r := degree_bound pos d
  calc
    _ ≤ 2^45*(36*n^2)*(8*n)^2*n^21*(2^20*n^2*(d+1))^6 := by gcongr
    _ = (2^45*36*8^2*2^120)*n^37*(d+1)^6 := by ring
    _ ≤ _ := by unfold budget; gcongr; norm_num

theorem half (n L : ℕ) :
    budget n (JointBitBudget.cut L) ≤ 2^186*n^37*2^(3*L) := by
  have s : 2^(L/2)+1 ≤ 2*2^(L/2) := by
    have := Nat.one_le_two_pow (n := L/2)
    omega
  unfold budget JointBitBudget.cut
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s 6)).trans ?_
  rw [mul_pow,← pow_mul,show L/2*6 = 6*(L/2) by omega,← mul_assoc]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact le_of_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSeriesPrice
