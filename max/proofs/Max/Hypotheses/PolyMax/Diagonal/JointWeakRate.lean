import Max.Hypotheses.PolyMax.Diagonal.JointWeakArea
import Max.Hypotheses.PolyMax.Diagonal.JointWeakDebit
import Max.Hypotheses.PolyMax.Diagonal.JointBitBudget

/-! # Polynomial cost of the named regular entry test

At depth 2^floor(L/2) the total area costs at most 2^225 n^49 times 2^(3L).
-/
namespace Max.Hypotheses.PolyMax.Diagonal.JointWeakRate

open Electrostatics RayRationalFrame RayShiftPivot RayShiftGrid JointWeak JointWeakFloor
open JointWeakEntry JointWeakDebit JointBitBudget SignSpread
open Set MeasureTheory Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n L d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {τ : ℝ} {T : Finset Space}

theorem labels (hn : 0 < n) : Fintype.card (Tag n) ≤ 2048*n^4 := by
  have e : Fintype.card (Tag n) =
      6*n*(n+6 + (16*n^2+1)*((3+3*(2*n))*2)) := by
    unfold Tag Chart JointWeakWall.Index JointConeFace.Face JointWeakWall.Row
    unfold Label RayShiftMoment.Row
    rw [← Nat.card_eq_fintype_card]
    have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
    simp only [Nat.card_prod,Nat.card_sum,Nat.card_fin,hb,width]
    ring
  rw [e]
  have h : 16*n^2+1 ≤ 17*n^2 := by nlinarith
  have s : n+6 ≤ 7*n^3 := by
    have : n ≤ n^3 := by simpa using Nat.pow_le_pow_right hn (show 1 ≤ 3 from by decide)
    omega
  have r : 3+3*(2*n) ≤ 9*n := by omega
  calc
    _ ≤ 6*n*(7*n^3 + (17*n^2)*(9*n*2)) := by gcongr
    _ = (6*(7+17*9*2))*n^4 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem polynomial (hn : 0 < n) (L : ℕ) :
    JointWeakArea.budget n (cut L) ≤ 2^225 * n^49 * 2^(3*L) := by
  have s : cut L+1 ≤ 2*cut L := by
    have := Nat.one_le_two_pow (n := L/2)
    unfold cut
    omega
  have k := labels hn
  have t : (cut L+1)^6 ≤ 2^6 * 2^(3*L) := by
    apply (Nat.pow_le_pow_left s 6).trans
    rw [mul_pow,cut,← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  unfold JointWeakArea.budget JointWeakPrice.budget
  calc
    _ ≤ 2048*n^4 * (2^208*n^45*(2^6 * 2^(3*L))) := by gcongr
    _ = _ := by ring

end
end Max.Hypotheses.PolyMax.Diagonal.JointWeakRate
