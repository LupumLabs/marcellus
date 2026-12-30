import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakRate
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPicking

/-! # Keep the original per-column row allowance

Reserve half of the previous cutoff for the earlier tests. The other
half pays for a personal area bound and loss along the chosen direction.
Only fixed polynomial factors change in the required entry threshold.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakAllowance

open SignSpread JointExponent JointBitBudget Filter MeasureTheory RaySurface Set
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n L d b c J : ℕ}

def quota (L : ℕ) := 2^(6*L-1)

def funded (n L b c : ℕ) :=
  2 * (JointAlong.price n L b c + JointWeakArea.budget n (cut L)) ≤ 2^(5*L)

theorem twice (hl : 0 < L) : 2 * quota L = 2^(6*L) := by
  rw [quota,mul_comm,← pow_succ,show 6*L-1+1=6*L by omega]

theorem small (hl : 0 < L) : 2^(5*L) ≤ quota L :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem room (hl : 0 < L) (h : funded n L b c) :
    2 * (2^L * JointRoute.price n (cut L)) ≤ quota L := by
  have pay : 2 * (2 * JointRoute.price n (cut L)) ≤ 2^(5*L) := by
    unfold funded JointAlong.price at h
    omega
  have full := Nat.mul_le_mul_left (2^L) pay
  rw [← pow_add,show L+5*L=6*L by omega,← twice hl] at full
  rw [mul_left_comm (2^L) 2,mul_left_comm (2^L) 2] at full
  omega

theorem afford (hd : 0 < d) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ c ≤ 2^(bits n d), funded n (bits n d) b c := by
  let A := 2 * (JointRatePlan.base b + 2^225)
  filter_upwards [Rate.poly A (64*d*32) 49 (by omega),eventually_gt_atTop 0] with n pay pos
  have eq : bits n d = n/(64*d*32) := Nat.div_div_eq_div_mul ..
  rw [← eq] at pay
  intro c size
  let L := bits n d
  have f := JointRatePlan.polynomial pos (eq.le.trans (Nat.div_le_self ..)) size b
  have g := JointWeakRate.polynomial pos L
  have h : 2^(3*L) ≤ 2^(4*L) := Nat.pow_le_pow_right (by decide) (by omega)
  have k : n^37 ≤ n^49 := Nat.pow_le_pow_right pos (by decide)
  unfold funded
  calc
    _ ≤ 2 * (JointRatePlan.base b * n^49 * 2^(4*L) + 2^225 * n^49 * 2^(4*L)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (f.trans (by gcongr)) (g.trans (by gcongr)))
    _ = A * n^49 * 2^(4*L) := by unfold A; ring
    _ ≤ 2^L * 2^(4*L) := Nat.mul_le_mul_right _ pay
    _ = 2^(5*L) := by rw [← pow_add,show L+4*L=5*L by omega]

theorem union {X Y Z : Set Plane} {r s : ℕ} (hl : 0 < L)
    (inc : Z ⊆ X ∪ Y) (fee : 2 * (r+s) ≤ 2^(5*L))
    (x : (↑(quota L+1) : ℝ≥0∞) * volume X ≤ r)
    (y : (↑(quota L+1) : ℝ≥0∞) * volume Y ≤ s) : 2^L * volume Z ≤ 1 := by
  apply JointPicking.fraction
  have h : (↑(2^(6*L)+1 : ℕ) : ℝ≥0∞) ≤ ↑(2*(quota L+1)) :=
    Nat.cast_le.mpr (by have := twice hl; omega)
  apply le_trans (mul_le_mul' h ((measure_mono inc).trans (measure_union_le X Y)))
  apply le_trans _ (show (↑(2*(r+s)) : ℝ≥0∞) ≤ 2^(5*L) by exact_mod_cast fee)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add r,mul_assoc,mul_add (↑(quota L+1) : ℝ≥0∞)]
  exact mul_le_mul_right (add_le_add x y) _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakAllowance
