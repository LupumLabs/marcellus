import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualRows

/-! # Every obstruction is visible at low axial order

The normalized signed rows are bounded by 2^72 times the reciprocal
relative determinants. The consequent axial tail bound charges only
the common mixed coordinates of each row. If the budget holds, a
moment exceeding one half has total axial order strictly below m.
There is no bound asserted here on its transverse exponents.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualBound

open HeightAdaptiveShared HeightAdaptiveDualRows HeightLaurentCost
open Electrostatics LiftProject BranchFlatMoment Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v x : ι → Space} {z u b : ι → ℝ}
  {m B n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def axial (v : ι → Space) (z : ι → ℝ) (i : ι) := max |z i| |v i 0|

def Paid (p : Fin n → Space) (q : Fin n → ℝ) (x v : ι → Space)
    (z b : ι → ℝ) (m : ℕ) :=
  (∀ i, 1 ≤ b i * |relative p q (x i)|) ∧
    2^73 * (∑ i, axial v z i ^ m * b i) ≤ 1

theorem prices (h : Chart p q x v z) (paid : Paid p q x v z b m)
    (test : Test v z u 1) (i : ι) : |u i| ≤ 2^72*b i := by
  have le := ((h.atom i).control zero_le_one test).base 0
  have bound : |u i| * |relative p q (x i)| ≤ 2^72 := by
    simpa [moment,mon_zero,abs_mul] using le
  have pos := (pos_of_mul_pos_left (zero_lt_one.trans_le (paid.1 i)) (abs_nonneg _)).le
  apply (le_mul_of_one_le_right (abs_nonneg (u i)) (paid.1 i)).trans
  rw [mul_comm (b i),← mul_assoc]
  exact mul_le_mul_of_nonneg_right bound pos

theorem long (h : Chart p q x v z) (paid : Paid p q x v z b m)
    (test : Test v z u 1) (k : ℕ) (d : Index) (late : m ≤ k + d 0) :
    |moment v (fun i => u i*z i^k) d| ≤ 1/2 := by
  have each (i : ι) : |u i*z i^k*mon d (v i)| ≤ 2^72 * (axial v z i ^ m * b i) := by
    have lo : 0 ≤ axial v z i := (abs_nonneg _).trans (le_max_left ..)
    have hi : axial v z i ≤ 1 := (h.small i).trans (by norm_num)
    have bound : |z i|^k * |v i 0|^(d 0) ≤ axial v z i ^ m := by
      apply le_trans _ (pow_le_pow_of_le_one lo hi late)
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left ..) _)
        (pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _) (by positivity) (by positivity)
    simp only [mon,Fin.prod_univ_three,abs_mul,abs_pow]
    have cmp := mul_le_of_le_one_right
      (by positivity : 0 ≤ |v i 0| ^ d 0 * |v i 1| ^ d 1)
      (pow_le_one₀ (abs_nonneg _) (h.box i 2) (n := d 2))
    have mid := cmp.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg _) (h.box i 1)))
    apply (mul_le_mul_of_nonneg_left mid (by positivity : 0 ≤ |u i| * |z i| ^ k)).trans
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left bound (abs_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (prices h paid test i)
        (pow_nonneg lo m)).trans_eq (by ring))
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun i _ => each i)).trans
  rw [← mul_sum]
  linarith only [paid.2]

theorem witness (h : Chart p q x v z) (paid : Paid p q x v z b m)
    (f : Fin B → ι → ℝ) (many : B*width m < Fintype.card ι) :
    ∃ u, Kills v z u m f ∧ Test v z u 1 ∧ (∀ i, |u i| ≤ 2^72*b i) ∧
      ∃ k d, k+d 0 < m ∧ 1/2 < |moment v (fun i => u i*z i^k) d| := by
  have small (i) : |z i| ≤ 1 := (le_max_left ..).trans ((h.small i).trans (by norm_num))
  obtain ⟨u,kill,test,k,d,big⟩ := normalized h.injective h.box small f many
  exact ⟨u,kill,test,prices h paid test,k,d,lt_of_not_ge fun late =>
    big.not_ge (long h paid test k d late),big⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualBound
