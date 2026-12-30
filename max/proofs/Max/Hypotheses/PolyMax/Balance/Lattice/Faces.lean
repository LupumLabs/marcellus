import Max.Hypotheses.PolyMax.Balance.Lattice.Basic

/-! # Bounds on the four sides of the row rectangles

A telescoping majorant controls each one-sided first moment on a vertical
face. On the lower face use the tangent line to the inverse cube at 1/2
for two neighboring sites. Over a site a single term already suffices.
-/

namespace Max.Hypotheses.PolyMax.Balance.Lattice

open Finset Set

set_option autoImplicit false
noncomputable section

private def tail (k : ℝ) : ℝ := 1 / (max k 0 + 1/2)

private theorem tail_nonneg (k : ℝ) : 0 ≤ tail k := by unfold tail; positivity

private theorem tail_le (k : ℝ) : tail k ≤ 2 := by
  unfold tail
  rw [div_le_iff₀ (by positivity)]
  linarith [le_max_right k (0 : ℝ)]

private theorem step {k : ℝ} {z : ℝ × ℝ} {j : ℕ} (int : k ≤ 0 ∨ 1 ≤ k)
    (sq : (z.1-j)^2 = (k - 1/4)^2) :
    k * wt z j ≤ 15/124 * (tail (k-1) - tail k) := by
  rcases int with h | h
  · simpa [tail,max_eq_right h,max_eq_right (show k-1 ≤ 0 by linarith)] using
      mul_nonpos_of_nonpos_of_nonneg h (wt_nonneg z j)
  have p : 0 < k - 1/4 := by linarith
  have r : k - 1/4 ≤ radius z j := by
    rw [radius,sq,Real.le_sqrt (by linarith) (by positivity)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have q : 0 < k - 1 + 1/2 := by linarith
  have t : 0 < k + 1/2 := by linarith
  have hk : 0 ≤ k := by linarith
  calc
    _ ≤ k * ((2/31) / (k - 1/4)^3) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (pow_le_pow_left₀ p.le r 3)) hk
    _ ≤ _ := by
      rw [tail,tail,max_eq_left (sub_nonneg.mpr h),max_eq_left hk]
      have : 0 < k * 4 - 1 := by linarith
      have : 0 < 2 * (k - 1) + 1 := by linarith
      field_simp
      nlinarith [pow_nonneg (sub_nonneg.mpr h) 3, sq_nonneg (k-1)]

theorem right (m i : ℕ) (Z : ℝ) :
    moment m (i+1/4,Z) - i * mass m (i+1/4,Z) < 1/4 := by
  let z : ℝ × ℝ := (i+1/4,Z)
  let f (j : ℕ) := tail ((j : ℝ) - i - 1)
  calc
    _ = ∑ j : Fin m, ((j : ℝ) - i) * wt z j := by
      simp only [moment,mass,z,mul_sum,sub_mul,sum_sub_distrib]
    _ ≤ ∑ j : Fin m, 15/124 * (f j - f (j+1)) := by
      apply sum_le_sum
      intro j _
      have shift : f (j+1) = tail ((j : ℝ) - i) := by simp [f]; ring_nf
      rw [shift]
      apply step
      · rcases le_or_gt j.val i with h|h
        · left; exact sub_nonpos.mpr (by exact_mod_cast h)
        · right; rw [le_sub_iff_add_le']; exact_mod_cast Nat.succ_le_of_lt h
      · dsimp [z]; ring
    _ = 15/124 * (f 0 - f m) := by
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)), sum_range_sub']
    _ < _ := by
      unfold f
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub (tail_le _)
        (tail_nonneg _)) (by norm_num)) (by norm_num)

theorem left (m i : ℕ) (Z : ℝ) :
    i * mass m (i-1/4,Z) - moment m (i-1/4,Z) < 1/4 := by
  let z : ℝ × ℝ := (i-1/4,Z)
  let f (j : ℕ) := tail ((i : ℝ) - j)
  calc
    _ = ∑ j : Fin m, ((i : ℝ) - j) * wt z j := by
      simp only [moment,mass,z,mul_sum,sub_mul,sum_sub_distrib]
    _ ≤ ∑ j : Fin m, 15/124 * (f (j+1) - f j) := by
      apply sum_le_sum
      intro j _
      have shift : f (j+1) = tail ((i : ℝ) - j - 1) := by simp [f]; ring_nf
      rw [shift]
      apply step
      · rcases le_or_gt i j.val with h|h
        · left; exact sub_nonpos.mpr (by exact_mod_cast h)
        · right; rw [le_sub_iff_add_le']; exact_mod_cast Nat.succ_le_of_lt h
      · dsimp [z]; ring
    _ = 15/124 * (f m - f 0) := by
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j), sum_range_sub]
    _ < _ := by
      unfold f
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub (tail_le _)
        (tail_nonneg _)) (by norm_num)) (by norm_num)

private theorem radius_le {Y d : ℝ} {j : ℕ} (hd : 0 ≤ d) (eq : (Y-j)^2 = d^2) :
    radius (Y,1/1000) j ≤ d + 1/1000 := by
  simp only [radius,eq]
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by linarith⟩

theorem above_site {m : ℕ} (i : Fin m) {Y : ℝ}
    (hy : Y ∈ Icc ((i : ℝ)-1/4) ((i : ℝ)+1/4)) :
    1 < mass m (Y,1/1000) := by
  have b : |Y-i| ≤ 1/4 := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have r := radius_le (Y := Y) (j := i) (abs_nonneg (Y-i)) (sq_abs _).symm
  have h : radius (Y,1/1000) i ≤ 1/4 + 1/1000 := r.trans (by gcongr)
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun j : Fin m => wt (Y,1/1000) j)
    (fun j _ => wt_nonneg _ _) (mem_univ i))
  have p := radius_pos (z := (Y,1/1000)) (by norm_num) i
  rw [wt,lt_div_iff₀ (by positivity)]
  linarith [pow_le_pow_left₀ p.le h 3]

private theorem tangent {Y d : ℝ} {j : ℕ} (hd : 0 ≤ d) (eq : (Y-j)^2 = d^2) :
    (2/31)*(32-48*(d+1/1000)) ≤ wt (Y,1/1000) j := by
  let r := radius (Y,1/1000) j
  have hr : 0 < r := radius_pos (z := (Y,1/1000)) (by norm_num) j
  have bound : r ≤ d+1/1000 := radius_le hd eq
  calc
    _ ≤ (2/31)*(32-48*r) := by linarith
    _ ≤ (2/31)/r^3 := by
      rw [le_div_iff₀ (by positivity)]
      have : 0 ≤ (2*r-1)^2*(12*r^2+4*r+1) := by positivity
      linarith

theorem above_gap {m : ℕ} {i j : Fin m} (hj : j.val = i.val + 1) {Y : ℝ}
    (hy : Y ∈ Icc ((i : ℝ)+1/4) ((j : ℝ)-1/4)) :
    1 < mass m (Y,1/1000) := by
  have step : (j : ℝ) = i+1 := by exact_mod_cast hj
  have a := tangent (Y := Y) (j := i) (d := Y-i) (by linarith [hy.1]) rfl
  have b := tangent (Y := Y) (j := j) (d := j-Y) (by linarith [hy.2]) (by ring)
  have ne : i ≠ j := fun h => by subst j; omega
  refine lt_of_lt_of_le ?_ (sum_le_sum_of_subset_of_nonneg
    (f := fun k : Fin m => wt (Y,1/1000) k)
    (subset_univ ({i,j} : Finset (Fin m))) (fun _ _ _ => wt_nonneg _ _))
  rw [sum_pair ne]
  linarith

theorem high (m : ℕ) (Y : ℝ) : mass m (Y,m+1) < 1 := by
  have h : 0 < (m : ℝ) + 1 := by positivity
  calc
    _ ≤ ∑ _ : Fin m, 1/((m : ℝ)+1) := by
      apply sum_le_sum
      intro j _
      have r : (m : ℝ) + 1 ≤ radius (Y,m+1) j := by
        rw [radius,Real.le_sqrt h.le (by positivity)]
        exact le_add_of_nonneg_left (sq_nonneg _)
      have b : (m : ℝ) + 1 ≤ radius (Y,m+1) j ^ 3 :=
        r.trans (le_self_pow₀ (by linarith) (by norm_num))
      exact div_le_div₀ (by norm_num) (by norm_num) h b
    _ < _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← mul_div_assoc,div_lt_iff₀ h]
      linarith

end
end Max.Hypotheses.PolyMax.Balance.Lattice
