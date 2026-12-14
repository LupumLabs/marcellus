import Max.Arithmetic.DyadicBoundary

/-!. A common divisor for the maximal minors of the quadratic boundary. -/

namespace Max.Arithmetic.DyadicBoundary

open Matrix DyadicFrontier

set_option autoImplicit false

/-- Multiply column j by 2^(d j) to extract 2^(r i) from each row i.
A nonzero minor pays each column cost at most once. -/
theorem weighted {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℤ) (r : I → ℕ) (d : J → ℕ) {k : ℕ}
    (cost : (∑ j, d j) + k ≤ ∑ i, r i)
    (entry : ∀ i j, (2 : ℤ) ^ r i ∣ 2 ^ d j * M i j)
    (f : I → J) : (2 : ℤ) ^ k ∣ (M.submatrix id f).det := by
  by_cases hf : Function.Injective f
  · have hs : ∑ i, d (f i) ≤ ∑ j, d j := by
      rw [← Finset.sum_image hf.injOn]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    choose Q hQ using entry
    let B := Matrix.of fun (i j : I) => Q i (f j)
    have he : Matrix.of (fun i j => (2 : ℤ) ^ d (f j) * M.submatrix id f i j) =
        Matrix.of (fun i j => (2 : ℤ) ^ r i * B i j) := by
      ext i j
      exact hQ i (f j)
    have eq := congrArg Matrix.det he
    rw [det_mul_row, det_mul_column,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at eq
    apply (mul_dvd_mul_iff_left (pow_ne_zero (∑ i, d (f i)) (by decide : (2 : ℤ) ≠ 0))).mp
    rw [← pow_add, eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ ((Nat.add_le_add_right hs _).trans cost)) _
  · obtain ⟨i, j, e, hij⟩ := Function.not_injective_iff.mp hf
    rw [det_zero_of_column_eq hij (fun k => by simp [e])]
    exact dvd_zero _

private abbrev Depth (k : ℕ) (x : ℤ) : Prop := (2 : ℤ)^k ∣ x

private lemma Depth.times {k l : ℕ} {x y : ℤ} (hx : Depth k x) (hy : Depth l y) :
    Depth (k+l) (x*y) := by
  unfold Depth
  rw [pow_add]
  exact mul_dvd_mul hx hy

private lemma Depth.right {k : ℕ} {x : ℤ} (hx : Depth k x) (y : ℤ) :
    Depth k (x*y) := dvd_mul_of_dvd_left hx _

private lemma Depth.scale {k r d : ℕ} {x : ℤ} (hx : Depth k x) (h : r ≤ d+k) :
    (2 : ℤ)^r ∣ 2^d * x := by
  apply dvd_trans (pow_dvd_pow _ h)
  rw [pow_add]
  exact mul_dvd_mul_left _ hx

/-- Only columns 0, 1 and 2 need scaling. The parameters t, a, b, c
bound the valuations at n, n - 1, n + 1 and both n ± 2, respectively.
We do not need to count factors from either n - 3 or n + 3. -/
private lemma certificate {n : ℤ} {k t a b c : ℕ}
    (ht : Depth t n) (ha : Depth a (n-1)) (hb : Depth b (n+1))
    (hl : Depth c (n-2)) (hr : Depth c (n+2))
    (x y z u v w : ℕ)
    (cost : u + v + w + k ≤ 33 + x + y + z)
    (rows : x ≤ 17 ∧ y ≤ 17 ∧ z ≤ 17)
    (col₀ : 8 ≤ u+t ∧ 17 ≤ u+(6+t+c+a) ∧ x ≤ u+(4+t+c+a) ∧
      y ≤ u+(t+a) ∧ z ≤ u+t)
    (col₁ : 8 ≤ v+(3+t+b) ∧ x ≤ v+(6+t+c+a+b) ∧
      y ≤ v+(8+t+a+b) ∧ z ≤ v+(t+b))
    (col₂ : y ≤ w+(6+t+a+b+c) ∧ z ≤ w+(4+t+b+c))
    (others : z ≤ 6+t+b+c ∧ y ≤ 12+t+a ∧ z ≤ 9+t)
    (f : Fin 6 → Fin 12) : (2 : ℤ)^k ∣ ((matrix n).submatrix id f).det := by
  apply weighted (matrix n) ![8,8,17,x,y,z] ![u,v,w,0,0,0,0,0,0,0,0,0]
  · simp [Fin.sum_univ_succ]
    omega
  have h40 : Depth 3 40 := by decide
  have h256 : Depth 8 256 := by decide
  have h17 : Depth 17 131072 := by decide
  have hm : Depth 6 (-1600) := by decide
  have hp : Depth 6 1600 := by decide
  have h12 : Depth 12 20480 := by decide
  obtain ⟨hx, hy, hz⟩ := rows
  obtain ⟨h10, h20, h30, h40', h50⟩ := col₀
  obtain ⟨h11, h31, h41, h51⟩ := col₁
  obtain ⟨h42, h52⟩ := col₂
  obtain ⟨h53, h46, h56⟩ := others
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact dvd_mul_of_dvd_right (dvd_zero _) _ | skip
  · exact ((h40.times ht).times ha).scale (show 8 ≤ u+(3+t+a) by omega)
  · exact h256.scale (le_refl 8)
  · exact (ht.right _).scale h10
  · exact ((h40.times ht).times hb).scale h11
  · exact h256.scale (le_refl 8)
  · exact ((((hm.times ht).right _).times hl).times ha).scale h20
  · exact h17.scale (le_refl 17)
  · have hm80 : Depth 4 (-80) := by decide
    exact ((((hm80.times ht).times hl).times ha).right _).scale h30
  · exact ((((hm.times ht).times hl).times ha).times hb).scale h31
  · exact h17.scale hx
  · have hneg : Depth t (-n) := dvd_neg.mpr ht
    exact ((hneg.times ha).right _).scale h40'
  · have h8 : Depth 8 6400 := by decide
    exact (((h8.times ht).times ha).times hb).scale h41
  · exact ((((hp.times ht).times ha).times hb).times hr).scale h42
  · exact ((h12.times ht).times ha).scale (show y ≤ 0 + (12+t+a) by omega)
  · exact h17.scale hy
  · have h5 : Depth t (5*n) := dvd_mul_of_dvd_right ht _
    exact ((h5.right _).right _).scale h50
  · exact ((ht.times hb).right _).scale h51
  · have h80 : Depth 4 80 := by decide
    exact ((((h80.times ht).times hb).times hr).right _).scale h52
  · exact ((((hp.times ht).times hb).times hr).right _).scale
      (show z ≤ 0 + (6+t+b+c) by omega)
  · have h9 : Depth 9 512 := by decide
    exact ((h9.times ht).right _).scale (show z ≤ 0 + (9+t) by omega)
  · exact ((h12.times ht).times hb).scale (show z ≤ 0 + (12+t+b) by omega)
  · exact h17.scale hz

private lemma depth_natCast (n : ℕ) : Depth (ν n) n := by
  have h := Int.natCast_dvd_natCast.mpr (pow_padicValNat_dvd (p := 2) (n := n))
  rw [Int.natCast_pow, Nat.cast_ofNat] at h
  exact h

/-- Four choices of row and column weights suffice, even at orders 2 and 3. -/
theorem matrix_lower {n : ℕ} (hn : 2 ≤ n) (f : Fin 6 → Fin 12) :
    (2 : ℤ) ^ (84 - DyadicFrontier.gain n 9) ∣ ((matrix n).submatrix id f).det := by
  have ht := depth_natCast n
  have ha := depth_natCast (n-1)
  have hb := depth_natCast (n+1)
  rw [Nat.cast_sub (by omega), Nat.cast_one] at ha
  rw [Nat.cast_add, Nat.cast_one] at hb
  unfold gain
  rw [if_neg (by decide : 9 ≠ 0), if_neg (by omega : n ≠ 1)]
  rcases neighbors hn with ⟨he, ht', ha', hb'⟩ | ⟨ho, ht', h⟩
  · rw [if_pos he]
    rw [ha'] at ha
    rw [hb'] at hb
    have h2 := (pow_dvd_pow (2 : ℤ) ht').trans ht
    rw [pow_one] at h2
    have hl : Depth 1 ((n : ℤ)-2) := dvd_sub h2 (dvd_refl _)
    have hr : Depth 1 ((n : ℤ)+2) := dvd_add h2 (dvd_refl _)
    by_cases hsmall : ν n ≤ 4
    · apply certificate ht ha hb hl hr 15 10 8 (10-ν n) (8-ν n) (3-ν n)
      all_goals omega
    · apply certificate ht ha hb hl hr 17 (min 17 (7+ν n)) (min 17 (5+ν n))
        (min 7 (17-ν n)) (min 5 (17-ν n)) 0
      all_goals omega
  · rw [if_neg ho]
    rw [ht'] at ht
    have h0 (m : ℤ) : Depth 0 m := by simp [Depth]
    rcases h with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [ha'] at ha
      apply certificate ht ha hb (h0 _) (h0 _) 15 11 8 10 (8-ν (n+1)) (4-ν (n+1))
      all_goals omega
    · rw [hb'] at hb
      apply certificate ht ha hb (h0 _) (h0 _) (min 17 (13+ν (n-1))) (min 17 (9+ν (n-1)))
        7 9 6 2
      all_goals omega

end Max.Arithmetic.DyadicBoundary
