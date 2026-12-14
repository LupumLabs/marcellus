import Max.Arithmetic.DyadicMinor

/-!. Sharp weights after one integral change of the quadratic rows. -/

namespace Max.Arithmetic.DyadicBoundary

open Matrix DyadicFrontier

set_option autoImplicit false

/-- The predicted valuation of the six-row boundary, including padding
at orders two and three. -/
def boundaryIndex (n : ℕ) : ℕ :=
  if Even n then
    if ν n ≤ 2 then 52 else min 84 (50 + 2 * ν n)
  else
    let m := max (ν (n-1)) (ν (n+1))
    if m = 2 then 51 else min 60 (50 + m)

/-- The second quadratic row after adding multiples of the next two.
Factoring the new entries exposes cancellation in the first three columns. -/
private def reduced (n : ℤ) :=
  (matrix n).updateRow 3
    ![1600*n*(n-2)*(n-1)*(6720*n^2-34396*n+28089),
      256000*n*(n-2)*(n-1)*(n+1)*(40*n^2+n-86),
      10240000*n*n*(n-2)*(n-1)*(n+1)*(n+2),
      2560000*n*(n-2)*(n-1)*(n+1)*(n+2)*(n+3), 0, 0,
      819200*n*(n-2)*(n-1)*(80*n-81), 32768000*n*(n-2)*(n-1)*(n+1),
      0, 131072, -10485760*(n-2), 209715200*(n-2)*(n-1)]

private lemma reduced_det (n : ℤ) (f : Fin 6 → Fin 12) :
    ((reduced n).submatrix id f).det = ((matrix n).submatrix id f).det := by
  let M := (matrix n).submatrix id f
  let N := M.updateRow 3 (M 3 + (-80*(n-2)) • M 4)
  have eq : (reduced n).submatrix id f =
      N.updateRow 3 (N 3 + (1600*(n-2)*(n-1)) • N 5) := by
    ext i j
    by_cases hi : i = 3
    · subst i
      simp only [N, M, reduced, submatrix_apply, id_eq, updateRow_self, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, updateRow_ne (by decide : (5 : Fin 6) ≠ 3)]
      generalize f j = k
      fin_cases k <;> simp [matrix] <;> ring
    · simp only [N, M, reduced, submatrix_apply, id_eq, updateRow_ne hi]
  rw [eq, det_updateRow_add_smul_self _ (by decide : (3 : Fin 6) ≠ 5),
    det_updateRow_add_smul_self _ (by decide : (3 : Fin 6) ≠ 4)]

private abbrev Div (k : ℕ) (x : ℤ) : Prop := (2 : ℤ)^k ∣ x

private lemma Div.times {k l : ℕ} {x y : ℤ} (hx : Div k x) (hy : Div l y) :
    Div (k+l) (x*y) := by
  unfold Div
  rw [pow_add]
  exact mul_dvd_mul hx hy

private lemma Div.right {k : ℕ} {x : ℤ} (hx : Div k x) (y : ℤ) :
    Div k (x*y) := dvd_mul_of_dvd_left hx _

private lemma Div.scale {k r d : ℕ} {x : ℤ} (hx : Div k x) (h : r ≤ d+k) :
    (2 : ℤ)^r ∣ 2^d * x := by
  apply dvd_trans (pow_dvd_pow _ h)
  rw [pow_add]
  exact mul_dvd_mul_left _ hx

/-- The four column costs apply at 0, 1, 2 and 6. The last is used only
when n is close to -1. -/
private lemma sharp {n : ℤ} {k t a b c p q : ℕ}
    (ht : Div t n) (ha : Div a (n-1)) (hb : Div b (n+1))
    (hl : Div c (n-2)) (hr : Div c (n+2)) (hp : Div p (n-3)) (hq : Div q (n+3))
    (x y z u v w h : ℕ)
    (cost : u + v + w + h + k ≤ 33 + x + y + z)
    (rows : x ≤ 17 ∧ y ≤ 17 ∧ z ≤ 17)
    (col₀ : 8 ≤ u+t ∧ 17 ≤ u+(6+t+p+c+a) ∧ x ≤ u+(6+t+c+a) ∧
      y ≤ u+(t+a) ∧ z ≤ u+t)
    (col₁ : 8 ≤ v+(3+t+b) ∧ x ≤ v+(11+t+c+a+b) ∧
      y ≤ v+(8+t+a+b) ∧ z ≤ v+(t+b))
    (col₂ : x ≤ w+(14+t+t+c+a+b+c) ∧ y ≤ w+(6+t+a+b+c) ∧ z ≤ w+(4+t+b+c))
    (col₃ : x ≤ 12+t+c+a+b+c+q ∧ z ≤ 6+t+b+c+q)
    (col₆ : x ≤ h+(15+t+c+a) ∧ y ≤ h+(12+t+a) ∧ z ≤ h+(9+t))
    (other : z ≤ 12+t+b)
    (f : Fin 6 → Fin 12) : (2 : ℤ)^k ∣ ((matrix n).submatrix id f).det := by
  rw [← reduced_det]
  apply weighted (reduced n) ![8,8,17,x,y,z] ![u,v,w,0,0,0,h,0,0,0,0,0]
  · simp [Fin.sum_univ_succ]
    omega
  have h40 : Div 3 40 := by decide
  have h256 : Div 8 256 := by decide
  have h17 : Div 17 131072 := by decide
  have hm : Div 6 (-1600) := by decide
  have h6 : Div 6 1600 := by decide
  have h12 : Div 12 20480 := by decide
  obtain ⟨hx, hy, hz⟩ := rows
  obtain ⟨h10, h20, h30, h40', h50⟩ := col₀
  obtain ⟨h11, h31, h41, h51⟩ := col₁
  obtain ⟨h32, h42, h52⟩ := col₂
  obtain ⟨h33, h53⟩ := col₃
  obtain ⟨h36, h46, h56⟩ := col₆
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact dvd_mul_of_dvd_right (dvd_zero _) _ | skip
  · exact ((h40.times ht).times ha).scale (show 8 ≤ u+(3+t+a) by omega)
  · exact h256.scale (le_refl 8)
  · exact (ht.right _).scale h10
  · exact ((h40.times ht).times hb).scale h11
  · exact h256.scale (le_refl 8)
  · exact ((((hm.times ht).times hp).times hl).times ha).scale h20
  · exact h17.scale (le_refl 17)
  · exact ((((h6.times ht).times hl).times ha).right _).scale h30
  · have d : Div 11 256000 := by decide
    exact (((((d.times ht).times hl).times ha).times hb).right _).scale h31
  · have d : Div 14 10240000 := by decide
    exact ((((((d.times ht).times ht).times hl).times ha).times hb).times hr).scale h32
  · have d : Div 12 2560000 := by decide
    exact ((((((d.times ht).times hl).times ha).times hb).times hr).times hq).scale
      (show x ≤ 0 + (12+t+c+a+b+c+q) by omega)
  · have d : Div 15 819200 := by decide
    exact ((((d.times ht).times hl).times ha).right _).scale h36
  · have d : Div 17 32768000 := by decide
    exact ((((d.right _).right _).right _).right _).scale hx
  · exact h17.scale hx
  · have d : Div 17 (-10485760) := by decide
    exact (d.right _).scale hx
  · have d : Div 17 209715200 := by decide
    exact ((d.right _).right _).scale hx
  · have hneg : Div t (-n) := dvd_neg.mpr ht
    exact ((hneg.times ha).right _).scale h40'
  · have h8 : Div 8 6400 := by decide
    exact (((h8.times ht).times ha).times hb).scale h41
  · exact ((((h6.times ht).times ha).times hb).times hr).scale h42
  · exact ((h12.times ht).times ha).scale h46
  · exact h17.scale hy
  · have h5 : Div t (5*n) := dvd_mul_of_dvd_right ht _
    exact ((h5.right _).right _).scale h50
  · exact ((ht.times hb).right _).scale h51
  · have h80 : Div 4 80 := by decide
    exact ((((h80.times ht).times hb).times hr).right _).scale h52
  · exact ((((h6.times ht).times hb).times hr).times hq).scale
      (show z ≤ 0 + (6+t+b+c+q) by omega)
  · have h9 : Div 9 512 := by decide
    exact ((h9.times ht).right _).scale h56
  · exact ((h12.times ht).times hb).scale (show z ≤ 0 + (12+t+b) by omega)
  · exact h17.scale hz

private lemma at_nat (n : ℕ) : Div (ν n) n := by
  have h := Int.natCast_dvd_natCast.mpr (pow_padicValNat_dvd (p := 2) (n := n))
  rw [Int.natCast_pow, Nat.cast_ofNat] at h
  exact h

/-- Uniform lower bound for all maximal minors, including those with repeated columns. -/
theorem boundaryIndex_dvd {n : ℕ} (hn : 2 ≤ n) (f : Fin 6 → Fin 12) :
    (2 : ℤ) ^ boundaryIndex n ∣ ((matrix n).submatrix id f).det := by
  have ht := at_nat n
  have ha := at_nat (n-1)
  have hb := at_nat (n+1)
  rw [Nat.cast_sub (by omega), Nat.cast_one] at ha
  rw [Nat.cast_add, Nat.cast_one] at hb
  have h0 (m : ℤ) : Div 0 m := by simp [Div]
  unfold boundaryIndex
  rcases neighbors hn with ⟨he, ht', ha', hb'⟩ | ⟨ho, ht', h⟩
  · rw [if_pos he]
    rw [ha'] at ha
    rw [hb'] at hb
    have h2 := (pow_dvd_pow (2 : ℤ) ht').trans ht
    rw [pow_one] at h2
    by_cases h1 : ν n = 1
    · have h4 : ¬ 4 ∣ n := by
        rw [show 4 = 2^2 by decide, padicValNat_dvd_iff_le (by omega : n ≠ 0)]
        exact not_le.mpr (by change ν n < 2; omega)
      have hl : Div 2 ((n : ℤ)-2) := by change (4 : ℤ) ∣ _; omega
      have hr : Div 2 ((n : ℤ)+2) := by change (4 : ℤ) ∣ _; omega
      apply sharp ht ha hb hl hr (h0 _) (h0 _) 17 9 7 8 6 0 0
      all_goals first | omega | split_ifs <;> omega
    have hl : Div 1 ((n : ℤ)-2) := dvd_sub h2 (dvd_refl _)
    have hr : Div 1 ((n : ℤ)+2) := dvd_add h2 (dvd_refl _)
    by_cases h2' : ν n = 2
    · apply sharp ht ha hb hl hr (h0 _) (h0 _) 16 10 8 8 6 1 0
      all_goals first | omega | split_ifs <;> omega
    · apply sharp ht ha hb hl hr (h0 _) (h0 _) 17 (min 17 (7+ν n)) (min 17 (5+ν n))
        (min 7 (17-ν n)) (min 5 (17-ν n)) 0 0
      all_goals first | omega | split_ifs <;> omega
  · rw [if_neg ho]
    dsimp only
    rw [ht'] at ht
    rw [even_iff_two_dvd] at ho
    have hp : Div 1 ((n : ℤ)-3) := by change (2 : ℤ) ∣ _; omega
    rcases h with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [ha'] at ha
      have hq : Div 1 ((n : ℤ)+3) := by change (2 : ℤ) ∣ _; omega
      by_cases hsmall : ν (n+1) ≤ 3
      · apply sharp ht ha hb (h0 _) (h0 _) hp hq 16 10 7 9 (7-ν (n+1)) (3-ν (n+1)) 0
        all_goals first | omega | split_ifs <;> omega
      · apply sharp ht ha hb (h0 _) (h0 _) hp hq 17 (min 14 (7+ν (n+1)))
          (min 10 (4+ν (n+1))) (min 13 (6+ν (n+1))) (min 4 (10-ν (n+1))) 0 1
        all_goals first | omega | split_ifs <;> omega
    · rw [hb'] at hb
      have h4 := (pow_dvd_pow (2 : ℤ) ha').trans ha
      change (4 : ℤ) ∣ _ at h4
      have hq : Div 2 ((n : ℤ)+3) := by change (4 : ℤ) ∣ _; omega
      by_cases hsmall : ν (n-1) = 2
      · apply sharp ht ha hb (h0 _) (h0 _) hp hq 17 11 7 9 6 2 0
        all_goals first | omega | split_ifs <;> omega
      by_cases hlarge : 10 ≤ ν (n-1)
      · apply sharp ht ha hb (h0 _) (h0 _) hp hq 17 17 5 8 4 0 0
        all_goals first | omega | split_ifs <;> omega
      · apply sharp ht ha hb (h0 _) (h0 _) hp hq 17 (8+ν (n-1)) 6 8 5 1 0
        all_goals first | omega | split_ifs <;> omega

end Max.Arithmetic.DyadicBoundary
