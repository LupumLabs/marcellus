import Max.Arithmetic.DyadicDefectLower
import Max.Arithmetic.DyadicDepth

/-!. Eight attaining minors of the depth-twelve quadratic boundary. -/

namespace Max.Arithmetic.DyadicBoundary

open Matrix DyadicFrontier DyadicExchange

set_option autoImplicit false

private lemma sparse {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) (r : Fin (m+1))
    (h : ∀ i, i ≠ r → A i 0 = 0) :
    A.det = (-1)^r.val * A r 0 * (A.submatrix r.succAbove Fin.succ).det := by
  rw [det_succ_column_zero, Finset.sum_eq_single r]
  · intro i _ hi
    rw [h i hi, mul_zero, zero_mul]
  · simp

local macro "expand_col " r:num : tactic =>
  `(tactic| rw [sparse _ $r (by intro i hi; fin_cases i <;> first | exact (hi rfl).elim | rfl)])

private lemma even_low (n : ℤ) :
    ((matrix n).submatrix id ![4,5,3,2,1,0]).det =
      2^40*390625*n^4*(n-3)*(n-2)^2*(n-1)^3*(n+1)^3*(n+2)^2*(n+3) := by
  expand_col 0
  expand_col 0
  expand_col 3
  expand_col 2
  simp [matrix, det_fin_two, Fin.succAbove]
  ring

private lemma even_main (n : ℤ) :
    ((matrix n).submatrix id ![4,5,8,9,0,1]).det =
      2^50*(-1)*n^2*(n-1)*(n+1)*(6400*n^2-19040*n+19601)*(6400*n^2-6240*n-13519) := by
  iterate 4 expand_col 0
  simp [matrix, det_fin_two]
  ring

private lemma saturated (n : ℤ) :
    ((matrix n).submatrix id ![4,5,8,9,10,11]).det = 2^84 := by
  iterate 4 expand_col 0
  simp [matrix, det_fin_two]

private lemma left_main (n : ℤ) :
    ((matrix n).submatrix id ![4,8,9,0,1,2]).det =
      2^48*25*n^3*(n-1)*(n+1)^2*(n+2)*(80*n+1)*(6400*n^2-15840*n+36281) := by
  expand_col 0
  iterate 2 expand_col 1
  simp [matrix, det_fin_three, Fin.succAbove]
  ring

private lemma left_tail (n : ℤ) :
    ((matrix n).submatrix id ![4,8,9,10,0,1]).det =
      2^59*(-1)*n^2*(n+1)*(80*n-79)*(80*n-39)*(80*n+1) := by
  expand_col 0
  iterate 3 expand_col 1
  simp [matrix, det_fin_two, Fin.succAbove]
  ring

private lemma right_main (n : ℤ) :
    ((matrix n).submatrix id ![4,5,8,0,1,6]).det =
      2^48*25*n^3*(n-2)*(n-1)^2*(n+1)*(80*n-159)*(6400*n^2-9440*n-10999) := by
  iterate 3 expand_col 0
  simp [matrix, det_fin_three]
  ring

private lemma right_tail (n : ℤ) :
    ((matrix n).submatrix id ![4,5,8,9,0,6]).det =
      2^59*(-1)*n^2*(n-1)*(80*n-159)*(80*n-119)*(80*n-79) := by
  iterate 4 expand_col 0
  simp [matrix, det_fin_two]
  ring

private lemma odd_low (n : ℤ) :
    ((matrix n).submatrix id ![4,5,8,0,1,2]).det =
      2^45*(-1875)*n^3*(n-2)*(n-1)^2*(n+1)^2*(n+2)*(19200*n^2-17440*n-27101) := by
  iterate 3 expand_col 0
  simp [matrix, det_fin_three]
  ring

private lemma unit_factor {x : ℤ} (h : x % 2 = 1) :
    emultiplicity (2 : ℤ) x = ((0 : ℕ) : ℕ∞) := by
  rw [← depth_eq]
  exact (depth_zero_iff x).mpr (Int.odd_iff.mpr h)

private lemma two_factor : emultiplicity (2 : ℤ) 2 = ((1 : ℕ) : ℕ∞) :=
  emultiplicity_eq_coe.mpr (by decide)

private lemma once {x : ℤ} (h : x % 4 = 2) :
    emultiplicity (2 : ℤ) x = ((1 : ℕ) : ℕ∞) := by
  apply emultiplicity_eq_coe.mpr
  change (2 : ℤ) ∣ x ∧ ¬ (4 : ℤ) ∣ x
  omega

/-- The bound is attained in each branch. The two odd tails switch
witnesses when the valuation of the even neighbor reaches ten. -/
theorem boundaryIndex_iff {n k : ℕ} (hn : 2 ≤ n) :
    (∀ f : Fin 6 → Fin 12, (2 : ℤ)^k ∣ ((matrix n).submatrix id f).det) ↔
      k ≤ boundaryIndex n := by
  refine ⟨fun h => ?_, fun hk f => (pow_dvd_pow _ hk).trans (boundaryIndex_dvd hn f)⟩
  have ht := depth_nat (show n ≠ 0 by omega)
  have ha := depth_nat (show n-1 ≠ 0 by omega)
  have hb := depth_nat (show n+1 ≠ 0 by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_one] at ha
  rw [Nat.cast_add, Nat.cast_one] at hb
  unfold boundaryIndex
  rcases neighbors hn with ⟨he, ht', ha', hb'⟩ | ⟨ho, ht', hnear⟩
  · rw [if_pos he]
    rw [even_iff_two_dvd] at he
    have hm := h ![4,5,8,9,0,1]
    have hs := h ![4,5,8,9,10,11]
    rw [even_main] at hm
    rw [saturated] at hs
    simp (disch := omega) only [pow_dvd_iff_le_emultiplicity, emultiplicity_mul Int.prime_two,
      emultiplicity_pow Int.prime_two, two_factor, ht, ha, hb, unit_factor,
      ← ENat.coe_mul, ← ENat.coe_add, ENat.coe_le_coe] at hm hs
    by_cases h2 : ν n = 2
    · have h4 : 4 ∣ n :=
        (padicValNat_dvd_iff_le (p := 2) (n := 2) (by omega : n ≠ 0)).mpr h2.ge
      have hl := h ![4,5,3,2,1,0]
      rw [even_low] at hl
      simp (disch := omega) only [pow_dvd_iff_le_emultiplicity, emultiplicity_mul Int.prime_two,
        emultiplicity_pow Int.prime_two, ht, ha, hb, unit_factor, once,
        ← ENat.coe_mul, ← ENat.coe_add, ENat.coe_le_coe] at hl
      split <;> omega
    split <;> omega
  · rw [if_neg ho]
    rw [even_iff_two_dvd] at ho
    dsimp only
    have hl := h ![4,5,8,0,1,2]
    have h₁ := h ![4,8,9,0,1,2]
    have h₂ := h ![4,8,9,10,0,1]
    have h₃ := h ![4,5,8,0,1,6]
    have h₄ := h ![4,5,8,9,0,6]
    rw [odd_low] at hl
    rw [left_main] at h₁
    rw [left_tail] at h₂
    rw [right_main] at h₃
    rw [right_tail] at h₄
    simp (disch := omega) only [pow_dvd_iff_le_emultiplicity, emultiplicity_mul Int.prime_two,
      emultiplicity_pow Int.prime_two, two_factor, ht, ha, hb, unit_factor,
      ← ENat.coe_mul, ← ENat.coe_add, ENat.coe_le_coe] at hl h₁ h₂ h₃ h₄
    split <;> omega

end Max.Arithmetic.DyadicBoundary
