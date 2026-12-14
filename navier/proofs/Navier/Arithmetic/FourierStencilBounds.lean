import Navier.Arithmetic.FourierStencil

/-! Integer bounds for each stage of the sparse Fourier column computation. -/

namespace Navier.FourierStencil

open SteadyInverseFixture

set_option autoImplicit false

theorem weight_cap (i : Coordinate) : weight i ≤ 12 := by
  suffices ∀ k : Mode, (modeWeight k).toNat ≤ 12 from this i.1
  decide

theorem leray_cap (k : Mode) (i j : Fin 3) : (integerLeray k i j).natAbs ≤ 360 := by
  let scale := (360 : ℤ) / modeWeight k
  have hscale : 0 ≤ scale := Int.ediv_nonneg (by decide) (modeWeight_pos k).le
  have hscale_weight : scale * modeWeight k = 360 := modeWeight_mul_quotient k
  have square_le (a : Fin 3) : wave k a ^ 2 ≤ modeWeight k := by
    unfold modeWeight
    exact Finset.single_le_sum (f := fun b : Fin 3 => wave k b ^ 2)
      (fun b _ => sq_nonneg (wave k b)) (Finset.mem_univ a)
  by_cases hij : i = j
  · subst j
    have hmul := mul_le_mul_of_nonneg_left (square_le i) hscale
    rw [hscale_weight, pow_two, ← mul_assoc] at hmul
    have hlo : 0 ≤ scale * wave k i * wave k i := by
      rw [mul_assoc, ← pow_two]
      positivity
    simp only [integerLeray]
    change (360 - scale * wave k i * wave k i).natAbs ≤ 360
    omega
  · have hprod : -(modeWeight k) ≤ wave k i * wave k j ∧ wave k i * wave k j ≤ modeWeight k := by
      have hi := square_le i
      have hj := square_le j
      constructor <;> nlinarith [sq_nonneg (wave k i + wave k j), sq_nonneg (wave k i - wave k j)]
    have hlo := mul_le_mul_of_nonneg_left hprod.1 hscale
    have hhi := mul_le_mul_of_nonneg_left hprod.2 hscale
    rw [mul_neg, hscale_weight, ← mul_assoc] at hlo
    rw [hscale_weight, ← mul_assoc] at hhi
    simp only [integerLeray, if_neg hij, zero_sub, Int.natAbs_neg]
    change (scale * wave k i * wave k j).natAbs ≤ 360
    omega

theorem convection_cap (k : Mode) (c : Fin 3) (p : Bool) (i j : Fin 3) :
    (convectionEntry k c p i j).natAbs ≤ 1080 := by
  have waveBound : (wave k c).natAbs ≤ 2 := by
    dsimp only [wave]
    have := Nat.mod_lt ((if k.val < 62 then k.val else k.val + 1) /
      5 ^ (2 - c.val)) (show 0 < 5 by decide)
    omega
  have sign : (sineSign p).natAbs = 1 := by cases p <;> decide
  unfold convectionEntry
  apply (Int.natAbs_add_le ..).trans
  rw [Int.natAbs_mul, Int.natAbs_mul, sign, one_mul]
  have scale := Nat.mul_le_mul waveBound (leray_cap k i j)
  have correction := leray_cap k (c + 2) j
  split <;> omega

private theorem block_cap (out k : Mode) (i j : Fin 3) :
    (jacobianBlockNumerator out k i j).natAbs ≤ 2 ^ 22 := by
  by_cases same : out = k
  · subst out
    rw [block_diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs
    · rw [mul_one, Int.natAbs_mul]
      have hweight : (modeWeight k).natAbs ≤ 12 := by
        have ht := weight_cap (k, 0)
        change (modeWeight k).toNat ≤ 12 at ht
        have hp := modeWeight_pos k
        omega
      exact (Nat.mul_le_mul_left 259200 hweight).trans (by decide)
    · simp
  · by_cases reachable : ∃ (c : Fin 3) (p : Bool), wave out = wave k + shift c p
    · obtain ⟨c, p, contact⟩ := reachable
      rw [← projectedEntry_eq contact, projectedEntry]
      refine (Int.natAbs_sum_le ..).trans ?_
      calc
        _ ≤ ∑ _ : Fin 3, 360 * 1080 := by
          apply Finset.sum_le_sum
          intro a _
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (leray_cap out i a) (convection_cap k c p a j)
        _ ≤ 2 ^ 22 := by simp
    · push Not at reachable
      simp [jacobianBlockNumerator, same, reachable]

theorem entries_cap (j i : Fin 372) (value : ℤ) (h : (i, value) ∈ entries j) :
    value.natAbs ≤ 2 ^ 22 := by
  rw [← (mem_entries.mp h).1]
  exact block_cap (coordinateAt i).1 (coordinateAt j).1 (coordinateAt i).2 (coordinateAt j).2

end Navier.FourierStencil
