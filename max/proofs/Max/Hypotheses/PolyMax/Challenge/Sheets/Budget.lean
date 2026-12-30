import Max.Hypotheses.PolyMax.Challenge.Sheets.Record
import Max.Hypotheses.PolyMax.Challenge.Degree
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Upper

/-! # Common counting estimates for angular and spherical tests -/

namespace Max.Hypotheses.PolyMax.Challenge.Sheets.Budget

open Filter Topology Set
open Electrostatics Realization ComplexDegree

set_option autoImplicit false
noncomputable section

open ComplexDegree.Angular

variable {n C d k K B : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem signed_le (gp : General p) (live : ∀ i, q i ≠ 0)
    (full : Full p (fun i => (q i : ℂ))) (v : Sheet.Signs n) :
    {x | Nondegenerate p (Sheet.charges q v) x}.encard ≤ maxCount n := by
  have act (j) : Sheet.charges q v j ≠ 0 := mul_ne_zero (Sheet.polarity_ne (v j)) (live j)
  have sub : {x | Nondegenerate p (Sheet.charges q v) x} ⊆ equilibria (Sheet.charges q v) p :=
    fun _ hx => mem_iff.mpr hx.1
  refine (Set.encard_mono sub).trans ?_
  exact le_maxCount gp.injective act fun _ hx =>
    (mem_nondegenerate_iff.mpr (full.regular_sign v (mem_iff.mp hx))).2

theorem lower {R U : ℝ} (le : patterns n * 2 * maxCount n ≤ B)
    (upper : R ≤ patterns n * 2 * (maxCount n : ℝ))
    (eq : 4 * (R + U) = ((n-1:ℕ) : ℝ) * (9 * (n-1:ℕ) * (n-2:ℕ) + 16)) :
    -(B:ℝ) ≤ U := by
  have cost : (patterns n : ℝ) * 2 * maxCount n ≤ B := by exact_mod_cast le
  have pos : (0:ℝ) ≤ ((n-1:ℕ) : ℝ) * (9 * (n-1:ℕ) * (n-2:ℕ) + 16) := by positivity
  linarith

theorem count {R U : ℝ} (capture : (maxCount n : ℝ) ≤ K * R)
    (low : -(B:ℝ) ≤ U)
    (eq : 4 * (R + U) = ((n-1:ℕ) : ℝ) * (9 * (n-1:ℕ) * (n-2:ℕ) + 16)) :
    4 * maxCount n ≤ K * ((n-1) * (9 * (n-1) * (n-2) + 16) + 4*B) := by
  have hi : 4 * R ≤ ((n-1:ℕ) : ℝ) * (9 * (n-1:ℕ) * (n-2:ℕ) + 16) + 4*B := by linarith
  have real := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg K (α := ℝ))
  rw [mul_left_comm _ (4:ℝ)] at real
  exact_mod_cast (mul_le_mul_of_nonneg_left capture (show (0:ℝ) ≤ 4 by norm_num)).trans real

theorem cubic (n : ℕ) : (n-1) * (9 * (n-1) * (n-2) + 16) ≤ 16 * n^3 := by
  have le := degree_saving n
  unfold Sheet.cubic at le
  have : n ≤ n^3 := Nat.le_self_pow (by decide) _
  omega

theorem regions_le (pos : 0 < n) : regions n ≤ 64000 * n^3 := by
  refine (Nat.mul_le_mul_left (8^3)
    (Nat.pow_le_pow_left (show 4*n+1 ≤ 5*n by omega) 3)).trans_eq ?_
  ring

theorem patterns_le (pos : 0 < n) : patterns n ≤ 13824 * n^3 := by
  refine (Nat.mul_le_mul_left (8^3)
    (Nat.pow_le_pow_left (show 2*n+1 ≤ 3*n by omega) 3)).trans_eq ?_
  ring

theorem transfer (pos : 0 < n) (cost : K ≤ 64000 * n^k)
    (bound : 4 * maxCount n ≤ K * ((n-1) * (9 * (n-1) * (n-2) + 16) + 4*(C*n^d))) :
    maxCount n ≤ 64000 * (C+4) * n^(max d 3 + k) := by
  have a := Nat.pow_le_pow_right pos (le_max_left d 3)
  have b := Nat.pow_le_pow_right pos (le_max_right d 3)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
  calc
    4 * maxCount n ≤ _ := bound
    _ ≤ 64000*n^k * (16*n^(max d 3) + 4*(C*n^(max d 3))) :=
      Nat.mul_le_mul cost (Nat.add_le_add ((cubic n).trans (Nat.mul_le_mul_left _ b))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)))
    _ = _ := by rw [pow_add]; ring

theorem of_large (C d : ℕ) (le : ∀ n : ℕ, 4 ≤ n → maxCount n ≤ C*n^d) :
    PolynomialBound := by
  refine ⟨C + maxCount 3,d,(bound_iff_maxCount _).mpr fun n hn => ?_⟩
  by_cases four : 4 ≤ n
  · exact (le n four).trans (by gcongr; omega)
  exact ((maxCount_mono hn (show n ≤ 3 by omega)).trans (Nat.le_add_left _ _)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

end
end Max.Hypotheses.PolyMax.Challenge.Sheets.Budget
