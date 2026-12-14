import Mhd.Kyp.Hall.Locality.ModalDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two positive blocks for the modal trial

At the single-mode rate the performance form splits into the pairs (0,3)
and (1,2). Put `t = s / √21`, so `0 < t ≤ 2/9`. After removing the
common powers of the frequency (one more for the determinants), each minor is
a rational polynomial in `t`. The coefficients in ascending order of
`9*t/2` have positive partial sums, so descending powers give positivity.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Modal
noncomputable section

def a (t : ℝ) := 30 * (80 + 26088*t + 1180*t^2 + 145068*t^3 - 13620*t^4 -
  1857297*t^5 - 2434320*t^6 - 141063552*t^7)

def b (t : ℝ) := 30 * (80 + 37544*t - 2020*t^2 - 486996*t^3 - 4020*t^4 +
  374199*t^5 - 1916820*t^6 - 25489566*t^7)

def c (t : ℝ) := 7 * (800 + 40560*t + 1800*t^2 + 712728*t^3 + 37800*t^4 +
  3207978*t^5 + 8988300*t^6 + 348112053*t^7 - 1587600*t^8 - 37340352*t^9)

def d (t : ℝ) := 525 * (32 - 48*t - 19584*t^2 - 708*t^3 - 65952*t^4 +
  9522*t^5 + 1254087*t^6 + 1301832*t^7 + 49787136*t^8)

def e (t : ℝ) := 105 * (-160 - 240*t - 113184*t^2 + 1260*t^3 + 606096*t^4 +
  33210*t^5 + 2951271*t^6 + 5732910*t^7 + 75506256*t^8)

def pair (u v w x y : ℝ) := u*x^2 + 2*v*x*y + w*y^2

def blocks (s t : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  pair (21*t*a t) (s*d t) (21*t*c t) (x 0) (x 3) +
  pair (21*t*b t) (s*e t) (21*t*c t) (x 1) (x 2)

private theorem pair_pos {u v w : ℝ} (hu : 0 < u) (hd : 0 < u*w-v^2) (x y : ℝ) :
    (pair u v w x y = 0 ∧ x = 0 ∧ y = 0) ∨ 0 < pair u v w x y := by
  by_cases hy : y = 0
  · subst y
    by_cases hx : x = 0
    · left
      simp [hx,pair]
    right
    simpa [pair] using mul_pos hu (sq_pos_of_ne_zero hx)
  right
  apply pos_of_mul_pos_right _ hu.le
  unfold pair
  linarith only [sq_nonneg (u*x+v*y),mul_pos hd (sq_pos_of_ne_zero hy)]

private theorem det_first {t : ℝ} (ht : 0 < t) (hu : t ≤ 2/9) :
    0 < 21 * a t * c t - d t ^ 2 := by
  have h (k : ℕ) := mul_le_mul_of_nonneg_left hu (pow_nonneg ht.le k)
  unfold a c d
  linarith only [ht,h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 9,h 10,h 11,h 12,h 13,h 14,h 15,
    show 0 ≤ t^16 by positivity]

private theorem det_second {t : ℝ} (ht : 0 < t) (hu : t ≤ 2/9) :
    0 < 21 * b t * c t - e t ^ 2 := by
  have h (k : ℕ) := mul_le_mul_of_nonneg_left hu (pow_nonneg ht.le k)
  unfold b c e
  linarith only [ht,h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 9,h 10,h 11,h 12,h 13,h 14,h 15,
    show 0 ≤ t^16 by positivity]

theorem blocks_pos {s t : ℝ} (ht : 0 < t) (hu : t ≤ 2/9) (hs : s^2 = 21*t^2)
    {x : Fin 4 → ℝ} (hx : x ≠ 0) : 0 < blocks s t x := by
  have h (k : ℕ) := mul_le_mul_of_nonneg_left hu (pow_nonneg ht.le k)
  have ha : 0 < a t := by
    unfold a
    linarith only [hu,h 1,h 2,h 3,h 4,h 5,h 6,show 0 ≤ t^7 by positivity]
  have hb : 0 < b t := by
    unfold b
    linarith only [hu,h 1,h 2,h 3,h 4,h 5,h 6,show 0 ≤ t^7 by positivity]
  have det (u v : ℝ) (h : 0 < 21*u*c t - v^2) : 0 < 21*t*u*(21*t*c t)-(s*v)^2 := by
    rw [mul_pow,hs]
    linarith only [mul_pos (sq_pos_of_pos ht) h]
  have hp := pair_pos (by positivity) (det _ _ (det_first ht hu)) (x 0) (x 3)
  have hq := pair_pos (by positivity) (det _ _ (det_second ht hu)) (x 1) (x 2)
  unfold blocks
  rcases hp with ⟨hp,h₀,h₃⟩ | hp <;> rcases hq with ⟨hq,h₁,h₂⟩ | hq
  · exact (hx (by funext i; fin_cases i <;> simp [h₀,h₁,h₂,h₃])).elim
  · rwa [hp,zero_add]
  · rwa [hq,add_zero]
  · exact add_pos hp hq

end
end Mhd.Kyp.Hall.Model.Cycle.Modal
