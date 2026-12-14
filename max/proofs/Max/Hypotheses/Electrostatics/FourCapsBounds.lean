import Max.Hypotheses.Electrostatics.FourCapsProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Algebraic bounds for the four-cap example

The latitude estimate uses only the first two moments of the horizontal
projections. On a bisector, a rational bound for the square root suffices
once one keeps the cancellation of the quadratic term.
-/

namespace Max.Hypotheses.Electrostatics.FourCaps

set_option autoImplicit false
noncomputable section

def level : ℝ := 23999 / 1000

def latitude : ℝ := 9991 / 10009

def kernel (d : ℝ) : ℝ := 1 / (Real.sqrt d) ^ 3

theorem kernel_lt {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (h : 1 < c ^ 2 * d ^ 3) :
    kernel d < c := by
  rw [kernel, div_lt_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rwa [one_pow, mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hd.le]

theorem lt_kernel {d c : ℝ} (hd : 0 < d) (h : c ^ 2 * d ^ 3 < 1) :
    c < kernel d := by
  rw [kernel, lt_div_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
  rwa [one_pow, mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hd.le]

private def quad (x : ℝ) : ℝ :=
  1 - 3 / 2 * (x - 1) + 221 / 100 * (x - 1) ^ 2

/-- A quadratic majorant touching at one. The residual has a double zero
there, and its remaining factor has positive coefficients after translation. -/
private theorem majorant {x : ℝ} (h : 9163 / 10513 ≤ x) :
    kernel x ≤ quad x := by
  have hx : 0 < x := by linarith
  let w := Real.sqrt x
  have hw : 933 / 1000 ≤ w := (Real.le_sqrt (by norm_num) hx.le).mpr (by linarith)
  have hp : 0 ≤ 221 / 100 * w ^ 3 * (w + 1) ^ 2 -
      (3 * w ^ 3 + 6 * w ^ 2 + 4 * w + 2) / 2 := by
    obtain ⟨a, ha, e⟩ := exists_nonneg_add_of_le hw
    rw [← e]
    ring_nf
    positivity
  rw [kernel, div_le_iff₀ (by positivity)]
  change 1 ≤ quad x * w ^ 3
  rw [← show w ^ 2 = x from Real.sq_sqrt hx.le, quad]
  linarith only [mul_nonneg (sq_nonneg (w - 1)) hp]

private theorem at_latitude {a b c : ℝ} (sum : a + b + c = 0)
    (sq : a ^ 2 + b ^ 2 + c ^ 2 = 3 / 2 * (600 / 10009) ^ 2) :
    kernel (1 - 3 / 4 * latitude - 3 / 8 * a) ≤
      kernel (10513 / 40036) * quad ((1 - 3 / 4 * latitude - 3 / 8 * a) / (10513 / 40036)) := by
  have ha : a ≤ 600 / 10009 := by
    have e : a ^ 2 ≤ (600 / 10009) ^ 2 := by
      nlinarith only [sq, sq_nonneg (b - c), congrArg (fun t : ℝ => t ^ 2)
        (show b + c = -a by linarith)]
    nlinarith
  let d := 1 - 3 / 4 * latitude - 3 / 8 * a
  have lo : 9163 / 40036 ≤ d := by unfold d latitude; linarith
  have hd : 0 < d := by linarith
  have he : kernel d = kernel (10513 / 40036) * kernel (d / (10513 / 40036)) := by
    simp only [kernel, Real.sqrt_div hd.le]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (majorant (by linarith)) (by unfold kernel; positivity)

theorem latitude_bound {a b c : ℝ} (sum : a + b + c = 0)
    (sq : a ^ 2 + b ^ 2 + c ^ 2 = 3 / 2 * (600 / 10009) ^ 2) :
    kernel (1 - 3 / 4 * latitude - 3 / 8 * a) +
    kernel (1 - 3 / 4 * latitude - 3 / 8 * b) +
    kernel (1 - 3 / 4 * latitude - 3 / 8 * c) < level := by
  have bound : kernel (10513 / 40036) < 7432 / 1000 :=
    kernel_lt (by norm_num) (by norm_num) (by norm_num)
  refine lt_of_le_of_lt (add_le_add (add_le_add (at_latitude sum sq)
    (at_latitude (a := b) (b := c) (c := a) (by linarith) (by linarith)))
    (at_latitude (a := c) (b := a) (c := b) (by linarith) (by linarith))) ?_
  unfold quad latitude level
  linarith only [bound, congrArg (fun t => kernel (10513 / 40036) * t) sum,
    congrArg (fun t => kernel (10513 / 40036) * t) sq]

private theorem rational_bound {x d : ℝ} (hx : 0 < x) (h : x ≤ 4 * d) :
    kernel d ≤ 4 * (x + 1) / x ^ 2 := by
  have hd : 0 < d := by linarith
  have le : kernel d ≤ kernel (x / 4) := by
    unfold kernel
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (Real.sqrt_le_sqrt (by linarith)) _)
  apply le.trans
  let w := Real.sqrt (x / 4)
  have hw : 0 < w := by unfold w; positivity
  have eq : x = 4 * w ^ 2 := by rw [show w ^ 2 = x / 4 from Real.sq_sqrt (by positivity)]; ring
  change 1 / w ^ 3 ≤ _
  rw [eq]
  field_simp
  nlinarith [sq_nonneg (2 * w - 1)]

private theorem bisector_poly {s : ℝ} (hs : 1 / 20 ≤ s) :
    let l := 1 - 3 / 4 * s + 3 / 2 * s ^ 2
    let h := 1 + 3 / 2 * s + 3 / 2 * s ^ 2
    8 * (l + 1) * h ^ 2 + 4 * (h + 1) * l ^ 2 < level * l ^ 2 * h ^ 2 := by
  dsimp only [level]
  rw [← sub_pos]
  obtain ⟨a, ha, e⟩ := exists_nonneg_add_of_le hs
  rw [← e]
  ring_nf
  positivity

/-- When two largest projections agree, they are both half the horizontal
radius, and the third is its negative. -/
theorem bisector_bound {s z : ℝ} (hs : 0 ≤ s) (hz : z ≤ latitude)
    (sphere : s ^ 2 + z ^ 2 = 1) :
    2 * kernel (1 - 3 / 4 * z - 3 / 16 * s) +
      kernel (1 - 3 / 4 * z + 3 / 8 * s) < level := by
  by_cases south : z ≤ 0
  · have le : s ≤ 1 := by nlinarith [sq_nonneg z]
    have small (d : ℝ) (hd : 3 / 4 ≤ d) : kernel d < 2 :=
      kernel_lt (by linarith) (by norm_num)
        (by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hd 3])
    unfold level
    linarith only [small (1 - 3 / 4 * z - 3 / 16 * s) (by linarith),
      small (1 - 3 / 4 * z + 3 / 8 * s) (by linarith)]
  have low : 1 / 20 ≤ s := by unfold latitude at hz; nlinarith
  have zle : z ≤ 1 - s ^ 2 / 2 := by nlinarith [sq_nonneg (1 - z)]
  let l := 1 - 3 / 4 * s + 3 / 2 * s ^ 2
  let h := 1 + 3 / 2 * s + 3 / 2 * s ^ 2
  have hl : 0 < l := by unfold l; nlinarith [sq_nonneg (s - 1 / 4)]
  have hh : 0 < h := by unfold h; positivity
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left
    (rational_bound hl (by unfold l; linarith)) (by norm_num))
    (rational_bound hh (by unfold h; linarith))) ?_
  field_simp
  linarith only [show 8 * (l + 1) * h ^ 2 + 4 * (h + 1) * l ^ 2 <
    level * l ^ 2 * h ^ 2 from bisector_poly low]

end
end Max.Hypotheses.Electrostatics.FourCaps
