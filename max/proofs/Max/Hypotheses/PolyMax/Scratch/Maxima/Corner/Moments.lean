import Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Taylor

/-! # Exact source blocks for a cubic Taylor jet

Weights here are charges divided by cubed distances to the origin. Four
axis sites control the common trace, horizontal gradient and cubic coefficient.
Two equal antipodal sources supply the mixed Hessian. Two vertical sources
supply the vertical gradient. The off-axis blocks have zero cubic tensor.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Moments

open Cubic Taylor
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private theorem fourth (z : Plane) : ‖z‖ ^ 4 = (z 0 ^ 2 + z 1 ^ 2) ^ 2 := by
  rw [← Ellipse.norm_sq]
  ring

/-- The axial unit of weight w contributes cubic coefficient w/x. -/
theorem axis_atom {x : ℝ} (hx : x ≠ 0) (w : ℝ) :
    atom !₂[x, 0] w = target (w / x) (2 * w) 0 (-w) (w * x) 0 := by
  ext <;> simp only [atom, target, third, fourth, Ellipse.norm_sq, dot, form, tensor] <;>
    norm_num <;> field_simp <;> ring

/-- A pair of antipodes of height 1/2 with a freely chosen horizontal slope. -/
theorem pair_atom (S r : ℝ) :
    atom !₂[r / 2, 1 / 2] (S * (1 + r ^ 2) / 2) +
      atom !₂[-r / 2, -1 / 2] (S * (1 + r ^ 2) / 2) =
    target 0 (S * (2 * r ^ 2 - 1)) (3 * S * r) (S * (2 - r ^ 2)) 0 0 := by
  have hp : 0 < (r / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 := by positivity
  ext <;> simp only [atom, target, third, fourth, Ellipse.norm_sq, dot, form,
    Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
    norm_num <;> field_simp <;> ring

/-- Two vertical sites with opposite inverse-height moments have no cubic part.
The first derivative is proportional to the difference of their heights. -/
theorem vertical_atom (S : ℝ) {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    atom !₂[0, h] (S * h / (h + k)) + atom !₂[0, -k] (S * k / (h + k)) =
    target 0 (-S) 0 (2 * S) 0 (S * (h - k)) := by
  ext <;> simp only [atom, target, third, fourth, Ellipse.norm_sq, dot, form,
    Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
    norm_num <;> field_simp <;> ring

/-- The first axial site is the fixed negative background site. -/
def axis : Fin 4 → Plane := ![!₂[-2, 0], !₂[-4, 0], !₂[-1, 0], !₂[1, 0]]

/-- At these four axial positions the weights (-10,4,5,1) have zero first three
moments. The free coefficient t therefore controls the four signs. -/
def weights (W l c t : ℝ) : Fin 4 → ℝ :=
  ![5 * W + l + 4 * c - 10 * t, -2 * W - (2 * l + 4 * c) / 3 + 4 * t,
    -2 * W - (l + 8 * c) / 3 + 5 * t, t]

/-- The three axial moments are prescribed independently. -/
theorem axis_sum (W l c t : ℝ) :
    ∑ i, atom (axis i) (weights W l c t i) = target c (2 * W) 0 (-W) l 0 := by
  rw [Fin.sum_univ_four]
  change atom !₂[-2, 0] (5 * W + l + 4 * c - 10 * t) +
    atom !₂[-4, 0] (-2 * W - (2 * l + 4 * c) / 3 + 4 * t) +
    atom !₂[-1, 0] (-2 * W - (l + 8 * c) / 3 + 5 * t) + atom !₂[1, 0] t = _
  rw [axis_atom (by norm_num : (-2 : ℝ) ≠ 0), axis_atom (by norm_num : (-4 : ℝ) ≠ 0),
    axis_atom (by norm_num : (-1 : ℝ) ≠ 0), axis_atom (by norm_num : (1 : ℝ) ≠ 0),
    target_add, target_add, target_add]
  congr 1 <;> ring

/-- Every set of moments admits the required strict charge signs. -/
theorem axis_signs (W l c : ℝ) :
    ∃ t, weights W l c t 0 < 0 ∧ ∀ i ≠ 0, 0 < weights W l c t i := by
  let x := 5 * W + l + 4 * c
  let y := -2 * W - (2 * l + 4 * c) / 3
  let z := -2 * W - (l + 8 * c) / 3
  let t := 1 + |x| + |y| + |z|
  have pos : 0 < t := by unfold t; positivity
  refine ⟨t, ?_, ?_⟩
  · change x - 10 * t < 0
    unfold t
    linarith only [le_abs_self x, abs_nonneg x, abs_nonneg y, abs_nonneg z]
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  · change 0 < y + 4 * t
    unfold t
    linarith only [neg_le_abs y, abs_nonneg x, abs_nonneg y, abs_nonneg z]
  · change 0 < z + 5 * t
    unfold t
    linarith only [neg_le_abs z, abs_nonneg x, abs_nonneg y, abs_nonneg z]
  · exact pos

/-- Four off-axis positions. With h and k at least one their heights are distinct. -/
def flank (r h k : ℝ) : Fin 4 → Plane :=
  ![!₂[r / 2, 1 / 2], !₂[-r / 2, -1 / 2], !₂[0, h], !₂[0, -k]]

/-- Assign half the trace budget to each pair. -/
def shares (S r h k : ℝ) : Fin 4 → ℝ :=
  ![S * (1 + r ^ 2) / 2, S * (1 + r ^ 2) / 2, S * h / (h + k), S * k / (h + k)]

/-- The two pairs have zero cubic moment and prescribed mixed and vertical entries. -/
theorem flank_sum (S r : ℝ) {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    ∑ i, atom (flank r h k i) (shares S r h k i) =
    target 0 (S * (2 * r ^ 2 - 2)) (3 * S * r) (S * (4 - r ^ 2)) 0 (S * (h - k)) := by
  rw [Fin.sum_univ_four, add_assoc]
  change (atom !₂[r / 2, 1 / 2] (S * (1 + r ^ 2) / 2) +
      atom !₂[-r / 2, -1 / 2] (S * (1 + r ^ 2) / 2)) +
    (atom !₂[0, h] (S * h / (h + k)) + atom !₂[0, -k] (S * k / (h + k))) = _
  rw [pair_atom, vertical_atom _ hh hk, target_add]
  congr 1 <;> ring

/-- All extra charges are strictly positive. -/
theorem shares_pos {S h k : ℝ} (hS : 0 < S) (hh : 0 < h) (hk : 0 < k)
    (r : ℝ) (i : Fin 4) : 0 < shares S r h k i := by
  fin_cases i
  · change 0 < S * (1 + r ^ 2) / 2
    positivity
  · change 0 < S * (1 + r ^ 2) / 2
    positivity
  · exact div_pos (mul_pos hS hh) (add_pos hh hk)
  · exact div_pos (mul_pos hS hk) (add_pos hh hk)

/-- The marked negative is two units to the left of the origin. -/
theorem axis_mark : axis 0 = !₂[-2, 0] := rfl

theorem axis_height (i : Fin 4) : axis i 1 = 0 := by
  fin_cases i <;> rfl

theorem axis_ne (i : Fin 4) : axis i ≠ 0 := by
  intro eq
  have h := congrArg (fun z : Plane => z 0) eq
  fin_cases i <;> norm_num [axis, Matrix.cons_val] at h

theorem axis_inj : Function.Injective axis := by
  intro i j eq
  have h := congrArg (fun z : Plane => z 0) eq
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [axis, Matrix.cons_val] at h

variable {h k : ℝ}

/-- No extra site lies on the axis. -/
theorem flank_height (hh : 1 ≤ h) (hk : 1 ≤ k) (r : ℝ) (i : Fin 4) :
    flank r h k i 1 ≠ 0 := by
  intro eq
  fin_cases i <;> norm_num [flank, Matrix.cons_val] at eq <;> linarith

theorem flank_inj (hh : 1 ≤ h) (hk : 1 ≤ k) (r : ℝ) :
    Function.Injective (flank r h k) := by
  intro i j eq
  have a := congrArg (fun z : Plane => z 1) eq
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [flank, Matrix.cons_val] at a <;> linarith

/-- The axis and the two off-axis pairs use eight distinct positions. -/
theorem append_inj (hh : 1 ≤ h) (hk : 1 ≤ k) (r : ℝ) :
    Function.Injective (Fin.append axis (flank r h k)) := by
  have sep (i j) : axis i ≠ flank r h k j := by
    intro eq
    exact flank_height hh hk r j (eq ▸ axis_height i)
  intro i j eq
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right] at eq
  · exact congrArg (Fin.castAdd 4) (axis_inj eq)
  · exact (sep _ _ eq).elim
  · exact (sep _ _ eq.symm).elim
  · exact congrArg (Fin.natAdd 4) (flank_inj hh hk r eq)

/-- All eight positions avoid the center. -/
theorem append_ne (hh : 1 ≤ h) (hk : 1 ≤ k) (r : ℝ) (i : Fin (4 + 4)) :
    Fin.append axis (flank r h k) i ≠ 0 := by
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact axis_ne i
  | right i =>
    rw [Fin.append_right]
    intro eq
    exact flank_height hh hk r i (by rw [eq]; rfl)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Moments
