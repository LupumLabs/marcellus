import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The terminal signed observation

The terminal primitive is linear on each cell. Integrating it against the
affine density gives an exact quadratic moment on that cell. Collecting the
two endpoint coefficients per cell gives the terminal row, including both
pinned endpoint entries.
-/

namespace Navier.ReachedBlockOrbit.Observation

open scoped BigOperators Matrix

noncomputable section

/-- The two meshes share endpoints. The shifted interior nodes move by one
third of a uniform cell. -/
def node (N : ℕ) (shifted : Bool) (i : Fin (N + 1)) : ℝ :=
  if i.val = 0 then 0 else if i.val = N then 1 else
    ((i.val : ℝ) + (if shifted then 1 / 3 else 0)) / (N : ℝ)

@[simp] theorem node_zero (N : ℕ) (shifted : Bool) : node N shifted 0 = 0 := by
  simp [node]

@[simp] theorem node_last {N : ℕ} (width : 0 < N) (shifted : Bool) :
    node N shifted (Fin.last N) = 1 := by
  simp [node, Nat.ne_of_gt width]

theorem node_interior {N : ℕ} (shifted : Bool) {i : Fin (N + 1)}
    (positive : 0 < i.val) (below : i.val < N) :
    node N shifted i = ((i.val : ℝ) + (if shifted then 1 / 3 else 0)) / (N : ℝ) := by
  simp [node, Nat.ne_of_gt positive, Nat.ne_of_lt below]

private theorem node_bounds {N : ℕ} (width : 0 < N) (shifted : Bool) (i : Fin (N + 1)) :
    0 ≤ node N shifted i ∧ node N shifted i ≤ 1 := by
  by_cases hzero : i.val = 0
  · simp [node, hzero]
  by_cases hlast : i.val = N
  · simp [node, hlast, Nat.ne_of_gt width]
  have hi := i.isLt
  have hiN : i.val + 1 ≤ N := by omega
  have hreal : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hiN
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast width
  have hnonneg := Nat.cast_nonneg (α := ℝ) i.val
  have hoffset : (0 : ℝ) ≤ (if shifted then 1 / 3 else 0) ∧
      (if shifted then 1 / 3 else 0) ≤ (1 : ℝ) := by cases shifted <;> norm_num
  simp only [node, hzero, hlast, if_false]
  exact ⟨div_nonneg (add_nonneg hnonneg hoffset.1) hn.le,
    (div_le_iff₀ hn).mpr (by linarith [hoffset.2])⟩

theorem node_monotone {N : ℕ} (width : 0 < N) (shifted : Bool) : Monotone (node N shifted) := by
  intro i j hij
  have hle : i.val ≤ j.val := hij
  by_cases hzero : i.val = 0
  · rw [show node N shifted i = 0 from by simp [node, hzero]]
    exact (node_bounds width shifted j).1
  by_cases hlast : j.val = N
  · have hj : j = Fin.last N := Fin.ext hlast
    rw [hj, node_last width]
    exact (node_bounds width shifted i).2
  have hji := j.isLt
  have hi0 : 0 < i.val := by omega
  have hj0 : 0 < j.val := by omega
  have hiN : i.val < N := by omega
  have hjN : j.val < N := by omega
  rw [node_interior shifted hi0 hiN, node_interior shifted hj0 hjN]
  exact div_le_div_of_nonneg_right (add_le_add (by exact_mod_cast hle) le_rfl) (Nat.cast_nonneg N)

def density (x : ℝ) : ℝ := (12 * x - 6) / 16

/-- The cell integral is the quadratic moment after changing coordinates to
`t ∈ [0,1]`. The three terms integrate the constant, linear, and quadratic
coefficients of the product of the two affine functions. -/
def cellIntegral (a b u v : ℝ) : ℝ :=
  (b - a) * (density a * u + ((density b - density a) * u + density a * (v - u)) / 2 +
    (density b - density a) * (v - u) / 3)

private theorem integral_quadratic (A B C : ℝ) :
    (∫ t in (0 : ℝ)..1, A + B * t + C * t ^ 2) = A + B / 2 + C / 3 := by
  let primitive (t : ℝ) := A * t + (B / 2) * t ^ 2 + (C / 3) * t ^ 3
  have hderiv (t : ℝ) : HasDerivAt primitive (A + B * t + C * t ^ 2) t := by
    have hA := (hasDerivAt_id t).const_mul A
    have hB := ((hasDerivAt_id t).pow 2).const_mul (B / 2)
    have hC := ((hasDerivAt_id t).pow 3).const_mul (C / 3)
    convert (hA.add hB).add hC using 1
    all_goals first
      | rfl
      | (norm_num; ring)
  have hcontinuous : Continuous (fun t : ℝ => A + B * t + C * t ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcontinuous.intervalIntegrable 0 1)]
  norm_num [primitive]

private theorem cellIntegral_eq_normalized (a b u v : ℝ) :
    cellIntegral a b u v = (b - a) *
      ∫ t in (0 : ℝ)..1, density (a + (b - a) * t) * (u + (v - u) * t) := by
  have hexpand (t : ℝ) : density (a + (b - a) * t) * (u + (v - u) * t) =
      density a * u + ((density b - density a) * u + density a * (v - u)) * t +
        ((density b - density a) * (v - u)) * t ^ 2 := by
    unfold density
    ring
  simp_rw [hexpand]
  rw [integral_quadratic, cellIntegral]

/-- The closed form integrates the linear primitive through `u` at `a` and
`v` at `b` against the physical affine density. -/
theorem cellIntegral_eq_integral (a b u v : ℝ) :
    cellIntegral a b u v = ∫ x in a..b, density x * (u + (v - u) * ((x - a) / (b - a))) := by
  by_cases hab : b = a
  · subst b
    simp [cellIntegral]
  let g (x : ℝ) := density x * (u + (v - u) * ((x - a) / (b - a)))
  have hparam (t : ℝ) : density (a + (b - a) * t) * (u + (v - u) * t) =
      g (a + (b - a) * t) := by
    have ht : (a + (b - a) * t - a) / (b - a) = t :=
      (div_eq_iff (sub_ne_zero.mpr hab)).mpr (by ring)
    dsimp only [g]
    rw [ht]
  rw [cellIntegral_eq_normalized]
  simp_rw [hparam]
  change (b - a) • (∫ t in (0 : ℝ)..1, g (a + (b - a) * t)) = ∫ x in a..b, g x
  rw [intervalIntegral.smul_integral_comp_add_mul]
  simp

private def leftHat (a b : ℝ) : ℝ := (b - a) * (2 * density a + density b) / 6
private def rightHat (a b : ℝ) : ℝ := (b - a) * (density a + 2 * density b) / 6

private theorem cellIntegral_eq (a b u v : ℝ) :
    cellIntegral a b u v = leftHat a b * u + rightHat a b * v := by
  unfold cellIntegral leftHat rightHat
  ring

private def leftWeight (N : ℕ) (shifted : Bool) (i : Fin (N + 1)) : ℝ :=
  if hi : i.val < N then
    let j : Fin N := ⟨i.val, hi⟩
    leftHat (node N shifted j.castSucc) (node N shifted j.succ)
  else 0

private def rightWeight (N : ℕ) (shifted : Bool) (i : Fin (N + 1)) : ℝ :=
  if hi : 0 < i.val then
    let j : Fin N := ⟨i.val - 1, by have h := i.isLt; omega⟩
    rightHat (node N shifted j.castSucc) (node N shifted j.succ)
  else 0

/-- The signed weight at each node is the sum of its two incident cell hat
coefficients, with the missing incident cell at each endpoint contributing zero. -/
def weights (N : ℕ) (shifted : Bool) (i : Fin (N + 1)) : ℝ :=
  leftWeight N shifted i + rightWeight N shifted i

/-- The physical observation on the terminal mesh. -/
def evaluate (N : ℕ) (shifted : Bool) (z : Fin (N + 1) → ℝ) : ℝ :=
  1 / 100 - 1 / 16 + ∑ j : Fin N,
    cellIntegral (node N shifted j.castSucc) (node N shifted j.succ) (z j.castSucc) (z j.succ)

private theorem sum_leftWeight {N : ℕ} (shifted : Bool) (g : Fin (N + 1) → ℝ → ℝ)
    (hzero : ∀ i, g i 0 = 0) :
    ∑ i, g i (leftWeight N shifted i) = ∑ j : Fin N,
      g j.castSucc (leftHat (node N shifted j.castSucc) (node N shifted j.succ)) := by
  rw [Fin.sum_univ_castSucc]
  simp only [leftWeight, Fin.val_last, lt_self_iff_false, dite_false, hzero, add_zero, Fin.val_castSucc]
  exact Finset.sum_congr rfl fun j _ => by rw [dif_pos j.isLt]

private theorem sum_rightWeight {N : ℕ} (shifted : Bool) (g : Fin (N + 1) → ℝ → ℝ)
    (hzero : ∀ i, g i 0 = 0) :
    ∑ i, g i (rightWeight N shifted i) = ∑ j : Fin N,
      g j.succ (rightHat (node N shifted j.castSucc) (node N shifted j.succ)) := by
  rw [Fin.sum_univ_succ]
  simp only [rightWeight, Fin.val_zero, lt_self_iff_false, dite_false, hzero, zero_add,
    Fin.val_succ, Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel]

theorem evaluate_eq (N : ℕ) (shifted : Bool) (z : Fin (N + 1) → ℝ) :
    evaluate N shifted z = 1 / 100 - 1 / 16 + weights N shifted ⬝ᵥ z := by
  unfold evaluate dotProduct weights
  congr 1
  simp only [add_mul, Finset.sum_add_distrib]
  rw [sum_leftWeight shifted (fun i u => u * z i) (by simp),
    sum_rightWeight shifted (fun i u => u * z i) (by simp), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => cellIntegral_eq _ _ _ _

theorem evaluate_sub (N : ℕ) (shifted : Bool) (z z' : Fin (N + 1) → ℝ) :
    evaluate N shifted z - evaluate N shifted z' = weights N shifted ⬝ᵥ (z - z') := by
  rw [evaluate_eq, evaluate_eq, dotProduct_sub]
  ring

private theorem adjacent_sub_sum {N : ℕ} (g : Fin (N + 1) → ℝ) :
    ∑ j : Fin N, (g j.succ - g j.castSucc) = g (Fin.last N) - g 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_castSucc g, Fin.sum_univ_succ g]

private def signedPrimitive (x : ℝ) : ℝ := 3 / 8 * (x - 1 / 2) ^ 2

private theorem hats_sum (a b : ℝ) :
    leftHat a b + rightHat a b = signedPrimitive b - signedPrimitive a := by
  unfold leftHat rightHat density signedPrimitive
  ring

theorem sum_weights {N : ℕ} (width : 0 < N) (shifted : Bool) :
    ∑ i, weights N shifted i = 0 := by
  unfold weights
  rw [Finset.sum_add_distrib, sum_leftWeight shifted (fun _ z => z) (by simp),
    sum_rightWeight shifted (fun _ z => z) (by simp), ← Finset.sum_add_distrib]
  simp_rw [hats_sum]
  calc
    _ = signedPrimitive (node N shifted (Fin.last N)) - signedPrimitive (node N shifted 0) :=
      adjacent_sub_sum (signedPrimitive ∘ node N shifted)
    _ = _ := by rw [node_last width, node_zero]; norm_num [signedPrimitive]

private def absolutePrimitive (x : ℝ) : ℝ := 3 / 8 * ((x - 1 / 2) * |x - 1 / 2|)

private theorem hats_abs_le {a b : ℝ} (hab : a ≤ b) :
    |leftHat a b| + |rightHat a b| ≤ absolutePrimitive b - absolutePrimitive a := by
  have hL : leftHat a b = (b - a) * (2 * a + b - 3 / 2) / 8 := by
    unfold leftHat density
    ring
  have hR : rightHat a b = (b - a) * (a + 2 * b - 3 / 2) / 8 := by
    unfold rightHat density
    ring
  rw [hL, hR]
  simp only [abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), absolutePrimitive]
  by_cases hb : b ≤ 1 / 2
  · have ha := hab.trans hb
    rw [abs_of_nonpos (show 2 * a + b - 3 / 2 ≤ 0 by linarith),
      abs_of_nonpos (show a + 2 * b - 3 / 2 ≤ 0 by linarith),
      abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (sub_nonpos.mpr hb)]
    ring_nf
    exact le_rfl
  · by_cases ha : 1 / 2 ≤ a
    · have hb' := ha.trans hab
      rw [abs_of_nonneg (show 0 ≤ 2 * a + b - 3 / 2 by linarith),
        abs_of_nonneg (show 0 ≤ a + 2 * b - 3 / 2 by linarith),
        abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb')]
      ring_nf
      exact le_rfl
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge ha)),
        abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hb))]
      rcases le_total (2 * a + b - 3 / 2) 0 with hleft | hleft <;>
        rcases le_total (a + 2 * b - 3 / 2) 0 with hright | hright
      · rw [abs_of_nonpos hleft, abs_of_nonpos hright]
        nlinarith only [sq_nonneg (b - 1 / 2)]
      · rw [abs_of_nonpos hleft, abs_of_nonneg hright]
        nlinarith only [sq_nonneg (a + b - 1), sq_nonneg (a - 1 / 2), sq_nonneg (b - 1 / 2)]
      · rw [abs_of_nonneg hleft, abs_of_nonpos hright]
        nlinarith only [sq_nonneg (b - a), sq_nonneg (a - 1 / 2), sq_nonneg (b - 1 / 2)]
      · rw [abs_of_nonneg hleft, abs_of_nonneg hright]
        nlinarith only [sq_nonneg (a - 1 / 2)]

theorem mass_le {N : ℕ} (width : 0 < N) (shifted : Bool) :
    ∑ i, |weights N shifted i| ≤ 3 / 16 := by
  calc
    _ ≤ ∑ i, (|leftWeight N shifted i| + |rightWeight N shifted i|) :=
      Finset.sum_le_sum fun i _ => abs_add_le _ _
    _ = ∑ j : Fin N, (|leftHat (node N shifted j.castSucc) (node N shifted j.succ)| +
        |rightHat (node N shifted j.castSucc) (node N shifted j.succ)|) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        sum_leftWeight shifted (fun _ z => |z|) (by simp),
        sum_rightWeight shifted (fun _ z => |z|) (by simp)]
    _ ≤ ∑ j : Fin N, (absolutePrimitive (node N shifted j.succ) -
        absolutePrimitive (node N shifted j.castSucc)) :=
      Finset.sum_le_sum fun j _ => hats_abs_le
        (node_monotone width shifted (show j.castSucc ≤ j.succ from Nat.le_succ j.val))
    _ = absolutePrimitive (node N shifted (Fin.last N)) - absolutePrimitive (node N shifted 0) :=
      adjacent_sub_sum (absolutePrimitive ∘ node N shifted)
    _ = _ := by rw [node_last width, node_zero]; norm_num [absolutePrimitive]

end

end Navier.ReachedBlockOrbit.Observation
