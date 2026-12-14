import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.Meaning
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.Flux
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness.Conformity

/-! Gradient conformity of continuous six-rectangle scalars, at every degree `t`.

`six_gradient_mem_orthogonal`: for every `t` and every `v ∈ ker continuityMatrix t`, the broken
gradient `scalarGradient6 t v`, in the broken L² space `RectangularSweep.Broken V` of the five
cells, is orthogonal to `RT0Weak.weakKernel`. Equivalently (`six_gradient_mem_closure`) it lies
in the closure, for the norm of `RectangularSweep.Broken V`, of the gradient fields of globally
`C¹` scalars.

The route is a tensor decomposition. On each half-open rectangle the piece of `v` equals
`decompScalar t v` (`continuity_decomposition`): a sum of `x`-profiles, continuous and polynomial
on each of the columns `[0, 1]`, `[1, 3/2]`, `[3/2, 2]`, times `(2y)ᵈ` or a truncated power
`truncPow (1/2) m` with `m ≥ 1`. Each factor is `Approx`: a pointwise limit on `ℝ` of `C¹`
functions whose derivatives converge pointwise on `ℝ`, with values and derivatives bounded on a
compact interval. The single-knot `approx_twoPiece` gives every factor (`truncPow_approx` for the
truncated powers). `tensor_gradientLimit` and `gradientLimit_sum` then give a pointwise limit on
`ℂ` of gradients of globally `C¹` scalars, uniformly bounded on `[0, 2] × [0, 1]` and equal at
every point of every cell to the broken gradient, and `GradientLimit.mem_orthogonal` passes to the
limit by dominated convergence.

Controls: `truncPow_zero_not_approx` (`a ≥ 1` is needed);
`continuity_decomposition_needs_continuity`; `six_gradient_needs_continuity`: `hangingScalar`
agrees at every vertex of the six rectangles other than the hanging vertex `(1, 1/2)`
(`hangingScalar_vertices`), and its broken gradient pairs to `1/4` with the evaluation of a field
of `nativeKernel five 2`, which lies in the weak kernel. -/

open MeasureTheory Set Finset Matrix Filter
open scoped Topology

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic

open RectangularSweep (Cell Broken)
open RectangularSweep.Reflection (V square)
open FrozenTrace (Square gradient dot)
open RectangularSweep.RT0WeakWitness (Approx approx_twoPiece GradientLimit tensorGrad
  tensor_gradientLimit gradientLimit_sum brokenField brokenField_ae)

noncomputable section

/-! ### One-dimensional approximation -/

private theorem approx_mono {lo hi lo' hi' : ℝ} {f fd : ℝ → ℝ} (h : Approx lo' hi' f fd)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : Approx lo hi f fd := by
  obtain ⟨F, hF, hFf, hFd, K, hK⟩ := h
  exact ⟨F, hF, hFf, hFd, K, fun n x hx => hK n x ⟨hlo.trans hx.1, hx.2.trans hhi⟩⟩

private theorem approx_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (lo hi : ℝ) :
    Approx lo hi f (deriv f) := by
  have hd : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := lo) (b := hi)).exists_bound_of_continuousOn
    ((hf.continuous.norm.add hd.norm).continuousOn)
  refine ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds, B,
    fun _ x hx => ?_⟩
  have h := hB x hx
  simp only [Pi.add_apply, Real.norm_eq_abs] at h
  rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at h
  exact ⟨by linarith [abs_nonneg (deriv f x)], by linarith [abs_nonneg (f x)]⟩

/-- The truncated power `(x - κ)₊ᵃ`: `0` at and left of `κ`, `(x - κ)ᵃ` right of it. -/
def truncPow (κ : ℝ) (a : ℕ) (x : ℝ) : ℝ := if x ≤ κ then 0 else (x - κ) ^ a

/-- The derivative of `truncPow κ a` right of `κ`, and `0` at and left of `κ`. -/
def truncPowDeriv (κ : ℝ) (a : ℕ) (x : ℝ) : ℝ := if x ≤ κ then 0 else a * (x - κ) ^ (a - 1)

private theorem hasDerivAt_sub_pow (κ : ℝ) (a : ℕ) (x : ℝ) :
    HasDerivAt (fun x => (x - κ) ^ a) (a * (x - κ) ^ (a - 1)) x := by
  simpa using ((hasDerivAt_id x).sub_const κ).fun_pow a

/-- For every knot `κ`, every interval `[lo, hi]` and every `a ≥ 1`, `truncPow κ a` with the
derivative `truncPowDeriv κ a` is `Approx lo hi`: the pointwise limit on `ℝ` of `C¹` functions
whose derivatives converge pointwise on `ℝ` to `truncPowDeriv κ a`, with values and derivatives
uniformly bounded on `[lo, hi]`. -/
theorem truncPow_approx (κ lo hi : ℝ) {a : ℕ} (ha : 1 ≤ a) :
    Approx lo hi (truncPow κ a) (truncPowDeriv κ a) := by
  have h := approx_twoPiece (p := fun _ => (0 : ℝ)) (q := fun x => (x - κ) ^ a) contDiff_const
    (by fun_prop) (κ := κ) (lo := min lo κ) (hi := max hi κ)
    ⟨min_le_right _ _, le_max_right _ _⟩ (by simp [zero_pow (show a ≠ 0 by omega)])
  have e : truncPowDeriv κ a = fun x => if x ≤ κ then deriv (fun _ => (0 : ℝ)) x
      else deriv (fun x => (x - κ) ^ a) x := by
    funext x
    simp only [truncPowDeriv, deriv_const, (hasDerivAt_sub_pow κ a x).deriv]
  rw [e]
  exact approx_mono h (min_le_left _ _) (le_max_left _ _)

/-- Control for `truncPow_approx`: `a ≥ 1` is needed. The step `truncPow 1 0` with the derivative
`truncPowDeriv 1 0` is not `Approx 0 2`: derivatives bounded by `K` on `[0, 2]` make the
approximants `K`-Lipschitz there, while the step jumps by `1` at `1`. -/
theorem truncPow_zero_not_approx : ¬ Approx 0 2 (truncPow 1 0) (truncPowDeriv 1 0) := by
  rintro ⟨F, hF, hFf, -, K, hK⟩
  set δ : ℝ := 1 / (2 * (|K| + 1)) with hδ
  have hK0 := abs_nonneg K
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  have hb (n : ℕ) : |F n (1 + δ) - F n 1| ≤ K * δ := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := F n) (C := K) (s := Icc 0 2)
      (fun x _ => ((hF n).differentiable one_ne_zero) x)
      (fun x hx => by rw [Real.norm_eq_abs]; exact (hK n x hx).2) (convex_Icc 0 2)
      (x := 1) (y := 1 + δ) ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩
    simpa [Real.norm_eq_abs, abs_of_pos hδ0] using h
  have hlim := ((hFf (1 + δ)).sub (hFf 1)).abs
  have hval : |truncPow 1 0 (1 + δ) - truncPow 1 0 1| = 1 := by
    simp [truncPow, show ¬ (1 + δ ≤ 1) by linarith]
  have h1 : (1 : ℝ) ≤ K * δ := by
    rw [← hval]
    exact le_of_tendsto' hlim hb
  have h2 : K * δ < 1 := by
    calc K * δ ≤ |K| * δ := mul_le_mul_of_nonneg_right (le_abs_self K) hδ0.le
      _ < 1 := by
        rw [hδ, mul_one_div, div_lt_one (by positivity)]
        linarith
  linarith

/-! ### Profiles in `x` -/

/-- The three-piece profile: `p 0` at and left of `1`, `p 1` on `(1, 3/2]`, `p 2` right of
`3/2`. -/
def profile3 (p : Fin 3 → ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 then p 0 x else if x ≤ 3 / 2 then p 1 x else p 2 x

/-- The derivative of `profile3 p`, taken from the left piece at the knots `1` and `3/2`. -/
def profile3Deriv (p : Fin 3 → ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 then deriv (p 0) x else if x ≤ 3 / 2 then deriv (p 1) x else deriv (p 2) x

private theorem profile3_approx {p : Fin 3 → ℝ → ℝ} (hp : ∀ α, ContDiff ℝ 1 (p α))
    (h1 : p 0 1 = p 1 1) (h2 : p 1 (3 / 2) = p 2 (3 / 2)) :
    Approx 0 2 (profile3 p) (profile3Deriv p) := by
  have a1 := approx_twoPiece (p := p 0) (q := p 1) (κ := 1) (lo := 0) (hi := 2) (hp 0) (hp 1)
    ⟨by norm_num, by norm_num⟩ h1
  have a2 := approx_twoPiece (p := fun _ => (0 : ℝ)) (q := fun x => p 2 x - p 1 x) (κ := 3 / 2)
    (lo := 0) (hi := 2) contDiff_const ((hp 2).sub (hp 1)) ⟨by norm_num, by norm_num⟩
    (by simp [h2])
  have hd21 (x : ℝ) : deriv (fun x => p 2 x - p 1 x) x = deriv (p 2) x - deriv (p 1) x :=
    deriv_sub ((hp 2).differentiable one_ne_zero x) ((hp 1).differentiable one_ne_zero x)
  have e1 : profile3 p = fun x => (if x ≤ 1 then p 0 x else p 1 x) +
      (if x ≤ 3 / 2 then (fun _ => (0 : ℝ)) x else (fun x => p 2 x - p 1 x) x) := by
    funext x
    unfold profile3
    split_ifs <;> linarith
  have e2 : profile3Deriv p = fun x => (if x ≤ 1 then deriv (p 0) x else deriv (p 1) x) +
      (if x ≤ 3 / 2 then deriv (fun _ => (0 : ℝ)) x
        else deriv (fun x => p 2 x - p 1 x) x) := by
    funext x
    simp only [profile3Deriv, hd21, deriv_const]
    split_ifs <;> linarith
  rw [e1, e2]
  exact a1.add a2

/-- Left ends of the columns `[0, 1]`, `[1, 3/2]`, `[3/2, 2]` of the six rectangles. -/
def colL : Fin 3 → ℝ := ![0, 1, 3 / 2]

/-- Widths of the three columns. -/
def colW : Fin 3 → ℝ := ![1, 1 / 2, 1 / 2]

@[simp] theorem colL_zero : colL 0 = 0 := rfl
@[simp] theorem colL_one : colL 1 = 1 := rfl
@[simp] theorem colL_two : colL 2 = 3 / 2 := rfl
@[simp] theorem colW_zero : colW 0 = 1 := rfl
@[simp] theorem colW_one : colW 1 = 1 / 2 := rfl
@[simp] theorem colW_two : colW 2 = 1 / 2 := rfl

/-- `Σ_{e ≤ t} c e Xᵉ` in the reference abscissa `X = (x - colL α) / colW α` of column `α`, as a
function on all of `ℝ`. -/
def colPoly (t : ℕ) (c : ℕ → ℝ) (α : Fin 3) (x : ℝ) : ℝ :=
  ∑ e ∈ range (t + 1), c e * ((x - colL α) / colW α) ^ e

theorem contDiff_colPoly (t : ℕ) (c : ℕ → ℝ) (α : Fin 3) : ContDiff ℝ 1 (colPoly t c α) := by
  unfold colPoly
  fun_prop

private theorem colPoly_left (t : ℕ) (c : ℕ → ℝ) (α : Fin 3) {x : ℝ} (hx : x = colL α) :
    colPoly t c α x = c 0 := by
  subst hx
  simp only [colPoly, sub_self, zero_div]
  rw [Finset.sum_eq_single 0 (fun e _ he => by rw [zero_pow he, mul_zero])
    (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos t)) h)]
  simp

private theorem colPoly_right (t : ℕ) (c : ℕ → ℝ) (α : Fin 3) {x : ℝ}
    (hx : x = colL α + colW α) : colPoly t c α x = ∑ e ∈ range (t + 1), c e := by
  subst hx
  have hw : colW α ≠ 0 := by fin_cases α <;> norm_num [colW]
  simp only [colPoly, add_sub_cancel_left, div_self hw, one_pow, mul_one]

variable (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ)

/-- Column `α` of the lower row: the coefficient of `Xᵉ` in the `Yᵈ` part, `sc v (2α) e d`. -/
def lowCoeff (α : Fin 3) (d e : ℕ) : ℝ := sc v (2 * (α : ℕ)) e d

/-- Column `α`, upper row: the coefficient of `Xᵉ (y - 1/2)ᵐ` added to the lower polynomial,
`2ᵐ (sc v (2α + 1) e m - Σ_{d ≤ t} C(d, m) sc v (2α) e d)`. -/
def upCoeff (α : Fin 3) (m e : ℕ) : ℝ :=
  2 ^ m * ((sc v (2 * (α : ℕ) + 1) e m : ℝ) -
    ∑ d ∈ range (t + 1), (d.choose m : ℝ) * sc v (2 * (α : ℕ)) e d)

/-- The `x`-profile of the `Yᵈ` part of the lower row. -/
def lowProfile (d : ℕ) : ℝ → ℝ := profile3 fun α => colPoly t (lowCoeff t v α d) α

/-- Its derivative from the left piece at the knots. -/
def lowProfileDeriv (d : ℕ) : ℝ → ℝ := profile3Deriv fun α => colPoly t (lowCoeff t v α d) α

/-- The `x`-profile of the `(y - 1/2)ᵐ` part added in the upper row. -/
def upProfile (m : ℕ) : ℝ → ℝ := profile3 fun α => colPoly t (upCoeff t v α m) α

/-- Its derivative from the left piece at the knots. -/
def upProfileDeriv (m : ℕ) : ℝ → ℝ := profile3Deriv fun α => colPoly t (upCoeff t v α m) α

/-- The tensor decomposition of the six-rectangle scalar of `v`:
`Σ_{d ≤ t} lowProfile d (x) (2y)ᵈ + Σ_{1 ≤ m ≤ t} upProfile m (x) truncPow (1/2) m (y)`. -/
def decompScalar (z : ℂ) : ℝ :=
  ∑ d ∈ range (t + 1), lowProfile t v d z.re * (2 * z.im) ^ d +
    ∑ m ∈ range t, upProfile t v (m + 1) z.re * truncPow (1 / 2) (m + 1) z.im

/-- The broken gradient of `decompScalar t v`, with the one-sided derivatives of the profiles and
of the truncated powers. -/
def decompGrad (z : ℂ) : ℂ :=
  (∑ d ∈ range (t + 1), tensorGrad (lowProfile t v d) (lowProfileDeriv t v d)
      (fun y => (2 * y) ^ d) (deriv fun y => (2 * y) ^ d) z) +
    ∑ m ∈ range t, tensorGrad (upProfile t v (m + 1)) (upProfileDeriv t v (m + 1))
      (truncPow (1 / 2) (m + 1)) (truncPowDeriv (1 / 2) (m + 1)) z

variable {t v}

private theorem vcont_real (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin) (L R : ℕ)
    (hf : (L, R, (none : Option ℕ)) ∈ six.vfaces) (hL : L < 6) (hR : R < 6) (hLR : L ≠ R)
    {m : ℕ} (hm : m < t + 1) : ∑ e ∈ range (t + 1), (sc v L e m : ℝ) = sc v R 0 m := by
  exact_mod_cast cont_vcont t v hv L R hL hR hLR hf m hm

private theorem low_knots (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin) {d : ℕ}
    (hd : d < t + 1) :
    colPoly t (lowCoeff t v 0 d) 0 1 = colPoly t (lowCoeff t v 1 d) 1 1 ∧
      colPoly t (lowCoeff t v 1 d) 1 (3 / 2) = colPoly t (lowCoeff t v 2 d) 2 (3 / 2) := by
  constructor
  · rw [colPoly_right t _ 0 (by norm_num), colPoly_left t _ 1 (by norm_num)]
    exact vcont_real hv 0 2 (by simp [six]) (by norm_num) (by norm_num) (by norm_num) hd
  · rw [colPoly_right t _ 1 (by norm_num), colPoly_left t _ 2 (by norm_num)]
    exact vcont_real hv 2 4 (by simp [six]) (by norm_num) (by norm_num) (by norm_num) hd

private theorem up_sum (α : Fin 3) (m : ℕ) :
    ∑ e ∈ range (t + 1), upCoeff t v α m e = 2 ^ m * (∑ e ∈ range (t + 1),
      (sc v (2 * (α : ℕ) + 1) e m : ℝ) - ∑ d ∈ range (t + 1), (d.choose m : ℝ) *
        ∑ e ∈ range (t + 1), (sc v (2 * (α : ℕ)) e d : ℝ)) := by
  simp only [upCoeff, ← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]

private theorem up_knots (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin) {m : ℕ}
    (hm : m < t + 1) :
    colPoly t (upCoeff t v 0 m) 0 1 = colPoly t (upCoeff t v 1 m) 1 1 ∧
      colPoly t (upCoeff t v 1 m) 1 (3 / 2) = colPoly t (upCoeff t v 2 m) 2 (3 / 2) := by
  constructor
  · rw [colPoly_right t _ 0 (by norm_num), colPoly_left t _ 1 (by norm_num),
      up_sum]
    simp only [upCoeff, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.reduceMul, Nat.reduceAdd]
    rw [vcont_real hv 1 3 (by simp [six]) (by norm_num) (by norm_num) (by norm_num) hm,
      Finset.sum_congr rfl fun d hd => by
        rw [vcont_real hv 0 2 (by simp [six]) (by norm_num) (by norm_num) (by norm_num)
          (Finset.mem_range.mp hd)]]
  · rw [colPoly_right t _ 1 (by norm_num), colPoly_left t _ 2 (by norm_num),
      up_sum]
    simp only [upCoeff, Fin.isValue, Fin.val_one, Fin.val_two, Nat.reduceMul, Nat.reduceAdd]
    rw [vcont_real hv 3 5 (by simp [six]) (by norm_num) (by norm_num) (by norm_num) hm,
      Finset.sum_congr rfl fun d hd => by
        rw [vcont_real hv 2 4 (by simp [six]) (by norm_num) (by norm_num) (by norm_num)
          (Finset.mem_range.mp hd)]]

private theorem GradientLimit.add' {G H : ℂ → ℂ} (hG : GradientLimit G) (hH : GradientLimit H) :
    GradientLimit fun z => G z + H z := by
  obtain ⟨u, hu, hul, K, hK⟩ := hG
  obtain ⟨w, hw, hwl, L, hL⟩ := hH
  refine ⟨fun n z => u n z + w n z, fun n => (hu n).add (hw n), fun z => ?_, K + L,
    fun n z hx hy => ?_⟩
  · simpa only [RectangularSweep.RT0WeakWitness.gradient_add (hu _) (hw _)] using
      (hul z).add (hwl z)
  · rw [RectangularSweep.RT0WeakWitness.gradient_add (hu n) (hw n)]
    exact (norm_add_le _ _).trans (add_le_add (hK n z hx hy) (hL n z hx hy))

/-- For `v ∈ ker continuityMatrix t`, `decompGrad t v` is a `GradientLimit`: the pointwise limit
on `ℂ` of gradients of globally `C¹` scalars, uniformly bounded on `[0, 2] × [0, 1]`. -/
private theorem decompGrad_gradientLimit (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin) :
    GradientLimit (decompGrad t v) := by
  have h1 := gradientLimit_sum (range (t + 1)) (fun d z => tensorGrad (lowProfile t v d)
    (lowProfileDeriv t v d) (fun y => (2 * y) ^ d) (deriv fun y => (2 * y) ^ d) z)
    fun d hd => tensor_gradientLimit
      (profile3_approx (fun α => contDiff_colPoly t _ α) (low_knots hv (mem_range.mp hd)).1
        (low_knots hv (mem_range.mp hd)).2)
      (approx_of_contDiff (by fun_prop) 0 1)
  have h2 := gradientLimit_sum (range t) (fun m z => tensorGrad (upProfile t v (m + 1))
    (upProfileDeriv t v (m + 1)) (truncPow (1 / 2) (m + 1)) (truncPowDeriv (1 / 2) (m + 1)) z)
    fun m hm => tensor_gradientLimit
      (profile3_approx (fun α => contDiff_colPoly t _ α)
        (up_knots hv (by have := mem_range.mp hm; omega)).1
        (up_knots hv (by have := mem_range.mp hm; omega)).2)
      (truncPow_approx (1 / 2) 0 1 (by omega))
  exact GradientLimit.add' h1 h2

/-! ### The decomposition on each rectangle -/

private theorem coeffPoly_rows (n : ℕ) (A : ℕ → ℕ → ℝ) (X Y : ℝ) :
    coeffPoly n A X Y = ∑ d ∈ range n, (∑ e ∈ range n, A e d * X ^ e) * Y ^ d := by
  unfold coeffPoly
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => by rw [Finset.sum_mul]

private theorem binom_rows (n : ℕ) (c : ℕ → ℝ) (w : ℝ) :
    ∑ d ∈ range n, c d * (w + 1) ^ d =
      ∑ j ∈ range n, (∑ d ∈ range n, (d.choose j : ℝ) * c d) * w ^ j := by
  have h : ∀ d ∈ range n, c d * (w + 1) ^ d =
      ∑ j ∈ range n, (d.choose j : ℝ) * c d * w ^ j := by
    intro d hd
    rw [add_pow, Finset.mul_sum, Finset.sum_congr rfl
      (g := fun j => (d.choose j : ℝ) * c d * w ^ j) fun j _ => by rw [one_pow]; ring]
    exact Finset.sum_subset (fun j hj => mem_range.mpr (by
      have := mem_range.mp hj; have := mem_range.mp hd; omega)) fun j _ hj => by
      rw [Nat.choose_eq_zero_of_lt (by simp at hj; omega), Nat.cast_zero, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]

private theorem upper_rows (t : ℕ) (S0 S1 : ℕ → ℕ → ℝ)
    (hc : ∀ e ∈ range (t + 1), ∑ d ∈ range (t + 1), S0 e d = S1 e 0) (X w : ℝ) :
    ∑ d ∈ range (t + 1), (∑ e ∈ range (t + 1), S0 e d * X ^ e) * (2 * w + 1) ^ d +
      ∑ m ∈ range t, (∑ e ∈ range (t + 1), 2 ^ (m + 1) * (S1 e (m + 1) -
        ∑ d ∈ range (t + 1), (d.choose (m + 1) : ℝ) * S0 e d) * X ^ e) * w ^ (m + 1) =
    ∑ d ∈ range (t + 1), (∑ e ∈ range (t + 1), S1 e d * X ^ e) * (2 * w) ^ d := by
  set c : ℕ → ℝ := fun d => ∑ e ∈ range (t + 1), S0 e d * X ^ e with hcd
  set B : ℕ → ℝ := fun j => ∑ e ∈ range (t + 1), S1 e j * X ^ e with hB
  set A : ℕ → ℝ := fun j => ∑ d ∈ range (t + 1), (d.choose j : ℝ) * c d with hA
  have h1 : ∑ d ∈ range (t + 1), c d * (2 * w + 1) ^ d =
      ∑ j ∈ range (t + 1), A j * (2 * w) ^ j := binom_rows _ c (2 * w)
  have h2 (m : ℕ) : (∑ e ∈ range (t + 1), 2 ^ (m + 1) * (S1 e (m + 1) -
      ∑ d ∈ range (t + 1), (d.choose (m + 1) : ℝ) * S0 e d) * X ^ e) * w ^ (m + 1) =
      (B (m + 1) - A (m + 1)) * (2 * w) ^ (m + 1) := by
    have e1 : ∑ e ∈ range (t + 1), 2 ^ (m + 1) * (S1 e (m + 1) -
        ∑ d ∈ range (t + 1), (d.choose (m + 1) : ℝ) * S0 e d) * X ^ e =
        2 ^ (m + 1) * (B (m + 1) - A (m + 1)) := by
      have e2 : A (m + 1) = ∑ e ∈ range (t + 1),
          (∑ d ∈ range (t + 1), (d.choose (m + 1) : ℝ) * S0 e d) * X ^ e := by
        simp only [hA, hcd, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => by ring
      rw [e2, hB, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [e1, mul_pow]
    ring
  have h0 : A 0 = B 0 := by
    simp only [hA, hB, hcd, Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.sum_mul, hc e he]
  show _ = ∑ d ∈ range (t + 1), B d * (2 * w) ^ d
  rw [h1, Finset.sum_congr rfl fun m _ => h2 m, Finset.sum_range_succ',
    Finset.sum_range_succ' (fun d => B d * (2 * w) ^ d), h0, add_right_comm,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by ring

/-- The rectangles `R00, K00, K10` of the lower row, by column. -/
def lowRect : Fin 3 → Fin 6 := ![0, 2, 4]

/-- The rectangles `R01, K01, K11` of the upper row, by column. -/
def upRect : Fin 3 → Fin 6 := ![1, 3, 5]

private theorem coords_low (α : Fin 3) (z : ℂ) :
    (z.re - (rectL (lowRect α) : ℝ)) / (rectX (lowRect α) : ℝ) = (z.re - colL α) / colW α ∧
      (z.im - (rectB (lowRect α) : ℝ)) / (rectY (lowRect α) : ℝ) = 2 * z.im := by
  fin_cases α <;> simp [lowRect, rectL, rectX, rectB, rectY] <;> ring

private theorem coords_up (α : Fin 3) (z : ℂ) :
    (z.re - (rectL (upRect α) : ℝ)) / (rectX (upRect α) : ℝ) = (z.re - colL α) / colW α ∧
      (z.im - (rectB (upRect α) : ℝ)) / (rectY (upRect α) : ℝ) = 2 * (z.im - 1 / 2) := by
  fin_cases α <;> simp [upRect, rectL, rectX, rectB, rectY] <;> ring

private theorem scalar6_low (α : Fin 3) (z : ℂ) : scalar6 t v (lowRect α) z =
    ∑ d ∈ range (t + 1), colPoly t (lowCoeff t v α d) α z.re * (2 * z.im) ^ d := by
  have hs : ∀ e d, (sc v (lowRect α) e d : ℝ) = lowCoeff t v α d e := by
    intro e d
    fin_cases α <;> rfl
  obtain ⟨hX, hY⟩ := coords_low α z
  simp only [scalar6, rectScalar, hX, hY, coeffPoly_rows, hs, colPoly]

private theorem scalar6_up (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin) (α : Fin 3)
    (z : ℂ) : scalar6 t v (upRect α) z =
      ∑ d ∈ range (t + 1), colPoly t (lowCoeff t v α d) α z.re * (2 * z.im) ^ d +
        ∑ m ∈ range t, colPoly t (upCoeff t v α (m + 1)) α z.re * (z.im - 1 / 2) ^ (m + 1) := by
  have hs : ∀ e d, (sc v (upRect α) e d : ℝ) = sc v (2 * (α : ℕ) + 1) e d := by
    intro e d
    fin_cases α <;> rfl
  have hc : ∀ e ∈ range (t + 1), ∑ d ∈ range (t + 1), lowCoeff t v α d e =
      (sc v (2 * (α : ℕ) + 1) e 0 : ℝ) := by
    intro e he
    have hα := α.isLt
    have h := cont_hcont t v hv (2 * α) (2 * α + 1) (by omega) (by omega) (by omega)
      (by fin_cases α <;> simp [six]) e (mem_range.mp he)
    simp only [lowCoeff]
    exact_mod_cast h
  obtain ⟨hX, hY⟩ := coords_up α z
  have h := upper_rows t (fun e d => lowCoeff t v α d e)
    (fun e d => (sc v (2 * (α : ℕ) + 1) e d : ℝ)) hc ((z.re - colL α) / colW α) (z.im - 1 / 2)
  rw [show 2 * z.im = 2 * (z.im - 1 / 2) + 1 by ring]
  simp only [scalar6, rectScalar, hX, hY, coeffPoly_rows, hs, colPoly, upCoeff]
  simp only [lowCoeff] at h ⊢
  exact h.symm

private theorem profile3_sel (p : Fin 3 → ℝ → ℝ) (α : Fin 3) {x : ℝ}
    (hx : x ∈ Set.Ioc (colL α) (colL α + colW α)) :
    profile3 p x = p α x ∧ profile3Deriv p x = deriv (p α) x := by
  obtain ⟨h1, h2⟩ := hx
  fin_cases α <;> simp at h1 h2 <;> simp only [profile3, profile3Deriv]
  · rw [if_pos (by linarith), if_pos (by linarith)]
    exact ⟨rfl, rfl⟩
  · rw [if_neg (by linarith), if_pos (by linarith), if_neg (by linarith), if_pos (by linarith)]
    exact ⟨rfl, rfl⟩
  · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
    exact ⟨rfl, rfl⟩

private theorem trunc_low (a : ℕ) {y : ℝ} (hy : y ∈ Set.Ioc 0 (1 / 2)) :
    truncPow (1 / 2) a y = 0 ∧ truncPowDeriv (1 / 2) a y = 0 := by
  simp only [truncPow, truncPowDeriv, if_pos hy.2, and_self]

private theorem trunc_up (a : ℕ) {y : ℝ} (hy : y ∈ Set.Ioc (1 / 2) 1) :
    truncPow (1 / 2) a y = (y - 1 / 2) ^ a ∧
      truncPowDeriv (1 / 2) a y = deriv (fun y => (y - 1 / 2) ^ a) y := by
  simp only [truncPow, truncPowDeriv, if_neg (not_le.mpr hy.1),
    (hasDerivAt_sub_pow (1 / 2) a y).deriv, and_self]

private theorem gradient_zero (z : ℂ) : gradient (fun _ => (0 : ℝ)) z = 0 := by
  simp [gradient]
  exact Complex.ext rfl rfl

private theorem gradient_sum {ι : Type*} (s : Finset ι) (u : ι → ℂ → ℝ)
    (hu : ∀ i, ContDiff ℝ 1 (u i)) (z : ℂ) :
    gradient (fun w => ∑ i ∈ s, u i w) z = ∑ i ∈ s, gradient (u i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gradient_zero z
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [RectangularSweep.RT0WeakWitness.gradient_add (hu a)
      (ContDiff.sum fun i _ => hu i) z, ih]

private theorem grad_low (α : Fin 3) {z : ℂ} (hx : z.re ∈ Set.Ioc (colL α) (colL α + colW α))
    (hy : z.im ∈ Set.Ioc 0 (1 / 2)) : decompGrad t v z = gradient (scalar6 t v (lowRect α)) z := by
  have hQ : scalar6 t v (lowRect α) = fun w => ∑ d ∈ range (t + 1),
      PhysicalRT0.tensor (colPoly t (lowCoeff t v α d) α) (fun y => (2 * y) ^ d) w :=
    funext fun w => scalar6_low α w
  rw [hQ, gradient_sum _ _ (fun d => PhysicalRT0.tensor_smooth (contDiff_colPoly t _ α)
    (by fun_prop)) z]
  unfold decompGrad
  rw [Finset.sum_eq_zero (s := range t) fun m _ => by
    obtain ⟨h1, h2⟩ := trunc_low (m + 1) hy
    simp only [tensorGrad, h1, h2, mul_zero]
    rfl, add_zero]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [PhysicalRT0.tensor_gradient (contDiff_colPoly t _ α) (by fun_prop)]
  obtain ⟨h1, h2⟩ := profile3_sel (fun α => colPoly t (lowCoeff t v α d) α) α hx
  simp only [tensorGrad, lowProfile, lowProfileDeriv, h1, h2]

private theorem grad_up (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin) (α : Fin 3)
    {z : ℂ} (hx : z.re ∈ Set.Ioc (colL α) (colL α + colW α)) (hy : z.im ∈ Set.Ioc (1 / 2) 1) :
    decompGrad t v z = gradient (scalar6 t v (upRect α)) z := by
  have hQ : scalar6 t v (upRect α) = fun w => (∑ d ∈ range (t + 1),
      PhysicalRT0.tensor (colPoly t (lowCoeff t v α d) α) (fun y => (2 * y) ^ d) w) +
      ∑ m ∈ range t, PhysicalRT0.tensor (colPoly t (upCoeff t v α (m + 1)) α)
        (fun y => (y - 1 / 2) ^ (m + 1)) w :=
    funext fun w => scalar6_up hv α w
  rw [hQ, RectangularSweep.RT0WeakWitness.gradient_add
    (ContDiff.sum fun d _ => PhysicalRT0.tensor_smooth (contDiff_colPoly t _ α) (by fun_prop))
    (ContDiff.sum fun m _ => PhysicalRT0.tensor_smooth (contDiff_colPoly t _ α) (by fun_prop)),
    gradient_sum _ _ (fun d => PhysicalRT0.tensor_smooth (contDiff_colPoly t _ α)
      (by fun_prop)) z,
    gradient_sum _ _ (fun m => PhysicalRT0.tensor_smooth (contDiff_colPoly t _ α)
      (by fun_prop)) z]
  unfold decompGrad
  congr 1
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [PhysicalRT0.tensor_gradient (contDiff_colPoly t _ α) (by fun_prop)]
    obtain ⟨h1, h2⟩ := profile3_sel (fun α => colPoly t (lowCoeff t v α d) α) α hx
    simp only [tensorGrad, lowProfile, lowProfileDeriv, h1, h2]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [PhysicalRT0.tensor_gradient (contDiff_colPoly t _ α) (by fun_prop)]
    obtain ⟨h1, h2⟩ := profile3_sel (fun α => colPoly t (upCoeff t v α (m + 1)) α) α hx
    obtain ⟨h3, h4⟩ := trunc_up (m + 1) hy
    simp only [tensorGrad, upProfile, upProfileDeriv, h1, h2, h3, h4]

private theorem value_low (α : Fin 3) {z : ℂ} (hx : z.re ∈ Set.Ioc (colL α) (colL α + colW α))
    (hy : z.im ∈ Set.Ioc 0 (1 / 2)) : decompScalar t v z = scalar6 t v (lowRect α) z := by
  rw [scalar6_low, decompScalar, Finset.sum_eq_zero (s := range t) fun m _ => by
    rw [(trunc_low (m + 1) hy).1, mul_zero], add_zero]
  exact Finset.sum_congr rfl fun d _ => by
    rw [lowProfile, (profile3_sel (fun α => colPoly t (lowCoeff t v α d) α) α hx).1]

private theorem value_up (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin) (α : Fin 3)
    {z : ℂ} (hx : z.re ∈ Set.Ioc (colL α) (colL α + colW α)) (hy : z.im ∈ Set.Ioc (1 / 2) 1) :
    decompScalar t v z = scalar6 t v (upRect α) z := by
  rw [scalar6_up hv, decompScalar]
  congr 1
  · exact Finset.sum_congr rfl fun d _ => by
      rw [lowProfile, (profile3_sel (fun α => colPoly t (lowCoeff t v α d) α) α hx).1]
  · exact Finset.sum_congr rfl fun m _ => by
      rw [upProfile, (profile3_sel (fun α => colPoly t (upCoeff t v α (m + 1)) α) α hx).1,
        (trunc_up (m + 1) hy).1]

private theorem rect_coords (ρ : Fin 6) {z : ℂ}
    (hz : z ∈ rect (rectL ρ) (rectB ρ) (rectX ρ) (rectY ρ)) :
    z.re ∈ Set.Ioc (rectL ρ : ℝ) (rectL ρ + rectX ρ) ∧
      z.im ∈ Set.Ioc (rectB ρ : ℝ) (rectB ρ + rectY ρ) := hz

/-- The decomposition on each rectangle: for every `t`, every `v ∈ ker continuityMatrix t`, every
rectangle `ρ` and every `z` of the half-open rectangle `rect (rectL ρ) (rectB ρ) (rectX ρ)
(rectY ρ)`, the piece `scalar6 t v ρ z` equals `decompScalar t v z`. -/
theorem continuity_decomposition (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin)
    (ρ : Fin 6) {z : ℂ} (hz : z ∈ rect (rectL ρ) (rectB ρ) (rectX ρ) (rectY ρ)) :
    scalar6 t v ρ z = decompScalar t v z := by
  obtain ⟨⟨hx1, hx2⟩, hy1, hy2⟩ := rect_coords ρ hz
  fin_cases ρ <;> simp [rectL, rectX, rectB, rectY] at hx1 hx2 hy1 hy2
  · exact (value_low 0 ⟨by simp; linarith, by simp; linarith⟩ ⟨hy1, by linarith⟩).symm
  · exact (value_up hv 0 ⟨by simp; linarith, by simp; linarith⟩ ⟨by linarith, by linarith⟩).symm
  · exact (value_low 1 ⟨by simp; linarith, by simp; linarith⟩ ⟨hy1, by linarith⟩).symm
  · exact (value_up hv 1 ⟨by simp; linarith, by simp; linarith⟩ ⟨by linarith, by linarith⟩).symm
  · exact (value_low 2 ⟨by simp; linarith, by simp; linarith⟩ ⟨hy1, by linarith⟩).symm
  · exact (value_up hv 2 ⟨by simp; linarith, by simp; linarith⟩ ⟨by linarith, by linarith⟩).symm

private theorem gradient_decomposition (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin)
    (i : Cell) {z : ℂ} (hz : z ∈ (square i).cell) : decompGrad t v z = grad6 t v i z := by
  obtain ⟨⟨hx1, hx2⟩, hy1, hy2⟩ := hz
  fin_cases i <;> simp [RectangularSweep.Reflection.square, Square.right, Square.top]
    at hx1 hx2 hy1 hy2
  · show _ = belowSeam.indicator (gradient (scalar6 t v 0)) z +
      belowSeamᶜ.indicator (gradient (scalar6 t v 1)) z
    by_cases h : z.im ≤ 1 / 2
    · rw [Set.indicator_of_mem (show z ∈ belowSeam from h),
        Set.indicator_of_notMem (show z ∉ belowSeamᶜ from fun h' => h' h), add_zero]
      exact grad_low 0 ⟨by simp; linarith, by simp; linarith⟩ ⟨hy1, h⟩
    · rw [Set.indicator_of_notMem (show z ∉ belowSeam from h),
        Set.indicator_of_mem (show z ∈ belowSeamᶜ from h), zero_add]
      exact grad_up hv 0 ⟨by simp; linarith, by simp; linarith⟩ ⟨lt_of_not_ge h, hy2⟩
  · exact grad_low 1 ⟨by simp; linarith, by simp; linarith⟩ ⟨hy1, by linarith⟩
  · exact grad_low 2 ⟨by simp; linarith, by simp; linarith⟩ ⟨hy1, by linarith⟩
  · exact grad_up hv 2 ⟨by simp; linarith, by simp; linarith⟩ ⟨by linarith, by linarith⟩
  · exact grad_up hv 1 ⟨by simp; linarith, by simp; linarith⟩ ⟨by linarith, by linarith⟩

private theorem cell_measurable (i : Cell) : MeasurableSet (square i).cell :=
  (measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable

/-! ### Gradient conformity -/

/-- Gradient conformity of continuous six-rectangle scalars: for every `t` and every
`v ∈ ker continuityMatrix t`, the broken gradient `scalarGradient6 t v`, an element of the broken
L² space `RectangularSweep.Broken V` of the five cells, is orthogonal to `RT0Weak.weakKernel`. -/
theorem six_gradient_mem_orthogonal (t : ℕ) {v : Fin (scalarSize 6 t) → ℚ}
    (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin) :
    scalarGradient6 t v ∈ RectangularSweep.RT0Weak.weakKernelᗮ := by
  have hG := decompGrad_gradientLimit hv
  have heq : scalarGradient6 t v = brokenField (decompGrad t v) hG.memLp := by
    refine PiLp.ext fun i => ?_
    apply Lp.ext
    filter_upwards [(memLp_grad6 t v i).coeFn_toLp, brokenField_ae (decompGrad t v) hG.memLp i,
      ae_restrict_mem (cell_measurable i)] with z h1 h2 hz
    simp only [scalarGradient6, PiLp.toLp_apply]
    rw [h1, h2, gradient_decomposition hv i hz]
  rw [heq]
  exact hG.mem_orthogonal _

/-- The same in closure form: for every `t` and every `v ∈ ker continuityMatrix t`,
`scalarGradient6 t v` lies in the closure, for the norm of `RectangularSweep.Broken V`, of the
gradient fields of globally `C¹` scalars `RT0Weak.gradients`. -/
theorem six_gradient_mem_closure (t : ℕ) {v : Fin (scalarSize 6 t) → ℚ}
    (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin) :
    scalarGradient6 t v ∈ RectangularSweep.RT0Weak.gradients.topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  exact six_gradient_mem_orthogonal t hv

/-! ### Controls -/

/-- Control for `continuity_decomposition`: `v ∈ ker continuityMatrix t` is needed. At `t = 0`, the
indicator `seamControlScalar` of `R00` is outside `ker continuityMatrix 0`; the point `(1/2, 3/4)`
lies in `R01`, where the piece is `0` while `decompScalar` gives `1`. -/
theorem continuity_decomposition_needs_continuity :
    seamControlScalar ∉ LinearMap.ker (continuityMatrix 0).mulVecLin ∧
      (⟨1 / 2, 3 / 4⟩ : ℂ) ∈ rect (rectL 1) (rectB 1) (rectX 1) (rectY 1) ∧
      scalar6 0 seamControlScalar 1 ⟨1 / 2, 3 / 4⟩ = 0 ∧
      decompScalar 0 seamControlScalar ⟨1 / 2, 3 / 4⟩ = 1 := by
  have h1 : sc seamControlScalar 1 0 0 = 0 := by decide +kernel
  have h0 : sc seamControlScalar 0 0 0 = 1 := by decide +kernel
  refine ⟨seamControlScalar_not_mem, ?_, ?_, ?_⟩
  · simp only [rect, rectL, rectB, rectX, rectY, Complex.mem_reProdIm, Set.mem_Ioc,
      Matrix.cons_val]
    norm_num
  · simp [scalar6, rectScalar, coeffPoly, h1]
  · simp [decompScalar, lowProfile, profile3, colPoly, lowCoeff, h0]
    norm_num

/-- The value of the piece of rectangle `ρ` at its reference corner `(cx, cy) ∈ {0, 1}²`. -/
def cornerValue (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) (ρ : Fin 6) (cx cy : Fin 2) : ℚ :=
  ∑ e ∈ range (t + 1), ∑ d ∈ range (t + 1),
    sc v ρ e d * ((cx : ℕ) : ℚ) ^ e * ((cy : ℕ) : ℚ) ^ d

/-- `cornerValue t v ρ cx cy` is the value of `scalar6 t v ρ` at the corner
`(rectL ρ + cx rectX ρ, rectB ρ + cy rectY ρ)`, for every `t`, `v`, `ρ` and `cx, cy : Fin 2`. -/
theorem scalar6_corner (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) (ρ : Fin 6) (cx cy : Fin 2) :
    scalar6 t v ρ ⟨rectL ρ + (cx : ℕ) * rectX ρ, rectB ρ + (cy : ℕ) * rectY ρ⟩ =
      cornerValue t v ρ cx cy := by
  have hX : (rectX ρ : ℝ) ≠ 0 := by fin_cases ρ <;> simp [rectX]
  have hY : (rectY ρ : ℝ) ≠ 0 := by fin_cases ρ <;> simp [rectY]
  simp only [scalar6, rectScalar, coeffPoly, cornerValue, add_sub_cancel_left,
    mul_div_assoc, div_self hX, div_self hY, mul_one]
  push_cast
  rfl

/-- The hanging control scalar at `t = 1`: `0` on `R00, R01`, `2y` on `K00, K10` and `2 - 2y` on
`K01, K11`, with reference coefficients `Y` and `1 - Y`. -/
def hangingScalar : Fin (scalarSize 6 1) → ℚ :=
  toVec _ [(9, 1), (17, 1), (12, 1), (13, -1), (20, 1), (21, -1)]

/-- Corners of the six rectangles: the corner `(cx, cy)` of `ρ` is the grid vertex
`(ρ / 2 + cx, ρ % 2 + cy)` of the `4 × 3` grid with abscissae `0, 1, 3/2, 2` and ordinates
`0, 1/2, 1`; the hanging vertex `(1, 1/2)` is the grid vertex `(1, 1)`. At every other grid
vertex, every two pieces of `hangingScalar` through it take the same value; at the hanging vertex
the `R00` piece is `0` and the `K00` piece is `1`. -/
theorem hangingScalar_vertices :
    (∀ ρ ρ' : Fin 6, ∀ cx cy cx' cy' : Fin 2, (ρ : ℕ) / 2 + cx = (ρ' : ℕ) / 2 + cx' →
      (ρ : ℕ) % 2 + cy = (ρ' : ℕ) % 2 + cy' → ((ρ : ℕ) / 2 + cx, (ρ : ℕ) % 2 + cy) ≠ (1, 1) →
        cornerValue 1 hangingScalar ρ cx cy = cornerValue 1 hangingScalar ρ' cx' cy') ∧
      cornerValue 1 hangingScalar 0 1 1 = 0 ∧ cornerValue 1 hangingScalar 2 0 1 = 1 := by
  decide +kernel

/-- A field of `nativeKernel five 2` that detects the hanging control. -/
def hangingWitness : Fin (fieldSize five.rects.length 2) → ℚ :=
  toVec _ [(4, 2), (5, -12), (6, 12), (17, -2), (18, 6), (19, -4), (32, 2), (33, -6), (34, 3),
    (36, -2), (37, 6), (38, -3), (49, 2), (50, -3), (51, 1), (64, -1), (66, 3), (68, 1),
    (70, -3), (81, -1), (83, 1)]

set_option maxRecDepth 100000 in
theorem hangingWitness_mem : hangingWitness ∈ nativeKernel five 2 := by
  rw [show nativeKernel five 2 = _ from ker_padded five 2 (nativeRows five 2)]
  exact toVec_mem_ker (fieldEnt five 2) _ _ _ (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Instance `k = 2`, `t = 1`: the work of `hangingWitness` against `hangingScalar` is `1/4`. -/
theorem hangingScalar_work :
    hangingScalar ⬝ᵥ (pairMatrix 2 1 *ᵥ hangingWitness) = 1 / 4 := by
  rw [hangingScalar, toVec_dotProduct]
  simp only [hangingWitness, mulVec_toVec]
  decide +kernel

/-- Control for `six_gradient_mem_orthogonal`: `v ∈ ker continuityMatrix t` is needed, and
agreement at the vertices other than the hanging vertex is not enough (`hangingScalar_vertices`).
At `t = 1`, `hangingScalar` is outside `ker continuityMatrix 1`; the field
`evalRTk 2 hangingWitness` lies in `RT0Weak.weakKernel` and pairs with
`scalarGradient6 1 hangingScalar` to `1/4`, so that broken gradient is not in
`RT0Weak.weakKernelᗮ`. -/
theorem six_gradient_needs_continuity :
    hangingScalar ∉ LinearMap.ker (continuityMatrix 1).mulVecLin ∧
      evalRTk 2 hangingWitness ∈ RectangularSweep.RT0Weak.weakKernel ∧
      inner ℝ (scalarGradient6 1 hangingScalar) (evalRTk 2 hangingWitness) = 1 / 4 ∧
      scalarGradient6 1 hangingScalar ∉ RectangularSweep.RT0Weak.weakKernelᗮ := by
  have hw := nativeKernel_le_weakKernel 2 hangingWitness_mem
  have hi : inner ℝ (scalarGradient6 1 hangingScalar) (evalRTk 2 hangingWitness) = 1 / 4 := by
    rw [← pairMatrix_meaning, hangingScalar_work]
    norm_num
  refine ⟨fun h => ?_, hw, hi, fun h => ?_⟩
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h
    have := congrFun h ⟨1, by decide⟩
    revert this
    decide +kernel
  · have h0 := (Submodule.mem_orthogonal _ _).mp h _ hw
    rw [real_inner_comm, hi] at h0
    norm_num at h0

end

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic
