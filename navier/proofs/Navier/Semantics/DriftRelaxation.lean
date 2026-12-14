import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Nodal interpolation on a uniform mesh of `[0, L]` for the scalar drift relaxation.

Nodes `x_j = j Δ`, `Δ = L / N`, `j ≤ N`; the hat of node `j` is `max 0 (1 - |x / Δ - j|)`.
On an element `[x_e, x_{e+1}]` the interpolant `v` of `f` is the chord, so `r = f - v`
vanishes at both ends. With `σ_e` the chord slope and `w = f' - σ_e`, `∫ f'² = Δ σ_e² + ∫ w²`,
and `r (x) ² ≤ (x - x_e) (x_{e+1} - x) ∫ w² / Δ` (Cauchy-Schwarz from each end), whence
`∫ r² ≤ Δ² / 6 ∫ w²`. The sharp constant is `Δ² / π²`; `1 / 6` needs no Wirtinger inequality.
Summed over elements: `‖f'‖² = ‖v'‖² + ‖r'‖²` and `‖r‖² ≤ Δ² / 6 ‖r'‖²`, with
`‖v'‖² = ∑ (u_{e+1} - u_e)² / Δ` and `‖v‖² = ∑ Δ (u_e² + u_e u_{e+1} + u_{e+1}²) / 3`. -/

namespace Navier.Semantics.DriftRelaxation

open MeasureTheory Set Finset

set_option autoImplicit false

noncomputable section

/-! ### Mesh, hats and interpolant -/

/-- Mesh width `L / N`. -/
def width (N : ℕ) (L : ℝ) : ℝ := L / N

/-- Node `j`. -/
def node (N : ℕ) (L : ℝ) (j : ℕ) : ℝ := j * width N L

/-- Hat function of node `j`. -/
def hat (N : ℕ) (L : ℝ) (j : ℕ) (x : ℝ) : ℝ := max 0 (1 - |x / width N L - j|)

/-- Nodal values of `f`. -/
def nodal (N : ℕ) (L : ℝ) (f : ℝ → ℝ) (j : ℕ) : ℝ := f (node N L j)

/-- Nodal interpolant `∑_{j ≤ N} u_j φ_j`. -/
def interpolant (N : ℕ) (L : ℝ) (u : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (N + 1), u j * hat N L j x

/-- The mesh width is positive. -/
theorem width_pos {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L) : 0 < width N L :=
  div_pos hL (Nat.cast_pos.mpr hN)

/-- The first node is the surface. -/
theorem node_zero (N : ℕ) (L : ℝ) : node N L 0 = 0 := by simp [node]

/-- The last node is `L`. -/
theorem node_last {N : ℕ} (L : ℝ) (hN : 0 < N) : node N L N = L := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [node, width]
  field_simp

/-- Consecutive nodes are one width apart. -/
theorem node_succ (N : ℕ) (L : ℝ) (e : ℕ) : node N L (e + 1) = node N L e + width N L := by
  simp only [node, Nat.cast_add, Nat.cast_one]
  ring

/-- Nodes increase with the index. -/
theorem node_mono (N : ℕ) {L : ℝ} (hL : 0 ≤ L) {i j : ℕ} (h : i ≤ j) : node N L i ≤ node N L j :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (div_nonneg hL (Nat.cast_nonneg N))

/-- Nodes `j ≤ N` lie in `[0, L]`. -/
theorem node_mem {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 ≤ L) {j : ℕ} (h : j ≤ N) :
    node N L j ∈ Icc 0 L := by
  refine ⟨?_, ?_⟩
  · simpa only [node_zero] using node_mono N hL (Nat.zero_le j)
  · simpa only [node_last L hN] using node_mono N hL h

/-- Hats are continuous. -/
theorem continuous_hat (N : ℕ) (L : ℝ) (j : ℕ) : Continuous (hat N L j) := by
  unfold hat
  fun_prop

/-- The interpolant is continuous. -/
theorem continuous_interpolant (N : ℕ) (L : ℝ) (u : ℕ → ℝ) : Continuous (interpolant N L u) := by
  unfold interpolant
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_hat N L j)

/-- On element `e` the interpolant is the chord through the two nodal values. -/
theorem interpolant_element {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L) (u : ℕ → ℝ) {e : ℕ}
    (he : e < N) {x : ℝ} (hx : x ∈ Icc (node N L e) (node N L (e + 1))) :
    interpolant N L u x = u e + (u (e + 1) - u e) / width N L * (x - node N L e) := by
  have hw := width_pos hN hL
  set y := x / width N L with hy
  have ylo : (e : ℝ) ≤ y := by
    rw [hy, le_div_iff₀ hw]; exact hx.1
  have yhi : y ≤ e + 1 := by
    rw [hy, div_le_iff₀ hw]
    have := hx.2
    simp only [node, Nat.cast_add, Nat.cast_one] at this
    linarith
  have hate : hat N L e x = e + 1 - y := by
    unfold hat
    rw [← hy, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring
  have hatsucc : hat N L (e + 1) x = y - e := by
    unfold hat
    rw [← hy, Nat.cast_add, Nat.cast_one, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  have far : ∀ j ∈ range (N + 1), j ≠ e ∧ j ≠ e + 1 → u j * hat N L j x = 0 := by
    intro j _ hj
    have hzero : hat N L j x = 0 := by
      unfold hat
      rw [← hy]
      apply max_eq_left
      rcases lt_or_gt_of_ne hj.1 with hlt | hgt
      · have : (j : ℝ) + 1 ≤ e := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (e : ℝ) + 2 ≤ j := by
          have : e + 2 ≤ j := by omega
          exact_mod_cast this
        rw [abs_of_nonpos (by linarith)]; linarith
    rw [hzero, mul_zero]
  unfold interpolant
  rw [Finset.sum_eq_add e (e + 1) (by omega) far (fun h => absurd (mem_range.mpr (by omega)) h)
    (fun h => absurd (mem_range.mpr (by omega)) h), hate, hatsucc, hy]
  simp only [node]
  field_simp
  ring

/-! ### Elementary integrals -/

/-- `∫` of a chord square over an element. -/
theorem integral_chord_sq (a d A B : ℝ) (hd : d ≠ 0) :
    ∫ x in a..a + d, (A + (B - A) / d * (x - a)) ^ 2 = d / 3 * (A ^ 2 + A * B + B ^ 2) := by
  set s := (B - A) / d with hs
  have deriv : ∀ x ∈ uIcc a (a + d), HasDerivAt
      (fun x => A ^ 2 * (x - a) + A * s * (x - a) ^ 2 + s ^ 2 / 3 * (x - a) ^ 3)
      ((A + s * (x - a)) ^ 2) x := by
    intro x _
    have d1 : HasDerivAt (fun x : ℝ => x - a) 1 x := (hasDerivAt_id x).sub_const a
    have h := ((d1.const_mul (A ^ 2)).add ((d1.fun_pow 2).const_mul (A * s))).add
      ((d1.fun_pow 3).const_mul (s ^ 2 / 3))
    refine h.congr_deriv ?_
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv
    ((by fun_prop : Continuous fun x : ℝ => (A + s * (x - a)) ^ 2).intervalIntegrable _ _)]
  rw [hs]
  field_simp
  ring

/-- `∫_a^b (x - a) (b - x) = (b - a)³ / 6`. -/
theorem integral_bubble (a b : ℝ) : ∫ x in a..b, (x - a) * (b - x) = (b - a) ^ 3 / 6 := by
  have deriv : ∀ x ∈ uIcc a b, HasDerivAt
      (fun x => (b - a) * (x - a) ^ 2 / 2 - (x - a) ^ 3 / 3) ((x - a) * (b - x)) x := by
    intro x _
    have d1 : HasDerivAt (fun x : ℝ => x - a) 1 x := (hasDerivAt_id x).sub_const a
    have h := (((d1.fun_pow 2).const_mul (b - a)).div_const 2).sub ((d1.fun_pow 3).div_const 3)
    refine h.congr_deriv ?_
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv
    ((by fun_prop : Continuous fun x : ℝ => (x - a) * (b - x)).intervalIntegrable _ _)]
  ring

/-- Cauchy-Schwarz on an interval: `(∫_a^b w)² ≤ (b - a) ∫_a^b w²`. -/
theorem integral_sq_le {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hw : IntervalIntegrable w volume a b)
    (hw2 : IntervalIntegrable (fun t => w t ^ 2) volume a b) :
    (∫ t in a..b, w t) ^ 2 ≤ (b - a) * ∫ t in a..b, w t ^ 2 := by
  have polynomial : ∀ c : ℝ, 0 ≤
      (b - a) * (c * c) + (-2 * (∫ t in a..b, w t)) * c + ∫ t in a..b, w t ^ 2 := by
    intro c
    have nonnegative := intervalIntegral.integral_nonneg (μ := volume) hab
      (fun t _ => sq_nonneg (w t - c))
    have expand : (fun t => (w t - c) ^ 2) = fun t => w t ^ 2 - (2 * c) * w t + c ^ 2 := by
      funext t; ring
    rw [expand, intervalIntegral.integral_add (hw2.sub (hw.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hw2 (hw.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at nonnegative
    nlinarith
  have discriminant := discrim_le_zero polynomial
  dsimp [discrim] at discriminant
  nlinarith

/-! ### One element -/

/-- **Element split.** If `f x = f a + ∫_a^x f'` on `[a, b]` and `σ (b - a) = f b - f a`, then
`∫ f'² = (b - a) σ² + ∫ (f' - σ)²` and the chord remainder obeys
`∫ (f - f a - σ (x - a))² ≤ (b - a)² / 6 ∫ (f' - σ)²`. -/
theorem element_split {f f' : ℝ → ℝ} {a b σ : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, f x = f a + ∫ t in a..x, f' t)
    (hi : IntervalIntegrable f' volume a b)
    (hi2 : IntervalIntegrable (fun t => f' t ^ 2) volume a b)
    (hσ : σ * (b - a) = f b - f a) :
    (∫ x in a..b, f' x ^ 2) = (b - a) * σ ^ 2 + ∫ x in a..b, (f' x - σ) ^ 2 ∧
      ∫ x in a..b, (f x - (f a + σ * (x - a))) ^ 2 ≤
        (b - a) ^ 2 / 6 * ∫ x in a..b, (f' x - σ) ^ 2 := by
  set w : ℝ → ℝ := fun t => f' t - σ with hw
  have expand : ∀ t, w t ^ 2 = f' t ^ 2 - (2 * σ) * f' t + σ ^ 2 := fun t => by rw [hw]; ring
  have wi : IntervalIntegrable w volume a b := hi.sub intervalIntegrable_const
  have wi2 : IntervalIntegrable (fun t => w t ^ 2) volume a b := by
    simp only [expand]
    exact (hi2.sub (hi.const_mul _)).add intervalIntegrable_const
  have sub_ab : ∀ {c d : ℝ}, c ∈ Icc a b → d ∈ Icc a b → uIcc c d ⊆ uIcc a b := fun hc hd =>
    uIcc_subset_uIcc (by rw [uIcc_of_le hab.le]; exact hc) (by rw [uIcc_of_le hab.le]; exact hd)
  have hint : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume a b → ∀ {c d : ℝ}, c ∈ Icc a b →
      d ∈ Icc a b → IntervalIntegrable g volume c d :=
    fun hg _ _ hc hd => hg.mono_set (sub_ab hc hd)
  have amem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have bmem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  -- the remainder is the integral of `w` from either end
  have rem : ∀ x ∈ Icc a b, f x - (f a + σ * (x - a)) = ∫ t in a..x, w t := by
    intro x hx
    rw [hw, intervalIntegral.integral_sub (hint hi amem hx) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, hf x hx]
    ring
  have total : ∫ t in a..b, w t = 0 := by
    have := rem b bmem
    rw [← this, hσ]
    ring
  have rem' : ∀ x ∈ Icc a b, f x - (f a + σ * (x - a)) = -∫ t in x..b, w t := by
    intro x hx
    have split := intervalIntegral.integral_add_adjacent_intervals (hint wi amem hx)
      (hint wi hx bmem)
    rw [rem x hx]
    linarith
  -- pointwise bound
  set W := ∫ t in a..b, w t ^ 2 with hW
  have point : ∀ x ∈ Icc a b,
      (f x - (f a + σ * (x - a))) ^ 2 * (b - a) ≤ (x - a) * (b - x) * W := by
    intro x hx
    have left := integral_sq_le hx.1 (hint wi amem hx) (hint wi2 amem hx)
    have right := integral_sq_le hx.2 (hint wi hx bmem) (hint wi2 hx bmem)
    rw [← rem x hx] at left
    rw [show (∫ t in x..b, w t) ^ 2 = (-∫ t in x..b, w t) ^ 2 by ring, ← rem' x hx] at right
    have split := intervalIntegral.integral_add_adjacent_intervals (hint wi2 amem hx)
      (hint wi2 hx bmem)
    have l2 := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hx.2)
    have r2 := mul_le_mul_of_nonneg_left right (sub_nonneg.mpr hx.1)
    rw [hW, ← split]
    nlinarith
  refine ⟨?_, ?_⟩
  · have hsq : (fun x => f' x ^ 2) = fun x => w x ^ 2 + (2 * σ) * w x + σ ^ 2 := by
      funext x; rw [hw]; ring
    rw [hsq, intervalIntegral.integral_add (wi2.add (wi.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_add wi2 (wi.const_mul _), intervalIntegral.integral_const_mul,
      total,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have rcont : ContinuousOn (fun x => f x - (f a + σ * (x - a))) (Icc a b) := by
      have prim := intervalIntegral.continuousOn_primitive_interval' wi (left_mem_uIcc (b := b))
      rw [uIcc_of_le hab.le] at prim
      exact prim.congr fun x hx => rem x hx
    have lhs_int : IntervalIntegrable (fun x => (f x - (f a + σ * (x - a))) ^ 2) volume a b :=
      (rcont.pow 2).intervalIntegrable_of_Icc hab.le
    have bound : ∫ x in a..b, (f x - (f a + σ * (x - a))) ^ 2 ≤
        ∫ x in a..b, W / (b - a) * ((x - a) * (b - x)) := by
      apply intervalIntegral.integral_mono_on hab.le lhs_int
        ((by fun_prop : Continuous fun x : ℝ => W / (b - a) * ((x - a) * (b - x))).intervalIntegrable
          _ _)
      intro x hx
      have hp := point x hx
      rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hab)]
      linarith
    rw [intervalIntegral.integral_const_mul, integral_bubble] at bound
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    calc _ ≤ W / (b - a) * ((b - a) ^ 3 / 6) := bound
      _ = (b - a) ^ 2 / 6 * W := by field_simp

/-! ### The global split -/

/-- Stiffness form `‖v'‖² = ∑_e (u_{e+1} - u_e)² / Δ` of the interpolant of `u`. -/
def stiffnessForm (N : ℕ) (L : ℝ) (u : ℕ → ℝ) : ℝ :=
  ∑ e ∈ range N, (u (e + 1) - u e) ^ 2 / width N L

/-- Mass form `‖v‖² = ∑_e Δ (u_e² + u_e u_{e+1} + u_{e+1}²) / 3` of the interpolant of `u`. -/
def massForm (N : ℕ) (L : ℝ) (u : ℕ → ℝ) : ℝ :=
  ∑ e ∈ range N, width N L / 3 * (u e ^ 2 + u e * u (e + 1) + u (e + 1) ^ 2)

/-- Squared defect `∑_e ∫_e (f' - σ_e)²` of the slope against the chord slopes: the squared norm
of the derivative of the remainder `f - v`, element by element. -/
def slopeDefect (N : ℕ) (L : ℝ) (f f' : ℝ → ℝ) : ℝ :=
  ∑ e ∈ range N, ∫ x in node N L e..node N L (e + 1),
    (f' x - (nodal N L f (e + 1) - nodal N L f e) / width N L) ^ 2

private theorem element_subset {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L) {e : ℕ} (he : e < N) :
    uIcc (node N L e) (node N L (e + 1)) ⊆ uIcc 0 L :=
  uIcc_subset_uIcc (by rw [uIcc_of_le hL.le]; exact node_mem hN hL.le (by omega))
    (by rw [uIcc_of_le hL.le]; exact node_mem hN hL.le (by omega))

private theorem node_gap (N : ℕ) (L : ℝ) (e : ℕ) : node N L (e + 1) - node N L e = width N L := by
  rw [node_succ]; ring

private theorem node_lt {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L) (e : ℕ) :
    node N L e < node N L (e + 1) := by
  rw [node_succ]; linarith [width_pos hN hL]

/-- `∫_0^L` as the sum of the element integrals. -/
theorem integral_elements {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 L) :
    ∑ e ∈ range N, ∫ x in node N L e..node N L (e + 1), g x = ∫ x in (0 : ℝ)..L, g x := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g) (a := node N L)
    (n := N) fun e he => hg.mono_set (element_subset hN hL he)
  rwa [node_zero, node_last L hN] at h

/-- **Interpolant split.** For `f x = f 0 + ∫_0^x f'` on `[0, L]` with `f'` square integrable, the
nodal interpolant `v` and the remainder `f - v` satisfy `‖f'‖² = ‖v'‖² + ‖(f - v)'‖²`, the last
written as `slopeDefect`, and `‖f - v‖² ≤ Δ² / 6 ‖(f - v)'‖²`. -/
theorem fe_interpolant_split {N : ℕ} {L : ℝ} {f f' : ℝ → ℝ} (hN : 0 < N) (hL : 0 < L)
    (hf : ∀ x ∈ Icc 0 L, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t)
    (hi : IntervalIntegrable f' volume 0 L)
    (hi2 : IntervalIntegrable (fun t => f' t ^ 2) volume 0 L) :
    (∫ x in (0 : ℝ)..L, f' x ^ 2) = stiffnessForm N L (nodal N L f) + slopeDefect N L f f' ∧
      0 ≤ slopeDefect N L f f' ∧
      ∫ x in (0 : ℝ)..L, (f x - interpolant N L (nodal N L f) x) ^ 2 ≤
        width N L ^ 2 / 6 * slopeDefect N L f f' := by
  have hw := width_pos hN hL
  have sub0 : ∀ {y : ℝ}, y ∈ Icc 0 L → uIcc 0 y ⊆ uIcc 0 L := fun hy =>
    uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hL.le]; exact hy)
  have local_rep : ∀ e < N, ∀ x ∈ Icc (node N L e) (node N L (e + 1)),
      f x = f (node N L e) + ∫ t in node N L e..x, f' t := by
    intro e he x hx
    have hem := node_mem hN hL.le (by omega : e ≤ N)
    have hxm : x ∈ Icc 0 L :=
      ⟨hem.1.trans hx.1, hx.2.trans (node_mem hN hL.le (by omega : e + 1 ≤ N)).2⟩
    rw [hf x hxm, hf _ hem, ← intervalIntegral.integral_interval_sub_left (hi.mono_set (sub0 hxm))
      (hi.mono_set (sub0 hem))]
    ring
  have chord : ∀ e, (nodal N L f (e + 1) - nodal N L f e) / width N L *
      (node N L (e + 1) - node N L e) = f (node N L (e + 1)) - f (node N L e) := by
    intro e
    rw [node_succ]
    simp only [nodal, node_succ]
    field_simp
    ring
  have element := fun e (he : e < N) => element_split (node_lt hN hL e) (local_rep e he)
    (hi.mono_set (element_subset hN hL he)) (hi2.mono_set (element_subset hN hL he)) (chord e)
  have fcont : ContinuousOn f (Icc 0 L) := by
    have prim := intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc (b := L))
    rw [uIcc_of_le hL.le] at prim
    exact (continuousOn_const.add prim).congr fun x hx => hf x hx
  have rint :
      IntervalIntegrable (fun x => (f x - interpolant N L (nodal N L f) x) ^ 2) volume 0 L :=
    ((fcont.sub (continuous_interpolant N L _).continuousOn).pow 2).intervalIntegrable_of_Icc hL.le
  refine ⟨?_, ?_, ?_⟩
  · rw [← integral_elements hN hL hi2, stiffnessForm, slopeDefect, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(element e (mem_range.mp he)).1, node_gap]
    field_simp
  · exact Finset.sum_nonneg fun e _ => intervalIntegral.integral_nonneg (node_lt hN hL e).le
      fun _ _ => sq_nonneg _
  · rw [← integral_elements hN hL rint, slopeDefect, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have he' := mem_range.mp he
    have same : ∀ x ∈ uIcc (node N L e) (node N L (e + 1)),
        (f x - interpolant N L (nodal N L f) x) ^ 2 =
          (f x - (f (node N L e) + (nodal N L f (e + 1) - nodal N L f e) / width N L *
            (x - node N L e))) ^ 2 := by
      intro x hx
      rw [uIcc_of_le (node_lt hN hL e).le] at hx
      rw [interpolant_element hN hL _ he' hx]
      rfl
    rw [intervalIntegral.integral_congr same]
    have bound := (element e he').2
    rwa [node_gap] at bound

/-- The interpolant's squared norm is the mass form. -/
theorem mass_interpolant {N : ℕ} {L : ℝ} (hN : 0 < N) (hL : 0 < L) (u : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..L, interpolant N L u x ^ 2 = massForm N L u := by
  rw [← integral_elements hN hL (((continuous_interpolant N L u).pow 2).intervalIntegrable _ _),
    massForm]
  refine Finset.sum_congr rfl fun e he => ?_
  have same : ∀ x ∈ uIcc (node N L e) (node N L (e + 1)), interpolant N L u x ^ 2 =
      (u e + (u (e + 1) - u e) / width N L * (x - node N L e)) ^ 2 := by
    intro x hx
    rw [uIcc_of_le (node_lt hN hL e).le] at hx
    rw [interpolant_element hN hL u (mem_range.mp he) hx]
  rw [intervalIntegral.integral_congr same, node_succ,
    integral_chord_sq _ _ _ _ (width_pos hN hL).ne']

/-- The interpolant of a constant is that constant: its mass form is `L c²`. -/
theorem massForm_const {N : ℕ} {L : ℝ} (hN : 0 < N) (c : ℝ) :
    massForm N L (fun _ => c) = L * c ^ 2 := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [massForm, Finset.sum_const, card_range, nsmul_eq_mul, width]
  field_simp
  ring

end

end Navier.Semantics.DriftRelaxation
