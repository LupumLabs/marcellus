import Max.Remeshing.RemeshingProjectionConeOrder

/-! # A length-free bound from step displacement and step loss

Let `A k` be linear maps on one real inner product space `E`, `T = mapProduct A n` the
composition of the first `n` of them, the latest on the left, and `h k` step sizes. If `0 < κ` and,
for every `k < n`, `0 ≤ h k`, `‖A k y - y‖ ≤ L * h k * ‖y‖` and
`‖A k y‖ ^ 2 ≤ (1 - κ * h k) * ‖y‖ ^ 2` for every `y`, then `loss_balance` gives
`‖x - T x‖ ≤ 2 * L / κ * (‖x‖ - ‖T x‖)` for every `x`, and `loss_balance_read` gives
`⟪g, x - T x⟫_ℝ ^ 2 ≤ (2 * L / κ) ^ 2 * ‖g‖ ^ 2 * (‖x‖ ^ 2 - ‖T x‖ ^ 2)` for every read `g`.
Neither bound depends on `n`, and no bound `κ * h k ≤ 1` is assumed. One step gives
`‖y - A y‖ ≤ 2 * L / κ * (‖y‖ - ‖A y‖)` (`step_balance`), and the steps telescope.
`mapProduct_norm_le` gives `‖T x‖ ≤ ‖x‖` from `0 ≤ κ`, `0 ≤ h k` and the loss hypothesis.

Each hypothesis is pinned by a fixture on `ℝ` with one step, `A 0 y = c * y` (`scale c`), and
`h 0 = 1` unless stated. `displacement_needed`: `c = -3/5`, `L = 1`, `κ = 16/25`; the loss
hypothesis holds, the displacement hypothesis fails, and the conclusion fails at `x = 1`.
`drop_needed`: `c = -1`, `L = 2`, `κ = 1`; the displacement hypothesis holds, the loss hypothesis
fails, and the conclusion fails at `x = 1`. `size_needed`: `c = 1/2`, `h 0 = -1`, `L = -1`,
`κ = 1`; the displacement and loss hypotheses hold, `0 ≤ h 0` fails, and the conclusion fails
at `x = 1`. `kappa_needed`: `c = 1/2`, `L = 1/2`, `κ = 0`, where `2 * L / κ = 0` in Lean; all
other hypotheses hold, and the conclusion fails at `x = 1`.

`constant_one_not_implied`: `c = -1/2`, `L = 3/2`, `κ = 3/4`; all hypotheses hold, and at
`x = 1` the read `g = 3/2` has `‖g‖ ^ 2 * (‖x‖ ^ 2 - ‖T x‖ ^ 2) = 27/16` and
`⟪g, x - T x⟫_ℝ ^ 2 = 81/16`. So `loss_balance_read` applies there with `(2 * L / κ) ^ 2 = 16`,
while the bound with constant one fails.
-/

namespace Max.RemeshingProjectionLossBalance

open RemeshingProjectionConeOrder
open scoped InnerProductSpace

set_option autoImplicit false

section Balance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `0 < κ`, `0 ≤ h`, `‖A y - y‖ ≤ L * h * ‖y‖` and `‖A y‖ ^ 2 ≤ (1 - κ * h) * ‖y‖ ^ 2` for
every `y`, then `‖y - A y‖ ≤ 2 * L / κ * (‖y‖ - ‖A y‖)` for every `y`. -/
theorem step_balance (A : Module.End ℝ E) (h L κ : ℝ) (kappa : 0 < κ) (size : 0 ≤ h)
    (displacement : ∀ y, ‖A y - y‖ ≤ L * h * ‖y‖)
    (drop : ∀ y, ‖A y‖ ^ 2 ≤ (1 - κ * h) * ‖y‖ ^ 2) (y : E) :
    ‖y - A y‖ ≤ 2 * L / κ * (‖y‖ - ‖A y‖) := by
  have d : ‖y - A y‖ ≤ L * h * ‖y‖ := by rw [norm_sub_rev]; exact displacement y
  have q := drop y
  have tri := norm_sub_norm_le y (A y)
  have tri' := norm_sub_norm_le (A y) y
  rw [norm_sub_rev (A y) y] at tri'
  have ha := norm_nonneg y
  have hb := norm_nonneg (A y)
  have hd := norm_nonneg (y - A y)
  suffices key : κ * ‖y - A y‖ ≤ 2 * L * (‖y‖ - ‖A y‖) by
    rw [div_mul_eq_mul_div, le_div_iff₀ kappa]
    linarith
  rcases size.eq_or_lt with h0 | hpos
  · rw [← h0] at d
    have zero : ‖y - A y‖ = 0 := le_antisymm (by simpa using d) hd
    have same : ‖y‖ = ‖A y‖ := by linarith
    rw [zero, same]
    simp
  · rcases ha.eq_or_lt with a0 | apos
    · rw [← a0] at d q
      have zero : ‖y - A y‖ = 0 := le_antisymm (by simpa using d) hd
      have image : ‖A y‖ = 0 := by nlinarith
      rw [zero, image, ← a0]
      simp
    · have L0 : 0 ≤ L := by
        rcases le_or_gt 0 L with hL | hL
        · exact hL
        · have : L * h * ‖y‖ < 0 := by
            have hy := mul_pos hpos apos
            nlinarith
          linarith
      have c0 : 0 ≤ 1 - κ * h / 2 := by
        nlinarith [mul_pos apos apos, sq_nonneg ‖A y‖]
      have hb' : ‖A y‖ ≤ (1 - κ * h / 2) * ‖y‖ := by
        have : ‖A y‖ ^ 2 ≤ ((1 - κ * h / 2) * ‖y‖) ^ 2 := by
          nlinarith [sq_nonneg (κ * h * ‖y‖)]
        exact (sq_le_sq₀ hb (mul_nonneg c0 ha)).mp this
      have gap : 0 ≤ ‖y‖ - ‖A y‖ - κ * h * ‖y‖ / 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left d kappa.le, mul_nonneg L0 gap]

/-- If `0 < κ` and, for every `k < n`, `0 ≤ h k`, `‖A k y - y‖ ≤ L * h k * ‖y‖` and
`‖A k y‖ ^ 2 ≤ (1 - κ * h k) * ‖y‖ ^ 2` for every `y`, then
`‖x - mapProduct A n x‖ ≤ 2 * L / κ * (‖x‖ - ‖mapProduct A n x‖)` for every `x`. -/
theorem loss_balance (A : ℕ → Module.End ℝ E) (h : ℕ → ℝ) (L κ : ℝ) (kappa : 0 < κ) :
    ∀ (n : ℕ), (∀ k < n, 0 ≤ h k) → (∀ k < n, ∀ y, ‖A k y - y‖ ≤ L * h k * ‖y‖) →
      (∀ k < n, ∀ y, ‖A k y‖ ^ 2 ≤ (1 - κ * h k) * ‖y‖ ^ 2) → ∀ x : E,
        ‖x - mapProduct A n x‖ ≤ 2 * L / κ * (‖x‖ - ‖mapProduct A n x‖) := by
  intro n
  induction n with
  | zero => intro _ _ _ x; simp [mapProduct]
  | succ n ih =>
    intro size displacement drop x
    have before := ih (fun k hk => size k (by omega)) (fun k hk => displacement k (by omega))
      (fun k hk => drop k (by omega)) x
    have last := step_balance (A n) (h n) L κ kappa (size n (by omega))
      (displacement n (by omega)) (drop n (by omega)) (mapProduct A n x)
    have e : mapProduct A (n + 1) x = A n (mapProduct A n x) := rfl
    rw [e]
    calc ‖x - A n (mapProduct A n x)‖
        ≤ ‖x - mapProduct A n x‖ + ‖mapProduct A n x - A n (mapProduct A n x)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * L / κ * (‖x‖ - ‖mapProduct A n x‖) +
          2 * L / κ * (‖mapProduct A n x‖ - ‖A n (mapProduct A n x)‖) := add_le_add before last
      _ = 2 * L / κ * (‖x‖ - ‖A n (mapProduct A n x)‖) := by ring

/-- If `0 ≤ κ` and, for every `k < n`, `0 ≤ h k` and `‖A k y‖ ^ 2 ≤ (1 - κ * h k) * ‖y‖ ^ 2`
for every `y`, then `‖mapProduct A n x‖ ≤ ‖x‖` for every `x`. -/
theorem mapProduct_norm_le (A : ℕ → Module.End ℝ E) (h : ℕ → ℝ) (κ : ℝ) (kappa : 0 ≤ κ) :
    ∀ (n : ℕ), (∀ k < n, 0 ≤ h k) → (∀ k < n, ∀ y, ‖A k y‖ ^ 2 ≤ (1 - κ * h k) * ‖y‖ ^ 2) →
      ∀ x : E, ‖mapProduct A n x‖ ≤ ‖x‖ := by
  intro n
  induction n with
  | zero => intro _ _ x; simp [mapProduct]
  | succ n ih =>
    intro size drop x
    have before := ih (fun k hk => size k (by omega)) (fun k hk => drop k (by omega)) x
    have q := drop n (by omega) (mapProduct A n x)
    have s := size n (by omega)
    have e : mapProduct A (n + 1) x = A n (mapProduct A n x) := rfl
    rw [e]
    have sq : ‖A n (mapProduct A n x)‖ ^ 2 ≤ ‖mapProduct A n x‖ ^ 2 := by
      nlinarith [mul_nonneg kappa s, sq_nonneg ‖mapProduct A n x‖]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp sq).trans before

/-- Under the hypotheses of `loss_balance`, every read `g` and every `x` satisfy
`⟪g, x - mapProduct A n x⟫_ℝ ^ 2 ≤ (2 * L / κ) ^ 2 * ‖g‖ ^ 2 *
(‖x‖ ^ 2 - ‖mapProduct A n x‖ ^ 2)`. -/
theorem loss_balance_read (A : ℕ → Module.End ℝ E) (h : ℕ → ℝ) (L κ : ℝ) (n : ℕ)
    (kappa : 0 < κ) (size : ∀ k < n, 0 ≤ h k)
    (displacement : ∀ k < n, ∀ y, ‖A k y - y‖ ≤ L * h k * ‖y‖)
    (drop : ∀ k < n, ∀ y, ‖A k y‖ ^ 2 ≤ (1 - κ * h k) * ‖y‖ ^ 2) (g x : E) :
    ⟪g, x - mapProduct A n x⟫_ℝ ^ 2 ≤
      (2 * L / κ) ^ 2 * ‖g‖ ^ 2 * (‖x‖ ^ 2 - ‖mapProduct A n x‖ ^ 2) := by
  have bound := loss_balance A h L κ kappa n size displacement drop x
  have shrink := mapProduct_norm_le A h κ kappa.le n size drop x
  have cs := abs_real_inner_le_norm g (x - mapProduct A n x)
  set D := ‖x - mapProduct A n x‖
  set a := ‖x‖
  set b := ‖mapProduct A n x‖
  set c := 2 * L / κ
  have hD : 0 ≤ D := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hg := norm_nonneg g
  have read : ⟪g, x - mapProduct A n x⟫_ℝ ^ 2 ≤ ‖g‖ ^ 2 * D ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) cs 2
  have disp : D ^ 2 ≤ c ^ 2 * (a - b) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hD bound 2
  have energy : (a - b) ^ 2 ≤ a ^ 2 - b ^ 2 := by nlinarith
  calc ⟪g, x - mapProduct A n x⟫_ℝ ^ 2 ≤ ‖g‖ ^ 2 * D ^ 2 := read
    _ ≤ ‖g‖ ^ 2 * (c ^ 2 * (a ^ 2 - b ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact disp.trans (mul_le_mul_of_nonneg_left energy (sq_nonneg _))
    _ = c ^ 2 * ‖g‖ ^ 2 * (a ^ 2 - b ^ 2) := by ring

end Balance

section Controls

/-- Multiplication by `c` on `ℝ`. -/
noncomputable def scale (c : ℝ) : Module.End ℝ ℝ := c • LinearMap.id

theorem scale_apply (c y : ℝ) : scale c y = c * y := by
  simp [scale]

private theorem one_step (c x : ℝ) : mapProduct (fun _ => scale c) 1 x = c * x := by
  change scale c ((1 : Module.End ℝ ℝ) x) = c * x
  rw [Module.End.one_apply, scale_apply]

/-- One step `A 0 y = -3/5 * y`, `h 0 = 1`, `L = 1`, `κ = 16/25`: the loss hypothesis of
`loss_balance` holds, its displacement hypothesis fails, and its conclusion fails at `x = 1`. -/
theorem displacement_needed :
    (∀ k < 1, 0 ≤ (fun _ : ℕ => (1 : ℝ)) k) ∧
      (∀ k < 1, ∀ y : ℝ, ‖(fun _ => scale (-3 / 5)) k y‖ ^ 2 ≤
        (1 - 16 / 25 * (fun _ : ℕ => (1 : ℝ)) k) * ‖y‖ ^ 2) ∧
      ¬ (∀ k < 1, ∀ y : ℝ, ‖(fun _ => scale (-3 / 5)) k y - y‖ ≤
        1 * (fun _ : ℕ => (1 : ℝ)) k * ‖y‖) ∧
      ¬ (‖(1 : ℝ) - mapProduct (fun _ => scale (-3 / 5)) 1 1‖ ≤
        2 * 1 / (16 / 25) * (‖(1 : ℝ)‖ - ‖mapProduct (fun _ => scale (-3 / 5)) 1 1‖)) := by
  refine ⟨fun _ _ => zero_le_one, fun _ _ y => ?_, fun hyp => ?_, ?_⟩
  · simp only [scale_apply, Real.norm_eq_abs, sq_abs, mul_pow]
    norm_num
  · have := hyp 0 (by norm_num) 1
    simp only [scale_apply, Real.norm_eq_abs] at this
    norm_num at this
  · rw [one_step]
    norm_num

/-- One step `A 0 y = y / 2`, `h 0 = 1`, `L = 1/2`, `κ = 0`, where `2 * L / κ = 0`: the size,
displacement and loss hypotheses of `loss_balance` hold, and its conclusion fails at `x = 1`. -/
theorem kappa_needed :
    (∀ k < 1, 0 ≤ (fun _ : ℕ => (1 : ℝ)) k) ∧
      (∀ k < 1, ∀ y : ℝ, ‖(fun _ => scale (1 / 2)) k y - y‖ ≤
        1 / 2 * (fun _ : ℕ => (1 : ℝ)) k * ‖y‖) ∧
      (∀ k < 1, ∀ y : ℝ, ‖(fun _ => scale (1 / 2)) k y‖ ^ 2 ≤
        (1 - 0 * (fun _ : ℕ => (1 : ℝ)) k) * ‖y‖ ^ 2) ∧
      ¬ (‖(1 : ℝ) - mapProduct (fun _ => scale (1 / 2)) 1 1‖ ≤
        2 * (1 / 2) / 0 * (‖(1 : ℝ)‖ - ‖mapProduct (fun _ => scale (1 / 2)) 1 1‖)) := by
  refine ⟨fun _ _ => zero_le_one, fun _ _ y => ?_, fun _ _ y => ?_, ?_⟩
  · simp only [scale_apply, Real.norm_eq_abs]
    rw [show 1 / 2 * y - y = -(1 / 2) * y by ring, abs_mul]
    norm_num
  · simp only [scale_apply, Real.norm_eq_abs, sq_abs, mul_pow]
    nlinarith [sq_nonneg y]
  · rw [one_step]
    norm_num

/-- One step `A 0 y = -y`, `h 0 = 1`, `L = 2`, `κ = 1`: the displacement hypothesis of
`loss_balance` holds, its loss hypothesis fails, and its conclusion fails at `x = 1`. -/
theorem drop_needed :
    (∀ k < 1, 0 ≤ (fun _ : ℕ => (1 : ℝ)) k) ∧
      (∀ k < 1, ∀ y : ℝ, ‖(fun _ => scale (-1)) k y - y‖ ≤
        2 * (fun _ : ℕ => (1 : ℝ)) k * ‖y‖) ∧
      ¬ (∀ k < 1, ∀ y : ℝ, ‖(fun _ => scale (-1)) k y‖ ^ 2 ≤
        (1 - 1 * (fun _ : ℕ => (1 : ℝ)) k) * ‖y‖ ^ 2) ∧
      ¬ (‖(1 : ℝ) - mapProduct (fun _ => scale (-1)) 1 1‖ ≤
        2 * 2 / 1 * (‖(1 : ℝ)‖ - ‖mapProduct (fun _ => scale (-1)) 1 1‖)) := by
  refine ⟨fun _ _ => zero_le_one, fun _ _ y => ?_, fun hyp => ?_, ?_⟩
  · simp only [scale_apply, Real.norm_eq_abs]
    rw [show -1 * y - y = -2 * y by ring, abs_mul]
    norm_num
  · have := hyp 0 (by norm_num) 1
    simp only [scale_apply, Real.norm_eq_abs] at this
    norm_num at this
  · rw [one_step]
    norm_num

/-- One step `A 0 y = y / 2`, `h 0 = -1`, `L = -1`, `κ = 1`: the displacement and loss
hypotheses of `loss_balance` hold, `0 ≤ h 0` fails, and its conclusion fails at `x = 1`. -/
theorem size_needed :
    ¬ (∀ k < 1, 0 ≤ (fun _ : ℕ => (-1 : ℝ)) k) ∧
      (∀ k < 1, ∀ y : ℝ, ‖(fun _ => scale (1 / 2)) k y - y‖ ≤
        -1 * (fun _ : ℕ => (-1 : ℝ)) k * ‖y‖) ∧
      (∀ k < 1, ∀ y : ℝ, ‖(fun _ => scale (1 / 2)) k y‖ ^ 2 ≤
        (1 - 1 * (fun _ : ℕ => (-1 : ℝ)) k) * ‖y‖ ^ 2) ∧
      ¬ (‖(1 : ℝ) - mapProduct (fun _ => scale (1 / 2)) 1 1‖ ≤
        2 * -1 / 1 * (‖(1 : ℝ)‖ - ‖mapProduct (fun _ => scale (1 / 2)) 1 1‖)) := by
  refine ⟨fun hyp => ?_, fun _ _ y => ?_, fun _ _ y => ?_, ?_⟩
  · have := hyp 0 (by norm_num)
    norm_num at this
  · simp only [scale_apply, Real.norm_eq_abs]
    rw [show 1 / 2 * y - y = -(1 / 2) * y by ring, abs_mul]
    nlinarith [abs_nonneg y]
  · simp only [scale_apply, Real.norm_eq_abs, sq_abs, mul_pow]
    nlinarith [sq_nonneg y]
  · rw [one_step]
    norm_num

/-- One step `A 0 y = -y / 2`, `h 0 = 1`, `L = 3/2`, `κ = 3/4`: every hypothesis of
`loss_balance` holds, and the read `g = 3/2` at `x = 1` has
`‖g‖ ^ 2 * (‖x‖ ^ 2 - ‖T x‖ ^ 2) < ⟪g, x - T x⟫_ℝ ^ 2` for `T = mapProduct A 1`, with values
`27/16` and `81/16`. -/
theorem constant_one_not_implied :
    (∀ k < 1, 0 ≤ (fun _ : ℕ => (1 : ℝ)) k) ∧
      (∀ k < 1, ∀ y : ℝ, ‖(fun _ => scale (-1 / 2)) k y - y‖ ≤
        3 / 2 * (fun _ : ℕ => (1 : ℝ)) k * ‖y‖) ∧
      (∀ k < 1, ∀ y : ℝ, ‖(fun _ => scale (-1 / 2)) k y‖ ^ 2 ≤
        (1 - 3 / 4 * (fun _ : ℕ => (1 : ℝ)) k) * ‖y‖ ^ 2) ∧
      ‖(3 / 2 : ℝ)‖ ^ 2 * (‖(1 : ℝ)‖ ^ 2 - ‖mapProduct (fun _ => scale (-1 / 2)) 1 1‖ ^ 2) =
        27 / 16 ∧
      ⟪(3 / 2 : ℝ), 1 - mapProduct (fun _ => scale (-1 / 2)) 1 1⟫_ℝ ^ 2 = 81 / 16 := by
  refine ⟨fun _ _ => zero_le_one, fun _ _ y => ?_, fun _ _ y => ?_, ?_, ?_⟩
  · simp only [scale_apply, Real.norm_eq_abs]
    rw [show -1 / 2 * y - y = -(3 / 2) * y by ring, abs_mul]
    norm_num
  · simp only [scale_apply, Real.norm_eq_abs, sq_abs, mul_pow]
    norm_num
  · rw [one_step, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num
  · rw [one_step, Real.inner_apply]
    norm_num

end Controls

end Max.RemeshingProjectionLossBalance

/-- info: 'Max.RemeshingProjectionLossBalance.loss_balance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionLossBalance.loss_balance

/-- info: 'Max.RemeshingProjectionLossBalance.loss_balance_read' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionLossBalance.loss_balance_read

/-- info: 'Max.RemeshingProjectionLossBalance.constant_one_not_implied' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionLossBalance.constant_one_not_implied
