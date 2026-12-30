import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffFirst

/-! # Sign and derivatives of the charge slope test

When radius r is the parameter, the curve of angular zeros runs in the
direction (By,−Bx) with positive speed factor c. Differentiating the
horizontal field equation gives T² Q′ = −c r G for T the horizontal
displacement from the pole. Thus the maximum test Q′ < 0 is exactly G > 0.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffSlope

open Filter Topology RidgeBoxTest RidgeBoxValid RidgeDiff RidgeDiffFirst

set_option autoImplicit false
noncomputable section

/-- Radius, angular stationarity and the horizontal component of equilibrium. -/
structure Equations (P : Fin 6 → Site ℝ) (x y Q : ℝ → ℝ) (r : ℝ) : Prop where
  rad : (x r - (P 2).a) ^ 2 + ((P 2).c - y r) ^ 2 = r ^ 2
  ang : (rows reals P (x r) (y r)).B = 0
  force : (rows reals P (x r) (y r)).F * r ^ 3 + Q r * (x r - (P 2).a) = 0

/-- A sign test for the charge derivative and two derivatives in a common
positive speed scale. -/
structure Motion (g j k Q : ℝ → ℝ) (r : ℝ) : Prop where
  sign : deriv Q r < 0 ↔ 0 < g r
  speed : ∃ c, 0 < c ∧ HasDerivAt g (c * j r) r ∧ HasDerivAt j (c * k r) r

private theorem velocity {T S A B r u v : ℝ} (hr : 0 < r) (pos : 0 < T * B + S * A)
    (rad : T * u - S * v = r) (ang : u * A + v * B = 0) :
    ∃ c, 0 < c ∧ u = c * B ∧ v = c * -A ∧ c * (T * B + S * A) = r := by
  refine ⟨r / (T * B + S * A), div_pos hr pos, ?_, ?_, div_mul_cancel₀ _ pos.ne'⟩
  · field_simp
    linear_combination B * rad + S * ang
  field_simp
  linear_combination -A * rad + T * ang

private theorem slope {T S A B F u v Q d r c : ℝ} (hr : 0 < r)
    (hp : 0 < T) (hc : 0 < c) (rad : T ^ 2 + S ^ 2 = r ^ 2)
    (dir : c * (T * B + S * A) = r) (old : F * r ^ 3 + Q * T = 0)
    (eq : (c * B * u + c * -A * v) * r ^ 3 + F * (3 * r ^ 2) +
      (d * T + Q * (c * B)) = 0) :
    d < 0 ↔ 0 < T * (T * T + S * S) * (B * u - A * v) +
      F * (triple T * (T * B + S * A) - (T * T + S * S) * B) := by
  have h : d * T ^ 2 = -(c * r) * (T * (T * T + S * S) * (B * u - A * v) +
      F * (triple T * (T * B + S * A) - (T * T + S * S) * B)) := by
    rw [← sq T, ← sq S, rad, triple]
    linear_combination T * eq - c * B * old + 3 * r * T * F * dir
  rw [← mul_lt_mul_iff_left₀ (sq_pos_of_pos hp), zero_mul, h, neg_mul, neg_lt_zero]
  exact (mul_pos_iff_of_pos_left (mul_pos hc hr))

variable {P : Fin 6 → Site ℝ} {x y Q : ℝ → ℝ} {r : ℝ}

theorem motion (hr : 0 < r) (hp : 0 < x r - (P 2).a)
    (ok : ∀ i, 0 < radius (x r) (y r) (P i)) (est : Bounds P (x r) (y r))
    (hx : DifferentiableAt ℝ x r) (hy : DifferentiableAt ℝ y r)
    (hq : DifferentiableAt ℝ Q r) (eq : ∀ᶠ t in 𝓝 r, Equations P x y Q t) :
    Motion (fun z => G reals P (x z) (y z)) (fun z => DG reals P (x z) (y z))
      (fun z => DDG reals P (x z) (y z)) Q r := by
  let T := x r - (P 2).a
  let S := (P 2).c - y r
  let j := rows reals P (x r) (y r)
  have dx := hx.hasDerivAt
  have dy := hy.hasDerivAt
  have dt := dx.sub_const (P 2).a
  have ds := dy.const_sub (P 2).c
  have rad : T * deriv x r - S * deriv y r = r := by
    have h := ((dt.fun_pow 2).fun_add (ds.fun_pow 2)).unique
      (((hasDerivAt_id' r).fun_pow 2).congr_of_eventuallyEq (eq.mono fun _ h => h.rad))
    norm_num at h
    dsimp only [T, S]
    linarith
  obtain ⟨hB, hF⟩ := path ok dx dy
  have ang := hB.unique ((hasDerivAt_const r 0).congr_of_eventuallyEq (eq.mono fun _ h => h.ang))
  have pos : 0 < T * j.By + S * j.Bx := by rw [add_comm]; exact est.angular
  obtain ⟨c, hc, ux, uy, dir⟩ := velocity hr pos rad ang
  have xx : HasDerivAt x (c * X reals P (x r) (y r)) r := ux ▸ dx
  have yy : HasDerivAt y (c * Y reals P (x r) (y r)) r := uy ▸ dy
  refine ⟨?_, c, hc, RidgeDiffPath.along ok xx yy⟩
  have diff := ((hF.fun_mul ((hasDerivAt_id' r).fun_pow 3)).fun_add
    (hq.hasDerivAt.fun_mul dt)).unique
      ((hasDerivAt_const r 0).congr_of_eventuallyEq (eq.mono fun _ h => h.force))
  rw [ux, uy] at diff
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, mul_one] at diff
  exact slope hr hp hc eq.self_of_nhds.rad dir eq.self_of_nhds.force diff

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeDiffSlope
