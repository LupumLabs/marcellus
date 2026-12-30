import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Orient

/-!
# The triangle of three like charges: the tangent of the frontier curve in the frame

Three sites s of space with copy p in the complex plane (`Disc.copy`). For a parameter y and
a real ψ let mⱼₖ = `Triangle.moment s y ψ j k`, a₁ = 6m₁₂ − m₃₀, b₁ = 5m₂₁ − 2m₀₃,
a₂ = 6m₂₁ − 4m₀₃ and b₂ = 2m₃₀ − 8m₁₂; `Triangle.delta s y ψ` is Δ = b₁a₂ − a₁b₂. Write x ψ
for the point of parameter ψ of the frontier curve (`Disc.curve p (1/3) ψ`), t for its
velocity at ψ, Π for the power of x ψ (`Triangle.power`) and v = √Π e^{iψ/2}.

* `Triangle.lift_add`, `Triangle.lift_smul`: `Triangle.lift s` is additive and commutes with
  real multiples. No hypothesis on the sites.
* `Triangle.kernel_hasDerivAt`: the kernel (`Triangle.kernel s`) has the derivative
  −(1/2) `Triangle.lift s` (e^{iψ/2}) at ψ. No hypothesis on the sites.

In the results below the sites are not on one line, and the moments and Δ are taken at
y = x ψ.

* `Triangle.delta_pos`: Δ is positive.
* `Triangle.tangent`: the displacement of t (`Triangle.shift`) is
  v (a₂/(3Δ) + i (m₃₀ − 6m₁₂)/(3Δ)).
* `Triangle.tangent_cusp`: if a₂ = 0, then b₂ ≠ 0 and t is √Π/(3b₂) times the kernel at ψ.

Proofs. `delta_pos` is `Triangle.orient_pos` at x ψ (`Triangle.curve_inside`,
`Triangle.map_curve`). The kernel at ψ is `lift s` at i e^{iψ/2}, `lift s` is real linear, and
ψ ↦ i e^{iψ/2} has the derivative −e^{iψ/2}/2. For `tangent` write the displacement of t as
v (d₁ + i d₂) with real d₁ and d₂. The derivative of the map to the disc takes t to i e^{iψ}/3
(`Disc.curve_deriv`), and by `Triangle.linear_frame` to e^{iψ} ((a₁ + i b₁) d₁ + (a₂ + i b₂) d₂).
So a₁d₁ + a₂d₂ = 0 and b₁d₁ + b₂d₂ = 1/3, hence Δ d₁ = a₂/3 and Δ d₂ = −a₁/3. For
`tangent_cusp`, a₂ = 0 gives Δ = −a₁b₂ > 0, so b₂ ≠ 0 and −a₁/(3Δ) = 1/(3b₂). Then t and
√Π/(3b₂) times the kernel both have the displacement (√Π/(3b₂)) i e^{iψ/2}
(`Triangle.shift_kernel`), and a vector with displacement zero is zero
(`Triangle.shift_eq_zero`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space}

/-- The number Δ = (5m₂₁ − 2m₀₃)(6m₂₁ − 4m₀₃) − (6m₁₂ − m₃₀)(2m₃₀ − 8m₁₂), with
mⱼₖ = `moment s x ψ j k`. -/
def delta (s : Fin 3 → Space) (x : ℝ × ℝ) (ψ : ℝ) : ℝ :=
  (5 * moment s x ψ 2 1 - 2 * moment s x ψ 0 3) *
      (6 * moment s x ψ 2 1 - 4 * moment s x ψ 0 3) -
    (6 * moment s x ψ 1 2 - moment s x ψ 3 0) * (2 * moment s x ψ 3 0 - 8 * moment s x ψ 1 2)

/-- For sites not on one line, Δ at the point of parameter ψ of the frontier curve is
positive. -/
theorem delta_pos (line : ¬Collinear ℝ (Set.range s)) (ψ : ℝ) :
    0 < delta s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ :=
  orient_pos line (curve_inside line ψ) (map_curve line ψ)

/-- `lift s` is additive. -/
theorem lift_add (s : Fin 3 → Space) (z w : ℂ) : lift s (z + w) = lift s z + lift s w := by
  simp only [lift, Complex.add_re, Complex.add_im, Prod.mk_add_mk]
  congr 1 <;> ring

/-- `lift s` commutes with real multiples. -/
theorem lift_smul (s : Fin 3 → Space) (t : ℝ) (z : ℂ) : lift s (t • z) = t • lift s z := by
  simp only [lift, Complex.smul_re, Complex.smul_im, Prod.smul_mk, smul_eq_mul]
  congr 1 <;> ring

/-- `lift s` as a continuous real linear map. -/
private def liftL (s : Fin 3 → Space) : ℂ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := lift s
      map_add' := lift_add s
      map_smul' := lift_smul s }

/-- The map ψ ↦ `kernel s ψ` has at ψ the derivative −(1/2) `lift s` (e^{iψ/2}). No hypothesis
on the sites. -/
theorem kernel_hasDerivAt (s : Fin 3 → Space) (ψ : ℝ) :
    HasDerivAt (kernel s)
      (-(1 / 2 : ℝ) • lift s (Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I))) ψ := by
  have hg : HasDerivAt (fun t : ℝ => Complex.I * Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I))
      ((-(1 / 2 : ℝ)) • Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I)) ψ := by
    have k := (((hasDerivAt_id' ψ).div_const 2).ofReal_comp.mul_const Complex.I).cexp.const_mul
      Complex.I
    refine k.congr_deriv ?_
    rw [Complex.real_smul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have k := (liftL s).hasFDerivAt.comp_hasDerivAt ψ hg
  rw [map_smul] at k
  exact k

/-- For sites not on one line, the displacement of the velocity of the frontier curve at ψ is
√Π e^{iψ/2} ((6m₂₁ − 4m₀₃)/(3Δ) + i (m₃₀ − 6m₁₂)/(3Δ)), with Π the power, mⱼₖ the moments and
Δ = `delta` at the point of parameter ψ. -/
theorem tangent (line : ¬Collinear ℝ (Set.range s)) (ψ : ℝ) :
    shift s (deriv (Disc.curve (Disc.copy s) (1 / 3)) ψ) =
      (Real.sqrt (power s (Disc.curve (Disc.copy s) (1 / 3) ψ)) : ℂ) *
        Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) *
        ((((6 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 2 1 -
            4 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 0 3) /
            (3 * delta s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ) : ℝ) : ℂ) +
          (((moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 3 0 -
            6 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 1 2) /
            (3 * delta s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ) : ℝ) : ℂ) * Complex.I) := by
  have hx := curve_inside line ψ
  have hΞ := map_curve line ψ
  have hd := Disc.curve_deriv (Disc.area_copy line) (ρ := 1 / 3) (by norm_num) (by norm_num) ψ
  have D := delta_pos line ψ
  generalize deriv (Disc.curve (Disc.copy s) (1 / 3)) ψ = t at hd ⊢
  generalize Disc.curve (Disc.copy s) (1 / 3) ψ = x at hx hΞ hd D ⊢
  have hQ := power_pos_of_pos line hx
  obtain ⟨v, hv⟩ : ∃ v : ℂ,
      v = (Real.sqrt (power s x) : ℂ) * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  have v0 : v ≠ 0 := by
    rw [hv]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hQ).ne')
      (Complex.exp_ne_zero _)
  rw [← hv]
  -- Write the displacement of t as v d.
  obtain ⟨d, hdv⟩ : ∃ d, shift s t = v * d := ⟨shift s t / v, (mul_div_cancel₀ _ v0).symm⟩
  have L := linear_frame line hx hΞ (a := t) (d₁ := d.re) (d₂ := d.im)
    (by rw [hdv, hv, Complex.re_add_im])
  rw [hd] at L
  have E0 := Complex.exp_ne_zero (ψ * Complex.I)
  unfold delta at D ⊢
  rw [hdv]
  generalize moment s x ψ 3 0 = m30 at L D ⊢
  generalize moment s x ψ 2 1 = m21 at L D ⊢
  generalize moment s x ψ 1 2 = m12 at L D ⊢
  generalize moment s x ψ 0 3 = m03 at L D ⊢
  generalize Complex.exp (ψ * Complex.I) = E at L E0
  -- (a₁ + i b₁) d₁ + (a₂ + i b₂) d₂ = i/3.
  have L' : ((1 / 3 : ℝ) : ℂ) * Complex.I =
      (((6 * m12 - m30 : ℝ) : ℂ) + ((5 * m21 - 2 * m03 : ℝ) : ℂ) * Complex.I) * d.re +
        (((6 * m21 - 4 * m03 : ℝ) : ℂ) + ((2 * m30 - 8 * m12 : ℝ) : ℂ) * Complex.I) * d.im := by
    apply mul_left_cancel₀ E0
    linear_combination L
  have h1 := congrArg Complex.re L'
  have h2 := congrArg Complex.im L'
  simp at h1 h2
  have e1 : d.re = (6 * m21 - 4 * m03) /
      (3 * ((5 * m21 - 2 * m03) * (6 * m21 - 4 * m03) -
        (6 * m12 - m30) * (2 * m30 - 8 * m12))) := by
    rw [eq_div_iff (mul_pos (by norm_num) D).ne']
    linear_combination (3 * (2 * m30 - 8 * m12)) * h1 - 3 * (6 * m21 - 4 * m03) * h2
  have e2 : d.im = (m30 - 6 * m12) /
      (3 * ((5 * m21 - 2 * m03) * (6 * m21 - 4 * m03) -
        (6 * m12 - m30) * (2 * m30 - 8 * m12))) := by
    rw [eq_div_iff (mul_pos (by norm_num) D).ne']
    linear_combination (-3 * (5 * m21 - 2 * m03)) * h1 + 3 * (6 * m12 - m30) * h2
  rw [← e1, ← e2, Complex.re_add_im]

/-- For sites not on one line, let mⱼₖ be the moments and Π the power at the point of
parameter ψ of the frontier curve. If 6m₂₁ − 4m₀₃ = 0, then 2m₃₀ − 8m₁₂ ≠ 0 and the velocity of
the curve at ψ is √Π/(3(2m₃₀ − 8m₁₂)) times the kernel at ψ. -/
theorem tangent_cusp (line : ¬Collinear ℝ (Set.range s)) {ψ : ℝ}
    (h : 6 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 2 1 -
      4 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 0 3 = 0) :
    2 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 3 0 -
        8 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 1 2 ≠ 0 ∧
      deriv (Disc.curve (Disc.copy s) (1 / 3)) ψ =
        (Real.sqrt (power s (Disc.curve (Disc.copy s) (1 / 3) ψ)) /
          (3 * (2 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 3 0 -
            8 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 1 2))) • kernel s ψ := by
  have T := tangent line ψ
  have D := delta_pos line ψ
  generalize deriv (Disc.curve (Disc.copy s) (1 / 3)) ψ = t at T ⊢
  generalize Disc.curve (Disc.copy s) (1 / 3) ψ = x at T D h ⊢
  unfold delta at T D
  generalize moment s x ψ 3 0 = m30 at T D h ⊢
  generalize moment s x ψ 2 1 = m21 at T D h ⊢
  generalize moment s x ψ 1 2 = m12 at T D h ⊢
  generalize moment s x ψ 0 3 = m03 at T D h ⊢
  rw [h] at T D
  have b0 : 2 * m30 - 8 * m12 ≠ 0 := by
    intro hb
    rw [hb] at D
    simp at D
  refine ⟨b0, ?_⟩
  have k : (m30 - 6 * m12) /
      (3 * ((5 * m21 - 2 * m03) * 0 - (6 * m12 - m30) * (2 * m30 - 8 * m12))) =
      1 / (3 * (2 * m30 - 8 * m12)) := by
    rw [div_eq_div_iff (mul_ne_zero three_ne_zero D.ne') (mul_ne_zero three_ne_zero b0)]
    ring
  rw [k, zero_div, Complex.ofReal_zero, zero_add] at T
  -- Both vectors have the same displacement.
  apply sub_eq_zero.mp
  apply shift_eq_zero line
  rw [shift_eq, map_sub, ← shift_eq, ← shift_eq, shift_smul, shift_kernel line, T]
  push_cast
  ring

end

end Max.Hypotheses.PolyMax.Offplane.Triangle
