import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Orient
import Max.Hypotheses.PolyMax.Offplane.Three.Phase

/-! # The triangle of three like charges: orientation inside, and the cusps in polar form

`Disc.linear_continuousOn`: let p be three sites of the complex plane, not on one line
(`Disc.area p ≠ 0`), and a a vector of parameters. Then x ↦ `Disc.linear p x a`, the derivative
of the map to the disc along a, is continuous on the open triangle (`Disc.inside`).

Now let s be three sites of space, not on one line, with copy p in the complex plane
(`Disc.copy`). Write Ξ for the map to the disc of p (`Disc.map`). At a parameter x write L for
`Disc.linear p x`, and L₁ and Lᵢ for L along the vectors of displacement 1 and i
(`Triangle.lift s 1` and `Triangle.lift s Complex.I`).

* `Triangle.orient_inside`: at every parameter x of the open triangle, Im(conj L₁ Lᵢ) < 0. So
  Ξ reverses orientation there.
* `Triangle.cusp_polar`: write X ψ for the point of parameter ψ of the frontier curve
  (`Disc.curve p (1/3) ψ`), κ for the kernel (`Triangle.kernel s ψ`), Π for the power of X ψ
  and mⱼₖ = `Triangle.moment s (X ψ) ψ j k`. There are real functions R and E with E
  continuous, E (ψ + 2π) = E ψ + 3π and R positive, such that for every ψ the derivative at X ψ
  of the margin (`Triangle.margin`) along κ is R ψ sin (E ψ), and
  −(2/3)(2m₃₀ − 8m₁₂)/√Π = R ψ cos (E ψ).

Proofs. `linear_continuousOn`: Ξ is C¹ at each parameter of the open triangle
(`Disc.contDiffAt`), so its derivative is continuous there, and on that open set the derivative
is `Disc.linear p` (`Disc.fderiv_eq`).

`orient_inside`: J = Im(conj L₁ Lᵢ) is continuous on the open triangle. It is not 0 there: L
is injective (`Disc.linear_injective`) and `lift s 1 ≠ 0`, so L₁ ≠ 0, and J = 0 would give
Lᵢ = t L₁ for a real t, hence `lift s i = t • lift s 1`, whose displacements i and t differ. At
X 0, `Triangle.orient` gives J = −Δ/Π with Δ > 0 (`Triangle.orient_pos`). The open triangle is
convex, hence preconnected, so by the intermediate value theorem J is negative everywhere.

`cusp_polar`: put A = (L₁ − i Lᵢ)/2 and B = (L₁ + i Lᵢ)/2. Since `lift s` is real linear, L
along `lift s z` is z A + conj z B, and |A|² − |B|² = J < 0. On the closed disc of radius 1/3,
w ↦ B − 3wA, with A and B taken at Ξ⁻¹ w, is continuous (`Disc.inverse_continuousOn`) and
nowhere 0 since |3wA| ≤ |A| < |B|, so it has a continuous logarithm Λ (`Phase.log`). Fix ψ and
put u = e^{iψ/2} and w = e^{iψ}/3 = u²/3. Then X ψ = Ξ⁻¹ w, κ = `lift s (i u)` and Ξ = w at
X ψ, so conj Ξ · L κ = (conj(u)²/3) i (u A − conj(u) B) = −(i/3) conj(u)³ (B − 3wA), which is
−(i/3) exp (Λ w − 3iψ/2). With R ψ = (2/3) exp (Re Λ w) and E ψ = 3ψ/2 − Im Λ w this is
−(R ψ/2)(sin (E ψ) + i cos (E ψ)). The derivative of the margin along κ is
−2 Re(conj Ξ · L κ) (`Triangle.margin_fderiv`), that is R ψ sin (E ψ). By
`Triangle.linear_frame` with d₁ = 0 and d₂ = 1/√Π, Im(conj Ξ · L κ) = (2m₃₀ − 8m₁₂)/(3√Π), and
−2 times it is R ψ cos (E ψ). E (ψ + 2π) = E ψ + 3π because w does not change.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Disc

open Filter Topology

set_option autoImplicit false

/-- For sites p not on one line and a vector a, the derivative `linear p x a` of the map to the
disc along a is continuous in x on the open triangle. -/
theorem linear_continuousOn {p : Fin 3 → ℂ} (line : area p ≠ 0) (a : ℝ × ℝ) :
    ContinuousOn (fun x => linear p x a) inside := by
  intro x hx
  have c : ContDiffAt ℝ 1 (map p) x := contDiffAt (away line hx)
  have d := (c.fderiv_right (m := 0) (by norm_num)).continuousAt
  have e : (fun y => fderiv ℝ (map p) y a) =ᶠ[𝓝 x] fun y => linear p y a := by
    filter_upwards [inside_open.mem_nhds hx] with y hy
    rw [fderiv_eq (away line hy)]
  exact ((d.clm_apply continuousAt_const).congr e).continuousWithinAt

end Max.Hypotheses.PolyMax.Offplane.Disc

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open Filter Topology ComplexConjugate
open scoped Real

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {x : ℝ × ℝ}

/-- `lift s` is real linear: `lift s z` is Re z times `lift s 1` plus Im z times `lift s i`. -/
private theorem lift_eq (s : Fin 3 → Space) (z : ℂ) :
    lift s z = z.re • lift s 1 + z.im • lift s Complex.I := by
  ext <;> simp [lift] <;> ring

/-- A = (L₁ − i Lᵢ)/2, where L₁ and Lᵢ are the derivatives at x of the map to the disc of the
copy along `lift s 1` and `lift s i` (for sites not on one line, the vectors of displacement 1
and i). -/
private def holo (s : Fin 3 → Space) (x : ℝ × ℝ) : ℂ :=
  (Disc.linear (Disc.copy s) x (lift s 1) -
    Complex.I * Disc.linear (Disc.copy s) x (lift s Complex.I)) / 2

/-- B = (L₁ + i Lᵢ)/2, with L₁ and Lᵢ as for A. -/
private def anti (s : Fin 3 → Space) (x : ℝ × ℝ) : ℂ :=
  (Disc.linear (Disc.copy s) x (lift s 1) +
    Complex.I * Disc.linear (Disc.copy s) x (lift s Complex.I)) / 2

/-- The derivative at x of the map to the disc of the copy along `lift s z` is
z A + conj z B. -/
private theorem linear_lift (z : ℂ) :
    Disc.linear (Disc.copy s) x (lift s z) = z * holo s x + conj z * anti s x := by
  rw [lift_eq, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, holo, anti]
  conv_rhs => rw [← Complex.re_add_im z]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination ((z.im : ℂ) * Disc.linear (Disc.copy s) x (lift s Complex.I)) *
    Complex.I_sq

/-- At every parameter x, |A|² − |B|² = Im(conj L₁ Lᵢ). -/
private theorem norm_sub_norm :
    ‖holo s x‖ ^ 2 - ‖anti s x‖ ^ 2 = (conj (Disc.linear (Disc.copy s) x (lift s 1)) *
      Disc.linear (Disc.copy s) x (lift s Complex.I)).im := by
  rw [holo, anti, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- For sites not on one line, Im(conj L₁ Lᵢ) is continuous on the open triangle. -/
private theorem jac_continuousOn (line : ¬Collinear ℝ (Set.range s)) :
    ContinuousOn (fun x => (conj (Disc.linear (Disc.copy s) x (lift s 1)) *
      Disc.linear (Disc.copy s) x (lift s Complex.I)).im) Disc.inside :=
  Complex.continuous_im.comp_continuousOn
    ((Complex.continuous_conj.comp_continuousOn
      (Disc.linear_continuousOn (Disc.area_copy line) _)).mul
        (Disc.linear_continuousOn (Disc.area_copy line) _))

/-- For sites not on one line and a parameter x of the open triangle, Im(conj L₁ Lᵢ) ≠ 0. -/
private theorem jac_ne (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) :
    (conj (Disc.linear (Disc.copy s) x (lift s 1)) *
      Disc.linear (Disc.copy s) x (lift s Complex.I)).im ≠ 0 := by
  intro h
  have ar := Disc.area_copy line
  set L := Disc.linear (Disc.copy s) x
  have one : lift s 1 ≠ 0 := by
    intro e
    have k := shift_lift line 1
    rw [e, show shift s 0 = 0 by simp [shift, Disc.rate, Fin.sum_univ_three]] at k
    exact one_ne_zero k.symm
  have L0 : L (lift s 1) ≠ 0 := fun e =>
    one (Disc.linear_injective ar hx (e.trans (map_zero L).symm))
  have cL0 : conj (L (lift s 1)) ≠ 0 := (map_ne_zero _).mpr L0
  have r : (((conj (L (lift s 1)) * L (lift s Complex.I)).re : ℝ) : ℂ) =
      conj (L (lift s 1)) * L (lift s Complex.I) := Complex.ext (by simp) (by simp [h])
  have e : lift s Complex.I =
      ((conj (L (lift s 1)) * L (lift s Complex.I)).re / Complex.normSq (L (lift s 1))) •
        lift s 1 := by
    refine Disc.linear_injective ar hx ?_
    show L _ = L _
    rw [map_smul, Complex.real_smul]
    push_cast
    rw [r, Complex.normSq_eq_conj_mul_self]
    field_simp
  have k := congrArg (shift s) e
  rw [shift_smul, shift_lift line, shift_lift line] at k
  have k' := congrArg Complex.im k
  simp at k'

/-- For sites not on one line and a parameter x of the open triangle, Im(conj L₁ Lᵢ) < 0, where
L₁ and Lᵢ are the derivatives at x of the map to the disc of the copy along `lift s 1` and
`lift s i`. So the map to the disc reverses orientation at x. -/
theorem orient_inside (line : ¬Collinear ℝ (Set.range s)) {x : ℝ × ℝ} (hx : x ∈ Disc.inside) :
    (conj (Disc.linear (Disc.copy s) x (lift s 1)) *
      Disc.linear (Disc.copy s) x (lift s Complex.I)).im < 0 := by
  have h₀ := curve_inside line 0
  have neg :
      (conj (Disc.linear (Disc.copy s) (Disc.curve (Disc.copy s) (1 / 3) 0) (lift s 1)) *
        Disc.linear (Disc.copy s) (Disc.curve (Disc.copy s) (1 / 3) 0) (lift s Complex.I)).im <
          0 := by
    rw [orient line h₀ (map_curve line 0), shift_lift line, shift_lift line]
    have Δ := orient_pos line h₀ (map_curve line 0)
    have Q := power_pos_of_pos line h₀
    simp only [map_one, one_mul, Complex.I_im, mul_one]
    exact neg_lt_zero.mpr (div_pos Δ Q)
  by_contra hge
  push Not at hge
  have pos := lt_of_le_of_ne hge (jac_ne line hx).symm
  obtain ⟨y, hy, hy0⟩ := Disc.inside_convex.isPreconnected.intermediate_value h₀ hx
    (jac_continuousOn line) ⟨neg.le, pos.le⟩
  exact jac_ne line hy hy0

/-- For sites not on one line, A is continuous on the open triangle. -/
private theorem holo_continuousOn (line : ¬Collinear ℝ (Set.range s)) :
    ContinuousOn (holo s) Disc.inside :=
  ((Disc.linear_continuousOn (Disc.area_copy line) _).sub
    (continuousOn_const.mul (Disc.linear_continuousOn (Disc.area_copy line) _))).div_const 2

/-- For sites not on one line, B is continuous on the open triangle. -/
private theorem anti_continuousOn (line : ¬Collinear ℝ (Set.range s)) :
    ContinuousOn (anti s) Disc.inside :=
  ((Disc.linear_continuousOn (Disc.area_copy line) _).add
    (continuousOn_const.mul (Disc.linear_continuousOn (Disc.area_copy line) _))).div_const 2

/-- For sites not on one line, a parameter x of the open triangle and a complex w with
|w| ≤ 1/3, B − 3wA ≠ 0 at x, since |3wA| ≤ |A| < |B|. -/
private theorem gap (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ Disc.inside) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 3) : anti s x - 3 * w * holo s x ≠ 0 := by
  intro h
  have J := orient_inside line hx
  rw [← norm_sub_norm] at J
  have e : ‖anti s x‖ = 3 * ‖w‖ * ‖holo s x‖ := by
    rw [sub_eq_zero.mp h, norm_mul, norm_mul, Complex.norm_ofNat]
  have hA := norm_nonneg (holo s x)
  have hB : ‖anti s x‖ ≤ ‖holo s x‖ := by
    rw [e]
    nlinarith
  nlinarith [norm_nonneg (anti s x)]

/-- conj(e^{iψ}) e^{iψ} = 1 for real ψ. -/
private theorem conj_exp_mul (ψ : ℝ) :
    conj (Complex.exp (ψ * Complex.I)) * Complex.exp (ψ * Complex.I) = 1 := by
  rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
  simp

/-- At the point x of parameter ψ of the frontier curve, for sites not on one line,
Im(conj Ξ · L κ) = (2m₃₀ − 8m₁₂)/(3√Π), with κ the kernel, L the derivative of the map to the
disc at x, Π the power of x and mⱼₖ = `moment s x ψ j k`. -/
private theorem frame_im (line : ¬Collinear ℝ (Set.range s)) (ψ : ℝ) :
    (conj (Disc.map (Disc.copy s) (Disc.curve (Disc.copy s) (1 / 3) ψ)) *
      Disc.linear (Disc.copy s) (Disc.curve (Disc.copy s) (1 / 3) ψ) (kernel s ψ)).im =
      (2 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 3 0 -
        8 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 1 2) /
        (3 * Real.sqrt (power s (Disc.curve (Disc.copy s) (1 / 3) ψ))) := by
  have hx := curve_inside line ψ
  have hΞ := map_curve line ψ
  generalize Disc.curve (Disc.copy s) (1 / 3) ψ = x at hx hΞ ⊢
  have r0 : Real.sqrt (power s x) ≠ 0 := (Real.sqrt_pos.mpr (power_pos_of_pos line hx)).ne'
  have ha : shift s (kernel s ψ) = (Real.sqrt (power s x) : ℂ) *
      Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) *
        (((0 : ℝ) : ℂ) + ((1 / Real.sqrt (power s x) : ℝ) : ℂ) * Complex.I) := by
    rw [shift_kernel line]
    have : (Real.sqrt (power s x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r0
    push_cast
    field_simp
    ring
  rw [linear_frame line hx hΞ ha, hΞ, map_mul, Complex.conj_ofReal,
    show ∀ (r : ℂ) (e X : ℂ), r * conj e * (e * X) = r * (conj e * e) * X from
      fun _ _ _ => by ring, conj_exp_mul, mul_one]
  generalize moment s x ψ 3 0 = m30
  generalize moment s x ψ 2 1 = m21
  generalize moment s x ψ 1 2 = m12
  generalize moment s x ψ 0 3 = m03
  simp [Complex.mul_re, Complex.mul_im]
  field_simp

/-- For sites not on one line there are real functions R and E, with E continuous,
E (ψ + 2π) = E ψ + 3π and R ψ > 0, such that for every ψ, at the point x of parameter ψ of the
frontier curve, the derivative of the margin along the kernel is R ψ sin (E ψ) and
−(2/3)(2m₃₀ − 8m₁₂)/√Π = R ψ cos (E ψ), where Π is the power of x and mⱼₖ = `moment s x ψ j k`.
-/
theorem cusp_polar (line : ¬Collinear ℝ (Set.range s)) :
    ∃ R E : ℝ → ℝ, Continuous E ∧ (∀ ψ, E (ψ + 2 * π) = E ψ + ((3 : ℕ) : ℝ) * π) ∧
      (∀ ψ, 0 < R ψ) ∧
      (∀ ψ, fderiv ℝ (margin s) (Disc.curve (Disc.copy s) (1 / 3) ψ) (kernel s ψ) =
        R ψ * Real.sin (E ψ)) ∧
      ∀ ψ, -(2 / 3) * (2 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 3 0 -
          8 * moment s (Disc.curve (Disc.copy s) (1 / 3) ψ) ψ 1 2) /
          Real.sqrt (power s (Disc.curve (Disc.copy s) (1 / 3) ψ)) = R ψ * Real.cos (E ψ) := by
  have ar := Disc.area_copy line
  have Kb : Metric.closedBall (0 : ℂ) (1 / 3) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have c3 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 3) :=
    Metric.mem_closedBall_self (by norm_num)
  have gc := (Disc.inverse_continuousOn ar).mono Kb
  have gK : Set.MapsTo (Function.invFunOn (Disc.map (Disc.copy s)) Disc.inside)
      (Metric.closedBall (0 : ℂ) (1 / 3)) Disc.inside := fun w hw => Disc.inverse_mem ar (Kb hw)
  obtain ⟨Λ, Λc, hΛ⟩ := Phase.log (isCompact_closedBall (0 : ℂ) (1 / 3))
    ((convex_closedBall (0 : ℂ) (1 / 3)).starConvex c3) c3
    (g := fun w => anti s (Function.invFunOn (Disc.map (Disc.copy s)) Disc.inside w) -
      3 * w * holo s (Function.invFunOn (Disc.map (Disc.copy s)) Disc.inside w))
    (((anti_continuousOn line).comp gc gK).sub ((continuousOn_const.mul continuousOn_id).mul
      ((holo_continuousOn line).comp gc gK)))
    fun w hw => gap line (gK hw) (mem_closedBall_zero_iff.mp hw)
  set q : ℝ → ℂ := fun ψ => ((1 / 3 : ℝ) : ℂ) * Complex.exp (ψ * Complex.I) with hq
  have qK (ψ : ℝ) : q ψ ∈ Metric.closedBall (0 : ℂ) (1 / 3) := by
    rw [mem_closedBall_zero_iff, hq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg (by norm_num)]
  have qc : Continuous q :=
    continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).cexp)
  have qp (ψ : ℝ) : q (ψ + 2 * π) = q ψ := by
    have e : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    simp only [hq, Complex.ofReal_add, add_mul, Complex.exp_add, e, mul_one]
  have main (ψ : ℝ) : conj (Disc.map (Disc.copy s) (Disc.curve (Disc.copy s) (1 / 3) ψ)) *
      Disc.linear (Disc.copy s) (Disc.curve (Disc.copy s) (1 / 3) ψ) (kernel s ψ) =
      ((-(1 / 3) * Real.exp (Λ (q ψ)).re * Real.sin (3 * ψ / 2 - (Λ (q ψ)).im) : ℝ) : ℂ) +
      ((-(1 / 3) * Real.exp (Λ (q ψ)).re * Real.cos (3 * ψ / 2 - (Λ (q ψ)).im) : ℝ) : ℂ) *
        Complex.I := by
    have hN : Complex.exp (Λ (q ψ)) = anti s (Disc.curve (Disc.copy s) (1 / 3) ψ) -
        3 * (((1 / 3 : ℝ) : ℂ) * Complex.exp (ψ * Complex.I)) *
          holo s (Disc.curve (Disc.copy s) (1 / 3) ψ) := hΛ _ (qK ψ)
    obtain ⟨u, hu⟩ : ∃ u, u = Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
    obtain ⟨ub, hub⟩ : ∃ ub, ub = Complex.exp (-(((ψ / 2 : ℝ) : ℂ) * Complex.I)) := ⟨_, rfl⟩
    have uu : u * ub = 1 := by
      rw [hu, hub, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have cu : conj u = ub := by
      rw [hu, hub, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    have e2 : Complex.exp (ψ * Complex.I) = u * u := by
      rw [hu, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hexp : ub ^ 3 * Complex.exp (Λ (q ψ)) = (Real.exp (Λ (q ψ)).re : ℂ) *
        ((Real.cos (3 * ψ / 2 - (Λ (q ψ)).im) : ℂ) -
          (Real.sin (3 * ψ / 2 - (Λ (q ψ)).im) : ℂ) * Complex.I) := by
      rw [hub, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have a : ((3 : ℕ) : ℂ) * -(((ψ / 2 : ℝ) : ℂ) * Complex.I) + Λ (q ψ) =
          (((Λ (q ψ)).re : ℝ) : ℂ) + ((-(3 * ψ / 2 - (Λ (q ψ)).im) : ℝ) : ℂ) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im (Λ (q ψ))]
        push_cast
        ring
      rw [a, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    have key : conj (Disc.map (Disc.copy s) (Disc.curve (Disc.copy s) (1 / 3) ψ)) *
        Disc.linear (Disc.copy s) (Disc.curve (Disc.copy s) (1 / 3) ψ) (kernel s ψ) =
        -(Complex.I / 3) * (ub ^ 3 * Complex.exp (Λ (q ψ))) := by
      rw [hN, map_curve line ψ, kernel, linear_lift, ← hu, e2]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, cu]
      push_cast
      linear_combination
        (-(Complex.I / 3) * holo s (Disc.curve (Disc.copy s) (1 / 3) ψ) * ub ^ 2 * u) * uu
    rw [key, hexp]
    generalize Real.exp (Λ (q ψ)).re = ea
    generalize Real.sin (3 * ψ / 2 - (Λ (q ψ)).im) = sE
    generalize Real.cos (3 * ψ / 2 - (Λ (q ψ)).im) = cE
    push_cast
    linear_combination ((1 / 3 : ℂ) * ea * sE) * Complex.I_sq
  refine ⟨fun ψ => 2 / 3 * Real.exp (Λ (q ψ)).re, fun ψ => 3 * ψ / 2 - (Λ (q ψ)).im, ?_,
    fun ψ => ?_, fun ψ => by positivity, fun ψ => ?_, fun ψ => ?_⟩
  · exact ((continuous_const.mul continuous_id).div_const 2).sub
      (Complex.continuous_im.comp (Λc.comp_continuous qc qK))
  · beta_reduce
    rw [qp]
    push_cast
    ring
  · beta_reduce
    rw [margin_fderiv line (curve_inside line ψ), main]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
    ring
  · beta_reduce
    have h := congrArg Complex.im (main ψ)
    rw [frame_im line ψ] at h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add] at h
    linear_combination (-2) * h

end

end Max.Hypotheses.PolyMax.Offplane.Triangle
