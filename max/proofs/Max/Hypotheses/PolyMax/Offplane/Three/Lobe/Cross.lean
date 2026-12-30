import Max.Hypotheses.PolyMax.Offplane.Three.Lobe
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Tangent
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Turn

/-!
# The lobe of a triangle: the crossing inequality for the tilt

Three sites s of space with copy p in the complex plane (`Disc.copy`) and lobe `Disc.lobe p`.
Write x ψ for the loop at ψ (`Disc.loop p ψ`), t for its
velocity at ψ, Pᵢ for the point of the copy minus site i, rᵢ = |Pᵢ| and δ_a for the
displacement along a vector a of parameters (`Triangle.shift`). For real charges e,
G = `Triangle.field s e` is Σ eᵢ Pᵢ / rᵢ³; `Lobe.tilt s e ψ` is Re(conj G · i e^{iψ/2}) and
`Lobe.cotilt s e ψ` is Re(conj G · e^{iψ/2}), with G at x ψ. Write mⱼₖ for
`Lobe.moment s (x ψ) ψ j k`, Δ for `Lobe.delta s (x ψ) ψ` and
T = (m₃₀ − 6m₁₂)² + 4(3m₂₁ − 2m₀₃)(m₂₁ − m₀₃).

In all results below the sites are not on one line.

* `Lobe.field_fderiv`: at a parameter y of the far region, the derivative of G at y along a is
  Σ eᵢ (δ_a / rᵢ³ − 3 Pᵢ Re(δ_a conj Pᵢ) / rᵢ⁵), with Pᵢ and rᵢ taken at y.
* `Lobe.tilt_deriv`: for a nonempty lobe, the derivative of the tilt at ψ is
  Re(conj(dG t) · i e^{iψ/2}) minus half the cotilt at ψ, with dG the derivative of G at x ψ.
* `Lobe.tilt_slope`: for a nonempty lobe and any charges, if the tilt vanishes at ψ then its
  derivative at ψ is −T/(2Δ) times the cotilt at ψ.
* `Lobe.cross`: for a nonempty lobe, charges with e₂ = 0, not all 0, and a zero ψ of the tilt,
  the derivative of the tilt at ψ times the cotilt at ψ is negative.
* `Lobe.turns`: for a nonempty lobe and each vector n ≠ 0, at most one ψ of [0, 2π) has the
  image of the derivative of the charges beyond the edge (`Triangle.beyond`) at x ψ orthogonal
  to n.

Proofs. `field_fderiv`: the point is no site (`Lobe.off`); the term i of G is eᵢ Pᵢ times
1/rᵢ³, Pᵢ moves with the derivative δ_a and rᵢ³ has the derivative 3 rᵢ Re(δ_a conj Pᵢ)
(`hasFDerivAt_norm_rpow`). `tilt_deriv` is the product and chain rule, as
ψ ↦ i e^{iψ/2} has the derivative −e^{iψ/2}/2.

For `tilt_slope` write Π for the power of x ψ, v = √(−Π) e^{iψ/2}, c = `Lobe.frame s (x ψ) ψ`
(so cᵢ = v / Pᵢ), X = Re c, Y = Im c and E for the mean with the weights
`Triangle.law s (x ψ)`. By `Lobe.tangent` the displacement of t is v (τ₁ + i τ₂) with
τ₁ = (4m₀₃ − 6m₂₁)/(3Δ) and τ₂ = (6m₁₂ − m₃₀)/(3Δ). Put kᵢ = eᵢ / (√(−Π) rᵢ). As
Re(v d conj Pᵢ) = rᵢ² Re(d cᵢ) and rᵢ² |cᵢ|² = −Π, term by term the tilt is −Σ kᵢ Yᵢ, the
cotilt is Σ kᵢ Xᵢ and the derivative of the tilt is −Σ kᵢ hᵢ, with
hᵢ = τ₂ (2Yᵢ² − Xᵢ²) − 3τ₁ XᵢYᵢ + Xᵢ/2. The law and the frame are a signed law at a fold
(`Lobe.anti_loop`), so E X = 0, E X² = −2/3, E Y² = −1/3 and E XY = 0 (`Moment.Anti.second`).
Hence E h = 0 and S = E hX = τ₂ (2m₁₂ − m₃₀) − 3τ₁ m₂₁ − 1/3, and by `Moment.Anti.complete`
h = −(3/2) S X − 3 E[hY] Y. If the tilt vanishes, Σ kᵢ Yᵢ = 0 and the derivative of the tilt
is (3/2) S times the cotilt. Finally
3ΔS = (6m₁₂ − m₃₀)(2m₁₂ − m₃₀) − 3 (4m₀₃ − 6m₂₁) m₂₁ − Δ = −T.

`cross`: T > 0 (`Moment.Anti.turn_pos`) and Δ > 0 (`Lobe.delta_loop`). The cotilt at ψ is
not 0: if the tilt and the cotilt both vanish, then conj G e^{iψ/2} = 0, so G = 0 at x ψ,
against `Lobe.field_ne`. `turns` is `Lobe.turns_of_cross` with `cross`.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Lobe

open Triangle ComplexConjugate
open scoped Real

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {x : ℝ × ℝ}

/-- The point minus site i has the derivative `disp p` at every parameter. -/
private theorem hasFDerivAt_sub (p : Fin 3 → ℂ) (i : Fin 3) (y : ℝ × ℝ) :
    HasFDerivAt (fun w => Disc.point p w - p i) (disp p) y := by
  have e : (fun w => Disc.point p w - p i) = fun w => p 0 - p i + disp p w := by
    funext w
    simp [Disc.point, disp_apply, weights, Disc.rate, Fin.sum_univ_three]
    ring
  rw [e]
  exact (disp p).hasFDerivAt.const_add _

/-- Let P = z − pᵢ, with z the point of p, be nonzero at y, and let e be real. Then
w ↦ e P / |P|³ has a derivative at y whose value at a is e (δ / |P|³ − 3 P Re(δ conj P) / |P|⁵),
with P taken at y and δ = `disp p a`. -/
private theorem term_hasFDerivAt (p : Fin 3 → ℂ) (i : Fin 3) {y : ℝ × ℝ}
    (hP : Disc.point p y - p i ≠ 0) (e : ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt (fun w => (e : ℂ) * (Disc.point p w - p i) /
      ((‖Disc.point p w - p i‖ ^ 3 : ℝ) : ℂ)) L y ∧ ∀ a, L a = (e : ℂ) *
        (disp p a / ((‖Disc.point p y - p i‖ ^ 3 : ℝ) : ℂ) - 3 * (Disc.point p y - p i) *
          (((disp p a * conj (Disc.point p y - p i)).re / ‖Disc.point p y - p i‖ ^ 5 : ℝ) :
            ℂ)) := by
  have hS := hasFDerivAt_sub p i y
  have h3 := (hasFDerivAt_norm_rpow (Disc.point p y - p i) (p := 3) (by norm_num)).comp y hS
  have h3' : HasFDerivAt (fun w => ‖Disc.point p w - p i‖ ^ 3)
      (((3 * ‖Disc.point p y - p i‖ ^ ((3 : ℝ) - 2)) •
        innerSL ℝ (Disc.point p y - p i)).comp (disp p)) y := by
    have e : (fun w => ‖Disc.point p w - p i‖ ^ 3) =
        (fun v : ℂ => ‖v‖ ^ (3 : ℝ)) ∘ fun w => Disc.point p w - p i := by
      funext w
      simp
    rw [e]
    exact h3
  have r0 : ‖Disc.point p y - p i‖ ≠ 0 := norm_ne_zero_iff.mpr hP
  have hI := (hasFDerivAt_inv (pow_ne_zero 3 r0)).comp y h3'
  have hF := hI.smul (hS.const_smul e)
  have ef : (fun w => (e : ℂ) * (Disc.point p w - p i) /
      ((‖Disc.point p w - p i‖ ^ 3 : ℝ) : ℂ)) =
      ((fun t : ℝ => t⁻¹) ∘ fun w => ‖Disc.point p w - p i‖ ^ 3) •
        fun w => e • (Disc.point p w - p i) := by
    funext w
    simp only [Pi.smul_apply', Function.comp_apply, Complex.real_smul]
    push_cast
    ring
  refine ⟨_, ef ▸ hF, fun a => ?_⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply, Function.comp_apply, Pi.smul_apply, Complex.inner, smul_eq_mul,
    Complex.real_smul]
  rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]
  generalize disp p a = δ
  generalize Disc.point p y - p i = P at r0 ⊢
  push_cast
  field_simp
  ring

/-- For sites not on one line and a parameter x of the far region, the derivative of the field
of charges e at x along a is Σ eᵢ (δ / rᵢ³ − 3 Pᵢ Re(δ conj Pᵢ) / rᵢ⁵), with δ the displacement
along a, Pᵢ the point of the copy at x minus site i and rᵢ = |Pᵢ|. -/
theorem field_fderiv (line : ¬Collinear ℝ (Set.range s)) (e : Fin 3 → ℝ)
    (hx : x ∈ Disc.far (Disc.copy s)) (a : ℝ × ℝ) :
    fderiv ℝ (field s e) x a = ∑ i, (e i : ℂ) *
      (shift s a / ((‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ^ 3 : ℝ) : ℂ) -
        3 * (Disc.point (Disc.copy s) x - Disc.copy s i) *
          (((shift s a * conj (Disc.point (Disc.copy s) x - Disc.copy s i)).re /
            ‖Disc.point (Disc.copy s) x - Disc.copy s i‖ ^ 5 : ℝ) : ℂ)) := by
  have hP (i : Fin 3) : Disc.point (Disc.copy s) x - Disc.copy s i ≠ 0 :=
    sub_ne_zero.mpr (off line hx i)
  choose L hL hLa using fun i => term_hasFDerivAt (Disc.copy s) i (hP i) (e i)
  have hG : HasFDerivAt (field s e) (∑ i, L i) x := HasFDerivAt.fun_sum fun i _ => hL i
  rw [hG.fderiv, sum_apply]
  simp only [hLa, shift_eq]

/-- For sites not on one line, a nonempty lobe and any charges e, the derivative of the tilt of
e at ψ is Re(conj(dG t) · i e^{iψ/2}) minus half the cotilt at ψ, with dG the derivative of the
field of e at the loop at ψ and t the velocity of the loop at ψ. -/
theorem tilt_deriv (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty)
    (e : Fin 3 → ℝ) (ψ : ℝ) :
    deriv (tilt s e) ψ =
      (conj (fderiv ℝ (field s e) (Disc.loop (Disc.copy s) ψ)
          (deriv (Disc.loop (Disc.copy s)) ψ)) *
        (Complex.I * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I))).re - cotilt s e ψ / 2 := by
  have hc := Disc.loop_hasDerivAt (Disc.area_copy line) ne ψ
  have hG :=
    (field_differentiableAt line e (loop_far line ne ψ)).hasFDerivAt.comp_hasDerivAt ψ hc
  have hC := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt ψ hG
  have hX : HasDerivAt (fun t : ℝ => Complex.I * Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I))
      (-(Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) / 2)) ψ := by
    have k := (((hasDerivAt_id' ψ).div_const 2).ofReal_comp.mul_const Complex.I).cexp.const_mul
      Complex.I
    refine k.congr_deriv ?_
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hR := Complex.reCLM.hasFDerivAt.comp_hasDerivAt ψ (hC.mul hX)
  refine HasDerivAt.deriv ?_
  refine hR.congr_deriv ?_
  simp [cotilt]
  ring

/-- Re(conj G δ) = Σ eᵢ Re(δ conj Pᵢ) / rᵢ³, with G the field of the charges e. -/
private theorem re_conj_field (s : Fin 3 → Space) (e : Fin 3 → ℝ) (y : ℝ × ℝ) (δ : ℂ) :
    (conj (field s e y) * δ).re = ∑ i, e i *
      ((δ * conj (Disc.point (Disc.copy s) y - Disc.copy s i)).re /
        ‖Disc.point (Disc.copy s) y - Disc.copy s i‖ ^ 3) := by
  rw [field, map_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [show ∀ a b c d : ℂ, a * b / c * d = a * (d * b) / c from fun a b c d => by ring]
  rw [Complex.div_ofReal_re, Complex.re_ofReal_mul, mul_div_assoc]

/-- For real e, R and ρ, Re(conj(e (δ / R − 3 P ρ)) κ) = e (Re(conj δ κ) / R − 3 ρ Re(conj P κ)). -/
private theorem re_conj_term (e R ρ : ℝ) (δ P κ : ℂ) :
    (conj ((e : ℂ) * (δ / (R : ℂ) - 3 * P * (ρ : ℂ))) * κ).re =
      e * ((conj δ * κ).re / R - 3 * ρ * (conj P * κ).re) := by
  rw [show conj ((e : ℂ) * (δ / (R : ℂ) - 3 * P * (ρ : ℂ))) * κ =
      (e : ℂ) * (conj δ * κ / (R : ℂ) - ((3 * ρ : ℝ) : ℂ) * (conj P * κ)) by
    simp only [map_mul, map_sub, map_div₀, Complex.conj_ofReal, map_ofNat]
    push_cast
    ring]
  rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.div_ofReal_re, Complex.re_ofReal_mul]

/-- Let P ≠ 0, q ≠ 0, c = q E / P, r = |P|, δ = q E (τ₁ + i τ₂) and κ = i E, with E complex
and e, q, τ₁, τ₂ real. Then e Re(κ conj P) / r³ = −(e / (q r)) Im c,
e Re(E conj P) / r³ = (e / (q r)) Re c and
Re(conj(e (δ / r³ − 3 P Re(δ conj P) / r⁵)) κ) = (e / (q r)) (τ₂ |c|² + 3 (τ₁ Re c − τ₂ Im c) Im c),
with |c|² written (Re c)² + (Im c)². -/
private theorem frame_term {P E c : ℂ} {q : ℝ} (hP : P ≠ 0) (hq : q ≠ 0) (hc : c = q * E / P)
    (e τ₁ τ₂ : ℝ) :
    e * ((Complex.I * E * conj P).re / ‖P‖ ^ 3) = -(e / (q * ‖P‖)) * c.im ∧
    e * ((E * conj P).re / ‖P‖ ^ 3) = e / (q * ‖P‖) * c.re ∧
    (conj ((e : ℂ) * ((q : ℂ) * E * ((τ₁ : ℂ) + (τ₂ : ℂ) * Complex.I) / ((‖P‖ ^ 3 : ℝ) : ℂ) -
        3 * P * ((((q : ℂ) * E * ((τ₁ : ℂ) + (τ₂ : ℂ) * Complex.I) * conj P).re /
          ‖P‖ ^ 5 : ℝ) : ℂ))) * (Complex.I * E)).re =
      e / (q * ‖P‖) * (τ₂ * (c.re ^ 2 + c.im ^ 2) + 3 * (τ₁ * c.re - τ₂ * c.im) * c.im) := by
  subst hc
  rw [re_conj_term]
  have r0 : ‖P‖ ≠ 0 := norm_ne_zero_iff.mpr hP
  have n0 : Complex.normSq P ≠ 0 := (Complex.normSq_pos.mpr hP).ne'
  have h3 : ‖P‖ ^ 3 = ‖P‖ * Complex.normSq P := by
    rw [Complex.normSq_eq_norm_sq]
    ring
  have h5 : ‖P‖ ^ 5 = ‖P‖ * Complex.normSq P ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    ring
  rw [h3, h5]
  generalize ‖P‖ = r at r0 ⊢
  obtain ⟨a, b⟩ := P
  obtain ⟨u, w⟩ := E
  rw [Complex.normSq_apply] at n0
  simp only at n0
  simp [Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
  · field_simp
    ring

/-- For sites not on one line, a nonempty lobe and any charges e, if the tilt of e vanishes at
ψ then its derivative at ψ is −T/(2Δ) times the cotilt at ψ, where
T = (m₃₀ − 6m₁₂)² + 4(3m₂₁ − 2m₀₃)(m₂₁ − m₀₃), mⱼₖ are the moments and Δ = `delta` at the loop
at ψ. -/
theorem tilt_slope (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty)
    (e : Fin 3 → ℝ) {ψ : ℝ} (h : tilt s e ψ = 0) :
    deriv (tilt s e) ψ =
      -(((moment s (Disc.loop (Disc.copy s) ψ) ψ 3 0 -
            6 * moment s (Disc.loop (Disc.copy s) ψ) ψ 1 2) ^ 2 +
          4 * (3 * moment s (Disc.loop (Disc.copy s) ψ) ψ 2 1 -
            2 * moment s (Disc.loop (Disc.copy s) ψ) ψ 0 3) *
          (moment s (Disc.loop (Disc.copy s) ψ) ψ 2 1 -
            moment s (Disc.loop (Disc.copy s) ψ) ψ 0 3)) /
        (2 * delta s (Disc.loop (Disc.copy s) ψ) ψ)) * cotilt s e ψ := by
  have hx := loop_far line ne ψ
  have F := anti_loop line ne ψ
  have D := delta_loop line ne ψ
  rw [tilt_deriv line ne e ψ, field_fderiv line e hx, tangent line ne ψ]
  unfold tilt at h
  unfold cotilt
  rw [re_conj_field] at h ⊢
  rw [map_sum, Finset.sum_mul, Complex.re_sum]
  generalize Disc.loop (Disc.copy s) ψ = y at *
  generalize hτ₁ : (4 * moment s y ψ 0 3 - 6 * moment s y ψ 2 1) / (3 * delta s y ψ) = τ₁
  generalize hτ₂ : (6 * moment s y ψ 1 2 - moment s y ψ 3 0) / (3 * delta s y ψ) = τ₂
  have hq : Real.sqrt (-power s y) ≠ 0 :=
    (Real.sqrt_pos.mpr (neg_pos.mpr (power_neg line hx))).ne'
  have hP (i : Fin 3) : Disc.point (Disc.copy s) y - Disc.copy s i ≠ 0 :=
    sub_ne_zero.mpr (off line hx i)
  -- Term by term in the frame.
  have T (i : Fin 3) := frame_term (E := Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I)) (hP i) hq
    (c := frame s y ψ i) rfl (e i) τ₁ τ₂
  have T1 := fun i => (T i).1
  have T2 := fun i => (T i).2.1
  have T3 := fun i => (T i).2.2
  simp only [T1] at h
  simp only [T2, T3]
  -- With kᵢ = eᵢ / (√(−Π) rᵢ), the tilt is −Σ kᵢ Yᵢ and the cotilt is Σ kᵢ Xᵢ.
  obtain ⟨k, hk⟩ : ∃ k : Fin 3 → ℝ, ∀ i,
      k i = e i / (Real.sqrt (-power s y) * ‖Disc.point (Disc.copy s) y - Disc.copy s i‖) :=
    ⟨_, fun _ => rfl⟩
  simp only [← hk] at h ⊢
  obtain ⟨H, hH⟩ : ∃ H : Fin 3 → ℝ, ∀ i, H i =
      τ₂ * (2 * (frame s y ψ i).im ^ 2 - (frame s y ψ i).re ^ 2) -
        3 * τ₁ * (frame s y ψ i).re * (frame s y ψ i).im + (frame s y ψ i).re / 2 :=
    ⟨_, fun _ => rfl⟩
  have C := F.complete H
  obtain ⟨m10, -, m20, m02, m11⟩ := F.second
  simp only [Moment.mom, Fin.sum_univ_three, pow_one, pow_zero, mul_one] at m10 m20 m02 m11
  have Eh : ∑ j, law s y j * H j = 0 := by
    simp only [hH, Fin.sum_univ_three]
    linear_combination 2 * τ₂ * m02 - τ₂ * m20 - 3 * τ₁ * m11 + m10 / 2
  have ES : ∑ j, law s y j * H j * (frame s y ψ j).re =
      τ₂ * (2 * moment s y ψ 1 2 - moment s y ψ 3 0) - 3 * τ₁ * moment s y ψ 2 1 - 1 / 3 := by
    simp only [hH, moment, Moment.mom, Fin.sum_univ_three]
    linear_combination m20 / 2
  -- (3/2) S = −T/(2Δ).
  have hS : 3 / 2 * (τ₂ * (2 * moment s y ψ 1 2 - moment s y ψ 3 0) -
      3 * τ₁ * moment s y ψ 2 1 - 1 / 3) =
      -(((moment s y ψ 3 0 - 6 * moment s y ψ 1 2) ^ 2 +
        4 * (3 * moment s y ψ 2 1 - 2 * moment s y ψ 0 3) *
          (moment s y ψ 2 1 - moment s y ψ 0 3)) / (2 * delta s y ψ)) := by
    have D3 : 3 * delta s y ψ ≠ 0 := mul_ne_zero three_ne_zero D.ne'
    have e1 : τ₁ * (3 * delta s y ψ) = 4 * moment s y ψ 0 3 - 6 * moment s y ψ 2 1 := by
      rw [← hτ₁, div_mul_cancel₀ _ D3]
    have e2 : τ₂ * (3 * delta s y ψ) = 6 * moment s y ψ 1 2 - moment s y ψ 3 0 := by
      rw [← hτ₂, div_mul_cancel₀ _ D3]
    have hΔ : delta s y ψ = (5 * moment s y ψ 2 1 - 2 * moment s y ψ 0 3) *
        (6 * moment s y ψ 2 1 - 4 * moment s y ψ 0 3) -
        (6 * moment s y ψ 1 2 - moment s y ψ 3 0) *
          (2 * moment s y ψ 3 0 - 8 * moment s y ψ 1 2) := rfl
    rw [neg_div', eq_div_iff (mul_ne_zero two_ne_zero D.ne')]
    linear_combination (2 * moment s y ψ 1 2 - moment s y ψ 3 0) * e2 -
      3 * moment s y ψ 2 1 * e1 - hΔ
  simp only [Eh, ES] at C
  generalize ∑ j, law s y j * H j * (frame s y ψ j).im = B at C
  simp only [Fin.sum_univ_three] at h ⊢
  linear_combination k 0 * hH 0 + k 1 * hH 1 + k 2 * hH 2 - k 0 * C 0 - k 1 * C 1 - k 2 * C 2 +
    (k 0 * (frame s y ψ 0).re + k 1 * (frame s y ψ 1).re + k 2 * (frame s y ψ 2).re) * hS -
    3 * B * h

/-- For sites not on one line, a nonempty lobe, charges e with e₂ = 0, not all 0, and a zero ψ
of the tilt of e, the derivative of the tilt at ψ times the cotilt at ψ is negative. -/
theorem cross (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty)
    {e : Fin 3 → ℝ} (h2 : e 2 = 0) (he : e ≠ 0) {ψ : ℝ} (h : tilt s e ψ = 0) :
    deriv (tilt s e) ψ * cotilt s e ψ < 0 := by
  -- The cotilt does not vanish: otherwise conj G e^{iψ/2} = 0.
  have c0 : cotilt s e ψ ≠ 0 := by
    intro hc
    apply field_ne line (loop_far line ne ψ) h2 he
    have z : conj (field s e (Disc.loop (Disc.copy s) ψ)) *
        Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) = 0 := by
      apply Complex.ext
      · exact hc
      · unfold tilt at h
        rw [mul_left_comm, Complex.I_mul_re, neg_eq_zero] at h
        exact h
    rcases mul_eq_zero.mp z with z | z
    · exact (map_eq_zero _).mp z
    · exact absurd z (Complex.exp_ne_zero _)
  have T : 0 < (moment s (Disc.loop (Disc.copy s) ψ) ψ 3 0 -
        6 * moment s (Disc.loop (Disc.copy s) ψ) ψ 1 2) ^ 2 +
      4 * (3 * moment s (Disc.loop (Disc.copy s) ψ) ψ 2 1 -
        2 * moment s (Disc.loop (Disc.copy s) ψ) ψ 0 3) *
      (moment s (Disc.loop (Disc.copy s) ψ) ψ 2 1 -
        moment s (Disc.loop (Disc.copy s) ψ) ψ 0 3) := (anti_loop line ne ψ).turn_pos
  have A := div_pos T (mul_pos two_pos (delta_loop line ne ψ))
  rw [tilt_slope line ne e h]
  nlinarith [mul_pos A (mul_self_pos.mpr c0)]

/-- For sites not on one line, a nonempty lobe and a vector n ≠ 0, at most one ψ of [0, 2π) has
the image of the derivative of the charges beyond the edge at the loop at ψ orthogonal to n. -/
theorem turns (line : ¬Collinear ℝ (Set.range s)) (ne : (Disc.lobe (Disc.copy s)).Nonempty)
    {n : ℝ × ℝ} (hn : n ≠ 0) :
    {ψ | ψ ∈ Set.Ico 0 (2 * π) ∧ ∀ v, Line.dot n
      (fderiv ℝ (beyond s) (Disc.loop (Disc.copy s) ψ) v) = 0}.Subsingleton :=
  turns_of_cross line ne (fun _ h2 he _ h => cross line ne h2 he h) hn

end

end Max.Hypotheses.PolyMax.Offplane.Lobe
